import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2752868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355600674856) (lf 57349) (lf 57349)) (lf 3288703017) (lf 6241869851) (lf 3260675)) (node (node (lf 44533509398537) (lf 15301697636) (lf 44533509398537) (lf 44533509398537)) (lf 4094124061) (lf 140202699612375) (lf 3522871)) (node (lf 51131384569883) (lf 56630687948871) (lf 1958123) (lf 3539303)) (node (lf 26940786647049) (lf 6510223437) (lf 141303956299961) (lf 139648178307096))) (node (node (node (lf 4630585349) (lf 16644472884) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 53332555767885) (lf 3391763)) (node (node (lf 46731190509587) (lf 16913465468) (lf 46731190509587) (lf 46731190509587)) (lf 139100905971885) (lf 15504023779) (lf 3260743)) (node (lf 303139) (lf 13490495625) (lf 139104127393965) (lf 3539315)) (node (lf 385069) (lf 14430134419) (lf 9372081034554964132026) (lf 138548935098396))) (node (node (node (lf 4764803079) (lf 15302459492) (lf 4764803079) (lf 4764803079)) (lf 103915996881045) (lf 139103053766813) (lf 3359007)) (node (lf 117110136283283) (lf 8523341883) (lf 1062975421309026468) (lf 3539285)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 7449976881) (lf 3473791)) (node (lf 7315267629) (lf 188022327492678) (lf 1153060609606910172) (lf 11274616867))) (node (node (node (lf 110512261111943) (lf 123159664394326) (lf 110512261111943) (lf 110512261111943)) (lf 101716906541208) (lf 53332690001999) (lf 3195179)) (node (lf 18790686728) (lf 1859779) (lf 128108608659657) (lf 3473761)) (node (lf 6912548903) (lf 1695823) (lf 2023651) (lf 10200793112)) (node (lf 3288719375) (lf 15101239497) (lf 9445881521099197104318) (lf 15436374118)))) (node (node (node (node (lf 1204357) (lf 16644374568) (lf 1204357) (lf 1204357)) (lf 401425) (lf 14832853203) (lf 3350935)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094074909) (lf 53332690051153) (lf 3408193)) (node (lf 51131384569869) (lf 127007486189767) (lf 8389501029) (lf 3285391)) (node (lf 1333091880732508168) (lf 114912858284177) (lf 2056315) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 14228676692) (lf 10000343173) (lf 10000343173)) (lf 33538661834773) (lf 53332555702301) (lf 3375385)) (node (lf 46731190542357) (lf 1135011022429847708) (lf 59930162274341) (lf 3195211)) (node (lf 1351843) (lf 745549) (lf 8523735143) (lf 3219847)) (node (lf 1417379) (lf 51132995510293) (lf 68726792364093) (lf 12080021534))) (node (node (node (lf 11208302727) (lf 2031816) (lf 11208302727) (lf 11208302727)) (lf 846776247694688404) (lf 139103322218653) (lf 3227941)) (node (lf 99516339626117) (lf 8523341855) (lf 1612349146651181126) (lf 3473751)) (node (lf 125905692598437) (lf 7315529805) (lf 202317522370608) (lf 10939924496)) (node (lf 11879686309) (lf 16577650887) (lf 1153060608667254972) (lf 1597603))) (node (node (node (lf 110512261111941) (lf 15772336214) (lf 110512261111941) (lf 110512261111941)) (lf 4094124083) (lf 53332689936415) (lf 3326251)) (node (lf 1269787) (lf 55531042021381) (lf 128108608430249) (lf 3342691)) (node (lf 6912532487) (lf 5436465167) (lf 2056403) (lf 98966247473176)) (node (lf 11879702695) (lf 14295834777) (lf 141304359002337) (lf 2031651)))) (node (node (node (node (lf 1335431) (lf 13423247412) (lf 1335431) (lf 1335431)) (lf 97318457409680) (lf 16846119067) (lf 3547567)) (node (node (lf 10109185075051814354963) (lf 138553901154406) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 8389107741) (lf 1585320401457348688) (lf 3522881)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 8389500973) (lf 3408241)) (node (lf 101716705222823) (lf 5839167571) (lf 8523833435) (lf 116558702215196))) (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 1387141674136125460) (lf 68725718556701) (lf 3490073)) (node (lf 46731190509573) (lf 8523341883) (lf 13134568224772871192612) (lf 3342667)) (node (lf 1351717) (lf 1679555) (lf 8523735087) (lf 3441021)) (node (lf 1532079) (lf 1531274456545656852) (lf 14020088513050138345532) (lf 15033171998))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 20804255794) (lf 139103053652125) (lf 3227943)) (node (lf 7822122132367603810436) (lf 175926021685296) (lf 127008828350631) (lf 3277149)) (node (lf 125906229502117) (lf 7315628109) (lf 1007715) (lf 117657408552976)) (node (lf 11611185293) (lf 14430150857) (lf 1720444884832075870) (lf 14228414548))) (node (node (node (lf 86321394720901) (lf 125359358771296) (lf 86321394720901) (lf 86321394720901)) (lf 12819341499) (lf 69825364418639) (lf 3473717)) (node (lf 10404369013426501156891) (lf 125908377215173) (lf 136904835670185) (lf 3457381)) (node (lf 127004935774343) (lf 6375989263) (lf 1728691) (lf 117657945423896)) (node (lf 11745419407) (lf 16711950489) (lf 141304291852512) (lf 17046683683)))) (node (node (node (node (lf 873787397950718084) (lf 125356405981236) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187603) (lf 68725987057755) (lf 3211535)) (node (node (lf 1220629) (lf 16912449643) (lf 1220629) (lf 1220629)) (lf 103916399665309) (lf 17248821409) (lf 3260741)) (node (lf 10551960982613777399822) (lf 14027399367) (lf 110016824868412175078228012) (lf 3539313)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 16980598971) (lf 126454307012636))) (node (node (node (lf 7231862348606289805445) (lf 17047249022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 103915996995733) (lf 139103322218715) (lf 3277083)) (node (lf 83418980840616371454885892) (lf 4228243487) (lf 130307497435301) (lf 3391829)) (node (lf 55528894308389) (lf 1794255) (lf 140203773452463) (lf 3359103)) (node (lf 1053944579064430754) (lf 990909030104334484) (lf 139105067180253) (lf 1925150))) (node (node (node (lf 22541666230281) (lf 15772319828) (lf 22541666230281) (lf 22541666230281)) (lf 101716973658265) (lf 1826911) (lf 3424553)) (node (lf 153933305774088) (lf 21475328048) (lf 8781695141208057757862) (lf 3342687)) (node (lf 1368103) (lf 13758931085) (lf 811059) (lf 16644177936)) (node (lf 8707709976289488437388) (lf 15101255833) (lf 141304358887647) (lf 15033720928))) (node (node (node (lf 1171471) (lf 16644833376) (lf 1171471) (lf 1171471)) (lf 16845889723) (lf 105785658223678075989245982) (lf 3408183)) (node (lf 120407060603027) (lf 125908377182341) (lf 909419) (lf 3408231)) (node (lf 1384489) (lf 16040714439) (lf 16712130775) (lf 10201423896)) (node (lf 1450033) (lf 1794139) (lf 3195139) (lf 13423149096))))) (node (node (node (node (node (lf 155655) (lf 126455112319016) (lf 155655) (lf 155655)) (lf 401453) (lf 6376087635) (lf 3293443)) (node (node (lf 10035389090457605734408) (lf 15772450916) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 8389107771) (lf 140202699579599) (lf 3277117)) (node (lf 33537050976269) (lf 56630687883271) (lf 1925347) (lf 3309933)) (node (lf 10920688686960707141640) (lf 53331750395921) (lf 17249018089) (lf 10469228572))) (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (lf 12550824083) (lf 68725987057749) (lf 3522835)) (node (node (lf 46732801122323) (lf 17047683198) (lf 46732801122323) (lf 46732801122323)) (lf 139100905971869) (lf 1876069) (lf 3293511)) (node (lf 319523) (lf 15638012041) (lf 1067481769849749676) (lf 3252619)) (node (lf 876589) (lf 14698569875) (lf 2072701) (lf 139648446742556))) (node (node (node (lf 4765048839) (lf 15436677222) (lf 4765048839) (lf 4765048839)) (lf 846777897163571364) (lf 139103322218709) (lf 3408159)) (node (lf 99516339658901) (lf 69823216705567) (lf 1062977070777794724) (lf 3359063)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 7449747505) (lf 3506559)) (node (lf 4094009381) (lf 188022797295686) (lf 1153060609606910140) (lf 11275624488))) (node (node (node (lf 92918464454789) (lf 125358687682646) (lf 92918464454789) (lf 92918464454789)) (lf 136351858360472) (lf 69825498701911) (lf 3244331)) (node (lf 153933305774088) (lf 1613893) (lf 128108608659625) (lf 3490145)) (node (lf 56627600613383) (lf 5436465223) (lf 2023635) (lf 10200834072)) (node (lf 4228243495) (lf 16711950549) (lf 9445881518900173848766) (lf 1925155)))) (node (node (node (node (lf 1335429) (lf 138549740404776) (lf 1335429) (lf 1335429)) (lf 97318524493969) (lf 14967070931) (lf 3416479)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107765) (lf 1585320401457348688) (lf 3440961)) (node (lf 10478164980977407000588) (lf 113812943986823) (lf 7315693645) (lf 3309935)) (node (lf 1333091880732491784) (lf 114912724066449) (lf 8523849851) (lf 98966515908636))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 29140480991253) (lf 68725987057693) (lf 3408153)) (node (lf 29138736029701) (lf 1564735) (lf 1603340847750594628) (lf 3244363)) (node (lf 1368227) (lf 745551) (lf 7449927759) (lf 3375485)) (node (lf 1532077) (lf 1531274456545771588) (lf 1711436586065690716) (lf 1638430))) (node (node (node (lf 13355786375) (lf 16913072252) (lf 13355786375) (lf 13355786375)) (lf 846777897163456660) (lf 139103053717709) (lf 3309861)) (node (lf 117108525670533) (lf 12819316910) (lf 1612349146651181094) (lf 3490135)) (node (lf 99517145063557) (lf 5436448781) (lf 1657385143260282928) (lf 13087408144)) (node (lf 12685025453) (lf 14430036119) (lf 2089087) (lf 1638435))) (node (node (node (lf 110512261177481) (lf 16644751446) (lf 110512261177481) (lf 110512261177481)) (lf 4094124059) (lf 69825498701855) (lf 3375413)) (node (lf 32437673631771) (lf 1459212463857246212) (lf 136904835899593) (lf 3375461)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 2056371) (lf 13087473688)) (node (lf 12819243183) (lf 16711852185) (lf 141304358969569) (lf 2031779)))) (node (node (node (node (lf 1597575) (lf 116560312827956) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 9224371956933029675162) (lf 3358983)) (node (node (lf 12013756563) (lf 139653412798566) (lf 12013756563) (lf 12013756563)) (lf 68723570810925) (lf 193520556818512) (lf 3547567)) (node (lf 1288063580369010702) (lf 127008023044231) (lf 68726792429645) (lf 3441009)) (node (lf 128104984289447) (lf 6107603027) (lf 8523833403) (lf 117658213859356))) (node (node (node (lf 11074183301) (lf 1597547) (lf 11074183301) (lf 11074183301)) (lf 1387137825643986964) (lf 105181121531399715726983244) (lf 3522841)) (node (lf 46732801187861) (lf 516143) (lf 1603340847750348836) (lf 3211601)) (node (lf 29140078370853) (lf 1794253) (lf 69826438291535) (lf 3473789)) (node (lf 1925295) (lf 14295916693) (lf 1711436585126035516) (lf 15301640222))) (node (node (node (lf 22541666164743) (lf 125358553464916) (lf 22541666164743) (lf 22541666164743)) (lf 20804157478) (lf 9298167940976811344076) (lf 3309863)) (node (lf 83573018345606) (lf 21475344444) (lf 131407143297191) (lf 3211615)) (node (lf 125906229436549) (lf 14027432133) (lf 1007699) (lf 123154966773776)) (node (lf 15906218149) (lf 16711868629) (lf 1720444884832075838) (lf 14362001443))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 12685107355) (lf 52232641437727) (lf 3506485)) (node (lf 10404369013426366930962) (lf 125907571875973) (lf 1049465172316979368) (lf 3506533)) (node (lf 127005338427527) (lf 7449731087) (lf 1126035161941164210) (lf 123155503644696)) (node (lf 16040452263) (lf 16711753881) (lf 141304157634784) (lf 17046986878)))) (node (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 483379) (lf 53332555816989) (lf 3457297)) (node (node (lf 15944596496403) (lf 16913358972) (lf 15944596496403) (lf 15944596496403)) (lf 139100906021045) (lf 1859683) (lf 3342661)) (node (lf 1288081174635470862) (lf 15638012103) (lf 139104127590605) (lf 3359091)) (node (lf 8560118005452542083208) (lf 14430150867) (lf 17114816731) (lf 10469859356))) (node (node (node (lf 1105927) (lf 14228717652) (lf 1105927) (lf 1105927)) (lf 99517816152213) (lf 123709890977949) (lf 3293467)) (node (lf 99516071190675) (lf 8523341871) (lf 1062977070778040516) (lf 3424597)) (node (lf 55528088969221) (lf 1925327) (lf 131407143362735) (lf 3383707)) (node (lf 1417261) (lf 1761367) (lf 141304224653533) (lf 2031646))) (node (node (node (lf 9740061023700435124228) (lf 16644735060) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 136901614280873) (lf 53332690034775) (lf 3457321)) (node (lf 153933305774088) (lf 1614019) (lf 9076843046387410583718) (lf 3375457)) (node (lf 3154452519) (lf 15906611405) (lf 679987) (lf 138548129792016)) (node (lf 1433647) (lf 16711868617) (lf 9445881521099734106334) (lf 15301640227))) (node (node (node (lf 9961593105863934074886) (lf 138553498501216) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550824091) (lf 140202833862875) (lf 3424567)) (node (lf 119859250946194) (lf 7822338331541218279556) (lf 876643) (lf 3424615)) (node (lf 26940786663461) (lf 16040845519) (lf 17114783975) (lf 15771828248)) (node (lf 3288719401) (lf 6376104027) (lf 3219847) (lf 116559507521576))))) (node (node (node (node (node (lf 1161947396767268868) (lf 11275165736) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 401449) (lf 8255168603) (lf 3318163)) (node (node (lf 7674566190327676371080) (lf 16644866148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570860085) (lf 1008928926708973774) (lf 3350935)) (node (lf 51129237020685) (lf 1468220762757849094) (lf 2056427) (lf 3342701)) (node (lf 1333091880732508196) (lf 6510223377) (lf 17249018041) (lf 10469269532))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 837768498751226002) (lf 53332555767837) (lf 3178773)) (node (node (lf 15944596496389) (lf 139654889193596) (lf 15944596496389) (lf 15944596496389)) (lf 139100905906333) (lf 59930162520101) (lf 3342663)) (node (lf 417827) (lf 8560226109437932765320) (lf 1135037413930401964) (lf 3449251)) (node (lf 10994736881380318609442) (lf 8043744303020015894674) (lf 68727732019293) (lf 286750))) (node (node (node (lf 9666409167489381498887) (lf 1638507) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 846777897163571348) (lf 139103322218701) (lf 3490079)) (node (lf 117108525703317) (lf 4228243487) (lf 1892455) (lf 3408215)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 7315529777) (lf 3539327)) (node (lf 7315234853) (lf 14430134471) (lf 1153060609606779068) (lf 12080021539))) (node (node (node (lf 110510650499205) (lf 126458199326806) (lf 110510650499205) (lf 110510650499205)) (lf 1531963) (lf 53332690001951) (lf 3260715)) (node (lf 10805780629) (lf 55531042086981) (lf 136904835915977) (lf 3514795)) (node (lf 3154436103) (lf 6376005711) (lf 2023603) (lf 10939990040)) (node (lf 7449468967) (lf 15101239449) (lf 9408965512754617893054) (lf 1335403)))) (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (lf 97318390276241) (lf 14967070875) (lf 3449251)) (node (node (lf 1204243) (lf 15772467302) (lf 1204243) (lf 1204243)) (lf 4094009373) (lf 1585320401457348688) (lf 3473729)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 7315693613) (lf 3342703)) (node (lf 97318121824421) (lf 123709085524113) (lf 8389615707) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 33538661720085) (lf 68725718556749) (lf 3424537)) (node (lf 46730922074117) (lf 516155) (lf 1603340847750594596) (lf 3260747)) (node (lf 1466531) (lf 1486246157188972620) (lf 7449927727) (lf 3391869)) (node (lf 1925293) (lf 1531274456545771540) (lf 1711436586065690684) (lf 14227767326))) (node (node (node (lf 11208351879) (lf 17047289982) (lf 11208351879) (lf 11208351879)) (lf 4228276263) (lf 121510330736797) (lf 3326245)) (node (lf 117110136348821) (lf 4228358193) (lf 1612345298024710182) (lf 3539287)) (node (lf 125906229469349) (lf 6241755205) (lf 202317522141232) (lf 13422952464)) (node (lf 15906250925) (lf 9076798001593970114710) (lf 69827243532351) (lf 1638563))) (node (node (node (lf 110512261243017) (lf 138552827412566) (lf 110512261243017) (lf 110512261243017)) (lf 8254890043) (lf 69825364451415) (lf 3391797)) (node (lf 50029859676187) (lf 1459221259950268420) (lf 136904835899561) (lf 3391845)) (node (lf 96218610196615) (lf 7449731143) (lf 1859795) (lf 13423018008)) (node (lf 16040468655) (lf 16711950537) (lf 141304224751841) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 434227) (lf 1810525) (lf 3383707)) (node (node (lf 14161240211) (lf 2031723) (lf 14161240211) (lf 14161240211)) (lf 68723570810909) (lf 193520556802128) (lf 3178821)) (node (lf 1288081172555055118) (lf 7896134315035445444742) (lf 68726792429613) (lf 3457393)) (node (lf 101716168319113) (lf 5704933395) (lf 17114833147) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 2031811) (lf 13221666949) (lf 13221666949)) (lf 1387141674136010772) (lf 105181121531399715726917660) (lf 3162395)) (node (lf 46732801122309) (lf 516127) (lf 130307497681061) (lf 3244369)) (node (lf 55528357437477) (lf 1925325) (lf 110621361574202983892762670) (lf 3506557)) (node (lf 1532067) (lf 14832803989) (lf 141304224768237) (lf 15435874334))) (node (node (node (lf 13745036271621) (lf 126458065109076) (lf 13745036271621) (lf 13745036271621)) (lf 20804255782) (lf 8265136760400524181660) (lf 3375401)) (node (lf 117657878806662) (lf 175926021685296) (lf 9076870068535266394310) (lf 3277151)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 1007667) (lf 9664552976)) (node (lf 15906349229) (lf 15101255881) (lf 1720444884831944766) (lf 14362632278))) (node (node (node (lf 112710479126669) (lf 15033262176) (lf 112710479126669) (lf 112710479126669)) (lf 16845873339) (lf 69825364418591) (lf 3522869)) (node (lf 10404369013426501148690) (lf 125908377247941) (lf 1925227) (lf 3539301)) (node (lf 783718705347707014) (lf 16040730831) (lf 17114800375) (lf 125354526933016)) (node (lf 12819226767) (lf 1008923978503880856) (lf 3162371) (lf 98967321215016)))) (node (node (node (node (lf 1409359877) (lf 12080472116) (lf 1409359877) (lf 1409359877)) (lf 417811) (lf 68725718605909) (lf 3522833)) (node (node (lf 29138736029715) (lf 17046683755) (lf 29138736029715) (lf 29138736029715)) (lf 139100906021021) (lf 6913040483) (lf 3211591)) (node (lf 123705863938193) (lf 13490512009) (lf 139104127590573) (lf 3391859)) (node (lf 8560118009301034123400) (lf 14295916691) (lf 17114816699) (lf 15771861020))) (node (node (node (lf 1006706695) (lf 14362935382) (lf 1006706695) (lf 1006706695)) (lf 103916265447589) (lf 139103053766869) (lf 3326235)) (node (lf 99516339626131) (lf 8523341855) (lf 1062977070778040484) (lf 3473749)) (node (lf 55528894341157) (lf 1794243) (lf 1076488969238724782) (lf 3408255)) (node (lf 3288703013) (lf 1540282755446358086) (lf 141304224653501) (lf 16912449566))) (node (node (node (lf 110510650499207) (lf 138552693194836) (lf 110510650499207) (lf 110510650499207)) (lf 136901614280857) (lf 69825498701915) (lf 3506473)) (node (lf 18790686740) (lf 1630403) (lf 9076870068535266164902) (lf 3408225)) (node (lf 56628003282983) (lf 15906480269) (lf 1666398938913718322) (lf 139647641436176)) (node (lf 3288719399) (lf 14430052505) (lf 9445881521099734106302) (lf 15302156388))) (node (node (node (lf 113811198713999) (lf 139653010145376) (lf 113811198713999) (lf 113811198713999)) (lf 1548349) (lf 140202833862871) (lf 3473719)) (node (lf 1286173) (lf 8412670172895966150788) (lf 1007723) (lf 3457383)) (node (lf 22542605918217) (lf 1712209) (lf 17114783959) (lf 16644243480)) (node (lf 3288719377) (lf 6241869907) (lf 3227907) (lf 117659019165736))))) (node (node (node (node (node (lf 1106053) (lf 15771959336) (lf 1106053) (lf 1106053)) (lf 3288670225) (lf 14967087323) (lf 3326211)) (node (node (lf 7674638247921714299016) (lf 138553766936676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074925) (lf 1843297) (lf 3375425)) (node (lf 51131384569877) (lf 1468229558850871302) (lf 1941613) (lf 3211631)) (node (lf 1333088032240467976) (lf 12396644407632502292496) (lf 1153058410315186360) (lf 10940022812))) (node (node (node (lf 4630814725) (lf 1638595) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 68725987057741) (lf 3277077)) (node (lf 29139004497941) (lf 851282596235411612) (lf 55531981545509) (lf 3162443)) (node (lf 811043) (lf 647245) (lf 1957999) (lf 3187075)) (node (lf 1433773) (lf 1744981) (lf 68727731888189) (lf 11274616862))) (node (node (node (lf 10134560903) (lf 1925320) (lf 10134560903) (lf 10134560903)) (lf 828761849185206420) (lf 123709890863261) (lf 3522847)) (node (lf 99516071190661) (lf 8523341871) (lf 61029808136231) (lf 3424599)) (node (lf 99517413531813) (lf 6241787981) (lf 202317522370640) (lf 83572547584016)) (node (lf 7315365933) (lf 14967038151) (lf 1139548160517701820) (lf 12080930868))) (node (node (node (lf 92919001325701) (lf 14362173526) (lf 92919001325701) (lf 92919001325701)) (lf 4228358203) (lf 69825498701903) (lf 3309867)) (node (lf 6789122479188201341064) (lf 46734412128261) (lf 136904835915945) (lf 3539297)) (node (lf 6912598055) (lf 7449747535) (lf 2056419) (lf 92369177608216)) (node (lf 7449600047) (lf 16711852233) (lf 141304359002361) (lf 1925283)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (lf 97318457409704) (lf 14698569883) (lf 3514795)) (node (node (lf 1812111379) (lf 16644882534) (lf 1812111379) (lf 1812111379)) (lf 8389107757) (lf 193520556818524) (lf 3506497)) (node (lf 8117414155484147122316) (lf 127007083520135) (lf 8389501005) (lf 3375473)) (node (lf 101716168335525) (lf 1728595) (lf 8389615675) (lf 13423050780))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (lf 1387141674136125476) (lf 51132995575837) (lf 3473689)) (node (lf 46732801155093) (lf 4228341791) (lf 1603336999258325028) (lf 3293515)) (node (lf 1859747) (lf 1695949) (lf 8523735119) (lf 3416479)) (node (lf 1433763) (lf 1531270608053633044) (lf 1711436586065559612) (lf 14362001438))) (node (node (node (lf 13356032135) (lf 117661971955796) (lf 13356032135) (lf 13356032135)) (lf 170428463464486) (lf 139103053717661) (lf 3211559)) (node (lf 117110136283269) (lf 175926021685296) (lf 128108608413863) (lf 3178845)) (node (lf 125905424130181) (lf 7315497029) (lf 202317387923504) (lf 116557896908816)) (node (lf 12684992677) (lf 15101255893) (lf 69826438225983) (lf 14227767331))) (node (node (node (lf 7379454317793297612932) (lf 139652339056726) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228341787) (lf 52232909938719) (lf 3424565)) (node (lf 50029859659795) (lf 125907840344261) (lf 128108474212521) (lf 3424613)) (node (lf 127005338443943) (lf 7449862223) (lf 1859763) (lf 116558433779736)) (node (lf 12819226791) (lf 15101141145) (lf 141304291885280) (lf 16912769148)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 53332555817045) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 2031851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 95509714816837451367415836) (lf 17248821469) (lf 3227973)) (node (lf 1288081174635470874) (lf 13490512069) (lf 68726792233005) (lf 3482023)) (node (lf 8560118009301034123428) (lf 6107619411) (lf 16980599003) (lf 125354795368476))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 101716973740197) (lf 105181121517887267174711324) (lf 3244315)) (node (lf 83417800140907063963435012) (lf 1040447) (lf 130307766132901) (lf 3375445)) (node (lf 29139809902597) (lf 1695939) (lf 140203773452495) (lf 3539325)) (node (lf 1925307) (lf 14295802005) (lf 141304224768189) (lf 876574))) (node (node (node (lf 22541666164741) (lf 14227955796) (lf 22541666164741) (lf 22541666164741)) (lf 170428463464486) (lf 9298167940976811278492) (lf 3408169)) (node (lf 1253401) (lf 21475344432) (lf 9076870068535266394278) (lf 3318163)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 811091) (lf 15771762704)) (node (lf 15906218125) (lf 16711950551) (lf 1720444884026638398) (lf 15033172003))) (node (node (node (lf 918828892453707908) (lf 15772418144) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819325107) (lf 105785658228184424664121374) (lf 3359031)) (node (lf 102814874558611) (lf 125907840311429) (lf 893035) (lf 3359079)) (node (lf 1035923583015338118) (lf 14966972615) (lf 16712130791) (lf 126454038577176)) (node (lf 16040583343) (lf 1117015867118911640) (lf 3187075) (lf 13087604776)))) (node (node (node (node (lf 2483101701) (lf 15772057652) (lf 2483101701) (lf 2483101701)) (lf 12550840499) (lf 51133398294557) (lf 3358995)) (node (node (lf 46730922074131) (lf 17047576702) (lf 46730922074131) (lf 46730922074131)) (lf 103915996946589) (lf 13060772241828668530722) (lf 3227975)) (node (lf 123156108116112) (lf 14027399365) (lf 130307497500845) (lf 3506547)) (node (lf 8560118009301034107016) (lf 14698602707) (lf 16846119099) (lf 16644276252))) (node (node (node (lf 2617319431) (lf 15034024032) (lf 2617319431) (lf 2617319431)) (lf 101716973625493) (lf 121510733455517) (lf 3391773)) (node (lf 117108525670547) (lf 4228341791) (lf 1044961022799544484) (lf 3490133)) (node (lf 55528894275589) (lf 1925339) (lf 1144045712696787118) (lf 3441023)) (node (lf 4094042157) (lf 188022797295698) (lf 139104127525053) (lf 17046683678))) (node (node (node (lf 92919001325703) (lf 139652204838996) (lf 92919001325703) (lf 92919001325703)) (lf 136901614182553) (lf 53332690034719) (lf 3522857)) (node (lf 153933305774088) (lf 1728707) (lf 136904835916005) (lf 3440993)) (node (lf 2751782919) (lf 8707854109071898083468) (lf 2056439) (lf 85772107743256)) (node (lf 4228259887) (lf 16711868569) (lf 9445881521099733975230) (lf 15435874339))) (node (node (node (lf 113261375774854) (lf 126459138850916) (lf 113261375774854) (lf 113261375774854)) (lf 4094124085) (lf 140202833862863) (lf 3506487)) (node (lf 51129237069845) (lf 1630279) (lf 1941739) (lf 3506535)) (node (lf 26940786663433) (lf 6510223439) (lf 16577781975) (lf 138548666662936)) (node (lf 401455) (lf 8255152219) (lf 3252619) (lf 123156577386536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef2453c2b505a5 0xcb2454c30108c2 0x1254247838108b6 0x171c227879e9157) (w 0x1b7a456c27d0512 0x22c631688af8e4a 0x22ce064814b0495 0xb2445ac58b0ba9)) (q (w 0x22e61c883be916f 0x22ee2d585530755 0xc9245ec5530ba9 0x1cbc37648bf89d2) (w 0xf0a461c7111183 0x231631486150d86 0x232623288c781c2 0x8c2465c4650785))) (q (q (w 0x233e10a88cd815e 0x19da468c73b0d85 0x235631488d38e76 0x85446bc0dd04a2) (w 0x11ac45b48d9815e 0x2376397872c91b7 0x123c2d588df8dba 0x14c02b800491c3)) (q (w 0x239629485d291c7 0x434088827301f5 0x4464688628821b 0x15541284273877e) (w 0x19fc474c5d511cf 0x1b2c306860f0e7e 0x156c1df48eb8d8e 0x23be10a825091db)))) (q (q (q (w 0xeb2478c5950b81 0x31c00c48f38722 0x1cec39c40c78176 0x175447bc72b11eb) (w 0x23e62c584750b5e 0x65612481950489 0xefa47dc3910781 0x23f61c8847511d6)) (q (w 0x151c2d588dd0e21 0x2406053823091ff 0x23c2481c55b0512 0xf9c40949058bce) (w 0x242641089079022 0x242e1f583f31075 0x242c42483e910b5 0x1db41f3876e921b))) (q (q (w 0x2436486877d121f 0x24461f983f1107d 0x21e4489c3ef1091 0x1dca48bc911122b) (w 0x1df448cc76d07da 0x1cbc31f491b922e 0x1b0c39d86b68c7f 0x247e3978688923b)) (q (w 0x1712490c7290d51 0x1cec36d49238b2a 0x124c493c739124b 0x185438d855c9253) (w 0x96412e88088e37 0x24b6392866e9257 0x24be37e87170d91 0x1ae2498c8d30cd5))))) (q (q (q (q (w 0x24d636e89338e5e 0x136a492c9250d85 0x1b943714937861a 0x19b249dc68f1273) (w 0x24fe167893d923e 0x17424a0c7250d75 0x97c41049438aa6 0xb5a495c92b0fea)) (q (w 0x16542e149458d1e 0x53444181b8928f 0x17524a4c129028e 0x1cec343494b856e) (w 0x253e2f48922929b 0x93c4a8c8d30d0d 0x6e24aac2d712a7 0x15941224957828e))) (q (q (w 0x20441f9882092b3 0x257610a823292b7 0x257e20a85070b8d 0x212c4b0c5e71099) (w 0x259639d870e92c7 0x15ac2e149678dee 0x25ae4a882d692d3 0x1aba4b6c72f0e21)) (q (w 0x69419686670dae 0x25c6110824492df 0x17124b9c0c10031 0x1824334497584fa) (w 0x22f41de4669834a 0x25e62ac84ae92ef 0xb5a4bdc2a30b89 0x1cbc336497d9276)))) (q (q (q (w 0x1fac41a801892ff 0x26063728672906b 0x261611989838d7e 0x262610a8987875e) (w 0x262e1ee83f310d5 0x262c42483df1079 0x1bc438b86bc931b 0x264625783af131f)) (q (w 0x1dd24c9c2a30489 0x253439c49958a12 0x266649e82d8932f 0x161a4cdc6e50d7d) (w 0x1dfa4cec5750bce 0x96c2c3499f8846 0x4a4095819a9343 0x269628385c89347))) (q (q (w 0x1bac37bc73b0ded 0x26a62c885d4934f 0xd024d5c5970825 0x199c0d249ad8882) (w 0x26c6221894e935f 0x174c4b2c9650e71 0x13a40b8819c9367 0x26de224897a936b)) (q (w 0x3e61d180f90825 0x20f21d1c8bd077d 0x9524dcc3110612 0x254416949bb856e) (w 0x185433b8252937b 0x2706118866b137f 0x24b6118892d0e61 0x25ca4e1c7250e61)))))) (q (q (q (q (q (w 0x266411a4973819e 0x16ca4ccc139040a 0x17942f749c58a12 0x272610282d8938f) (w 0x214a4e5c1f905b1 0xadc12749cd897a 0x274634382d2939f 0xadc4e9c9bd049d)) (q (w 0x275e48f872c93ab 0x276e2d989d985a6 0x614336872f0cad 0x277609c8205045e) (w 0x1a2a4efc20905b1 0xb644f0c6590e4a 0xad43d649e3830a 0x279e1ab852493cb))) (q (q (w 0x27524f4c2f1097d 0x1a1c4e449eb8512 0x11943b049ed8c2a 0x27c6098818493df) (w 0x183c39f86cb12ed 0x93c33d867f0c1a 0xb624bbc2b708c6 0x1c9436349f38522)) (q (w 0xef44fac73f0d8f 0x15542ad894b13ef 0xb624bbc46312ee 0xaf416b49f98512) (w 0x27f62ca85da93f7 0x1cfc33dc7250cf5 0x28062ea824f13ff 0x198c501c7230bf9)))) (q (q (q (w 0x12ec4ca4a05800a 0x12fc0e98524932b 0x74c0cf4a078976 0x43a504c525039a) (w 0xa840dc40f781ee 0x282e17f89768543 0x1c9432c4a0d82b2 0xa82508c713141f)) (q (w 0x280c35542a18536 0x16aa501c32d000a 0x16ba509c6150e56 0x255c1234a1591be) (w 0x285e10a822e92af 0x95250cc7230d55 0xf9c3b64a1b855a 0x287e23183bc943b))) (q (q (w 0x564510c2b712a9 0x289610f81b89447 0xb5a513c51b0975 0x146c25e4a29856e) (w 0x28b62cc85729457 0x52400c81b90446 0x146c25d84bd05ee 0x28be2ac824e85ef)) (q (w 0x6e2518c215049d 0x26b2152c29d054a 0x4e425749ad88a2 0x181e30486069467) (w 0x67c25f81cd13cd 0x182612d814d097a 0x279e1d5855b049d 0x1bb41d585570955))))) (q (q (q (q (w 0x12ea376c60b0d72 0x28de1d58a3585c6 0x1b2a4cac5071329 0x28ee33f8a398dca) (w 0x108c51ec6db091d 0x185436183bc947f 0xbfc51fc391147e 0xc344f787709483)) (q (w 0x27bc5204a438eda 0x1db418687710efe 0x25c24f7ca1d0ede 0x22cc00c8a41817a) (w 0x291e09c8184948b 0x27bc2f38a0b0f01 0x1db4186877102b2 0x1b0c30a8a3c93df))) (q (q (w 0xe44524c3bd147b 0x293615b8a309497 0xeb2527c5970ae5 0x6e2528c4250166) (w 0x165c2cc83410a42 0x26b415285c90b8a 0x294e186876c935b 0x29563c08a0d0ee2)) (q (w 0x16ba46fc8df0929 0x1da430a828b0e56 0x5d4127825b0cee 0xf1c2f182ab03de) (w 0x156c1c887710b0e 0x13c0ac812b0aa6 0x290c1de4a578846 0x16cc39586150d86)))) (q (q (q (w 0xc5c25f87750a12 0xa2c529877107ea 0xbfc12d818f0ed2 0x295c21184d1090e) (w 0x134c50e876f14aa 0x27bc26785770b0e 0x1b0c4ca8a129487 0xc543b88317077a)) (q (w 0x11641bb83c70b12 0x5d40f785e30bba 0x13c09582ff05ba 0x295c21184d11486) (w 0x134c50e876f14aa 0x26564f784cf0aee 0x1b2c307867f1461 0xb4a509c2ab077a))) (q (q (w 0x1da2521c48f1276 0x5d41c88a1304b6 0xf1c22c81ef0ee2 0x16542c385db0bba) (w 0x13c0ac812b05fe 0x284c4ca877e9427 0x28743b789ef14aa 0x265626984cf0aee)) (q (w 0xf1c12d8a4b1029 0x116421182ff0b0e 0x284e33f825493df 0x5d4267857713dd) (w 0x27be027812b03de 0x19ac525c28b119d 0x294e12786770c2a 0x29562118935091d))))))) (q (q (q (q (q (q (w 0x29541d6855b14a5 0x2bc15584590846 0x8c24f7c15913de 0xe441de4a538516) (w 0x2954284886294ab 0x1cb42d585070976 0x1b7430a860b0d86 0xfd418b848f0db6)) (q (w 0x27bc2ee8589078e 0x121c2bb82ff08b2 0x265426884d3099e 0x16ba4f7c423074e) (w 0x24f416949d993b2 0xa2c52bc231127b 0x20640578a59842a 0x185433b8a3094b7))) (q (q (w 0x204252fc72b14bb 0x297e52f8815061a 0x141c28484bd14b5 0x297e2118a5f0b56) (w 0x298630a867704a9 0x142452d4a638e56 0xc5c25f8a630b56 0x63c52f83bb07ea)) (q (w 0x7bc2c3817504b6 0x176c2f185890556 0x4ac243857713de 0x134c267804f02b2) (w 0x108c1d3899509a2 0x285650a848e93df 0x178c2ce81ef0595 0xf9c18a83770bb6)))) (q (q (q (w 0x296e02782dd109e 0x176a531c3c70bc5 0xb2c13c8a65878e 0x296e52d8a6303de) (w 0xb4c52eca5d0d0d 0xb5a533c8110516 0x166c2424a69840a 0x29ae2f185dd06ee)) (q (w 0x15cc1bb840b0909 0xb2c13c82770bb6 0x296c1dd8a6b03de 0x134426984870aee) (w 0x7a40c8817484f3 0x9e64f782788817 0x16b24f7c59d0371 0xa2c16c8a5b93ae))) (q (q (w 0x29b61f3883c94d7 0x28ec1294a6f909e 0x29ce10a83c314e3 0xa2c53ac5110b59) (w 0x29e65068a6e94ef 0x217c53dc3e71099 0x18443194a7994f2 0x20ea53ec0e30c67)) (q (w 0x2a061868a7f87a6 0x14245354a7994f2 0x9e453c4a83840a 0x2a161c2849294f3) (w 0x1252543c0a90f15 0x297a544c6dd06fa 0x161c0c78977056e 0x15dc17f88250b16))))) (q (q (q (q (w 0x297e26884cf02b2 0xec44a0c9410e61 0x12fc28382e30b56 0x154c1d64a8b897a) (w 0x1cc435f8a8d8b5e 0x19bc339860d0c1e 0x108c14588cf0cdf 0x268452f86bf815e)) (q (w 0x1252fc4cf0aee 0x2222547c5ff0bfa 0x155409881391516 0xa2c3378231046a) (w 0x1aec1d64a918846 0x8c4398855b0c1a 0x2032549c66f0b5e 0x297c26884cf1522))) (q (q (w 0x29e44ca80af04f2 0x142425d88629523 0xa2c5494a958a0e 0x26540578423152f) (w 0x2a46548858b14f2 0x25a54cc5090b55 0x15cc00c85a10822 0x6c411b823f02a6)) (q (w 0x5d413080978366 0x10462c385a30256 0x12f254dc5090955 0x162c2d585070822) (w 0x141c17188ba8823 0x5d404b84bd097e 0x1ae43968411104a 0x2a7621185a30256)))) (q (q (q (w 0x2a7e2318a3d143d 0x2054550c463147d 0x2a8e17f8811061a 0xfd418b89771529) (w 0x2a961d3848705fe 0xc34553c5091081 0x29e42688159154a 0xadc5344aa5899e)) (q (w 0x29a43fe4aa98ff2 0xc34555c977056e 0x1cb430586891552 0xbfc2c58aa50b56) (w 0x29e452f842302b2 0x94a552c99504f2 0x19fc556c5ab0aaa 0x142430a860f0e56))) (q (q (w 0xe441e086c30d96 0x2224426830d10de 0x108c0ac82ff154a 0x382552c27914f2) (w 0x18a43ae8aaf80b2 0x1b0c1ae8615010e 0x7a41c883c10a4a 0x21bc25d81a703e2)) (q (w 0xc5c18e831902ea 0x203444f884d061a 0x1344027812b05fe 0x11ac3d74ab1899e) (w 0x182c36e848f08c6 0x12ec28385ab0e5a 0xe9c24383f5062e 0x279a559c58b0846)))))) (q (q (q (q (q (w 0x183433c82e30d76 0xadc398860b097e 0xf142088a9d012e 0x2a8c0ba8ab30796) (w 0x2a442c38aa51562 0x9e453c842314be 0x564095857705ba 0x265426884cf009e)) (q (w 0x2bc54b40978b46 0xa0c334870c84f3 0xd3c2d543cb851e 0x125445786588823) (w 0x197e308865e915f 0x62340c6110d01 0x91445989e78442 0x29e60b781b894bf))) (q (q (w 0x25c2d184870bdd 0x2bc4ae4a918b96 0x2a5e308867492bb 0xbea502ca050349) (w 0x12f425f802d06ae 0x5d254ec14d0c12 0xccc2b985a10362 0x6417d83a10442)) (q (w 0xb7425d84bd006e 0x60a551c04f0256 0x81402c8385115e 0x7a404387f90e9a) (w 0x16740dc88af83e2 0xd4c1ac85731546 0x1bc1d08221066a 0x5340a8801905f6)))) (q (q (q (w 0x12ec25e80370262 0x13c0ac812b05ba 0xd741aa88ae86a7 0x4ac2ce85250372) (w 0x15cc42684ff02b2 0x6403783a10442 0xb74098815102a6 0x1be2d1804f0256)) (q (w 0xd5c0ba81a70a49 0x13fc54e806f097e 0x13c09582dd06a6 0x19bc118406f8b46) (w 0x2bc1d0c55506a7 0x204413cc2790516 0x156c129466f8846 0x2a44037866e915f))) (q (q (w 0x265426884cf0aee 0x1be211830d074e 0x19be21182791329 0x179254ec6630349) (w 0x16241278aa38556 0x19dc39885ab0aaa 0x1adc35d86150c1a 0x2a964a083ac8d77)) (q (w 0x154c2d54ab18b56 0x1adc39583ad1567 0x15542ad8ab0956b 0x123c22c86ba956f) (w 0x15dc35c860b0dba 0x18ac06e46bb82b2 0x2aee396860b1573 0x1aec1d685530b56))))) (q (q (q (q (w 0x213442085090846 0x12aa35dc30d09a6 0x1aac1964abd8aa2 0x265454886ba957f) (w 0xa640dc46bb80de 0x96c52f8ac1853e 0x9140a589e694bf 0x275c2d949e78496)) (q (w 0xaac28489da9587 0x276e44f88830bca 0x108c4ed8ac10f1d 0x9d44ab49db84fa) (w 0x276c13ac5050ad6 0x5bc12d83c713ce 0x13c095857705ba 0x16ba4abc30d09a6))) (q (q (w 0x1cb41d589db8aa6 0x14d2562c60b0d72 0x1c4416b854903ce 0x16ac396860b0d12) (w 0xdfc1c0832d0b1a 0x1aac2fc85fb0e0e 0x1c522fdc5fd0bfe 0x1c1e37086ab8e2e)) (q (w 0x179238ac4950a9e 0x1624563c2ab08b2 0x1b7c2d582d7091e 0x182c306872d0d16) (w 0x238c0c486570cb2 0x2a9c10287150bf6 0x131442287cb0ff2 0x213421181590aee)))) (q (q (q (w 0x26418684d312ae 0x2a4440880a9013e 0x2654037866f0d76 0x179c444406f861a) (w 0x165453245fb910e 0x1aee426884b0cb3 0x1aea4abc1ab0595 0x258c18684d30aee)) (q (w 0x147c25e46bb861a 0x16740c783410372 0x7bc2ed81750b36 0xb742c38a63078e) (w 0x212a4b1c04f0256 0x1cbc3154a65861a 0xdc17d4a918cda 0x6144f08aa89593))) (q (q (w 0x161c0c787f9040a 0xc3426781590aee 0x2786098806f0d76 0x2782565c205148d) (w 0x2a43c74acd8b0a 0x153c3088718959f 0x19ec4e746118d22 0x84c33dcaa90d16)) (q (w 0x5642da857315a3 0x2b460ac8ad095a7 0xcc1d78a3502ad 0x204435c82450132) (w 0x1a242ad82150c16 0x5d4554867b034e 0x2b4c56885730b6e 0xf140ac812b0aee)))))))) (q (q (q (q (q (q (q (w 0x1bc35d89e1159a 0x13c26784d1061a 0x27860e782448cf7 0x51c1108a2d0371) (w 0x257449889ce945b 0x28d60ac8811042a 0x88451685050ae5 0x15dc16e8019146a)) (q (w 0xc34268804f0256 0x28d2516c16f0262 0xf1433d8a2d0296 0x1bc35d830d0262) (w 0x2bc119467b932a 0x28d616488d8945b 0x16de12185b70ae5 0x27560ac827d13a9))) (q (q (w 0x67a566c96b139d 0x288c4f381f90052 0x13c09582dd13aa 0x16dc10982210032) (w 0x16de027812b05ba 0x185433b8a4d1021 0x2bc54349d58c52 0x288c4ea80e29447)) (q (w 0x24e049822493ab 0x2754152807303b1 0x766106819f00a2 0x275615b81f91599) (w 0x88c00c8063033e 0x6e42cc85730426 0x21a0ecc2dd03b2 0xd741aa806313aa)))) (q (q (q (w 0x6ac11185230032 0x18e10981590256 0x24c29084130681 0x16d42b980630372) (w 0x4ac16e81d90b76 0x1fc26884cf02b2 0x6e2031c04f02de 0x1474209857304f6)) (q (w 0x12f41a085bb0b6a 0x18c3a6407f85ee 0x16dc16e804f00fe 0x4ac26784d102de) (w 0x207c51a87b880c7 0x133c26885b700c6 0x288410a881080c7 0xf142db80630412))) (q (q (w 0xc342688159078e 0x18e2bb84cf0622 0x18a03fc2b711b1 0x1bc35d867b0b0a) (w 0x27ac3c74063932a 0x211c40889ad042a 0x18c4d081590256 0x133c2bb82dd02de)) (q (w 0x1bc35d8311061a 0x17fc2fe88e280c7 0x88e28e84bc83b3 0xb5c17bca610d0d) (w 0x8143d582bd078b 0x1aec18681590ff2 0x1752031c06300de 0x235407044138aaa))))) (q (q (q (q (w 0x24cc31545b584aa 0x16ee21083aa8b6f 0x17d62fb85f50009 0x9522fbc25b1489) (w 0x18c532467b8592 0x1ae41d6406380de 0x1a2416c406f8c16 0x95415a87bc8d77)) (q (w 0xf04365860f0cfe 0x21b41c8815905fe 0x2344335474d80c6 0x27ae38b865a93ab) (w 0x4441e04a458c5e 0xbfc530c39101ba 0x10942474a65815e 0x2b4653883c0950f))) (q (q (w 0x11943d44ad3842a 0x13dc0e3896e95ab 0x86c15985ab0b5e 0x116c1a281250aaa) (w 0x1254129825508c2 0x1cac33f83ab091e 0x185430786b70db6 0x108c1e086c30d96)) (q (w 0x14144f74ad78722 0x56417f8ad693df 0x2b662db80dc95af 0x4945164adb875a) (w 0x26fc55a4add8242 0x2ada56fc423152a 0xfd418b8adf152a 0x13442678159090e)))) (q (q (q (w 0x1d3456b8423074e 0x297c0ba4adf80c6 0xb8c1d54a5f8256 0x141c2a98a3695c3) (w 0x27142d985af10c6 0x2b8251bc72d0d72 0xd241968a950726 0x12541b88aad10ce)) (q (w 0x19dc36f8045091e 0x18b430a860d0c26 0x238c00280e10c52 0x17fc30285fd0d5e) (w 0xa0c0d286630cce 0x1ae43968a37051e 0x11643387d30846 0x17fc2fe88e301c1))) (q (q (w 0xa3c14181a50cc6 0x182c31586891392 0x76c0b787fd008a 0x2b4054879314be) (w 0x205456f8099013e 0x1f4c43388690cde 0x56417f82dd15ae 0x265426884cf009e)) (q (w 0x18b2022c74d00c6 0x17f634583718e4a 0x183616b85ff81ba 0x21ba309c2bd0f5d) (w 0x18b62f38a6500fe 0x2054331c9771049 0x1efa337c15905fe 0xad412a46df9416)))))) (q (q (q (q (q (w 0x1b2c307867f0e9b 0x56417f86df1196 0x2b6a471c0450bce 0x1bc3444a0b8722) (w 0x150c24a406f85ae 0x182c34486dd05ae 0x15541d685d30d72 0x21bc0ac82b7139e)) (q (w 0x11403188e30bce 0x19dc4ca80a9084a 0x156c4e74a658e72 0x179c437815914ca) (w 0x19dc022806311c6 0x185431480dc94cb 0x29964ca80a914ca 0x17dc15b82f71555))) (q (q (w 0x21bc53287930546 0x179c316866f11c6 0x56409582ff05ba 0x26540318045009e) (w 0x18b62ca85dc85ef 0x1ae2205c12b0815 0x5644dd466f923e 0x238e15582548d73)) (q (w 0x5642bb886f0c5a 0x19dc36186b911f6 0x11417b84d305fe 0x96c40a46b980c6) (w 0x1fe4bb807f1556 0x26b424784250f25 0x18b44fe81ef08b2 0x247e095886910de)))) (q (q (q (w 0x1d34155862d0dbd 0x1b2c307867f04aa 0xb7448f83910782 0xfd403f86db0612) (w 0x1a1c2698487074e 0xbdc2c386b90c2a 0x18c02284cf0aee 0x11617f8159132a)) (q (w 0x213c031c3e70629 0x1fe4dc8a8105ba 0x217a17bc045009e 0x213235cc3e7141a) (w 0xbdc35c86df941a 0x11426981ef0c5a 0x13c09581750aee 0x1ae64a686c285ef))) (q (q (w 0x27f448fc9771099 0xbfc16e831506ee 0x27f442f494d8776 0x2424539897708b2) (w 0xbdc12d894d07ce 0x134c027815905fe 0x133c2bb8587008a 0xc341f3884e85ef)) (q (w 0x26b61e9883c929b 0x11402782f700fd 0xbfc46587ac80ff 0x26ee4a6883a85ef) (w 0x56417f885f12ee 0x299603f85e7008a 0x1e9a540c05101c1 0x150c2494a959196))))) (q (q (q (q (w 0x25de4bb883c9557 0x179c53d4aad85fe 0xb741e9831495af 0x2b86095817495bf) (w 0xf9c56f831112ed 0x2b5c027815905fe 0x1fe203fc07f14ca 0xb400c497787ce)) (q (w 0x67c2b882210772 0x279c0a381cb048e 0xe7400c4a6592e6 0x25cc12385730296) (w 0x297c22b8a65144a 0xc5419783390676 0x279c13a83d307ce 0x133c2bb816f04b6))) (q (q (w 0x4ac027897309a2 0x13c570445785ba 0x19fc3a687a6944b 0xbfc54a86cb0c1e) (w 0x115c0ac83d30ffa 0xf02307c07f090e 0xbe425f48af915e 0x271e2b589c694bf)) (q (w 0x22ba532c55b0781 0x27b454ac6770d86 0x183c0ac82ff107a 0x183e1e983e704fa) (w 0x16142f186df1371 0xc541bb84d30aee 0x91236fc04f05ba 0x1b7c4dcc587138e)))) (q (q (q (w 0x25cc26984cf0aee 0x7bc243807f0256 0xf4c18a83770c1e 0x183e02783e705ba) (w 0xb642fec5fd01c1 0x115c30781748dbf 0x1fc027812b090e 0x162c15b89d88c1f)) (q (w 0x20ec54a894c92e7 0x56417f86870c2a 0xd94455494d808a 0x185436d8495091e) (w 0x181435789bb152a 0x7fc15681a50cce 0x253416c82d30406 0x56417f842b0522))) (q (q (w 0x183c42e88570f9e 0x17da302c07f008a 0x17de095816f1582 0x185434389e505ad) (w 0x20ec186884f152a 0x1e442fb87fb040a 0x56417f82dd0c0a 0x1143078859009e)) (q (w 0x182c39685aa8c0b 0x142409889cc8c1f 0x1cac2d6822f0a0e 0x2a5430a828b0cd6) (w 0x199e10a8ad30aa6 0x16b2455c5cb0bdd 0x199c42e494d8516 0x56426784d100fe))))))) (q (q (q (q (q (q (w 0x114302881305fe 0x213c186883a8ccf 0x18a022c0450cce 0x16ba333c04f05ba) (w 0x19b439682310aaa 0x1c9c31a460b8c16 0x199e1e986668c6b 0x6040fc819f0ff1)) (q (w 0x8bc16c80510262 0x18a4335868701c2 0xa2c10a8a950c2a 0x56417f8585107a) (w 0xc241888995099e 0x8c20c0c0450cce 0x185606e86311302 0x1ef2336c3d30089))) (q (q (w 0x19b44368a7308ca 0x1fc0ac82ff0302 0xf0c49284928303 0x18140c088108cdb) (w 0x25c42541818612 0x1fe03f83090302 0x18e16e83d300c5 0x116027804500fe)) (q (w 0x263203fc93b0929 0x5642f383f3123e 0xfcc425804505fe 0x27f43314097808a) (w 0xc54411881506ee 0x161c1ef83f304ba 0xbfc2bb8159012e 0x134c267804f05ba)))) (q (q (q (w 0x1cec32a4097808a 0x112302c6770303 0x564556466387be 0xb2447e46778cc6) (w 0x25844fe884c923f 0x198c18a83770cee 0x134c02782dd0aee 0x2b4233bc04507e6)) (q (w 0x5641f5885d0722 0x25c022821505fe 0x25e33b866310da 0xd4e14a80b306a5) (w 0x8ba33bc2b51461 0x28f41e1493d927a 0x260615e85d492c3 0x274a4cac3f30629))) (q (q (w 0x26ee1458215056a 0xe4417f815915a1 0x273610a885f10de 0xbfc1c884651491) (w 0xb624e9c0970846 0x19e433b49d98a8a 0x274c1458a370e5e 0x108c26884cf02b2)) (q (w 0x248436949d3812e 0x6223cc479065a 0xfcc022492180ce 0xb624e9c9d30f56) (w 0x125437186e50d1e 0x27b651d83c08dc7 0xfac3d6425784ae 0x5644dd89d3008a))))) (q (q (q (q (w 0x1a3c45349bb812e 0x1141ef89ba93a7 0x28de56a8a3e9377 0x28da51dc7351531) (w 0xfac409809705fe 0x26ec3318815008a 0x67c11089209377 0x242c0224921848e)) (q (w 0x5d40f789b8946f 0x271a4f3c12b13ce 0x11943d549c78b46 0x1b144c68a55147b) (w 0x16242d7872d0e5e 0xfcc1f583a50ae6 0x281c0ab4a3f8846 0x91c51f800905f6))) (q (q (w 0x69c0f7816f138e 0xce41f584d105fe 0xddc4f38a3704fa 0xfcc18a833b065e) (w 0x11409580c70cc6 0x121c2d185851376 0xb7402784cf09a6 0x24824e3c0970aee)) (q (w 0x9c40dc81cf0396 0x5d413a85ef0bca 0xcec1bb89e7138e 0x26ec06383f3062a) (w 0x15dc09586630b0a 0x134c267804f05ba 0x25c2d18045090e 0x5d412f858684eb)))) (q (q (q (w 0x13c2bb812b0cc7 0x248613a8045099e 0x26ee2e889650a91 0x12f24e3c58b1295) (w 0xf7c42749e79592 0x2652506c3eb141a 0xb7453185e306ee 0xfac506885e932b)) (q (w 0xbfc550898c941b 0x13c0f78995141a 0x134c02282751242 0x209204bc0970aee) (w 0xf7c2c3825d139a 0x7bc1f58995012e 0x15dc02282751242 0x11626984cf009e))) (q (q (w 0x198a04bc3f110f9 0x4ac04b899503de 0xea406e4097809e 0x142425585ab04eb) (w 0x60c02c87528cc7 0x12fc1ae8131010e 0x198c43881838976 0x18a432a86eb040a)) (q (w 0x2b4439d85590e56 0x21ec4308391152a 0xc743b987ff10a2 0xc541f68319062e) (w 0x166c1bb834100c6 0x298c2ee85e30b12 0x6cc0f881ef0c5a 0xbfc095815902ea)))))) (q (q (q (q (q (w 0x18e027840b05ba 0x141c28484bd10e1 0x2a5439d872b0b5a 0x102e43088170516) (w 0xddc2f182ab14cd 0xbfc20583ed062a 0xe4442e440b85ba 0x208c43683e315a6)) (q (w 0x16242ca840b10f6 0x102e02782ff02b2 0xc52337c66f05ad 0x102c2ed837707da) (w 0x11403189a1031e 0x134c2bb84cf09a2 0x205a3a9c04f05ba 0x11643a9886114e6))) (q (q (w 0xbfc0ac840b0bb6 0x114031818f1342 0x15dc26784d109a6 0x1d4e46a80dc8817) (w 0x2144057892184aa 0x16b24cac47d102e 0x854057828b125a 0x214443d88710a12)) (q (w 0x16244b183d7102e 0x5644ca85db0a0a 0x298c155865907a6 0x19641eb87728cb3) (w 0x18c4d0840b0622 0x134c26884cf0aee 0x133c2bb8587008a 0x102e1f6884c80c7)))) (q (q (q (w 0x25c031865990fa 0x15dc26784d3008a 0x25e1ab84bc80c7 0xfc43c0492d897e) (w 0x26560548a6092c7 0xeaa4e6c0450cb1 0x14944f34a0d9282 0xfcc18a832f140e)) (q (w 0x279e16e83df07d6 0x1ec415a8a5d05a1 0x21ec0ac88170516 0x197c0c24a37840a) (w 0x16b40988737147f 0x9f42b58589048e 0xddc28489b90bca 0xfcc4f3831510e2))) (q (q (w 0x28dc063825d07be 0x5640ba81a703de 0x13c16e85770256 0x21dc26984d1099e) (w 0x8140bc85e710f6 0x18c4e685eb008a 0x1c5c31780e0818f 0x134e0c481ef8cb6)) (q (w 0x17ac0228309107d 0x214232dc063139a 0x199e02280af0cce 0x20fa2ffc5ff05b1) (w 0x60c50349b9861a 0x15542ac866310e2 0x1954375839115a2 0x1cec428872b0c52))))) (q (q (q (q (w 0xf9c18e8319062e 0x26e44308315152a 0x134426782dd05fe 0x31c3b9820510ee) (w 0x5d40f881e90cb6 0x5e40ac85e710f6 0x27342f5804f0256 0x2702063c04500c6)) (q (w 0x56414582150cce 0x17ac02285e710f6 0x1e520bac063139a 0x115c2fb8851132a) (w 0xb7417f8175102e 0x1ffc43b85e7009e 0x27342f58045018e 0x114184891b00c6))) (q (q (w 0x5d62188352818f 0x17ac43080c7107d 0x26e40228063139a 0x11403189cd0bd6) (w 0x31e45387b080c7 0x26020c1c73b0dd5 0x156425641f188ea 0x1bbc1a9c2330633)) (q (w 0x1cc434987250cea 0x25042d744578e6e 0xa54059843111e6 0x13464d98548899f) (w 0x17422fbc5570991 0x10c41d6465b8a52 0x3ac076896e8cc7 0x3b60c1873881d7)))) (q (q (q (w 0x1cfa06dc5b701b5 0x128426d41838e4a 0x1bba333c57709be 0x60436146759386) (w 0x22e448e83ac8303 0x1ce604c82448d87 0x24762188aa50b5d 0x24bc1e049418b16)) (q (w 0x250605489409303 0x6ac10f81570485 0x26e6098824a9367 0x13324e0c3790a7d) (w 0x1c9438949c38aae 0x1c4e26586fb0a92 0x152245bc475116d 0x279e25689cd9186))) (q (q (w 0x156437286ff0999 0x154426446cb8d96 0xf043658256946f 0x1b2e39286ee84af) (w 0x1bea377c98f0955 0x1c5c37e41838306 0x263e28485ac8dfb 0x92a378c7170de1)) (q (w 0x15ac1224a558186 0x56417f84da94bb 0x270e4e183c094c7 0x92a533c9f51171) (w 0x2192014c0290056 0x22da539c8550722 0x90a54ac47514ce 0x15bc1234aa18ade))))))))) (q (q (q (q (q (q (q (q (w 0x181e3038004954b 0x23e2556c7110a8d 0x6c415448f9857a 0x3fe07f81169593) (w 0x132a569c9970bad 0x27841234ad7893a 0x2400380d493c3 0x26e613e89b881ab)) (q (w 0x1cb6396896d0a91 0x1a424b6c5270bc9 0x2b7e16a86918d26 0x27d41df4ae38e8a) (w 0x2502572c47503e2 0x1c06849418722 0x1c9437d40d1801e 0x1b0e1c886c28df7))) (q (q (w 0x1e3a323c6930c8d 0x177a392c84b0522 0x15542c482510556 0xcb450c869695cf) (w 0x1424287869785da 0x2ba634882d69433 0x17862f0855f0bc5 0x4a401781d102ad)) (q (w 0x89609682248bc7 0x14f22d0c5050b41 0xb7418a453d8a02 0xb7e16f83a4862b) (w 0xbea17ec2db05f9 0x4ac0bb42fb85b6 0xe96280853e82ef 0x1492291c4ff0a45)))) (q (q (q (w 0x4a40ab452589fe 0x556094815482af 0x2702049c27b0125 0x13dc28c427b8a02) (w 0x5ae091816a8a33 0x14d20a0c1210281 0x13ec24f453589f2 0x50e0908142893f)) (q (w 0x26d20a2c1210289 0x13fc504453f80c2 0x6d60da89b2936b 0x124d9c4f71431) (w 0x17e400246038c06 0x1630080048bf3 0x242300c61f0121 0x188c048461f8c42))) (q (q (w 0x188633081a48123 0xcb20d2c6650349 0x1aa419646238d4e 0x1996356832c8cc3) (w 0xcb2353c6af0659 0x1ba424f432d8d62 0x1aa638e855c893f 0x1572356c7210ab9)) (q (w 0x1cec320455d8e3e 0x180639d86008c83 0x1aa230fc72f0c3d 0x1c5c30d46a98e5e) (w 0x18c637286308c37 0x1872322c6e50c89 0x1a4c048461d8d26 0x188e39386228123))))) (q (q (q (q (w 0x18822fcc7290bf1 0x1ca433046218e52 0x192639186488cc3 0x1a7a328c7230ca1) (w 0x1c2434c46938e46 0x1a7e38486a08d33 0x692002c7090009 0x1c2433241a58e12)) (q (w 0x18ee36b863a8ccb 0x180a350c6d70d45 0x1b5c35346038dae 0x1936342864c8d47) (w 0x6231ec6850c79 0xb6c00c4337866e 0x1a16419801885b7 0x6216ec2dd0031))) (q (q (w 0xcc400c42e185c2 0xcf619e80188663 0x62353c7f70031 0x209c00c46af905e) (w 0x1b5e41480188d63 0x62372c8370031 0x20ac00c46e99072 0x1c5e41880188e13)) (q (w 0x6238ec76b0031 0x203c00c471f905a 0x1c8e3a580188e43 0xd0200cc78d0031) (w 0x1f241a04017802e 0x3600683408e4f 0x1c9a009c0130681 0x4b404943418fce)))) (q (q (q (w 0x1a163f286848127 0x127a170c12f05c1 0x1f0c353449f824e 0x1abe3ee86ae8d4f) (w 0x1b5a358c7cd0d61 0x1fbc37246d78fa2 0x1ba63f986e88dcb 0x1c5a384c7d50e11)) (q (w 0x1d9438e47178fc2 0x1c7e3ec871e8e3b 0x1c8a390c7c70e41 0x1e1c00c47238e92) (w 0x182627686088033 0x13021a9c13906a5 0xb3a393c5b30a0e 0x1ca615a88ef12a2))) (q (q (w 0x8ba397c1390965 0x55a39dc13912f2 0x1d2612389e10056 0x1cee4bf88c10e75) (w 0x3400980171069 0x2304256474b912e 0x2a0c16c85510d12 0x9423b5c1390a12)) (q (w 0x1a04128478d856a 0x17123eec7450f93 0x1fde29187e783aa 0x203e0a68221048d) (w 0x209e2ef81f70595 0x1a8a414c59513fa 0x1702415c47308de 0xad43d547f78fee)))))) (q (q (q (q (q (w 0x1ca61448728905b 0x20be15a821514ad 0x153a418c8eb1171 0x1641c2818b1422) (w 0x1bc42564207840e 0x20de2a886711067 0x1dae102828b0ed5 0xb6241cc5931295)) (q (w 0xcc121497984fa 0xbaa019c1b5043e 0x188c09d81b58d2a 0x109c1bf84ad0956) (w 0x153c2a8858d0846 0x2374355898f0b66 0xb64344868d1182 0x28a24e0c2050a12))) (q (q (w 0x162c2d587370d22 0x149c39685aa93c3 0x1cb62ef85e10b12 0x237425685510b55) (w 0x3bc08a4a099182 0x186454787bb00f6 0x2a7422c8381065a 0x153c1b386690c42)) (q (w 0x78c02b803f0e5a 0x6140c585490556 0x190c32b871105ae 0x228c2be8a090d12) (w 0x14243f4820713c2 0x2704141828f040a 0xe4c501407b912a 0x79c33440ef872a)))) (q (q (q (w 0x1aac19682d70a92 0x1b0435e858d0d22 0x186618c8250822b 0xec2321c37f01dd) (w 0x18cc06e45b78b6e 0x125417286428e5b 0x1b0437383b1075a 0x1f2c02b80530e5a)) (q (w 0xe0438a4643908a 0x99c4b749e18a16 0xb5c1c9813503c6 0xeb40c5818905b2) (w 0xdc449989eb0d16 0x280e071862b0c5e 0x17fa508c1d30a45 0xa8c3c982050152))) (q (q (w 0x14c0774a1984fa 0x28644e0886c9507 0x284250cc27d10ce 0x170c2e2824306b6) (w 0x1c6a508c55f0aca 0x14c07783ad022a 0x2ad455b8a0300ae 0x2a4a08ac509040a)) (q (w 0x58c50243a18742 0x16542ef415d82ba 0x2a4e29385489407 0xce10f80330489) (w 0x127429481610995 0x26a622e89a895d7 0x2bb61bf83810659 0x38a577c50b0a8d))))) (q (q (q (q (w 0x58456b4af1814a 0x12544af854e95e7 0x2bd622f848e92bf 0x152257bc21b1409) (w 0x61257cc4f709f2 0x38257dc1230242 0x15c5414afd8c66 0x109405480e3075a)) (q (w 0x1a8c38185189507 0x2bfe04f80dc8e07 0x2c0602b80530c0d 0xcb2581caff01c2) (w 0x1254249842108ce 0x123a582cb0315da 0x105c22e89a9124e 0x142c297832c960f))) (q (q (w 0x1aac584c54f0a9a 0x2c0c5828aed0dc2 0x19a410d8250960b 0x62c0c4813502b6) (w 0x2c3610e82509617 0x2c065868b011615 0x123a585c4170755 0x280a587c41708ba)) (q (w 0x10544d24b118afa 0x2bd620b8af49627 0xeb258ac35b0a45 0x1b6c49988f5117a) (w 0x1d2a45ec48f0dba 0x156c1284b178902 0x24cc46983ad1633 0x2c6e06e862b0c52)))) (q (q (q (w 0x1eea58ec1310491 0x2bd43dd4b1f856a 0xdc449c8b0315da 0x2c7c16b868b0d1e) (w 0xb5a590c8950fd2 0x24e44af4b23963e 0xb5c346868f0d56 0x257e2ca8b21163e)) (q (w 0x2c1c34583711609 0x228c15b82d7160b 0x221444a87e912be 0x2c862cc85c492bf) (w 0x1eea592c2bd0f75 0x6943414b2788d6 0x10844f04297852e 0x257e4af885a8d07))) (q (q (w 0x2c044d48aed1611 0x16002862693c3 0x27f2580c35900ed 0x26c06e4b0988b2) (w 0x2bf40ec8a9c9653 0xa3416b82ad0566 0x197c57d869105b2 0x13320ecc6331652)) (q (w 0x212257ec49d02c2 0xd6c2e24b2987a2 0x1b9c34889fa9657 0x21aa4fdc46b0926) (w 0x257e4af8b2d9652 0x1322597c09b0c05 0x1252598c49d0a52 0x1a0c2128a8306fe))))))) (q (q (q (q (q (q (w 0x2cce34882d89507 0x212454183d110b5 0x24e444288950fd2 0x1a2c347893306e2) (w 0x21ac3cf82d90d12 0x257e4af827d0546 0x94a59ac555049d 0x4c3744b3782be)) (q (w 0x22a59cc89f001a 0x1252038c07100ca 0xb0c2ea4b3b8702 0x2cf602980e08587) (w 0x48409384ad0fb5 0x2d060bf80e0967f 0x1a04474c8f511d1 0x257a5a1c6e70db6))) (q (q (w 0x108c24a495f840a 0x13f42d68898968b 0x162c4c74b4789ee 0x14242118a089693) (w 0x2d3604f8a8e9697 0x124a4e2c4231389 0x2bb4196854d06de 0x13f42d54b4f95f2)) (q (w 0x15162a2849496a3 0x92a5a9c58f0b5d 0x4c404c8b5584c6 0x17cc03d828f022a) (w 0x16ac13e855104da 0x5e424380d70b66 0xdfc34188950fd2 0x2284284886b0e2a)))) (q (q (q (w 0x173c2f088a280f7 0x11642f982d70556 0x24e42a4848f0a4e 0x1ccc39a86910d56) (w 0x1424243807b0e6e 0x2ca442d407b9142 0x2214435807b022b 0x45203dc20512be)) (q (w 0x228403d826d8846 0x12b203dc95f10d6 0x7cc15045cf89f6 0x9522f0c12b0a02) (w 0x2d424afc1df03ba 0x6fc2d94b5189ee 0x144c17286ec96af 0x2d4e1418b5296b3))) (q (q (w 0x38a002c0050171 0x3ba5adc057015a 0x2d761d683b105ca 0x2d7e1b5836f0991) (w 0x4625b0c49d0955 0x26c21b411981e6 0x199454786d1013e 0x15ac2e24b63957e)) (q (w 0x13e42e84b658492 0x15642554b6789fa 0x77c0f0811a96d3 0x2dae1a884aa83bf) (w 0x173a5b6c30d09a9 0x129438d45cf89ee 0x2af42d644a58b4a 0x2af601b82da8b4b))))) (q (q (q (q (w 0x2dbe14182af05a5 0x92208cc1e10231 0x4c35741e18132 0x2d5a5b8c00d002e) (w 0x15c0c54b578382 0x18c406e4b738276 0x38c522818a96eb 0x2de61ac82fc96ef)) (q (w 0x174a55ec1291579 0xd2445d4b7b8b26 0xa3c5024349868a 0x2d6c59e8aff0572) (w 0x18cc16b82d916de 0x108c24786e70d22 0x7ec10089ae9177 0x340098708940b))) (q (q (w 0x17925bec869002e 0x1a441694b7f8ace 0xdc434582d29703 0x42e1a5810a9707) (w 0xb5a1a5c8f50bad 0x234c4744ad395a6 0x2e1616b868711d3 0xd142d586750955)) (q (w 0xdb42664b878a26 0x2e260b0849d15e6 0x236a5c5c6331679 0x1ac233dc67b13fe) (w 0x25ec3c748db802e 0x236a5c6c415084a 0x25ec228800d0026 0x2e3458d80a90f1e)))) (q (q (q (w 0x211c2ca84810906 0x2bfc5ad8a8e91b7 0x4c55e4b8f967a 0x2e463408700957b) (w 0x1a8a52dca5b05a5 0x2afa5c9c46708ba 0x2c2a22ec46708ba 0x5c59c4b0b8726)) (q (w 0xd2c36d4b39913e 0x2e5e15a85b4972b 0xb5c5ccc93b091d 0x2e762f389469737) (w 0x190a588c5e71621 0x27041478a9d169a 0xacc588884b0846 0x14c02b82ab055a))) (q (q (w 0x2e72321c8450f96 0x152442585070546 0x56c0be85351696 0x1e3c195825502c2) (w 0x2c0c541870d169e 0x24cc1b886ab1272 0x1a2c346868f11a6 0x190c16b86870d12)) (q (w 0x1a0c42287cb109a 0x2c145544643840a 0x21143e58179056e 0x179c46d4683840a) (w 0x20b43d588bb1096 0x1a0c426864308b2 0x1f2c422820514fe 0x17f416b46439082)))))) (q (q (q (q (q (w 0x190c102882d0d07 0x2a458d464380f6 0x236e211848e9177 0x90a1c1c3830929) (w 0x22ea53fc12d0252 0x15b426d48bb884a 0x33c00c4a83879a 0x23042554019819a)) (q (w 0xdfc1e585349553 0x15240b0815b1382 0x95459f8af90a9e 0x1a3446988c10d56) (w 0x142416b86870d12 0x9421e5c2b5040a 0x2c163438b0391a6 0xb72588c2d30aaa))) (q (q (w 0x1c1c2484b4d8182 0x23a25a7c54f0923 0xb625cfc2b508d6 0x2b0e14785111586) (w 0x23a200cc0c10031 0x2e8631488e9856e 0x136c26a81f315c1 0x2e1615b8b849747)) (q (w 0xad45d2c1610789 0x2ea613e85b2974f 0x123c49ac9350759 0x2eb60fb853c9757) (w 0x2e72595cb2b1739 0xad41e24baf8a46 0x1ec1ed86429763 0x2b5c0bd85488c87)))) (q (q (q (w 0x17420bdc6ab095a 0x20f2493c48f124e 0xaf45694ad78c86 0xf2c3d74bb388d6) (w 0x190c431886d0b96 0x2e143148b408797 0x1ebc235867b173e 0x21b41e5886f0c86)) (q (w 0x88412443cb8c86 0xaac22c8b9a8cf7 0xa5a5a0c62d13fa 0xb5c16c82ad0566) (w 0x152438c869103b2 0x10540dd8b410a4e 0x2cac2e285070a46 0xf9c4278a19173a))) (q (q (w 0x89c2ba85e70b2a 0x2b5c43387d300f6 0x81443183cb0b46 0x1aac4f0407b8c86) (w 0x1a3446988f5141e 0xadc16b86870d16 0x1f4c102807b10de 0x1ee321886310ce)) (q (w 0x198a0ecc3750749 0x9f40f043758152 0xf2e5cb87ba83c3 0xc12321cb5f0925) (w 0x266c1d543058086 0x12ac2a989e18de6 0x28661a28513170e 0x93a56bc2b50235))))) (q (q (q (q (w 0x94a5a0c2b302ce 0x26bc3018b5f82d2 0xd9c1b184c8972f 0x672321c6431737) (w 0x2e7e028815903f2 0x124a5dac131048d 0x18c26b4bb788d2 0x15d42e5806389aa)) (q (w 0x2eee15b82d29773 0x26ea5dec0c30489 0x13425dfc5290b16 0x15ca268c5090b16) (w 0x1aac2a34bc185be 0x144c2d84bc38d92 0x123c49283be8b63 0x2f1e1c2854e978b))) (q (q (w 0x1c525e4c4651789 0x175a5e5c209070a 0xaf42358bcd8a52 0x19d633a85b2979f) (w 0x2f4650a85531789 0xbb25e9caa5097d 0x16ca5eac5f50d2a 0x15dc2c348df91be)) (q (w 0x135402284d697af 0x2f662328492808b 0x12ea5edc8d1077d 0x141c5eec4df0942) (w 0x2f861ed87f897bf 0x15dc26f84a10089 0x15dc26f858697c7 0x2f9e49784c897cb)))) (q (q (q (w 0x2afa54dc49d1535 0x24bc2664be98c92 0x25964b28546925f 0x28225f5c5751405) (w 0x45a5f6c24b0262 0x60c2e941018202 0x2fc637783ae97df 0x12b25f9c8d10781)) (q (w 0xe5c5e24bf5893a 0x2fe620c845b17ef 0x2d5e1478b5705b1 0x944586816715ed) (w 0x100c1d64af784aa 0x494127440387f6 0x12842b94bfb8246 0x2ffe10a823097fb))) (q (q (w 0x372600cb750ce5 0x29c06e45b78b6e 0x301615a82d69807 0x301e05484250761) (w 0x302623182b711d5 0x1352543c463150d 0x302e2bd85370612 0xb4a606c14d0495)) (q (w 0x15fc5b64c0f8516 0x3046059823096db 0x1b32609c4b90771 0x28fc37a4c158f92) (w 0x305e2f689b6947f 0x306615a8b43091d 0x912554caa90d89 0x179c5f54c1b84ba)))))))) (q (q (q (q (q (q (q (w 0x1a244998c0697d7 0x2c1658282d2980f 0x307610a82b50516 0x1bd2413c8270bb5) (w 0xadc2e94c1f8d22 0x308e57486f49843 0x3ea5f9cbf30dd5 0xd5c291440d881a)) (q (w 0x309e1028c04984b 0x45c614c6450cfd 0x12fa615c78d056a 0x151a616ca2b05f6) (w 0x942461c4ab1186 0x177a617c215056e 0x15d42edc5db175a 0x30c634089ce975b))) (q (q (w 0x1a043c64c338e02 0x45c6148250986b 0x30e610a86a8986f 0x12fa61dc1d70a49) (w 0xadc1684c3d8942 0x29d61478a74987f 0x16ca620c1d50a49 0x1aac2a54c438516)) (q (w 0x311e145822e988b 0xb4a494c9290bad 0x11942474c498556 0x31360b8819a9897) (w 0x2ba2627c2051665 0x41c1694ae98556 0x53405d824698a3 0x7460e8815498a7)))) (q (q (q (w 0x12fa62ac2a30491 0x2bc06e4c57876e 0x316e476825298b3 0x4c00680170dad) (w 0x7b41d24c5d90b2 0x53410f824298bf 0x318e2bd84d498c3 0x31961a883fb0659)) (q (w 0x319e16082c712dd 0x181a634c03702a9 0x2b12635c0a3016a 0x5c38e4c6d8846) (w 0x31be3bd800d0026 0x234446988ed04a1 0x75413881b898e3 0x1b02639c5c50b82))) (q (q (w 0xe441d682510d02 0x130628f84c098eb 0xe8a28fc363060d 0x1e9263bc2b708c6) (w 0x2bec32a88d30e9a 0x1e9263cc123040a 0x49462347a58f1a 0x28e445c4c7b8242)) (q (w 0x31fe4778c7d8cfe 0x25f6104897d1509 0x1f2a640c2b512d5 0x108c5e24c8387e6) (w 0x2bea642c4650722 0x285257dc65f040a 0x21a643c42b0522 0x2e0c06e4c8986fa))))) (q (q (q (q (w 0x26064c084cc9707 0x22f2645c5070959 0xefa45ec42508d6 0x16407149439286) (w 0x19f437e84ca991b 0x91a647c9cf0a52 0x4943d24c918ae2 0x324e1f687ca8f4b)) (q (w 0x30c43664c958fd2 0x1fc41c88463077e 0xf9c3e985750f9e 0x1f2c27883db1342) (w 0x32543eb81250246 0x320e64187629863 0x1f0264bc1510445 0x1fa46188c7998f2))) (q (q (w 0x32661be84929863 0x30c661885e70fd1 0x49c0928123191d 0x326e1ed87ca991f) (w 0x1d142eb84630fa6 0x49409189cf0d02 0x273e15b8c950fae 0xadc09281231599)) (q (w 0x149c5f18b3f0a82 0x48e64a87d7139e 0x48c37a868117f5 0x323c3ef87e9056e) (w 0x174a091cc310fe2 0xbea3efc2b713fe 0x2b3601689cf86ae 0x2a2a59fc68104a5)))) (q (q (q (w 0x17ac2c34bfb8132 0x2bec37a4c318aea 0x1f043ed8509095a 0x49c09084f109d6) (w 0x1f063e581230fda 0x1bd43e5c6810f49 0x4840938509095a 0x2f4a093c1230fda)) (q (w 0xeb41d5809905c6 0x2bec3e586c095f7 0x326c3e984230722 0x1f5c09187ed0f82) (w 0x1f6c0a6825b1926 0x2a9430447c1824e 0x374070809900a2 0x1f8c3d2867f0c62))) (q (q (w 0x1d8c0a6825b0246 0x1f6c3e087cf07d6 0x118c2e84123824e 0x48c63c41278b16) (w 0x1f0621188f28247 0xc52091c1230fd1 0x1f6e26b87cb86f2 0x48c3e2897f18f5)) (q (w 0x23ce17883b88fc7 0x19e257dc9bf0ca9 0x263a3f1c7a50fc6 0x31e62c5871b0e56) (w 0x2574498c9310f49 0x31ee09187c50242 0x148a4d2c27d1349 0x8ba0ebc35d03ae)))))) (q (q (q (q (q (w 0x108459d497592ea 0x1fa463d8c829677 0x1f1456e8c8298f7 0x16544ba4add8246) (w 0x1e142278c770fe2 0x28e43a280dd014e 0x19fc340897f0c62 0x48409287a50cf2)) (q (w 0x31ec3e781230f8a 0xfac3b187e30fda 0x324c3eb8c7b0f9e 0x30243a28c768243) (w 0x179c3f887a50d02 0x1f5c3f187ed0242 0x113c2e241219926 0x48609087e88247))) (q (q (w 0x10da092c2bd05a5 0x260c1d64763868e 0x4841e987d28f0b 0x1e9621183a08243) (w 0x2b743e747c58516 0xbea090c9310242 0x60c32d4037806e 0x48609087e88307)) (q (w 0x1c608e838d00e1 0x1123e7c35d1875 0x15dc5fe40458aee 0x1f5e27b8c648fa7) (w 0x2d623f1c25918a5 0x165459547e9885a 0x1c0e27b87028fdb 0x2b0a3f8c347170d)))) (q (q (q (w 0x10b450c49318406 0x13642b084dc92eb 0x137611087e289b3 0xd223f1c5e70fd9) (w 0x1ac3ac4349885a 0x18441a47ed9012 0x108419649839012 0x12745194a19882e)) (q (w 0x4840528b2e9467 0x2d942b48c129587 0xa8c22785c50b92 0x5c55e4add819a) (w 0x74c61283b8957b 0x25ec5b285c90ad2 0x15a622780cd0546 0x2cae0b08215167d))) (q (q (w 0x2cbe0b0821515f5 0x2cac37a85410959 0x58459781851657 0x2cbe5798139093a) (w 0x5840c28b2b15e5 0x127c38d4b2b893a 0x2cfe09f8232893f 0x27f25c3c12117a9)) (q (w 0x2407d4bd58bd2 0x262f18157021e 0x2ff62cb844112f5 0x304e46988d118b5) (w 0x44606e81111171 0x93a61dc4ed032d 0x132a629c26704d2 0x220c5b84a2f945e))))) (q (q (q (q (w 0x96612c8bbc96e3 0x1b4e33086d308ed 0x2d325dec50b0955 0xc5c1dc4b4d819e) (w 0xe7c1e64c5b969a 0x10741d543cd8afa 0x4843038b87065a 0x31ee10e825298cb)) (q (w 0x24cc21684110755 0x79429a441191ba 0x17d431280b683cb 0x119443740b78242) (w 0x118c3df462588d6 0x1362312c6250f5e 0x10ac3cf4c838a72 0x11d416483a2991f))) (q (q (w 0x19d633a8bf49927 0x1c0a64ac5e713f9 0x1c0e2a3854d0382 0x12b41a7850d12dd) (w 0xefa1a7c121095e 0x1a941834c9b88de 0x11b4238896e993b 0x2b7c39b4c9f8242)) (q (w 0x32862b683b895bf 0x328e2498347091d 0x572075c12101d5 0x4842fa415d8242) (w 0x17e609085f88beb 0x181a077c12101dd 0x48454746078242 0x180e0908602951f)))) (q (q (q (w 0x19a24d7c121135d 0x48454e46698242 0x18860908620953b 0x2d720d2c1210349) (w 0x4844b74b5d8242 0x28160908a0492df 0x2e3a14bc121052d 0x4845b14b8f8242)) (q (w 0x16090800496c7 0x2bda5cbc121172d 0x4846334af78242 0x4860908c6a98cf) (w 0xaf4235841314ad 0x180c329816a98d7 0x329e33286d0994b 0x3cc08b4ca98ec6))) (q (q (w 0x1b3c07f87630146 0xd9c19686230c7a 0x13e424784931946 0x1a3c49c86870c82) (w 0x1b3e30189ae81ff 0x164c63580ff05a5 0x175c45a89a90baa 0x295a07fc46b057a)) (q (w 0x2e043a24763815e 0x3fe15e80ff116b 0x16e02d85f50c2d 0x2a3c4d786370231) (w 0x15d464a41198c06 0x116c20b8baa8c2f 0x15d42bb88928c6f 0x31ae05481109703))))))) (q (q (q (q (q (q (w 0x5c00680130e3d 0x181c1964cab90ee 0x299e2318a66995b 0xb4c16c82ad1409) (w 0xa4110871c995f 0x156426540298486 0x32c634086f704a6 0x1c72659c1390465)) (q (w 0x13a429f819d00d2 0x6740158196996b 0x133c2aa8174996f 0x133e0958a7882eb) (w 0x6c41534a7989b2 0xc4c26d4cb9834e 0x2afa65dc57f02e2 0x304265ec46108b6))) (q (q (w 0x33c1dc4c118512 0x614507873e819f 0x162c29481610ba6 0x330623a83be997f) (w 0x330e27f85050b85 0xcd425d80370979 0xc5201bc50309fe 0x13c26a404b8096)) (q (w 0x13e281850109ae 0xcd655f8693060d 0x952662c1611461 0x162c4724cc782c2) (w 0x332e29484d09993 0x25ba666c4eb0979 0x15d42ee4ccf8a22 0x1bdc5974cd1913e)))) (q (q (q (w 0x28fc2564cd38caa 0x2efe2318bbe947f 0x136266ac3e7108d 0x181c64e4cd785fe) (w 0x12f463484ba993b 0x140c27f81ad18d3 0x6b4274820e99b3 0x9f41244cdb8366)) (q (w 0x2e162318b8499bb 0x337e2318c090785 0x6cc670c1ad041d 0x336e66d884699c7) (w 0x6cc44189490979 0x252628184ff036e 0x21dc66d8045112d 0xf0266dc5030a02))) (q (q (w 0xfb418a4ce59632 0x13c26a8ce787ae 0x140444b857709ce 0x336c67185030676) (w 0x338e15a87b899b7 0x33a625682e90281 0x14042f382cb0c59 0x33ae2ba81b70366)) (q (w 0x2d4c22d81e712dd 0x1ccc16b848f0a92 0x1bc434486dd0e22 0x66c09884ad1696) (w 0x211c1ed806b10d2 0x142438a897506fe 0x24c412d8949093a 0x7e427a8279103e))))) (q (q (q (q (w 0x6cc1088cdb111a 0x335442c8423035a 0x79e44b8ceb1136 0x1dec66dc3f3108d) (w 0x4420f3c89703ce 0xb2c2ee4ced815e 0x79c43b85eb19df 0x6dc0d985010a0a)) (q (w 0x211a0f3c8970aea 0x33ce44b8cf187da 0x33d643483db108d 0x33de43b81f9170a) (w 0x33e613f82870cd1 0x79c44f8cf319ed 0x30c15441e7912e 0x6dc0d68243048e))) (q (q (w 0x33ee147896e99ef 0x83a4e1c3031385 0x79e0d981ad03ce 0x2a7267ec4f1108d) (w 0x10742d54cff8c92 0x33f41074d018b1a 0x79c0d981ad112e 0x83e2b2824283cf)) (q (w 0x1ee2681c52d12dd 0x227c3ce82b7117a 0x26444b8ceb0546 0x34162ff877a917b) (w 0x6440fc88bd19ee 0x9f404c81e7031a 0xfac68242398472 0x225c0fc823910b2)))) (q (q (q (w 0x255211cc27d0132 0x90c109815903f2 0x63467988770472 0x8e667181e70322) (w 0x237444d89c510b1 0x227c3448ceb19aa 0x5640fc8a2105b2 0x9f467988771292)) (q (w 0x8e412382130496 0x79c0c9818d0322 0x2e7444f418d912e 0x9f414582b71136) (w 0x7e427f82d905ae 0x19dc3dc4191912e 0x79c0ac868711a6 0x207c0c8818d103e))) (q (q (w 0x6360d98ce1031a 0x64628184ff0979 0x6dc0d9857519dd 0x2b820c9c5050a02) (w 0x13e2bb84d7009e 0x1124446804510ed 0x201c40f82a7198a 0x14040d6825f04ba)) (q (w 0x21a20d6c503036e 0x14a42eb846307b6 0x140c022888d108e 0x2a406e41b78a02) (w 0x110c22488590f3a 0x6b43bd81b710ee 0x1a2c46988f506e2 0x330c13e82d30d0e)))))) (q (q (q (q (q (w 0xadc28284ff0b82 0x64e44d8193113e 0x4e45fa89a7165d 0x6cc280804e835b) (w 0x26f4477404f8a06 0xaac15b8cd08367 0x6cc0dbc5010a0a 0x64c12d881f0516)) (q (w 0x79e10283c48327 0x13c446823982c2 0x64e0db8193100e 0x22e4221ccd510b1) (w 0x118c093873f0d8e 0x15e444f88690a52 0x118c43446778aea 0x15d42bc8a43113e))) (q (q (w 0x17042c3827d082a 0x64c27f85051986 0x19dc2c341b7836e 0x11444681b71136) (w 0x64e0c985010a06 0x64c0dbccf110ed 0x23b43ee85d68327 0x19de23182b71812)) (q (w 0x114446879d8a52 0x179c44f85030a02 0x1ee60c985ed10ee 0x33d245ec20312dd) (w 0x142c38a47b98f72 0x121c3dc85ee92ab 0x1a0447749a78326 0x26f615b8cc90e8a)))) (q (q (q (w 0x140426b81591499 0x4c40cf49c58a06 0x1b2c3ab8bf500d6 0x237c3988847070a) (w 0x335442c84230b66 0x13d428489c1100e 0x22343dc889b031a 0x21dc28185011772)) (q (w 0x278a0c6c1930bd6 0x201c098820502c2 0x63444189490322 0x140c2808bb9111a) (w 0x2645f68678831b 0x2ada3abcc7504a2 0x2f1239cc2130e72 0x14141c88757158e))) (q (q (w 0x1ce467a84230a02 0x17ac43b85750846 0x226c284818d04fa 0x63622181930f72) (w 0x1b7416b8ac711b5 0xeac36089330d22 0x108c1ed88690722 0x81466a8859006e)) (q (w 0x252425d880705c6 0x13fc282818d1106 0x140c28087b91136 0x64c2f588770aea) (w 0x207c35f8442806f 0x1dec3dc889b006e 0x64c2f5887719b6 0x280201bc1b7134e))))) (q (q (q (q (w 0x302466f88ed098e 0x63615b867708c6 0x11645768427169d 0x14ac2f2866912de) (w 0x1c4c5fc82ab0566 0x584147828303ce 0x201c03d89c1040a 0x160427a850504b6)) (q (w 0x1dec2f58877006e 0x223424e84a319b6 0x142428185011772 0x6de3dc889b0326) (w 0x2744698b41172d 0x163c343813f027a 0x296c169893d14ae 0x207c145821519c6))) (q (q (w 0x226c27a8509036e 0x14045dc888d0f72 0x6de66d877b0a06 0x201c0b08ce303cd) (w 0x2ee4446803704b6 0x24f20f3c5030a02 0x207c145821519c6 0x220c0c8813103ce)) (q (w 0x6de3dc889b036e 0xadc44682051995 0x226c12d804f100e 0x6dc44f80370f72) (w 0x110e4de888c83cf 0x263c39b8681138a 0x16040f3881f0516 0x6dc44f858b006e)))) (q (q (w 0x79e0c987b91136 0xadc4468205197d 0x226c12d804f100e 0x6dc44f80370f72) (w 0x79c44181910262 0x63c26b8442809f 0x644027881f19b2 0x6dc44f81e71106)) (w 0x1ee444d80370b02 0xde28185010326 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(4,37887460549781589250162963966414004372),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,959366236432547868),(20,465521072037465284897932361752),(25,8412562077158187901096),(27,16712032488),(34,9187550532977523703905),(37,963883583378350217),(45,1475820599486753849348),(49,75264709141079201391853694),(55,3394583760615021871124),(56,8301940153461960220805),(61,8412530502476195242009),(63,176478126571600),(72,15975249690491451768851),(73,12081062043),(75,8560320698774472663204),(91,15717068780756244143063044),(99,175936893616188),(103,8117526774614708363397),(104,954848893111279751),(106,14362534021),(109,187468410421256),(117,262466865186095392525568417819),(118,3137893),(119,32039670540121858879045636),(123,66497856896835771314626700),(124,9224371956933029240979),(127,572010483016966175),(128,86441664509200697687007261),(133,85837127758382136922685460),(134,66498963579883003948712076),(136,423386199433093140),(138,16644759636),(140,26125523834746536820795821625596443344577140670468),(144,1842018980395655174),(145,9445872513898264363165),(146,175930383761439),(147,14093884498193632993367),(160,10773132750418941878276),(161,10773348923201055662084),(162,10773348927599370608644),(170,810742502202318980),(171,1026915284316102788),(174,262474420308376188456381071364),(181,10847144907794660253702),(186,562997787881807901),(187,126455515504774),(189,8620910554218544978298013603348521),(192,2810153),(193,1616862093402497118),(198,572024229798355031),(202,6936791021115222950025),(210,1806001728584532012),(214,486445391383273513),(217,4161241141),(218,1747442840008957956),(232,810740302977540228),(235,15906668685),(236,139654017458350),(239,1288081173763186719),(240,815249400095285269),(242,13503584176538181550119),(247,19931537416),(248,1720444884831887391),(259,3984933591627522580497),(263,1112492474403037348),(273,9335097462319832473764),(274,102266662445202),(284,6912720937),(299,3800421137436423733286),(300,6936791021115223023769),(310,1117010913477271645),(313,154487692648530),(314,1261059028659249177),(316,563000536660877337),(317,139654017376430),(331,307041168527758110209454997532),(336,9335106447525834768546),(338,9335106447525364908189),(353,14093884496543291498527),(365,887298196832829572),(366,896305396087570564),(367,981902380739747986),(368,124804368744580),(379,12618527818946253086804),(381,954875284611965060),(382,1026937276964839556),(386,1468220762757849127),(394,963883583378350214),(396,1603340847750209572),(406,1837526928123871308),(408,923326993851793540),(410,32040297760945562395926534),(411,932334193106534532),(414,986377388634980484),(416,119860593524899),(420,14021056788617746849869),(421,1860056472475123774),(423,7220800292717316084018185115123748),(425,107605761626495690282967060),(440,3449113),(442,12544348966810663755801),(449,1585320401323008017),(464,4612100396326377136148),(465,14094852773211955454014),(466,139654017433774),(482,4161142822),(485,136341992185864),(486,9408839397120100843670),(513,1531276106215890964),(517,139654688678014),(518,122608030015634),(520,15385147574503101579341),(521,1720444882952634419),(555,14056905428455328612372),(558,14610393321811267543116),(572,311992929939422362203222278174),(584,1661881595122647120),(591,124836643967869845626306610),(594,1022576255403432186992226877477),(608,8449626711987856973988),(615,8634116660276118233255),(616,4686036005155565453360),(617,216195324652494856),(620,1071984270166769830),(622,1031423831812808851),(652,13429788191944442740780),(655,1468229559052197894),(657,130307430383788),(658,138554371571884),(666,13503584176538181550126),(670,131407076245678),(671,8523301086745796616327),(674,1585326998728441905),(686,1927607717301207090),(692,9445872501803636400285),(720,1144052860663316666),(722,114861087508179586625601596),(728,114852565098902885036040252),(730,34087410802696),(731,414377899525873684),(733,12544222866021097775172),(743,195720251220004),(749,77380661420849021262217422),(752,1139542110049312935),(753,125355601207437),(762,213856219611140),(763,1612349146651058246),(764,216055242866692),(765,9482747975546707083364),(766,21542150152),(767,32988570263572),(768,15237379927543069704211),(769,222652312633348),(770,2548009),(771,224851335888900),(772,623997044066210344282984095880),(773,15385147558008749203476),(774,34088081891348),(775,1878069772278399068),(776,176478864670768),(777,117656267702335),(778,270245118056013844),(779,1148557009912447198),(780,13135477955746092007460),(781,3481873),(782,3547409),(783,15384953880132746117139),(784,1769972931565568044),(785,1751958535203831884),(786,139652338819167),(790,9445881522749001547966),(792,3514649),(793,3547417),(794,3186971),(795,3579078225700204462100),(797,3318043),(798,3350811),(799,3416349),(800,3383583),(801,13209454080476299665487),(802,3514655),(803,3547423),(804,3252517),(806,3350821),(808,3252519),(812,139654687866976),(813,1720444884832018526),(815,3547433),(816,1769972933713313868),(817,12544348966810663755796),(818,1806001730732277836),(819,1121523316177813670),(820,1842030525603495980),(822,436900846740570182),(823,22884630576),(826,37782916823603376103587876),(827,69826371133527),(829,846776246755033235),(832,3547447),(833,34088081891336),(834,80273342496875),(840,3547457),(841,3252551),(843,32040223973969267557703684),(844,3285317),(847,3285319),(848,3318087),(849,1824016129241759820),(851,756685010740740136),(852,1878068121400131634),(853,3481969),(854,1945622115810689074),(855,1026900988382969956),(856,109960961769604),(860,2810177),(861,27917778992),(863,563003285439946777),(865,423388948346871828),(867,3449175),(869,3449189),(871,32038674249289996760563716),(873,311992929976338370547801489438),(875,954843394345042004),(879,32988570263560),(881,436899746759016496),(882,1134987379439861884),(884,1143994578694602878),(886,15385071001765033975876),(887,1535786853340037188),(888,3481957),(891,3383655),(893,3449191),(894,3481959),(897,911161349673182041492402323532),(899,3023201),(900,963850593599782998),(905,4058770141607283261478),(906,486442092244631600),(907,1035908187637710950),(909,1860053722890649650),(910,684627416702812184),(911,1008886589873487968),(912,810728206269186100),(913,657604719426961424),(914,138551888150589),(915,940903649198873063455611125820),(916,29140279615517),(918,29058342932),(919,13134568224770857803817),(925,15385039458423552778281),(932,68915560935102388437680265),(933,136354073264332),(934,20804059167),(937,20871061524),(945,3136225748696426758169),(949,68726255165481),(962,1391662868097286164),(966,20804157471),(974,69825901371479),(978,4612122914324513988628),(992,12544348973408069525524),(994,563003285439946772),(996,29058646066),(997,1076477972109123718),(999,16913375373),(1001,9224493560170953719986),(1003,1837528577726980174),(1005,4990047236500344315685013342699654),(1006,25703202866),(1007,170982581944430),(1009,1148557009912176828),(1011,9445872513899875238061),(1012,1878069770868924493),(1014,1117003217700716560),(1016,4612235513113841639501),(1019,9445872513899271258316),(1031,8449437547607555735699),(1043,9445881521099733975226),(1044,9445881522749001416890),(1045,14942340133497879494687),(1046,1638463),(1047,32988905857044),(1048,572008835561726014),(1049,1914089222039158820),(1050,136349240836228),(1051,1391679912071176228),(1052,210015244501051),(1107,21475328031),(1108,12618036870511105556559),(1109,141304157438079),(1110,76473782579684614330622005),(1111,1540401502702059558),(1112,2892057),(1113,6936804533563372576901),(1114,25703202876),(1115,1720444885033213983),(1116,188022797295701),(1117,436895897260105753),(1118,32039854985043497118474286),(1119,69823140833611887920095368),(1120,3416421),(1121,4058770140507771895876),(1122,154487692648518),(1123,423386198426460168),(1124,3579060201952221798408),(1125,1540284404713701407),(1126,11363577188362316300313),(1127,1387155418501259289),(1128,3383639),(1129,3383607),(1130,2547993),(1131,34088216109076),(1132,46733405364249),(1133,1585335794821480533),(1134,3416445),(1135,4612172460519632535612),(1136,4612235516962065334364),(1137,20805312550),(1138,1720444884832018494),(1139,20804755518),(1140,27717001310),(1141,188574767759422),(1142,188022797295667),(1143,20804255797),(1144,1153061709319864540),(1145,8449599694789079015572),(1146,3383679),(1147,3137917),(1148,4686035995259021262879),(1149,188022327517254),(1150,572004987136622623),(1151,4612235518062315143248),(1152,11363464594523139842073),(1153,1387154318519672857),(1154,1148557009912430812),(1155,136901277941812),(1156,12080283700),(1157,16711360596),(1158,688152),(1159,136899398893592),(1160,16711360608),(1161,16644841625),(1162,16644251744),(1163,1253472),(1164,136899398991896),(1165,786456),(1166,37783433251362199170162708),(1167,69824827531295),(1168,34087410802708),(1169,1153061709319733436),(1170,2892119),(1171,4686022494356415168604),(1172,4685968444013859700798),(1173,101715093651496),(1174,1044961022799618212),(1175,1544791303614152742),(1176,8389361709),(1177,3416405),(1178,1589821251701587988),(1179,74357498236005668642955430),(1180,3514721),(1181,2892097),(1183,169878707732528),(1184,38388006850642804537008153),(1185,14094852773213029253207),(1186,28723101744),(1187,1153061709319864508),(1189,210015244730462),(1190,1711436586065690677),(1191,1148557008301686972),(1192,2629943),(1193,176475777417254),(1194,3726679202636088582192),(1195,12819218605),(1196,1112492474403037332),(1197,12080848948),(1198,1387155418031357977),(1199,20804149295),(1200,436900847076171846),(1201,1144051209650290712),(1202,210563859578960),(1203,3023207),(1204,1153060608666992819),(1205,20871364656),(1206,9408965512753543889007),(1207,32039854985043497118449708),(1208,846777897163325587),(1209,69827377725500),(1210,4612140935871527002189),(1211,136903493222440),(1212,21476384816),(1213,9445872513898734067869),(1214,53332622688273),(1215,3416373),(1216,3800470679781909250086),(1217,9150490364358582894632),(1218,1535756613347213332),(1219,25692699239112873404039188),(1220,3136315825087020564500),(1221,13490135126),(1222,1253462),(1223,1711436586065633340),(1224,30528992889958886600376340),(1225,9334881263146218266772),(1226,391859901523271705),(1227,3137857),(1228,454896551270359060),(1229,3514709),(1230,1148557009912398008),(1231,9297843613625530097688),(1232,9445854497302006636713),(1233,1044936279962443912),(1234,1153060607592603709),(1236,1720444883154198590),(1237,9335052421375286984858),(1238,136903493484630),(1239,1819512527466643500),(1240,1148557008301629628),(1241,4612176960270029594628),(1242,76171071437359852419358856),(1243,9445872513899069612189),(1244,828761847171096613),(1245,4686022494357153366064),(1246,69827377815605),(1247,27716370470),(1248,4612163455519736430633),(1249,13209409044479287279623),(1251,210015244755038),(1252,21475328041),(1253,21476286524),(1254,196270208417840),(1255,1067469673342738564),(1256,27649359932),(1257,28723085343),(1258,2810165),(1259,3121473),(1260,175929175973948),(1261,1711436584052219964),(1262,3726512548007385571366),(1263,21475328017),(1264,1607835650211070020),(1266,14227767359),(1267,4058770140507771633700),(1268,8560320698775009566884),(1269,3481897),(1270,170979897262150),(1271,1148555905367113890),(1272,1333156202632519718),(1273,175930249445405),(1274,3137879),(1275,1724930340168548422),(1276,175925417607197),(1277,572010484359102495),(1278,9445881522749001547998),(1279,3137847),(1281,9445881522749001416894),(1282,1819512527466668073),(1283,76170960756909156876255428),(1284,15385147566807594008612),(1285,414379000178352148),(1286,1715922041267961924),(1287,3449129),(1288,77380587620352029118365877),(1289,28723101734),(1290,4612235510914550038588),(1291,169328817643556),(1292,15053020599040051159118),(1293,20804231206),(1294,136903493091352),(1295,12618144956902162448454),(1297,810733700538114069),(1298,109413085282471),(1299,9335097462319832735940),(1300,21475876912),(1301,9335097462319832735908),(1302,11363577184513824161817),(1303,13209264933140576059430),(1304,170428463489062),(1305,13134545706772720951337),(1306,572003885477257241),(1307,1612356293946564678),(1308,3514711),(1309,1927609368179417180),(1310,109957673115735),(1311,32644723813277031559643172),(1312,846777897163399315),(1313,436900847075967036),(1314,2433305),(1315,10920927384338698674214),(1316,3579091739247999860806),(1317,1387177410411536409),(1318,170432825565222),(1319,9335160511064878760114),(1320,12544222866021097578525),(1321,1387177408264028180),(1322,6936804533563037032601),(1323,279256165802983444),(1324,68723637919764),(1325,563017030878871612),(1326,1130506872912519316),(1327,8560320698775009263749),(1328,391859901523238932),(1329,9076843046387409543207),(1330,188022327394355),(1331,1724948482781536341),(1332,21475344425),(1333,563017030878797872),(1334,136903560699990),(1335,136903559659604),(1336,23018749990),(1337,1035945576267300947),(1338,208915598884909),(1339,1711436586065240109),(1340,589330189420618157237992784041),(1341,139654688579710),(1342,238045945298952),(1343,103366442524835),(1344,18791604249),(1345,609136625549340423124380074134),(1346,193520556818449),(1347,12987079838376353505309),(1348,228712445124700),(1349,4706086072895540145821421006397460),(1350,114860497212360430753120276),(1351,218254266122244),(1352,2531609),(1353,202326179414064),(1354,572025877991956511),(1355,3547445),(1356,1711436586065633372),(1357,1603350193733673028),(1358,1783483730447679532),(1359,4685909894469455069254),(1360,1022420481855627428),(1361,9408965512754617892927),(1362,1022418282630906004),(1363,125357748363373),(1364,1544794052594778180),(1365,1585328098240086065),(1366,228705801437264),(1367,153934379556881),(1368,37783433354950489835978772),(1369,1711436585126035539),(1370,15200680126069894455316),(1371,4612172457770383466516),(1372,27917492244),(1373,25568682004),(1374,8634058124478226407589),(1375,1783483732595425356),(1376,8633927506343123763357),(1377,1823973793681547270),(1378,15385147558010427047996),(1380,1135011021691650204),(1381,1333121018595975206),(1382,1067469673342738569),(1383,900805693085523989),(1384,391858252256002086),(1385,572017632124321840),(1386,810701265616691252),(1387,157236471259150),(1388,22884327444),(1389,414377900465397780),(1390,9445872502353392214173),(1391,209461126332464),(1393,210560637960240),(1394,572024228724490271),(1395,11438134387408771989627),(1396,29059702832),(1397,1612358492500041769),(1398,1837526928593731665),(1399,1657385142790520909),(1400,1261023840260128773),(1401,1612349146651205673),(1402,1585320401255964703),(1403,93695662193782236897132548),(1404,24696938544),(1405,19931742246),(1406,1612345298226036777),(1407,153937332346899),(1408,887303695062114436),(1409,27716468786),(1410,4161241138),(1411,572010485097603134),(1412,9445881522749001547871),(1413,1531277205727518788),(1414,20804255763),(1415,1585336894333083733),(1416,8254898236),(1417,1153060605445120093),(1418,130307430523052),(1419,9408956492909435797708),(1420,20804427838),(1421,414377899123220500),(1422,846776247694557221),(1423,2031679),(1424,1153060607593251003),(1425,21476868144),(1426,16644038719),(1427,136347965464671),(1428,16644759765),(1429,108209781791927237704228900),(1430,16644743254),(1432,1612358492500041798),(1433,29058629680),(1434,170432557203494),(1435,170427658084359),(1436,1144034165945630846),(1437,193520556744781),(1438,153934379556871),(1439,11363649242107861958661),(1440,170431214927919),(1441,194072325898302),(1442,1585335794821406800),(1443,208924121587772),(1444,1711437685778587708),(1445,15385147562959034818596),(1446,7859209291242790887558),(1448,208915598762076),(1449,208915598639163),(1450,74960337607122626161082516),(1451,1711543788650594349),(1452,15385147562958699274317),(1453,1261054627659587589),(1454,6896281739058667973788143892611076),(1455,170431214927879),(1456,1603340847884836932),(1457,20605184100368234123130370946324545540),(1458,77380587498732848476881044),(1459,210015244607582),(1460,1603340847750348851),(1461,13134536697925876686916),(1462,8781695141208057897161),(1463,175930249535519),(1464,1026940575633997924),(1465,10920927381589449711621),(1466,28789907476),(1467,1771072098453726330888),(1468,1026937276494618756),(1469,1720444884026376251),(1470,981902380337037398),(1471,9408947493957323702462),(1472,136905774579814),(1473,34088887197716),(1474,69825498636336),(1475,3689691126247949647876),(1476,1612345298226110505),(1477,238047019081735),(1478,633901773896478182336214310997),(1479,1788082989398564889),(1480,2941239),(1481,14942434715138039472204),(1482,1589840494832894014),(1483,6287809451552326234636451158573060),(1484,176478126587996),(1485,1612345298024800335),(1486,1148557009912430780),(1487,8560118005444689321993),(1488,18858631262),(1489,74357498236005667501834374),(1490,56629009973289),(1491,56628070391839),(1492,1711471770639106140),(1493,3579091739247865643028),(1494,77380661420850670529659086),(1495,77078356174455572153204908),(1496,3221536799),(1497,572017632325533727),(1498,828761849185075237),(1499,1585320400517718047),(1500,9408961004756541432034),(1501,21475876924),(1502,1603336999258398788),(1503,38388006945228294799941680),(1504,619044376919506660841263349906),(1505,188573627023440),(1506,436900847076171858),(1507,1657384043010195473),(1508,436899747228958751),(1509,59380138213393),(1510,1720444883556876350),(1511,1720444883556900895),(1512,4612122919274464075836),(1513,70126147029240945290018964),(1514,9408979023553500029150),(1515,1153058409375654072),(1516,1585320400987488287),(1517,227055460081746),(1518,1121526065091354820),(1519,1121523316177797229),(1520,136903627440168),(1521,1121527164602982497),(1522,1153058409308528824),(1523,1544795152240623686),(1524,1319612970976264268),(1525,1148557009912316094),(1527,1616862093402554430),(1528,32644723813297375276466196),(1529,196268664700998),(1530,1603340847884836900),(1531,436900847076204631),(1532,68725987041367),(1533,4706086072895540253909463344054357),(1534,1153060607526084765),(1535,169328817643540),(1536,20736843796),(1537,153935184896025),(1538,21475229727),(1539,11843246591219194896409),(1540,188574767784023),(1541,9408884439714182586569),(1542,8449455563656138137748),(1543,175930249560117),(1544,1387155418031472669),(1545,227055460081702),(1546,23018848306),(1547,9335178538108174377117),(1548,572010485298987039),(1549,9187325324955051303060),(1550,8389042207),(1551,2924865),(1552,210015244730478),(1553,23958372400),(1554,130307430326444),(1555,21475172383),(1556,2547999),(1557,51680402202650),(1558,626467786025566783427505848452),(1559,20804788277),(1560,1148554809748234424),(1561,197370860421158),(1562,29058547743),(1563,423372453188984858),(1564,1878068121400131637),(1565,75264081708555524902273188),(1566,1044962122512498852),(1567,175930383761456),(1568,138554371571901),(1569,1711436585126035509),(1570,1914090322020401200),(1571,1387177408264028196),(1572,21476401212),(1573,1585320401323089951),(1574,70126220762165797121491079),(1575,29058629673),(1576,1441203012210237461),(1577,170428396429350),(1578,9334867750697129189524),(1579,8560320698775009263765),(1580,153937332576281),(1581,544758000333999643855835906182),(1582,981901280825409620),(1583,139654017433777),(1584,8449455565305607004329),(1585,9408911461862038323398),(1586,462804790350093481308337013247422022860804),(1587,38387305887874955239481388),(1588,71335183677961894102401192),(1589,423386199433125913),(1590,15385147560759206117436),(1591,981897982155882520),(1592,227055460081726),(1593,633901773896631326170330546338),(1595,1720563082667499607),(1596,38388006913700347622424626),(1597,20804059155),(1598,170980367065173),(1599,423386199433396277),(1600,20871249951),(1601,9408884439712303276198),(1602,563003285574426655),(1603,563017030140936221),(1604,6493907013966452818001),(1605,1603411766250586148),(1606,1261030437329993745),(1607,1116978477884252253),(1608,950360688592978068),(1609,1720563082667417631),(1610,9408979025203304448222),(1611,9335097462319832539309),(1612,193528073035870),(1613,1540281106178916383),(1614,3763487110841554223108),(1615,314468810017979606455237853228),(1616,1022438075987951764),(1617,193520556818509),(1618,30829305680793252013326340),(1619,1571814550109012044),(1620,2515281262251981731508037960171548),(1621,1008926177124515936),(1622,32039854985043494433767428),(1623,1819630178432155689),(1624,1950285695185379366),(1625,11363649242107862130708),(1626,4685734325956410308188818986123288),(1627,8560118009301034123397),(1628,103915929854108),(1629,8560329705974398263431),(1630,14610298741271156154444),(1632,1540300897388216351),(1633,140754468823228),(1634,1396172513494868009),(1635,170431215026217),(1636,1720444885033345086),(1637,4686036001307274756144),(1638,9187541524128665772196),(1639,309517956961044677848734318638),(1641,1337625720956297257),(1643,1071984270166507591),(1646,815249400095998013),(1650,1540401502702059582),(1651,1121520016099434630),(1652,59156568543458600110515297896762802216),(1654,423386199433322521),(1660,1842030525804879918),(1661,309517049676330112222100930606),(1662,136904970150057),(1663,1319612968828518444),(1664,1711436585126027349),(1665,274854729056008854737420501036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752868,get4 s2752868 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752868 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ccc37b86cb02f5 0x13e24e872b0e62 0x22e20bdc3910755 0xb3447241919552) (w 0x1c3c3a0898f0a92 0x1be437b86fd11ba 0x64e2c585290a12 0x6de4038cfd006d)) (q (w 0xcec0f3c4851759 0xdc2728487067e 0x2e6416c433b8a0a 0xcec44f8463067f) (w 0x330c2e0827d082a 0x6dc10284ff0a0a 0x2efc44f444390d2 0x110c44d85090676))) (q (q (w 0x139444681b7040a 0x21a401b84eb1106 0x211c1ed80370b06 0x1434285896e806f) (w 0xdc1f68876836f 0x23b43ee4037908e 0x110e4e388eb0677 0x27dc32d44f5856e)) (q (w 0x14060c98b3089ff 0x263a281c139045d 0x2b8c664450595be 0x160604e8b968a1b) (w 0x17422c1c4630785 0x502299c4670a66 0x8040c547398c96 0xac45bd4757826a)))) (q (q (q (w 0x1ee63348aec8ef7 0x201e54e815f151d 0x16aa40fc2050a9d 0x2bb2423c58d07f6) (w 0x216624784930832 0x196a434c37f12dd 0x80c16848778b16 0x2bb42494883851e)) (q (w 0xde01b8896911b 0x22ba44bc041151d 0x181a44dc041007e 0x9bc078489f8086) (w 0x22be0a084b284df 0x24f60b586210c9d 0xac615d82b1135d 0x132a208c3910821))) (q (q (w 0x23b43c649498aa2 0x109c1c149a788ca 0x270e0b489c28707 0x2716608855b14a1) (w 0x27124e3c20905ad 0x2a3a4e2ca971266 0x4d44d749e3816a 0x14c06f49f78d46)) (q (w 0x10402181889403 0xd942a64a21860e 0xc0c1e04aa986de 0x143c2a74ac78c0e) (w 0xb945b583aa95bf 0x1994368843495c3 0x2cbe28a85ac95c7 0x2bcc63d84f91959))))) (q (q (q (q (w 0xdac64e4b4f82c2 0x2e5e021818696d7 0x17425ccc15909b5 0x16b25d6c5c70b12) (w 0x13e46104bbf8b1e 0x8434b4bed89fa 0x100c1e080df06d6 0xeb41d7834d1172)) (q (w 0x5745654c758722 0x32fe144823482bb 0x11c42c584110659 0xb942dd4cc388da) (w 0x2cbe1478b2e8b77 0x1c6a5dfc283177d 0x151a668c4fd09f6 0x8d266ac36306da))) (q (q (w 0x22e266cc133050e 0x164c1614cdb91a2 0xdb42c8832c8587 0xbb22c9c5d70baa) (w 0xd3421a86d10d32 0x10b420e8abe886b 0xabc15c8a9c8bab 0xebc1a68b868d33)) (q (w 0x5841294cdf875a 0xf040208b9699c3 0xbe01781d0972f 0x9440b085cd093d) (w 0x173438d41d184a6 0x15ec29c8bd4893f 0x87424f8b0c8b9b 0x6e601b81b8893f)))) (q (q (q (w 0xa92304c0370c11 0xdc56042a5806e 0x281e01b8a069583 0x32150c0370541) (w 0xdc009400d806e 0x5e01b80168027 0x2af25eac03718e5 0xdc53c4abd806e)) (q (w 0xde01b84ce94f3 0x512267c21b0e35 0x133a0a2c185038a 0x3439044cf8b1e) (w 0x338e15989ae98e7 0x16ca675c0250d2d 0x142425949b99372 0x33be1b583348967))) (q (q (w 0x70c0a04cf182c2 0x23742848b4b0b66 0x33cc11685b299e7 0x8b646e85091696) (w 0x31ce00b801318e5 0x33ce0968129048d 0x92c552827d0e4d 0x141c5d482488e4f)) (q (w 0x2ea625f84c30ade 0x32f267ac6ab0a91 0x87c4144cf785ca 0x13bc5e94cfd8aca) (w 0x227c1e04bd3829a 0xcb415a874d161a 0x138c61e489f8da6 0x9fc14389ae89c7)))))) (q (q (q (q (q (w 0x1dcc05788169a0b 0x11cc237889e9a0f 0x33f667e82469a13 0x288c3af80b30ed1) (w 0x206405787749447 0x23ee46888fa9a17 0x2bfc056889b0c0d 0x5342714d0d81c2)) (q (w 0x343e1dd862489c7 0xc92688c2a10b89 0x32438e4d1386aa 0xef268ac75f017a) (w 0x4f41174d179472 0x6f416c4d19850e 0x7941598a309a37 0x10943d141e58a6a))) (q (q (w 0x347e0f1816a9a3b 0x1ec2690cc7b161a 0x2b43034d2388ea 0x14c42e94d25813e) (w 0x24cc24e8ae09a4f 0x53461e4d299182 0x8c40e18142987b 0x1f6c26d41c38466)) (q (w 0x1df2695c4e70fb7 0x30c2696c79f0152 0x1f3c01c4d2f89da 0x34c623287ba8073) (w 0x34ce3d180a90f01 0x34d63b080a90f05 0x34de3ca80a90ee5 0x2b8a69cc4750f75)))) (q (q (q (w 0x109449a4d3b869a 0x247249ac391150e 0xeba48ec58b0522 0x33a649988c119d2) (w 0x1644298852f069d 0x179c4914d3d8aa2 0x154424d8a8a9247 0x34fe2738bd69517)) (q (w 0x264254aca950f75 0x90c12281310132 0x8243f6819c9a83 0x1d2a6a1c17903f2) (w 0x25d45564d458876 0xdac26386d30fd2 0xdac23b4aad8a12 0x234439983c1108e))) (q (q (w 0xeba6a3c6eb0de2 0x31c26a4c39115b2 0xf026a5c8d11a12 0xdac1b2836f1786) (w 0x1fa468443658da6 0x2b446988d118e2 0x229c5c186870d12 0x1d321b7c2b50722)) (q (w 0x1a0416b80e1173e 0x31c436686870c52 0xcd25cfc2b51172 0x18a401d88d315ee) (w 0x298441a842d05d2 0x2f458d8d4901ba 0x2f0e23784730132 0x7740b4801d0d9d))))) (q (q (q (q (w 0x1d3458680e101ba 0x1a44340863305ae 0x77615a8bf50dea 0x5642568d431845) (w 0xad43c6874d0ab2 0x18c413a84b28d9f 0x19e433f88c11412 0x77444784e90d9e)) (q (w 0x2f0c08841dd8a12 0x774098824b0132 0x9f4141828f1166 0x1df43dd82b506de) (w 0x2a54243884907de 0x9d65e487ba83bb 0x2f0e21186cf8722 0x7760ee8c2390f2))) (q (q (w 0x1df4331cad90cc5 0x2b663cf83911a5a 0x25ba684c1dd1226 0x10c43674d4382ce) (w 0x342443c81dd0f3e 0x1b3e1728ae283bb 0x34263be8d2d15b5 0x2a7c36e8d290b25)) (q (w 0xadc543846314ce 0x22e22c9c4250722 0x2e0a543c4631812 0x1df413e82a31a5a) (w 0x80c1b980ea9a9b 0xb5408d81170bae 0x28e434886470e86 0xa3423a88b90d9a)))) (q (q (q (w 0x14c4570896f15c6 0x175c2a883ff0a5e 0x23043a181f10586 0x22e43628a391266) (w 0x10544a788a308ea 0x3ae43c88a10722 0xb0c2eb81311a79 0x23043a1824b03e2)) (q (w 0x1b0c3628a390132 0x20a20f8c4751172 0x1d2c291847f0356 0x251c5088439088a) (w 0x7c445185e9129e 0xad445084a301d6 0x1df2075c8790f76 0xa8c48b8d2d1706))) (q (q (w 0xad445080eb04fa 0x9ac07940eb8f76 0x286431e88a7161a 0x46c08b8bd906d2) (w 0x1a4434086470db6 0x1b344688425082e 0x3ac23288b9178a 0x7741c887bb056a)) (q (w 0x3ce54a88a281d7 0x1a1c05688d31a95 0x1eec15a88a71706 0xe4413e80f30b96) (w 0x28e463a40f38efa 0x19e433f89330c62 0x7c63c687ba83bb 0x90c04c821303ba))))))) (q (q (q (q (q (q (w 0x244c3be80f30496 0x21e4442814d085a 0x2b14171872681e7 0x2e0c344809911ba) (w 0x9f43dd82b5114e 0x2b6a161c77d029a 0xb0c12583738132 0xe4407989130efa)) (q (w 0x2f0c43c8885029a 0x77412840f381d6 0x84c451877d056e 0x90c4a780990186) (w 0xb0e22482a30496 0x245a393c529146d 0x84c1214913890e 0x2a566a68251146f))) (q (q (w 0x2a5415b82b508ed 0x10bc20f86650daa 0x34240ee8c6b06d6 0x1df43cf8391132a) (w 0x121c16189131a5a 0xb0e4508885029a 0x6e223bc2a314a9 0x109413a46d58a3a)) (q (w 0x5341c884770f3e 0x1e7c2128d0894ab 0xaac4b6870295c3 0xdac22c84890d56) (w 0x444210862f152a 0x2b6c06e81dd14c2 0x92c10780990c6e 0x228c2ca8ae10546)))) (q (q (q (w 0x1df44508391150e 0x534161887914aa 0x6e2161c8a1110a 0x3cc16142238446) (w 0x13a462640eb81d6 0x3184550822281e7 0x66c0cf81e90542 0xb0e15b8b828447)) (q (w 0x2ee24b6c3f101d5 0x1eaa52ac4e70a72 0x20fc2118a959792 0x82c0ce4c4d8722) (w 0x25b64b68c4c98c3 0x22a419689c30c0d 0x2a9452a8ac0989b 0x87c12c4d3d8496))) (q (q (w 0x212a6a5cac10372 0xd5c292496d92da 0x353e4e784bc9a9b 0x35460618ac10495) (w 0x25b607583f312d9 0xadc533ca671799 0x354e41f84631086 0x179c67e84591789)) (q (w 0x20fc3c7884d084a 0x11dc1c884e71aa6 0x17c6954cfd87e2 0x21326aac16f0336) (w 0x161c2f38d551aa6 0xa842b283f119fa 0x33cc1258aa5048e 0x28f42474cfd8776))))) (q (q (q (q (w 0x10941d689330dba 0x2641c8878f107e 0x33f667e83f108ee 0x6726aac6910e31) (w 0x135c69581ed00be 0x352c12c816f0ade 0x1f8c5d742598546 0x27864f084ae975f)) (q (w 0xa8c3c784251529 0xe446a9884d175e 0xfc441f8cfd028e 0x9626a5c0eb12da) (w 0x96627381470252 0x213421284631789 0x179c12c878f107e 0xfc46a584e70b0e))) (q (q (w 0x25b467e83910776 0xc0c303425981d6 0x164c52480b10142 0x24442318425126a) (w 0xa8c421884d0f1e 0x9642ba857712b2 0x286075896d0722 0x21343c78935107d)) (q (w 0x30c12083f1175e 0x33f40a380a10132 0x1eca050c0eb12da 0x28442040b19792) (w 0x5344d182228143 0x17c1708c2c8187 0x53426e80c300ce 0x3ac1d380a109da)))) (q (q (q (w 0x28607583f312da 0x263c15b87c90e6d 0x90644882238b16 0x90424e8c791095) (w 0x92c123827d0426 0x9665b482508483 0x80c661864d19d1 0x174c26884f50e7a)) (q (w 0x2a9c2c58529056e 0x1376421849d1096 0x9061c882410132 0x90226ec39109b9) (w 0x2c12120c84102f2 0x91c13e8213056e 0xc1c53045938496 0x2afc35886930076))) (q (q (w 0x107423880bd0192 0x2ac427a878f085a 0x212c553858b123a 0xe442c980990eda) (w 0x90612084c50142 0x9f42c9c36f0f55 0x2ac2326c4870496 0x10161b283fb080a)) (q (w 0x209a2c9c4870b25 0x169c35447c988b2 0x1f2445c86c30d8a 0x90c109856b043e) (w 0x193404c859304fa 0x212c421849d0722 0x164e42685eb0eda 0x164c2738c311099)))))) (q (q (q (q (q (w 0x28407582411082 0x2841dd83a707ea 0x26413e82c28483 0x5e426e884c8b27) (w 0x91c04c85770aea 0x210407582410aca 0x1376692832c8483 0x1c6c265824d0ba5)) (q (w 0x2fd437586f711ea 0x32722d3c49d0a52 0x9541e085eb8086 0x1bd4375868111a2) (w 0x1f2633c82508c9b 0x12b41d485591412 0x27c056864d0966 0x1bcc30c44b38722))) (q (q (w 0x11c42598b750cfe 0x162c2d382b709ea 0xb944f045a78722 0x2a3c19685d50c33) (w 0x193604f80ad1a4a 0x270c180884701ba 0x1bdc39983c11172 0x1bac378863311a2)) (q (w 0x210c24e8bf50dea 0x169c4268c3109ce 0xe443b6884b154e 0x90409880a101d6) (w 0x169e53e86cc8483 0xe9c1fa82411081 0x3522120c0a10776 0xa8c52e48278152)))) (q (q (q (w 0x264054878f182e 0x234c24f8606923b 0x11c43148303065a 0x3745308adb07f6) (w 0xba424fc3910222 0x25b60b3866892b3 0x319c2658b7b1a85 0x1e3a4d1c52908da)) (q (w 0x21342ca8c17104e 0xf0445c83011346 0x142c46886f711ea 0x26445f886b7038a) (w 0x247424e8391075e 0x210c24e849e838b 0x127e48e85ed1a7e 0x107c46988d1113d))) (q (q (w 0x298456d86290602 0x227e1c880dd0222 0x21342ca8c170f1e 0x71417282e9093e) (w 0x17b469f8843123a 0xe9c3b683f5090e 0x90405080eb0776 0x2b3425e41c59082)) (q (w 0x13b42508c3d0c12 0x7546a64241829a 0x2a9412584bf097a 0x273a0eac14d09da) (w 0xd625f84bd006a 0x14340ac81f91875 0x213415b81dd04aa 0x9f4421876d1096))))) (q (q (q (q (w 0x75404c80351542 0x53427684a31a5e 0x91a0eac3a70482 0x9062b08565006a) (w 0x26841fa85ed03a9 0x714276814d0482 0x28407583bb074e 0x2645da84b2838b)) (q (w 0x5a412b41d58a12 0x1b646a342578606 0x1bac46888b9158e 0x4c413e8bf506de) (w 0x27c0568247048a 0x127e28483910132 0x158607583ed0389 0x1d8236cc06101e5))) (q (q (w 0x108c1c889a39792 0x1dcc3bf80a11387 0x65a4e7c0a10ac2 0x11415085e103da) (w 0x2f122f0caa50496 0x27862318391084a 0x6e401b81ed1969 0x15bc10f8221008a)) (q (w 0x27843af82a3048a 0x13c404c85e1028e 0xbf445f45e18eca 0x7b462f81d9065e) (w 0x5c429f830f09b2 0x34544b841d980c2 0xa8c45981d90e3a 0xe9c2f089350ebe)))) (q (q (q (w 0x299a17ec5cb09e2 0xbf43bb82b708c6 0x15d42f389a085fb 0x273c17e87810bc3) (w 0x71427880a10ee6 0x6e217ec56101d6 0x914125821f028e 0x2c324b8cac1117f)) (q (w 0x273e3038b750cfe 0x350435b82130949 0xba41d7899117e2 0xe44216832d139e) (w 0xadc47e87b0894b 0x158452eca8713c3 0xea41b2819094cf 0x14241c8842d083a))) (q (q (w 0x22e42c68aac8323 0x234438d82530782 0x16cc39b872b0d02 0x14241c8836f0322) (w 0xec3014a7d893a 0xa3c45989af0e3e 0x88453e827d0506 0x2b404f849f0426)) (q (w 0x1f6404c897103b6 0x12b417f8bf2893f 0x14e4098849b14f2 0x127c4398d3d14aa) (w 0x34dc4b881a70362 0x14243ec83910132 0x1014088449f90fa 0x2fc4172827d06de)))))))) (q (q (q (q (q (q (q (w 0x10161c88509093a 0xd9415a84730949 0xe442848bf105ca 0x2e7c3d844a5883a) (w 0x29e42528ada94f3 0x22cc520871f0076 0xba444f8795080a 0xe4424e8bf105ca)) (q (w 0xdbc3d844058a12 0x149c4f344a584fa 0x136c26c81310936 0x14fc18780f303f2) (w 0x290438f806102e2 0x198c3ca84a51166 0x142424f840510e6 0x21ec438887d0aea))) (q (q (w 0x95a079c4f10722 0x32f44b78a8f055a 0x101623085150a26 0x25d446886f71899) (w 0xe442d988df0e56 0x186224fc49d0846 0xa3c125896f0262 0x101424f827d0506)) (q (w 0x108c5e2846117f2 0x1932202c49d0722 0xacc12b86030e72 0x26424e84050342) (w 0x11845fc80ad013e 0x6861c88423178a 0x15bc2f282ab03a9 0x17bc52a85390ace)))) (q (q (q (w 0x3820eac4f11342 0x234468644059136 0x1cac57686810c66 0x108c2d988df0e6e) (w 0x9f445f449f97f2 0x1ed40ea8509093e 0x33cc0bc81a11702 0x118422c8bc90132)) (q (w 0x3cc1c88423178a 0x7142b082fd14ce 0x2f243d980eb0142 0x299c07983910846) (w 0xbf405081c50ac2 0x5a449741a181d6 0x2d8c0eacac70606 0x2b404f83911432))) (q (q (w 0x19b2252c4170842 0x1866230837f0602 0x18642528bc90f79 0x2cca252c391093a) (w 0x67413e86cd03f2 0xbfc18e82450782 0x5bc52a8c830ade 0x1e844b884a51122)) (q (w 0x33cc0d08887114a 0x13c41c880990152 0x7142b08a6701e6 0x68617e80eb0142) (w 0x1ef4252c42315b5 0xe440d0811108ca 0x7142b08a6701e6 0x3ce17e80eb0142))))) (q (q (q (q (w 0xcb20d0c2ff0781 0x349443986791a52 0x84c01d81d904a2 0x91438f847108da) (w 0xa8c4598a411062 0xe9c4388d37056e 0x2642e584f10722 0x76438f464d950e)) (q (w 0x1ce615188b31482 0xcd402080430b69 0x1ce43ca8995085e 0x221e27883a710e6) (w 0x227e172835117e1 0x227c5718959104d 0x168c1c88887093a 0x2b6c43882b70b96))) (q (q (w 0xadc418847108da 0x13c40ec48878722 0x221c231811083b3 0x142c65e464d8c9a) (w 0x1d7450c8bcb178a 0x2a3c449820b0c32 0x1840ec819d1a4a 0x25c4374816d0076)) (q (w 0x1e8c15188b31482 0x264054809f015a 0x1fcc4448391074e 0x18020ecc4f10bc2) (w 0x2a3c4e7821d04de 0x22cc52086e90076 0x1e8c65e863d0546 0x109421082e91432)))) (q (q (q (w 0x18dc23284610c52 0x44406e8adb1a92 0x1934444887d03b2 0x3cc27885e10722) (w 0x714050856105fa 0xc8430440f381d6 0x5345e98aa503b3 0x12840ec8c3c84df)) (q (w 0x59c26542fd89e2 0x143c66745618a5a 0x345403086088c03 0x53413e82911542) (w 0x1634300463d8efe 0x18f445485b30b5e 0x1cd417e87770ac2 0x266c46886f7099e))) (q (q (w 0x26454583ad0d6e 0x1dfc3b9842304de 0xfb40a684f10722 0x94c5608a368c7b) (w 0x1840cd815902da 0x1e5405e80c90e3e 0x21ec3ec81dd0cc6 0x1822326c0990722)) (q (w 0x95403082ab16fe 0x32429384c70dca 0x12243d08703017a 0x15d422c84a3084a) (w 0xc94035875a8c13 0x1254171837d070a 0x2cec44886090b6e 0x234c35586e705fa)))))) (q (q (q (q (q (w 0x2294230845b05fe 0x2984314862f0c66 0x37454384a50222 0x13c41c8863d0c9a) (w 0x2641f6814d0946 0x3ac0e280a104de 0x1094521426f81e6 0x345415b877308c6)) (q (w 0x1c74014880f04fa 0x90a014c14d0f02 0x1c7c110880f0b26 0xb6a17ec14d10fa) (w 0x164e6798bd3101e 0x2a1c37480bd0f45 0x2f2454387be8b6f 0x164c1c885b7084a))) (q (q (w 0x1a41f6802905fa 0x9bc06185e100c2 0x3ac0e284f101e6 0x111c00b40298142) (w 0xa440840a18876 0x71637783aa81d7 0x7144cd85511475 0x256a137c5090756)) (q (w 0xfb441042fd8052 0x9ba2c9c02901d6 0x164c40b88230846 0x7522dbc0290722) (w 0x1b1420241d5893a 0x2a3c11686790c56 0x16dc1728cbd0c92 0x2f14252809f015a)))) (q (q (q (w 0x205c21181790722 0x208c17e87690b26 0x313419a422d8052 0x3841e08b3b1136) (w 0x18cc46886f70dba 0x1b0435b89330d02 0x95c57b45b78722 0x128416686811036)) (q (w 0x127c50387150dce 0x26cc1a183451676 0x16dc1d582e30d2e 0x27c05684611262) (w 0x12945fc8bc51032 0x164c40b8423045a 0x3ac27882fd0ed2 0xa441083911046))) (q (q (w 0x209448f87a8845b 0xd0e1f6881085fb 0x13c44ce8a871049 0x205c410822d01d6) (w 0x36a014c0290b26 0xba44c883af003e 0x10b41968d25139e 0x36e1c88257093a)) (q (w 0x3ae14785a9115d 0x2dd44e780431425 0xea41968ae3132a 0x1eea116c2e505d2) (w 0x164e15b849f91fa 0x4422d4c02904b6 0x145457b45b78132 0x23041d784ab015a))))) (q (q (q (q (w 0x1b3436286811266 0x95c06d83010782 0x36e24e841d0722 0x64445c85591829) (w 0x10b4284839106ca 0x5042594191883a 0x142441584730c96 0xfc08c4141815a)) (q (w 0x191c16b80e104aa 0x1b3434386290d02 0xa3c0a088b918e2 0x36c0c8836f0506) (w 0x10b404f80ad0752 0x7fc4a240db883a 0xa3c06e86690c62 0x11cc1b7832d0506))) (q (q (w 0xe4406d811106ca 0x36e20e842d0a12 0x16941478cff01d5 0x237408880ad0752) (w 0xd9445c86c51182 0x36c15682b50566 0x14241c8842d083a 0x36e3be8ad901fa)) (q (w 0xf040218af71939 0x1a04468888304aa 0x211c39b872b0d22 0x2a62075c3650656) (w 0x1b34395868111ce 0x349208cc8b918e2 0xa3c196814103aa 0x3ac1b7846f08e6)))) (q (q (q (w 0x3ae2848391013e 0x3ac55b8b031569 0xba417285090232 0x36c58f839104de) (w 0x96c0bc892b0efa 0xd9c2a440db8052 0x9f44e940eb8a9e 0xdac4a786310da6)) (q (w 0x265420a8c6b01ba 0x34b4684841f085e 0x16542f489b70f3e 0x16a445180db1142) (w 0x24ac3be839110f2 0xa412d888502f2 0xa412d8bc281b7 0x1a0412c411981b6))) (q (q (w 0x44436686eb0752 0x141c69888b918e2 0x165415184150b8e 0x2c7c54388a31142) (w 0x1df406d8ae10232 0x96c44281791256 0x36c13a83910052 0x36e014825b0722)) (q (w 0x149441a829f0cf5 0x30f425e82ef05e6 0xec12b888f0942 0x1eec23985d5151e) (w 0x27c056884909de 0x168c0a683910132 0x46612d877d15b2 0x10c19a828f12d9))))))) (q (q (q (q (q (q (w 0x11cc5308b83065a 0x954128821b0f76 0x1df4251811903ba 0x2c7c20e842d04b6) (w 0x841d7411984b6 0x16dc124414181be 0x94410982d304fa 0x22e436686810d22)) (q (w 0x53408c8b1f0323 0xb4a08cc25b0efa 0x1a04128821319ba 0xb8c5d442578d22) (w 0x95c36087370756 0xe441b984ef029a 0x212458f825b0efa 0x228a08cc25b0232))) (q (q (w 0xa8c224894f093e 0xd346a442579a5a 0x253c451847115c6 0x21e445080fd0546) (w 0xb5a12cc3fb082a 0x1a3c334826f83fe 0xcb43188281051a 0x10bc06e8b8306d6)) (q (w 0xfec12c879f132a 0x228443c82570efa 0x149c66b888e84b3 0x23d42e988e50782) (w 0x1adc0ac855511a2 0x7741d6825504a2 0x11244a788a30722 0x96468484a30546)))) (q (q (q (w 0x1df41c882570322 0x13bc43c88a1029a 0x64212bcb1f1092 0x1df412b814d1a62) (w 0x96c06d8119163e 0x36e0bc80291256 0x68208cc2b50f51 0xbec503419191a2)) (q (w 0x20841a188168343 0x10c652425781b6 0x1bdc12a83c1189a 0x2b434388d311a2) (w 0x2e0c16981db013e 0x16542e2827d054a 0x105c411878b0b0a 0x105421184250842))) (q (q (w 0x2a1c41287c70722 0x24ac3b4882104ae 0xa606d81790052 0xe440148bc90f51) (w 0x36c08c80db04ae 0x53412089a08053 0x111c6a240db89da 0x11ec23f874a8233)) (q (w 0x8b6236822c84af 0x262206dc25b01b5 0x10419a4259827e 0x37c45c83c108e2) (w 0x9d61c8862b0d8a 0x2aec4a685550c29 0xcae01480af0516 0x25321b2c52709b1))))) (q (q (q (q (w 0xbcc261436f8a82 0x8c21b9c4ef029e 0x2344415841f91da 0x18a410189af12fe) (w 0x17fc15782b90c56 0x10b43dd8b8301ba 0xe41b9442f84f2 0x31d201cc14f05e6)) (q (w 0x19cc46886311336 0x2bc46783738cd6 0x8bc2548c4288f7 0xa2c4bf88dd18da) (w 0x17aa23fc2150846 0xf0445c825306d6 0x1424195449f8722 0x12a605989348657))) (q (q (w 0x5da259c3f3107d 0xb7c3e9454183d2 0x108c1c88a948b53 0x17ae0ac82528b6f) (w 0x31fa304c4650221 0x1ef431ec465056a 0x14bc4b7464d90f6 0x10b420e896e8cc7)) (q (w 0x1bbe1718bde8cf7 0x1df2381c3850929 0x1c7e4508bc3122a 0x25bc118847311d9) (w 0xae4101897f11a2 0x17fc3158629055e 0x10ba3adc0dd1706 0x1c7c05788a10516)))) (q (q (q (w 0x9f4467442f8052 0x1d76243891a8e3f 0xa4145832b08f5 0xad446c432b8eba) (w 0xcac3c5c7bd08f7 0x1dca195c0290eba 0x10bc2db875d8966 0x206e1f987609033)) (q (w 0x1d742118bc91032 0x233a217c42f0722 0xa2c21780af1802 0x1932217c32b0052) (w 0xcae21780290656 0x65a217c6511979 0x34aa326c1290256 0xfb4420475d8aee))) (q (q (w 0x32b2415c8711033 0xd92443c3030602 0x164c451436585fe 0x1eea44fc5e90b27) (w 0xe142a648af8c7a 0x119463e878c91cf 0x24564b5825091fb 0x16ec4b7492f842a)) (q (w 0x346449782ad0566 0x16ee10a897f1266 0xeb2418c2b71061 0x24cc60883af0d9e) (w 0x9c21a46cf92fe 0x304411983af075a 0x94433c897f1266 0x151a21ac2150722)))))) (q (q (q (q (q (w 0x127433c871103ca 0x142c17281c50dda 0x1c3450c8aed065a 0x9661748258838b) (w 0x1f22376cc151171 0x11c423682b70d9e 0x2b42367c2150722 0x246a3e4c1690606)) (q (w 0x2c7c376492f9a62 0x24be4978029042a 0x22a249ac209178d 0x2864443852b17ce) (w 0x22a61c88421082e 0x10d24a2c2ad19c5 0x44221ac46d056e 0xdac69d495988ea))) (q (q (w 0x30445488c5892d7 0x11ec3dd496d842a 0x19a414388ce92eb 0x286415682b312fe) (w 0x118446c8adb0c56 0x25d4497498981ba 0x1b3c21a492f8052 0x1b3e4ac87b0886b)) (q (w 0x179c4bac9e110f9 0x26ce195892f0bda 0x24bc4d985e71a1d 0x1a0461749cf8656) (w 0xa44e788b90d9a 0x274e47e87be939f 0x179c0148215139e 0x26ce4d9892f0656)))) (q (q (q (w 0xa405784631235 0x23f43d548319062 0x23f43b049cf842a 0x10d401449e1842a) (w 0x20c6418832b0b46 0xa44188ced1235 0xccc0f34831950e 0x17120f3c7f7065e)) (q (w 0x9f441749e7854a 0x28de05987a29427 0x1eaa51dc21513a5 0x1c1c2494a6787e6) (w 0x299c3b047078a8e 0x854497891b11fa 0x11ec3df4a798052 0x2bc1c8898894fb))) (q (q (w 0x25ac1e0498999da 0x28e41d783ad0806 0x23bc33c867f1266 0x29f42ba8a030556) (w 0x33b44b684591312 0xe444188a79015e 0x24bc19585a30052 0x2a5c38f432b9366)) (q (w 0xefc20a86cd0b8a 0x1c7e05783910d86 0x8cc33586f71655 0x20c610a813919a6) (w 0xeb24b5ca71077d 0x141c397496d930a 0x1cbe20a83a90b92 0x261634082b71989))))) (q (q (q (q (w 0x280a0d6c5070359 0xdee2ca85dd06f6 0x92c60d84b712d1 0x1f2e3e58ba292d3) (w 0xebc0be84a71001 0x2a5c49980df12ba 0x1b1451c855d0c66 0x22e44b585890d9a)) (q (w 0x2bc1c882150e3e 0x15762ac8990894f 0x266c13a82e5075d 0x9d64ae867312fe) (w 0x7744bf813912b9 0x1c7e05788ef0cf2 0x2bc1c8813904e9 0x18cc0be80de84eb))) (q (q (w 0xdcc4b586cd12ba 0x2bc1c882151172 0x169e2d388b89003 0x26ce17f81590ccd) (w 0x19a406f81d10c51 0x94c4ae813302fa 0x7741b982c1058e 0x2bc1c882150e3e)) (q (w 0x20c413a41339002 0x4cc253846d015e 0x11d416486ec8267 0x2a5c378835283a3) (w 0x31ca13ac6c10d7a 0x149c02244a7880e 0x9ac31a80f08e3f 0x86404886950462)))) (q (q (q (w 0x24cc1d78cdf05da 0x1b34362805700a6 0x169c1b98421082e 0x118c1c886c3077e) (w 0x8d2048c0af0c12 0xdfc5b14373952e 0x2cec58780530b4f 0xe440708bc50926)) (q (w 0x1b6c3668633015a 0x18d623188b911a2 0x1fe2400ca9101bd 0x29e63b38a7187e6) (w 0x1e1605a8785167d 0xcd2545c15f12d5 0x8540e84a9599aa 0xdfc298896e955b))) (q (q (w 0xba42ae8784958f 0x54c25f455d816a 0x14e426b478585e6 0x27ac37e8b2a959b) (w 0xd4a56cc1390cfa 0x24cc46083ad1626 0x181c454435392fe 0x127409c899105d2)) (q (w 0x4c35848a98722 0x20724c8c017001a 0xdc5664ae19872 0x289a566c57b0372) (w 0x9845eb4a2785de 0x25643d44ae387e6 0x2c4e1f6887295ef 0x2eaa488c91104c1))))))))) (q (q (q (q (q (q (q (q (w 0x2b646624b2b815e 0xeb25b4c2b71667 0x24442c34b7f84ea 0x2e7e30487b29223) (w 0x1e02589cb131085 0x104a5d4c261133a 0x72425e4413932e 0x5641b241c998d2)) (q (w 0x182630487a686cb 0x2ed610a88fd0f4d 0x253a5e3c63d0f65 0x18f43da4bdf8892) (w 0x2fc613a888897cf 0x325429b827516e1 0x2e625b8c57717e2 0x159c56584e50612))) (q (q (w 0x170c444884d1672 0x15dc5b88507173a 0x1ada5b8c6c10cbe 0x2cac3c048fb91f6) (w 0x2fce426887d07e6 0xfcc608cb2b0ee9 0x141c5bf884110e2 0x2dc422c8bf3173a)) (q (w 0x2dfa5b8c391075a 0x118c5d54b7f8722 0x13945cc4bf38722 0x159c5f9883f1596) (w 0x15dc5bf85070b86 0xe441d686c10cbe 0x118c6084b9985fe 0x3046420887107e6)))) (q (q (q (w 0xeb447d8b711732 0xfcc3c048fb8722 0x1ac25ccc84d16e3 0x4c6378c1587e6) (w 0x1a1a60dc00d002e 0x325422c8a6919b6 0x2e641bd85370556 0xfcc6854a698aee)) (q (w 0x6041df4c2d9082 0x2a7c64e8043148e 0x341a0c0c463040a 0x604523c83f07e6) (w 0x306c1b08a69185a 0xe4405780b50146 0x9f46274a9f898a 0x2a7c1d688fb0d82))) (q (q (w 0x22740ae48fb8722 0x322c5ce4a9f9126 0x25b413f8559153e 0x1bc432f8139046a) (w 0x1b0454b8cd90d7a 0x25b410c855d075a 0x2b64670455d8272 0x2e724b6cbe7042a)) (q (w 0x25b4439887d035a 0x2a1c5b48872953f 0x21c254fca9f15b3 0x2a7e54f8b69978e) (w 0x2cce1bd82ab1665 0x2f9c10a816113b9 0x15d459949dd84fa 0x27744398cab10fa))))) (q (q (q (q (w 0x110422888fb153e 0x1eca4eecb69082a 0x277456c887101fe 0x114447d8a9f04fa) (w 0x2fc24eec4150882 0x2a7e2e487e30a0e 0x23ea599c27d17fd 0x2ccc2e28a9f0b2e)) (q (w 0xe441d686c1152e 0x2a7e1c88c1091f7 0x4e45bf89a50469 0x1b0454b88fb153e) (w 0x2a4a47dc391075a 0x13941a980450e22 0x1654426887d040a 0x17242e285070ace))) (q (q (w 0x2a4e13e8998934b 0x2f1e1c889a5934a 0x21c41f98b9f0ee9 0x2a525cfcbc71082) (w 0x1c445cb8a1f15f2 0x8141a986570d8a 0x13141c88421082e 0x24425e3c5070272)) (q (w 0x17245e3883f09ca 0x1dd2488ca930aee 0x220443883f30122 0x23ec5cf89111082) (w 0xdca048c9dd01fa 0xeb42ae86c104fa 0x86445443738272 0x28fc37581630e36)))) (q (q (q (w 0x2274102849d17ea 0x16242ca887d1126 0xe442e485c50a0e 0xe441b98a930272) (w 0x22242ca81e682c7 0x2a520f3c3bb02c6 0x2e5c50f8af90cb6 0x195c36287110e7a)) (q (w 0x108420b820506a6 0xdce09c839108c6 0x14a41a987110a91 0x2dfc1b98873040a) (w 0x17242e285070b12 0x26ea1a9ca930722 0x17242e285070b12 0x14a45d987b286e7))) (q (q (w 0x1576438887f040a 0x277404881e706a6 0x79e2428c948123 0x54096812f1781) (w 0xccc0f38539054a 0x2e642ca85c50fee 0x15dc1dd83a714d2 0x197c4688b9683cf)) (q (w 0x286437a86eb0242 0x13e429781810e5e 0x2d41c8846306e6 0xdce10281390146) (w 0xdfc29784910a99 0x60623182050302 0xea439d8689187d 0x291c1b9827d0302)))))) (q (q (q (q (q (w 0x1314616820503ce 0x28c05a80af0722 0x79e39d86ba8303 0x21f42ca81ad0b81) (w 0x2440c0896d10e6 0x15720d6cb6913ba 0x2440c081ad15b2 0x141c13a409193ba)) (q (w 0x9f414487a3173a 0x1b0454b8139046a 0x1e5c10289f88303 0x60636086910302) (w 0x6041d684151349 0x29443cb41ad8722 0x6040d6837390e2 0x2a5c65f41ad8722))) (q (q (w 0xeb45f986c10f2a 0xa244cc44918722 0x124420a89108abb 0x109454f46bb8272) (w 0x6b435d88710f2e 0x10540b141ad8122 0xe440c083ad06e6 0x124420a835282c7)) (q (w 0x1e5a0c0c1630272 0x58c0c088710952 0x1e3a0b1c091035a 0x58c0598a2307e6) (w 0x234c47740918122 0x253c599866b105a 0x2ce22483ed109a 0xfb442281331235)))) (q (q (q (w 0x2ce04880b3090e 0x1e3a099c53d0c59 0x2cc1f688410aba 0x27345fa40b38122) (w 0x2cc057891a82c7 0x1e9a048c091090e 0xfb43ff40b388ca 0x2443fc8bb50303)) (q (w 0x17b451d887c8123 0x3b42e741ad8bce 0x180c68240ed96ce 0x2c345cb82d102b6) (w 0x23444f58689149a 0x19ac338897f11a6 0x85412c82b70466 0x21d410281390722))) (q (q (w 0x17b40d68a8710e2 0x181451842598122 0xd4e159815b1596 0x34141178cdb0cd5) (w 0x4e41c88a8b0c06 0x2b2a1a9c353042a 0x4840af85bb0cae 0xd4c230845b038a)) (q (w 0x81405180b50722 0x168c2fd887d113a 0x198a0e2c5e70bda 0x3b41a943738a62) (w 0x2d405184630272 0x17b443a835281db 0x2d42f680ed1a46 0x9640e28b690146))))) (q (q (q (q (w 0x1ffa076c0910bda 0x2442f680ed176a 0x3b613e85fe8123 0x76c0e2c5990da9) (w 0x9f468285c50b92 0x105421086a30bfe 0x8143f9889d1416 0x96623083910c6e)) (q (w 0x13ac12c82611339 0x11943d5811101ae 0x2f6c34342598222 0x10542e2827d05b2) (w 0xe445b885951756 0xd4e4e78259040a 0x11943d584651035 0x21f212cc25906a6))) (q (q (w 0x1eac27583ed133a 0x246c06b826108f6 0x6b60d6809104b2 0x96627583f31751) (w 0xd4e28d84510b81 0x85447e82590f55 0x2bc048891b015e 0x1d6c3d341ad835a)) (q (w 0x105421085c504fa 0x18dc2f38595100a 0x2caa12cc0af0722 0x29e43ff82590166) (w 0x6b43fc880d07da 0x2f8c3bb40b38722 0x1b3a0d6c5270a52 0x25643d58a8707da)))) (q (q (q (w 0x2cc543891b04b3 0x175c4c287448923 0xadc1f981ad0eee 0x13ac23180af15c6) (w 0x175c4ff8a4c835b 0x180c682853102b6 0xe4411482b71516 0x211423180a3016a)) (q (w 0x12a407f87aa8953 0x2f320d6cbb5035a 0x6b448d44a993fe 0x2cc0488491015e) (w 0x2442f68a5c8123 0xfcc3b440918166 0x204456a81110167 0x1f8c25385c4835b))) (q (q (w 0xaac13e8beb06f6 0x15d42ca82d705b2 0x6b604881ac8923 0x6b4253c3ed102d) (w 0x2d8a0d6c0911022 0x124c20b837f167a 0xdc449c8b3b091e 0x1244056868b0d1e)) (q (w 0x20742d1895b0ed2 0x20943fa8ad5040a 0x204425381ad0122 0x2bdc05941ad8122) (w 0x168c31a453d9022 0x2074408853d0166 0x1fd440881ad094e 0x179c17e40b38122))))))) (q (q (q (q (q (q (w 0x1f2a048c0910166 0x7142e440b3800e 0x4ca0d6c2a50b8a 0x9c4153413386f6) (w 0x9c66388628838b 0x17120d6c4490359 0x22bc41042a79426 0x14ac68142fd8122)) (q (w 0xe2c03a835e894f 0xd7e28d82ef08a2 0x1eec2ca8449054d 0x1e7a153c8790bd2) (w 0xbf43dd82a70e52 0x228c40482051042 0xbf448d42a78122 0x24441082a7015e))) (q (q (w 0xbf62098a56854f 0x20841538aad0f75 0x103c16f42a78122 0x24fc1184095812a) (w 0x2c02207c215056e 0x12041e640318062 0x104e1cb8c9a879b 0x25c229ec57f1505)) (q (w 0x1a401c455d99e6 0x16ee53f88be8073 0x6da2e0c4f70c01 0x13e425341b789ee) (w 0x13de0018d20894f 0x31921a7c5cf069d 0x2e245a745cf81de 0x18061518a408bf7)))) (q (q (q (w 0xee425c81d31849 0x9142b585c70ae2 0xa8c066824b089e 0x15a656e85688973) (w 0x28822b5c41515b5 0xb944f58cbd0d26 0x29846a484610c5e 0x1e04102811101ba)) (q (w 0x22741f6887d07e6 0x18162628889109a 0x18d61c88a0b1345 0x32ac29b8b090d85) (w 0x25ec3f184150c6a 0x16542bb82a317fa 0x1ba31ac25d0bce 0x280c15582050722))) (q (q (w 0x171420a8455080e 0x179c2ca83a70fc6 0x1d7c21289a280df 0x185a31bc39101da) (w 0x31ac15084590a72 0x18dc3ca87730fb2 0x15dc12e863500de 0x74c5d7406f840a)) (q (w 0x11de1518477173a 0x11643608ae91405 0x1e3c2128bab075a 0x13941fa883f08ee) (w 0xeec1d3806f17ae 0x8142f385770722 0x280c2e68bd480df 0x31ac56d8459082a))))) (q (q (q (q (w 0x1db22e6c5950722 0x1f343c785cd07e2 0x179c03783ed182e 0x1be2bb86050b2a) (w 0xcd464e82e71a91 0x2e8c0ac803b18f6 0x18a417f88d30cce 0x374530846108b6)) (q (w 0xfcc43e87810222 0x1314426889d07da 0x1bc25084df0aee 0xd0416e8ba285cf) (w 0xd4c0098017001a 0x6e22e6c4a117fa 0x280c3e9812d04ee 0x171422a84070812))) (q (q (w 0x179c2ca85770fc6 0x137c2508bb90a72 0x18dc3ec82a088ab 0x97464b83a708aa) (w 0x12845dc8539133a 0x10e44c8445589be 0x1f34150894f0fc6 0x8142e6845507da)) (q (w 0x179c5dc85370a72 0x137c25082e70b2a 0x2f52037c57700de 0x18243b342e78ad6) (w 0x1fe41f683f30ffe 0x17ea037c09100de 0x234c37b830305d2 0x18a45308d491a52)))) (q (q (q (w 0x44406e845b0c56 0x22245b886590722 0x15c66f42e9909a 0x234c4f58c7b0312) (w 0x18a431783031266 0x81406e8a610c56 0xba425181610722 0x11565e487be85d3)) (q (w 0x203442682e916e1 0x7dc17342e99126 0x44422c86171406 0x16542ba83910fc2) (w 0x234c47142e78bce 0x37422c86291406 0x15d42f381610222 0x269c3b042e785ce))) (q (q (w 0x1b0435b868111a2 0x10944bd875e8ad7 0x15ac1d645cd882a 0x16542f385cd0722) (w 0x602173c2e71236 0xb9c3fc87670c12 0x606048806f05d2 0x1b04340874d0f55)) (q (w 0x210c1c883ad02c2 0x245c1f98a79171a 0x179c2ca818101ae 0x1be048806f05d2) (w 0x32720c0cbc90f4d 0x13943d542e786c6 0x15ae1a6833485d3 0xfb41f98a870ee5)))))) (q (q (q (q (q (w 0x1eaa12cc06f04b2 0x96403785fb923e 0x96648f87a680df 0xcaa302c91f0ec1) (w 0x33444c44609908a 0x11ec3d84635842a 0x1dca331c8170c6f 0x18d235dc76913c2)) (q (w 0x207401446358722 0x37431486350d9f 0x1bc12f86bb0cc6 0x182627886088c6b) (w 0xfb4408847b0f55 0x18d631a84871236 0x8541f689d310f9 0x18d44ce8825109a))) (q (q (w 0xcaa31ac06f0c12 0x13ec35646638ef2 0x23bc21a868109fa 0xadc1c8821519da) (w 0x168c4ac87a9150e 0x7445338662886b 0x1bc31a8435042a 0x1da41f9881083a3)) (q (w 0x74631a843503a2 0x1784113889d0051 0xa231ac609086b 0x1de401446ad90ea) (w 0x18d40e846bb844e 0xc2c192463580de 0x2b6c1b5822c8617 0x44641389950222)))) (q (q (q (w 0xfb454382270d59 0x305c088878e845b 0x268406d882b0abe 0x8b4422883f0bda) (w 0xe441d385a3150e 0x1aea06dc2b70c12 0x2114014411187e6 0x36c0888227045b)) (q (w 0x1be03781d10c6a 0x222206dc89d0655 0xa9a088c84d09d6 0x7460378895125e) (w 0x133231ac06f0b25 0x1a4459146ad9722 0x1bc1c883bf0d9a 0x1bc4048d31040a))) (q (q (w 0xb3c08086c28d77 0x1a4432387bb056a 0x8141c883bf0d9a 0x16544db879f1012) (w 0x18d435d88790bd2 0x3422080c06f03a2 0x331c0af8d490ad6 0x265431488d30e9a)) (q (w 0x22541c8877d01ba 0x11bc48b82b50f3e 0x26dc3dd810108e6 0x1aec43c85e90b2a) (w 0x1bc40481d10c6a 0x7464df86288203 0x1bc44a892f0201 0x40617e82d280df))))) (q (q (q (q (w 0x127c0c4824d05ad 0x234c46889eb0d1e 0x384314862f0c62 0x2bb44aa832c849b) (w 0x14c12642cf9432 0x2b420eacd2503aa 0x512126c9810ab2 0x192c37387150cbe)) (q (w 0x180c59d83810842 0x5161268303110e 0x223217ec6050f01 0x2f1446884170db6) (w 0xb3a2acc391077e 0x7542ac846108b6 0x81404f80ad0722 0x1b345c58d2483ab))) (q (q (w 0xb3e1c883bf0ab2 0xcb41e089251675 0x2b41c88d25193a 0x6443144559813e) (w 0x156401d8b3d1746 0xe444498b810942 0x2274167845b08c2 0x5840a24191901a)) (q (w 0x444167845b0322 0x227410281d51112 0x2b404f8a87101a 0x25d417e82270722) (w 0x2132088c06f0122 0x4420a2c975150e 0x4462c9814507e6 0x5163b280a90f0d)))) (q (q (q (w 0x1a320c8c2cb06f5 0xaac29382d719ea 0x2f1422c8beb13fa 0xe442f38575040a) (w 0x141c2ca897b082a 0x7562f382a3128e 0xb3a165c4651a69 0x34d2167c0a90f36)) (q (w 0xb2c16785cd1792 0x1654037839103aa 0x75608885e7054e 0x92a019c29b0065) (w 0xa840dc894703a6 0x322424642cb99e6 0x2dc0738425023e 0x55c0af801b01aa))) (q (q (w 0x91c3a482550bc6 0x84c10e86810db6 0xefc37686cd11a2 0x116415581eb03ea) (w 0x69c29c88290bba 0xcc23b84f30596 0x89c2ca83910776 0x179c2ba858701ae)) (q (w 0xce12e83f30132 0x2de2f385751051 0x11641c88b8d1789 0xcc4b4829b016e) (w 0x75412e858707e6 0xa9c2ca806f0132 0xce08885e70aea 0x1e244bd84150301)))))))) (q (q (q (q (q (q (w 0x1bc1c887670152 0x4442f382a70b2a 0xce0198a710066 0x1fe1c2807f138d) (w 0xad447686b905ad 0x1eec06ac8fd08ca 0xce0198809040a 0x84c32a89f10491)) (q (w 0x642073c96b1826 0x2ebc65581a70356 0x34dc1518bfd0fc6 0x1bc48b85e70aea) (w 0x444153803310f2 0x137c29b8bb8823f 0x87c58e41578942 0x11644f580b7030a))) (q (q (w 0x58412a80e70cfa 0xdec155815710e6 0xa8c5fe83531956 0x165404c83911a6e) (w 0x245c10285e70aea 0x1ffc03782a7023e 0xce088803310f2 0x2d942cc81d30011)) (q (w 0x305c1518bfd0b92 0x1db2004c5ed0892 0xfc41f680b7959e 0x1bc04c800901cf) (w 0x18a004c0910066 0x18e2fd8b390a76 0x58447289ff04a9 0x18c32c82b71626)))) (q (q (q (w 0x16242b38bfd090e 0x18e2f68c170abe 0x6b403182591019 0x4a41f6851b096e) (w 0x11241518b650b92 0x247c69a40638bda 0x1bc04c80631a66 0xfc400480910066)) (q (w 0x305c07340098066 0x1bc04880090b2a 0x2b943dd40098066 0x25ec5ef85891146) (w 0x2bc22488210546 0x1bc1c8877d1a5a 0xca031c0090066 0x2392031c0631226))) (q (q (w 0x227c03140919292 0x1a1a004c0090066 0x1012019c2d718e2 0x1a2c46988d106e2) (w 0x198c00440638d0e 0x39c05786ce81cf 0xfcc073c00900de 0x18244ce884c8223)) (q (w 0x24073825f023f 0x2a1c3d841118222 0x243678111155a 0x10d4073c0e707e2) (w 0x303439c41118012 0x2a1c69b88730546 0x96c0378099074e 0x182407385e10222))))) (q (q (q (q (w 0x18416d41818012 0x2f4c40780c305e6 0x13f40c688748323 0x4440c0819101e6) (w 0x26412d8cf3044e 0x24073860900de 0x20fc543811e81e7 0x24073825b01e6)) (q (w 0x89c1f9822c81e7 0x3ce07980e70012 0x1bc48e83f11231 0x39c12d83ed090e) (w 0x19a2037c00901e6 0x16ea073c20303fe 0x24bc00440f38542 0x6e2004c06f112a))) (q (q (w 0x372037c2a11642 0x3004119411184e6 0x4420c0c219023f 0x231406e41118732) (w 0x64645880dc831b 0x23c20d6c4650926 0x2bb20eac5950fce 0x48c3af41eb8c0e)) (q (w 0x128427089e88247 0x8662008aec83eb 0x966140828d135d 0x160c60983651285) (w 0x1eec1f187ac84bb 0x37431488d30f1a 0x8d212fc2150012 0x7c2139c2871a36)))) (q (q (q (w 0x37431488d3042a 0xb340db854a83e3 0x8c40e18aed03ca 0xf041e1839708c2) (w 0x19440b580010086 0x19a454e870d0c92 0x30bc10a8253113a 0x70e47782b3055a)) (q (w 0x10dc28f869f0da1 0x124c1cb89030086 0xefc1e1848f1946 0x9cc0e18beb08b2) (w 0xaac12f81f10f62 0x1b9c47782530f1a 0x234c46886ab0d1e 0x18bc318863312fe))) (q (q (w 0x168c06e862b0c52 0x8540bc84c50012 0x234447a825c8387 0xad40d941f188c6) (w 0x240e1890884bb 0x97e1f088488387 0x152a139c00910b6 0x118422d81e515da)) (q (w 0x147c1e141e58e1a 0x22b428381e50926 0x1a842ca820505b2 0x2514451815f0cd2) (w 0x30bc12982ad0566 0x1a3c3738cd911de 0x25fc46988d10d56 0x18a431786310c66)))))) (q (q (q (q (q (w 0x9cc43c80dd0c56 0x2444a885b1012 0x20fa0f2c215098a 0x267453d427387ce) (w 0x2b8a153c2e90537 0x20ec42f84e50bce 0x234c617878d054e 0x79410a80dd0c52)) (q (w 0x79600481c304c2 0x18c42f3868f0921 0x205c5c280dd104a 0x204c41083e3040a) (w 0x70c0f287f50012 0x7963c687608387 0x70c3be42a78d02 0x180c32884f68597))) (q (q (w 0xf8c3b742cd953a 0xa2409142cf8012 0x28e463b412384fa 0x1d12174cc2f0cfe) (w 0x1dcc10a82e9054e 0x70c16582cf0ed2 0xb3e22789e6854f 0x8c433588d303c9)) (q (w 0x16543b482150246 0x1e04004876f0bce 0x48e0e182cb054e 0x32720c5c1ef0315) (w 0x187437341c38082 0x324c3dd41e58106 0x1a043a2867f1472 0x1ec20f7c821185e)))) (q (q (q (w 0x1a0451c87451926 0x7bc1f18c2f0cfe 0x30244ff83a2854f 0xa9c23182b7185e) (w 0x1d1464987ac854f 0x30bc33f86811472 0x241a153c2a70012 0x7be15381ef0012)) (q (w 0x21e2153c0f9002d 0x97e004885b04be 0xefc1e084610385 0x16c02088ca8387) (w 0x18a41028a3901c2 0x25f463880330cfe 0x1eec23282b50f1a 0x48c04e80ab042a))) (q (q (w 0x1042d3425f84be 0x312c07084931946 0x18943df88cb0826 0x28e449c83bb113a) (w 0x19fc3c642cb8c62 0x21f410a87bf0596 0xf8c05581ef0b46 0x1ec2165c12304be)) (q (w 0xccc24242e984ba 0x443ae42fd865e 0x14e413082cf006e 0x128426f8be317ae) (w 0x171414e81d507ce 0x1fdc2ca85e7089e 0xa7441482e905fa 0x1e3c22785c504fa))))) (q (q (w 0xb2c2ca85e707ce 0x48c05383bb07c6 0x97201bc25f0aee 0x1eb20eacbdf04fa) (w 0x854004825f8f1a 0x124c02082e684c3 0x28e449c80e11196 0x1194130867f0c62)) (w 0x1e443d681d510a2 0x1314004803710be 0x27405580a703de 0x48e41080378246))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,25389360799403214108672004),(4,16979255381),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,959366236432547868),(20,761166616981053492),(23,98967322140813),(24,108313439338637),(25,51682885484592),(26,70126147164364328548991125),(27,76473081297118850762317849),(28,9298190447976543060101),(34,9187550532977523703905),(37,963883583378350217),(39,14056914439506230026281),(45,1475820599486753849348),(49,176477454934023),(55,77380587498728999716487330),(56,8301940153461960220805),(61,8412530502476195242009),(63,53332488470545),(72,115465624213971494951698470),(73,12081062043),(74,117661972979867),(75,8560320698774472663204),(80,1013431426018943123),(88,8412165710906781261906),(89,4990064567963310287404148496597125),(91,900805697582309397),(97,76473118411300978417803400),(99,175936893616188),(103,8117526774614708363397),(104,954848893111279751),(106,436896998315393055),(109,1144007222541082709),(115,224857241894961),(117,202317387915312),(118,103907070255124),(119,32039670540121858879045636),(121,76471347307691621823561876),(123,66497856896835771314626700),(124,9224371956933029240979),(127,572010483016966175),(128,4685896367176086364180),(133,85837127758382136922685460),(134,66498963579883003948712076),(136,423386195406520339),(138,16644759636),(140,1117016417478754461),(143,238718270457454612),(144,1842018980395655174),(145,76473708716116335408111641),(146,175930383761439),(147,14093884498193632993367),(153,77380661434359820144066734),(160,102769025226775807180046341),(161,10773348923201055662084),(162,734172511369601045),(170,810742502202318980),(171,1148554809681158351),(174,49183586034506049984300433177456033796),(177,4058770141607484588068),(181,10847144907794660253702),(186,562997787881807901),(187,126455515504774),(189,1531274456680013892),(192,238710573137821715),(193,1616862093402497118),(197,216195324518277128),(198,423386198426460180),(200,23689633812),(201,1616862093603823717),(202,6936791021115222950025),(208,623991905946996022877976330372),(210,1806001728584532012),(214,3579060207449779937300),(217,4161241141),(218,1747442840008957956),(219,4021845121114304888878),(220,102266259734690),(225,846781818058660489623374995460),(226,860291444757594268),(228,71335183677961894102442152),(232,18858000422),(235,15906668685),(236,623997043881729379004184961193),(238,93997893635188841955663892),(239,1288081173763186719),(240,815249400095285269),(242,13023761630398553096200),(243,3726548580652896616489),(245,32040113293506470675005444),(248,15238055566999756218455),(250,1040457422299799716),(259,3984933591627522580497),(263,1112492474403037348),(268,15053020599040051126299),(273,572025878931275826),(274,102266662445202),(278,900812840045813812),(284,6912720937),(288,611612505554079163135789801636),(294,463918595878469670),(299,1148554259522642124),(300,1819512527667970077),(302,4026966047),(303,170438530072626),(310,1117010913477271645),(311,21475344431),(312,154487692648510),(313,136904231788640),(314,12581165902558564524052),(316,563000536660877337),(317,139654017376430),(331,307041168527758110209454997532),(333,9335174025161892888702),(336,1139514621721690274),(338,1139514621251829917),(339,75566055071188231870718099),(344,1819524075560099884),(353,69823015100436),(358,67298455096062616160516949722267697156),(365,887298196832829572),(366,896305396087570564),(367,981902380739747986),(368,124804368744580),(372,123151745253429),(379,12618527818946253086804),(381,954875284611965060),(382,123160269340877),(386,1468220762757849127),(389,70125372315538792245166215),(394,963883583378350214),(396,1603340847750209572),(405,92915846799445),(406,1837526928123871308),(408,923326993851793540),(410,32040297760945562395926534),(411,932334193106534532),(413,1725066680080195646),(414,986377388634980484),(415,436900847075950640),(416,119860593524899),(417,136904298627124),(420,14021056788617746849869),(421,1860056472475123774),(423,881443836964103230413219414052),(425,9445872513899338244253),(431,9335083938325132976273),(439,14020088513050339352625),(440,3449113),(441,38387490427379883442651180),(442,12544348966810663755801),(449,1585335794821341201),(464,4612100396326377136148),(465,14094852773211955454014),(466,139654017433774),(482,4161142822),(485,136341992185864),(486,1148538315932745878),(513,1531276106215890964),(514,12618969216239284723719),(517,139654688678014),(518,122608030015634),(519,571990141582049300),(520,15385147574503235821645),(521,188022595969055),(527,103374521194786397276774420),(535,10884056438381826728012),(545,572025878461734974),(554,9371513496329989578834),(555,14056905428455328612372),(558,14610393321811267543116),(572,311992929939422362203222278174),(573,46732801204249),(575,15385147562959034818613),(591,846844682385747892728970231812),(594,4612122914325990154260),(595,4095641104608263618604),(596,1400689310013571134),(601,136904231297120),(604,1139527816062607517),(608,8449626711987856973988),(615,1860055372158091323),(616,4686036005155565453360),(617,216195324652494856),(620,1071984270166769830),(622,262470492295739762519723646982),(625,1040457421158785193),(634,69827377741911),(635,1396277519539568659),(639,38387896242240905932324934),(640,572025879065829446),(641,11363649245956354228265),(642,4612235513111425548336),(646,4686036001304657494064),(652,13429788191944442740780),(657,130307430383788),(658,138554371571884),(665,14093884496543895789647),(666,13503584176538181550126),(670,70126220933327874010955926),(671,8523301086745796616327),(672,126455716831366),(674,1585326998728441905),(686,6789217066326523355284),(688,196819494387759),(692,1153060607123431581),(704,421967749342139651070691637928377790406660),(713,139654620438613),(720,1144052860663316666),(722,114861087508179586625601596),(724,5071218964876397398796687138766994),(728,114852565098902885036040252),(730,34087410802696),(731,900788651461107797),(733,6936804533563708219540),(736,4612176960270029504558),(743,56494725384532895667503592560515923972),(746,14610384314611744284750),(749,77380661420849021262217422),(752,9408979025202364457129),(757,20805115954),(762,213856219611140),(763,1612349146651058246),(764,216055242866692),(766,21542150152),(767,32988570263572),(768,1139511872942481555),(769,222652312633348),(771,224851335888900),(773,15385147558008749203476),(774,34088081891348),(775,1878069772278399068),(776,176478864670768),(777,117656267702335),(778,270245118056013844),(779,1148557009912447198),(780,56631359103055),(781,3481873),(783,15384953880132746117139),(784,1769972931565568044),(785,1751958535203831884),(790,9445881522749001547966),(792,3514649),(793,3547417),(795,1008859098793811993),(797,3318043),(798,436896998315434015),(799,3416349),(800,3383583),(801,13209454080476299665487),(802,3514655),(803,3547423),(806,1044936280432255139),(808,3252519),(813,1720444884832018526),(815,3547433),(816,1769972933713313868),(818,1806001730732277836),(819,1121523316177813670),(820,1842030525603495980),(822,436900846740570182),(823,22884630576),(826,37782916823603376103587876),(827,69826371133527),(829,309517049787042102961060036652),(832,3547447),(833,34088081891336),(834,80273342496875),(840,3547457),(841,3252551),(843,32040223973969267557703684),(844,1783483730783207455),(848,3318087),(849,1824016129241759820),(851,756685010740740136),(852,1878068121400131634),(853,3481969),(854,1400676115538296870),(855,1026900988382969956),(856,109960961769604),(863,563003285439946777),(867,3449175),(869,3449189),(873,311992929976338370547801489438),(875,954843394345042004),(876,8523301086745326813319),(879,32988570263560),(881,436899746759016496),(882,1134987379439861884),(884,1143994578694602878),(887,1121523316177084485),(888,3481957),(891,3383655),(893,3449191),(894,3481959),(897,193520556802065),(899,495455339148984400),(900,963850593599782998),(905,4058770141607283261478),(906,486442092244631600),(907,1035908187637710950),(910,684627416702812184),(911,9187523510829667180641),(912,810728206269186100),(913,657604719426961424),(914,138551888150589),(915,1612358493842235462),(918,29058342932),(933,136354073264332),(934,20804059167),(937,20871061524),(939,1333121018059104264),(945,3136225748696426758169),(949,68726255165481),(957,210015244632123),(962,8560320698774204096645),(965,1134975281522974745),(966,20804157471),(974,69825901371479),(978,4612122914324513988628),(988,32040113293506473359687724),(992,12544348973408069525524),(994,563003285439946772),(996,463918595878305799),(997,4990064567963310287404148496597126),(999,16913375373),(1001,9224493560170953719986),(1003,1837528577726980174),(1005,609136625549358436973267959942),(1006,25703202866),(1007,170982581944430),(1009,1148557009912176828),(1012,1878069770868924493),(1014,1117003217700716560),(1016,4612235513113841639501),(1019,9445872513899271258316),(1024,169876224376840),(1027,262460819450183666109136388100),(1036,136904500322404),(1037,136902686785560),(1039,202317387923497),(1044,9445881522749001416890),(1046,1638463),(1047,32988905857044),(1048,463926290513469460),(1049,1914089222039158820),(1050,136349240836228),(1051,1391679912071176228),(1052,210015244501051),(1059,1711436585126060123),(1068,15054128499942419603550),(1076,262472608100405039658971807788),(1083,1720444885033345118),(1089,175930249560109),(1091,262474421489161483201370275844),(1099,1787968085936906244),(1101,1540401502701559815),(1107,21475328031),(1109,141304157438079),(1112,2892057),(1113,6936804533563372576901),(1114,25703202876),(1115,1720444885033213983),(1116,188022797295701),(1117,436895897260105753),(1118,32039854985043497118474286),(1120,3416421),(1121,4058770140507771895876),(1123,423386198426460168),(1124,3579060201952221798408),(1125,1540284404713701407),(1126,11363577188362316300313),(1127,1387155418501259289),(1128,3383639),(1129,3383607),(1130,2547993),(1131,34088216109076),(1132,46733405364249),(1133,1585335794821480533),(1134,3416445),(1135,4612172460519632535612),(1136,4612235516962065334364),(1139,1657385142521823249),(1140,27717001310),(1141,188574767759422),(1142,188022797295667),(1143,20804255797),(1145,8449599694789079015572),(1146,3383679),(1147,3137917),(1148,4686035995259021262879),(1151,4612235518062315143248),(1152,11363464594523139842073),(1154,1148557009912430812),(1156,12080283700),(1157,16711360596),(1158,688152),(1159,136899398893592),(1162,4161159216),(1165,786456),(1168,34087410802708),(1169,1148557009912299708),(1171,4686022494356415168604),(1172,4685968444013859700798),(1173,101715093651496),(1174,1044961022799618212),(1175,1116985623434682453),(1176,8389361709),(1177,3416405),(1178,202317388062737),(1179,74357498236005668642955430),(1180,3514721),(1181,2892097),(1182,262474118076930293647676858374),(1184,38388006850642804537008153),(1186,222108462866476),(1188,1612356293946564646),(1189,210015244730462),(1190,1711436586065690677),(1192,2629943),(1193,176475777417254),(1195,12819218605),(1198,1387155418031357977),(1199,20804149295),(1200,436900847076171846),(1201,1144051209650290712),(1202,210563859578960),(1203,3023207),(1205,423386199231971366),(1207,32039854985043497118449708),(1209,69827377725500),(1211,136903493222440),(1212,21476384816),(1213,9445872513898734067869),(1214,53332622688273),(1215,3416373),(1217,9150490364358582894632),(1219,25692699239112873404039188),(1221,13490135126),(1222,1253462),(1223,1711436586065633340),(1224,119860593524936),(1225,9334881263146218266772),(1227,3137857),(1228,454896551270359060),(1229,3514709),(1230,1148557009912398008),(1231,9297843613625530097688),(1232,9445854497302006636713),(1235,1540401503373287455),(1236,1720444883154198590),(1237,9335052421375286984858),(1238,136903493484630),(1239,1819512527466643500),(1240,1148557008301629628),(1241,1121523316176773159),(1242,76171071437359852419358856),(1244,940890047122979238019804659749),(1246,69827377815605),(1247,27716370470),(1248,4612163455519736430633),(1249,5608373201693278117912),(1250,15976758422209103831069),(1251,21475344401),(1252,21475328041),(1253,21476286524),(1255,900773257627213877),(1256,27649359932),(1258,2810165),(1259,3121473),(1260,175929175973948),(1261,1711436584052219964),(1263,21475328017),(1265,14647097629632178044934),(1266,14227767359),(1268,8560320698775009566884),(1269,3481897),(1270,170979897262150),(1271,1148555905367113890),(1273,175930249445405),(1274,3137879),(1275,2150185509078721687464053985058853),(1277,572010484359102495),(1278,9445881522749001547998),(1280,1261030437329993735),(1282,1819512527466668073),(1283,9298203974172413624516),(1284,15385147566807594008612),(1285,414379000178352148),(1286,1715922041267961924),(1287,3449129),(1288,77380587620352029118365877),(1290,4612235510914550038588),(1291,169328817643556),(1292,15053020599040051159118),(1293,20804231206),(1294,136903493091352),(1296,98538375230493961503506473),(1298,109413085282471),(1299,9335097462319832735945),(1300,21475876912),(1301,9335097462319832735908),(1302,11363577184513824161817),(1303,13209264933140576059430),(1305,13134545706772720951337),(1306,572003885477257241),(1307,9371648620261259255829),(1308,3514711),(1310,109957673115735),(1311,32644723813277031559643172),(1312,846777897163399315),(1313,436900847075967036),(1314,2433305),(1316,3579091739247999860806),(1317,1387177410411536409),(1318,170432825565222),(1319,9335160511064878760114),(1321,1387177408264028180),(1322,9408961000907847622825),(1323,279256165802983444),(1324,68723637919764),(1325,563017030878871612),(1327,8560320698775009263749),(1328,391859901523238932),(1329,9076843046387409543207),(1330,188022327394355),(1333,563017030878797872),(1334,136903560699990),(1335,136903559659604),(1337,1035945576267300947),(1338,208915598884909),(1339,1711436586065240109),(1342,1143983580289343513),(1344,18791604249),(1346,193520556818449),(1347,69825498636373),(1348,228712445124700),(1350,114860497212360430753120276),(1351,218254266122244),(1352,2531609),(1355,3547445),(1356,1711436586065633372),(1357,1603350193733673028),(1358,1783483730447679532),(1360,1022420481855627428),(1361,9408965512754617892927),(1362,1022418282630906004),(1363,125357748363373),(1364,202316515500080),(1365,1585328098240086065),(1367,153934379556881),(1368,37783433354950489835978772),(1369,1711436585126035539),(1370,15200680126069894455316),(1371,4612172457770383466516),(1372,27917492244),(1373,25568682004),(1374,981897982156251301),(1375,1783483732595425356),(1376,851279847053607069),(1377,1823973793681547270),(1378,15385147558010427047996),(1379,2576140874392596791768803086647340),(1380,1135011021691650204),(1381,1333121018595975206),(1382,631419546256495266526410383522),(1384,391858252256002086),(1385,572017632124321840),(1387,157236471259150),(1389,414377900465397780),(1391,1657393387718418480),(1392,15385395272484083482706),(1395,11438134387408771989627),(1397,1612358492500041769),(1398,1837526928593731665),(1399,1657385142790520909),(1400,1261023840260128773),(1401,1612349146651205673),(1402,1585320401255964703),(1404,24696938544),(1405,19931742246),(1406,1612345298226036777),(1407,153937332346899),(1409,27716468786),(1410,4161241138),(1411,572010485097603134),(1413,1531277205727518788),(1414,20804255763),(1415,1585336894333083733),(1416,8254898236),(1418,130307430523052),(1419,9408956492909435797708),(1420,20804427838),(1421,414377899123220500),(1423,2031679),(1426,16644038719),(1427,136347965464671),(1428,16644759765),(1430,16644743254),(1431,1711436586065633325),(1432,1612358492500041798),(1434,170432557203494),(1435,170427658084359),(1437,193520556744781),(1438,153934379556871),(1439,11363649242107861958661),(1440,170431214927919),(1441,194072325898302),(1442,1585335794821406800),(1443,208924121587772),(1444,1711437685778587708),(1445,15385147562959034818596),(1446,7859209291242790887558),(1448,208915598762076),(1449,208915598639163),(1450,74960337607122626161082516),(1451,1711543788650594349),(1452,15385147562958699274317),(1453,1261054627659587589),(1454,6896281739058667973788143892611076),(1455,170431214927879),(1456,1603340847884836932),(1457,20605184100368234123130370946324545540),(1458,77380587498732848476881044),(1461,3763563672035219521540),(1462,8781695141208057897161),(1463,175930249535519),(1465,10920927381589449711621),(1466,28789907476),(1467,1771072098453726330888),(1468,1026937276494618756),(1469,1720444884026376251),(1470,981902380337037398),(1473,34088887197716),(1474,69825498636336),(1475,3689691126247949647876),(1479,1788082989398564889),(1480,2941239),(1481,14942434715138039472204),(1482,1589840494832894014),(1485,1612345298024800335),(1486,1148557009912430780),(1488,18858631262),(1489,74357498236005667501834374),(1490,56629009973289),(1491,56628070391839),(1493,3579091739247865643028),(1494,945862663279975253389777682526),(1495,9408979025202096079020),(1496,3221536799),(1497,572017632325533727),(1499,1585320400517718047),(1501,21475876924),(1502,1603336999258398788),(1503,208915598770235),(1505,1116961433574891605),(1506,436900847076171858),(1508,436899747228958751),(1509,59380138213393),(1511,1720444883556900895),(1512,4612122919274464075836),(1514,77380587633858430155210914),(1516,1585320400987488287),(1518,1121526065091354820),(1520,136903627440168),(1521,1121527164602982497),(1522,1153058409308528824),(1524,1319612970976264268),(1525,1148557009912316094),(1526,25636626539),(1527,1616862093402554430),(1530,1603340847884836900),(1531,436900847076204631),(1532,68725987041367),(1533,4706086072895540253909463344054357),(1534,1153060607526084765),(1535,169328817643540),(1536,20736843796),(1537,153935184896025),(1538,21475229727),(1539,11843246591219194896409),(1541,9408884439714182586569),(1543,175930249560117),(1545,227055460081702),(1546,1121480429653770372),(1548,572010485298987039),(1550,8389042207),(1551,2924865),(1552,210015244730478),(1553,1117015861279514709),(1555,21475172383),(1556,2547999),(1557,51680402202650),(1559,20804788277),(1560,1148554809748234424),(1561,197370860421158),(1562,29058547743),(1563,423372453188984858),(1568,138554371571901),(1570,1914090322020401200),(1571,1387177408264028196),(1572,21476401212),(1573,1585320401323089951),(1575,29058629673),(1576,1441203012210237461),(1577,170428396429350),(1578,9334867750697129189524),(1579,8560320698775009263765),(1580,153937332576281),(1581,544758000333999643855835906182),(1582,981901280825409620),(1583,139654017433777),(1584,70124486727690471911596168),(1585,9408911461862038323398),(1588,71335183677961894102401192),(1590,15385147560759206117436),(1592,227055460081726),(1597,20804059155),(1600,20871249951),(1601,9408884439712303276198),(1602,563003285574426655),(1603,563017030140936221),(1606,1261030437329993745),(1607,1116978477884252253),(1608,950360688592978068),(1611,9335097462319832539309),(1612,193528073035870),(1614,3763487110841554223108),(1615,314468810017979606455237853228),(1616,1022438075987951764),(1617,193520556818509),(1618,30829305680793252013326340),(1619,1571814550109012044),(1620,2515281262251981731508037960171548),(1621,1008926177124515936),(1622,32039854985043494433767428),(1623,1819630178432155689),(1624,1950285695185379366),(1625,11363649242107862130708),(1627,8560118009301034123397),(1628,103915929854108),(1629,8560329705974398263431),(1630,14610298741271156154444),(1632,1540300897388216351),(1634,1396172513494868009),(1636,1720444885033345086),(1637,4686036001307274756144),(1638,9187541524128665772196),(1640,227056332455986),(1647,841829452995864751357164568580),(1650,1540401502702059582),(1651,1121520016099434630),(1653,32040223973969267557703701),(1655,32040297783470157602545670),(1656,262472003637472711596327624710),(1659,980480551374920169679061950533),(1660,1842030525804879918),(1661,309517049676330112222100930606),(1664,1711436585126027349),(1666,1819512527668027438),(1672,77380587633858429484122274),(1673,71637415024765417651994760),(1675,1932095923027591238),(1676,1387164214124494893),(1678,9371648620262064889941),(1679,10847144917140509089798),(1682,1842018978516606982),(1683,1720444884831682607),(1686,1116978479696093205),(1688,136345952182359),(1692,136347965448279),(1703,574473397570472579475550011524),(1704,55617266207344130883035289),(1706,3023169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752868 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c09183e71021 0xefa091c0370012 0xe641df41d5872e 0x2874091877c83df) (w 0x48e09180090ede 0x986283837d103d 0x37214ec2150a05 0x2a445ff42cb83a2)) (q (w 0x29c30a42cf81ba 0x107a1b2c21505cf 0x18ac314897f11a2 0x23444d3437b81ba) (w 0x23c615441f91a6 0x69c4ab408f843a 0x1126053837a886b 0x11de31488d111d9))) (q (q (w 0xb9e10a828905cd 0x2b4412985570d59 0x12362f584da890b 0x936126855b0909) (w 0x149c12a8b9115e5 0x5845f586170556 0x12460b0824c890b 0x9c615a827101b9)) (q (w 0xb5a279c4290929 0xcec1d141fb83f6 0x312a164c2c911d6 0xe8e20f833b8db6) (w 0x2d8a0fdc2bb03f5 0x80c4a240a5814a 0x13ca15dc2d905a6 0x329c21b44f38702)))) (q (q (q (w 0x140e02b8af0886f 0x147e22d841b091d 0x124c247841b15d9 0x964159826e8a97) (w 0x2a3a137c6a30576 0x96415d4559807e 0x123617f848c8abf 0x181a2b5c4f304dd)) (q (w 0x15aa2c1c0ab013a 0x1a84329451f8a3e 0x13bc17883248b4f 0x177627780c28b9b) (w 0x180a2f1c4ef13d1 0x4422f5c94516be 0xc0c1e14111813a 0x374561855e8bf7))) (q (q (w 0x2643964405880a 0x1816347826e8abf 0xb22304c2b70d05 0x9fc11742c988ea) (w 0x3294327813f0c42 0x201a30bcd1902d6 0xdbc2e9461d82b6 0x19ac54b88f50e6e)) (q (w 0x162c10a8231081e 0xdbe23287ac8463 0x1352207c5090a91 0xb62310c4d7144a) (w 0x4bc2b946118c22 0x2440a4625825a 0x2462e46359026 0x14bc2eb464996fa))))) (q (q (q (q (w 0xc44631464b88ce 0x7406e43118a6e 0xc0c126465381c2 0xa0c64f424d82d2) (w 0x194c3034659851e 0x1a2c4698371161a 0x30a43a646638d0e 0x1a0e01e803f15ae)) (q (w 0x194c07088db000a 0x9c431486db011e 0x124a34fc465083e 0x18a436d80e10102) (w 0x1564070408198e2 0x18cc58682550ca6 0xcb41c186e70d02 0x2a74334808108c2))) (q (q (w 0xb5c147828303fa 0x32b2040cbf905a6 0x3841c181fd807e 0x2c3412a84610ca6) (w 0x234c63883711272 0x204343868b0d1e 0x16542f8408197f2 0xcb21c1c5c90b8e)) (q (w 0x162c28245598832 0xe045774505856e 0x1ae626f84be8d5b 0x282a35dc02d1369) (w 0x1ec3fe46c38862 0x4ac09784da8d9f 0x1b463ea857f061a 0x2421a0c43b0681)))) (q (q (q (w 0x19f434086fd0e8a 0x15d42f381328123 0x1d9460a87ea8dab 0x1bae008800b002a) (w 0xd02376c39b0c49 0x443ed4341888e 0x1bb2386c12f0256 0x14243f746ed8b2a)) (q (w 0x1ca617a85248e37 0xb4a376c57d0dd9 0x28c4f1472f855a 0x4bc094892c8e73) (w 0x4a40d484bd0a4a 0xb1c2e0473b825e 0x1d6e2948bb28e93 0x2bc0a28c550f8d))) (q (q (w 0x35c094812d0132 0x132c18284c8828b 0x540058834860b 0x13ac39d44c98022) (w 0x27040f08b768997 0x4b402b813b040a 0x132c35787e50252 0x2c00a87cd0b46)) (q (w 0x8420f0c4c90022 0x19360cd864d00d6 0x1cee3e184f104b6 0x4ac09481a903c2) (w 0x78626487cd035e 0x16b23aec5511065 0x4fc22b8235106e 0x78439080ab0516)))))) (q (q (q (q (q (w 0x542d184cb0d5e 0x13243e680110016 0x115e1ed870883c3 0x25fc4608319167d) (w 0x5422b413f827e 0x1b5a18cc0110016 0x2c22bc00907ce 0x13243e68011002a)) (q (w 0x1fbc22b83188ecb 0x4400a800b03c2 0x25e20f0c4c90f9a 0x1fcc3188b9d0d1e) (w 0x333222bc6090ca6 0x115a097c12f0252 0x7842838057040a 0x4a40d4873b0992))) (q (q (w 0x13243e681af0256 0x5409786af0e36 0x13243e680110016 0x1aba22bc1e10a0e) (w 0x543f784cb0a12 0x13243e680110016 0x4a40d4864c8c13 0x2cfa0d4c1af0256)) (q (w 0x193605582151802 0x1aba38dc20516ed 0x115c390812f0c9a 0x2c00a81e10a0e) (w 0x4be26487cd0022 0x7e43198a810331 0x4a42d68a6b0e6e 0x1ac39141e18256)))) (q (q (q (w 0x540fc82090332 0x4ac09480110016 0xfc26386168257 0x94c1e080e10a92) (w 0x23444bf83710d56 0x1a24345868d11a6 0x17fc16c809d0d0e 0x1f540d982b30256)) (q (w 0x1fcc2ba86250736 0x7842c485530b16 0x1c8410a86bf0dae 0x1f0c27881a904b6) (w 0x18243f787e51382 0x1f3426484cb0d5e 0x6a600a80110016 0x643e883910949))) (q (q (w 0x1f1c12483190132 0x6a413e828b0522 0x1f34094812d0fde 0x1fca00cc0110992) (w 0x6bc15582b70daa 0x1f0c278812a8253 0x4ae26487cd040a 0x117438486ed0fe5)) (q (w 0x14279854b197a 0x198c5868215151e 0xfc0a286d7122a 0x24e412a80dd01c2) (w 0x1a2c34788d306e2 0x2c00a82d70d0e 0x4ae09587e50022 0x1f3427287650da1))))) (q (q (q (q (w 0x4a4095412d8992 0x64096812f0992 0x27541e040198dd6 0x4ae1f686b08253) (w 0x2c00a80190fb2 0x5400588350022 0x10742d7400b8022 0x5614789448023)) (q (w 0xcdc4c883db1069 0x66005833d0662 0x4b604f80ad0c05 0x136c26a81f30749) (w 0x5163498304825f 0x281a0d4c4e51745 0xb8441a81af89d6 0x786005833105b6))) (q (q (w 0x168c0f0876b0d5d 0x19241f1874a83c3 0xcdc00c81e10dca 0x786005833d0662) (w 0x1abc1d6850904e9 0x2bc37281af0846 0x1b5c324871d0722 0xb6c17083e707e6)) (q (w 0x784655801916fa 0x2c19e8331066e 0x2ac43ae86bc83c3 0x78441a41f3875a) (w 0xcc419b833d1322 0xf9c41a41e18016 0xcc419b833d1322 0x1a1449742758016)))) (q (q (q (w 0xcf400c86d716fa 0xc6600583370662 0xfcc65586bf0e39 0x1a9c4c8831907da) (w 0x192437286d703c2 0xcc419e801904ea 0x1b5a0f0c00b066e 0x2df434283e70052)) (q (w 0xcdc19e89910032 0x20d40f0800b0662 0x1c5c27284da83c3 0x9d6170815902c2) (w 0x2bcc2538345103d 0x1bf435584ab026a 0x19e433e88c11412 0x4ec2f543198a12))) (q (q (w 0x93c1028a3f026a 0x1a9c13a868518f6 0x7842ba81a90e2e 0xcc419b833d1322) (w 0xc64170800b05ba 0x15542a8858d0b1e 0x168c0d786af0a12 0x6a438b86a705b6)) (q (w 0x26440f0874b0aea 0xb741988337067a 0x26ba127c2e10016 0x4ec63d86031436) (w 0x13342568303026a 0x1a0437b86cb0a5a 0x1cdc3958731009e 0x1c5c127849d1532))))))) (q (q (q (q (q (q (w 0x1a142ba82750352 0x14240f086a705ba 0x168c3a581af0d5e 0x2df417082db1322) (w 0xcf419883370032 0x15dc0d4404f8016 0x1cac37b8aeb0e2e 0x13c374858b1532)) (q (w 0x1abc0f086a705ba 0x26442d1874b035e 0xb6c1988337067a 0x32aa027c2e10016) (w 0xf9c36b84230256 0xcf419883371322 0x13e41a804f0016 0x1b9432483e70e95))) (q (q (w 0xcf44c88019009e 0x13e0058331066e 0xb5a095c5530781 0x17e20d4ca05128a) (w 0x23bc00241af813a 0x4a446741e1961a 0x2bc1bd41298722 0x16cc4eb89c8849f)) (q (w 0x7ba18cc29104eb 0x602198c4f7085e 0x229219ec09d0272 0x147a1cdc0090846) (w 0x18c4319868f0dce 0x12521d2c61901ba 0x127451f442f884e 0x2a44070445782c2)))) (q (q (q (w 0x8140c244ab942e 0x29c14a82348993 0x1336142861c8997 0x13de187805d0649) (w 0x15342878cbd070d 0x1c2c35a85350a92 0xdac51086a10d26 0x78c1e0816102fe)) (q (w 0x7840f7839918f6 0x5fe02b8053000a 0xefc1e08aa91441 0x147e25086b883c3) (w 0x14d637389c50db9 0x130a2a6c0a916e9 0xc603b803106ba 0x7ec03bcb93135d))) (q (q (w 0x304c53183c283f7 0xadc28643c391a2 0x17ae5f78af28a1b 0xcea304cb1114b5) (w 0x164432d433b98e2 0x1a74349866108ba 0x5160a28a9c8b23 0x1a040b08b350bd5)) (q (w 0x18d22f5caf30e02 0x204441183a707b6 0xcbc29146179212 0x1a0437d8a2e8c4b) (w 0xc6621883188c6b 0x12f425f83570d75 0x32c43954357829e 0x86c30e44318e6e))))) (q (q (q (q (w 0x2cf40af81d08c9b 0x18d439f41d18ab6 0xc1231ac5d30e8a 0x1bdc47a85918b22) (w 0x110e23184428d0b 0x178a353c1910929 0x24ec4ef46af829e 0x24c2b946b18e06)) (q (w 0x2b407783aa8ae7 0x1ae63bd896e8d6b 0xbc41ce80bf0771 0xee64b38546817f) (w 0x176a2a3c58f12dd 0xda44b7458f8b36 0xb6415c8cfa86d3 0x27f22edcb6f05ae))) (q (q (w 0x16542ef8bd503ee 0xf1c1e485e483ef 0x230446e85a4878f 0x6be05581ae8793) (w 0x1e42010c02105d5 0x297c16d45a58522 0x54c02742db897e 0xe7c52742db85b6)) (q (w 0x17962fe89c88bbf 0x13a260c1510981 0x1dc205ec0bd0192 0x21aa064c76f0012) (w 0x2f7235dc85b0012 0x16821acc35d06b2 0x347a0d8c27b0362 0x2b3213dc3070b4e)))) (q (q (q (w 0x94a1aec5670b3a 0xec22cec2511a3e 0x71c16a45a18d6a 0xb440e085ac838f) (w 0x27b412a41c1851e 0x10c13d42d18722 0x60604e818084f7 0xcea16ac3471951)) (q (w 0x2a4361433b88ca 0x13f427d8ae08b4f 0xeb45a88cea89f7 0x3402745ad8756) (w 0x138c0a68d4e8d6b 0x69c56446c38942 0x22dc4cb81248da3 0x1b5e69280dc8dab))) (q (q (w 0x2402372c58b1531 0xbcc25f46e9852a 0x99c12842f389c2 0x138449b426984d2) (w 0x281a375c57f0942 0xadc31a46ed86b6 0xadc45a8c208df7 0x10b420e8cf08e13)) (q (w 0x2cdc12983c1077e 0x24cc46988d1075a 0x8541c8862b0c52 0x17545ae470b815e) (w 0x19cc34988411336 0x210c4ae83070cce 0x5840be82ff06d6 0x94c1e083bf02b2)))))) (q (q (q (q (q (w 0x8541c888d311a2 0x1c2c06f80571402 0x2bc42280091096 0x5f40ee8c7a8d27) (w 0x1adc4ae8cb319be 0x37c02b86930cd6 0x854057870b1402 0x244258391108a)) (q (w 0x1c2e67783be8d27 0x20b412847178782 0x1c7410a822c8e3b 0x1c765c78abe845b) (w 0x2814657801505ad 0x1a4459e80dd025a 0x328425f40158c66 0xcaa17cc14f05f2))) (q (q (w 0x14e44f747219132 0x17ae29485ea8e47 0x228439dc3ed1095 0xcbc00381a08e97) (w 0x4be250812f1746 0x2a5c06f817d12b9 0x22e44b586cd0c66 0x1d7610a8391015e)) (q (w 0x374070809f0385 0x1ef23b2c39116b6 0x21ec405820501aa 0x12ea390c7210e96) (w 0x152a3a5c2ef1a26 0x145478607197a 0x9f409886748ed3 0x19d62848245048e)))) (q (q (q (w 0x116c1968aed085d 0x6d2217c85908c2 0x211c19a41b58c46 0x188e60f89c8866b) (w 0x1ea23c3c46309e9 0x86c5824789990a 0x198c21747978506 0x1a3c0b287a99272)) (q (w 0x5960ff82d7078a 0x2e23d4c7a90d1d 0x37401f804105a2 0xe000800301c2) (w 0x954128804314c9 0xc31488d311a2 0x7fc14881a50c4e 0x18c44182d705a6))) (q (q (w 0x234467240038f2e 0x4b44d740b991a6 0x1b9c2aa8c34834b 0x189e21188db11c2) (w 0x1f0e101828f0bfd 0x1b8e148842b0dc5 0x15ca0bdc42302f5 0x1e2430b4095812a)) (q (w 0x20544848343102e 0x221a1a1c81107b6 0x119446581ef0ca6 0x185e0ac86ea8ae7) (w 0xf32024c04902ed 0xce42c740d381a6 0xce61a1882082ef 0x92a012c0250369))))) (q (q (q (q (w 0x21721a1caa118ae 0x120c58b43cd884a 0x196e393865a8b1f 0x2172326c21d0c99) (w 0x5da393c86d0e42 0x108c1d647898902 0x1e9605787a48f8f 0x1e423e6c6811631)) (q (w 0x21523e8c4230856 0x1ca425e47d9815e 0x55426f84a10a3e 0x15362a6868e8e53) (w 0xbec25e815318d1 0xc541978a070a4a 0x135c26a81a702e6 0x1b0a0b9c4a10c42))) (q (q (w 0x137c25084e303b2 0x7662928c68834f 0x339a18ac73b10f5 0x24430437986f2) (w 0x102620487d289ab 0x5bc64144d78b3e 0xa8c45980188b3f 0x238200cc25b0c02)) (q (w 0x19a2310c58d08b6 0x243c9473b851e 0x321c00247db8f22 0x194c06e88b90aa6) (w 0x7bc3738633178a 0x1f8624786db11a2 0xce23f2c607085d 0xf6c41f47e780f6)))) (q (q (q (w 0x111c21d800c8fd7 0x212c091883c801b 0x111e35f87e68877 0x1fbe00486bf0e41) (w 0x11561c8839b08a9 0x327206dc0db10dd 0xf041b5848d043a 0x23441e18a0116b6)) (q (w 0xebc36086b70c66 0xebe1c884c503ba 0x521e1c205081d 0x1c8444e839b16a6) (w 0x1b1446e86cd0012 0x21341f6887d081f 0x36c40683910782 0xd244b747f390de))) (q (q (w 0xacc1568b57168a 0x16d449988dd0dce 0x18ac319815f00c6 0x27c3b28c9d0386) (w 0x2fe4207836b015a 0x21f41cd8bc515b6 0xe4444e84c507da 0x36c40680090e42)) (q (w 0x36e3f9884d10de 0x1e041f8845510f9 0x294a06dc86f01b6 0x1f043904349842a) (w 0xf6c426439b8012 0xf9c42f40db81b6 0x30412440db81b6 0x116c0ea440f8442)))))))) (q (q (q (q (q (q (q (w 0x36e06d884c83ab 0xd0a22ac27d0dbd 0x12f428f82f51882 0x10438b45b58942) (w 0x1e06334842e8083 0x8bc5a382d9037a 0x25fc46e89390d0e 0xa2c33c867f11a6)) (q (w 0x25343eb85ae8f83 0x23445a3812b0cd2 0x18a40de846111ba 0x12ac36f88c70c56) (w 0x329401f804301c2 0xacc15687c104a6 0x27410a828b0366 0xf9c425412b8156))) (q (q (w 0x4ac255c7270367 0x89c01b84c502f2 0x1ef2095c3bb01ae 0x107c06b8227006e) (w 0x25fc1a480dd0c52 0x4ae09580dd0c56 0xacc31986e70f01 0x18c434782d3055a)) (q (w 0x22040a685b48b5f 0x139c2d784fd131e 0x16be31588dd04b6 0xab42d788570f01) (w 0x18c434782d30566 0x24cc1cd86330dce 0x5922d7c0dd0c56 0x59621786690566)))) (q (q (q (w 0x1574122856f14a9 0x5923c0c25b019a 0xa0c3d687810f36 0x17842d7827d0522) (w 0x1b9c314841f09ce 0x18ac499839b0c66 0x181a2d7c7c301ba 0x16cc21784270662)) (q (w 0x234c46888dd1272 0x1a243478063003a 0x144416c86df0d0e 0x13140d1828f0406) (w 0xab40b241a382f2 0x1a3c03187a91272 0x1b7e15687968663 0x194c0408b0d00b5))) (q (q (w 0x1a0431980e11136 0x59436d88d10dce 0xb344a240818dbe 0x194c44d80810566) (w 0x1a0431988d101c2 0x1b7c0b286e70db6 0x215c64287b68103 0x1314040884507ce)) (q (w 0xce42d781a302f2 0x4ac19c85e10956 0x68e06d83bb09ce 0x139c2508357034d) (w 0xb3628788de834f 0x24321abcc1d0ec1 0x12ae43088750656 0xfc43bc832b0ee1))))) (q (q (q (q (w 0x2432195c4ab121a 0x263419583f30b6e 0xdce14383728957 0x12ac39380091319) (w 0x1dfa255c90d074e 0x24341d380c91386 0xcae25587710656 0x1cac34088d1093d)) (q (w 0xf6c3b6449f8e6e 0xcac2d7c3df0957 0x177c13b8bea8657 0x135442842778902) (w 0x2b1437785b289ab 0xa4c266478191ba 0x1c7a117c22f099b 0x3543b0449b8936))) (q (q (w 0x1d9c10283e70ede 0x1dc43b6891b0656 0x7260e681c88e3f 0x1c7a04bc0970a3d) (w 0x26e45a54797931a 0x1e6e211850911ba 0x1fe410280d51219 0x246c38f879707e6)) (q (w 0x1c7c1f987ab0656 0x1c7e21187ac8657 0x20f2195c5af0655 0x179c0fb47978012) (w 0x12b41c089f68f53 0x20e40db85510a9e 0x230435589a91296 0x13e4298852f11ea)))) (q (q (q (w 0x2b4c34386890d1a 0x1f0615b820505ae 0x19dc5c28b431555 0x234438b47c388c6) (w 0x9d41cc8687084e 0xa3c28886071392 0x2fe436f8165085e 0x372217c05300ae)) (q (w 0x234435589f302fe 0x1a4434086330cbe 0x10bc37386db0dc2 0x59202cc20500b2) (w 0x18cc14781658dce 0x1b7c02c80e10bca 0x5fe3fd885700b3 0x3600680a105b9))) (q (q (w 0x782050c2911281 0x234450786ab0d4a 0x1a1c345868d0cc6 0xad410282d70006) (w 0x1c2216ec7b10007 0x204405442f8522 0x1ec2040c8050ffa 0x10bc3c946638592)) (q (w 0xc4c26c442f8b16 0x1fce14887928faf 0x592009c0130d69 0x29145b94165802a) (w 0x2aa438e46b596b6 0x18c438c8d011172 0x197c46e87e911a2 0x81432b86550cba)))))) (q (q (q (q (q (w 0x187424f8bbe8cab 0x340438b449f8c9a 0x18a446e87e911a2 0x127c04f80df0c56) (w 0xe443ab818902be 0x5c009449f8d6a 0x5cc05981a08027 0x14bc49440178942)) (q (w 0x2cf459d8cac8167 0x24e42338b0d16b6 0x1a3c56988d306e2 0xb5c29386870d16) (w 0xadc1028be3160e 0x21143fc883b107e 0x8040fd41a18656 0x1a3c3bd85d705ae))) (q (q (w 0xadc314863111ea 0x9544d983c083f7 0x1d1439f86810d8e 0x1d12100c2b71842) (w 0xadc61082010f9a 0x128404b4201885e 0x6c4097409789be 0x54411b87d30e46)) (q (w 0x5c19982df012e 0x96c3e5800f0e1a 0x10be2bb84df0942 0x146c222823d0b91) (w 0x165c32444459456 0x146e03785c50a76 0x146c21c85b90b51 0x147c5ee8237047a)))) (q (q (q (w 0x10bc64b844505f6 0x12843e5800f000e 0x96c26f85770e1a 0x5cc3cb883a846f) (w 0x15dc12d8585046e 0x35c1fa84df0672 0x43410042378656 0x6c416f87d30476)) (q (w 0xccc1ac8097001e 0x5cc00b83790a4e 0xc540d3858b025e 0x17b424c849701b6) (w 0xfd411b8be51862 0xce419580d70aee 0xb743ff401789be 0xcac1c88875098a))) (q (q (w 0x69a086c72107da 0x2144086833904b6 0xfb443084d507da 0xf5c3f54017802e) (w 0x94200bc017021b 0xadc2ad85530fbe 0x5ce27389a0825f 0x54366871903c1)) (q (w 0xe4469286a50dbe 0x187a0d8c053040a 0x18e4362821d01e2 0x17543328717151e) (w 0x3c61c8842d083a 0x2ad455b817d137d 0x2efc078417d83e6 0x1aac1e1881f06ce))))) (q (q (q (q (w 0x1c5c36286c911ba 0x6c40be842d083a 0x195435a849f00a6 0xe4428482050006) (w 0x21d426287ff0007 0x218439085a710e2 0x283454c40f18656 0x3c20bec42d05ca)) (q (w 0x21d443084d50052 0x1fe2014c10d002e 0x24cc11683750006 0x22e436686c50d02) (w 0xa078c8450722 0x2cbc4b740038632 0x11c42368bbf1a4e 0x1fa43a2858b056e))) (q (q (w 0x19e434080db11ba 0x139c12d822d1862 0xce455380030ff2 0xcac1f680f1108a) (w 0xe1f6883d098a 0xfb400187970629 0x43400b80291032 0x5e1f6883a8007)) (q (w 0x27f2001c00310a2 0x5ca014c5370906 0xf8c13940f18aee 0x16142b440038006) (w 0x22ac0d141738972 0x1f5a0d8c4e71342 0x139c02282e102e2 0x18a422c834a83c3)))) (q (q (q (w 0x14402380e30a7a 0x11e0b88313033a 0x33405e8cbb07e9 0xc4c300804e8403) (w 0x136c0ce804b0bde 0x7b429d8539196e 0x12e100855d02de 0x80622d841b17ed)) (q (w 0x1a1c3148c5101b9 0x5342da81a6846f 0x69e273833904b6 0x2f82019c1f90065) (w 0xce419586cf00f6 0xf6c425407b8006 0x23443b2423b8e4e 0x8f639b872b0c66))) (q (q (w 0x20411e8b5102c9 0x131421186df1262 0xcac1dd80030b46 0xcac00184c502fe) (w 0x211402c87f88103 0x131404083a707ce 0xc3c3832b0006 0xce419585770362)) (q (w 0x16600185a3090e 0x15dc19c88ab1341 0x168c001848709ce 0x5961f389ac8103) (w 0x2ad455b882d1605 0x78429c85bb0132 0xfd412d88b31482 0x69c553848701ae))))))) (q (q (q (q (q (q (w 0xce404080db0b46 0x59441d84230656 0x31220bfc00300b2 0xd7439b83c70d22) (w 0xa7c2d985390b3e 0x108c0bf827d1582 0x35c1fa8aa71076 0xc00584870656)) (q (w 0x69c273805902ca 0xce404080db0b46 0xc74630875082ff 0x237c0b7859f070a) (w 0x6c6005827d1582 0x26411ec2b51635 0x13640f685bb0f5e 0x13c0b8853f061e))) (q (q (w 0x14240d888b31482 0xf6c42788630846 0x139c001832b02fe 0x69c02c816504b6) (w 0xce404080db0b46 0x5fe55d85b28103 0x1e4c3f980a90a12 0x6c63e8884f10c6)) (q (w 0x20ec39280a902fd 0x6c41ed878f154e 0xcac0d380810fa2 0x1640b280030b46) (w 0x8142a689f28103 0x1fe43c7883b02ff 0x1640b280810656 0x16ac3a485d2834f)))) (q (q (q (w 0x6c62c587350e86 0x213c3c9817f0ff9 0xcac0b281a707b6 0x21120bfc0590102) (w 0x3ba0d3c86707b6 0xdc42d68b3d16b6 0xb5c344868b11ba 0x1b82077c6a3128a)) (q (w 0x2cec1c0850f188a 0x3bc4a2866e83db 0x81449881ed0d46 0x149c251832b0ff2) (w 0xc040807b17c6 0x1b5a139c059034e 0x1dec0d8429f967a 0x6c635b88f51336))) (q (q (w 0x123c59d85db08f1 0x1a4436e81b1040a 0x2f8c29386c11266 0x1ff40d3800300f6) (w 0x164040827307b6 0x24c40f680ee8363 0xf6c3fe81b1040a 0x149c251832b04e6)) (q (w 0xc040807b17c6 0x1ff2077c059034e 0x2cf40d8c7f907b6 0xcac31580590102) (w 0x27c05685ce83db 0x36a16ec7c704e7 0x9943bd81b90a72 0x4b406e42df8a4e))))) (q (q (q (q (w 0x54416f81a905c3 0x34042838511097a 0x7b416e899b0e6a 0xce4344862b0e7a) (w 0x1284251832b0016 0xc03d8be309be 0x16404081b1034e 0x7b607783930652)) (q (w 0x237458586ef1a01 0xc07781ed1266 0x3be02c808100f6 0x26bc0d482b312a5) (w 0x1f7416f41ed8c3a 0x74409681ed04ce 0xec42ad8395015a 0x12f417181510756))) (q (q (w 0xce4283851117ba 0x137c250832b0016 0x24cc0d881a717c6 0x164040807b0f02) (w 0x3dc027412d8006 0xec0a987cf06b6 0x2f7450384c10372 0xb8c29c8b870a3e)) (q (w 0x36c04c809f015a 0x154c2c587c70756 0x1e0413e812d0b56 0xce4195893311ba) (w 0x128425185a30016 0x20403d8be309be 0xc9c0bf800300b2 0x1b745a2408181de)))) (q (q (q (w 0xc077837f0102 0x20ec1ed884e8103 0x108c04040ef82ca 0x166001805901de) (w 0xb5c22c82ab17d5 0x17840d88205091e 0x8ec00480030672 0x1b743448059074e)) (q (w 0x7fc2a186b88103 0x1254514864b0406 0x1a2415b8b0f1676 0x36c07bc73d0dba) (w 0x240d380030102 0x20602c83a70476 0x4b627384df00f5 0x6e43f182771321))) (q (q (w 0x36c0ab85390542 0x12845f18c970342 0x121c19c857700f6 0x24096800b0006) (w 0xf6c02c83a70476 0x2dc09783ac82a3 0x35c02285270096 0x15dc4d0825b090e)) (q (w 0xce42f080db0006 0x4b404089330656 0x1641d3823b0012 0x12e5ca848e808b) (w 0x20604c8993016d 0xadc022856f1636 0x54412d85e101b6 0x4b419c832b01ae)))))) (q (q (q (q (q (w 0x1641d3823b0012 0x2e1c2d0404587b6 0x2c3459e8b5b1676 0x119c46983711272) (w 0x2b4c343868b0d1e 0x2f8c10285271452 0xadc03d81b10946 0x240d380f71266)) (q (w 0xc02c83a70476 0x5bc630412f8656 0xeb42ad88d682a3 0x54415085bb0132) (w 0x1fc3a8812f00d6 0x36c07b82b71266 0x69c00585850bce 0x2419c812d107a))) (q (q (w 0x11402c83a70476 0x135a07bc32b0006 0x1bc0dc8013043e 0x325c51381570a72) (w 0x4bc2508be301b6 0x20f407b80f100f6 0x8ec004812d008a 0x2c0018339074e)) (q (w 0xf9c3d6404580b2 0x11407780030746 0x3bc00183a30f56 0x1b6c5554045808a) (w 0x118c33b88e9170a 0x119c14f8a1880df 0xadc10281fb15a6 0x6c42108be30a4e)))) (q (q (q (w 0x1bc0d380ef00f6 0x3de00180450656 0x138c01683210d85 0xcbc62f402d8186) (w 0x2040a380470a46 0x159c2b78aa10b8e 0x644598cbb03c2 0x1e3c15b82a30c02)) (q (w 0x121c19580d707ea 0x3bc21285cb082a 0x59401680450006 0xce407b84e704b6) (w 0x317c31285c68033 0x51c26d84d90ace 0x5c436c853f061e 0xa8c30088b3009e))) (q (q (w 0x10542bb83db0fb6 0x11400180ef084a 0x139c12d8165005a 0x149c0f0402d8672) (w 0x6415186011166 0x109401683f50f1e 0xcac06b816501de 0x172c0228003090e)) (q (w 0x1bc19c80f704b6 0x6cc11d40198006 0x1fdc1dd82fc805b 0x344429c8be300f6) (w 0x179c2ca80f103ee 0x1054016801901b6 0x121c0058059008a 0xe2bb83390006))))) (q (q (q (q (w 0x1f8c3ed84410025 0xaac3b1827d0512 0xcac2bb8beb03ee 0x179c0058003042a) (w 0x171420380128033 0x1162ca85e70fc6 0x1f6c2128535091d 0x6422c8045054a)) (q (w 0x2c00185390a6e 0x9f421a8bae8033 0x2f8c31682ab0ec6 0xc10a85770032) (w 0x1d8a00cc5e70656 0xcac022882d04fa 0x179c0148003042a 0x11044c840458aee))) (q (q (w 0x9f414487e30f1e 0x2fac0fb82ab0ec6 0x641ed8029008a 0x3bc0b282150aee) (w 0x35c0018227006e 0x36c2f3800b0656 0x10ec1f688608033 0xc11380370b46)) (q (w 0x64086832b01ae 0xc05787528033 0x3bc00c8c2f0656 0x35c0018227006e) (w 0x114400940198656 0x200465940298882 0x11e13f8a56808b 0x16621e844b0025)))) (q (q (q (w 0x4ac037c6bf109d 0x64001832b0e4e 0x78c01f893c80f7 0x2a5c47780df1966) (w 0xa1436686810c66 0x4a41e08ad10526 0x21c442880af0722 0xfe10a886110ea)) (q (w 0x68a037c06f10c1 0x234c24640818f0e 0x85409488cf0cd6 0xeb41a687168187) (w 0x2cdc2018875130e 0x8543ae86bf0722 0x19ac46888d3015e 0x3c64ae86731336))) (q (q (w 0x1314078844710c1 0xb41ed83ed0656 0xc09c84a30032 0x12b4289802081ef) (w 0x1bc42fa8695095e 0x114338805300ae 0x8609c82151966 0x2512095c4270b61)) (q (w 0x4ac17584b10a2a 0x180c2fa84cd0d2a 0x1cdc4778b3704a6 0x19c454b88d30de2) (w 0x214409c82150cd6 0x154c1f3885707da 0x155c1cc80210156 0x6401680f701de))))))))) (q (q (q (q (q (q (q (q (w 0x854623832b0006 0xc09c8019005a 0x2ac0e181868043 0x27ac51c8233013a) (w 0x19e433e867f12fe 0x4e410a84c504a6 0xfb41f388510006 0x8419580f701de)) (q (w 0x4b65b583be8257 0xa7433588d10782 0x112097c15f099a 0x4ba022c0ab00ae) (w 0x840958045067a 0x131407b80ef10ae 0xb41f3832b042a 0x2962010c0030032))) (q (q (w 0x9ec183869d035e 0x13141e083bf06d6 0xcac0018019005a 0x4f4142893c808b) (w 0x193c0d7823317fe 0x2a5c477859d03c6 0x131402286cd0d02 0xc00c802d042a)) (q (w 0x1aa207bc32b0042 0x68c2c581270936 0x1b1451c87fb0e86 0x131401f83c10d7e) (w 0xfb4272832b042a 0x6401683db07ce 0xfe01084a30006 0x11407b84fb0d89)))) (q (q (q (w 0xc113803f0086 0x1bc19540438042 0xb41ed83e707da 0x102022c0030032) (w 0x100c27d80df085a 0x24cc11380af075a 0x1fec23181a28083 0x18c451c804110a2)) (q (w 0x94c4b586790cfe 0x1314022803f0086 0xfb41958003042a 0x8400c802d07ce) (w 0x214404087fa807f 0x8401f80450722 0xb41f383ed0656 0x1ec3fd40218032))) (q (q (w 0xf6c1f383ed10a2 0x128414580c2807f 0x15dc01f86bf10e2 0xb41f684e50656) (w 0x11401080030032 0x128417183ae807f 0x4c443a88710a3e 0x131405780f10d7e)) (q (w 0x139419580030aee 0x8400c802d07da 0xb2a020c045007e 0x85418b866702b2) (w 0x104429832b0006 0x47a021c02107ce 0x854021851f0262 0x104429832b0006))))) (q (q (q (q (w 0x94a021c02107ce 0x8543408a97045e 0x1c17b8ba280f7 0x1394113857702aa) (w 0x12841f6885102f2 0x1ec366802110a6 0x10c04e80ab0262 0x1141f3804110ae)) (q (w 0xcac00c802d007e 0x102408740c38006 0x166c0078095044a 0xbbc18b8abd1746) (w 0x73c06d8bdd02ae 0x30c09381ab03a6 0x4c4017807b0e8a 0xf6c27282270aee))) (q (q (w 0xfc0bc8019005a 0x12843c88857008a 0xfb44288be30a4e 0x841f3804110a6) (w 0x10c055809d0132 0x21a017c32b0006 0x1d3c0ec87cf0392 0x94c33f8631155e)) (q (w 0x199c5d18159009a 0x12f418f83170642 0x1284017851f012e 0xfc0bc804110a6) (w 0xc10a82270aee 0x641f384e50656 0x18c460140218042 0x85401086e90ce6)))) (q (q (q (w 0xcac0018019005a 0x21743c5832a8043 0xbe1e980030032 0xcaa01fc1911689) (w 0x10601780030d7e 0x234c001821504bd 0x27940018c0f0d0e 0xbe017804107a6)) (q (w 0x10664688b10e05 0x233c4bf8689018d 0xa2c19583d310a2 0xf5c00c83150006) (w 0x30743d7402f805e 0xbc00c886d0006 0x37446a822c805f 0xc1f1883b015e))) (q (q (w 0x10e01780210656 0x8441f8081005d 0x1fe2022c0430656 0x8400180450ed6) (w 0xa2c19889c8808b 0x1f2c00387290376 0x20ec1f1883f17c6 0x89c2bb81790d26)) (q (w 0xbc1dd80190006 0x137c25088450656 0x1ee02280211082 0x328c2498a7710d1) (w 0xb1c160872b0db6 0x162c0f884630886 0x10c41f8bf90346 0x210426f807b0ff2)))))) (q (q (q (q (q (w 0xbc0108003108a 0x1eb2001c0450656 0x10e145802f84ba 0x6400180211095) (w 0x6612d83388007 0x129a010c8f71691 0x1162a4854f068e 0x1ee15b84a9185d)) (q (w 0x152435081bd0561 0x1aac1828cc917ea 0x1ccc5cd88f50d96 0x1b9447f872b0e62) (w 0x14242948193093a 0xe0434240818b16 0x142454c88ff0e56 0x2562c5849d0a52))) (q (q (w 0x109c24483b90b21 0x127443b8533012a 0x25629485090b16 0x12a04bc1610991) (w 0x9ac33489290432 0x1a443238125022e 0x2ecc3a281ff0406 0x14a415e846b179e)) (q (w 0x25447b86e48097 0x30e2a98926812b 0x31e1bf84610915 0x36e0b381690349) (w 0xce2078c3ed1011 0x19d419c40cd819a 0x29c3058ab881ef 0xa2c1d0411f8856)))) (q (q (q (w 0x49e1c082cc824b 0x2852095c2210671 0x1fea097c58d0832 0x1f8209ecc8507d6) (w 0x54623289610606 0x1d9c0a8842b0d3d 0x30740018803027a 0x15142d9413d8f4e)) (q (w 0x18ac31988dd0dce 0x1ff20a8c5ff01ba 0x4f64058be1027a 0x54e36087371519) (w 0xce20a3c1470671 0x91c19c41578486 0x5be122833882bf 0xce20bfc2490671))) (q (q (w 0x2ec19c41878496 0x30606083388177 0xce20c8c23f0671 0x65419c414b8296) (w 0x68610f8338832b 0xce20d1c2990671 0x89c0aa414d829a 0x696151833882ab)) (q (w 0xce20d3c97b0671 0x2b0419c41af9342 0x24e11380928367 0xce20ddc2a10671) (w 0x2a9419c41bd9542 0x72650883388387 0xce20e7cb550671 0x316c19c41d196ca))))) (q (q (q (q (w 0x7865fe833883b3 0xce20f1cb4d0671 0x83c19c40cf819e 0x7c61138cb883db) (w 0xce20fdcd510671 0x178419c420f8482 0x87e30083388433 0xda110c7850671)) (q (w 0x89c0e24037844e 0x3ce0798338838b 0x48a112c5dd0671 0xb6c19c4123844e) (w 0x2f605e8338844f 0xce2116cc910671 0x103c19c422f8686 0x8fe3cd83388477))) (q (q (w 0x21520b9c1730671 0xbca120c85b0006 0x14a418242438942 0x11340094245893a) (w 0x10340bb4247887e 0x236407740fb81f6 0x244324177856e 0x8145d342498482)) (q (w 0x25ba12dc7ad0497 0x2374680867b16b2 0x68c0bf425f8a12 0x25443a642678342) (w 0x9ee0e184be84ef 0x49a142c2830e75 0x243904293884e 0xa762b2815e8533)))) (q (q (q (w 0xa7e10a82891609 0x10a407a810b0929 0x119c12c896f0c76 0x23a44af8b0d08d6) (w 0x18ac314863f11a6 0x2e0c06e828d0502 0x26a4373809910ce 0xadc3c9855f0e8a)) (q (w 0x3d615b80990c1a 0x9a42ad87c7052d 0x24cc469825112be 0x18340df862b0c52) (w 0x3344278b8301ba 0x42e07e88670132 0x130a12cc2b70bd5 0x3322140c4ef029a))) (q (q (w 0x30cc4a440218042 0xa8e31a82a18aaa 0xadc52685290121 0x14a40b086fa8123) (w 0xa7604c829c854b 0x1eea04ac4230129 0xc2a155c28b11f2 0x1eea158c33700c2)) (q (w 0x1cd449c82bd9896 0xa541b242c18b66 0xb2e698886a858f 0x260c102816109a5) (w 0x3e3be8051001e 0xb3614585e50ef9 0xa2c16686b10fd9 0x14420a844f1142))))))) (q (q (q (q (q (q (w 0x32c0078834859b 0x21e416680bf1942 0x223c1f482f107c2 0x113c503400f8942) (w 0x5e44c180bf089a 0x12ec01581d302aa 0xbc4007832313d2 0xa046208194801f)) (q (w 0x31040e7402b85e2 0x4c40c54155896a 0x8140aa84c302f3 0x281c015c02b1012) (w 0x2fc095844d089e 0x1441f4877d05e2 0x556191800f019a 0x113c503856f0055))) (q (q (w 0xfa43be82f1089a 0xc8c00780cd00a2 0x260c10387588057 0x88402e81310a0e) (w 0x328411389e90976 0xc8c43c81550056 0x1df4178800b07c2 0x3e00780cd07d2)) (q (w 0xa244e489df0fd9 0x29c07186310d1e 0x1df4007879f00a2 0x115411d402b87d2) (w 0x1a40a682091306 0xfa43be88090fda 0x414381415580a2 0x186c49c8c8d0106)))) (q (q (q (w 0x1a2c346868f06e2 0x1c0a082c385040a 0xe14083810303ca 0x42430d80828207) (w 0x40c07180410c5e 0x8141c2810513be 0x20e27987688083 0x8143be81790475)) (q (w 0x38c59e80828207 0x1a3c1b889390a06 0x40c13e89c90d16 0x19402e8835011a) (w 0xe9c0aa80410eb2 0x3c3cf8051112a 0x3e01583e90efa 0x3c015c3d110d5))) (q (q (w 0x1061f08878801f 0x26c3b4400f801e 0x1b6c06e850309e6 0x313c404405d8c52) (w 0x5bc0a686cd04fa 0xe3c1d9822d0782 0x1b9c2b540658ae2 0x18c4319845b0d1e)) (q (w 0x33406e818d0f3e 0x186403288f30132 0x21e41e8886b112a 0x223c1f4877d07c2) (w 0x89a032c2ff061e 0x764650839d0636 0xbc4005806503c6 0xc9413084ba80cb))))) (q (q (q (q (w 0x1a34355800f05e2 0x223a041c27d1392 0x20c270818502c2 0x8144e4868b141e) (w 0x4c40a6827d1012 0x15b41d9822d02de 0x542041c0650ae2 0xe0c450842b0522)) (q (w 0x172046c879096e 0x55c1098161137e 0x3b443c8895011a 0x13bc4478809040a) (w 0xf4443583a709c2 0x2641f4877d07c2 0x20d401d80cd0f3e 0xbc406788f30182))) (q (q (w 0x23604c80ec80bb 0x141c2a7872d0e31 0x1b8c450808d0706 0x1e7c04c8879040a) (w 0xd544da408d819a 0x26e1788281044a 0xdf404d808d1011 0x20c479805d064a)) (q (w 0x3c1f4877d05e2 0x221a02ec06507c2 0x24e463d84950702 0x1a1c347845b11a6) (w 0x58410289c9067e 0x84c57d809680cb 0x9f40c3816f0262 0x584269805700ca)))) (q (q (q (w 0x1bb2032c2050922 0x138460584bb00b2 0x2e1444788a30942 0x105444a82f100ca) (w 0xf8443c820500ba 0x1741da83e90efa 0xd6c4da40598056 0x20242778281044a)) (q (w 0x3c178805d00b2 0x1761da817e80b3 0x172032c35b1882 0x178c2b780650b7e) (w 0x176178814d0502 0x19602c83e904c5 0x22541d2405d80ba 0x1e7c0fa888f0efa))) (q (q (w 0x16404c80cd0322 0x1661e8886b07d2 0x3284032814d0bc5 0x10402e82f100b2) (w 0xfa408f877c80b3 0x176450804100b2 0x285409781ff0a8d 0x22544988d31067e)) (q (w 0x21ac02088a1024e 0x1e7c123836107a2 0x160a02ec41500ba 0x15ca032c0dd167a) (w 0xa2c02e40838826 0x292202ec0591142 0x228469888e10aa6 0x14c0f5408d85fe)))))) (q (q (q (q (q (w 0x14e23288c90cda 0xbe440481810f76 0x2fc027801b0196 0x23421584190f3e) (w 0x1d2c28382ff061e 0x7d450384bb0262 0x225417884a109c2 0x21ac02c88a1001e)) (q (w 0x1df4020805d07a2 0x17dc1de401b87d2 0x14ac18088d10dee 0x194c3f2408d88c2) (w 0x202204bc6311272 0x20d402980cb0072 0x225401d80010606 0x22843dd8bf9111e))) (q (q (w 0x6c1f4877d0082 0x17405f83d110d6 0x19b400e81ea8003 0xe623288c9031a) (w 0x109c2878ab31791 0x194c23b823280a7 0xe402988870156 0x1e7c00080970e6a)) (q (w 0x119444788950996 0x60400d87bb17f2 0x22841f4877d0082 0x17602c83d110d6) (w 0x234404bc5fb012d 0x60402e866b0ce6 0x223c02c88a1112a 0x11941f4877d0036)))) (q (q (q (w 0xf4443580410f76 0x25e51c809680bb 0xc0c0008c8f12c1 0x119400d888f1142) (w 0xf4443580410f76 0x20241be85cc8003 0xbfc0558137035a 0x2afc0008039151e)) (q (w 0x225404b873500a6 0x2fe42328059001e 0x21ac45087bb0c32 0xfa43be804107a2) (w 0x44402e801b111e 0x11941f4877d00b2 0xf4443580410f76 0x1b9c64c85cc8003))) (q (q (w 0x194c0c6863305fe 0x1df402c80ab001e 0x1c6a00dc04107d2 0x6c4048057026e) (w 0xfa43be80590156 0x6e01580411a62 0x37431986e70579 0x1054227879f014e)) (q (w 0x10400083d110d6 0xe61f4877d00b2 0x2c27786af0561 0xa1c28c405385e2) (w 0x272410287050a92 0x4c029880900ca 0x124c3ac837d06be 0x168c2518ca3150a))))) (q (q (q (q (w 0x1df400080590082 0x1b6c314868707d2 0x2a8c08b40538e1e 0x158c02986470a4e) (w 0xfe420085950d9a 0x228c04188f31942 0x1864651809905aa 0x3746258bd90096)) (q (w 0x113c05f87bb08ca 0x225417883a701fa 0xdc44780410b46 0x18a41e8886b0002) (w 0xfa43be80590db6 0x14e601879e8097 0xfa43be80590096 0x2fa40a1404b8c52))) (q (q (w 0x25fc373823509e6 0x18ac31982050406 0x29c14480dd0bfe 0x23cc04c81ac80bb) (w 0xefc443838f0702 0x1eec23288cb03de 0x6c44a803903aa 0x401b888f0082)) (q (w 0x12c46883d110d6 0xe61f4877d00b2 0x2643cf844f11e5 0xefc06e805d071e) (w 0x124c37386330c32 0x181c44a84a315da 0x223c2fd801b03de 0xe422c8001006e)))) (q (q (q (w 0x16402083d110d6 0x1eea01bc3e90efa 0x21ac46880370826 0x274547403787a2) (w 0xa1c3dd80dd0d32 0x2cf410289c905ae 0xfe4009404b912a 0xe9c07e835f086e)) (q (w 0x17341bb80530b46 0x3c44a804b1012 0x1a1c00080590036 0x1d64651848f0c52) (w 0x124c1bf837d150a 0xfa43be80370db6 0x6020803908b2 0xa7a007c9771011))) (q (q (w 0x15d43d4401b856a 0x80c0e38548806f 0x9f446681a48073 0x12e2e88bad0aaa) (w 0x17a42be847d03ed 0x1766038bba80a7 0xeb41a280ad0d2d 0x240d840658756)) (q (w 0x3c3fd8809027a 0x1ffc07887f8801f 0x18cc62c400f801e 0x26e2d382988107) (w 0x1f6a049c0930bbd 0x9743dd40a787c6 0x1eba05fc9b104fa 0x1712060c84f08f6)))))))) (q (q (q (q (q (q (w 0x32e2ca813303e2 0x1712067c1831661 0x42076c5c3162a 0xf343d040118b1a) (w 0x2443740f18fa2 0x26c3ca410390be 0x41e2ad8ada820b 0x3c43784ed0431)) (q (w 0x94c1288161056e 0x37431488d3020e 0x6943ed84250152 0xc124898d0192) (w 0x42c07a40c9909e 0x2a605482c281eb 0x1eba061c0c31755 0x41e10281611762))) (q (q (w 0x4260018865001e 0x13c41f380c10431 0x20f4084898d0ee2 0x1dc4054884e8217) (w 0x9f4085886f131a 0x6bc278883c8153 0x5340f641118212 0x2a43c941178392)) (q (w 0x640888117034a 0x174a054ca6d0212 0x2dec03b411192ca 0x1d1435680390bae) (w 0x234c34086ab0d0e 0x84c43182510cfa 0x61c0b781db029a 0x1f5443380f501e6)))) (q (q (q (w 0x6400188650a52 0x17b4430886f0c26 0x26343b881090216 0x1ab44b740398152) (w 0x58c46082030e22 0x2dec32581b7069e 0x265c24e85291352 0x53443182b705a6)) (q (w 0xc43288670262 0x76c13e886110de 0x3ce27684bc80ef 0x218c07ac6ad0b21) (w 0x23d4355864b01e6 0x1544343868d0dee 0x70c15b870905a6 0xc432852910ce))) (q (q (w 0x192c07a40f38032 0x1a3437b88f50d56 0x14a415b82d30d0e 0xedc26140f5893a) (w 0x3d443184ed0192 0x3cc001886510ce 0x16f43ea81bb00ee 0x17b4430803904fa)) (q (w 0x424085886f0152 0x1de05786148073 0xe44c681770ee1 0x3a01cc10b10de) (w 0x53400740a9833e 0x2ec095815e8193 0x20ec212878e8177 0x3d60bd829881e7))))) (q (q (q (q (w 0x3a084c36f10a1 0x66c007405f80be 0x45e00188648217 0x4a040c0811085) (w 0x1e2208fc4810906 0xd0400641278afa 0x29e1eb80a6801b 0xa62097c4110531)) (q (w 0xa2c11840a18142 0x4de20c86208267 0x3a09ec20d001d 0x13b40074143828e) (w 0x536278800e828f 0x3a0a8c4ef001d 0x82c007415589d2 0x1ae035800e82c7))) (q (q (w 0x3a036c06d001d 0x184007406780ce 0x52e0a5800e80c3 0x3a0b6c16d001d) (w 0x524007417182e2 0x53e0a7800e8293 0x3a034c069001d 0x640074177831e)) (q (w 0x5e60cb800e8033 0x3a0bdc19d001d 0xd14443400f8332 0x1b9c07a83c1168a) (w 0x27c05686c10d9a 0xe4436f84a5002a 0x7c119418197f2 0x222a00fc0ab01be)))) (q (q (q (w 0x306206fc8950006 0x1bfc32d418388d6 0x320466241858e86 0xda20c5c2b5040a) (w 0x2bd4306849303be 0xae43dc411b8236 0x18a432084930236 0x37431986e715ea)) (q (w 0x21ac2c9885a8237 0x1a4030804e831b 0xc3c0b884d880d3 0x534098800e831f) (w 0x331451681f902b2 0x1a0454b8a29149a 0x64610a82b70d22 0x65605485410215))) (q (q (w 0xefa048c1610121 0x21e20cbc3c106d6 0xae445e41998966 0x85c5c185ff085a) (w 0x2bc092847308de 0x1de145824f00ee 0x49619681691a49 0x52628e81490979)) (q (w 0x66e0e681d30151 0x5e2073c0e70659 0xdfc5db419d82b2 0x6b610488e6833f) (w 0x16ca0d7c2e51779 0x17540088abf0a1e 0x23744ed87c68023 0x4a0d8c4231266)))))) (q (q (q (q (q (w 0x2c2cd89ef00fa 0x6de0cc877280fb 0x55a0a7c14f0485 0x5c402741bb8342) (w 0x7263758243038f 0x73e25084e1144d 0x39a01ac1bd0069 0x217a0e9cc0516de)) (q (w 0x85c02341d99a3a 0x2ce23380b2808f 0x6b64e38d550359 0x124c041c0830dcd) (w 0x78e073860c83bf 0x17fa0f2c0af008e 0xdfc57680e719f2 0xdfc07341eb815e))) (q (q (w 0xdcc0f6c92915a6 0x29f2080c0470202 0x8543b1827d1246 0xad41ed87aa83e3) (w 0x105c0f141f183e2 0x11e05780470842 0xdfc3dd846903bd 0x7c458f8895008e)) (q (w 0xf7c3b641df882a 0x7c61ee877c83c7 0x77c2d781f59092 0x2a5c47a804a83bf) (w 0x1c1c37386db0a0e 0x14a4233837f0926 0x11c23381008097 0xadc0578421082e)))) (q (q (q (w 0x1d540358190808f 0x21145f681ad0e8a 0xadc02384f901be 0x64444a80468323) (w 0x3fc13f81ec808f 0x64644a87bb08d6 0x14bc50c8cf91609 0x108420b81910a62)) (q (w 0x16bc15b8215112a 0x1d1a023c1df008e 0x11c08a419180d6 0x6b41ed883a835b) (w 0x11e0d683d3008e 0x47c06585210389 0x241401b89230bce 0x32e00585790006))) (q (q (w 0x6b6023826d1141 0xab410180230b01 0xb645a08a170692 0x1a443408a97181e) (w 0x161a011c2150516 0xf4c38f41c5828e 0x1dfa0efc1ad183a 0xf4c42e847b07be)) (q (w 0x1ef402381ad03be 0x20ba023c04703be 0xf4c02141ad8516 0x46a0efc423022a) (w 0x46e4cc828704fe 0x163c0e787bb110a 0x7b622c80af112a 0x22544518b250201))))) (q (q (w 0x216c0578421082e 0x11640f681019652 0x216c44788490842 0x11c0ef88a11652) (w 0x46e057811a83db 0x4c1cf80931355 0x128427081cf0622 0x46c3dd40938afe)) (q (w 0x212444a8093110a 0x216c2108101111e 0x10540ef88a11652 0x17fa049c1ed008e) (w 0x1a8c0f282b91a0a 0x24c3dd80af08d2 0x216c2108417112a 0x24e02382051652)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354811519177),(1,2040039),(2,25389360799403214108672004),(4,16979255381),(5,163),(6,8302030241950000717958),(7,8560081975006121230376),(8,119697676230352540797616188),(9,14631420108),(10,130870832136730329187950617),(11,136904298889300),(12,136901613223976),(13,3557023773),(15,11364455386441161318405),(16,4686036001307274756156),(17,15975443376066921930777),(18,32039855012066195602448405),(20,139103053660317),(21,136353737678934),(22,16913473660),(23,116553870180405),(24,70126146921143557438939268),(25,97313088004158),(26,4706086068665628226504392199807028),(27,9408979025201693687970),(28,139104932773974),(31,4612122914325855936532),(32,136353737678944),(33,116556621840437),(34,911156513711617640744901541932),(35,968327252440162344),(36,126455515504777),(37,5131994370796182541372621161357337),(39,9798992004),(41,9408979012007419895970),(44,1117018615965098036),(45,1475820599486753849348),(46,38386973823958131698540569),(47,84121834545192),(48,110510113611816),(49,176477454934023),(50,56494340003892728147200714242853027865),(51,84121834528808),(52,110510717607976),(53,110510650499112),(54,110511187370024),(55,67707742059714627722715161),(56,8301940153461960220805),(59,37782842964560688516947993),(61,69825901346869),(62,9408969993260071264399),(63,53332488470545),(64,569512869048291660868874895446),(65,194069506990105),(70,1860043277463117903),(71,51679127052307),(72,69825901010985),(73,74961333375479198486274073),(74,314474552821523216905978691669),(75,8701463237016722642909799620222994),(77,47834460299289),(80,572004987136352281),(82,20605184100368234123130373145616359430),(83,1139547610023165980),(84,8560118009300698333224),(88,8412165710906781261906),(89,572010484359356478),(91,900805697582309397),(92,227054990180414),(93,828752501658509364),(94,86321663098932),(95,9408979024652139143221),(96,963886874261626905),(97,38387453493361539474432020),(99,1585320401323089999),(100,125905154768936),(101,77078356174451174844629045),(102,117108525670452),(103,4686022490508392906822),(104,954848893111279751),(105,77077101642719676408676486),(106,436896998315393055),(109,262474421304563420480747544597),(111,876646),(115,3911115110478942519345),(117,202317387915312),(118,9445872513899270996140),(119,16710811732),(120,1135023664799686749),(121,954873082635100253),(122,1531277205459083332),(123,455615737116792044564228309044),(124,9224371956933029240979),(125,77380661402825823706374290),(127,572010483016966175),(129,1144053407936053374),(130,8264843959346146222105),(131,117654657089577),(132,1008922871139590228),(133,8560118003803140194344),(134,16711868512),(136,4686022494357153251390),(138,16644759636),(139,136903559790678),(140,1117016417478754461),(143,140202699579596),(144,1842018980395655174),(145,1139537709519003701),(146,2150190460839137092419279904776213),(147,1153061707776221399),(148,3210116313280722411545),(149,12013690932),(150,846781817689703084103733133316),(151,1878068120661958733),(153,572025876313972756),(155,563009333559517271),(158,97318390079528),(159,15385071001762416197637),(160,102769025226775807180046341),(161,95118829191208),(162,59485184138905808780496886024922054700),(163,136904835899432),(164,9335097462319832473640),(165,90718635196456),(166,136904835670056),(167,1040457421493936168),(168,128108474212392),(169,15938549880221713530900),(170,128108608430120),(171,846777896962129972),(174,49183586034506049984300433177456033796),(175,828760198978109492),(177,97318524297256),(178,16711852118),(181,10847144907794660253702),(182,96218475716648),(183,846777896961998900),(184,127004801294376),(185,1139547609217867828),(186,562997787881807901),(187,101716034101288),(188,8560118009300832780328),(189,8560118009300832550952),(190,4612235513112969232461),(191,846774597487591476),(192,309517050156031032580393738265),(193,69825498677279),(194,1927610466415919174),(195,846777896022474804),(197,56628405936159),(198,139654621479124),(199,8781695141206379520040),(200,7416275740093831118864),(201,1616862093603823717),(202,70126183868674899044253736),(203,188022327492687),(204,15033639008),(205,8744801627218558124072),(206,8560118009300697546791),(207,193520556695583),(208,12550823988),(209,103916399468596),(210,139100905775156),(211,9445872513898733871156),(212,14906410421716085211177),(214,68723033759764),(215,1603336999258464333),(216,15385147560759206051860),(217,851275997957562420),(218,32039855012066195602448388),(219,15033171992),(220,102266259734690),(221,846779546632224820),(222,1022420481855488052),(224,14020966716627682312237),(225,1022418281489924148),(226,9445854497301805334568),(227,1040423332942479400),(228,69823915659915025624219688),(232,77380587498732847335899188),(233,96718677732619805124034591),(234,188022998655063),(235,15906668685),(236,9371900838335818244189),(238,93997893635188841955663892),(239,968342645871714357),(240,1153060607525888052),(241,136903627702296),(242,262470492295739762522206937113),(243,3726548580652896616489),(245,17614238560736589261756672185916047385),(247,188022797295635),(248,136353871896600),(249,309517654545131344502293037076),(250,16644759576),(253,55617007907890002828402740),(254,262470492037476317947100209156),(256,53332421566493),(263,611612505554079163135789662260),(271,1139511871331786804),(272,8560320698774203703348),(273,572025878931275826),(279,70126147105804338179899444),(283,1855534177928323097),(284,6912720937),(286,414377897042845716),(287,1032497608812508673511202136116),(288,14227914836),(290,108210888704659154067439694),(292,1139537163924963430),(293,6912548895),(294,6912925703),(299,1148554259522642124),(300,69825901404201),(301,116555145445417),(302,4026966047),(303,8458074321772828756794144199131180),(307,842263300809064500),(308,20804247611),(311,11806393638217872670749),(312,423386195809214484),(313,56494725384532895667503592560985808902),(314,563009333223718953),(315,21542256671),(316,563000536660877337),(317,70126147029240944149037108),(322,1842040974185308206),(329,68725986926652),(331,307041168527758110209454997532),(332,8322211925),(333,9335174025161892888702),(334,1112490274036547605),(336,572024780023980070),(337,572017632728301606),(338,69827176489001),(339,75566055071188231870718099),(341,9150157086438265118773),(349,222122824515644),(352,74958012988567528464375868),(355,68723033743385),(356,8523538463),(357,136353803935839),(359,32988905807892),(360,391859901523542054),(368,1824111786417397766),(371,3557007385),(372,123151745253429),(394,138555176222816),(406,1837526928123871308),(410,63140865368411049205159431708470730758),(413,436899747228794911),(425,9445872513899338244253),(427,83571272753176),(440,3449113),(445,3468379732013882744852),(449,9335169523762027266236),(461,1531277205459083284),(465,53332488675359),(482,4161142822),(484,15385147566807593812028),(485,136341992185864),(514,6937376459776095602610326112280601),(517,139654688678014),(521,188022595969055),(527,227055661408287),(536,209464347910182),(539,307041169708493863709275947036),(548,3468379732013882777625),(555,3984960646211441074212),(558,14610393321811267543116),(573,46732801204249),(575,15385147562959034818613),(578,77078356174452266839613481),(584,56630687875113),(594,4612122914325990154260),(597,136903627309080),(601,136904231297120),(615,1860055372158091323),(616,4686036005155565453360),(618,1139533865390080096),(620,1071984270166769830),(622,262470492295739762519723646982),(634,69827377741911),(635,70126220870269782511984775),(639,38387896242240905932324934),(640,572025879065829446),(642,572025878931275824),(646,572025879065493552),(658,138554371571884),(677,15054128489496455135261),(684,123315045764145496264917068),(688,196819494387759),(705,1842001386330562566),(722,954848891298807869),(731,900788651461107797),(736,4612176960270029504558),(764,216055242866692),(765,1540287703718486023),(766,21542150152),(767,32988570263572),(769,222652312633348),(770,15790890358139135819805),(772,68726725001276),(774,34088081891348),(775,1878069772278399068),(776,59378997100592),(779,1040457422434017319),(780,56631359103055),(785,23958356009),(787,4612172460519766794271),(792,3514649),(793,3547417),(795,1008859098793811993),(798,436896998315434015),(801,13209454080476299665487),(802,3514655),(803,3547423),(808,3252519),(809,18790686725),(812,314474552821487180410968842286),(815,3547433),(816,1769972933713313868),(817,123153825923159),(820,1842030525603495980),(822,436900846740570182),(829,309517049787042102961060036652),(832,3547447),(833,51679126953991),(840,3547457),(843,32040223973969267557703684),(849,1824016129241759820),(851,436899746758729748),(852,1878068121400131634),(853,3481969),(856,53332488454161),(861,139104865665236),(863,563003285439946777),(872,138551150108828),(873,311992929976338370547801489438),(874,572025877991751711),(879,1024059),(891,3383655),(894,3481959),(899,495455339148984400),(901,6936846558568128991572802887278598),(905,4058770141607283261478),(906,486442092244631600),(915,138552828133500),(919,21475328059),(924,1787975784867209222),(934,20804059167),(941,572013784034836511),(957,210015244632123),(966,20804157471),(974,69825901371479),(978,4612122914324513988633),(992,572012684523585577),(993,69825498636350),(994,563003285439946772),(996,463918595878305799),(999,16913375373),(1000,954848891298914397),(1004,8486457093106046279701),(1009,1148557009912176828),(1010,871547570499917311310936719364),(1011,8412152194057900466201),(1012,1878069770868924493),(1013,136904231805024),(1014,1117003217700716560),(1015,436896998315434009),(1016,4612235513113841639501),(1036,136904500322404),(1037,136902686785560),(1044,9445881522749001416890),(1046,1638463),(1048,463926290513469460),(1052,210015244501051),(1083,1720444885033345118),(1091,262474421489161483201370275844),(1099,1787968085936906244),(1107,21475328031),(1116,188022797295701),(1117,436895897260105753),(1120,3416421),(1121,4058770140507771895876),(1128,3383639),(1129,3383607),(1134,3416445),(1154,1148557009912430812),(1157,16711360596),(1158,688152),(1159,136899398893592),(1165,786456),(1168,34087410802708),(1169,1148557009912299708),(1173,101715093651496),(1176,8389361709),(1177,3416405),(1178,202317388062737),(1180,3514721),(1186,222108462866476),(1189,210015244730462),(1200,436900847076171846),(1201,1144051209650290712),(1207,32039854985043497118449708),(1209,69827377725500),(1214,53332622688273),(1221,13490135126),(1222,1253462),(1228,454896551270359060),(1229,3514709),(1230,1148557009912398008),(1231,9297843613625530097688),(1239,1819512527466643500),(1246,69827377815605),(1251,21475344401),(1252,21475328041),(1253,21476286524),(1255,900773257627213877),(1256,27649359932),(1260,175929175973948),(1274,3137879),(1277,572010484359102495),(1300,21475876912),(1305,13134545706772720951337),(1306,572003885477257241),(1307,9371648620261259255829),(1308,3514711),(1310,109957673115735),(1313,436900847075967036),(1317,1387177410411536409),(1325,563017030878871612),(1328,391859901523238932),(1335,136903559659604),(1337,1035945576267300947),(1338,208915598884909),(1347,69825498636373),(1348,228712445124700),(1351,218254266122244),(1355,3547445),(1356,1711436586065633372),(1357,1603350193733673028),(1358,1783483730447679532),(1363,125357748363373),(1368,37783433354950489835978772),(1370,15200680126069894455316),(1379,2576140874392596791768803086647340),(1381,1333121018595975206),(1387,157236471259150),(1389,414377900465397780),(1391,1657393387718418480),(1395,11438134387408771989627),(1398,1837526928593731665),(1402,1585320401255964703),(1404,24696938544),(1406,1612345298226036777),(1407,153937332346899),(1410,4161241138),(1411,572010485097603134),(1414,20804255763),(1421,414377899123220500),(1423,2031679),(1427,136347965464671),(1430,16644743254),(1437,193520556744781),(1438,153934379556871),(1442,1585335794821406800),(1448,208915598762076),(1449,208915598639163),(1451,1711543788650594349),(1456,1603340847884836932),(1457,20605184100368234123130370946324545540),(1462,8781695141208057897161),(1468,1026937276494618756),(1473,34088887197716),(1488,18858631262),(1490,56629009973289),(1495,9408979025202096079020),(1497,572017632325533727),(1503,208915598770235),(1505,1116961433574891605),(1506,436900847076171858),(1508,436899747228958751),(1509,59380138213393),(1512,4612122919274464075836),(1530,1603340847884836900),(1532,68725987041367),(1533,4706086072895540253909463344054357),(1538,21475229727),(1541,9408884439714182586569),(1545,227055460081702),(1550,8389042207),(1552,210015244730478),(1553,1117015861279514709),(1555,21475172383),(1557,51680402202650),(1560,1148554809748234424),(1563,423372453188984858),(1568,138554371571901),(1576,1441203012210237461),(1577,170428396429350),(1590,15385147560759206117436),(1592,227055460081726),(1597,20804059155),(1617,193520556818509),(1619,1571814550109012044),(1632,1540300897388216351),(1637,4686036001307274756144),(1640,227056332455986),(1659,980480551374920169679061950533),(1675,1932095923027591238),(1682,1842018978516606982),(1686,1116978479696093205),(1692,136347965448279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752868 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11c049818b0f75 0x572049c84903e2 0x1bd4143827f0cbe 0x4061028a3303ce) (w 0xdc2f38353023d 0x21fa01bc00b0b2a 0x248c01b827d03ce 0x46e00182051122)) (q (w 0x2ecc143827f158d 0x1ed407fc0ff13f6 0x222c1d4811b1126 0x108420b8415040a) (w 0x46e00184250f32 0xdc13e899910fd 0x3fa0aec0031246 0x57444987b51116))) (q (q (w 0x109421087990236 0x8141e98241082e 0x77c4488047082a 0x2fd207fc0930006) (w 0x9f442981390c46 0x241449180370a0e 0x1d6c3d6411b90be 0x46e1e982050236)) (q (w 0x46c065809103b1 0x11c20a83d310ba 0x46e07f809303be 0x40209cc18b0f79) (w 0x28cc460871115f2 0x8141d480b50146 0x4060c587b28147 0x40401b818b0f7d)))) (q (q (q (w 0x4e420a80a3006f 0x24451b40a38122 0x105405180f10196 0x7aa051c831074e) (w 0xdfc0f282b9055e 0x28c01b81388203 0x1e8a01bc091082a 0xdc07880cb0122)) (q (w 0x105408d83a7084a 0x3fc04981df008e 0xf4c1eb8850806f 0x18dc3b94047806e) (w 0xf5c01b804707be 0x21e41e7885a808f 0x1eea048c047006e 0x11c3be8091146a))) (q (q (w 0x28e0d688a08127 0x21e404980531145 0x2c0238415006e 0x24405787bb0146) (w 0x21e41ec80470efa 0x44201bc037008e 0x108c42a40478a52 0x267c3b740539122)) (q (w 0x24e2b081448123 0x1eea051c38112dd 0xf4442d80af047a 0x2be3be80371092) (w 0x2cec24a8af50201 0x60c3dd40838106 0x3fe00581b88197 0x7ea080c00b0365))))) (q (q (q (q (w 0xf74057400b8016 0x4461f2885a815f 0x212208dc45f0b81 0x11ac06140af815e) (w 0xdc04187aa8187 0x2bc1e9883b108a 0x1afc42540378eda 0x1dcc31b88508107)) (q (w 0x2bc01b83d707a6 0x4e612e87aa806f 0xde01b83df015d 0x26f409987d90eed) (w 0xf6c0574133856e 0x11ac3e04037806e 0x12405440af8f6a 0x20c41d404982f2))) (q (q (w 0x215435f88908107 0xc0423884fe828b 0xd341a388c282bb 0xc0423880ce82f3) (w 0x27d443b418b8b16 0x6b61c884751982 0x5e20d9cca70865 0x118c0d9417986a2)) (q (w 0x5e403d829907f6 0x345a0bcc529093a 0x11c406781850aa6 0x444281790602) (w 0x48c35d888f1092 0xdc43588951142 0x1b543dd40cf9146 0xdc43588a30516)))) (q (q (q (w 0x34e403d40cf819e 0x21ac091888f1146 0x33c15588a1006e 0x1ee01b886b1146) (w 0x230409f81b51535 0x186428480dd0c56 0x25c3798b60819f 0x1424067809d004a)) (q (w 0x30743dd40978c32 0xf2434481d2819f 0x1c1a012c509004a 0x941bf866d06da) (w 0x22541bd87bb0a12 0x44428509026e 0x228414586bf10b6 0x109c165803710d6))) (q (q (w 0x21ac09188a10efa 0xb044478849006e 0x212400088850a12 0x228414586bf10b6) (w 0xdc435888f0246 0xdc16540258efa 0x4fe14484488247 0x8a424989d917e9)) (q (w 0x1aa436d80dd0456 0x234434886331182 0xff40ea86cd0d8a 0x186424e843707fe) (w 0x2a5c00f413f827e 0xe6437388870c66 0x2f14247855b072e 0x16a00fc13f12c2)))))) (q (q (q (q (q (w 0x38432981ef126a 0x197c46886ab1596 0x1b8426383030c66 0x1c1c33686e70db6) (w 0x7c28583811946 0xdc43588950246 0x21240008885074e 0x2f442138096803f)) (q (w 0x4dc14588950246 0x7c01b886b0a12 0xe9c4248001110a 0x7c3f7885a803f) (w 0x1df401b886b004a 0x2fc06788a0803f 0x7e00f887900f6 0xc0446886d31171))) (q (q (w 0xa2c52581290cd6 0x1dc3dd40258532 0x225400f885b0532 0x7e3be803710d6) (w 0x1b7439a80c70021 0x108c07a8c6d1336 0xe0c0eb810e8023 0x31413e80e9089e)) (q (w 0x1e7c5828c371142 0x119400d82b5183a 0x21ac243801f0f76 0x21240008215006e) (w 0x11fc36288b88003 0x2f0c14c407b8532 0x405fc85b012f 0x7a000c03710d6)))) (q (q (q (w 0x600088790222 0x21ac00080cf0531 0x6c3d54001806e 0x1e94077401f8f1e) (w 0x21b414a898d0ee2 0x31600080370072 0x31417382991219 0xb1c0ba890c818f)) (q (w 0x1e42062c0c5018e 0x1d7a063c7ef07ce 0x4063800107e6 0x31401b8793003e) (w 0x6dc1738794803f 0x26343b8401f803e 0x6c1f88760818b 0x6e173801f0002))) (q (q (w 0x424380a70629 0x1e0a00fc01b003e 0x6c00f828b04ba 0x7e01c886c8037) (w 0xc053c3e71085 0x33e3ce883e818f 0x9f409c40c7818e 0x31c227884d1246)) (q (w 0xdc000801f0036 0xe24009401b9096 0x41f3801a818f 0x248c13e802e8037) (w 0x10541d187ac805f 0x9243ce8103005e 0x7c14c885d0006 0x6c42880370002))))) (q (q (q (q (w 0xdc000801f0532 0xbe00083e30037 0xa6401780170035 0x5e01b8001003e) (w 0x160a00dc0371079 0xa2c16782bb00c6 0x3a651e801a805f 0x407ac0031085)) (q (w 0x2742fd87e48223 0xb3c36686e70156 0x2114011c28b0046 0x5c00d80e90222) (w 0x1a8c017832c8037 0x118422d828b0526 0xf9c00d40238046 0x5c14582e90002))) (q (q (w 0xfac1ab80168037 0x200dc01b0002 0x21ca00dc01b07c6 0x20c41f402f828a) (w 0x20e00b801b0b46 0x6dc00d89cf1075 0x20e01b8083018a 0x168c01788570045)) (q (w 0x6c01b806f0006 0x8e00080170d7e 0x35c099847b0049 0x9613c841d085a) (w 0x21d442880770f61 0x6c01b806f0046 0x6c0214023802e 0xfcc3bb402f802e)))) (q (q (q (w 0x1f1401740438006 0x1be00b8023036e 0xbb203dccf700f5 0x1a6c008807b0526) (w 0x8543e481210e72 0x2d41c880170516 0xbc000804300de 0x8c01b81b7018a)) (q (w 0xbc31e87b70106 0x8c01b81b7018a 0x1dc400d80c08023 0x1ed2011c037131a) (w 0xde001888b00ee 0x121c00188450049 0x6c000802f006e 0x246c01180170022))) (q (q (w 0x41f68011090e 0xe2c06340018022 0x20f414c883a8023 0x6e2138558802f) (w 0x8e1968aed15bd 0x2122006c00d054d 0x2122012c3d107a6 0x10a4302402f80b2)) (q (w 0xde06e86a70c62 0xb4017c001005d 0x10e1d3890c805b 0xf9c00180cf1085) (w 0xbc1f18025003e 0x640a3829a804b 0x20b411c40598002 0x29c02c83e700df))))))) (q (q (q (q (q (q (w 0x640e240598006 0x9402c40778002 0x12f2012c02f005a 0x2e44e8402d837a) (w 0x12f417a8c4080b3 0x942d1827b0386 0x594017407b8002 0xf9c1f5876c8107)) (q (w 0x1a3c4e5409d805e 0x37436886310092 0x168c03d8099019a 0x27413e8003004a) (w 0x640a380c9045e 0x11203dc001005e 0x1c3c4e4848f051e 0x58460986870db6))) (q (q (w 0x8e415985c1040a 0xa1430840458c32 0x2bb200dc4890036 0x6c13a8715050a) (w 0x2fe415985c1008a 0x81418086df0472 0xf9c422883f0922 0x1ec017802507c6)) (q (w 0xbc00180a70106 0x13c0338194804b 0xa940b082a0805f 0x262c3be40678a52) (w 0x53c0e3407b9092 0x72c0cd802c8107 0xb600080c90152 0x27603d8025017d)))) (q (q (q (w 0x1174328852902d5 0xa5c41c877b18a6 0x40df84230842 0x61c0de8bfa814f) (w 0x2d5c0d440ab8002 0x237459e82e116a6 0x1b9c36e86910c66 0x11ac5d080dc816b)) (q (w 0x6940e887bb0132 0x17c420a84231142 0x9442d84870b96 0x406480cb0002) (w 0x1b9c59d826e817f 0x37431886330d1e 0x3041bf80b28183 0x2fc059c79f1a5a))) (q (q (w 0x216c06b82b7160e 0x3a05fc895004a 0x7e410481590fda 0x30615a860d1242) (w 0x24e401d819f16c5 0x1e34110867f009e 0x5fc109856f0256 0x1eec0608099015a)) (q (w 0x105c21088a1034a 0x2254012885b0846 0x31e00081510192 0x324060c0c10f75) (w 0x3a066c00102a2 0x13c07f816302da 0x8840a480690eb2 0xad42b7812b00fe))))) (q (q (q (q (w 0x22840d287bb02fe 0x4064826702a2 0x3ec229810e80ff 0x72417787cf024e) (w 0x15bc09584bf097a 0x99c0a8802502fe 0x33e000857d0192 0x11a422f869718d9)) (q (w 0xb4c52182930d12 0xad443580cf04fa 0x121c25187bb0746 0x216c2d188a3112a) (w 0x1fc2d185f3004a 0x31c0668099015a 0x2fc012885b090e 0x34b4060407f813a))) (q (q (w 0x35c064815100fe 0x4012885b013a 0xf1430b888e80ff 0x81443582b50496) (w 0x216c14c87bb017f 0x2fa060c07f004a 0x170430740bf8746 0x18ac2a9839306fe)) (q (w 0x129401f82c5057e 0xfe2118b1b01ba 0x30421180bf00fd 0x1fe3dd802510b6) (w 0x1fc24380d707ed 0x6ea03fc025013a 0x61a04ec0010346 0x9f40554035806a)))) (q (q (q (w 0xd2055c58b12e6 0x31201ac001004a 0x3141ed829903c6 0x2fe03f890d0532) (w 0x2a2060c24b0ec1 0x31e0fc82090322 0x18419080bd04f5 0xaa2030c0010192)) (q (w 0x68425e83210336 0x57c0c381c304f6 0x206a066c0010192 0xf6c06283911792) (w 0x1fc48680bf0846 0x6c45448084819f 0x6840af809901ca 0x2c07f82110062))) (q (q (w 0xb408581e9009a 0xbc003805f0152 0x32421180030176 0x403f81470032) (w 0x51c01a827d0eda 0x403f80c90032 0x2e0378842800f 0x2fc06780070006)) (q (w 0xd2003c90d00fe 0x40648019028e 0x2a415a8032805f 0x9403087ad0212) (w 0xc600080c9090e 0x3443a7806b0329 0x1f442d280cd0d62 0x217c4ce885d0062)))))) (q (q (q (q (q (w 0xc012884f0f3a 0x1c1ed84eb01ae 0x403f80190192 0x7c21180aa8063) (w 0xa742524033950e 0x1c9c2f7839100ee 0x121c012810310de 0xd600080190192)) (q (w 0xb408581e901fd 0x32404e80610152 0x9f40d8402d8002 0x38c095862b02ae) (w 0x3440ca805100d2 0x1c9c01680cd0132 0xc40198035133a 0xc01280c90032))) (q (q (w 0x1c1ed84eb01ae 0x96a018c00100fe 0xa6400f4033804a 0x13e42188b50806b) (w 0x13621181610302 0xc40198035020e 0xc603f800707b6 0x427580190059)) (q (w 0x2d1436080648067 0x1e6401980b5002a 0x2f1404d86df08c2 0x29cc01a805317f2) (w 0x37c42a824910ca 0x9425183db0062 0x56003807f0006 0xc600a80251075)))) (q (q (q (w 0x130c171805d0f1d 0x172c2f785bd034a 0x146000827d090e 0x401781a51095) (w 0x1b7c234811a80bb 0x1eac41686091486 0x4040ed805d0846 0x1fc00a802f04fa)) (q (w 0x212a02ec0010062 0x6840af809902a6 0x72c16c82a90d22 0x3c4368804903f2) (w 0x14402e884d133a 0x83c2c3827d0062 0x32400c8147005e 0x1c00a807f0006))) (q (q (w 0x540378001004a 0x1fc00180151086 0x56000816e800f 0x61a018c00102fd) (w 0x409540498002 0x17600081a080a3 0x69a02fc0010349 0x414b40618002)) (q (w 0x16000800480cb 0x782037c0010fcd 0x410740778002 0x216000821e80ff) (w 0x3da04ec00102e5 0x411f40ab8002 0x2ee00080bc816b 0x32200cc0010031))))) (q (q (q (q (w 0x449540bd8002 0x326000814a817f 0x13a000c0010285 0x4bc139400d801a) (w 0xc0c33c81dd1266 0x632066c2d104aa 0x50454740cf8b96 0x86c0e08a9d01b6)) (q (w 0x1a0458682510aaa 0x1cac31486b70d9a 0xe4463888b90d0e 0x36a068c16902ce) (w 0x94458281dd051e 0x19ec56d40e38dbe 0x221a072c16701b6 0x296c02c80ad0a2e))) (q (q (w 0x11cc072828f1706 0x155410e839108de 0x1b7c15a80d101c6 0x20fc1ed887880b3) (w 0xa9443940ad800e 0x1fa068c8790006 0x2842c38795005a 0x1c42885cb0bde)) (q (w 0x640a380bd004a 0x13540db886110f2 0x34401280ad000e 0x2b426a87270b16) (w 0xf54016c007004a 0x1fe01683d71092 0xf12050c3d51091 0x216a056c1f902b2)))) (q (q (q (w 0x346012883b07da 0x1aea071c0071235 0x33a074c727006a 0x672067c02500fe) (w 0xadc28680cd03f2 0x210c1c8827d02ba 0xfb441e8845005e 0x33c00181470032)) (q (w 0x34407180e90b16 0xb401284a3017a 0x19c120402f80fe 0x45c43540cd804a) (w 0xb41f680ce81a3 0xb407a8848805b 0x334074858b054a 0xb6012807f005e))) (q (q (w 0xbe04f81dd1619 0x36c301805501b1 0x2c342aa8a75135e 0x234c46e837104a2) (w 0x1a24345816702d2 0x82416b83c50d0e 0x28443c40558dbe 0x21ac04fc00700ff)) (q (w 0x2a415a80ac8143 0x1eec05f806d0216 0x7402d406d8efa 0xb441e581dd0606) (w 0xbc14c80590e9a 0x128c02a87bb112a 0x5440368299112a 0x9442d80bd1092)))))))) (q (q (q (q (q (q (q (w 0x20c007401d8142 0x166c07c81cd00d2 0xbbc12b80130a4a 0x302c25f84bd0232) (w 0x54445180bd0942 0x3941808a6080ab 0x1661c8829901b6 0x1544478b1f0039)) (q (w 0x544036809b0f3e 0x28400488791092 0xb442d80bd000e 0x30c44b14009804a) (w 0x640a38007036e 0x156003883e803b 0xf6c019810510c1 0x1c012885100aa))) (q (q (w 0x760168009003a 0x6400e8c310815 0x260168009028e 0x309a00ec277184d) (w 0x92c447402d8bfa 0x234409640338012 0x18c01780b900ae 0x309c15a802d0d0e)) (q (w 0x13143dd8391112a 0x21ac3dd84a30066 0x216c0718009013e 0x92c4394025804a) (w 0x1c00480250006 0x1ec2003c0070f62 0x764398161003a 0x2400383ed0015)))) (q (q (q (w 0x21aa003c0250006 0x166407f4009822a 0x1c09e816301da 0x960df80648017) (w 0x21c3dd807915ad 0x1d1400580110c8e 0x25f44a587590fda 0x2c9c03b805f056e)) (q (w 0x172403081d70b12 0x105421188a100be 0x21242f880cb000e 0x2c1c05985cb10f2) (w 0xadc0fa80d700de 0x1c004889510f2 0x324024400990d6 0x2102005c0bb009e))) (q (q (w 0x21140404011800e 0xc00880ef0846 0x29ba008c3db1096 0x219c00f80d1012a) (w 0x24008800710c6 0x443f588608023 0xf4c01c40118012 0x2102016c0110012)) (q (w 0xb4a017c00707b6 0x1a043a08a29014e 0x91438086fd0d22 0x108402586610d3a) (w 0xa8c0b380fd082a 0xce15b8b070a52 0x211401981830f55 0xf7c3b6803b1076))))) (q (q (q (q (w 0xbc02f80850016 0x4401c83db005a 0xc42180090032 0x24008803907b6) (w 0x441ef80388017 0xe41ed876d0012 0x1eaa017c0090022 0x210c05b85290186)) (q (w 0xf6c06b883b01e6 0xe4016802f0006 0x1fac00580090022 0x2e00480110072) (w 0xc03380af10fd 0x46004800b000e 0x21cc43882590015 0x1c00480030022))) (q (q (w 0x2e15b87c30013 0x22008c16302f5 0xf54004c00b0cc6 0xf5c004400b9092) (w 0x7c435400b8016 0x2c435401f8016 0xa0c1b18092805b 0x332c01080470406)) (q (w 0x14a424e85010326 0x1424016800310ca 0x219c431801f0b16 0x2e00382b70016) (w 0x12b435980270bf1 0x23041c38b0d1536 0x1cf410487f10d02 0x308466580470e8a)))) (q (q (q (w 0x162c0048487056e 0x1274294818b0a12 0x7e00585010606 0x863dd82c90015) (w 0x9e01083e30011 0xeec00483ed002d 0x6b43d940098016 0x2c001885310fe)) (q (w 0x14c42684017800e 0xadc141865901ce 0x11b4238801f01be 0x39a016c00b09ea) (w 0xb428282230436 0x13d40be847108da 0x7c06f885514e6 0xc00583bb002e))) (q (q (w 0x9c01080090b16 0x2e0038b788013 0x212200bc0071109 0x216c3be80e907ba) (w 0xf4692401f8086 0x38406e8113065a 0x1914234845f035e 0x19fc61588c10c62)) (q (w 0x86c134826b0cf2 0x7fc0124021856a 0x22ec4538c050042 0x2bd40924021856a) (w 0x1d3432181af01ba 0x1bdc46083711272 0x1a24345868f11a6 0xf5443c80210d0e)))))) (q (q (q (q (q (w 0x21ac44a849d0f76 0x2cb400f801710b6 0x1a1c62840219092 0x119419d841f04e2) (w 0x194c0024025856a 0x107c1388629011e 0x1eec002c465004a 0x8414c824d004b)) (q (w 0xeec35d8041003e 0x21e200fc8a10042 0x2122010c24d004a 0xa3c304401f803e) (w 0xa0c39740258a2a 0x1d3412f8678804f 0x301406d846903fe 0x24c4284803f0c4e))) (q (q (w 0x9da013c0270846 0xfc01386df01b6 0x225421189310f76 0x7c03d802b10b6) (w 0xf5443c402b802e 0xae424886b0056 0x7a016c3e90ef9 0xac016885b1846)) (q (w 0xbe424877d07de 0xac01783e10041 0x104c4434021874e 0x18c451c865315fe) (w 0xb4433c867f0fd2 0x1b7c01280590e9a 0x216c44a8033856a 0x5c00f802b0042)))) (q (q (q (w 0x5e42487bb005e 0x2ec00a81770061 0x2db40c784d90ade 0x34a00ac155061a) (w 0x3c153801302e2 0x99407f80010a42 0x7e40ff87ed00ca 0xb4c60289c7037e)) (q (w 0x1ec07e80d7112a 0x171c29c8155061a 0x14dc01480610bb2 0x17c00a88a30b2a) (w 0x5c447886b1142 0x3e00487bb056a 0x2bd40cf8b3b03f9 0x1d340708aff0ca6))) (q (q (w 0x1a3c46983711272 0x1eec00786870d16 0x2cb400b8241112a 0x1fa436e400f80f6) (w 0x2b9c54c40139676 0x1a1c34488d311ba 0x116422f846903a6 0x1eec21185090c4e)) (q (w 0x3c2d185f30026 0x223c2bd8885112a 0x121c00b82411146 0x21240038009165a) (w 0x22ea007c86b00fe 0x21e43dd8015856a 0x5c1e883d50482 0x1ec007879f10d6))))) (q (q (q (q (w 0xb4424400f9092 0x9045e180e8803f 0x3c1dd8017003e 0x18a434180e0803f) (w 0x162328005083e 0x1012010cc71046d 0x1a44340863311a2 0x292014c6e70db6)) (q (w 0xa342ff802b80c6 0xdfc33480e704de 0xab401484930a96 0x10a410080210566) (w 0x9bc01580368043 0x10a4010848908c2 0xacc63840218402 0xa624786db0052))) (q (q (w 0xe9c015c0050f75 0x90200fc00f003e 0x3c00b801f012e 0xb64248041003f) (w 0x1df400f83ef10f1 0x104c385402f9092 0x18c46880b90fd2 0xc61c886870d12)) (q (w 0xc9427b83090019 0x1d4005807d04ae 0x1c4044808b00e6 0x1d643f6838d023a) (w 0xc460281f90412 0x228c44a884902aa 0x3a400f8879111e 0x90404d879f0776)))) (q (q (q (w 0x3c4428017005a 0x1c3dd82b5005e 0x65c19a400b8012 0x31c405c88dd0fd2) (w 0x1a1c344806311a2 0x312006c39105ae 0x2a007c00b07be 0xe4405840179216)) (q (w 0xa6200fc2990846 0x5c00784b30b6e 0x3e00583f307e2 0xd200bc00b121e) (w 0x42016c00b0956 0x32407f804f02da 0x602e80510002 0x2a40b681cb01fd))) (q (q (w 0x402481950216 0x6400180ab00ba 0x8c14285b28003 0x1aac39a80c70ac2) (w 0x4c437b808d0b1a 0x2ad455886bd1336 0x404c839b03e6 0xe445e5874700d6)) (q (w 0x5343b980c50122 0x12743bc83ed07b6 0x168c1d380030eee 0x6400b802d0a12) (w 0x1c00787750016 0x1eaa000c00f0eda 0xf8c41f8165000a 0x3e00583e70002))))))) (q (q (q (q (q (w 0x1f8c0d5811f1051 0x1eb2008c05f175e 0xf6c428884f000a 0x4007883b07da) (w 0x15e400840058016 0x3e003800b0bce 0x3c3c780150f55 0xf6c000884d1096)) (q (w 0x240058005006a 0x26405a8688801f 0x1eac008c03f004e 0xf6c4208843108a) (w 0x1400780010006 0x56003800b0032 0x1c002801f10c5 0x6400887ae802f))) (q (q (w 0x5400b80010016 0x1372008c005001e 0x4dc1268adb0c32 0x142421180110722) (w 0x400a80170026 0x32008c005001e 0x1b7c07386a3128a 0x3445e2813708c2)) (q (w 0x2c001801114e6 0x14242118931074e 0x400a80170026 0x2aa006c005001e) (w 0x334455882130132 0x37c5a883910e56 0x3428484fd10ce 0x2c00c8015002e)))) (q (q (q (w 0x3600780050846 0x14005810d0069 0x30c4438400f801a 0x4600480071112) (w 0x224c43780330f7d 0x3c0028003113a 0x53400883db0002 0x240058019001a)) (q (w 0x218401987b08027 0x4c618887310ea 0xc1ed814d0022 0x2c00680050032) (w 0x1eaa008c001001e 0x21141eb883d0066 0x4441f88411086 0x3400080050006))) (q (q (w 0x6003800f0016 0x1c000802b00dd 0x21341f388a2800b 0x28c38a40098012) (w 0x24341f380048017 0x11640108028800b 0x212c04e84850f1e 0x210c422884100de)) (q (w 0x3600380010006 0x115c00d81350015 0x345538bf9008a 0x18645d282b3055a) (w 0x211442480031086 0x2410280051082 0x1c000890d00de 0x2612d8240800b))))) (q (q (q (q (w 0x1443c80030039 0xf8c42440058002 0x4004800507c2 0x1c0378878800b) (w 0xe9c00240098002 0x25c004807a8017 0x21241ea800510f2 0x97c35580ea8013)) (q (w 0xf14344868d02b6 0x81436f802505ae 0xad400080050a12 0x2c0748885112a) (w 0x2bf2006c007000a 0x1be463d8189112e 0x97c54e86790cae 0x14ac22b81350276))) (q (q (w 0x12740b087130a5a 0x3e00280010a12 0x3c5df84cf0e55 0x14241028391093a) (w 0x1eea007c0050002 0xf7c004c009001a 0x1bc0608776801b 0x1c00083bb0006)) (q (w 0x240008003003a 0x3600483d7001a 0x14000804d00dd 0xe8c3da4011800e) (w 0x4e43980d100a6 0x218c10280d50f65 0x4003800d10e2 0x1edc0074015800a)))) (q (q (q (w 0x6641c884231792 0x340048035131a 0x3a00bc005002a 0xd400880c50ef2) (w 0x46002800d0012 0x4443a800f10c1 0x340048035002e 0xc0098005002a)) (q (w 0x2400680350b46 0x342005c00b000a 0x46000800d020e 0x1c00588190011) (w 0x3c27c8712800f 0x81424e81610022 0x2400680350a12 0x60008005000e))) (w 0xc00083ed1085 0xb0012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h108 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z1193 32),(R u37 Z2285 37),Z3323⟩,⟨⟨Z372,Z4142,Z372,Z372⟩,(R u32 Z1503 32),Z2420,Z3579⟩,⟨Z681,Z1782,(R u101 (R u85 Z2742 85) 101),Z3792⟩,⟨Z1001,(R u56 Z2025 56),Z3085,Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4047 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1271 121),Z2340,Z3403⟩,⟨⟨Z466,(R Z4165 u60 60),Z466,Z466⟩,Z1544,(R u121 Z2516 121),Z3647⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 Z1859 108),Z2799,Z3841⟩,⟨(R u21 Z1044 21),(R u121 Z2106 121),Z3155,Z3959⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4106 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1331,Z2365,Z3460⟩,⟨Z495,(R u27 Z1566 27),(R Z2592 u122 122),Z3715⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),(R u56 Z2863 56),Z3884⟩,⟨(R u21 Z1080 21),(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z3205 u122 122),Z3981⟩⟩,⟨⟨⟨Z177,Z4124,Z177,Z177⟩,(R (R Z1441 u91 91) u96 96),Z2387,Z3519⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2676,Z3761⟩,⟨(R u27 Z945 27),Z1958,(R u121 Z2936 121),(R Z3919 u79 79)⟩,⟨(R u21 Z1132 21),(R u108 Z2260 108),Z3261,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4031 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2307 101),Z3328⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,(R u32 Z1512 32),Z2437,Z3615⟩,⟨Z691,Z1797,(R u56 Z2764 56),Z3823⟩,⟨(R (R Z1014 u28 28) u52 52),Z2044,Z3105,Z3943⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1294,Z2344,Z3432⟩,⟨Z472,(R Z1550 u96 96),Z2560,Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),(R u56 Z2811 56),Z3868⟩,⟨(R u85 Z1061 85),Z2135,Z3178,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4111 u36 36) u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1339 u122 122),Z2371,Z3491⟩,⟨Z502,(R u27 Z1572 27),(R (R Z2615 u52 52) u59 59),Z3721⟩,⟨Z922,(R u37 Z1908 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3899⟩,⟨(R u85 Z1103 85),(R u108 Z2204 108),(R Z3210 u122 122),Z3992⟩⟩,⟨⟨⟨Z183,Z4128,Z183,Z183⟩,(R u21 Z1452 21),Z2391,Z3525⟩,⟨Z618,Z1732,Z2683,Z3774⟩,⟨(R u27 Z956 27),(R u37 Z1962 37),(R u121 Z2940 121),Z3923⟩,⟨(R u85 Z1156 85),(R u108 Z2264 108),Z3293,(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4038 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1232 u96 96) u120 120),(R u101 Z2322 101),Z3339⟩,⟨⟨(R Z429 u11 11),Z4152,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u32 Z1516 32),(R (R Z2459 u16 16) u64 64),Z3619⟩,⟨Z723,Z1808,(R u56 Z2768 56),Z3827⟩,⟨Z1020,(R u57 Z2067 57),(R u57 Z3117 57),Z3950⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4090,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1311 u28 28) u58 58),Z2348,Z3437⟩,⟨Z477,(R u32 Z1557 32),(R Z2566 u58 58),Z3670⟩,⟨Z883,(R u101 Z1890 101),(R u56 Z2815 56),Z3876⟩,⟨(R u85 Z1066 85),(R (R Z2143 u44 44) u58 58),(R Z3183 u58 58),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2375,Z3501⟩,⟨Z507,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2636,Z3746⟩,⟨Z927,(R u37 Z1913 37),(R u57 Z2923 57),Z3908⟩,⟨(R u85 Z1108 85),(R u108 Z2251 108),(R (R Z3232 u59 59) u64 64),Z3996⟩⟩,⟨⟨⟨Z284,Z4133,Z284,Z284⟩,(R u85 Z1475 85),Z2399,Z3568⟩,⟨(R Z642 u5 5),Z1752,Z2693,Z3780⟩,⟨Z972,(R u37 Z1973 37),(R u121 Z2944 121),Z3930⟩,⟨(R u85 Z1167 85),(R u108 Z2268 108),(R (R Z3315 u96 96) u120 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1245 57),Z2332,Z3384⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,Z1532,(R u108 Z2480 108),Z3637⟩,⟨(R Z748 u16 16),(R u108 Z1849 108),Z2778,Z3832⟩,⟨Z1038,(R u57 Z2080 57),(R u121 Z3138 121),Z3954⟩⟩,⟨⟨⟨Z87,Z4102,Z87,Z87⟩,Z1320,Z2358,Z3446⟩,⟨Z484,(R u32 Z1561 32),Z2586,Z3708⟩,⟨Z898,(R u101 Z1895 101),Z2850,Z3880⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2168 u122 122),Z3192,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z158,Z4119,Z158,Z158⟩,Z1434,Z2382,Z3510⟩,⟨(R (R (R Z586 u11 11) u16 16) u28 28),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2643,Z3757⟩,⟨Z936,(R u101 Z1938 101),(R u57 Z2927 57),(R Z3915 u60 60)⟩,⟨Z1128,(R u108 Z2256 108),Z3245,Z4000⟩⟩,⟨⟨⟨Z300,(R Z4138 u60 60),Z300,Z300⟩,(R u85 Z1488 85),Z2408,Z3574⟩,⟨Z651,Z1758,(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨Z989,(R u101 Z1996 101),(R u121 Z3028 121),Z3934⟩,⟨Z1182,Z2276,Z3319,(R Z4022 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4027,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u56 (R u32 Z1197 32) 56),(R u37 Z2287 37),Z3325⟩,⟨⟨(R Z379 u16 16),Z4143,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u32 Z1504 32),Z2425,Z3602⟩,⟨Z688,Z1785,(R u101 (R u85 Z2745 85) 101),Z3816⟩,⟨(R Z1010 u28 28),Z2026,(R u108 Z3095 108),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4048,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1280 121),Z2341,Z3410⟩,⟨⟨Z469,(R Z4166 u60 60),Z469,Z469⟩,Z1545,Z2541,Z3649⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 Z1864 108),(R Z2802 u120 120),Z3854⟩,⟨(R u21 Z1048 21),(R u121 Z2109 121),Z3158,Z3960⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4107 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1336 u122 122),Z2367,Z3462⟩,⟨Z497,Z1569,(R Z2593 u122 122),Z3716⟩,⟨Z906,Z1905,(R u56 Z2869 56),Z3885⟩,⟨(R u21 Z1081 21),(R (R (R Z2195 u11 11) u44 44) u59 59),(R Z3206 u122 122),Z3982⟩⟩,⟨⟨⟨Z179,Z4125,Z179,Z179⟩,(R (R Z1445 u91 91) u96 96),Z2388,Z3521⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1712,Z2677,Z3762⟩,⟨Z946,(R u37 Z1959 37),(R u121 Z2937 121),Z3920⟩,⟨(R u21 Z1140 21),(R u108 Z2261 108),Z3262,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1214,(R u101 Z2313 101),Z3331⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,(R u32 Z1513 32),(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨(R Z693 u16 16),Z1798,(R u56 Z2765 56),Z3824⟩,⟨(R (R Z1015 u28 28) u52 52),Z2050,(R u57 Z3106 57),Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1296,Z2345,Z3433⟩,⟨Z473,Z1553,(R (R Z2562 u52 52) u58 58),Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),(R u56 Z2812 56),Z3873⟩,⟨(R u85 Z1062 85),(R (R Z2138 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),(R (R Z3969 u36 36) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4112 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1340 u122 122),Z2372,Z3495⟩,⟨Z503,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z2616 u52 52) u59 59),Z3722⟩,⟨Z923,(R u37 Z1909 37),(R (R u56 Z2883 56) u64 64),Z3905⟩,⟨(R u85 Z1104 85),(R u108 Z2205 108),Z3211,(R Z3993 u36 36)⟩⟩,⟨⟨⟨Z186,(R Z4130 u60 60),Z186,Z186⟩,(R u21 Z1455 21),Z2392,Z3563⟩,⟨Z621,(R (R Z1734 u33 33) u36 36),Z2687,Z3775⟩,⟨Z959,(R u37 Z1969 37),(R u121 Z2941 121),Z3927⟩,⟨(R u85 Z1157 85),(R u108 Z2265 108),Z3296,(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4039,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,Z2325,Z3340⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1518,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3620⟩,⟨(R (R Z745 u11 11) u16 16),Z1811,Z2770,Z3828⟩,⟨Z1022,(R u57 Z2070 57),(R u57 Z3118 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4093,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1312 u28 28) u58 58),Z2350,Z3439⟩,⟨Z478,(R u32 (R u27 Z1558 27) 32),(R (R Z2567 u52 52) u58 58),Z3690⟩,⟨Z894,(R u101 Z1891 101),Z2823,Z3877⟩,⟨(R u85 Z1068 85),(R u108 Z2147 108),(R (R Z3184 u58 58) u64 64),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z149,Z4116,Z149,Z149⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2376,Z3505⟩,⟨(R (R Z559 u79 79) u91 91),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2639,Z3752⟩,⟨Z929,(R u101 Z1932 101),(R u57 Z2924 57),Z3909⟩,⟨(R u85 Z1109 85),(R u108 Z2252 108),(R (R Z3233 u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,(R u85 Z1481 85),Z2400,Z3569⟩,⟨(R Z643 u5 5),Z1754,(R Z2696 u120 120),Z3782⟩,⟨Z981,(R u37 Z1974 37),(R (R u121 Z2945 121) u122 122),Z3931⟩,⟨(R u85 Z1168 85),(R u108 Z2269 108),(R (R Z3316 u96 96) u120 120),Z4016⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,(R u57 (R u27 Z1248 27) 57),Z2333,Z3395⟩,⟨⟨Z460,Z4159,Z460,Z460⟩,Z1533,Z2488,Z3641⟩,⟨(R (R Z749 u11 11) u16 16),(R u108 Z1852 108),Z2796,Z3833⟩,⟨Z1039,(R u121 Z2093 121),(R u121 Z3143 121),Z3955⟩⟩,⟨⟨⟨Z88,(R Z4103 u36 36),Z88,Z88⟩,Z1322,Z2359,Z3447⟩,⟨Z488,(R u32 Z1562 32),(R Z2588 u122 122),Z3710⟩,⟨Z899,(R u101 Z1896 101),Z2851,Z3881⟩,⟨Z1076,Z2170,Z3198,(R (R Z3978 u60 60) u79 79)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4121 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1435,Z2383,Z3512⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),(R u101 (R u65 Z1692 65) 101),Z2644,Z3758⟩,⟨(R u27 Z941 27),(R u101 Z1939 101),(R u57 Z2928 57),Z3916⟩,⟨Z1129,(R u108 Z2257 108),Z3258,Z4001⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4139,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1490 85),Z2411,Z3575⟩,⟨(R (R Z670 u69 69) u79 79),Z1760,(R u37 (R u21 Z2719 21) 37),Z3787⟩,⟨Z990,(R u101 Z1998 101),(R u121 Z3036 121),Z3935⟩,⟨(R u32 Z1187 32),(R u37 Z2278 37),Z3320,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4028,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u56 (R u32 Z1200 32) 56),(R u37 Z2290 37),Z3326⟩,⟨⟨Z401,(R Z4145 u60 60),Z401,Z401⟩,Z1507,(R Z2430 u79 79),Z3613⟩,⟨Z689,(R (R Z1787 u33 33) u36 36),(R u101 (R u85 Z2746 85) 101),Z3817⟩,⟨(R (R Z1011 u28 28) u52 52),(R u56 Z2031 56),(R u108 Z3097 108),Z3941⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4049,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1282 u91 91),Z2342,Z3412⟩,⟨⟨Z470,Z4167,Z470,Z470⟩,Z1546,Z2548,Z3651⟩,⟨(R u21 (R u1 Z847 1) 21),Z1867,(R Z2803 u120 120),Z3861⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2112,Z3166,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z113 u11 11),(R Z4108 u36 36),(R Z113 u11 11),(R Z113 u11 11)⟩,(R Z1337 u122 122),Z2369,Z3465⟩,⟨Z498,(R u27 Z1570 27),Z2594,Z3718⟩,⟨Z908,(R u37 Z1906 37),(R u56 Z2875 56),Z3886⟩,⟨(R u21 Z1083 21),(R u108 Z2198 108),(R Z3207 u122 122),Z3983⟩⟩,⟨⟨⟨Z180,Z4126,Z180,Z180⟩,Z1447,Z2389,Z3522⟩,⟨(R u108 Z604 108),Z1729,Z2681,Z3763⟩,⟨(R u27 Z953 27),(R u37 Z1960 37),(R u121 Z2938 121),Z3921⟩,⟨(R u21 Z1142 21),(R u108 Z2262 108),Z3263,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4033,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1220,(R u101 Z2317 101),Z3333⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,(R u32 Z1514 32),(R (R Z2457 u16 16) u44 44),Z3617⟩,⟨Z719,Z1799,(R u56 Z2766 56),Z3825⟩,⟨Z1016,Z2055,(R u57 Z3111 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1305,Z2346,Z3434⟩,⟨Z474,(R u32 (R u27 Z1554 27) 32),(R (R Z2563 u52 52) u58 58),Z3666⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2813 56),Z3874⟩,⟨(R u85 Z1064 85),(R (R Z2140 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4113 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1352 27),Z2373,Z3496⟩,⟨Z504,(R u32 Z1608 32),(R (R Z2618 u52 52) u59 59),Z3724⟩,⟨Z924,(R u37 Z1910 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3906 u36 36)⟩,⟨(R u85 Z1106 85),Z2222,Z3227,(R Z3994 u36 36)⟩⟩,⟨⟨⟨Z187,Z4131,Z187,Z187⟩,(R u21 Z1456 21),Z2394,Z3564⟩,⟨Z622,(R (R Z1735 u33 33) u36 36),Z2688,Z3776⟩,⟨Z968,(R u37 Z1970 37),(R u121 Z2942 121),(R Z3928 u36 36)⟩,⟨(R u85 Z1159 85),(R u108 Z2266 108),Z3302,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2329,Z3341⟩,⟨⟨(R u65 Z450 65),(R Z4156 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1519,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3632⟩,⟨(R (R Z746 u11 11) u16 16),Z1813,Z2771,Z3829⟩,⟨Z1029,(R u57 Z2074 57),(R u121 Z3132 121),Z3952⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4098 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1314 u28 28) u58 58),Z2353,Z3441⟩,⟨Z479,(R u32 (R u27 Z1559 27) 32),Z2574,Z3691⟩,⟨Z896,(R u101 Z1892 101),Z2832,Z3878⟩,⟨(R u85 Z1069 85),(R u108 Z2156 108),Z3186,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z152,Z4117,Z152,Z152⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2377,Z3508⟩,⟨(R (R Z564 u79 79) u91 91),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2641,Z3754⟩,⟨Z930,(R u101 Z1934 101),(R u57 Z2925 57),Z3912⟩,⟨(R u85 Z1111 85),(R u108 Z2254 108),(R (R Z3234 u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,(R u85 Z1482 85),Z2401,Z3570⟩,⟨(R Z644 u5 5),Z1755,Z2700,Z3783⟩,⟨(R Z983 u91 91),(R u101 Z1987 101),(R u121 Z3026 121),Z3932⟩,⟨(R u85 Z1169 85),(R u108 Z2271 108),Z3317,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2335,Z3399⟩,⟨⟨Z462,Z4160,Z462,Z462⟩,Z1536,(R u57 Z2490 57),Z3644⟩,⟨Z818,(R u108 Z1853 108),Z2797,Z3835⟩,⟨Z1040,(R u121 Z2100 121),(R u121 Z3144 121),Z3956⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4104 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1325,Z2361,Z3449⟩,⟨Z491,(R u32 Z1563 32),(R Z2589 u122 122),Z3712⟩,⟨Z901,(R u101 Z1898 101),(R Z2855 u120 120),Z3882⟩,⟨(R u21 Z1077 21),(R (R Z2191 u44 44) u59 59),Z3199,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z174,Z4122,Z174,Z174⟩,Z1436,Z2385,Z3514⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2645,Z3759⟩,⟨Z943,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3917⟩,⟨(R u21 Z1130 21),(R u108 Z2258 108),Z3259,Z4002⟩⟩,⟨⟨⟨Z336,Z4140,Z336,Z336⟩,Z1500,Z2414,Z3577⟩,⟨Z671,Z1763,(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨Z992,Z2011,(R u121 Z3037 121),(R Z3937 u60 60)⟩,⟨(R u32 Z1190 32),(R u37 Z2281 37),Z3321,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u56 Z1201 56),(R u101 Z2304 101),Z3327⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,(R u32 Z1511 32),Z2435,Z3614⟩,⟨Z690,(R (R Z1788 u33 33) u36 36),Z2753,Z3820⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2033 u36 36),(R Z3100 u122 122),Z3942⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4080 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,Z2343,Z3417⟩,⟨Z471,(R Z1547 u96 96),Z2551,Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z2806,Z3866⟩,⟨(R u85 Z1060 85),Z2117,Z3168,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4109 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1338 u122 122),Z2370,Z3467⟩,⟨Z499,(R u27 Z1571 27),Z2613,Z3719⟩,⟨Z920,(R u37 Z1907 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3895⟩,⟨(R u21 Z1085 21),(R u108 Z2201 108),(R Z3209 u122 122),Z3984⟩⟩,⟨⟨⟨Z181,Z4127,Z181,Z181⟩,(R u21 Z1449 21),Z2390,Z3524⟩,⟨Z612,Z1730,Z2682,Z3764⟩,⟨(R u27 Z954 27),(R u37 Z1961 37),(R u121 Z2939 121),Z3922⟩,⟨(R u21 Z1144 21),(R u108 Z2263 108),Z3291,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2320 101),Z3337⟩,⟨⟨(R u1 Z411 1),(R Z4151 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1515 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3618⟩,⟨Z722,Z1801,(R u56 Z2767 56),Z3826⟩,⟨Z1017,Z2064,(R u57 Z3112 57),(R Z3949 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1310 u28 28) u58 58),Z2347,Z3436⟩,⟨Z475,(R u32 Z1556 32),(R (R Z2565 u52 52) u58 58),Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u56 Z2814 56),Z3875⟩,⟨(R u85 Z1065 85),(R (R Z2141 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2374,Z3500⟩,⟨Z505,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2630,Z3742⟩,⟨Z925,(R u37 Z1911 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3907⟩,⟨(R u85 Z1107 85),(R u108 Z2250 108),Z3231,Z3995⟩⟩,⟨⟨⟨Z191,Z4132,Z191,Z191⟩,(R u21 Z1461 21),Z2395,Z3566⟩,⟨Z631,Z1750,Z2689,Z3778⟩,⟨Z969,(R u37 Z1972 37),(R u121 Z2943 121),Z3929⟩,⟨(R u85 Z1166 85),(R u108 Z2267 108),(R (R Z3314 u96 96) u120 120),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1242 57),Z2330,Z3351⟩,⟨⟨Z455,(R Z4157 u60 60),Z455,Z455⟩,Z1525,(R u108 Z2473 108),Z3635⟩,⟨(R (R Z747 u11 11) u16 16),(R u108 Z1846 108),Z2773,Z3830⟩,⟨Z1037,(R u57 Z2076 57),(R u121 Z3137 121),Z3953⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1316,Z2354,Z3445⟩,⟨Z480,(R u32 (R u27 Z1560 27) 32),Z2580,Z3707⟩,⟨Z897,(R u101 Z1894 101),Z2849,Z3879⟩,⟨(R u85 Z1073 85),(R u108 Z2158 108),Z3188,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z155,Z4118,Z155,Z155⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2379,Z3509⟩,⟨Z565,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2642,Z3756⟩,⟨Z932,(R u101 Z1937 101),(R u57 Z2926 57),Z3913⟩,⟨(R u85 Z1112 85),(R u108 Z2255 108),(R (R Z3236 u59 59) u64 64),Z3999⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4136,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1484 85),Z2406,Z3572⟩,⟨Z650,Z1757,(R u37 (R u21 Z2710 21) 37),Z3784⟩,⟨(R Z988 u91 91),(R u101 Z1995 101),(R u121 Z3027 121),Z3933⟩,⟨(R u85 Z1170 85),(R u108 Z2275 108),Z3318,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1268 121),Z2336,Z3401⟩,⟨⟨Z463,Z4161,Z463,Z463⟩,Z1543,(R Z2511 u33 33),Z3645⟩,⟨(R (R Z827 u79 79) u96 96),(R u108 Z1855 108),Z2798,Z3840⟩,⟨Z1041,(R u121 Z2102 121),(R u121 Z3150 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4105 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1328,Z2362,Z3452⟩,⟨Z492,(R u27 Z1565 27),(R Z2591 u122 122),Z3713⟩,⟨Z903,(R u101 Z1901 101),(R Z2856 u120 120),Z3883⟩,⟨(R u21 Z1078 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3204,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z175,Z4123,Z175,Z175⟩,Z1440,Z2386,Z3515⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2675,Z3760⟩,⟨(R u27 Z944 27),Z1957,(R u121 Z2935 121),Z3918⟩,⟨(R u21 Z1131 21),(R u108 Z2259 108),Z3260,Z4003⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4141,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1501 32),Z2416,Z3578⟩,⟨Z678,Z1765,(R u101 (R u85 Z2736 85) 101),Z3791⟩,⟨Z995,(R u56 Z2019 56),(R u121 Z3039 121),Z3938⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u37 Z2284 37),Z3322,Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
