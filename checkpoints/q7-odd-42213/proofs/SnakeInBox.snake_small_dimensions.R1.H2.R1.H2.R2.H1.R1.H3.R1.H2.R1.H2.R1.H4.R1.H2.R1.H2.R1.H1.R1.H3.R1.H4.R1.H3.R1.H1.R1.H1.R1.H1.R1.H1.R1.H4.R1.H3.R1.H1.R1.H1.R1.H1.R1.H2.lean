import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2753081 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469531676) (lf 155653) (lf 155653)) (lf 30239724199943) (lf 1794243) (lf 1007715)) (node (node (lf 756683911430455428) (lf 13087719478) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684992677) (lf 14295916691) (lf 17249067261)) (node (node (lf 117110136283283) (lf 2031723) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 53332690034775) (lf 3326251)) (node (lf 12819112079) (lf 21475344432) (lf 13208364209916567371814) (lf 3539297))) (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 14832738445) (lf 17181909176)) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (lf 11745419407) (lf 117112082825364) (lf 3293443)) (node (lf 47832446984199) (lf 136901614297269) (lf 17114603743) (lf 3391803)) (node (lf 6509830173) (lf 55531042021381) (lf 876643) (lf 3342701))) (node (node (node (lf 1543577607) (lf 2031651) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 16040845519) (lf 9372081034554964132026)) (node (node (lf 7674638247921714299016) (lf 126458065109076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686313) (lf 8255168603) (lf 3457297)) (node (lf 153933775536136) (lf 9224227824150620029082) (lf 141302345474257) (lf 3293511)) (node (lf 1466531) (lf 56630687883271) (lf 15906480301) (lf 3473789))) (node (node (node (lf 13356032135) (lf 16644374568) (lf 13356032135) (lf 13356032135)) (lf 1433763) (lf 15101206733) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 15033262176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 121510733455517) (lf 3490077)) (node (lf 1279039888305586188) (lf 4228309039) (lf 59930162274341) (lf 3539285)) (node (lf 125905424130181) (lf 13960265924) (lf 140203773452463) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 7315529805) (lf 811059)) (node (node (lf 9887797121271134789636) (lf 125356540198966) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218125) (lf 8043744303020015894674) (lf 17249067233)) (node (node (lf 117110136283269) (lf 17046683755) (lf 117110136283269) (lf 117110136283269)) (lf 1396146124410372118) (lf 69825498701903) (lf 3375413)) (node (lf 855771900466610318) (lf 21475229728) (lf 127008828350631) (lf 3457381))) (node (node (node (lf 78582687194285503361908741) (lf 14227767331) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 57727649128487) (lf 5436465223) (lf 8523849851)) (node (node (lf 13892968591) (lf 15436636262) (lf 13892968591) (lf 13892968591)) (lf 16040452239) (lf 52232641372183) (lf 3449251)) (node (lf 118209782145171) (lf 136351858475188) (lf 140202699579599) (lf 3375425)) (node (lf 6509830161) (lf 15369609413) (lf 1925347) (lf 3482023))) (node (node (node (lf 2617368583) (lf 17046683683) (lf 2617368583) (lf 2617368583)) (lf 6789194545579406164104) (lf 53331750412305) (lf 25502392442)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 14832853203) (lf 3375385)) (node (lf 1270064576834265106) (lf 103915996946589) (lf 1013431976714698912) (lf 3244363)) (node (lf 55528357437477) (lf 15503843527) (lf 1957999) (lf 3383707))) (node (node (node (lf 2751537159) (lf 12080144436) (lf 2751537159) (lf 2751537159)) (lf 1053944579064430754) (lf 15101206673) (lf 1720444884026638398)) (node (node (lf 5704425491) (lf 139653010145376) (lf 5704425491) (lf 5704425491)) (lf 169328347856916) (lf 123709890928797) (lf 3309863)) (node (lf 121508719730829) (lf 69823216672815) (lf 13134568224772871192612) (lf 3473751)) (node (lf 125906229436549) (lf 13960265864) (lf 16040960209) (lf 125353990062096)))) (node (node (node (node (lf 1335431) (lf 15771861020) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 7315496973) (lf 2056403)) (node (node (lf 95118293049477) (lf 16644489270) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 186922681647124) (lf 17249018081)) (node (node (lf 954862087519248516) (lf 139654889193596) (lf 954862087519248516) (lf 954862087519248516)) (lf 101717107859607) (lf 123710025195735) (lf 3506485)) (node (lf 999903581619536014) (lf 680003) (lf 127008761233574) (lf 3424615))) (node (node (node (lf 13221568645) (lf 15033720928) (lf 13221568645) (lf 13221568645)) (lf 57727649128457) (lf 7449731143) (lf 8523833403)) (node (node (lf 44533509398541) (lf 2031811) (lf 44533509398541) (lf 44533509398541)) (lf 3288703017) (lf 1540282755446259734) (lf 3547567)) (node (lf 118209782145159) (lf 11585104751532957909018) (lf 9371954918371161194702) (lf 3506497)) (node (lf 123705863938193) (lf 15369543813) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 9597689991) (lf 11274838056) (lf 9597689991) (lf 9597689991)) (lf 828759099802157192) (lf 1712335) (lf 141304224653533)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 16846151899) (lf 3490073)) (node (lf 120407060603027) (lf 851282596235411612) (lf 1153045214430625952) (lf 3211601)) (node (lf 55528894341157) (lf 15503777927) (lf 13503584176538449985582) (lf 3539327))) (node (node (node (lf 9740061023700435124228) (lf 123157382692916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 5839167571) (lf 141304358887647)) (node (node (lf 3556941829) (lf 16644866148) (lf 3556941829) (lf 3556941829)) (lf 101716973740181) (lf 139103053717709) (lf 3457321)) (node (lf 8117414157133615939724) (lf 17114325179) (lf 129757741858980) (lf 3211615)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 17248919729) (lf 16644177936)))) (node (node (node (node (lf 873787397950718084) (lf 11275624488) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 14832738501) (lf 1728691)) (node (node (lf 918828892453732493) (lf 14228676692) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 121510330785989) (lf 3195139)) (node (lf 3691175943) (lf 828762948696850582) (lf 140202833862871) (lf 3424567)) (node (lf 270365) (lf 1728707) (lf 197919140266024) (lf 3211625))) (node (node (node (lf 13221666949) (lf 15436374118) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929608) (lf 16040730831) (lf 16980598971)) (node (node (lf 82209907429036952849072136) (lf 17047249022) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524493969) (lf 118211594469526) (lf 3178765)) (node (lf 1261025489326342152) (lf 12819325083) (lf 193520556818464) (lf 3227973)) (node (lf 319523) (lf 8412670172895966150788) (lf 15906676941) (lf 3375485))) (node (node (node (lf 11208351879) (lf 123156577386536) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 14027448465) (lf 1153060609606910140)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 123709890978005) (lf 3293467)) (node (lf 1286173) (lf 1135011022027194524) (lf 8634112179769926238370) (lf 3391829)) (node (lf 95119098552453) (lf 14027382981) (lf 17114718415) (lf 92368640737296))) (node (node (node (lf 92918464454789) (lf 16644472884) (lf 92918464454789) (lf 92918464454789)) (lf 11879686309) (lf 5839151123) (lf 1153061709118423230)) (node (node (lf 46732801187861) (lf 15772467302) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571348) (lf 8265136760400524181660) (lf 3195179)) (node (lf 12819112091) (lf 17114325167) (lf 61029942616135) (lf 3408225)) (node (lf 56628003282983) (lf 1925325) (lf 130857723101360) (lf 10940022812))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 1053962173398220994) (lf 1007699)) (node (node (lf 15944059559941) (lf 116560447045686) (lf 15944059559941) (lf 15944059559941)) (lf 11611185293) (lf 14698602707) (lf 141304359002337)) (node (node (lf 99516339626117) (lf 2031851) (lf 99516339626117) (lf 99516339626117)) (lf 34638307680295) (lf 69825498701915) (lf 3178801)) (node (lf 10403111055) (lf 21475344416) (lf 13208337187768711561254) (lf 3375461))) (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 15906480269) (lf 2039992)) (node (node (lf 13892722831) (lf 15301640259) (lf 13892722831) (lf 13892722831)) (lf 16040452263) (lf 990909030104334484) (lf 3326211)) (node (lf 10256777044238822162438) (lf 136901614297257) (lf 140202699612375) (lf 3522875)) (node (lf 270353) (lf 11953868503918561476612) (lf 1007723) (lf 3211631))) (node (node (node (lf 2617319431) (lf 2031779) (lf 2617319431) (lf 2617319431)) (lf 101716168335497) (lf 16040714383) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 14227955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 6376087579) (lf 3522833)) (node (lf 1269787) (lf 103916399665309) (lf 123709890896033) (lf 3342663)) (node (lf 1859747) (lf 12027664488512300269574) (lf 139104127590605) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 138549740404776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 123709085556881) (lf 1720444884832075870)) (node (node (lf 1220629) (lf 15772418144) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 139103053766813) (lf 3522845)) (node (lf 88521223397525) (lf 8523341879) (lf 13134568226422340206660) (lf 3359063)) (node (lf 99517413499013) (lf 114362498449544) (lf 131407143362735) (lf 116557896908816)))) (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 5436448781) (lf 679987)) (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 1744981) (lf 17249050873)) (node (node (lf 810733704834072708) (lf 17047576702) (lf 810733704834072708) (lf 810733704834072708)) (lf 1396149973036613654) (lf 69825364451415) (lf 3391797)) (node (lf 999887088542466190) (lf 1597507) (lf 131407143297191) (lf 3539301))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (lf 57727112241161) (lf 6376005711) (lf 8389615707)) (node (node (lf 927837190414786694) (lf 1925187) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 1540282755446358086) (lf 3457285)) (node (lf 12282159239) (lf 136351858475176) (lf 14967038159) (lf 3408193)) (node (lf 10805813393) (lf 13758931077) (lf 2056427) (lf 3359091))) (node (node (node (lf 2617434119) (lf 17046986878) (lf 2617434119) (lf 2617434119)) (lf 828759099802173604) (lf 53331750395921) (lf 208915598884972)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 16846135515) (lf 3408153)) (node (lf 10537361555) (lf 139100905971885) (lf 1153045214564941984) (lf 3293515)) (node (lf 29139809902597) (lf 13893165191) (lf 69826438291535) (lf 3408255))) (node (node (node (lf 1140924421) (lf 13087703092) (lf 1140924421) (lf 1140924421)) (lf 1417261) (lf 1712273) (lf 141304358985967)) (node (node (lf 1946329093) (lf 126459138850916) (lf 1946329093) (lf 1946329093)) (lf 1387137825643986964) (lf 139103322218701) (lf 3375401)) (node (lf 6936696433977169445004) (lf 11732696719070832541742) (lf 13134568226422339960868) (lf 3490135)) (node (lf 6641602578041397330052) (lf 13960249480) (lf 17248936145) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 16644276252) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 14027432133) (lf 2056371)) (node (node (lf 112710479093893) (lf 138550679928886) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 1531270608053633044) (lf 1157564759124410592)) (node (lf 1237015) (lf 105015642742935) (lf 140202833862875) (lf 3522869)) (node (lf 999903581216882830) (lf 811075) (lf 130857387475110) (lf 3457383))) (node (node (node (lf 11074117765) (lf 15301640227) (lf 11074117765) (lf 11074117765)) (lf 10920688686960707141640) (lf 7449862223) (lf 8255135803)) (node (node (lf 44532435656713) (lf 16912449603) (lf 44532435656713) (lf 44532435656713)) (lf 3288702993) (lf 122609976533143) (lf 3383707)) (node (lf 963870385950048390) (lf 12819341499) (lf 1843297) (lf 3522881)) (node (lf 123156108116112) (lf 125908377247941) (lf 13429720636300764741676) (lf 3449251))) (node (node (node (lf 10134560903) (lf 13087604776) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 14027448465) (lf 141304224522429)) (node (node (lf 10403094675) (lf 14362173526) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 14967070875) (lf 3522841)) (node (lf 12550627475) (lf 1135011022429913260) (lf 1859683) (lf 3244369)) (node (lf 55528894275589) (lf 127008023109831) (lf 17114718439) (lf 85771570872336))) (node (node (node (lf 92918464454791) (lf 125356405981236) (lf 92918464454791) (lf 92918464454791)) (lf 3020201997) (lf 6107603027) (lf 141304358887615)) (node (node (lf 5704425477) (lf 138553766936676) (lf 5704425477) (lf 5704425477)) (lf 103916265447589) (lf 121510330736797) (lf 3506473)) (node (lf 8117414155484147122316) (lf 12819292335) (lf 125909249589412) (lf 3293535)) (node (lf 1368103) (lf 1695949) (lf 17248690353) (lf 138548129792016)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 15906480325) (lf 137454121795762)) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 121510330671253) (lf 3227907)) (node (lf 5838659591) (lf 855785096552431766) (lf 15101321431) (lf 3473719)) (node (lf 6509830173) (lf 1859779) (lf 1925227) (lf 3309929))) (node (node (node (lf 13221798021) (lf 1925155) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 14966972615) (lf 17114816731)) (node (node (lf 97317584773257) (lf 117661971955796) (lf 97317584773257) (lf 97317584773257)) (lf 11879702697) (lf 122060220711062) (lf 3244301)) (node (lf 153933775552532) (lf 16845889723) (lf 1585320401457250336) (lf 3293509)) (node (lf 417827) (lf 1630279) (lf 15906676909) (lf 3391869))) (node (node (node (lf 13355835527) (lf 126455112319016) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 15101206733) (lf 1153060609606779068)) (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 139103322218715) (lf 3326235)) (node (lf 10477894764999764770828) (lf 1564735) (lf 1876069) (lf 3424597)) (node (lf 125905692598437) (lf 13356277897) (lf 17114718383) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 138550545711156) (lf 9731907717) (lf 9731907717)) (lf 12685025453) (lf 6107586579) (lf 1153061708313116862)) (node (node (lf 83418980840616371454885892) (lf 16644882534) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 828761849185206420) (lf 9298167940976811278492) (lf 3244331)) (node (lf 14966595739) (lf 1144019321196298414) (lf 61029942616103) (lf 3440993)) (node (lf 30239321546759) (lf 1695939) (lf 1153052362329948336) (lf 92369446043676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558702215196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137479) (lf 1679437) (lf 1007667)) (node (node (lf 42333143965709) (lf 117659958689846) (lf 42333143965709) (lf 42333143965709)) (lf 15906218149) (lf 14430134419) (lf 17249067257)) (node (node (lf 117108525670533) (lf 16912449643) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036711974) (lf 53332690001999) (lf 3211569)) (node (lf 12819062927) (lf 175926021586976) (lf 13208364209366475784230) (lf 3391845))) (node (node (node (lf 4630683653) (lf 1335363) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 8707854109071898083468) (lf 17181909176)) (node (node (lf 11745222791) (lf 15302418532) (lf 11745222791) (lf 11745222791)) (lf 12819226767) (lf 120960574849172) (lf 3350935)) (node (lf 12282159251) (lf 136901614280873) (lf 14967070935) (lf 3277119)) (node (lf 6509830161) (lf 11953940561512599404548) (lf 1941739) (lf 3285391))) (node (node (node (lf 4764803079) (lf 16912449571) (lf 4764803079) (lf 4764803079)) (lf 97318121808009) (lf 8781650092566125265038) (lf 208915598884972)) (node (node (lf 7674638256168252850312) (lf 15772319828) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 12765696389844703002650) (lf 3277077)) (node (lf 1270046982634954770) (lf 139100906021045) (lf 141302345474209) (lf 3162443)) (node (lf 1351717) (lf 12027736546106338197510) (lf 139104127590573) (lf 3539325))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 14027432081) (lf 1720444884832075838)) (node (node (lf 1946329107) (lf 16644833376) (lf 1946329107) (lf 1946329107)) (lf 1387137825643986964) (lf 123709890928845) (lf 3178789)) (node (lf 103914654638235) (lf 8523341871) (lf 13134568226422340206628) (lf 3408215)) (node (lf 125906229502117) (lf 114362498449544) (lf 9372022478413690945710) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 7315497029) (lf 1666398938913718322)) (node (node (lf 95118293082253) (lf 12214689846) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 186922681647172) (lf 141304224751841)) (node (node (lf 954848892909928580) (lf 16913465468) (lf 954848892909928580) (lf 954848892909928580)) (lf 101717107957927) (lf 69825364418639) (lf 3424565)) (node (lf 999903581619568790) (lf 565315) (lf 130857387704518) (lf 3359079))) (node (node (node (lf 10000343173) (lf 14362632278) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 7449747535) (lf 8389615675)) (node (node (lf 1187857) (lf 1597547) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 1540282755446358038) (lf 3482023)) (node (lf 14429642887) (lf 136351858458792) (lf 17114587351) (lf 3440961)) (node (lf 15100813469) (lf 15369674949) (lf 1941613) (lf 3391859))) (node (node (node (lf 4764917767) (lf 98967321215016) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 1513254010252525584) (lf 25502392428)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 14832853147) (lf 3424537)) (node (lf 12550643867) (lf 139100905971869) (lf 9445746397716005126304) (lf 3342667)) (node (lf 55528894308389) (lf 15503909063) (lf 69826438291503) (lf 3441023))) (node (node (node (lf 2751537157) (lf 116560312827956) (lf 2751537157) (lf 2751537157)) (lf 3288703013) (lf 15101206673) (lf 141304358985951)) (node (node (lf 3557007381) (lf 15301697636) (lf 3557007381) (lf 3557007381)) (lf 169328347742228) (lf 123709890863261) (lf 3408169)) (node (lf 8117288054694580748428) (lf 12819325111) (lf 125909316706469) (lf 3539287)) (node (lf 8412490009117514285188) (lf 745549) (lf 17248936113) (lf 9664552976)))) (node (node (node (node (lf 1335443) (lf 138548935098396) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 14832771277) (lf 1859795)) (node (node (lf 112711552966797) (lf 139650191573046) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 1531270608053633044) (lf 3162371)) (node (lf 3691175955) (lf 855785096552530086) (lf 15101321435) (lf 3359031)) (node (lf 1318945) (lf 1614019) (lf 57731273498665) (lf 3506535))) (node (node (node (lf 13221601413) (lf 15302156388) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929636) (lf 14027448519) (lf 17114833147)) (node (node (lf 44533509398537) (lf 16913031292) (lf 44533509398537) (lf 44533509398537)) (lf 3288670225) (lf 122060220809414) (lf 3178761)) (node (lf 2214780949) (lf 12685107355) (lf 193520556818512) (lf 3547567)) (node (lf 1335331) (lf 125907840311429) (lf 13429788191944845393964) (lf 3187075))) (node (node (node (lf 11208302727) (lf 116559507521576) (lf 11208302727) (lf 11208302727)) (lf 876591) (lf 15101206735) (lf 139104127525053)) (node (node (lf 12013707411) (lf 15772336214) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 14698569883) (lf 3195163)) (node (lf 14698111123) (lf 1135011022429913244) (lf 6913040483) (lf 3342673)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 16040911055) (lf 9663963152))) (node (node (node (lf 9731907719) (lf 12080472116) (lf 9731907719) (lf 9731907719)) (lf 7315234853) (lf 5704933395) (lf 1153061709118554334)) (node (node (lf 5704687637) (lf 139653278580836) (lf 5704687637) (lf 5704687637)) (lf 101716973625493) (lf 139103053717661) (lf 3522857)) (node (lf 8117414157133615890572) (lf 140200551833775) (lf 129757741613220) (lf 3318163)) (node (lf 30239724216359) (lf 1679555) (lf 140753462198480) (lf 139647641436176)))) (node (node (node (node (lf 872488965) (lf 12080930868) (lf 872488965) (lf 872488965)) (lf 6715398561535624495238) (lf 13758931085) (lf 2097401)) (node (node (lf 9731956871) (lf 14362894422) (lf 9731956871) (lf 9731956871)) (lf 16040468655) (lf 120960574963908) (lf 3252619)) (node (lf 5838921751) (lf 855784546461073558) (lf 140202833862863) (lf 3506487)) (node (lf 2214830097) (lf 1613893) (lf 893035) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 1335403) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168335525) (lf 16040714439) (lf 17114816699)) (node (node (lf 6493974569610265067656) (lf 123159530176596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702673) (lf 999917328870719638) (lf 3293453)) (node (lf 153933104447496) (lf 12550824091) (lf 1585320401457250336) (lf 3211591)) (node (lf 1351843) (lf 56630687948871) (lf 16980484301) (lf 3416479))) (node (node (node (lf 11208417415) (lf 11275165736) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 1712333) (lf 1139548160517701820)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 123709890977949) (lf 3391773)) (node (lf 1279039888305635348) (lf 4228341815) (lf 59930430971973) (lf 3473749)) (node (lf 99517145063557) (lf 14027382921) (lf 16040714415) (lf 100065222246416))) (node (node (node (lf 11342520453) (lf 139650057355316) (lf 11342520453) (lf 11342520453)) (lf 11879686285) (lf 14430150867) (lf 1148555359906676926)) (node (node (lf 99516339626131) (lf 138553901154406) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 9298154428528259072156) (lf 3260715)) (node (lf 12819112087) (lf 4228259873) (lf 61029808136231) (lf 3490145)) (node (lf 56628540153895) (lf 1794255) (lf 140753461969072) (lf 98966515908636))))) (node (node (node (node (node (lf 1106053) (lf 117658213859356) (lf 1106053) (lf 1106053)) (lf 88858040197222780681601030) (lf 5436448837) (lf 811091)) (node (node (lf 9887797121270329483268) (lf 123157516910646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906349229) (lf 14698569875) (lf 141304358969569)) (node (node (lf 117110136348821) (lf 16913358972) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036711958) (lf 69825498701911) (lf 3309873)) (node (lf 14966841487) (lf 175926021586976) (lf 131407143526599) (lf 3424613))) (node (node (node (lf 4630814725) (lf 1597603) (lf 4630814725) (lf 4630814725)) (lf 26940786663461) (lf 1695823) (lf 2056315)) (node (node (lf 13892706439) (lf 15435874371) (lf 13892706439) (lf 13892706439)) (lf 16040583343) (lf 1761367) (lf 3416479)) (node (lf 14429642899) (lf 101717040857256) (lf 17114587355) (lf 3350935)) (node (lf 794657) (lf 14295867589) (lf 1958123) (lf 3342703))) (node (node (node (lf 1543626759) (lf 16912769148) (lf 1543626759) (lf 1543626759)) (lf 101716168319113) (lf 1712209) (lf 208915598884972)) (node (node (lf 7674638256168252833928) (lf 16644735060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 797232803100295312) (lf 14967087323) (lf 3277079)) (node (lf 1270064574820999186) (lf 139100906021021) (lf 1153045214564942032) (lf 3195211)) (node (lf 29140078370853) (lf 14430101703) (lf 9298226494919463764140) (lf 3359103))) (node (node (node (lf 1140924423) (lf 100067638165556) (lf 1140924423) (lf 1140924423)) (lf 1532067) (lf 1843409) (lf 1720444884831944766)) (node (node (lf 3556941843) (lf 138553498501216) (lf 3556941843) (lf 3556941843)) (lf 169328347856932) (lf 139103322218709) (lf 3211559)) (node (lf 103914386186381) (lf 69823216705591) (lf 13134550210374361710628) (lf 3424599)) (node (lf 125905692565637) (lf 13289160840) (lf 17248936173) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 10469859356) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 5167947789) (lf 2056419)) (node (node (lf 112710479126669) (lf 15772074038) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 1531270608053633044) (lf 17249050849)) (node (node (lf 954862087519248530) (lf 17047683198) (lf 954862087519248530) (lf 954862087519248530)) (lf 105015777091751) (lf 12913288357382577635406) (lf 3473717)) (node (lf 999903581619568782) (lf 581699) (lf 130857387704486) (lf 3408231))) (node (node (node (lf 11074084997) (lf 15033172003) (lf 11074084997) (lf 11074084997)) (lf 57727649128485) (lf 6375989319) (lf 8523833435)) (node (node (lf 26939175837705) (lf 2031683) (lf 26939175837705) (lf 26939175837705)) (lf 3288719377) (lf 1540278906820018198) (lf 3514795)) (node (lf 14429905047) (lf 4228341787) (lf 17114587343) (lf 3473729)) (node (lf 15100813457) (lf 14295801989) (lf 68726792429645) (lf 3539315))) (node (node (node (lf 4765048839) (lf 100066832859176) (lf 4765048839) (lf 4765048839)) (lf 828759099802173576) (lf 15101206735) (lf 141304224768221)) (node (node (lf 5570224147) (lf 125358687682646) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 14967070931) (lf 3473689)) (node (lf 14698127515) (lf 139100905906333) (lf 1153045214564843680) (lf 3178833)) (node (lf 55528088969221) (lf 14430036103) (lf 13503516619794991923246) (lf 3506559))) (node (node (node (lf 2751602697) (lf 117659824472116) (lf 2751602697) (lf 2751602697)) (lf 3288702989) (lf 1728595) (lf 141304358985919)) (node (node (lf 5704491029) (lf 15772450916) (lf 5704491029) (lf 5704491029)) (lf 101716973740197) (lf 139103322218653) (lf 3424553)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 129757741859012) (lf 3359067)) (node (lf 8412526037914533249156) (lf 745551) (lf 17248919761) (lf 15771762704)))) (node (node (node (node (lf 1597587) (lf 139648446742556) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 15906513101) (lf 1859763)) (node (node (lf 918820095555379332) (lf 14227767363) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449600047) (lf 186922681532436) (lf 3187075)) (node (lf 5838659603) (lf 855785096552530070) (lf 123710025162959) (lf 3408183)) (node (lf 2214830097) (lf 1630403) (lf 197919140266084) (lf 3539303))) (node (node (node (lf 11074183301) (lf 15435874339) (lf 11074183301) (lf 11074183301)) (lf 10920940888539839889416) (lf 14966989007) (lf 16980599003)) (node (node (lf 82208726765350394861289480) (lf 17046683715) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11215841098488869093392) (lf 122060220809366) (lf 3211529)) (node (lf 1543675913) (lf 16845873339) (lf 1585320401457250336) (lf 3178821)) (node (lf 303139) (lf 125908377182341) (lf 16980484325) (lf 3219847))) (node (node (node (lf 13355786375) (lf 117659019165736) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 123709085573265) (lf 1153060609606910172)) (node (node (lf 14161191059) (lf 16644751446) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 9224371956933029675162) (lf 3277083)) (node (lf 14698373275) (lf 1135011022429847708) (lf 15504023779) (lf 3375445)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 16040911023) (lf 10939924496))) (node (node (node (lf 11342520455) (lf 15772057652) (lf 11342520455) (lf 11342520455)) (lf 7315234829) (lf 6107619411) (lf 1153061709118554302)) (node (node (lf 46731190509573) (lf 15435915366) (lf 46731190509573) (lf 46731190509573)) (lf 846777897163571364) (lf 139103053652125) (lf 3162411)) (node (lf 10805797007) (lf 17114325175) (lf 1892455) (lf 3375457)) (node (lf 25841275035655) (lf 1794253) (lf 140753462198448) (lf 10469269532)))) (node (node (node (node (lf 1409359877) (lf 12214255651) (lf 1409359877) (lf 1409359877)) (lf 8486322024707362447522) (lf 15906611405) (lf 17181909176)) (node (node (lf 113809185431687) (lf 15033172035) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 120960574963860) (lf 3260675)) (node (lf 47832446984211) (lf 101717107974313) (lf 15101321423) (lf 3522871)) (node (lf 53328528777233) (lf 55531042086981) (lf 909419) (lf 3309933))) (node (node (node (lf 1105927) (lf 1925283) (lf 1105927) (lf 1105927)) (lf 92919941079177) (lf 13893165199) (lf 16846119099)) (node (node (lf 7674566190327676371080) (lf 125358553464916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 1794139) (lf 3326221)) (node (lf 153933775552520) (lf 16845856923) (lf 193520556703776) (lf 3227975)) (node (lf 1368227) (lf 56630151012359) (lf 16980484269) (lf 3441021))) (node (node (node (lf 13355901063) (lf 15771959336) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 14027432081) (lf 1153060608667254972)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 139103053766869) (lf 3440925)) (node (lf 1279039888305635340) (lf 8523341883) (lf 59930430971941) (lf 3490133)) (node (lf 125906229469349) (lf 14027366537) (lf 140203773452495) (lf 9664225296))) (node (node (node (lf 11342585993) (lf 12214362166) (lf 11342585993) (lf 11342585993)) (lf 15906250925) (lf 14698586323) (lf 141304359002361)) (node (node (lf 117108525670547) (lf 139653412798566) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163456660) (lf 1826911) (lf 3309867)) (node (lf 14966595735) (lf 175926021586976) (lf 13208364209916567371846) (lf 3514795)) (node (lf 56627600613383) (lf 1925327) (lf 140753327751344) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244e36687b30ef5 0xd2417f49158a72 0xc5a0f1c10303c6 0x77417f491785aa) (w 0x18a433349198206 0x247623884ac9237 0x247e140828302d5 0x248632286030919)) (q (w 0x1e12491c6030ccd 0x1d8c25849258f7a 0x4fc493c6c90d66 0x24ae07a82e89253) (w 0x14a425a492d8596 0x24c63e48762925f 0x1b24499c7c90e29 0xb2c09d8307126b))) (q (q (w 0x24e63de87ba926f 0x14e4322893b8ef2 0x1b4002493d8b5e 0xaa4055493f80d2) (w 0x250630b858e8553 0x3024a1c11d0275 0x27e201809b013e 0x1b22060c6110ce9)) (q (w 0x251e25689459262 0x25263338605060d 0x1aa435787cd0e3a 0x12b24a5c7670ed6) (w 0x3fc00c494d8c16 0x253e24e849f0072 0x195a4a8c611093d 0x11c424849538c6a)))) (q (q (q (w 0x255e3e487c692ab 0x3f40b549598f72 0xf1c25d495b8296 0xebc250495d8a2e) (w 0xba24b0c10912bf 0x2596305896381da 0x15fa4b3c3250c45 0x1ef436e49698aaa)) (q (w 0x1f243ab46dd8ef2 0x12ac247896b8ec6 0x1ecc36f496d88e2 0xb940b0896f8e1a) (w 0x25c63de872a85cb 0x1dda4b9c7b70e8d 0x25de3e389758f92 0x1eae35987ab0c19))) (q (q (w 0x18724bcc37904d1 0x1ecc386497b8cfe 0x25fe29684b692fb 0x1da24c0c3cf00c5) (w 0x1c223b4c7930f52 0xddc18d49839266 0x261e1bb8316930b 0x1de44c4c7bd0eb1)) (q (w 0x11c429b848f1317 0xeb42db856e891f 0x25d64ba8762931b 0x1dfc3be498f8956) (w 0x1c2a4c9c7311323 0x265e1bf899592e2 0x1d6a4ccc3cd0971 0x125436f899b8f66))))) (q (q (q (q (w 0x146c25b499d82c2 0x26863018662933f 0x19624d1c3a70939 0xf3c25d49a58c6a) (w 0x199a4d4c52d134f 0x1f2439449ab86c6 0x1b563db86d4935b 0xc144d7c9330e51)) (q (w 0xe9c25249b1870e 0x26d638a83049367 0xbaa4dbc4670aa1 0x16dc32f49b98596) (w 0x26f635786e09377 0xfc437f87750e95 0xb6417c49bf84ae 0x624e1c1011383))) (q (q (w 0xf3c00c49c58202 0x95c3528700938f 0x272649184aa8e03 0x9a24e5c34d0cb5) (w 0x13d424f49cd8c72 0x13842798402939f 0xf9c20983e893a3 0x275613c826893a7)) (q (w 0x624ebc7bd0e15 0x197a458c8431162 0x1c424ecc4f70b7a 0x27763af89db8efe) (w 0x1d724efc49305d6 0x159c24987890f52 0x27861e784b88ebb 0xc6a4f1c34d05f1)))) (q (q (q (w 0xdbc13449e58416 0x26b64d687c686df 0x1d7a4f3c9950711 0xe5c4e349e98efe) (w 0x27ae3e4878c938f 0x18bc33347838f06 0x27b62db85f48c5f 0x151a4f7c6190631)) (q (w 0x182c24949f189d6 0x1bfe37f825693e7 0x17924fac4ef1395 0x54426b49f7887a) (w 0xb042ff49f9890e 0x248c25649fb8b7e 0x278e16a89e293fb 0xc224ffc9af0705))) (q (q (w 0x1efa500c6b30e2a 0x19241748a0392fa 0x27444a74a0581da 0x27463d987be929f) (w 0xbb4503ca030c91 0x271608489c49413 0xd8c505c68511b5 0x1a9c3958a0d8706)) (q (w 0xb2c174870b141f 0x1922508c213110a 0x236c46c8a138c52 0x1aa43df86850d16) (w 0x215c0e682ed0e1a 0x107c2014a119422 0xdc25084a508fe 0x15cc11e828503d6)))))) (q (q (q (q (q (w 0x284446783ad0ade 0x23540df886f01da 0x28460cd861d0c46 0xd5c1f5802f05f9) (w 0xe9c25284f1082a 0x11fc24084030032 0x132c30d4a158c32 0x6420182d9142f)) (q (w 0x128424f83af074e 0x12924e2c9c5142a 0x6427983a7020a 0x253c23f84810806) (w 0x286627989b2942b 0x282a50dc47f0806 0x1902505c6490c52 0x99413184d10cda))) (q (q (w 0x28762b888be8cdb 0x1ee250fc9590c8d 0xd8c32483051266 0xd8c1824a218c52) (w 0x289639483829447 0x289e1b189ff0609 0xe0c4b8c9710f75 0x28ae34288ca9453)) (q (w 0x28b637787b30e59 0x28be30d864f093d 0x186a518c3ad0ae5 0x1ac43e24a338c7e) (w 0x11741f54a358c92 0x286a51cc3a7146f 0x98c4e2894f020e 0xc94190821d04b2)))) (q (q (q (w 0xba24e2c623037e 0x25cc3d14a1b8c16 0x272251dc5cf07e2 0x1aa435787cd0ed6) (w 0x141c18287190e3a 0x1ecc3b349c986c6 0x28f625587cd0ecf 0x2724302860b1356)) (q (w 0x18d433a49c98a0e 0x1f343d98718947f 0x290633383050e33 0x1bec521c7b10d35) (w 0xd2c1344a45800a 0x1bbe3d986ee948f 0x1d22523c345148d 0xfc40028a439486))) (q (q (w 0x1a9c3dd86489493 0x293649d86489497 0xb2c1734a4f8a7e 0x294e3d8874894a3) (w 0xbea521ca4307e1 0x141c2554a5585aa 0x26d635989b494af 0x135a4d8c3631361)) (q (w 0x15ba52cc14f09c6 0xd8c1c34a5b8b86 0x297e304830494bb 0x9a2530c2cb0609) (w 0x159a1a3c347069e 0x25dc3334a63839a 0x62c19c837a94cb 0x1a9435143398322))))) (q (q (q (q (w 0x1a8e16c80e086f7 0x1a96246860b0609 0x299e24686070ac5 0x1e1635387590f0a) (w 0xbe41b6828104d1 0x29a616a891705f6 0x186a535c0fd0031 0x1de429c4a6d85b6)) (q (w 0x29c63bf876a94df 0x1ec1f54a738e3a 0x1acc3b184aa94eb 0x270607e89c094ef) (w 0x192253cc2db04d1 0x1d8c53dc6b30f72 0x29f631484710956 0x186a53fc36314c1))) (q (q (w 0x3e42484a818c6e 0x24ee49d853e9507 0x264e29c89930705 0x14e24c7c98f0a71) (w 0xa642fe4a859316 0x2a265148648950f 0xba44cac9950705 0x10d42e084029517)) (q (w 0x2a361cb85fd0bee 0x17d2526ca4d0a71 0x14e2547c5fd04fe 0x2a3c2e34a9192ea) (w 0x90410e4a938bea 0x18f41344a958532 0x2a664b88646952f 0x69c5134a9b8712)))) (q (q (q (w 0xc2254fc2cb153b 0xb2c2588aa194e6 0x2872551c507023a 0x1c2c17381c5039a) (w 0xe242d6872b0d4e 0x1ac43694a1d9536 0x12da552c1410da7 0x3bc3fe4aa78a4a)) (q (w 0x2aae4cd87be9553 0x16b41ce8645092e 0x1242556c5710ae6 0x1d7c557c6490c06) (w 0x1c4435486af0f7e 0x1a6c002470d8e1a 0x1d6c248475f8d3a 0xba43df860b0d52))) (q (q (w 0x502558c70d0c92 0x25ac52b4ab38d96 0x17d255ac4710922 0x5340c64ab7888e) (w 0x29f62838a7c9573 0x1a9255dc06f027d 0x1acc35487150eb6 0x28ca352c7b90f7e)) (q (w 0x3d45584abd8906 0x2afe38087a69563 0x111c560c5ad0bf1 0x2b1629f86451587) (w 0x1a9c35487790f7e 0x2b123adc7590eb6 0x1912562c7770f72 0xaac1c34ac7881a))))))) (q (q (q (q (q (q (w 0x17e2562c729158a 0x29e418b4ac9888e 0xbda565c1bf0432 0x1ac437a4acd85aa) (w 0x1c7e358871e8deb 0x26e2567c20f04d1 0x53413449b981ea 0x1ac6358871295a3)) (q (w 0x2b32389ca4504ad 0xc8452a4a4583ca 0x1c3638682e895a7 0x2ac655880f50c0a) (w 0x1bec12b4ad5909a 0x2aae555849095af 0x18042b14ad98c8a 0x1d263a483f095b7))) (q (q (w 0x2b761a4834304d1 0x242a56fc9710c99 0x180c3244ae18d0a 0x1a9c3ac87bb091a) (w 0x1a14345891095c7 0x149c0a784d695cb 0x1ef43654ae78c76 0x27cc1754ae98e16)) (q (w 0x31a4f9c70b0eb2 0x24943764aeb8356 0x2bbe14082f895db 0xb82554c0f51551) (w 0xc8456640dd81ba 0x2bce396838695e3 0x14fa57ac14d0681 0xc8448b4af79226)))) (q (q (q (w 0x2bee1ce849295f3 0x288c57ec6050ccd 0xc2c49a813e95ff 0x2c0e4c486ca9603) (w 0x1a540024b058926 0x69c09f46958d2e 0x12bc3b186b30d92 0x1cac1c44697823a)) (q (w 0x187c1b18ae4960f 0x11ac0624b099126 0x1fcc07788150356 0x1bc15082990276) (w 0xc94431821d034e 0x1b2438e830b1612 0x1d8c3b586b30d5e 0xeec449811d095e))) (q (q (w 0x11c403081f3037e 0x2b7440a4b0980ca 0x241c07180ef05f2 0xbe401b8a6a9617) (w 0xb541908add15e2 0x2c2c55a8ae494d7 0x86419082d50c3e 0xf3446c81bf0776)) (q (w 0x224c5848696956b 0x236423883bb156a 0x24c43844697879a 0x11c408e89b9095e) (w 0x1bc63d486f0956b 0x5041198b098d9e 0x2444572867a9617 0xeec2558a5709fe))))) (q (q (q (q (w 0x11ac1f54b0d8b16 0x19403787f3161f 0x1b244f98141073a 0x1d8c3b286b30d4e) (w 0xc3c43181a7161a 0xeec55a88930426 0x12ba4f9c0f508e2 0x11c408e8943128a)) (q (w 0x5041168388956b 0x1d6435386cb0e56 0x23cc2b9839d0926 0x224c1098863039a) (w 0x16241dd81a7156a 0x27cc0e280f508e2 0xf3446c869710f6 0x66c29c46978c46))) (q (q (w 0x2a8655084ae93e7 0x12c255ac11d0596 0xddc33e4b0d8226 0x2c4e342887c9623) (w 0xc2458ac6050c91 0x1acc35787b90e3a 0x47425787630ed6 0xd6c57c46af88e2)) (q (w 0x4ec1c1876b8226 0x1a9c58bc6cb0e56 0x261a58cc4910eb2 0x2a5a58dc2d50642) (w 0x3bc58c4a978b56 0x225410c8a6b102e 0x1abc342890b10fa 0x6fc1dd8397034e)))) (q (q (q (w 0x1abe238806103e6 0x2c662488b030275 0x1abe1dd8a7d0d5d 0x18ec58ec5270cf9) (w 0x1abe55886ae963f 0xd8c51189331589 0x2b160d3868511b6 0x1abc558896710dd)) (q (w 0x2c861e686970c3a 0x1814305875b0921 0x13fc537475b834e 0x1d6433e8a6f8d4e) (w 0x189c314849111b6 0x69c3ad8ac50c06 0x2c8410e829f0532 0x1840f981bf110a))) (q (q (w 0x1a5c30e86af0b16 0xd6c1c1475b879a 0x1d643dd8aae958b 0x66c58b87598d4e) (w 0x1d6c10c8a6b100e 0x235403081bf072e 0x18743578ab110de 0x29aa3adc3cd0d2e)) (q (w 0x282a535c1bf0432 0x46409f4a0b8f76 0x69c5078a0a962f 0x3bc4038a6b110a) (w 0x2354558886f0eb6 0xf3403083970d5e 0x1b3234bc6970c3a 0x1d6e39686af8f66)))))) (q (q (q (q (q (w 0x2a4452b4a0b8276 0x11c458c4a0f8a0e 0x1a5e345869694d7 0x2a52548c6350ced) (w 0x1a5c30e4a95837e 0x173c1af8abe8d2f 0x2afe3318667052e 0x2c860a08ae905d5)) (q (w 0x22ea591c2cb0611 0x1a2c30e4b25879a 0x12c43b58922964f 0x141c3b187c714ae) (w 0xe5c1e489c48ed7 0x188a4e2c58900c2 0x2cae10e8b298642 0x1dae3bb87c90ed5))) (q (q (w 0xc22596c7770a71 0x15ca597c4af0c16 0x182c2574b31876e 0x1c543b18b2e9667) (w 0x271613289c4966b 0x2cde1c4875b027d 0x6fc4b389c51655 0x1dac29c49c580c2)) (q (w 0x232c4e485071106 0x1cca3b5c1a70d0a 0xd8c54449c9946a 0xeec3b58b24946b) (w 0x1a5c4e2861d03e6 0x27163148a348ed7 0x502515caa31455 0x24fc3668a3581e2)))) (q (q (q (w 0x1dec34d86a9000a 0x10b437d853d0d3a 0x28741588abf04ae 0x246c331835f06ca) (w 0x230c44b88290aee 0x1a144658629034e 0x191c1558ac28d37 0x1ddc3dc83890a7a)) (q (w 0x46c34d469d8e52 0x12ac258860b08f2 0x1a7435987630f8e 0x232c0d386290a0e) (w 0x220c10988550d0a 0x162c0f983bb1456 0x18743b5886d0b12 0x2c9459386971192))) (q (q (w 0x13fc25b46978d2e 0x4ec34dc5390226 0x1eec35386cb0ef2 0x253c3ff80ed0c92) (w 0x69c23e8893111e 0x1aa41658a268d53 0x7cc0df8397034e 0x2a7444946a980c2)) (q (w 0xf4c35486050c52 0x1aa634b8b2703e6 0x1b3646c8aa31125 0x285237dc1f3153d) (w 0x1dee03081bf072e 0x53432080dd0c35 0xff421f843b0326 0xd6c50287ff0ef6))))) (q (q (q (q (w 0x246c237860b0226 0x1d8c3e38a570962 0x141c0d3869d0d66 0x18a437d888f110a) (w 0xeec33086a90d9a 0x16242c581f3037e 0x37634b876b164e 0x1eec354cb1505d1)) (q (w 0x1de4366c6a70e16 0xb241ad8a8a8df7 0x11fc31d861b0cfa 0xd6c39583829053) (w 0x189c385867d0d4e 0x3b40d38a0505d2 0x253c537870a929f 0x253e07681a705d2))) (q (q (w 0x285606e86851129 0x2b0250ecae10ef5 0xf2450e4a2b8556 0x2cd250ec0dd0d2e) (w 0x2ad408e860314f6 0xf344034a6f8776 0x287450a81f314de 0x11f434d8308943b)) (q (w 0x1a9c46d87150ef2 0x1c243858ab50d66 0x253c50282e90c06 0x7cc1dd8a1d01da) (w 0xb2c06e86970b16 0xba206ec1a7142a 0x4ec34dc6d113b6 0x20541e4877a8e2b)))) (q (q (q (w 0x2cd4359870912ca 0xf3446c8ab5023a 0x7cc1dd80dd120e 0x37650a8697164e) (w 0x253e25889750a79 0x18a4502860b141d 0x285616180c293b7 0x295a50ec3b70949)) (q (w 0x1a9c3b1870b12ca 0x259636486cb0d66 0xe2430382310acd 0x1d8c395878914ae) (w 0x1c3c35986a70d5a 0x73417687090e16 0xfac1ce83ad11e6 0x19403787f308d6))) (q (q (w 0x69c57289650282 0xf243bd881501da 0x241c34b83bb11b2 0x2c9c06e821310c6) (w 0x1a9c55946ad879a 0x19241f587bb00ca 0x1274250841501c6 0x1d8e3138611074e)) (q (w 0x10b435387790a79 0xbb455f86630e16 0x202c35981cd0f8e 0x9ac07183ad0d3a) (w 0x9a424f849d0a0e 0x18ec31f84cb102e 0x203c3fd87630806 0xe5c3bd88070fee)))))))) (q (q (q (q (q (q (q (w 0x18442d581a7037e 0x162c2bb83c90c4e 0x37410c82130d2e 0x219234ec3cd0d5a) (w 0x186a353c8570a0e 0x382359c48105ba 0x1d8e07f870b8296 0x1e023ddc3710cf9)) (q (w 0x1f1e29c80e3154a 0x14e44b2c5071625 0x1ff43e4819b0eee 0x21dc08e877b166a) (w 0x7cc06e886710de 0xf2430e876b0776 0x192a06ec697079a 0x17e443e85ad0c52))) (q (q (w 0xad43ed846b0d0a 0x1cc43e183890556 0x259429c877d0efe 0x162c437884d034e) (w 0xc8c1e6861d0ed6 0x1aa2325c62301ba 0x24fa354c7c30e22 0x242442488b71486)) (q (w 0xe9c20188290d4e 0x111c27f850507d6 0x19408b84c30816 0x5740b0853f0a72) (w 0x1b843be81410276 0x276c354877f0da2 0xe5c1dd80ed1422 0xf343b5858b0b12)))) (q (q (q (w 0xf240d380dd0646 0x1b8632586970c46 0x11bc5078685102d 0x1b8434e88070c36) (w 0xf342c483bb0ef6 0x18740d380dd061a 0x192c34b86230792 0x11bc5078ae08c97)) (q (w 0x192c2d588d50c36 0x18742c483bb034e 0x188c06e830d079a 0x374356887a81bb) (w 0x376593876b0c3a 0x1c322c4c7c90dd5 0x2654173464b81f2 0x1a7623e84b68d2f))) (q (q (w 0xcf619f833d0c35 0x143c1f889730ee1 0x1ab631e87ba867f 0xe22370c2a10155) (w 0x1c363be877f0e62 0xad41c4476b8a7e 0x1dee53984ae8ee3 0xd623bec28106ad)) (q (w 0x26aa1aac35504ba 0x1eee28383598c52 0xba2414c6a50c89 0x26bc185493f9306) (w 0xc8430f4965870e 0x265628d854892e7 0x187406e869111d1 0x276e01783ea935f))))) (q (q (q (q (w 0x26ba505ca0b0711 0xe224d7c61d0d0a 0x54c0c94a0f8332 0x1ffa508c36d024a) (w 0x3bc4aa4a4381de 0x184c13c82f694df 0x312539c27f0cb2 0x1ecc3e64a7b8142)) (q (w 0x2a7e348861e953b 0x1e1a551c5570b21 0x2a9632389d193a2 0x2ace24185110969) (w 0x4a455ac4850971 0x2b0e09488b09583 0x25ae48e896b0921 0x1922570c5210cf1))) (q (q (w 0x1da42574aab9556 0xb5c0f682f69627 0xdc4584b2584ba 0xb5417c8acd01a2) (w 0x172c2e689be9657 0x2ce62ab858e966b 0x1e1a59dc45b0aa1 0x2a743c847878f66)) (q (w 0x1e4e3d48792953b 0x1e3259ec4550a9d 0x1ea43c445898b12 0xbe4199877c8f13) (w 0x44c18b477d85f6 0x86418a478d86b6 0x2d061ce83e2967f 0x2d0e016802f05fd)))) (q (q (q (w 0xa7c189805d0439 0x2d1e2db8658968b 0x16424eac29b13a9 0x183c33b4b4980ae) (w 0x2d3623385fc9697 0x12ea1bdc37b0009 0x2840c84b4f8a32 0x2d4e04e80c496a3)) (q (w 0xbea1b7c37506dd 0xa8c18a4b5583d2 0x245c14f831896af 0x26b4334429f85aa) (w 0x18e414f826896b3 0x2d762aa858096b7 0xbea5afc3d107d1 0x1cd43994aef95de))) (q (q (w 0x2d8623680c68e67 0x29a25b1c03302e9 0x28c2224a69853e 0x12841d681ec96cb) (w 0x16405e4b6785f6 0x1c0864b6980aa 0x17418a4b6b801e 0x1e463d9879096db)) (q (w 0x1ece2dc83a90add 0x25aa5b7c5570b19 0x18a4332496b88e2 0x19e42ed8a9696e3) (w 0x294c39c4b738cf6 0x2dca529c3a507e2 0x25e62e986ad12f2 0x2a5c13483710cf1)))))) (q (q (q (q (q (w 0xcc14181ec96eb 0xa0e22182a88067 0x2d12154c0590dc1 0x6f401946e1837e) (w 0x87e0df821e8067 0x1902170c1c105c1 0x169c2f246418b56 0xf5e1cb83d68bcb)) (q (w 0x12222acc39b0ab1 0xe541dc44898732 0x8760df821c8773 0x882111c1bf0445) (w 0x16942e34221837e 0x7b60de81ec8b8f 0x7ba0f5c1bd03d5 0x6f40f841ef837a))) (q (q (w 0x27de2d389f683e3 0x16d24eac1bd13a9 0x16742d945b58b3a 0x81e0dc82068b67) (w 0xe92104c1b90411 0xe3c1e143a5871a 0xf161c783c48787 0xe8a2e8c59f0ba1)) (q (w 0x167c2e743a3871a 0x7560db81d48b9f 0x188a4d4c12d1351 0xd2c5394b458646) (w 0x2a3612f8a8c94e7 0x2cd2592c2671649 0x4c04f4b358b3e 0x1a863508004813f)))) (q (q (q (w 0x1234cc6990009 0x1aac01440058d3e 0x1a7e37b82568053 0x95a355c6f904ad) (w 0x1c8419842578dfa 0xcc639183308def 0xfc237cc74507e1 0x1d2c1f846fd8e8e)) (q (w 0xfc63a683f08e43 0x1832262c76f0989 0x1ebc30647238f5a 0x13163e484c48c1b) (w 0x1c8a37bc7bd0ded 0x1ea436047238f7a 0xa63d480288d83 0x1b8a368c77f0da1))) (q (q (w 0x1cd436146e38e6a 0xcc639a83308d87 0x1be234fc7b50d3d 0x1edc34c46f98f6a) (w 0x1aae3db86aa8d33 0x1ce237ec7b70df9 0x1ec439f47358f62 0x163d280048e73)) (q (w 0x1af212bc7a504ad 0x1dd436c46bd8eea 0x1cee3ba873a8db3 0x1dca39fc7750e81) (w 0x1dd435047418eea 0x1c863ba87208d43 0x1afa36dc7270db5 0xfec00c46bf8e4e))))) (q (q (q (q (w 0xe661cc801887f7 0x621cac3950031 0x22b400c47279046 0xe2e1c580188e8b) (w 0x621cbc3970031 0xfd400c439b8736 0x1006200801887eb 0x623a3c8530031)) (q (w 0x226400c474b914a 0x1dbe45a80188e9b 0x623b9c8b90031 0x220400c4775913a) (w 0x1e9645480188eff 0x623d4c8a10031 0x1f8400c47ad90d6 0x6640180188f5f))) (q (q (w 0x100a00bc0170805 0x3420147b1904e 0x4e0098402801b 0x1562201c83f0f61) (w 0x6d439345598386 0x1c9e41e8744836b 0xe6a1c5c8250715 0x20643a3439b8386)) (q (w 0x1d1e41a874a8e8b 0x1dba3a5c82b0e99 0x212c3b9474d908e 0x1dce41687748edf) (w 0x1e923bac8210efd 0x20c43d4477f9072 0x1ea640e87ac8f4b 0x623d6c7d70f5d)))) (q (q (q (w 0x2b2c18d40198ff2 0x27e003809e8f5f 0x129424083af0731 0x1c4a3d8c4e7093e) (w 0x72c3dac2cf059a 0xfaa3dbc2ed05d2 0x22c23dec467075a 0x240c0068013002e)) (q (w 0x119c1d883ea8f93 0x1f4438f83068faf 0x18e416083508fc3 0x16dc32f86570bfe) (w 0x144c28e80129007 0x2bbc1ab82f89047 0x26fa412c6130c7a 0x159c2ce8271081a))) (q (q (w 0x77417d48278aca 0x11542a3482b85aa 0xe84041899c906b 0x174c109858e90a7) (w 0x220601b82f690d7 0xe8a44ccb2505ae 0x11cc524489d8e6e 0x2c0c24b48a188ea)) (q (w 0xe22452c0ef0282 0x50435788a98e5a 0x22d603488a0915b 0x7e60fc81ff0e25) (w 0xbe2389c6350cf1 0x1d7a44cc2d71132 0x140c31748b9822a 0x292606681468c5f))))))) (q (q (q (q (q (q (w 0x2d72565c0eb0281 0x1b1c0914b2583fa 0xb5c57a4123800a 0x6e40db82348d8f) (w 0xb6431b834096ef 0x22c43e482690296 0x23404e80a30142 0x31c062808b011e)) (q (w 0x29625bcc9031086 0x296631b85250906 0x2de4229845f0f91 0x49c0704b7980ca) (w 0x3f40a582d9090a 0x3a4025812296f7 0x50409f823901e6 0x2dde37a8b770da6))) (q (q (w 0x504248806d1169 0x4641bd48b581de 0x4fc07980e916fb 0x3a409d4b7f8282) (w 0x1a41bd4b81822a 0x2e045bf8b8380da 0x2e064bb853896ff 0xc1a317c5030c5e)) (q (w 0x1c041bd82d1022a 0x73c0e481fb03ea 0xc1a5c2c23b0472 0x2e125c3c11505a6) (w 0x14e25c1cb871706 0x248c2484b858a06 0x1de43bb898912ae 0x148c3e44b898a72)))) (q (q (q (w 0x2a4438984411717 0x38c0e282fc971b 0x2e4631c865a971f 0x1abc0a08b8f0475) (w 0x49c1cd4b8f8dde 0x1b1600286c49727 0x4ea5cac107093d 0xe225cbc11501ca)) (q (w 0x10643e44b998e66 0x2e7627a8b949737 0x2e345cfc41f0cb5 0x24ba5c6c635134a) (w 0x13c44d14ba1878e 0x14ac29287c89747 0x4bc5d3c4b7174b 0x1a825d4c47d1746))) (q (q (w 0x44c25b4bab81ca 0x34009876e975b 0x1ec0634baf9216 0x1d45a94bb18116) (w 0x27404680bc96a7 0x22e608c88b89767 0x269a406c3cd1019 0x2ed645889a7825a)) (q (w 0x2e5c09f80eb16f9 0x255c4a44b7d8282 0x168c32389049293 0x168c3224bb78b3a) (w 0x1924315833e9773 0x278609689e09777 0x19225dec52b0975 0x2d4c4584bbf8c5a))))) (q (q (q (q (w 0x4b44584bc19762 0x4c45614bc3824e 0x2e5623e8b949587 0x2f1614782910cc9) (w 0x2f1e1c8838d0919 0xbfc17e82d50655 0x2f2e09784b89793 0x167437c879d0b69)) (q (w 0x15ae012856a979b 0x1d3e22686f90e9d 0x16d25e7c3cd0969 0x1a0451f45b584e2) (w 0x2f4e1bb871297a3 0xc2a5eac5a10ac9 0x2ee25ebc28f051a 0xe7c3c24bb98b3a))) (q (q (w 0x2b6c3224bd98b5e 0x3ea56dc5af080e 0x1342c140fb8d8a 0xa441468b5c8d8b) (w 0x2f6e0798140851b 0xe7c4504bdd80da 0x2f7e5e38491092e 0x10ce21784330afd)) (q (w 0x1642362c04b0d89 0x15542b14be1879a 0x15ae0e7856a8ac7 0x2f8e1f783ed0899) (w 0x2f9617e86130cb5 0x2f9e2d1859f0cc5 0x174c5f4c3cd0b19 0x14f4216866297d7)))) (q (q (q (w 0x16745ea4bed8a12 0x2fbe2d8864697ab 0x3ea5f8c35f0705 0xec1ca40fb8196) (w 0x2c5e0348b1697e7 0x33e07480cf0921 0x19f25fac2710c99 0x1b411d4bf78ba6)) (q (w 0x11f44cc4bf9839e 0x18d4340865a97f7 0x2ffe368813a97fb 0x30060a08b090475) (w 0xee2601c5d30b25 0x2fca602c3e5083a 0x4bc18e4bf3837a 0x3a43af8752980f))) (q (q (w 0x1a40378bdf089a 0x10243c24753978e 0x15843224785880e 0x22843a4848d0982) (w 0x8e4067804b0ebe 0x2ee43a9813f0476 0x1d4e2158bc717ba 0x21c22686bf0ea9)) (q (w 0x18c43324c098816 0x128420c84fa9817 0x303e2ec8a3e981b 0x30461a585bf1349) (w 0x9a2609c089016d 0x11640614c159132 0xf4c2224c178146 0x14ac05184590baa)))))) (q (q (q (q (q (w 0x306e00b83969833 0x307620384091241 0x307e390879f0b65 0x1d1a2e7c7a70b9d) (w 0x18e457a4c21801a 0x14e4489813e95eb 0x12e427f81131227 0x309623e8c23896a)) (q (w 0x291a613c5d30b1d 0xac437f4c298bb6 0x8642c74c2b855a 0x1a046084c2d8bae) (w 0x340098772985f 0x199a618c8d5002e 0x2f02333c72912ae 0x30d65bd8c338356))) (q (q (w 0xad43f882ab08d6 0x30e61b58382986f 0x24e45df82570e4a 0x14fc3c087790e66) (w 0xac415689011082 0x30f661b88d69877 0x266c34e88b5118d 0x1f143df812f0da6)) (q (w 0x210419f862b0c92 0x13fc46b88af1202 0x143c3a08c2a916b 0x1b8c1c1815f065e) (w 0x102c32687c50e66 0xfb621583ed0b5e 0x10ac61e8813116a 0x23c448088411876)))) (q (q (q (w 0x1c941b5450f9122 0x6341618ad086d7 0x240c42181ab1782 0x12f430a858c8e83) (w 0x2c1a45ac3cd0ba6 0x25845614ad197b2 0x1d4c463847d0d3a 0x24e435786ef15b6)) (q (w 0x1cac3968989124a 0x13fc46b88410712 0x23c428788910ed6 0x1e043998c388a1f) (w 0x2efc15682570e4a 0x240429c87791272 0x204a392c2b11082 0x143c3924753986e))) (q (q (w 0x2c1e38685388e4b 0x26fa287c50f0e4a 0x1de43998bd917e2 0x1e1c53347258f02) (w 0x101c32287bf1336 0x1c9429f874f0b5e 0x2404420869d118e 0x2fc2392c629115e)) (q (w 0x1c92533cbbf12e2 0x13fc15a82ad0562 0x8e2392c5030a12 0x30e61c38bd9945a) (w 0x2ddc61dc7c51425 0x231c568874f00de 0x2404386869d0a7e 0x140c28484ff115e))))) (q (q (q (q (w 0x235c448812f0e4a 0x2b4649c8a128e4b 0x1c945264b778e56 0x143e478850f0c52) (w 0x1a840a480eb02b9 0x1924615862b0db2 0x24e458b8b97177e 0x1e043bc86d30dc6)) (q (w 0xd7416883308e4b 0x1d4432486ab0f8a 0xcfc226862b0986 0x1c9429f842b07da) (w 0x24044208c371026 0xab415a88d7115e 0x1c9440943318562 0xcc428743ed986e))) (q (q (w 0x2b6c5dd433191e2 0xe2439589251272 0x2404386853f0856 0xcc64788331115e) (w 0x22bc480884107d9 0xcc429c870d0a72 0xa2198c50f11ae 0x102c0e7806d0ad6)) (q (w 0x2c5c29f875f080e 0x1b4c3c38991170e 0x1efc3e087c30e3e 0x26fc2d786450f8a) (w 0xa615682b115ae 0x19145c185af07e1 0x1cb449989390dde 0xa41c387290e56)))) (q (q (q (w 0xd8c31485090a06 0x2e044d5402994ce 0x15ae314802907db 0x2404420850f0662) (w 0x19f2198c8f1115e 0x1634370850f8c1e 0xf342e98c03116a 0x1c365bb83888dc3)) (q (w 0x1f2420287211856 0x1854241858d0baa 0x1424281812f097a 0x13fc370890f14ce) (w 0x22bc4808841044a 0x14b43704725879a 0x22d6112890f0dc3 0xad42ff846b0fe1))) (q (q (w 0x284c45a49ab8556 0x1c9429c87791272 0x23c42ca88fb1122 0x22d638f830a8e4b) (w 0x16b4463839f1051 0xac44d58c25137e 0x21041188229055a 0x18a41e688af1202)) (q (w 0x140c2848a6706c6 0x165447d86e1121e 0x16b455b4829844a 0x1994322853f0b92) (w 0x1cc44ab89391322 0x26ae31487290e56 0x26ac1c3882907d9 0x243c349862906c6))))))))) (q (q (q (q (q (q (q (q (w 0x165447d87250dc2 0x235c11285330662 0x12da198c8f10c86 0x2bbc5b343ed9586) (w 0x2ed44b082d90202 0x210c27f83ed0656 0x12e2370c47d12c2 0x2e6a392c3cf0262)) (q (w 0x127c25084d3078e 0x4a408080e11582 0xb541f687251162 0xf8a414c47d12c2) (w 0x14c3e4845d074e 0x2e8425a84b90a46 0xe0a4d5c3cf08fa 0x30a45c64a678e66))) (q (q (w 0x1a04608836f1522 0x2ade48689031086 0x1232333c6670705 0x291c60a4adb88e6) (w 0x17ec20a865696cf 0x14a414d87c90b7a 0x176c51f86770a46 0x18d43408c1116ce)) (q (w 0x2d9e48689031086 0x2dde357872d0705 0x2d9a5bec3f116fa 0x9a255bcab70656) (w 0xb0c15e874106da 0x210c23581ab1782 0x1d060978b7b1206 0x1d3c066840b02b5)))) (q (q (q (w 0x1de409d853f0246 0x1d844c486d30dc6 0x1d0440980ef17be 0x1b4034806f0fe2) (w 0x235c45789011082 0xad405c415b9122 0x204c02387410fe2 0x2f7406780ef0246)) (q (w 0x1b0c4c4813f0282 0x14fc3c087790da6 0x224446b88af1082 0xe7c45288128173) (w 0x24043f8874f0e82 0x2e3c45446c3915e 0x13dc21248a9856a 0x22c42de83ab0126))) (q (q (w 0x16442ea821b0f92 0xf3425e86150b1a 0x2964454859511f6 0xb54409834d16f6) (w 0x502454c90d025e 0x3bc4564b678eb6 0x111c36182b51152 0x2ea4463815b0172)) (q (w 0x235c27f85090a06 0x197205cc891121a 0xe1a0adc2bd139a 0xb0c0ad46c396b2) (w 0x6ac5d28b790b7a 0x210c1ad874114b2 0xd3403787f11206 0x4ec23a812282b7))))) (q (q (q (q (w 0x26243c086d30922 0x1f22454c5390ef2 0x2baa456c4f709c6 0x1d024e6c7f10556) (w 0xe1c0ad84f7174a 0xd3417e8033139a 0x22a407180ef1026 0x11ac29c87810e66)) (q (w 0x1b4034806f0fe2 0x2434457884100ca 0x2adc48780b905aa 0x20a44638331044a) (w 0x56e47888d71122 0x2e623a0c6390cb9 0x1b4c0a080ef0ea6 0x231c0ad85390f02))) (q (q (w 0x23c444880b91052 0x235c1988ab7121e 0x1a8461540b9844a 0x2f7c533876082b7) (w 0x1d4e077806d00d2 0x1d4c452839f16f9 0x1fc42358c351026 0x240442082ab056a)) (q (w 0x30643e44753915e 0x165440988fb14b2 0x112c3c280ef0fe2 0x14fc1f88bdf080a) (w 0x264458b8b7f17ba 0x1cb439889890d5e 0x231c3a983870e56 0x89428485030dc2)))) (q (q (q (w 0xd8c45789011082 0x23c405c83631326 0xcc455b890f121a 0x12ea05cc22511ae) (w 0x2522198cbc3174a 0xe1c39486e19266 0x16262c482388ea7 0x7f42b38aed046d)) (q (w 0x18dc3e447858aaa 0x2c9421885829053 0x22960fe85550b2a 0x198a454c47d179d) (w 0x1d0c1e149498b92 0x27ac5bf88a50b06 0x15543c087770da6 0x1b4c58b49cd83fa))) (q (q (w 0xfa24e6c781139a 0x11743e44a67879a 0x27643e44ab788a2 0x2e60d380b895d7) (w 0x1962514ca291425 0x15743224b598c72 0x182c4c48939091a 0x8ac1c389b10e56)) (q (w 0x8ae31483630462 0xa45bccb811235 0x14e2014c3630456 0xa9c5ba422b8856) (w 0x2df66088713147e 0x1d7c5bf8935170d 0x56a49ac74907e2 0x1c7c5f88387170e)))))) (q (q (q (q (q (w 0xd8c48d87d10e66 0x2dfe2eb859282b7 0x19625c1cb67070d 0x2e361348a470b7e) (w 0x29325c7cb030919 0x4c5f94b978c52 0x19d4307858e9733 0x16325cdc6850ba6)) (q (w 0x2f0633a8bb58c1e 0x1a145cd85d301ba 0x2f3e38f87969737 0xe0a601c37916e5) (w 0x140c3904c119532 0x140c3a44c158a12 0xe7c49a4c198a12 0x101449a4c258742))) (q (q (w 0x17541e48592926b 0x2e24079815a9853 0x30d60778b8882b7 0x159a61bc9b50dd5) (w 0x5c5d74aed95da 0x4c6104c3d9216 0x1eac3ab4c2191de 0x24cc4ab8afe987f)) (q (w 0x310623e849e95ff 0x2762621c6850c39 0x160a622c68b069a 0x16542aa81fd0b12) (w 0x311e09789868b13 0x311a624c67f1349 0x2c2409f4c4785aa 0x112c29f4b098472)))) (q (q (q (w 0x7040de82f69897 0x313e30982fa989b 0x314625e86150b21 0x314e08381090031) (w 0xf3c60d4c55825a 0xcc0b54c1b878e 0xaf40614c5785fa 0x1ca4499830698b3)) (q (w 0x2a241c1860518b7 0x317e080839698bb 0xfaa630c47d12c1 0x319622f8c638756) (w 0xe22633c62b0c89 0x25c41c44c6995be 0x31ae34280b892e3 0x31b61e3852b0969))) (q (q (w 0x12e426983a71835 0x49c07084a10d3a 0x318423e82d90202 0x31bc4f0877498df) (w 0x2084447847d18c2 0x2b7416b82fc98e3 0xb0c15e8bf304d2 0x1ec0818bb107d6)) (q (w 0x11ac410888f0eea 0x31d603a83e898e7 0x11ac6398c77879e 0x274c1dc83e698e7) (w 0x6ac5bd8c7298f3 0x5040348bde98e7 0x1424369899b17ba 0x284c52687c50f7e))))) (q (q (q (q (w 0x207c44688930c52 0x31cc34587ff01de 0x22243ee8c711106 0x31ac05c8321112a) (w 0xe9c201839498e7 0x14940938c550942 0x31b463084b50972 0x4046294c5588fa)) (q (w 0xe5c270840298a7 0x204463740198032 0x62408c01516f6 0x314c2508c41074e) (w 0x11f46368c6118aa 0x1b8451240199022 0x44c093876f06c6 0x204625a84b909fe))) (q (q (w 0x28963b789c50e99 0x1a7426983f909f5 0x49c0708c6f1882 0x289400a82d90202) (w 0x640ac8c610a66 0x100a00cc47d13c2 0xe6c1cb81c11502 0x31bc2d48a2e87f3)) (q (w 0xfe400a82d90202 0x278440880191746 0x6623e8c6118da 0x16540df85911071) (w 0x11ac1f0856b072a 0x6d41c587270e9a 0x1d1c3b787ad0736 0x11ac3f7800c87f3)))) (q (q (q (w 0x1b82269c3e913a6 0x1fd436486e186c6 0x134c032807b027e 0x12e427f85250226) (w 0xfa2269cc6d096a 0x87241cc46b00f6 0x314e2c8858d0546 0x1fae2b585950fd5)) (q (w 0x1fcc3ef87ed18a6 0x20e43ea87e90fea 0x8941fc84d30c2a 0x134e2ca856a87f3) (w 0xe2c393874d0efe 0x6d63a3876f036a 0x53c15e8add02d5 0x3441cc1ab1762))) (q (q (w 0x11ac00588c5100a 0x242c41c8bae98ab 0x31be235800b102e 0x17e401482ab0b11) (w 0x20ec45588f9120e 0x31ee2d3859b0b4a 0x8a4579c6af15e5 0xa42b58b01027e)) (q (w 0x22d43b0402986c6 0x15ae4538bc703fa 0x23dc5dc81fd0d49 0x6ac1558bb08d4b) (w 0x6e40dd87f71362 0x15ac3528028916b 0x20e440a402986c6 0x149425b81130052))))))) (q (q (q (q (q (q (w 0xe740058c7b001a 0xfac01a80390756 0xa623588b500f6 0x23bc40588391841) (w 0xd462a8c6f0052 0x1ec1f583ab0072 0x1faa014c00b08d6 0x1fd43f987df0fda)) (q (w 0xa42b5c7d50fd2 0x30f463d8c548053 0xe401a800d1842 0x11ac03d83eb0756) (w 0x6d401484830ad6 0xfe41dd83cd078e 0x205c269880c8053 0x203c40087f7102a))) (q (q (w 0x49c5bd84b91016 0x3192014c029090a 0x1a2c014403580f6 0x274a014c0190642) (w 0x1fd45d781b580ea 0x6d4009456b801e 0xfa20dac8c50fc6 0x56a352c07508d6)) (q (w 0x1fcc3ef87ed06c6 0xfc34586a50faa 0x13fc295856b036a 0x4b44f084bb0906) (w 0x1214408415b879e 0x1a2c0ad83f90012 0xfe64e288ca836b 0x1fbc00b456b9192)))) (q (q (q (w 0xe741f5846b08ba 0x26240a0849700ca 0x14e43c087790da6 0x49c25b84ff0a4a) (w 0x31ec00647d5890a 0x12dc2418c3d1842 0x4ec29c811309fe 0x1d844c486d30ef2)) (q (w 0xd41f5839d092e 0x1fca3efc46b00f6 0x28943ef87f5138a 0xf1c2b580ef0faa) (w 0x1a2c0da83bb079a 0x262c24b41b582b6 0x56c0da80288ad7 0xc846358c730032))) (q (q (w 0x16a42ac40298172 0x6d60408c7882b7 0x15661f4803107c1 0x623eac3b907c1) (w 0x225200ccc710d0a 0x1a2c34288930e1a 0xc8401482b50172 0xd8c3a9470d8172)) (q (w 0x7f42ca8c388ea7 0x1f7e46588c106c6 0x22ac47c84d3120d 0x3084006859b1076) (w 0x18542418c53187a 0x2403782251846 0x6d42ac845108ba 0x22fa056c0ad044a))))) (q (q (q (q (w 0x273429c41b58fbe 0x22dc42488ff0b2a 0x246c0fe88fc89a7 0xe1c394895715fe) (w 0x134c47a47df86c6 0x1bc15a81b50fbe 0x15427f859109a7 0x278463c84bb0c2a)) (q (w 0x2b60568007025a 0x1f7e47a858911fd 0x23dc41b8c250919 0x30822c4c589114e) (w 0x23b441988a3126a 0x11bc24284830b12 0x2c5c5ee8113096e 0x1cb44c486af027e))) (q (q (w 0x142428183870e56 0x6d427f87df06c6 0xf1c03782b509a6 0x1a1405683bb079a) (w 0xa400c870d0d16 0x259200cc0b90642 0x404250402983fa 0x6d64c58490815b)) (q (w 0x6431144d38a72 0x220417c40198172 0x1c365cf8c488b13 0x12323efc45f07c5) (w 0x6430e47e99312 0x132c32040198172 0xf3c09884ba8fd7 0x200624283988fef)))) (q (q (q (w 0x202e29c89770cc5 0x62406c6290cc5 0x17645494019834e 0x16f42788952901f) (w 0xaf405080c29023 0x176c1bc86769067 0x20e61b98b3e906f 0x20ee0838add05f1)) (q (w 0x6405c8b291109 0x229e62180b89103 0x220445ac1a71389 0x6446c88a711b6) (w 0x22061dd83e88033 0x6605c8b270031 0x93205cc28d070d 0x10cc29e48a7842a))) (q (q (w 0xf0e02783c28867 0x16cc1d2873b0f3d 0x16bc1cf89208f3f 0x14fa45fc9391312) (w 0x1ac5ed422b8456 0xd8410183049243 0x254e1028308926b 0x1bfc56b86a11172)) (q (w 0x10b4214857e92ef 0x1e8c2e844338866 0x31401580c29317 0x30e15983888057) (w 0xefe1df82050b05 0x125a4e6c5230969 0x163a512c3a101e6 0x2ebe2c68b3f935e)))))) (q (q (q (q (q (w 0x341cb4bc78cc2 0x128427284d901a2 0x19025edc05f093a 0x19be3378c218676) (w 0x2cf2611c3ad03d9 0xa940554b3d8a3e 0x1f2a152c18d0316 0x10ec1eb4c258e46)) (q (w 0x31961e68ac098ab 0x195a635c68f0cad 0x1545a44c6f8b6e 0x31c62dc85749693) (w 0x12b2639c6030959 0x1f2a4bac53912ea 0x88263cc6291496 0x162e03082a30b16))) (q (q (w 0x1892310c68b0c41 0x13fc4d34c7b8d0a 0x2934301897498fb 0x308e1d78c2298ff) (w 0xe9634a87370749 0x31a39bc93b0c99 0x7942b8493b811a 0x3742c74c818b76)) (q (w 0x155c2b84c838b1a 0x321e2ab856e990b 0x322605082990179 0x12e25abc2a716ad) (w 0x4043a24c8b88fa 0x2db457c4c8d8212 0x1741104b6d85aa 0x29965328538991f)))) (q (q (q (w 0x160a648c5571905 0xf341f047698ed2 0x325623e849c9927 0x127264bc14302b9) (w 0xa641104c99875a 0x327623385fe9937 0x291254eca9d0cc9 0x40c5aa4a458692)) (q (w 0x32860988c8a993f 0x328e280847712e9 0x153a5facbf50711 0x4742574ca588ce) (w 0x32a62ab861a994f 0x1c42655c2cb05d1 0xe424f4bff97fe 0x6644e24cad893a))) (q (q (w 0x32c60cd853e995f 0x125a659c1a70275 0xd8c4a54cb581de 0xe3c6534cb78a0e) (w 0x141c4f94cb98722 0x32f64ee82e89977 0x151a65fc5db0cf5 0xebc2524cc188ce)) (q (w 0x6bc2a44cc3820a 0x331e2348548998b 0x1632664c46d0a99 0x33362ef8ccb8792) (w 0x19ea667c5d30ce9 0x1282668c5d90a3a 0x3e41744cd3875a 0x335e14281ea99ab))))) (q (q (q (q (w 0xf9a66cc5210cf5 0x14bc33d4cdb879a 0x13d432e4cdd8bb2 0x1f562ac87d499bf) (w 0x146c0d684670a91 0xe4c1c68a6299c3 0x338e31a88368727 0x32d2672c6b10f15)) (q (w 0x1282673c72b1312 0x127a674c49f0832 0xaac1264c0d981a 0x33b662d838299d7) (w 0x1992677c3cd13a5 0x1a1c30e4cf186c6 0x33d60d7854e99e7 0x33de25a805f096d))) (q (q (w 0x2bfc5964cf988fa 0x4a57fc1a706c6 0x12e425d84370906 0x15402e83e913a6) (w 0x33f609684bc99f7 0x15c267fc6910c39 0x33ec2c84d018b6e 0x340e02e84b899f7)) (q (w 0xc1a2a5c1ad0a95 0x341e1658d0586c6 0x34263cb871f1445 0xfaa685c47d1745) (w 0x133424f4d0d88a2 0x14ac4d34d0f89aa 0x344e0cc83829a23 0x152268ac51b134d)))) (q (q (q (w 0x119c2a64d1788c2 0x346e1d684a49a33 0x127a2a3c5190a8d 0x16dc5ac4d1d8902) (w 0x347e14d85fa96b3 0x4ea690c5570ae5 0x147c2a44d238332 0x32f665e84929a4b)) (q (w 0x164a391c7230e2d 0x6b42a44d27879a 0x1a444574d2989da 0x341a695c8af0c3a) (w 0x148467a4d2d823a 0xf3467d8c529a5f 0x22ca698c55719f7 0x310c34588b7116a))) (q (q (w 0x34ac44f887f0c3a 0x119404780c690ff 0x34ce1a689ba9a57 0x34d631a834d168d) (w 0x2df2671c68119c5 0x21fc4574b7d8d02 0x34de1d683e090ff 0xe0a69cc3c708a2)) (q (w 0xeb464a4d3b8342 0x2a9e2418aa69a7b 0x15ba69fc483096d 0x335c2b74d418c2a) (w 0xfaa66bc6150ae6 0xddc18e4d4388ce 0x26ee34789ba9a8b 0x303a6a3c2c905d1)))))))) (q (q (q (q (q (q (q (w 0x5440704c0f8a3a 0xc7c17c4151890e 0x352e03d83e29a93 0xf842ac841b0771) (w 0x353e07a89429a9b 0x1a241f98455101d 0x35464a68308901f 0x4c00680170e95)) (q (w 0xdc43634d53918a 0x9a454b8add0d8f 0x20026aac2c3057a 0x200625d84b707aa) (w 0x355e276808f02d9 0xd1c2eb82bb0bed 0x15c1eb4d598cbe 0x356e1f083eb087a))) (q (q (w 0xa046aec03b03d5 0xa541034d5f8ade 0x1892103c57f0b06 0x114c5b24d618646) (w 0x9a41a3874096cb 0x120408086a28e83 0x35961b78a909ac7 0x24cc08e894d060d)) (q (w 0xccc1344d679262 0x35a632d8657050e 0xb8606a82f105c1 0x2732178c7b505d1) (w 0x13944d147b58906 0xb9c13a864c9347 0xd4a4e6c93913ae 0xf121a9c25904c6)))) (q (q (q (w 0x141c4fe4d6b8852 0x6ec1734d6d86c6 0x2ddc09d41b7836e 0x2c4e589858296ef) (w 0x2e0e03782b51705 0xc6a6b7cb291081 0x86459c4d7186e6 0x26864d084ac9673)) (q (w 0x5026b9c55717d5 0x8941954d7580de 0x35e630e88409aef 0x28c26bdc47d19a5) (w 0x174c5484d7d8c2a 0x2fa62ab8be89aff 0x35e66bc868b1081 0x6e46218a271091))) (q (q (w 0x69c6b7881f0376 0x19920dcccff105e 0x12f20ddc3630e32 0x20be33e881f8c22) (w 0x289e31485070cc5 0x2dfa0dcc1b91081 0x284c4244b7f841e 0x6dc35887c51886)) (q (w 0x6de0dc881b1082 0xf820dcc5d3178d 0x211240dc3bb088e 0x1e5a0dbc1b71af2) (w 0x180c52b47978d62 0x30ea214cbed0852 0x11842ff48418d62 0x11a45d848458b7a))))) (q (q (q (q (w 0xc845b648498362 0x2fb63408d7e96db 0x34d2415c31f1055 0x6c46ab4d358d02) (w 0x209631a88249aaf 0x203a386c6350e19 0x68454443ff87fe 0x2a260d18b82901f)) (q (w 0x1e12429c0f710a5 0x66c61a47858b2a 0x43c00481109707 0x4462ca8b24821f) (w 0x1fc2386c67f0e19 0x22c2592c86100fe 0x2ad261ac86100ee 0x15545314ab581a2))) (q (q (w 0x6dc0758baa94c7 0x2eae2778d3281d7 0xb9a5ccc0171731 0x8d2699c2cb0d62) (w 0x16541468297186e 0x1a82146c11103fa 0xc2401286c50196 0x249449982eb0ace)) (q (w 0xb2c37686eb13ae 0x7342aa830110fe 0x32e0db81fd0b2a 0xe8c31584750c19) (w 0x8c20685b50d42 0x1e2c2b38565104e 0x8dc11a80451a66 0x1a7c39d879d0196)))) (q (q (q (w 0x2294180887f0dfe 0x15540fe85950b06 0x167c0e682cb051a 0x1832065c1b70222) (w 0x1832146c63308f6 0x1cd431683a31142 0x6dc2068749179a 0x1a54239889c8747)) (q (w 0xe8c319828d0c1a 0x159420682710196 0x21fc699878b0ace 0x4442cf88a50602) (w 0x160c11b8045046a 0x6dc2aa81fd0b2a 0x7fc03482368197 0x7fe0db83a48223))) (q (q (w 0x3322146c683147d 0x277417643a38d12 0x5d2239c491074b 0x272a019c033035a) (w 0x186a23dc63709c6 0x24c46a845b582b6 0x45c257460d9266 0x33942b3463388f2)) (q (w 0x251448e46eb85d6 0x2aaa39dc13b0e6b 0x1602413c6050c16 0xd2c32f489d94be) (w 0x45c25648a58b7e 0x297e0848c5e928b 0xc225e6c1ff0919 0x123261bc11f05a6)))))) (q (q (q (q (q (w 0x2b1e49c8989158e 0x186a0eac26d03a9 0x178433e466b8cd6 0x1184276854c98bf) (w 0x113c28e854c99cb 0x352616a8d489a67 0xe02061c1a30185 0xd8c1658c5b98b6)) (q (w 0x17403084ba9aa3 0x14c02b84ba9adf 0x2ace1e68ab29af3 0x62a6a5c3af1a95) (w 0x1d0c1e24d7f835e 0x142c28689be8e87 0xb344954d81836e 0x118c22b800c9257))) (q (q (w 0x360e3418bd288af 0x2cd255fc1b7157d 0x6dc3db4b35836e 0x7e60db81f88f6f) (w 0x1234ac1b70d29 0x6dc34c4005836e 0x22860db88a08d33 0x1d7a1bdc1b706f5)) (q (w 0x6dc350475f836e 0x1bfe0db86fe8d43 0x2b5a380c1b70e01 0x6dc34f4ad7836e) (w 0x1aae0db86aa8d3f 0x2f7a12bc1b704ad 0x6dc0914bdf836e 0x26fe0db89be8247)))) (q (q (q (w 0x3ea615c1b71855 0x6dc45c40fb836e 0x25de0db89769173 0x35820dbc1b705e1) (w 0xebc1f342f18d16 0x1a8437482089b0b 0x1d3c15989be8413 0x361e07a8a8a8dd3)) (q (w 0x2fec1e683110b25 0x233c0e688569b13 0x36266c486229b17 0x17e26c6c5e50bf1) (w 0x1ad26c7c28504f2 0x2e2235ac0710d2a 0x4c3d24d918a0e 0x364e4718017001a))) (q (q (w 0x36562de845d0be9 0x30aa6cbc37b07e1 0x36661c1838906ba 0x27ac18486090b01) (w 0x12da6cec71f1b37 0x5d26cfc4850252 0xbaa0bdc17302f6 0xbc1254da1839a)) (q (w 0x184c32b4da3849e 0x3d407688049b4b 0x2b3e0df8ace9b4f 0xd420f3c1e70ae9) (w 0xdaa6d4c25904c6 0xc7c566425784ae 0x1414280874886d7 0xc5c1058a789b57))))) (q (q (q (q (w 0x26253cc3230636 0xb41f140998512 0xb2c08e83069b5b 0x1d2439c83c49b5f) (w 0x33f61ea8cfc9b63 0xc5a530c1fd14c1 0x12c2647c315191e 0xdec3a14db3823a)) (q (w 0xc741dd8b0c8e87 0x36d66418d92961b 0x35762b88d5d0add 0x36de2d485a504be) (w 0x17d26dcc4f90cb9 0x320c471869108da 0x240c2d485a50b4e 0x36ee132825f058e))) (q (q (w 0x36f601c80d3072d 0x141c0d3811d0ea5 0x141c65b84b08ea7 0x238c64189029b7f) (w 0x2a7a6e0c5a90b4e 0x169c481858f0482 0x9066e08dbb0b52 0x1fba4f7c9ef096d)) (q (w 0xfaa3f7c1a3058a 0x310c4814dbb8be6 0x370e34888e29b83 0x21dc3f782cb1b0d) (w 0x14e23f7c623064a 0x13fc4718dc5834e 0x235423e869d133e 0x1cc4089811d1322)))) (q (q (q (w 0xaac43b83811aa2 0x23144b3888f06c6 0x2d1444783630fde 0x1fbe4818dc11216) (w 0x223a61fc827187d 0x626e0c363168a 0x187434888e30ea6 0x217c18082ab064e)) (q (w 0xf3c3524dc78c46 0x1d4c46a84850732 0x187430d869111c6 0x36dc311803b05de) (w 0x16ac6e3856f0ae2 0xaac2d485a5107e 0x1d4e132825f058e 0x8d416682cf03f1))) (q (q (w 0x275c37782e717f2 0x2a6c395872d0b62 0x18a42ca81cd0712 0x238c48388ef034e) (w 0x166c348868b1b6e 0x90447c82ab1156 0xc8430e887710be 0x1fbc3118753111e)) (q (w 0x90623585f4846b 0x240a2cdc12f0975 0x1a141204235846a 0xb1c11a890b1206) (w 0x9942d3825f0fde 0x69c1c342358b4a 0x97e1bb8ae08483 0x88410f80611941))))))) (q (q (q (q (q (q (w 0x9960308d02843f 0xb1e2d485a50ae1 0x17da3a9c9ff1b5d 0x1fbe2d285a7046a) (w 0x32dc4a687e10cd1 0x20fe283811d06c6 0x1fba455c68b0fdd 0x15f452048e38d0a)) (q (w 0x141c65b8dbf129a 0x27fe08e8363107e 0xc94447885f0032 0x241c31486230642) (w 0x169c64188f91156 0x2906471890b0b52 0x18a4681c5071499 0x242c6e4c1a71b8f))) (q (q (w 0x372e455890711c6 0x14ea6e6c9c5111d 0x13fc17387111322 0x4bc42f869d039a) (w 0x186c1648dcd0646 0x23146e588d508fa 0x156c52088771562 0x69c48386230b56)) (q (w 0x17e4223890b0b52 0x169c11a88e31156 0x31f457f42358b4a 0x7f446a848517e6) (w 0x223c42f861b13fe 0x16ac190832505de 0x22ac48386290c46 0x242c2d38c8311f2)))) (q (q (q (w 0x16942d4856f11c6 0x14ee11a88ef058e 0x223c6e082cb0d2d 0x14ec43b8db70646) (w 0x8d447782c7038a 0x238c4858623034e 0x14d211ac7ef1b86 0x11c424642c78a0e)) (q (w 0x169658b86a08a77 0xd644a5894d0fc1 0xb9a2d3c363023a 0x141c6d945a9839a) (w 0x1a5e16682e68b57 0x2652182c2d10609 0x1a7c3ce47e189d2 0x724158823a8f3b))) (q (q (w 0xb7409287628393 0xe842b347638902 0x33c0914567839e 0x2b5c0fd875e8fdf) (w 0x45c08d837a83f7 0x21de316864690bf 0xe0a447c31f122d 0x4744b548ab834e)) (q (w 0x1140218b2e918b 0x30c03848d5823a 0xd941af86fe80e3 0xaa6154819091c7) (w 0x2872477c471158d 0x18042c048f9820a 0x241e090875e8c03 0xa4e14982970b01))))) (q (q (q (q (w 0xf8a14bc2dd0e15 0x16c0c5470b888e 0x8d611a890280b7 0x240e034811b0279) (w 0x882485c5211b05 0xddc0c880590542 0x27d24a5c1ad1a8a 0xe7c24649f58d1e)) (q (w 0x1ffc6a28816943b 0x252e290894a9483 0x143425584311019 0xe8e29083a295ff) (w 0x14841bb86890cf5 0x13c11b4b2f8ba6 0x2eae3478baa98fb 0x8e20ffc38d03fd))) (q (q (w 0xbb20eac23703aa 0x7441764d83839a 0x17841bc8a909b67 0x37063448d189b6f) (w 0x17fa6e1c46707c1 0x18d46374dcb8b6e 0x373e30b831c9b9b 0x16425adc23516b5)) (q (w 0x71c1764dd18436 0x374e2db8574838f 0x8826eac6050c89 0x11463e4dd780b2) (w 0x12c020823698fb 0xc5211bcc7d095e 0x16ca63ec1c1037e 0x155c6134dd9881a)))) (q (q (q (w 0x3776307856e9bb7 0xf12146c5e10519 0x8d413445e183fa 0x27e11a809e84d3) (w 0x29a23d7c2350f5d 0x8d41a34a69846a 0x2b7611a8adc868f 0x25e2549c2351525)) (q (w 0x8d44ea4979846a 0xdbe11a836e93ab 0x2dd2523c235148d 0x8d40064b75846a) (w 0x4e11a8012801b 0x208a00bc235002d 0x8d45be4823846a 0x2e3611a8b8c96fb))) (q (q (w 0x2f6a41dc2351075 0x8d460d4bdb846a 0x35a611a8d689837 0x359267dc23519f5) (w 0x8d46ac4d65846a 0x34c611a8d309ab3 0x1d026aac2351aa9 0x8d422b4741846a)) (q (w 0x2e6611a8b9888af 0x2b3a53cc23514f1 0xb443d54235846a 0x343d447ab8c5a) (w 0x377e095831a959f 0x1dd26f0c3610dfd 0x19726f1c00d002e 0x5c3a64de58b7e)))))) (q (q (q (q (q (w 0x2d362ed8b4c9bcf 0x2b3e00b8013159d 0x76c6f4c5bb0ae1 0x37b62d6864c9bd7) (w 0x37be00680170e89 0x32fa6f8c83716e9 0x15542b24cbf86f2 0x37d61bc82689be7)) (q (w 0x81a6fbc0f510cd 0x22c01e42078d8a 0x37ee30282e69bf3 0x379e00680131bcd) (w 0x19226fec0f510e1 0x176c5234dfb9bf6 0x1f4e0d187d29bff 0x38060e081bd05f5))) (q (q (w 0x1532701c3790cf5 0xde462f4e05835a 0x381e033813e98bf 0x382615d82c104d1) (w 0x9a2705c1df06d5 0x1c2a706c37306da 0x1c2e0a0853d00ca 0x19642ff829d148d)) (q (w 0x383e2de845d1b2a 0x291c70485db0bf5 0x195c32c8415068a 0x152a2fdc6350b7a) (w 0x7441734e118a42 0x174c16085f69c27 0x37be0098dee9c2b 0x14e26f1c0131bc5)))) (q (q (q (w 0x38662838e17826a 0x279270dc2111bbd 0x38761a58a471c1a 0x387e092812b0f49) (w 0x388607480f306f5 0x1532711c27505cd 0x9a2712c68f08aa 0x3772713ce0d1572)) (q (w 0x36526eecc6f0b6e 0x38a61a38845053a 0x38ae09581251161 0x19e2716c0ef1025) (w 0x3bc40b4e2f8d0a 0x264470c891c9c63 0x6d465d4e1994e2 0x18a455541b588e2))) (q (q (w 0xe7c042899c9557 0x38ce3488d609977 0x21e2681c1a71a05 0x2aaa71ac323063e) (w 0x175c2c74e379c5a 0x38ee26e87c89c73 0x1a246e08ce507fe 0x9a454b86c69b83)) (q (w 0x2c0e58189428d8f 0x329a71ec4710926 0x66458c47698ed2 0x12440cc8b029c7f) (w 0x2d061dd8b409607 0x2baa720c2af0709 0x1f22575c6370a3e 0x2bac68c4e438a3e))))) (q (q (q (q (w 0x24341a689f50d1e 0x147c71249f5835a 0x204c7168e3e95d7 0x27d627789f49c4b) (w 0x149c3e44e3f9c4a 0x141c65b891c9c8b 0x1c5c4c489549c8f 0x2ece0398bb29c93)) (q (w 0x9a2725c68f18dd 0x2b7436345c58b8a 0x39363af8daa8d8f 0xc1a027c04f0e85) (w 0x66471e4e4f8e2e 0x19409e4e3d81de 0xb446128c0a9ca3 0xd9448d4c0b8c62))) (q (q (w 0x394e2f68592984b 0x4fa5d9c2bf1765 0xef44a74e5591aa 0x396608e8e469caf) (w 0x16a72dc0e31555 0x1f0c322405b80be 0x2bce579813e9cbb 0x2c0272fc6911949)) (q (w 0x310c43e4e6180ca 0x3996346861c9cc7 0x152a570c63515c1 0x300c5ba454b89de) (w 0x399e67183469807 0x243447284711c7d 0x13b471d4e3f823a 0x16e41d485749c77)))) (q (q (q (w 0x144c28e87c89cd3 0x39162978e449cd7 0x38e2736c3711c11 0x2b3a11ac269046a) (w 0xf5a737c4db09d6 0x39c61f383eb086a 0x15d2739c5c90b25 0x22c273ac1e10762)) (q (w 0x25341744e778296 0x1c444f48954929b 0x29e67068a789cf3 0x13a675c1f319d5) (w 0x12bc48e8309085e 0x2a745ae404f88e2 0x6d607c81b4953b 0x277654189dd19a9))) (q (q (w 0x12a42c14b5d8596 0x494095874c8953 0x16ce3ce85b29cf7 0x1eea3cec3711571) (w 0xc723ddca1312b2 0x11742ff495986e6 0x11c428384d29573 0xf041de8d969cfb)) (q (w 0x39ce1dd8e729cff 0x2392740c9890921 0x2a144aa4e838d1e 0x136c27587c8950b) (w 0x174c6ca8e449d0b 0x3782743c635199e 0x183c6804de186ba 0x27744094e899c96)))))))))) (q (q (q (q (q (q (w 0x38a44ec49dd89de 0x2bac68c85150f92 0x38a60d684ef1086 0x24ac4718e410e01) (w 0x1b444eb87311b66 0x39060cc80f50d96 0x4ec0a0806b10bd 0x32ec1f887211c82)) (q (w 0x14340cc80f508e2 0x325c6bf4cbb8a16 0x44c3b080a30dc6 0x13ac71284910f92) (w 0x1fc40d78cc909b6 0x22bc23884ff1976 0x325e409819901ea 0x179470682130639))) (q (q (w 0x36946d48d9513f6 0x1f2423085bd0cbe 0x210c68c8aeb0a2a 0x27ec7064aeb9216) (w 0x1b8c0ae8143031a 0x1f243b0851f08aa 0x2bac26d84eb0922 0x2bae409884308e2)) (q (w 0x58405788e306fd 0x1ac437181411b66 0x1d8435087330da6 0x66407a849110a6) (w 0x46c57581af0fe2 0x325c39d8113022e 0xb6c71c826886ff 0x214e706831d0c2e)))) (q (q (q (w 0x18dc22a84611731 0x392c74488031bba 0x141c5e9890e9007 0x68c58c4aeb89fe) (w 0x11c427f8cc90fe2 0x325e47281ad023a 0x24743b686b11259 0x2ba46a74cbb823a)) (q (w 0x3326165819919aa 0x11c447289dd192d 0x204c65d82cb01ea 0x275c49649dd9992) (w 0x196a64bccb30d96 0x13fc2a54d19868e 0x152e66488171976 0x325e08e80f5192d))) (q (q (w 0x152e64b854b11d1 0x320a65dc1bd1a01 0x110c19c49499292 0x1c4a2f1c5e30882) (w 0x332631a86770882 0x35d255dc1a51575 0x18243ae4d4f834a 0x247e0a5891e8ebb)) (q (w 0xfc26bfc5c91905 0x2941344d958a16 0x369626387c8814b 0x36a61d881e90ae5) (w 0x34826eec05d0b21 0x32a712c3b103c2 0x249437887930ace 0x7342aa87170e36))))) (q (q (q (q (w 0x119c6e545678596 0x372e57482ec8f27 0x296a70ac5bf1c29 0xf246c94a5b8752) (w 0x134e0d384d29c83 0x3d4725c4710a0e 0x174c2ea8c3c9d17 0x3a3e2df82689d1b)) (q (w 0x183c31c8c2d0cbe 0xdc41344e918cb6 0x3a5630e88f09d27 0x73407a8e7905d9) (w 0x16fc13d85f69cf3 0x3a6615e8a7a9d2f 0x3a5430e8e7910f1 0x21e473c88f09d2b))) (q (q (w 0x332a73cce950d16 0xa642fb4ccb8baa 0x134e07a84d29d2b 0x383418e82a3150d) (w 0x159c5304a8784d2 0x29822b3c3630b2a 0xb2c1b18cd51306 0xd3c2ed8d649307)) (q (w 0x16546f94a61868e 0x17762ee85f49be7 0x2bf274ac2a31d29 0x2cf47374e9b935a) (w 0x369433c4e6f936e 0x16f46b2836f0bb2 0x210c4d2865b0b7e 0x2f4a6d2c6810c6a)))) (q (q (q (w 0x9e42ff4e9d9c8a 0x3a860cc88089d3f 0x12fc167840b1cfd 0x32f44ce896d091e) (w 0x15d4734839d09f2 0x7140e588fb0342 0x29842398e871026 0x11c42458dcd134a)) (q (w 0x210c45789010b6e 0x15c2239caeb0a66 0x183c55b8d5d1d3e 0x16dc32f865909c6) (w 0x38341968314891f 0xd1c6ae8e950c2e 0x6d4409848f069e 0x210c2db8473121e))) (q (q (w 0x9e42b841b590f2 0xcb464742799aba 0x13bc13d83510666 0x185c2ab8c6f168e) (w 0x17d414e82790c1e 0x16dc472879308ce 0x9e407a81b484f3 0x6d673c8b2710f2)) (q (w 0x138c55b85dd0f91 0x35743078c6f09ee 0x16dc247834f068e 0x2d7440942799086) (w 0x11c40da889104f2 0x6d659388791cf2 0x9e631b84e30cb9 0x1a3c47284d310f1)))))) (w 0x1a04487850708e2 0x1a8c68f11ca 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1026920227353051177),(20,31132127499066211769253910),(21,7674638256168252850309),(25,564568668108900889777277214868),(26,13758505093),(39,465557787601701690339386409654765251346436),(45,999908529421893767),(56,96723805652725226688004100),(76,1067465272343003277),(79,4422080338314117699579800034803847),(82,837764099563708551),(86,959382182505652371),(92,886461786031288140784453672992),(96,1153061708313116883),(97,21475205137),(101,59488956659663841706005026728650768388),(103,186922681163795),(110,1121523314164293729),(117,1823994134915096582),(125,207993875794555024665588318212),(135,116560313417877),(136,10920940922624901677063),(145,25994340335139282386731012),(168,8080475631340185878675),(173,15436906723),(189,8228238752157111845004),(218,77380587318577861956902953),(219,6247244621162274576897000062631940),(220,140204444541154),(221,1400689311288770615),(227,1387137825308483604),(228,10920940921525658525704),(234,6004316231099598000573751083728900),(241,828761848849604741),(243,1062975419295572101),(245,810742502202318980),(246,1026915284316102788),(247,1026919682362613892),(248,1026919682631049348),(252,2150190453584585897409895756611588),(253,17613609726801645310645872814238875652),(255,3689691126247949647876),(259,7261830578286269596025549368918039),(260,252559716987521837668862312452),(270,819750800968704134),(271,8486470664935945076903),(272,1035923583082487942),(273,1035927981531652230),(277,193520556695584),(282,8523413677835724071074),(283,846840451219166216171825692679),(288,175928370511920),(299,38085074311363111413989420),(303,1153061709118447799),(306,118211594215559),(308,102266259734690),(316,1139540462795194525),(321,131401304367238),(326,9408979015306290380975),(329,13208337187768711503919),(331,7748456756011550802067),(335,828762948898250902),(338,67102983767830900373586054),(340,67102983902946036691419280),(355,1585336894333050960),(368,837771247731761301),(370,16020111946448388237721612),(376,139104932520105),(386,1396149973305188390),(408,1117010918779699332),(412,76774980719648480066453646),(414,124258908332187),(415,311992929939422362203222278210),(419,1139514621251829917),(424,9482766000943956418645),(425,138551150149807),(426,138551150149788),(428,1720444885033271351),(437,846777347407683748),(439,1148522920622260386),(445,1842008532686258180),(447,7068240969459468416276610329884530444103347590030536294062733056127770644),(453,80273342496835),(457,13134550210372281212969),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(465,1148541614802862225),(466,187470289600532),(476,1026937276964839556),(479,108202698242201285713911815),(481,1468220762757849127),(482,1468229558850871302),(491,1035945575865442438),(502,9150584977888808198276),(504,15053020595190753755202),(506,923326993851793540),(508,9371900821290569097248),(509,932334193106534532),(511,1148556458747240655),(512,986377388634980484),(513,119860593524899),(532,7748752081750438496603893685411872),(537,886471457437845056170932953120),(555,1013429776952729733),(573,1153060607526084765),(580,981902380739747986),(596,886396504000112941366606348311),(610,15237560095721782919194),(647,1148548762098712766),(669,186922815889476),(675,9445881507354093740240),(677,633902076238280232385487757365),(684,13960265861),(689,13134568226422474448964),(691,38387195256953955764576297),(693,194069507112980),(708,846777897163571333),(709,131404995559591),(717,122060220711095),(722,1002816059063748984961822244868),(723,572025878461734967),(724,1387164214124494889),(725,12618144956902162350135),(729,32947139744644019507281964),(730,1126026365982359730),(738,9335119980315284979874),(739,1135037413527748780),(743,1837529677708247086),(744,1648386740299874350),(750,1153051260939264175),(752,98530332310453589293457414),(753,76775608129641511350698134),(754,1144045712428351662),(765,77380661434337276867190946),(768,13208422760010325221414),(774,15237433991081509568534),(784,16980582584),(791,572010485097414688),(793,188022327394323),(800,1144052860663316666),(805,562996686222671901),(819,572024229194088480),(821,9482775003198496850098),(822,1157563659545469103),(823,1157563659545428159),(842,1751936540138848260),(843,169328750534692),(844,1769950938648330244),(845,154484940881940),(846,122060220833942),(847,1751958533056086060),(848,1823994134176776196),(849,7748447747163028619411),(850,13288743047),(851,9371909852130196578344),(852,235303877386260),(853,1769972931565568044),(854,140203706269883),(855,3449113),(856,3547445),(857,1126024165952250003),(858,19948751844240868136501252),(862,3318029),(863,3350797),(864,3481873),(865,4685968442362444513312),(866,13208337187768711176199),(867,9408654724793481052317),(870,229256563433492),(872,3514649),(873,3547417),(874,3219739),(876,3318043),(877,3350811),(878,2892061),(880,1860056471401062422),(881,3547421),(884,2150158271677774314969489413120046),(885,257522057164172478927826354196),(887,3449129),(888,3481897),(890,3547433),(891,15385134030717125541914),(892,14352044320389790793794),(893,194072191344660),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(901,871594419770074149619782385684),(902,1148557009912176828),(905,1153061709319749822),(906,238718270188994580),(908,3137847),(911,3547447),(912,14942340130748496445506),(913,1400686560898859058),(914,118211594346631),(915,80273342496875),(921,3547457),(922,1265563178176782358),(923,563009333559427104),(924,3252551),(925,3468379745756368781332),(927,3318087),(928,76473265944715673285705885),(929,30830486412040401280090116),(930,756685010740740136),(931,1026900988382969956),(932,14610298737421724516418),(933,954843394345042004),(934,1134987379439861884),(935,32039854998555396720312336),(937,391847256133115936),(940,229256563695636),(941,2629913),(942,257522056684620191652565516308),(943,1787965337157812228),(945,117110270566547),(947,3449175),(948,257522661627167870579594682406),(949,53331683049504),(951,1143994578694602878),(952,175924612169745),(953,963850593599782998),(954,819735405523927094),(957,1400667318371532822),(958,76169374120719644240347284),(959,1035908187637710950),(961,2941285),(962,31133566403654604560826376),(963,3449189),(964,3481957),(966,828762948696006679),(968,3449191),(969,1153060608197533872),(971,2941237),(974,9408839379524223475862),(975,4021840609817492029444),(978,1008886589873487968),(980,810728206269186100),(981,15237573608719084118071),(982,657604719426961424),(983,8523251547150365327510),(984,9335065928322052685958),(985,15369781453),(986,140202431144134),(987,6247244621162274576897001472032774),(989,572025878663061559),(990,125909182619784),(995,671089677100646408),(996,136354073264332),(1001,85771570913308),(1002,1026937277233332422),(1003,125909181988997),(1007,923346788416626824),(1008,8302003224201131196573),(1012,229253879316548),(1013,1144052860663341242),(1015,841825221755424061253048385540),(1019,122060220588167),(1024,8523395679379461947524),(1025,633901773121827542677144805532),(1029,4686022494356415168544),(1030,1720444885033402462),(1031,563017030140674077),(1032,1153061709319676109),(1037,13154000967),(1039,1130525566690705558),(1041,1148541615004549255),(1042,9408969982265559056532),(1043,68725181407252),(1044,1139548711078707404),(1045,824258248953725061),(1047,77077802650529023699435670),(1049,936844940499099788),(1050,1153045214564942031),(1051,140754603163823),(1052,1040432681274720431),(1053,64382089111547529435299997),(1055,572017632325853239),(1056,20737679485),(1058,1153060607928934576),(1060,1013406683718885509),(1065,8523220015354763034774),(1071,1842020080779714564),(1077,1148544913740587177),(1083,208915598770235),(1087,1491011),(1088,13959757895),(1095,855784546662424726),(1100,8412562077158187901096),(1102,886458763938104537795170590758),(1104,262468981064678267941168398340),(1106,1153060607593193645),(1107,8523188488507969568903),(1108,127008492937429),(1109,21475631166),(1110,1139547059999326365),(1112,136349240836228),(1114,69827377766455),(1116,1787965339640979460),(1119,1878069770868924493),(1122,423386199433338900),(1130,12618969110134265028615),(1137,1819524075560099884),(1143,15385147574503235821645),(1148,1031445275242373253),(1153,1261055727171174407),(1155,119989097627488584571437060),(1157,140204712927415),(1161,436900843049107464),(1162,154487894032416),(1163,855785096552554646),(1164,6936804533563372576901),(1165,1720444885033271358),(1166,1540282755446382614),(1167,6383316631413488517267),(1168,1261054627055542277),(1169,1720444882952806462),(1170,3416421),(1171,1265563178176659478),(1172,3468379737510031573000),(1173,169330495414325),(1174,169330495381557),(1175,1148536116574019782),(1176,3383639),(1177,3383607),(1178,1396172513025081391),(1179,2287643992258695577620),(1180,3416445),(1181,62870636653085369849487496),(1182,37783433323428041827393568),(1183,170977615298580),(1184,130857387319462),(1185,1261055728110796820),(1186,1540282755446358035),(1187,1265563178176757782),(1188,945861454169715186085831385182),(1189,631418941572030871145016434838),(1190,103374521194786396806758420),(1191,29319919505397767626555414),(1192,138003474981012),(1193,11437445226701466550279),(1194,186922815889428),(1195,3383679),(1196,824256600089084054),(1197,6936791011218812985484),(1198,123709488226454),(1199,117112082432133),(1200,117112082702469),(1201,169328347856925),(1202,2287643989510319243286),(1203,16711590057),(1204,13208364209916567396422),(1205,423386199433068564),(1207,2531613),(1208,25568870432),(1209,140754199961781),(1210,3579091736498884837398),(1211,421967749342159459622661963987299036446724),(1212,9445881510652762488994),(1213,17114833145),(1214,3449141),(1215,140202162667670),(1216,7932847631706153353351),(1217,38387195184879868917915677),(1218,1148519072331514006),(1219,1148519072331612310),(1220,3416405),(1221,1765480330611507246),(1222,139103590695125),(1223,3579091736498885148704),(1224,3514721),(1225,53332622688288),(1226,1013430876867526816),(1227,169878707634208),(1228,127008023134358),(1229,3449173),(1230,25692699239101327122530316),(1231,123709488251030),(1232,115465033918161135642271766),(1233,123709354033357),(1234,1153061709319864508),(1235,14899929223),(1236,17114521735),(1237,1148554258851471495),(1238,3137857),(1239,1121523314164293758),(1240,4685720720192743718944),(1241,120960574922900),(1242,1860020734655873062),(1243,140752589652128),(1244,1387155418165714980),(1245,1139536614907412668),(1246,3514653),(1247,262470492037476332793191841836),(1248,846777897163399315),(1249,959370087072440467),(1250,69827377422368),(1251,968383332164452484),(1252,21542969466),(1253,9445872513898734067869),(1254,1878069767647412269),(1255,1139527817807241364),(1256,3121509),(1257,13758939272),(1258,105015844151461),(1259,3416373),(1260,1153060606586618013),(1261,114362363977861),(1262,633901773822222780002277449781),(1263,25692699239112873404039188),(1264,14430126215),(1265,9334881264245931221140),(1266,7010591510958125162646),(1267,20737032224),(1268,3514709),(1269,3383655),(1270,1153060608801546448),(1271,8191322743814277611670),(1272,9445872500154973159629),(1273,193520556818461),(1274,9335169517711827116156),(1275,1144045712428294318),(1276,9224371956933029240979),(1277,1153060606787821737),(1278,115465033918152339079282710),(1279,4686022490508124414007),(1280,1860016886029533206),(1281,3121461),(1282,563017027187785757),(1283,20737663098),(1284,563017027187671060),(1285,26390426730516),(1286,96723548317138181417263136),(1287,21475229725),(1288,999901933895573646),(1289,25502408829),(1290,7674624745369370738828),(1291,1017935026519163058),(1292,117111746961556),(1293,169330361147412),(1294,1531279404348096589),(1295,210564866326636),(1296,572025875844186150),(1297,1396185707164614694),(1298,186923755413509),(1299,14093884498193632993367),(1300,69827377479712),(1301,130855843242033),(1302,2629929),(1303,77682818980671849376399508),(1304,125909249728676),(1305,1017933926403367090),(1306,1261037034869424133),(1307,13758922888),(1308,14295867528),(1309,274854729019115366590001463342),(1310,1724930340168548422),(1311,1153061709319880926),(1312,53803323994527483543601180),(1313,819740899793092629),(1314,8449437548707872874653),(1315,1139514621721690274),(1316,1270064574820999191),(1317,27985420410),(1318,563017030140936224),(1319,563017030140821536),(1320,169328482099236),(1321,262473514794756239832709087236),(1322,828762948898160788),(1323,12618144956902162448454),(1324,139102919516317),(1325,139103590695117),(1326,1441221703438303264),(1327,7859209291242790887558),(1328,77380661434328480908329117),(1329,107598235332395619655786537),(1330,4686022487209387999264),(1331,127008023117960),(1332,6789226077373598974100),(1333,391859898973077524),(1334,1126024165750956215),(1335,186922815889437),(1336,3514711),(1337,9445872477612233072813),(1338,114362363814021),(1339,1860038328989663302),(1340,9187302802008508219542),(1341,7674638264415596716168),(1342,4686035998007800537158),(1343,1396185707164639270),(1344,1139534965237235890),(1345,1531270608053510173),(1346,3579091736499086163988),(1347,633888171119747713485277249686),(1348,34087612088337),(1349,279252317310812180),(1350,9445804942310728138925),(1351,140753461969069),(1352,1153061709319880894),(1353,9445868003702574022860),(1354,833265998501306502),(1355,1148555905367113890),(1356,176480005865580),(1357,563017030878756896),(1358,314473646274736963223181312038),(1359,16711950520),(1360,26297162157928486757777430),(1361,127008962560166),(1362,196271215165548),(1363,14698602646),(1364,98966516178965),(1365,572025877857714196),(1366,69219341839917903522734100),(1367,1711554783766814740),(1368,8389304373),(1369,127008694296791),(1370,118210788761747),(1371,16644784337),(1372,140753327726768),(1373,1261061224729329681),(1374,1017933926738911410),(1375,945824577910286286126261583916),(1376,118210789040275),(1377,1117010917370028164),(1378,21476401184),(1379,15385147574503101579341),(1380,130857722839121),(1381,1261025489796005893),(1382,846777897297813668),(1383,981897982156111924),(1384,27985436797),(1385,1121496924677243028),(1386,810740300292726824),(1387,1783483730447679532),(1388,4612235516961259929620),(1389,186923084324932),(1390,851279847053607069),(1391,21542969452),(1392,1153061709319774398),(1393,229256563695684),(1394,141303955308668),(1395,1148538865957093533),(1396,2531609),(1397,77380587624830883626475607),(1398,10957834409676634619940),(1399,828761849185280148),(1400,1121499673590669476),(1401,279249567323701256),(1402,9334908288592877338781),(1403,154487893917728),(1404,1121500773102297238),(1405,1531332180906229780),(1406,1720444882952634419),(1407,115465033918169381509677135),(1408,2287643984012358369288),(1409,3210116319877456437268),(1410,1265558230038773780),(1411,53332622573600),(1412,31433842382079912250097672),(1413,14508622639546173476732936),(1414,846811137941312940441556729943),(1415,13154525320),(1416,1148555359906676919),(1417,257522661627167870579594543126),(1418,25502392371),(1419,1261038134985228295),(1420,382851050450894868),(1421,1148554806459539606),(1422,1148555359906652350),(1423,140203706245310),(1424,1955580071587937943560),(1425,1396146124611698710),(1426,136348636086288),(1427,2072825),(1428,16711606453),(1429,74960337620641672521244806),(1430,226505905651744),(1431,140203236532407),(1432,1031448573777313925),(1433,1540278906014556182),(1434,314470321470415540720478142508),(1435,26390426730504),(1436,1071983720276615343),(1437,1153045214430601376),(1438,140752589545632),(1439,9187550532427432124542),(1440,114358336675909),(1441,846777897163235461),(1442,16711606441),(1443,1153060609606852796),(1444,127008760733831),(1445,1153061708313157822),(1446,1153061707440324783),(1447,1148541614467629206),(1448,8191210148874247389329),(1449,936845490254913671),(1450,8449437547608159715461),(1451,1076461478293684399),(1452,1153060608197230779),(1453,626473526762809314453939830934),(1455,127007552766087),(1456,8301827554674377588872),(1457,66497856797758229383905413),(1458,1071978770998018193),(1459,176473763905544),(1460,6494006103054195196039),(1461,116558702747783),(1462,1121500773102297223),(1463,130857387729094),(1464,1720444885033402430),(1465,9445881505702812680354),(1466,9445881505701738938530),(1467,34087008124948),(1468,4686035998008270110752),(1469,118209647976595),(1470,1148557008100040866),(1471,127006881996969),(1472,210562987048992),(1473,4685909895568832315421),(1474,1585336894333083680),(1475,170428463505427),(1476,38386973864499874327953428),(1477,9408956492909435797708),(1478,77380587633839737786450082),(1479,154487088627780),(1480,1153060607593251003),(1481,1022435323047624836),(1482,990910129817165981),(1483,572025878663118880),(1484,981897982156251301),(1485,1148554809681100897),(1486,1139527817807437981),(1487,9445872513899875115196),(1488,140202162667727),(1489,139102516822221),(1490,136354408882380),(1491,1117010919182401686),(1492,1139547059596730551),(1493,1139536614907093149),(1494,122060220809239),(1495,1121527164602957950),(1496,7674638256169058181253),(1497,6383334645811997974663),(1498,138004683088070),(1499,25503432811),(1500,25502392427),(1501,7707627648060377677519267037806658),(1502,118211393142934),(1503,25502392379),(1504,9445881514501657575622),(1505,136353871487108),(1506,1720444884831576111),(1507,1148554810150936802),(1508,9150431836806961201300),(1509,118211594469559),(1510,6896266878942124295345860362944516),(1511,2941239),(1512,140204713033950),(1513,1153061709319749815),(1514,1603340298196131876),(1515,1396146124343336982),(1516,11843278096073809510408),(1517,557137400726875964603970633879),(1518,1261054627659644933),(1519,841831266974903526344485814276),(1520,127008761372838),(1521,184724061036560),(1522,77380587498732848476881044),(1523,210015244607582),(1524,130857387729111),(1525,140203236540631),(1526,140204712976574),(1527,1711436586065633325),(1528,175930383753248),(1529,108312969494662),(1530,1711543788650209312),(1531,1148555359436914878),(1532,10920940921525859852293),(1533,127008023158934),(1534,140204712886460),(1535,169876694155284),(1536,31433842382078812738453512),(1537,1153061707238965410),(1538,68916594074378699415814276),(1539,968378385771675814),(1540,2988723844902211919876),(1541,38387453497858540018556983),(1542,76170591758968490734878868),(1543,1153061709319774415),(1544,563017030878871584),(1545,370271745889421828350556932640439307141124),(1546,122408425186410819356295234),(1547,932341890627543180),(1548,119688342092277903713206338),(1549,8043748802220791185540),(1550,14021056788617746849869),(1551,269902968788186869195566759980),(1552,1144052860663316671),(1553,959375034069352613),(1554,1720444885033271343),(1555,140203236540582),(1556,15503843494),(1557,1819512527466668073),(1558,127008761110703),(1559,140204712566957),(1560,981902380337037398),(1561,9150521906049991196817),(1562,1116972981131706408),(1563,1396163716931960851),(1564,31434358922440823179313160),(1565,28992069757),(1566,1144034165945630846),(1567,103065538357658600845492244),(1568,120960709206164),(1569,2089209),(1570,1139547608681193629),(1571,1148536114828992693),(1572,1148557009912430780),(1573,1585320400316006417),(1574,103366442524835),(1575,1130504673687797908),(1576,8523395679381877997718),(1577,8523413684433464918150),(1578,1035950524204638342),(1579,4624854909797813294788254985568404),(1580,7674633752568625479820),(1581,279253416822571030),(1582,562984041973022742),(1583,1148555359436914863),(1584,118211795656837),(1585,114362967720069),(1586,127008022913171),(1587,208915598770267),(1588,68726724886560),(1589,1139548160517742812),(1590,14430126287),(1591,1153060609606852828),(1592,125907840303268),(1593,1540298698834763798),(1594,114362498031751),(1595,118211459817607),(1596,25703735421),(1597,17114800312),(1598,104465954168995),(1599,4612122919274128080918),(1600,125909249466541),(1601,1121527164602957921),(1602,129757876101284),(1603,129757876101316),(1604,6457112614906776092808),(1605,118211795796118),(1606,7859128219301800099880),(1607,69520245219352135872135336),(1608,1121527164602982497),(1609,127008023118020),(1610,120960709206212),(1611,436896998315450421),(1612,125908847075538),(1613,1035925232349929606),(1614,140753327890608),(1615,8449437547608159789189),(1616,968391031162069127),(1617,436899197472735254),(1618,140752589668512),(1619,1540278906820018231),(1620,1126026915805282482),(1621,169328482099220),(1622,120960574963845),(1623,69827377422365),(1624,193520556703773),(1625,153938137628692),(1626,186922681532445),(1627,12655038445049581330454),(1628,188022327369783),(1629,139103590695075),(1631,140754602934447),(1632,140752589668572),(1633,120960574529669),(1634,1013431976714698897),(1635,1013431976714305681),(1636,1153061709319626942),(1637,15503999183),(1638,140203236540623),(1639,1153061709118496990),(1640,1153061707440578750),(1641,125908377288852),(1642,1387155418031472669),(1643,8449559153044570308740),(1644,1153061708313141438),(1645,127008023019656),(1646,140754602811582),(1647,9335178530960543547549),(1648,123709823836317),(1649,17114833071),(1650,9445746397714998100125),(1651,176477321068573),(1652,117112082899092),(1653,761198506106298407),(1654,279253416822439958),(1655,127008023093384),(1656,1720444884832075831),(1657,17114800353),(1658,1153045214564843665),(1659,122060220809351),(1660,122060220833927),(1661,1040455773166420136),(1662,1040453574143393927),(1663,2040033),(1664,139103590695076),(1665,572025880340865111),(1666,1396185707164614678),(1667,1396185707164639254),(1668,1616862088905768998),(1669,139102651064525),(1670,13893140616),(1671,120410818699412),(1672,14430101639),(1673,21475344413),(1674,15101255815),(1675,1013431976714674336),(1676,77380587633858429014261917),(1677,125908847075476),(1678,120960574455955),(1679,9445804952206936891567),(1680,127008962543780),(1681,153933574225940),(1682,1013430876397756576),(1683,130857387614374),(1684,1013431975909367965),(1685,7563957791726800871560),(1686,1396185709312139317),(1687,1153061707440586897),(1688,1040457422433861800),(1689,9445881507354093674656),(1690,1148557008569802909),(1691,125908377272518),(1692,125908511531215),(1693,175928370511901),(1694,125908847091925),(1695,122060489285782),(1696,129757741736132),(1697,15101100168),(1698,1148518522240155798),(1699,169336803598356),(1700,846777347407683732),(1701,959381083127947397),(1702,1067478470241157318),(1703,1261061224729313297),(1704,571987392802979862),(1705,981901280825409620),(1706,9408654726442077364369),(1707,8301958157414907936913),(1708,633901773380108981306104496285),(1709,1076486769141743812),(1710,8707894651362471149736),(1711,71335072983966311997833381),(1712,140754199961769),(1713,959366236768223379),(1714,77380661434355418943291554),(1715,1860038328989499447),(1716,77380587633858430155210914),(1717,1468229559052197894),(1718,115465033918153988346667030),(1719,122060220457095),(1720,828762948495523990),(1721,140203236565207),(1722,1261030437799755793),(1723,136351858475049),(1724,122060220211335),(1725,125908511531156),(1726,125908377297060),(1727,1121523315975774305),(1728,2576128491667288936085707345477676),(1729,1387164214124421140),(1730,117111277027461),(1731,382840056744132640),(1732,9187550532426694041783),(1733,8412679160296561352741),(1734,76775497444674020832575662),(1735,130855843766437),(1736,38386973832974676936359956),(1737,1008926177124515936),(1738,1010197459362780702218998349890),(1739,262470492037476332790507159556),(1740,14906410421715883860000),(1741,1022632168259496368033604354070),(1742,1072180899670766655730818007062),(1743,122060220588179),(1744,11363649242107862130708),(1745,828759099802173573),(1746,1148557009844928695),(1747,116558701961237),(1748,125909249466501),(1749,119687567288493311217205314),(1750,936857587298771077),(1751,1396163717401862197),(1752,262474119257666047147430658054),(1753,1387164214124453908),(1754,616566079173800146065191190732),(1755,1153061709319823535),(1756,5132068671078403787905528015323292),(1757,141300398956680),(1758,7342691439533838475398),(1759,4685909891719534927894),(1760,631425591512791666821495521437),(1761,15101116612),(1762,23623114846),(1763,572025878663061536),(1764,69827377766487),(1765,154484940767252),(1767,1022421581300023446),(1768,1040455772025577607),(1769,139103590449316),(1770,208915598770227),(1771,1035923583082487951),(1772,1639370194458026028),(1773,140203236565158),(1774,1040455772025315463),(1775,855785096552431751),(1776,1819512527802261548),(1777,981897982156128310),(1778,1139548159443697837),(1779,1135026966690889852),(1780,125909249400996),(1781,125909249401001),(1782,25503309949),(1783,981897982156013608),(1784,9445881521098122952866),(1785,13134568225872583925796),(1786,1148522920823586978),(1787,819754093932625941),(1788,59243416400319521383055493),(1789,1711537191580508196),(1790,1008905279020638229),(1791,9408979019701920637090),(1792,101167217795220),(1793,1153061708313116847),(1794,9445746397716005126301),(1795,1261025489326317575),(1796,102266461036706),(1797,1031427681043259561),(1798,105015642783906),(1799,9445872513897727434914),(1800,1153061707440685213),(1801,1387164214124494893),(1802,9445881522747994382505),(1803,1585320401456783381),(1804,129661980063564547953958933),(1805,855785096552456327),(1806,626454788412605287701530558614),(1807,1008906931979452512),(1808,1842018981268070406),(1809,1387168612171005997),(1810,127008962322565),(1811,549700692219197857197966205078),(1812,1153060609472602269),(1813,136351724003460),(1814,136349911523349),(1815,1148555360644874430),(1816,1144000075715485717),(1817,136904298651817),(1818,101717107875892),(1819,9150287691929185067090),(1820,127008761045158),(1821,1117016417478754461),(1822,391859901389266973),(1823,74960079095960827880710199),(1824,8523404688230803103840),(1825,1117016417613070540),(1826,140204377366732),(1827,4685909891720541560854),(1828,170979897286676),(1829,572010484829167636),(1830,2150175607069896720337864199553028),(1831,1873531533537984534),(1832,153940821983252),(1833,1157552111116230822),(1834,846844688952788766475688263687),(1835,255044968012293734397450125334),(1836,572010484829167671),(1837,671106171855872082),(1838,235303877951596),(1839,136904298971296),(1840,5054687129612434276374),(1841,136901278285876),(1842,16980582625),(1843,1148557005885292701),(1844,15369609380),(1845,1148554259522642124),(1846,1148522920219582626),(1847,9445872500152154193972),(1848,1035945575193837702),(1849,127004733988935),(1850,129757741392005),(1851,1116979029653635204),(1853,1135007721545826428),(1854,4685909891720541372436),(1855,2150190460839210870385628521054212),(1856,229253879316500),(1857,141304224743520),(1858,1139547060267884750),(1859,1153061709319962855),(1860,1139536614907412644),(1861,572010484829167669),(1862,1076487319165960318),(1863,1139541010336301218),(1864,77380587548290037033918626),(1865,1148522920018280610),(1867,1153060608801218733),(1868,936844940499099784),(1869,1445725305683034163),(1870,9445881522749135487159),(1872,123155772080161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753081,get4 s2753081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d2239c1f31ce5 0x21820dacb2706a2 0x37d20dac1b5164e 0x38340c8435186e2) (w 0x196c6db834686e3 0x183c3138948891f 0x1ebe70687ae89a7 0x30024a4c4490a79)) (q (w 0x8da4b6c06f0346 0x171211bc6ed0eca 0x1a409f45c58c72 0x196c2e2865e96bb) (w 0x8644ac45c5868e 0x32f61658cd49803 0x10922e2c4ef0b89 0xea427b845f011e))) (q (q (w 0x27744484dcd8b86 0x242e47286831216 0x12226face9b1515 0xba206fc0df09aa) (w 0x1cac4ab89d715fa 0xd02244c3810e52 0x135616d8a6d01be 0x303a04cc4230131)) (q (w 0x16545314afd8d06 0x2116347884494c7 0x1f821d1c1af0745 0x70c65d47e1835a) (w 0x1e4e3478792981f 0x2df2450c3911141 0xe3c3a14b7d8a5a 0x17ee34085fa8e87)))) (q (q (q (w 0x29a2530c68114c1 0xe345294a699c02 0x294e1c78db0871b 0x39fa2f1c5df0bc5) (w 0xd9c6054cbb871e 0x32e0e680ca9817 0x2f3255fcbe7157d 0x32e40274bcd9142)) (q (w 0x32e61a689c0809f 0x18725d9c1ab1765 0x39ce3218db195ca 0xa36389828d1ad1) (w 0x3a3a2a5c54b10f9 0xd1c32d865f0c72 0x1c4e19286208cb7 0x32e4f586f10195))) (q (q (w 0x16f46ad84190cad 0xddc74e8a9108ba 0x129c31a86811d0e 0x2a465938c971122) (w 0x2c9c5488e8b121d 0xdfa548cb2711ca 0x277444888af08e2 0x204c0cc85331202)) (q (w 0x21e40da868f1c52 0xcd40c9437f964e 0x38ac221844116b2 0x39d42fa8e090f92) (w 0x16dc3c984db09d6 0x38341bf88f11006 0x119c4fd88431c52 0x14cc34789dd1122))))) (q (q (q (q (w 0x2c9c43c81b51522 0xcd4485890e866b 0x2c9c43c8a910a66 0xdfe28a8e42866b) (w 0x196a401ce6d0cf5 0x392c472490b997e 0x27d24eecb27121e 0x19444049f58c86)) (q (w 0x1b4c49881410956 0x11c424887610eae 0x204a440c9dd08ce 0x1fc2548c19913ea) (w 0x1b4c0a0806f19ea 0x11c443084910ec2 0x220427f84670d1e 0x2c9c19a89dd1522))) (q (q (w 0xaec6d18e2a9103 0x210c5238e1d0416 0xd045c64a91863e 0x4345ad89e501a6) (w 0x2a446a485891656 0xc7c4fd8e0d1c36 0x210c24589f51102 0xcd4593889105aa)) (q (w 0x4364ee84670d1e 0x22067068b511c4d 0x391c19a86431c7d 0x2c9c487810d023a) (w 0x116c227800c821b 0x27765e7858288b7 0x210c6d28dff1ac9 0x37c24f2cc2f0d02)))) (q (q (q (w 0x383c6178a919c8a 0x43431a88430d02 0x2a42086cb27066a 0x17ec61786810c6a) (w 0x269219ac84310c2 0x177c5b24a91973e 0x28043644b2b8a5e 0x2d466fa83829403)) (q (w 0x2a825adc05507c9 0x1da608e87690c12 0x2bce03781a315e5 0x1a840f98c2b0465) (w 0x44c09b811b063a 0x69c457890112ea 0x224416a81c510c2 0x22ac1ad836306be))) (q (q (w 0x1cc4379834d1792 0x3d40748e1910f2 0x38c2388e2d01e6 0x23944878507021a) (w 0x100c5ba4137964e 0x19fc51f85d90bb6 0x1b1c29784028de7 0x11ec6178ce30de6)) (q (w 0x2ff2379cc450cfe 0x37c4523852709f2 0x30bc33f86351c1e 0x3bc3fc4b8d99c6) (w 0x43424586f3171a 0x2262379c137036a 0xa1417f47f9868a 0x38045238269134a)))))) (q (q (q (q (q (w 0x1f243fc8cc906f2 0x27944ec847b0656 0x6d4716834d0d02 0x1bcc09b810d01c6) (w 0x6d40868e2d1a6a 0x380a09bc6f3026e 0x176442186c71c8a 0x131c33d46f3915a)) (q (w 0x383c2fb84f90536 0x176c69a8c6f0b6e 0x1a0431a8b47148e 0xd340198be489f3) (w 0x399409b403389de 0x1fe638c830a8bef 0x434071868f0065 0x17dc71681b5026e))) (q (q (w 0xdfc2a64033821a 0x38ac0c841b5835a 0x6b4706837f0152 0x170c17c87c90656) (w 0x2f9432f861303d2 0x9641a689cb08f6 0x3d427785c510f2 0x4dc08680e31c5a)) (q (w 0x1a3c01985f71086 0x14bc5674033826e 0x1c3427185bf1be2 0x2074733865b1892) (w 0x434554883701ea 0xf2459540a98c6a 0x24c43578e54826f 0xcae394872d1266)))) (q (q (q (w 0x35846fb80a90a95 0x21f2054c033021a 0x434054867f01ea 0x43472c8df68153) (w 0x2a434580331ac2 0x39ba054c10d1bfa 0x43407a8aa9035a 0xcc38980a90d1a)) (q (w 0x21e407a810c8153 0x17ec379447b8152 0x243c5fe8c2f0d02 0x38b44488e59069a) (w 0xcc421810d063e 0xc7e23d80a911ca 0x11ec05482250669 0x278c44840338066))) (q (q (w 0x4340718e2d1cb2 0xc7c019890f0152 0x27d423d80a911ca 0x2a4086847b1c5a) (w 0x16fc74b86588067 0x1a045f685d306de 0x176c2fa40a98c6a 0x13e45a38467148e)) (q (w 0x4362db86350d02 0xc5a18fc44f1a49 0x357c64243358c2e 0x38541b7447b8aae) (w 0x21aa271c68117da 0x19a2271c4e30386 0x185c2e4831d06b6 0xeec08985910b26))))) (q (q (q (q (w 0x24c44ab8a57095a 0x13bc6ac44f98a0e 0x152e3478c0f0b6e 0x9a22a6c12b0edd) (w 0x212a2e1ca471722 0x17160df81c3184e 0x4c00b800d0735 0x17ee6d8890e8bef)) (q (w 0x239232cc3a70f91 0x35ac29e465f964e 0x1c4447189910e7e 0x1ebc5a882ed04d6) (w 0x21e443088f1039a 0x1bce2bb8901065a 0x8c643082310711 0x1ccc3698141164e))) (q (q (w 0x1bca386c1a70eda 0x295c089811b164e 0x141c0d3870d095a 0x1c4e4c885388e1b) (w 0x734175873f8e22 0x21ae43c886111e2 0x141c386860b164e 0x190c05485fb034e)) (q (w 0x1cac11881408e1b 0xbb438889d70da2 0x139c0e689b7032a 0x231c43c886111e2) (w 0x1c3432f868f1cca 0x2c9c42142318066 0x295c08986f28e1b 0x275c4988237095a)))) (q (q (q (w 0x73411bc2ed0e12 0x187443c886111e2 0x17ec28381a70462 0x1bce321870d0152) (w 0x1bcc305861d10d5 0x2a42fd81a70a0e 0x1fc2379c6430e1a 0x1b440d7814100de)) (q (w 0x26dc0ca82ed0e22 0x218447884e7039a 0x197c73288c710f2 0x8da379c0330de6) (w 0x23c443081cd0462 0x141c0d3868b10f2 0x17ec379868f0cbe 0x8c6321870d0152))) (q (q (w 0x141c118860b10d5 0x1a2c347865f034e 0x1c3405485fb0de6 0x1e0429c40a98c86) (w 0x8de0e68b208463 0x2a444883270c41 0x17ee4a3813a8153 0xb3c08b8bff05d5)) (q (w 0x11e408b85fa859f 0x17ee493813a85d7 0x36cc17681d3036d 0x1bce47183828c43) (w 0x123e31a867f091d 0xcc46385571319 0x16dc23d89ba8cff 0x2a4593867e88f7))))))) (q (q (q (q (q (q (w 0x19fe01b84a48153 0x19f2386c3b71662 0xd1c6f2486b8bbe 0x6fc18c48998f5e) (w 0x2fa3d7c7af0382 0x60e0a7818308ae 0x115e28f80a30321 0x147e26d84eb1aa5)) (q (w 0x231a493c5571461 0x2baa178c03305e2 0x2b1443549479ac2 0xa140f8486b921e) (w 0xc724c6c24b1b46 0x141c5a849a59a8e 0x26941ad8377121e 0x26960d382130226))) (q (q (w 0x26ee48785070461 0x269409d86d309c6 0x138e0548b45034e 0x269626f84f10f91) (w 0x371214dc29b04d1 0x141c4354947928e 0x193c4d2853909fe 0xa1413f824c8c9f)) (q (w 0xa04126486b8426 0x9a4435865d04f6 0x18d46a28c5f05b6 0x8c427f8507121e) (w 0x4ec03281130c9e 0x2d1442181a70282 0x1b444c8872b128e 0x138c38889d70d62)))) (q (q (q (w 0xa0605482f10426 0x2a41408b4511c9 0xa045a288788503 0x2c9c44842818152) (w 0x1a346b042818502 0x211422a882885e3 0xa1c16089fb0cae 0x210c1098e9110a6)) (q (w 0x5fc66044e385e2 0x231c27384e3136e 0x2d9a0bfc03305e2 0x1a3c0bf42f180ca) (w 0x5fc732889082ff 0x2cc2054c0a90502 0x2c320bfc55703c2 0xd6c2e485931282))) (q (q (w 0x13e430189230cc6 0xa064ab89310a0e 0x138e27384ef1009 0x60a022c0450e85) (w 0x31aa0c1c08b035a 0x13e62de8ba30c22 0x18d434185210519 0x193e1578240851b)) (q (w 0xfaa341c2cd05d1 0x2682414c3ad08d2 0x16ae2d5860d08e6 0x22c2306c0ff0f51) (w 0x24fc683484581fe 0x243a435c11d0596 0xa367328843051a 0x138e0198d2309c6))))) (q (q (q (q (w 0x2b82146c4e70519 0xa3446388cb0d1a 0x1b244998daf06b6 0xa36019811d09c6) (w 0x20c447484f5091d 0x32cc40488e5117a 0x123e019811d1a46 0x138e176826d0711)) (q (w 0x123a346c86b0151 0x1a6c054868d051a 0x16aa146c0a90596 0x141c08e893112ae) (w 0x123c4bd887c891f 0x39944388cb30d92 0x2a408e828d10f2 0xa3662188ca8153))) (q (q (w 0x1ffa2d5c4f51a31 0x6fc109820f0cb6 0x30b430a849e8d1b 0xe5234dc4f50cb6) (w 0xecc2018013002e 0x86432d43b3876e 0x21ae15d898c876f 0x356432d868d0b6e)) (q (w 0x20843ff832909ea 0x210c34d88128d1b 0x2a407680e30d1a 0xede0df83b68d1b) (w 0x196c2eb89411071 0x210c40984f5076e 0x3b4346832d1122 0xede01988c70152)))) (q (q (q (w 0x179c32e468d9d06 0x185471c858f068e 0x204c27a89cf0c22 0x38c44882131086) (w 0x1a6e01988c701da 0x1d0a491c8e30481 0x1b4c218813f00d2 0x255c4dd84b11342)) (q (w 0x69c28386611262 0x1d0e0d38507165a 0x184466586590945 0xd3c44c82790c1e) (w 0x210c3d782590b7e 0x21843a1811309ea 0x3b407185771026 0x1a6c44880e701e2))) (q (q (w 0x1a3434d832d118e 0xede0548033076e 0x21e232cc11b16b9 0x83c43543b7876e) (w 0x1a3c2a5865b1ab2 0x196e08e8d6c8a97 0x218423d85a911e1 0x1f4432d88e50a96)) (q (w 0x1c7438f89d714e2 0x204c27a8d070e2e 0xb2c0768843118e 0xca443c811d0066) (w 0xede1db83010152 0xeda23dc5071659 0xe4452b43b7964e 0x100c1cb438f871e)))))) (q (q (q (q (q (w 0xebc1d3848108fe 0xfac24f83c907a2 0x6fc1cc439187d2 0x185424085911692) (w 0x127c252803107b6 0x1c644fe43918722 0x141c1b18d07196e 0xe0c1af8c2a8a97)) (q (w 0x36dc2d5465b8712 0x27e400b45ab8c6a 0x12bc28280448d1b 0x1a042d54045895a) (w 0xedc421890f1026 0xcc46380a901da 0x11409f40a9964e 0x2b3a2d5c6d31262))) (q (q (w 0x35a4293852f09e2 0x1a045f68ccf106e 0xcc4368635103a 0xede05483b710fa) (w 0x4a34dc09d017d 0x173a21cc4130872 0xb7418e45cf8e02 0xeb46a08cd28e87)) (q (w 0x11fc24e486b8b6e 0x32aa4a0c4df1133 0x1c524a3c13b15d2 0x47438ac19b01da) (w 0x24c44a6497b8596 0x4ec36586c913ae 0x263608e8aba929b 0x25324ddc6d31575)))) (q (q (q (w 0x183c5a349cb81da 0x278e6e58140939f 0x277238ac2cb0e29 0x182c55083090c0e) (w 0x144c66747698ed2 0x27d62978cbe93bb 0x251a4fdc45107d1 0x4743b44947823a)) (q (w 0x344085476983fa 0x24fe49f8dae94af 0x170a538c4030731 0x27d474945c3914a) (w 0xab41c349f599ba 0xaf41344aa186ca 0x2b160cd89429553 0x1d12570cc4d1039))) (q (q (w 0x2bae0d58bb116a6 0x2b2a586c06d10bd 0x1b451a4acb80da 0x24c4214853c946b) (w 0xac41c4442992ae 0x12b40268a529643 0x114c6f7404d8956 0x47c483445388be)) (q (w 0x3c4073837a823f 0x242e340890a920f 0x1532595c3ad07c9 0x255c4fe454d824a) (w 0x70c51849fd9262 0x139c27c4b31837a 0x2b9e23f8ae689f3 0x2d4e1f5805707c1))))) (q (q (q (q (w 0x254a5aec12b0639 0x378456b86a1023e 0x39c175411f86ba 0x114422e800c92a7) (w 0x251623c894496cf 0xfaa5c6c1b1198d 0x86c5ae4b91848e 0x2e8e4088e9c973f)) (q (w 0x1c0a5e4c11d0a95 0x24a2381c2b70d3e 0x24a608d80690782 0x31ca5e7c11d1b7d) (w 0x141c08e89ff196e 0x21941b1884e93ff 0xacc4f38e1297cb 0x146425a49e78596))) (q (q (w 0x2404621890897db 0x7345528bd497ff 0x1c9a613c5a30b3a 0x3116009800d002e) (w 0x1992624c47d0969 0x4bc4ae4c4d935a 0x31be44688d318d7 0x1c9a639c5d516dd)) (q (w 0x312467c8bdb075e 0x20f641e847d0d3a 0x16543488d6110b9 0x167c1e688f70afe) (w 0x1ee44f583bb0b42 0x19925edc59b176e 0x186418e835b143e 0x1c9c0988d6f19ee)))) (q (q (q (w 0x367c2cf85a30b3a 0xbb40e28572996f 0x1ac4190887501ea 0xed454f86470f8a) (w 0x267c69f8615188a 0x2f6c4768cb7025e 0x16746cf883d1186 0x2ffc48089050b46)) (q (w 0x20f6637888d11a6 0x146c41e8e651201 0x4c4393483d91a6 0x4bc18b499f8252) (w 0x2402622c35b17b7 0x286c2484c6f9652 0x25a43c18bd4996f 0x1e0e2cf8595039a))) (q (q (w 0xad43f6807b161d 0x187434589051536 0x21743c188ed0762 0x168c2ce86230646) (w 0xf3447b83bb034e 0x217411486c28f07 0xc6418e832306b6 0x1e442c2857f03e6)) (q (w 0x367c27f8be70f9a 0x1e0c4cf872705ba 0xeec1e683cf11ee 0x8a60d385a10b3e) (w 0x12d427f8a1f17cd 0x168611485a30b3a 0x11f446180f515b1 0x168c2ce85a108de)))))))) (q (q (q (q (q (q (q (w 0x166e27f859a8b43 0x230c07a8afb0e15 0x1f44369846f08fa 0x1f3c4c887cb1312) (w 0x1b0e07a813a8b47 0x3425084371b59 0x230c68583af1282 0x12d439381130d86)) (q (w 0x1b4c2d187250972 0x16844828be70fa2 0x8a42cd81a71582 0x238463788751202) (w 0x22344698bff107a 0x10046cf83d68453 0x15c01683fd098e 0x12741f083eb09f6))) (q (q (w 0x70c30a85ef19a6 0x249c5188e690aea 0x16e427d459b875a 0x129430a847f0ade) (w 0x363a2d0c3ad19a6 0x9641f9845d0bca 0x11ac0d982a48b47 0xff426385e51b1e)) (q (w 0x16ec64385a309f6 0x344069849d04b2 0x42c66b81eb001e 0x188c193859b006e) (w 0xa962d083ad0d0a 0x132c34e8ca907ad 0x127427d83fd098e 0xe5c24080d101aa)))) (q (q (q (w 0xf841f5807d00ae 0x16841d685ef0b72 0x12da2cdcb310d22 0x117400b83d7098e) (w 0x3441f383eb086a 0x12740858247001e 0x15d430a81df0c46 0x166c73a8c870ade)) (q (w 0x166e34885a1075a 0x15d431182f50549 0x166c34885a1075a 0x7ee0fa81fa854b) (w 0x21a2cdc69111cd 0x80c54e44118822 0x136c660436986d2 0x7040e1861a8b43))) (q (q (w 0x186030831c8e17 0x20d23c1c3c70969 0x145c3c147cf8a2e 0x367c2ac83988f07) (w 0x113c1e387830fee 0x306c6e1444f8a2e 0x4c00b800d072a 0x30c40198d528f07)) (q (w 0x20d630a84b48fdb 0x125a41ec5110b41 0x1b4c07981410046 0x234e3bc89890f02) (w 0x15d2476c4e115cd 0xf4c2c648f7875a 0x4a41ca43d38bbe 0x7c09d499f8262))))) (q (q (q (q (w 0x10c6cb401f827e 0x141400f813f1896 0x1abc4c88b870616 0x1cb439889331ace) (w 0x47465183830e52 0x2fd45df8ad6943f 0x11ac16180c6953b 0x2b9e6f08c5a95b3)) (q (w 0x4ec0a0804117bd 0xf246394afb944a 0x2ffe30c8ce897ab 0x22820a9c15306ad) (w 0x125c24880410046 0x1d3a62dc13b0282 0x35fc40642af855e 0x31ce0d1877098df))) (q (q (w 0x104e1f984131b19 0x215a49fc2cb127d 0x70c2c84cc78032 0x20b41e68cc9837e) (w 0x338e26e8402999f 0x288616581fd1441 0x338a642c5b71909 0x1a045a34ce389da)) (q (w 0x13b468b4b478c6a 0x345e21789be99eb 0x64421f8443105d 0x11d623a84908887) (w 0x1dd2417c4e51675 0x70400a8363180e 0xd6c0df80110016 0x15ae2b585349677)))) (q (q (q (w 0xf0e2c083c30afd 0x1c3a2bfc9ff0ee9 0x32e16587090196 0x2b8417d810706ad) (w 0x99c0de81c104b6 0x4bc6a2425b903a 0x16060d18d7486af 0x33b2570c12f1101)) (q (w 0x3cc3504d198596 0x2340b54d2581d2 0x3506274849c9a6b 0x320a6a3c603095d) (w 0xe4424f85eb0c2a 0x356607386989a93 0x2e62aa82930171 0x1f526afc0750d35))) (q (q (w 0x24e46fd4d618792 0x1e043bc86b11acb 0x24e458a85a89acf 0x6a43b845a993ae) (w 0x1dc64eb8d648353 0x2c5607381cd059d 0x29e6425854d14f1 0x3596487896710f9)) (q (w 0x2dec2958cf90edd 0x28bc2658c0d0766 0x12842b6861d0c36 0x64620847d03d2) (w 0x28be299886511b6 0x4c05383cb0889 0x13fc2f785e70b72 0x11fc4ba856f0ede)))))) (q (q (q (q (q (w 0x128423786150902 0x7940f4811d1846 0x1941f44c23945e 0x2e643c284510796) (w 0x1dbc6a483a711fe 0x120423f839d0076 0x21940e2849f094a 0x1414374478591ea)) (q (w 0x2efc29c853f0b5e 0x249449c87810ad2 0x2cdc36586d3055a 0x2e6608e8ca3027e) (w 0x11ac6c7858707d1 0x2e64032806f0fea 0x1fac30d855302b6 0xec24c81ed04ba))) (q (q (w 0x71445b8909073a 0x2e6647a891110ca 0x1bc1f5846b0fe9 0x206c29f4d4980ca) (w 0x1b4c4988781095e 0x11bc6a4813f0d92 0x308c3c28b990942 0xc8444a811d10ca)) (q (w 0x187417782f5145e 0x188c465887d1ce6 0xbbe0d3890f1aca 0xbbc3c2ccff11d1) (w 0xec0f742ef921e 0x326240dc4a51a36 0xdc0f783ad19ae 0x6c208481b9036)))) (q (q (q (w 0x1a7c15286b903de 0x190c2d682ad065e 0x31cc1c48b210706 0x242430e8ae50c9a) (w 0x275c395886505c6 0x5840ae86b10f8a 0x7141768711137a 0x3b467f88e9034e)) (q (w 0x7f4591432f902e 0x6445d8854c8d3f 0x14e427f81ab0146 0x11ac3118327034e) (w 0xe241ad87f50556 0x1cac3bc88ab18e6 0x13cc4888c3d0ee2 0x69c19784f509c2))) (q (q (w 0x23a443282e3038a 0x19fa197c90f19fe 0xeb466b467f8076 0xb8c197881a945f) (w 0x2944574813e865f 0x28bc6694ae9823a 0x2c8e5b383ea945f 0x24c43e28d470c89)) (q (w 0x247a5ccc7090d62 0x247e5d9876f01fe 0x188c123882911d1 0x13a433f891f03e2) (w 0x68c47488170fea 0xb8c0ca81a70332 0x20a623e84a08cff 0x225248fc127154d))))) (q (q (q (q (w 0x279c35a4bb3968a 0x7c46a80e7023e 0xb2c08e8ae90276 0x89445b89091766) (w 0x8224f3c9311266 0xc2400f88d501ce 0xb2c08e8ae90276 0x22dc46d89e71766)) (q (w 0x279e4988933044a 0x308e093812d0edd 0x128268dc47d1332 0x352623e803b006e) (w 0x13fc4fb8ac90a79 0x964142869d0972 0x35240f88c231a36 0xb8c0e289e708fa))) (q (q (w 0xe2414782ab11ea 0x1b444c8872b1156 0x19fc384871113ae 0x243c177832f0f0a) (w 0x29445d941f19196 0xbbc19781f1038a 0x1c20f8c8cb121e 0x82434c811f0d6e)) (q (w 0x4fc00f80e711aa 0x1cac038c3090276 0x275c49989310da2 0xd8452887090e22) (w 0x44c61188db0ea6 0x1a6616588b71212 0x24cc165811d00e1 0x1c4436887091262)))) (q (q (q (w 0x1cac1c18389051e 0x22dc4848a5113ae 0x127420a83ea80e3 0x14ac2928c3d0766) (w 0x11f4311869d048e 0x71434c807111b6 0x29e444a867f044a 0xcbc0f881e103b6)) (q (w 0x1c648788cb05de 0x314a0edc4e1102d 0x138400641f19bba 0x155437542ef89e6) (w 0x19fe07682ec865f 0xada056c4810159 0x1a84382811b1c0e 0xe0c14786ff0d56))) (q (q (w 0xa3c12b46998712 0x113235bc3890706 0x1bae29f85390856 0xcba0cec19d0711) (w 0x144469f432f839a 0x279e1e68dc291ab 0xfaa528c5ef0c39 0x138424f4a798bde)) (q (w 0x334c30a85729593 0x13a42a44bb3875a 0x1204080849e9a37 0x1a420781fe9a93) (w 0x5040b08497019e 0x26f44f4813b1596 0xbb26b2c0ef0da2 0x2cfc5b74d6b84da))))))) (q (q (q (q (q (q (w 0x3541cb4b3f8aae 0xab41204d6d806e 0x2a8460a86fe9adf 0x2ae62e08ab89aeb) (w 0x36361f983fd09f5 0x326d1c1271331 0x2b3a60dcc1b078e 0x36962638437082a)) (q (w 0x67263ccc7906b1 0xa9c1344dad95be 0x36c6593887a9b5f 0x42a232c4651065) (w 0x4bc4334db7800e 0x1c7c3c8889c9b87 0x227609783268f23 0x17fc2fe82871b5d))) (q (q (w 0xf546504daf8666 0x2d2e5a58c829943 0x36763e28d9d0f71 0x7ea06fc0df0679) (w 0x11f44f04dc585a2 0x1f443c887cc9b97 0x112429a47918cca 0x3796268861a9bbb)) (q (w 0xf826f8c5b9190d 0x37d645483cd1b4a 0x1922497c0c1125d 0x150c72f4d479a8e) (w 0x150e43888791b4a 0x321a50fc1a7143d 0x284c43e4da58b76 0x14fc3bc89391886)))) (q (q (q (w 0x36c42a181a7088e 0x27146e1454390f2 0x14942958ace9b87 0x306c4fd8ace9bef) (w 0x11a469749fb903a 0xeac0498424959f 0x37ee0978d3e9a5f 0x2f462ec852917a1)) (q (w 0x37f63218db110f1 0x12e2570c1ab15c1 0xf2c5954dff87aa 0x13cc0854b2b80ee) (w 0x37dc1d38ce9093a 0xf3c003800f0976 0x87a700c12d08fa 0xd6c5a2831d0cda))) (q (q (w 0x203c43380d50d66 0xb43fe8c790216 0x12741f584b309e6 0x33a41d3845d07c2) (w 0x21c4314864308fa 0x36c40ad861d0d22 0x41430644b389fe 0x12ce2598df68c1b)) (q (w 0x11f4674881d1835 0xebc06c87a88ffb 0x127c3fe84cb0c36 0x31240ad847d0942) (w 0x366259869d19f2 0xe4016854307d5 0x3643068a57195a 0x11f42598cf90d3a))))) (q (q (q (q (w 0x295c2638d3e81b3 0xfac20f802d09f6 0x38043068543054a 0x190c6bd8d3d075a) (w 0x187406c86911b62 0x11f40968dfe81b3 0x183452b8bfa854b 0x36423e8cad054a)) (q (w 0xa9424d8df4854b 0x370c34e40d981b2 0x33a46fb81a71b62 0x1874348887101b2) (w 0x36da06cc87908fa 0x36f426b42a5801e 0x1a0440844b3893a 0x35a41538a3e8a87))) (q (q (w 0x183634086350cf2 0x3e43feca1b1505 0x1de44c487810d62 0xebc4cf8bfa9023) (w 0x16441ed8d209437 0x28fe2ab8243048e 0x17f263cc0f11ab1 0x141c21448039006)) (q (w 0xccc13d829a8853 0xa6e22f8d5e84f7 0x81a67cc1a11499 0x24c425884ab0c0e) (w 0xf446e8420793d6 0x181e2438a168957 0x28ca50bc5571901 0xc443514a33890e)))) (q (q (q (w 0xc72351c2d505f2 0xa9e10c8b39054e 0x2ce621e87b3002d 0x348624385570b22) (w 0xb54199830f05f1 0x106c66580169a7b 0xbcc6acc5730ae2 0x18442ab84d5122e)) (q (w 0x121c06d84850902 0x34f4690858e81b7 0x35e2ab80d701b6 0x18fc2c88b390b1d) (w 0x155c16a80d70c36 0x245c17a8d5881b7 0xcec06d86a301a2 0x186c19e83370c7e))) (q (q (w 0x35e16a855701ae 0x155c10c8c8104d1 0x37a206dc0d7002a 0xa9c18c826905ea) (w 0x35c00a82d501a2 0xbf206dc55701b6 0xcee0f28571050e 0xcec1348125054d)) (q (w 0x155c00a80d701b6 0x155c25540d785aa 0x211c0de8c8481b7 0x86c6d48396854f) (w 0x155c2c7858d037e 0x25cc458433b81ae 0x36c1ca856f0bce 0x36a419d80d70aae)))))) (q (q (q (q (q (w 0x25cc42140d78aae 0x35c0de85710bce 0x374206bc5570676 0x120c54040db87aa) (w 0xcf6081803c8677 0x13560f2834b05f9 0x209a351c2ad04ad 0x15ba325c64b01f2)) (q (w 0xcc46b43b38766 0x13841524a81918e 0x2ce623f84a1093a 0xb464186150941) (w 0xf9c23585eb0102 0xad40ce4c8587c2 0x34861d68da4833b 0x34f61cb839507cd))) (q (q (w 0x19341478409137d 0x2fd45df83890706 0xfcc1fb85309ab3 0x2b2c32c875e9abf) (w 0xe0413886469ad3 0xe961d2849284e3 0x369626c84e50f91 0x11c408e877b0615)) (q (w 0x36de150821c8ef7 0x147a6dec14d031d 0x9dc208451f89ce 0x35b60de8d6c8823) (w 0x110a22bc1af08ad 0x9ec6d744438a5e 0x24be294892e9b5f 0x22022e7c59f0b9d)))) (q (q (q (w 0x100c3c148818356 0x104e20d84128807 0xcba3c1c3f31ac1 0xad44b6432f8b2a) (w 0x2bce15a8af292db 0xaba167c0e7059d 0x3bc535425584aa 0x95612a86e8855f)) (q (w 0x3562374cbb91539 0x3fc4d94a6b9772 0x356607a887a953b 0x27726b0c3a91be1) (w 0x5424eec6890c76 0x1454702415185ba 0xdbc5b94dc389ba 0x37a622a84449ba3))) (q (q (w 0x2f5455983a90805 0x18ac324440393ce 0x37c608c8e2093cf 0x10926fac141027e) (w 0x25d204ac0950b82 0x15ca212c1a7023a 0x23c14d4df78762 0x347607f8d1c8537)) (q (w 0x19644a18d251b31 0x4f26ffc6d30e66 0x7ea09ec06d01e6 0xb44302830304e2) (w 0x11b462c41fb85a6 0xc1c0fd830a8607 0x7ee180887f06c6 0x1f5262cc24307d1))))) (q (q (q (q (w 0x2c2220cc3e10832 0x1872700c06f0346 0x38162998e038b36 0x29a47068a4516d5) (w 0x245c14f83190442 0x35c16a88470226 0x383e1908a689c13 0x277a70ac0e31ab2)) (q (w 0x1a1c567475d8eba 0x277e2748cc28d0f 0x135a70cccf51835 0x326270dc14f09ba) (w 0x10a264cc47f09b2 0x387636486d30f02 0x243256cc08d15b1 0x101c1c64e059c0a))) (q (q (w 0x310c48640f781ee 0x239c6ac8e4a9c4f 0x2d5473d4e299c0a 0x382439d80e31c2a) (w 0x69c714832105aa 0x218c245859511e6 0x239c71389110a0e 0x239a704c90d1c0a)) (q (w 0x2b7270ace051c96 0xb5440a82f91072 0x38c6ac80ef0642 0x389c48888471c2a) (w 0x224c70488fd121a 0x389c72c89109073 0x20e4704ce0511ce 0x32e1d080ca9073)))) (q (q (q (w 0xf8208fc935023d 0x3a4022493594a2 0x11c409e8cb3027e 0x1f7a528c1a7023a) (w 0x48458947df8752 0xad461c4b138782 0x224c5948db09873 0x2d2a713c90d1c12)) (q (w 0x2a1a5a5c6850ba6 0x18f46f3845d151e 0x19ec33b85270c26 0x19ee1bb8cdd108e) (w 0x2a1e31d85270cf1 0x162e2c58b5b0441 0xb6c13482c31571 0xe743f9858b063a))) (q (q (w 0x211c0e6875d12da 0x373a3aec45d10c6 0x16e41d4856f0b16 0x379c22e875d11e6) (w 0x2d2c33d85db150e 0x162e342837719ba 0x44c2c58e151221 0x11c46ac81a70e76)) (q (w 0x224c41c8e0511ce 0x243471382e31c12 0x162c0898b188cf7 0x141c4888d59034e) (w 0x381447384710cf6 0x243470488931072 0x224a2c5ce2705c6 0x38144738c97168a))))))))) (q (q (q (q (q (q (q (q (w 0x364233dc58b121a 0x3814473891706b6 0x162c1928c7b1222 0x38c486867b1b62) (w 0x1d7408989748ebb 0x31ec488850708e2 0x239c0d38db1064a 0x162c486867b1c0a)) (q (w 0x29a44158e7a8ebb 0x19ec6d883250eba 0x224a3aec58b121a 0x31ec488875d1cb2) (w 0x162c33d8db1064a 0x19ee70288e7121a 0xb6c31f847f1951 0x30b466582691bce))) (q (q (w 0x35846908557108e 0x20ae70288e68ebb 0xc6241ccb6707c5 0xad4584496d85aa) (w 0x2dc1398088951f 0x11e02580470466 0x2a84025ce6310f1 0x4ec58681408113)) (q (w 0x1ccc5f88e62816f 0x9ce43c8bbf0f8a 0x2c2615885b118d1 0x1d3a044c1a70111) (w 0x8e4023855f18ce 0x1a40fb813f0466 0x10ac57d80ef1c42 0x264451285390a7e)))) (q (q (q (w 0x22fc37786af0d82 0x1cbc39889891272 0xab4044872b0e5a 0x21a443a86bf0e02) (w 0x21ec0d382731612 0x1bc5f140479bfa 0x37642b0855d0476 0x30741f88c6715b6)) (q (w 0x1d5429c853f0856 0x1cac49c89890f42 0x1cc44c8872d0dde 0x21b406c804a8113) (w 0xa2421185c68097 0x7de2838c2481b3 0x31d211dc6891981 0x46c692428987a2))) (q (q (w 0x15860d3853e8847 0xcaa35fc2d119d9 0x2ccc183432b823a 0x323a380c9331262) (w 0x1e6c2cc47a196ae 0xb0c55445998e42 0x21b644e84b68f37 0x36c243dc07d18c5)) (q (w 0x2d9c43d4aa9938a 0x69c554487b801a 0x2aa67318cff10e2 0x2c365548b4510cd) (w 0x33fc43881a71499 0x36c443e862909fe 0x3a40fc4b338a5a 0x2d5e193862283f3))))) (q (q (q (q (w 0x37ec4fd4b5b8602 0x219c6cf87a90756 0xf6c1e78b331552 0xc41d589fa90cf) (w 0x188c2418327133e 0x207443384b50976 0x34fa018cb33161a 0x276c7344867913a)) (q (w 0x1854436489d88ba 0x21b65998b0d0ae6 0x21b4017886713f5 0x367c3fb87a9113a) (w 0xc45998623064e 0x44c4dd47a9961a 0x15843ed8d3f0f02 0x111c22e846b1836))) (q (q (w 0x213440e83eb07ce 0x21c458680311666 0x35d4731403199fe 0x22fc39887810a72) (w 0x4fc36586d10da6 0x69c584886910ea 0x33fc4388db10096 0x2246ba8b9690cf)) (q (w 0x101443e87db056a 0xe6460d8c4300f6 0x12dc25d8d3f090a 0x1946bc88670226) (w 0x21cc0238b090062 0x207402582730f52 0x21346d8886910ea 0x21c40d38b0d1666)))) (q (q (q (w 0x206c6be403199fe 0xbc5184047893a 0x2fba025c61519ae 0x2a82044c2b112e2) (w 0x37244384273935a 0x10a23d4cdb119fe 0x1f6e39487311322 0x398c01887a910dd)) (q (w 0x1dae0d0876a8063 0x17e23d4c3631a75 0x27442b1481b8b82 0xc601888788ac7) (w 0x2afa40ec08d1429 0x29ac29f484d97de 0x2efc5fa86b690cf 0x12c400f8cba8d6f))) (q (q (w 0x219e0d088668963 0x155c31f8deb0469 0x14840d68d1a90d3 0x283c155802a90db) (w 0x21c634789ec90df 0x105c21ac4351861 0xb2c4cb82e8882f 0xb441b386f690e7)) (q (w 0x59c41943678c62 0x18c605081ab031e 0xa6a43ac68f13e1 0x14a45c5429b8356) (w 0x21e641280308a53 0x132169c2d31b89 0x19ec464404d95fe 0x32c197487d91b2)))))) (q (q (q (q (q (w 0x257a065c2cb1b42 0x22e460c432f820a 0x173e59a85ce913b 0x141c4ba860314c9) (w 0x26ee420867e932f 0x271a4e8c5151c35 0x276e31d852313f2 0x26ca3cfc40d0f3d)) (q (w 0xf2c1f049b389ca 0x8ae1158afa93db 0x15624f8c5191ba1 0x312427e49f9879a) (w 0xff41e385170f9e 0x14c18d44fd87e6 0x9642e349fb80aa 0x267c1cb83e0942b))) (q (q (w 0xf82094c1310252 0x306c0098017072a 0x113e227812911aa 0x12f213ac27505d9) (w 0xb41fd44bd9836 0x2aa62ab8dea94cb 0xf544ab8a271109 0xb7c17387750e12)) (q (w 0x11fc551861b0592 0x5fc0e2823d10d2 0x175444185710766 0x320c55885c90bce) (w 0x8d444a8893110e 0x2aa4342868b0d22 0x20842ab83250062 0x1cc20bfc6230c3a)))) (q (q (q (w 0x172440543d59aca 0x18a42838c83034e 0x1a143488895110e 0x224c30e8557110a) (w 0x1874345817f1a62 0x21f4632839482ff 0xa9c2ab875d0956 0x179c2b785710076)) (q (w 0xa9e2ab8c830c3a 0x22ea3aeca33002d 0x13443204869875a 0x121465484b709a3) (w 0x36c4cf8bf305ba 0x69c0388dc710d2 0x6f401d825d1562 0x179c2b785711aba))) (q (q (w 0x6e41538b450c3a 0x155c64180d70062 0x21a66b38538854f 0xa9e0bf8b27054d) (w 0x2fcc16e84851951 0x32519c55701b6 0x16b46ea43b5876a 0x1ac43e1857105d2)) (q (w 0xe943b089e9038a 0xe9607a84710926 0x124e31f84c91951 0x28cc4cf84d11001) (w 0x16ec2b785710076 0xee2ab81b904ba 0x16e416d8abd1b25 0x2f5401d8d5d04d2))))) (q (q (q (q (w 0x2c9c2ab8c2d01ae 0xd5201dccff1062 0x29b41a084cf1102 0xb6c70681570c7e) (w 0x1e9438680de82af 0x10ec21f8a110326 0x31cc3f381571b26 0x2e7c3e283110e66)) (q (w 0xb6c323858f0b1a 0x38342d685b90bce 0x155c6168d5d04d2 0x37e06b88591062) (w 0xe741d283ad1179 0x188c06f85bb0ade 0xec46686290c3a 0x380c2ab81b911d2))) (q (q (w 0x33fc06b8031164e 0xb2424c861a81bf 0x7141d282e7117a 0x1fac2b78571073a) (w 0x1f14358825d0b76 0x55e70188e91426 0xb6c2c684931c81 0x357413485b90bce)) (q (w 0xec46680df02ae 0x2c9c30e8cff1062 0xc42ab81b9185a 0x2d14153817f01ae) (w 0x118c2a8403b82fe 0x55e00c832681bf 0x201a0bfc2e3064d 0xc20dcc8050066)))) (q (q (q (w 0x67c5cb42a78032 0xb9e30a8998833f 0x1a9423585590f49 0x275c3958c730fce) (w 0x3d41e68ac105da 0x17ac64943a5839a 0x22f430e8a1b1b12 0x23744438831074a)) (q (w 0x1dc439543a58076 0x68c231c3890877 0xad430e8b270b36 0x162a249c46b0fce) (w 0x89445e80331562 0x28aa1d2c3a5119a 0x132650786470b92 0x133e07688411b05))) (q (q (w 0xa243d283af14e9 0x1f9c21d8c7289a3 0x133c404876309a2 0x2c9c621859b11d2) (w 0x221c24983a50c3a 0xe9601d88dd039a 0xe9442c8b45110d 0x10ee5948030874b)) (q (w 0x321d2c887074a 0xe92249c4ed09ba 0x49c3ba43a599fe 0x134667c87fe899f) (w 0x11746f1455181fe 0x14c267457188a2 0x12145a48774899f 0x27e426784b90c2a))))))) (q (q (q (q (q (q (w 0xf34292857114ce 0x90c53344cf910a 0x120c0f88be10ae2 0x12ec25a86230c2a) (w 0x7c644283cd099e 0x29f46f183a71105 0xfac1f483bb0792 0x1f0c57f884c8907)) (q (w 0x1d5c4f4893112ae 0x141c3148471091a 0x90c02a8db6899f 0x378c2ea8c29088a) (w 0x133c4418623074e 0x22242bb83e1073a 0x22542b884830076 0x162e1d281f11736))) (q (q (w 0x128423781a7131d 0x15441cb458f8a0e 0x29f4441858f005a 0x162c1dd805707b6) (w 0x141c31488210906 0xe940f88b9b112a 0x255c02640578ae2 0x111c16387771262)) (q (w 0x133c1dd839f0faa 0x2234441847114fa 0x164a026c5071112 0x1dc10a83e90bd6) (w 0x41c163c3d1064e 0xcbc68e849f0802 0x1874311882109c2 0x134267c4d108fe)))) (q (q (q (w 0x141c02b84bf07ee 0x15dc5cd88950c52 0x15e0f883a50076 0x15c27f84cf0749) (w 0x187434288950c52 0x87450a85f8899f 0x120c02a8243152a 0x14c42b885d51852)) (q (w 0x1a1444a8d5f099e 0x14cc01d86230c3a 0x7c42538643074a 0x1e0c298448380ae) (w 0xe94299803b1886 0x15c0f884a70ae2 0x13444a40578906 0x15c25f83f71886))) (q (q (w 0xec2bb81f10906 0x2c9c449404d874a 0x1b2a026c04d00af 0x8dc0a0860b1d02) (w 0x324a0f8c1a701ea 0x332c17742378756 0xeae1978cc30c2a 0x132241cab1054d)) (q (w 0x26b448d44cf9652 0x15c628385519156 0x2ac43148d031175 0x13fc637458b90fa) (w 0x255c4cc84bb0c2a 0x18a432487b9025e 0x163e1e6804d074a 0x1bc533846b0fe5))))) (q (q (q (q (w 0x23cc43181f100ca 0x1a2c1d2803b0b1e 0xc40268b450c3a 0x8dc1cc41f1899e) (w 0x320c06d8d530bd6 0x2a9c25d86150a56 0x2b040f8812f1332 0x162c25383cd199e)) (q (w 0x1874345804d074a 0x32120f8c4cf0062 0xf346508ccf1436 0xc8c30e83a5094e) (w 0x31ca11bc04d0c46 0x164c3f285c9189a 0x2e7c1ad83d10d4a 0x1dcc10d84ab0c2e))) (q (q (w 0x26ec40387630756 0x236442b8d8b0c52 0xc430e868b0076 0x1343118323099e) (w 0x2cb211bc1f1046e 0x13410d858b8502 0xe9411b81a70a0e 0x141c2c5804c8b1f)) (q (w 0x162e1d28237034e 0x9a22cdcb2d0749 0xd5404b83410516 0x38204bc0ff01a6) (w 0x17bc00b80971a1e 0x1204228846b0be6 0x343c3b18c0c812f 0xe54240853301c2)))) (q (q (q (w 0x163c1918c85075e 0x1343118311061a 0x37430e868b037e 0x1f1c0f883a50b16) (w 0x134c04b83e900ca 0x7bc1ca859b12ae 0xc3464283af074e 0x86406e830f0622)) (q (w 0x69c2c7858b037e 0x133c30e868b0076 0x1340f886230646 0x25e11b83a50a0e) (w 0x1d0a070c1291331 0x1dbc1ad811301ba 0xa24455813b07d2 0x1fd439586cb08d6))) (q (q (w 0x278c032806f0b52 0x2d1443281a7039a 0x188c190803115ca 0xec47a83a5009a) (w 0x37604b861d0d0a 0x86c18882970edd 0x33a42708c3d1852 0x25c0268623093e)) (q (w 0x1dba094c61d0d0a 0x4a430a84810956 0x37407180ed102e 0x13431183210062) (w 0x37630e8685012e 0x1ac439587c50d6d 0x7340d3867f0b52 0x4a41d588168253)))))) (q (q (q (q (q (w 0x232c06e8b4510ca 0xec47a83a51562 0x13459480311212 0x1874342809715ca) (w 0xcc558867a8077 0x259c46d8031009b 0x18742f38c86812f 0x17ac1f440dd967e)) (q (w 0x314c0dfc0550253 0x155c01d83011546 0x12bc3f4876483df 0x3741ce81ef0776) (w 0x47404b8471167e 0x37630e803b11b6 0xc0443f81a71bfd 0x7c63c2876d1212))) (q (q (w 0x25c43288db0076 0x16440df858c8433 0x86465383bb18a6 0x25c238803b0602) (w 0x2e3a0dfc61d11b6 0x23a41f08a51073a 0xec2bb86910bd6 0x236c04b886508e2)) (q (w 0x8e42ae8dd48433 0x13c24687211856 0x24cc3d586f1008a 0x3a44c48939117e) (w 0x1b2c36486cf01e6 0x69c52885011632 0x164c0f9869111d2 0x15dc256842f0432)))) (q (q (q (w 0x11c4484830110fe 0x25c43280330cf6 0xeec01d88db023a 0x25c432803b03e2) (w 0x154c47a861d11b6 0x12ba022c0dd037e 0xec08e804503e2 0x25c43288db08e2)) (q (w 0xc45588ae4808b 0x55a027c61d12ce 0x33fc47488650602 0x129c01d804f0c46) (w 0x28fc094404f808a 0x18743118d31012f 0x1141e6804f167e 0x308a022c03b0602))) (q (q (w 0x232c5fd8cdb075e 0x131c61e404f808a 0x2ad4220849f19d2 0x1f4121876f0b26) (w 0x11f41e6804f00ee 0x11446586231152 0x13640d9818e809f 0x62206ec4e1098e)) (q (w 0x135c52b85150366 0x55406e849f1a3a 0x11040c940dd8902 0xe9c52b80d3187a) (w 0x120424e849f1a3a 0xe9c20a83e082ab 0x3740aa8e8d02af 0x16442c9860f0506))))) (q (q (q (q (w 0x1f403b876f0486 0x1fd40d1875306b6 0xc402788db00fe 0x114465862312ce) (w 0x1b4435441558076 0x12840718139037f 0x12040d1815507b6 0x1f403f876f0fea)) (q (w 0xec08e806500ee 0x13c46d83b71222 0x11446589670062 0x10c0248c1282ab) (w 0x2b9c10485af0d7a 0xc244b1864d03a6 0x24e43b889cd0d82 0x1cac397893313ae))) (q (q (w 0x1d4c1c483610e52 0xb2c180887f0346 0xb143fa4043823a 0x26bc12682ab0086) (w 0x23d4484803b0aee 0xc41128071124e 0x13c46d83b71222 0x232c064815512ce)) (q (w 0xd6c06e4043808a 0x1d4c0558c3d176a 0x2dfc228846b0bd6 0xfa42a088e9034e) (w 0x24007804313a6 0x13c46d861d0076 0x11446589670062 0x17cc453404382aa)))) (q (q (q (w 0xfa41f383af1a7a 0x9341d78dba8093 0x1241e889af1a7a 0x1874038884b0086) (w 0x10e0aa80451196 0x34f41d7889910f5 0x232c42583d10792 0x1240218155008a)) (q (w 0x232c30e80711096 0xe22024c155008a 0x24cc395830919d6 0x6644b1870913ae) (w 0x10c0248d1d102e 0x13c46d811d02aa 0xec4b380310596 0x10e02288cb00e2))) (q (q (w 0x1261808d49064d 0x2cda027c301064d 0x171a055c06f056a 0x161c2fc40c9850e) (w 0xfa41e48c3d0c0e 0x47405587f481bb 0x23a40d3801908d6 0x378438041558a82)) (q (w 0x282c394832b01d6 0x205c0d38a0f1612 0x47426c84e111d2 0xf2415588db187a) (w 0xfa406e83bb079a 0x194c48880c902aa 0xb6408082fd19d2 0x2424180887f009e)))))))) (q (q (q (q (q (q (w 0x10c43280490902 0x188c038892711ea 0xec02288cb0c3a 0x37654a8e52809f) (w 0x1e044f9850510cd 0x1b4436989390e62 0x47409f88170d96 0x69c00c8add097e)) (q (w 0x17e447485d71d1a 0xf6c06480dd19fe 0x4040568ce907be 0x3c425830110fe) (w 0x244402780650902 0x10c43280490ca6 0x249c30e803b0c46 0x13e02288cb00e2))) (q (q (w 0x13842798c291879 0x13c1a98355043a 0x12400783010ca6 0x232c30e86230086) (w 0xbf2024c03b008a 0x2d6a027c2d90202 0x1c4024804f0086 0x12601d80451196)) (q (w 0x32603d80750edd 0x2c3a075c3d10d49 0x212c0758d3d075e 0x3ae02480451196) (w 0x5562528109064d 0x74e223876b11d1 0x55417788170a82 0xf9c1e883c91a7a)))) (q (q (q (w 0x1fd415a884b07d6 0x74c0ed41f190ca 0x76e2a08451187a 0xe9c43287f5056a) (w 0xebc69e83d107d2 0x188c02180eb03e2 0x12401d83010c3a 0x82602288cb1096)) (q (w 0x205c24f8107064d 0x114461e81d308fe 0xe9c43287f5056a 0xebc69e83d107d2) (w 0x188c02180eb03e2 0x12401d83010c3a 0x82402288cb1096 0x2d241cc40eb99fe))) (q (q (w 0xc0424e81550c2a 0x76a0e9c6230076 0x212c1ef81d3082a 0xad402288cb0c3a) (w 0x12407580c90fea 0x2aa0e9c04310ca 0x324c46d811d0346 0x1fd402188650076)) (q (w 0x74c02480eb0192 0x10c055886483a7 0x47406487f50346 0x1dbc0298bfb11b6) (w 0x11446581d3075e 0x10e01d80eb0092 0x69c3a9835b1695 0x31ea022c03b0086))))) (q (q (q (q (w 0x1cc45fa4049864a 0x2ae36586d11272 0xc2064c35d0d7d 0x12602180450092) (w 0x164c075c43907d1 0x259c01841d387ce 0x19a438c8d0683b7 0x12d425c84ff0226)) (q (w 0x10a0f8c5c906c6 0x7c42c942099886 0xc2a0f8c03b079a 0xc0443f830705a6) (w 0x86e23f8ac88433 0x33ea10ecb4916bd 0x8de01d830105ce 0x63a143c45f07d5))) (q (q (w 0x34d20c7c0a106f2 0x52c0c786c715ba 0x234363429781fa 0x822169c18f02d6) (w 0x9a2173c03b0f76 0x285c6b085d70eba 0x1dcc62982d9087a 0x36a4416803b0602)) (q (w 0xf440f743078aae 0x215c00c8c91060e 0x21f430e896705ce 0x2dba173c031164e) (w 0x33fc46641ef83de 0xc2622d8558860f 0x1f52186c1ef0831 0x4f40fd434183de)))) (q (q (q (w 0x1ca43dc86c90e3e 0x47465387010eda 0x5b20fdc47106c6 0x20240d5814b01fa) (w 0x1e941ce841d1c7a 0x15641f0830d0682 0x11ac14481fb0776 0x21641b18af30fce)) (q (w 0x10c34888bd11c2 0x2c9c43e861d12ce 0xc41738307023a 0x664157416d8076) (w 0x4f609e8218855f 0x27e20b6cc4302d9 0x49c29287a516ce 0x12d411b812d825a))) (q (q (w 0xec1808cfb0c2a 0x33bc6f74219879a 0x10c0328ba10f6a 0x1ddc36986e1027e) (w 0x640d385390f02 0x8dc0898d31094e 0x33ec30a84b509fe 0xf344b3803b0602)) (q (w 0xb9c67f821885cf 0x5b6018896702da 0x8661e88b4907cd 0xb9e22e85eb1b69) (w 0xce2186c00d14e1 0xc0403d81b30506 0x1eec3b942838076 0x320c2eb82830e9a)))))) (q (q (q (q (q (w 0x10c01d83010266 0xa0e65788088267 0x13cc09983399c06 0x14c417383eb061a) (w 0xf2459386850086 0x120424c821918a6 0xc0430a847f08fa 0x4ce30e89670076)) (q (w 0x1e943b98bcf0b89 0x12840568a5f05cf 0xb9c1cb43418776 0x36fc10442e78776) (w 0x259c66381130076 0xd564e2820886a7 0xde670188090332 0x13842668d6306a6))) (q (q (w 0xeb4173801709be 0xf341e88341074e 0x258401d83bb0792 0x13841bc43418266) (w 0x36321a9c03b09be 0xe9c1a98017164e 0xd5401d4379815a 0x5a460b43a59c06)) (q (w 0x1f9c0a58c5701ba 0x13d41d281950346 0x187401d830106f2 0x40416c800f0682) (w 0x259c1d68353002e 0x37605683a70c46 0x6442b8127046d 0xde605683ad12ce)))) (q (q (q (w 0x8241d2c363132d 0xeae01d811d034e 0xde21dbc48f08f5 0x336a06ec0dd0756) (w 0x14c263859301d6 0x1d1411b88a904ca 0x259c0f7801910ae 0x4cc1d589610c3a)) (q (w 0x5b467f80dd0682 0x114400940eb8062 0x178a1bcc41503df 0x30a400943ab8366) (w 0xf841f483a700aa 0x3ac3d2835306f2 0x4cc4b0834101ba 0x37667f816d0062))) (q (q (w 0x1a1402183631511 0x2164352803b0fce 0x127c1ca80e307a2 0x187423f889912c2) (w 0x3ae4b388311a92 0x176029805d03a5 0x41c00982890755 0x127424f83a70872)) (q (w 0xc042c885930c2a 0x4ce075805d0076 0x1541f489d303dd 0x2582075c0eb0266) (w 0x3ac62987a50c2a 0x35244b3803b0602 0x4ce1d7815481d7 0x35243d283d101d5))))) (q (q (q (q (w 0xc044b386230266 0x123c10440eb8076 0x4740718cb30d92 0x10e42c641558076) (w 0x127c252861508fe 0x5560aa801883a7 0x7be01d8af71589 0x1fec0f78dcb10ad)) (q (w 0xbd4083892702aa 0x259c22381d301c6 0x8220aac1a70c46 0x74e01d8857107e) (w 0x10c33886730321 0xec0e98019107e 0x164c0d985c912ce 0x14402a8107046e))) (q (q (w 0xa241f4839100a6 0x18744b381551a6e 0xe6c629401981d6 0x188c0998d490032) (w 0x6601d830112ce 0x641e683d105cd 0x33fc06e8d490266 0xec180862302da)) (q (w 0x26a00cc03112ce 0x26e06280bf04fa 0xe9205fc3390075 0x37a06ec11d034e) (w 0xaac4b240df8362 0x4ce009830c81d7 0x201c1b18629101d 0xf54507415591b2)))) (q (q (q (w 0x3a40798bcc82db 0x1bfc1b08d6e83a7 0x8de08a8cb283df 0x1a72115c19b0455) (w 0x25c5f4427d89fe 0xec18083cd1a62 0x321a04bc61d0c46 0xc9c51f861d14f2)) (q (w 0x64171803b0602 0x17ac5b742898c46 0xb7c3ae430d87b2 0xb9c00a823505bf) (w 0xa24186821d07d2 0xc9c51f8e251bd6 0x187404b8d611996 0xb8c18085570c46))) (q (w 0xeda04bc03b0032 0x87605f8155034e 0x10c593803b0436 0x141c2fd42359886) (w 0xa260aa81a7023a 0x8d407180ff0672 0x2c9c01d83bb079a 0x11acc430086))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,16711999540),(15,153933775552517),(20,31132127499066211769253910),(21,7674638256168252850309),(24,1474612),(25,16979255381),(26,13758505093),(29,16711999542),(33,139654688727166),(34,9187518949497022111797),(35,8449599694788139319464),(36,9187518973138468347991),(37,69218862436280206116585609),(38,5839167541),(39,959370086870974611),(43,136901412487222),(45,999908529421893767),(46,1040451373978804359),(48,7342659925882862485639),(56,139649050722388),(68,4612235513110284541984),(74,8117504253867792375965),(75,136904701681888),(76,130302598054029),(77,515044717463179285298995593348),(79,4422080338314117699579800034803847),(82,837764099563708551),(84,1139537711398051893),(85,154489772679200),(86,117111143178387),(91,123622995624126564679286804),(92,108210667240147478122979360),(95,76171514154725015058112608),(96,1153061708313116883),(97,21475205137),(100,32439284269078),(101,31133566480215799031472148),(103,186922681163795),(107,127008962437301),(108,138554371768461),(109,1040455773166428295),(110,69825498636343),(111,9445746396615486447761),(112,69823399128566813185818756),(117,6530426655509198405654),(123,2150183033198901393649530917068821),(125,207993875794555024665588318212),(134,9408979014205906002082),(135,116560313417877),(136,10920940922624901677063),(143,421967749342211455522458759613479662010372),(145,25994340335139282386731012),(148,141303284809864),(150,8523404690980319977568),(153,981900731069595794),(155,140203236384913),(158,6288240255593688089911211581579286),(168,8080498149338322731155),(169,9298010288047657279635),(170,76170222544816553063006263),(171,121510330736838),(173,15436906723),(182,3689731647101267607581),(189,8228238752157111845004),(191,101717040758837),(193,68007870329103000978653317),(199,9408839372927153684625),(206,175924612145169),(207,4686035998008269840401),(212,175928370339857),(218,77380403053827703516528797),(219,6247244621162274576897000062631940),(220,1139528367697264668),(221,1400689311288770615),(223,154489772744724),(227,1387137825308483604),(228,10920940921525658525704),(233,6896281738756178232941160849121286),(234,6004316231099598000573751083728900),(237,16711491636),(241,828761848849604741),(243,1062975419295572101),(245,810742502202318980),(246,1026915284316102788),(247,1000352269719303057132277301289),(248,75264155635162099684991029),(251,14093884498192760496175),(252,17614360242809067532587891706348871684),(253,314474552821451150514035548201),(255,3689691126247949647876),(259,8377363106487111451337596602859560),(260,16711999614),(268,127008761217159),(269,120410818715796),(270,623997043955507355243842101303),(271,8486470664935945076903),(272,1035923583082487942),(273,1035927981531652230),(276,7181353014),(277,7140250064340820585500926894383124),(280,237501021929504),(282,75264155675699447288357011),(283,1261061225668837395),(285,140202833854684),(288,175928370511920),(298,262470492148165809932799000625),(299,38085074311363111413989420),(301,1135024216435089460),(303,1153061709118447799),(306,118211594215559),(308,102266259734690),(312,14020966716627682312237),(313,1724948479425716256),(314,1387168612170965012),(316,1139540462795194525),(317,105016045478050),(318,118211795402847),(320,124830114095222515898785879),(321,8264843976391126679607),(323,112713096372360),(324,623986463087137202691073564692),(326,136903425769556),(329,13208337187768711503919),(331,631416522096983577911708770449),(333,112710479126663),(335,828762948898250902),(338,98966516703367),(339,1026874047126208553),(340,67102983902946036691419280),(343,47834460299286),(355,9482666887117672972423),(359,391842307055550483),(361,42373645526096368761749253812720402577),(367,1017926779175133331),(368,837771247731761301),(370,16020111946448388237721612),(371,571996005891846866384056254519),(373,423386195876282387),(375,995412629462950021),(376,176480810434580),(385,8301823051074750234764),(386,1396149973305188390),(387,136903559741526),(388,123709689479301),(399,123709823770784),(405,1445703312832987143),(407,117112082505861),(408,1117010918779699332),(410,1022421581367271574),(413,1139534965237276850),(414,59244043621148172366184581),(415,311992929939422362203222278210),(419,1139514621251829917),(424,140200551743650),(426,1121523309197320224),(427,1148536114761842854),(428,1720444885033271351),(435,1878070867561734170),(436,314473646274736963223181254703),(437,846777347407683748),(439,1148522920622260386),(440,67102135271651103980306574),(445,1842008532686258180),(447,136354543165644),(453,80273342496835),(454,32040223973969267557703684),(455,1540300898059345987),(457,13134550210372281212969),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(465,140202833838225),(473,8707894651365021622478),(474,1031444175261311109),(476,1026937276964839556),(479,108202698242201285713911815),(481,886463599641382996314285588558),(482,1468229558850871302),(489,1148544913740849359),(491,1035945575865442438),(502,9150584977888808198276),(504,15053020595190753755202),(506,923326993851793540),(508,9371900821290569097248),(509,932334193106534532),(511,1148556458747240655),(512,986377388634980484),(513,127008962781399),(520,1207024624592855044),(521,9371981930071911170222),(523,8744738593318865789014),(524,1026942225304125638),(529,14942254559605991596053),(530,436900846740586551),(532,124834577955048838641868832),(537,886471457437845056170932953120),(538,8043744301370278731862),(541,16711606324),(545,9408807865323961450646),(551,68010010390135471145762948),(553,981899629007347752),(555,1013423728363749521),(561,562979093700968480),(562,923334141616988300),(569,127001042673703),(570,186922681139219),(577,8412278300897062854697),(580,4685896367175616561172),(585,1013431426018943109),(596,886396504000112941366606348311),(600,465552803077886752121695516220811076878354),(601,41542878107970445532528149560772698246),(606,67103426737417438857805974),(610,15237560095721782919194),(612,114859759716414395868110877),(616,55011880739633654970171446),(618,9335083925129450070164),(625,11807303344999421444116),(636,139103322153165),(638,9445867996554876018844),(647,1148548762098712766),(655,1139534415615606868),(660,1148554259388358860),(669,186922815889476),(673,140204712829133),(675,9445881507354093740240),(677,4685909891718528278550),(678,1144014920800567422),(680,572025878663118910),(684,13960265861),(688,23623114832),(689,14056905430107952029764),(691,38387195256953955764576297),(693,3579091735399239286804),(696,572025878663061566),(703,450654305036616310759032102999),(704,153934379515921),(708,846777897163571333),(716,262475026394806660183716544552),(720,1153060607929073883),(721,1144040762948034725),(722,1002816059063748984961822244868),(723,572025878461734967),(724,1878069770868662313),(725,71952842159593967436249659777931689988),(729,32947139744644019507281964),(730,1126026365982359730),(737,9445872497403442348194),(739,1135037413527748780),(743,2576140869556192473976843096408108),(744,1648386740299874350),(750,1153051260939264175),(752,98530332310453589293457414),(754,1144045712428351662),(763,124809201172684),(768,13208422760010325221414),(771,1017935026518900883),(774,1148557008100360354),(784,762603104460553606615871422470),(791,572010485097414688),(792,67103057689934427164221585),(793,188022327394323),(800,1144052860663316666),(805,68725181423645),(807,1441205211233640465),(812,1261055727171272711),(813,14906410433264178503712),(815,16980377696),(819,572024229194088480),(821,9482775003198496850098),(822,1157563659545469103),(823,1157563659545428159),(829,138546787311701),(831,169328347742237),(833,169328750534676),(835,140204444491921),(838,75566055071188231870718099),(842,1751936540138848260),(843,169328750534692),(844,435607954788804544791999896000321881784324),(845,7674566190327542120583),(846,122060220833942),(847,11437445226701668032534),(848,1823994134176776196),(849,311992928758686608703602655273),(850,13288743047),(851,9371909852130196578344),(852,235303877386260),(853,1769972931565568044),(854,140203706269883),(855,3449113),(856,3547445),(857,1126024165952250003),(858,19948751844240868136501252),(862,3318029),(865,1261054628464951318),(866,13208337187768711176199),(867,9408654724793481052317),(870,229256563433492),(872,3514649),(873,3547417),(874,3219739),(876,3318043),(877,3350811),(878,2892061),(881,3547421),(884,14611532850166615097376),(885,12988021090697735307280),(887,3449129),(888,3481897),(889,14906410433264178528288),(890,3547433),(891,15385134030717125541914),(892,14352044320389790793794),(893,194072191344660),(894,14499618272979467206722),(895,1819512527466643500),(896,15237402456538739040278),(897,32038674262801896899411984),(901,16778936483),(902,1031448574247477381),(905,235851754487840),(906,436879403981709334),(908,3137847),(911,3547447),(912,14942340130748496445506),(913,1400686560898859058),(914,118211594346631),(915,80273342496875),(921,3547457),(922,1265563178176782358),(923,563009333559427104),(924,3252551),(925,3468379745756368781332),(927,169881056821280),(928,76473265944715673285705885),(930,756685010740740136),(931,1026900988382969956),(932,14610298737421724516418),(933,954843394345042004),(934,1134987379439861884),(935,32039854998555396720312336),(940,229256563695636),(941,2629913),(943,1787965337157812228),(945,117110270566547),(947,3449175),(948,3837386685926659776553),(951,1143994578694602878),(953,963850593599782998),(954,819735405523927094),(957,3210116313280856645670),(958,76169374120719644240347284),(959,1035908187637710950),(962,139654687866976),(963,3449189),(964,3481957),(966,828762948696006679),(968,314473646274736963220564008998),(969,139103590686896),(971,2941237),(973,102266460979345),(974,9408839379524223475862),(975,490947339595644932),(976,72241804080033096134967464),(978,1008886589873487968),(980,1441221706256932893),(982,657604719426961424),(983,1040432681274671254),(984,9335065928322052685958),(985,15369781453),(986,140202431144134),(987,6247244621162274576897001472032774),(989,572025878663061559),(990,125909182619784),(996,136354073264332),(999,1153045214430683343),(1001,85771570913308),(1002,1026937277233332422),(1003,125909181988997),(1005,11843381705806361255968),(1007,1031437027898433672),(1008,1013428127954239645),(1013,1144052860663341242),(1014,9335034403677772824780),(1015,841825221755424061253048385540),(1019,122060220588167),(1020,1724912745834659862),(1022,12545173125540526399508),(1025,77380661366792630117408930),(1029,4686022494356415168544),(1030,1720444885033402462),(1031,563017030140674077),(1032,194069506990109),(1037,1071971074282225837),(1038,7674624745370176069774),(1039,1130525566690705558),(1041,1148541615004549255),(1042,9408969982265559056532),(1043,68725181407252),(1044,118211795779732),(1045,16912449632),(1047,1153045213960839328),(1049,936844940499099788),(1050,124809469681862),(1051,140754603163823),(1052,981893583572369541),(1053,64382089111547529435299997),(1054,1153060607929049303),(1055,572017632325853239),(1058,9150544413602230616196),(1060,1013406683718885509),(1065,8523220015354763034774),(1071,1842020080779714564),(1075,7708187255893969360900892949757981),(1076,4612122919271846412320),(1077,139103590588564),(1078,1148541614333493405),(1079,96721740135360661652807709),(1080,1139541562978214096),(1081,2287643992259769401364),(1082,1139534415682732237),(1083,208915598770235),(1084,9408969982263881269300),(1086,138552828133500),(1087,1491011),(1088,67102135271651103778979985),(1095,855784546662424726),(1100,120960977641668),(1102,2576128492272046993798201084141572),(1104,32039670540121858879045636),(1106,1153060607593193645),(1109,21475631166),(1110,1139547059999326365),(1112,136349240836228),(1114,69827377766455),(1116,1787965339640979460),(1119,1878069770868924493),(1122,423386199433338900),(1129,194069506818053),(1130,123709756727446),(1137,1819524075560099884),(1142,140202431127709),(1143,15385147574503235821645),(1147,129757741752484),(1148,1031445275242373253),(1153,1261055727171174407),(1155,1842008535035191302),(1157,9408979010358152020125),(1161,436900843049107464),(1162,154487894032416),(1163,855785096552554646),(1164,6936804533563372576901),(1165,1720444885033271358),(1166,1540282755446382614),(1167,14698602643),(1168,1261054627055542277),(1169,122113314269300154060636204),(1170,3416421),(1171,127008962683044),(1172,3800452665380647993351),(1173,169330495414325),(1174,169330495381557),(1175,9445881514500583710918),(1176,3383639),(1177,3383607),(1178,136905104081092),(1179,2287643992258695577620),(1180,3416445),(1181,62870636653085369849487496),(1182,37783433323428041827393568),(1183,391847256133115924),(1184,139102919499972),(1185,1261055728110796820),(1186,188022797295635),(1187,391843407708028948),(1188,12986944728737727643665),(1189,631418941572030871145016434838),(1190,3468379728164182736916),(1191,29319919505397767626555414),(1192,138003474981012),(1193,423386197285666835),(1194,186922815889428),(1195,3383679),(1196,824256600089084054),(1197,6936791011218812985484),(1198,123709488226454),(1199,117112082432133),(1200,117112082702469),(1204,13208364209916567396422),(1205,423386199433068564),(1206,828762948898177174),(1207,2531613),(1208,25568870432),(1209,140754199961781),(1210,3579091736498884837398),(1211,421967749342159459622661963987299036446724),(1212,9445881510652762488994),(1213,436896996302168093),(1214,3449141),(1215,140202162667670),(1216,7932847631706153353351),(1217,38387195184879868917915677),(1218,1148519072331514006),(1219,1148519072331612310),(1220,3416405),(1221,1765480330611507246),(1222,10330613578273650974737),(1223,3579091736498885148704),(1224,3514721),(1225,53332622688288),(1226,1013430876867526816),(1228,127008023134358),(1229,3449173),(1230,25692699239101327122530316),(1231,7932987261437885997188),(1232,115465033918161135642271766),(1233,123709354033357),(1234,1139547059999383758),(1235,14899929223),(1236,17114521735),(1237,1148554258851471495),(1240,4685720720192743718944),(1241,123709353992340),(1242,1860020734655873062),(1243,140752589652128),(1244,1387155418165714980),(1245,572025875709853725),(1246,3514653),(1247,262470492037476332793191841836),(1248,846777897163399315),(1249,959370087072440467),(1250,69827377422368),(1251,968383332164452484),(1252,21542969466),(1253,3468379728164182794262),(1255,1153060608197550268),(1256,1126023616599310493),(1258,105015844151461),(1259,3416373),(1260,1153060606586618013),(1261,631415919036265032420110344324),(1262,140203236532443),(1263,123709353599109),(1264,14430126215),(1265,238710573607583752),(1266,1148557009844887733),(1267,25502392411),(1268,3514709),(1269,3383655),(1270,114363102429319),(1271,8191322743814277611670),(1272,77380661308241984993198242),(1273,193520556818461),(1274,1153061706232332450),(1275,1144045712428294318),(1277,855785096552194183),(1278,15237582613719651172374),(1279,572013784035156023),(1280,1265541735216627734),(1281,3121461),(1282,563017027187785757),(1283,20737663098),(1284,563017027187671060),(1286,96723548317138181417263136),(1287,21475229725),(1289,25502408829),(1291,127008962420909),(1292,117111746961556),(1293,8523364153084907806882),(1294,1531279404348096589),(1295,32040113279987428408877073),(1296,4686036001304187674665),(1297,1396185707164614694),(1298,186923755413509),(1299,14093884498193632993367),(1300,69827377479712),(1302,2629929),(1303,8449568151446926557316),(1304,125909249728676),(1306,1261037035473600517),(1307,13758922888),(1308,14295867528),(1309,274854729019115366590001463342),(1310,1724930340168548422),(1312,53803323994527483543601180),(1313,819740899793092629),(1314,8449437548707872874653),(1315,1139514621721690274),(1316,1270064574820999191),(1317,27985420410),(1318,563017030140936224),(1319,563017030140821536),(1321,32040297760945562395926534),(1322,828762948898160788),(1323,810733704968315012),(1324,139102919516317),(1325,139103590695117),(1326,1441221703438303264),(1328,9408978992213727133853),(1329,13134545706772720951337),(1330,7637681711578803675270),(1332,828762948898046100),(1333,940931148534549566186618109984),(1335,186922815889437),(1337,9445872477612233072813),(1339,1860038328989663302),(1341,7674638264415596716168),(1343,1396185707164639270),(1344,139104865665236),(1345,1531270608053510173),(1346,3579091736499086163988),(1347,140754602909886),(1348,34087612088337),(1349,279252317310812180),(1350,9445804942310728138925),(1351,31433584114148782228250632),(1352,9445881522749269713084),(1353,9445868003702574022860),(1355,1148555905367113890),(1356,176480005865580),(1357,563017030878756896),(1358,990909029768470675),(1359,16711950520),(1360,1441221702901375008),(1362,196271215165548),(1363,14698602646),(1365,572025877857714196),(1366,69219341839917903522734100),(1367,1711554783766814740),(1368,8389304373),(1369,127008694296791),(1371,16644784337),(1372,140751247114413),(1373,1261061224729329681),(1375,115457101795687044351639596),(1376,118210789040275),(1377,1117010917370028164),(1378,10330613578273650876436),(1379,15385147574503101579341),(1381,1261030437799829509),(1382,846777897297813668),(1383,140754602958993),(1384,27985436797),(1385,1121496924677243028),(1386,810740300292726824),(1387,1783483730447679532),(1388,779210707002597512),(1389,186923084324932),(1390,851279847053607069),(1391,21542969452),(1392,67103315912816914985099409),(1393,229256563695684),(1394,141303955308668),(1396,3209981195944441675784),(1397,62870636630565721706995752),(1398,10957834409676634619940),(1399,828761849185280148),(1400,1121499673590669476),(1401,34087612104721),(1402,9334908288592877338781),(1403,154487893917728),(1404,1121500773102297238),(1406,140204712927439),(1407,115465033918169381509677135),(1408,2287643984012358369288),(1409,3210116319877456437268),(1410,1265558230038773780),(1411,53332622573600),(1412,563005481778749472),(1413,14508622639546173476732936),(1416,1148555359906676919),(1417,257522661627167870578587910151),(1418,3726634145196720521235),(1419,1261038134985228295),(1420,382851050450894868),(1421,1148554806459539606),(1422,1148555359906652350),(1423,140203706245310),(1424,175924880678944),(1425,119859921879173),(1426,136348636086288),(1427,2072825),(1428,16711606453),(1429,8449568166842706763911),(1431,140203236532407),(1432,15369674915),(1434,314470321470415540720478142508),(1436,986405429537308807),(1437,118208439771199),(1438,140752589545632),(1440,114358336675909),(1441,846777897163235461),(1442,16711606441),(1443,140204712960188),(1446,1153061707440324783),(1447,1148541614467629206),(1448,4685896367175616430100),(1449,13960249479),(1450,8449437547608159715461),(1451,136901412946088),(1452,1153060608197230779),(1453,136901278629943),(1454,855784546461073543),(1456,8301827554674377588872),(1457,66497856797758229383905413),(1458,1071978770998018193),(1459,14631444613),(1460,6494006103054195196039),(1461,116558702747783),(1462,1121500773102297223),(1464,1720444885033402430),(1465,9445881505702812680354),(1466,9445881505701738938530),(1467,34087008124948),(1468,4686035998008270110752),(1469,118209647976595),(1470,1148557007630278818),(1472,210562987048992),(1473,4685909895568832315421),(1474,1585336894333083680),(1475,170428463505427),(1476,38386973864499874327953428),(1478,1013431976714281105),(1480,936856487049109669),(1481,1022435323047624836),(1482,990910129817165981),(1483,572025878663118880),(1484,11400650846885391155222),(1486,1139527817807437981),(1487,1040435979809603719),(1488,140202162667727),(1489,9445881522749135560887),(1490,136354408882380),(1491,1117010919182401686),(1492,1139547059596730551),(1493,1139536614907093149),(1494,122060220809239),(1495,1121527164602957950),(1496,7674638256169058181253),(1497,125908376912020),(1499,25503432811),(1500,25502392427),(1501,7707627648060377677519267037806658),(1502,118211393142934),(1503,25502392379),(1504,9445881514501657575622),(1505,136353871487108),(1506,1720444884831576111),(1507,1148554810150936802),(1508,572010484828921909),(1509,118211594469559),(1512,140204712845519),(1513,1153061709319749815),(1514,15504023759),(1515,1396146124343336982),(1516,11843278096073809510408),(1517,968378385838825650),(1518,1261054627659644933),(1519,841831266974903526344485814276),(1520,127008761372838),(1522,1144014372185038888),(1523,210015244607582),(1525,140203236540631),(1526,1148541614467727558),(1527,1711436586065633325),(1528,175930383753248),(1529,108312969494662),(1530,1711543788650209312),(1531,1148555359436914878),(1532,10920940921525859852293),(1534,140204712886460),(1535,117111747141780),(1536,1040432131183337622),(1537,1153061707238965410),(1538,68916594074378699415814276),(1539,968378385771675814),(1540,2988723844902211919876),(1541,4685968444562810036279),(1542,76170591758968490734878868),(1543,16980418723),(1544,563017030878871584),(1546,122408425186410819356295234),(1547,932341890627543180),(1548,119688342092277903713206338),(1549,981902929958592674),(1550,14021056788617746849869),(1551,269902968788186869195566759980),(1552,1144052860663316671),(1554,1720444885033271343),(1555,4612167960768899620905),(1556,15503843494),(1557,1819512527466668073),(1559,140204712566957),(1561,9150521906049991196817),(1562,1116972981131706408),(1563,1396163716931960851),(1564,31434358890913976117501960),(1565,28992069757),(1567,103065538357658600845492244),(1568,120960709206164),(1569,2089209),(1570,968375087236792383),(1571,1148536114828992693),(1573,1585320400316006417),(1575,1130504673687797908),(1576,8523395679381877997718),(1578,1035950524204638342),(1580,936857586560737447),(1581,841883855432524203454439358484),(1582,562984041973022742),(1583,1148555359436914863),(1584,118211795656837),(1585,114362967720069),(1587,208915598770267),(1589,123709488226487),(1590,14430126287),(1592,125907840303268),(1593,21475172369),(1595,118211459817607),(1596,1769950940997263366),(1597,17114800312),(1598,104465954168995),(1599,4612122919274128080918),(1600,125909249466541),(1601,1121527164602957921),(1604,6457112614906776092808),(1605,118211795796118),(1606,7859128219301800099880),(1607,69520245219352135872135336),(1609,127008023118020),(1610,120960709206212),(1612,125909182669013),(1613,1035925232349929606),(1614,140753327890608),(1615,8449437547608159789189),(1617,436899197472735254),(1618,140752589668512),(1619,1540278906820018231),(1620,1126026915805282482),(1621,169328482099220),(1622,120960574963845),(1623,69827377422365),(1624,193520556703773),(1626,186922681532445),(1627,1531393203801333780),(1628,1139511872942481555),(1629,262474421489161483201370275844),(1630,1387155418165714973),(1631,140754602934447),(1632,140752589668572),(1633,120960574529669),(1634,1013431976714698897),(1636,15503769763),(1637,15503999183),(1638,140203236540623),(1640,1153061707440578750),(1641,125908377288852),(1642,1387155418031472669),(1643,8449559153044570308740),(1644,1153061708313141438),(1645,127008023019656),(1646,140754602811582),(1647,9335178530960543547549),(1648,123709823836317),(1649,1013431426018992285),(1650,9445746397714998100125),(1651,176477321068573),(1652,117112082899092),(1654,279253416822439958),(1655,127008023093384),(1656,1720444884832075831),(1657,17114800353),(1658,1013431975707672733),(1659,122060220809351),(1660,563017030140936221),(1662,1040453574143393927),(1663,2040033),(1664,139103590695076),(1666,1396185707164614678),(1667,1396185707164639254),(1668,1616862088905768998),(1669,139102651064525),(1670,13893140616),(1672,14430101639),(1673,21475344413),(1674,15101255815),(1675,2150170653798176453410861072367660),(1676,279253417023766550),(1677,8302034749398522790045),(1678,120960574529683),(1679,9445804952206936891567),(1681,153933574225940),(1682,1824004582758588422),(1683,130857387614374),(1684,1013431975909367965),(1685,7563957791726800871560),(1686,1396185709312139317),(1687,8707854109071897763973),(1689,9445881507354093674656),(1691,125908377272518),(1692,125908511531215),(1693,175928370511901),(1694,729663413110751364),(1696,1013427028241186973),(1697,15101100168),(1698,1148518522240155798),(1699,14021065795817135718422),(1700,120960574726291),(1701,959381083127947397),(1702,1067478470241157318),(1703,1261061224729313297),(1704,571987392802979862),(1705,981901280825409620),(1706,9408654726442077364369),(1707,8301958157414907936913),(1708,1135006070466060309),(1709,1076486769141743812),(1712,15504023757),(1713,959366236768223379),(1714,15827756821937528242205),(1716,983009019209995691255138590738),(1717,1387137825576951828),(1718,896314743211597958),(1720,828762948495523990),(1721,140203236565207),(1723,136351858475049),(1724,122060220211335),(1725,125908511531156),(1727,1121523315975774305),(1728,2576128491667288936085707345477676),(1729,1387164214124421140),(1730,117111277027461),(1731,382840056744132640),(1734,1135030266232430748),(1735,130855843766437),(1737,1008926177124515936),(1738,1010197459362780702218998349890),(1739,262470492037476332790507159556),(1740,14906410421715883860000),(1741,1022632168259496368033604354070),(1742,115154243070420634778779670),(1743,122060220588179),(1745,127008023134355),(1746,1117016417478811854),(1747,116558701961237),(1748,125909249466501),(1749,119687567288493311217205314),(1750,563009330270674961),(1751,1153035866635477154),(1753,1387164214124453908),(1756,5132068671078403787905528015323292),(1758,8191210155471317213326),(1760,631425591512791666821495521437),(1761,1153045214363517085),(1763,572025878663061536),(1764,69827377766487),(1766,1139536613564719249),(1768,9445881505702342918306),(1769,139103590449316),(1771,1035923583082487951),(1773,140203236565158),(1774,1585320401457242129),(1775,855785096552431751),(1776,1819512527802261548),(1778,1017936126030790834),(1780,8781663611061588770958),(1782,25503309949),(1783,981897982156013608),(1784,15089819494550314606613),(1785,13134568225872583925796),(1786,123622995615119366364069896),(1787,125909249327237),(1788,59243416400319521383055493),(1791,1072088113765475416817134805024),(1792,3837138962656239206417),(1793,138555176222816),(1795,1261025489326317575),(1797,1031427681043259561),(1798,105015642783906),(1799,1121496924677128340),(1800,1153061707440685213),(1801,1387164214124494893),(1803,1585320401456783381),(1804,557140121105158535093331165341),(1806,10367642179909597126688),(1807,1008906931979452512),(1808,1842018981268070406),(1809,1387168612171005997),(1813,136351724003460),(1814,136349911523349),(1815,1148555360644874430),(1816,1144000075715485717),(1817,136904298651817),(1818,101717107875892),(1819,9150287691929185067090),(1820,127008761045158),(1821,1117016417478754461),(1826,140204377366732),(1828,170979897286676),(1830,2150175607069896720337864199553028),(1831,1873531533537984534),(1832,153940821983252),(1835,255044968012293734397450125334),(1837,671106171855872082),(1838,235303877951596),(1839,136904298971296),(1840,5054687129612434276374),(1844,15369609380),(1845,1148554259522642124),(1848,1035945575193837702),(1851,1116979029653635204),(1854,4685909891720541372436),(1858,1139547060267884750),(1860,1139536614907412644),(1868,936844940499099784),(1872,123155772080161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16342c882430251 0xec1808327046a 0x188c30e801905c6 0x8d607f821a8253) (w 0x2404b81290771 0xb843034009802e 0xec180849d0942 0x2332094c4870c46)) (q (w 0x22ea170c8bd009a 0xec0218ab1107e 0xc3600c8b2710fa 0x11419ccab11175) (w 0x6443e830d0cc2 0x90c66d430d964e 0x35fc186434197c2 0xc9c1a0830d85c2))) (q (q (w 0x64171803b0602 0x5c16f80090252 0x17ac3ea40098c46 0xf3418641298b1a) (w 0x6430e80970252 0x320c05f80428253 0x11fc19785eb178e 0x1f400683af07d6)) (q (w 0x2c9c1e683d105ce 0xc0419380090c3a 0x188c00c82e30076 0x361469e40bf8252) (w 0x33242c882150486 0x241938129017e 0x64171803b0602 0x62004cccb0c46)))) (q (q (q (w 0xce400c40bf861a 0x122094cb2710fa 0xc0417083270f76 0x188c01d801905c6) (w 0x1260948b2710fa 0x354a094c5251b25 0x39441f342df8a4a 0x15ac3c0839d0da6)) (q (w 0x4a416f80f50a6a 0x44c27f8447086e 0xf344cc84b50faa 0x185404b80190092) (w 0x90c19340978012 0x110421b859307d2 0xec00c82e30602 0x4a61e684b50c46))) (q (q (w 0x3441ca826503e1 0x10c6208c95195a 0x4a42fb87b5098e 0x641e68999096a) (w 0xb1a094c6150386 0x1874311803b0602 0x8720f8c01905c6 0x876593803b09c2)) (q (w 0x8d414187bb02a9 0x87424e8cad072a 0x7c41048b270076 0x4a430a81c30bee) (w 0x31620aac009012e 0xc9c1e48c2908a2 0x64171803b0602 0x1120aac1550c46))))) (q (q (q (q (w 0x380c46c811d0a96 0x2404b812902aa 0x2659380190076 0xf34144804511b1) (w 0x38c0ab84f30776 0xec00c8ce9093a 0x241d38b271c06 0x172441f8044812f)) (q (w 0x185423e8c8311b2 0x380c00c803b012e 0x18546d14045964e 0x1f403b8be107ea) (w 0x11443e8cef0486 0x2c9c42380090c46 0xb8c01d830116ae 0x105464940458032))) (q (q (w 0x33ba04bc3a7192a 0x10a094cbe10486 0x3fc06a82890cd6 0xeec2408ce901c6) (w 0x90c03e859105ce 0x320c30e8b270076 0x4a405f83a70432 0xe9c51b80090c46)) (q (w 0x188c0048129017e 0xeec14482088087 0x1274071815709e6 0xec1d3809719d2) (w 0x2e4a04bc009164e 0x33bc4cc807d00ee 0x2430a80970092 0x6ec68340438086)))) (q (q (q (w 0x1fc14340978c52 0xec04b8208817f 0x17245d741558032 0x68c676815506c6) (w 0xb841d380bf0fce 0x11400480190596 0xec02188cd023a 0x554094862282ab)) (q (w 0x4b425a41298012 0x185402183cd1332 0x68c1aa41298252 0x1241d380bf0fce) (w 0x2401d80430252 0x2d6c01d4009808a 0x33fc004801905c6 0x191c5018caa8013))) (q (q (w 0x388c323401981da 0x10e19280308077 0x3272022c6291535 0x27dc14e82590b8e) (w 0x12623387d51526 0x12da05fc4e91a39 0x3462094c485024e 0x6643e9412d86c6)) (q (w 0xb2c1b18a8a82ab 0xea45c88e6882af 0x13b406f41bb88ba 0x70e27a8cc281bf) (w 0x127a0f3c27f03cd 0x7c631b84df0966 0xc2104c79b0055 0xcdc320421996fa)))))) (q (q (q (q (q (w 0x16e02d83d6843b 0x2a7211ac0e31589 0x1624018426589e6 0xa1e101830a8507) (w 0xc22144cdf107e1 0x279c53542c79566 0xb86083803085bf 0x19da173c46110e9)) (q (w 0x300a186c5db1a3e 0x19042da43258a5a 0xc7410f82631cd2 0xbb417481c50592) (w 0x2d441ad8c3b0d62 0x213c097869d09fe 0x21941fb800902ae 0x33a407188631886))) (q (q (w 0x215210fc1a708fa 0x87e431821f1562 0x21945948be51451 0x87c01881a71886) (w 0x2c6c353421f90c6 0x27cc193c84f0226 0x1abc4c88ac50276 0xcbe42b872d0e62)) (q (w 0x26fc3c0850513e5 0x8d465186d30156 0x2db4427811d06ba 0xe0c1c4835b051e) (w 0x32343fd81a7065e 0x217442880e3020e 0x1fea083c03110ae 0x101408389f31432)))) (q (q (q (w 0x474707884e846b 0x2514258432f8226 0x1e043bb86d31262 0xcbc651885d046a) (w 0x216c0188405020e 0x8d642b81a70012 0x20941c1835b1c5d 0x13fc35381a71432)) (q (w 0x218c2028107046a 0x286219bc21f0062 0x87c4318405020e 0x1a141358b728683) (w 0x1fec689835b1bc2 0xcdc190884f0682 0x13fc35385050e42 0x69c1978ca3046a))) (q (q (w 0x215c40c885d10a2 0x101410f81070062 0x32ec6a3423590c6 0x101442e87fb01ca) (w 0x69c004885b1946 0x286410f885710c6 0x69c197813b003e 0x1cb449889390d5e)) (q (w 0x41c11a87290e56 0x215c20288630062 0x743af4107843e 0x58408d81171b56) (w 0x26f409d814113e6 0x1b3435486cb0ef2 0x114c575423581da 0x21443af806b0fb2))))) (q (q (q (q (w 0x23c0d5869a866f 0x14f422380b50fb2 0x214415583371b56 0xfc1fb840510ba) (w 0x1caa1a0c065022e 0xb3456b43538d9a 0x1e0435882e91ad6 0xaac1478341066e)) (q (w 0xfdc1a988ab0712 0x10140d382350ff6 0x45c01f885110ba 0x1d140df813b0282) (w 0x2864071810501fe 0x21440d382350ff6 0x218c083840510ba 0x219201fc21f10ae))) (q (q (w 0x1132082cdc71886 0x1ddc09f856100ce 0x1db449887510da6 0x36ac3af84af0dfa) (w 0x3cc0748cbb0a0a 0xcbc58c8ca312ea 0x217442881a715aa 0x11c4004885b080a)) (q (w 0x215c01f885510c6 0xc9c29c4107843e 0x69c56a813b1286 0x26243bc87610da6) (w 0x41c071885712aa 0x218c10f803f10aa 0x41e57c8030807f 0x58e0c981630321)))) (q (q (q (w 0x2a9c6f78c1b1779 0x2714432421f9032 0x87c097884f1886 0xfe01f8863034e) (w 0x293210fc2d90061 0x41442b42358c56 0x16bc2258736820b 0xb663428cdc859b)) (q (w 0x218c01f81a70209 0x4161bb8a86807f 0xc9e3b087c5155d 0xcbe19386e302c1) (w 0xc219bc3490061 0xbdc01841d783ae 0xbee17d803085ef 0xc20f1c1e30061))) (q (q (w 0xbe40184341922e 0xc86190803085f3 0xc217ec2fd0061 0x256c01842ff85fe) (w 0xd4e48c80308693 0xc2085c2e30215 0x3f401841038206 0x406080803081fb)) (q (w 0xc2084c1090061 0x77401842f585ea 0xb5616a803083bb 0xc216bc2d70061) (w 0xd1401843438686 0x77e0ef8030868b 0xc20f2c1e50061 0xb8c19641e983d2))))))) (q (q (q (q (q (q (w 0xca61718328865b 0xc20f5c2e303d5 0xd3401842f385e6 0xd2e1a58030869b) (w 0xc21aacacd0061 0x29a4018437995e2 0xe9656e80308723 0xc21d5cad30061)) (q (w 0x2d0c01843b792e6 0xf66539803087ab 0xc21edcaef0061 0x291c01843df8efa) (w 0xa7e14f803087ef 0xc220ecb550061 0x2dec0184437973a 0x110661780308873))) (q (q (w 0xc2229c9610061 0x311c018445b9076 0x11ee5ca803088c3 0xc2243ca450061) (w 0x358c018448f993e 0x12861718cd68933 0xc2255cc610061 0x355401844b194aa)) (q (w 0x12d645280308967 0x43a267cbab0061 0xdac018410f85c6 0x134e447803086d7) (w 0xc226bc6c70061 0x382c01845319382 0x15064f280308a6b 0xc22a5ccb90061)))) (q (q (q (w 0xb8c054456b9b52 0x43608680308153 0x295a2c3c5c30061 0x3524018458985c6) (w 0x2b605680308b17 0x35622c6c9c30061 0xcf4018458f85c6 0x166e6408030867b)) (q (w 0x2ce226ac4d50061 0xb8c15245b585c6 0x35e06b8030854b 0xc22e1c96d0061) (w 0xb8c02345c5989e 0x12e171804a808f 0x28ba027c04f0061 0x285c01842e385c6))) (q (q (w 0xa5e14b80308b8f 0x2302018c2d30061 0x37da169c8c70012 0x4943b945d58aae) (w 0xd0c17e45e38256 0x63c1d245f385ae 0x330c42240318062 0x17ee23e8ba0831f)) (q (w 0x35a231fc0e505d5 0x18fe31f88af122a 0x268a323c60319f1 0x32b42c4466988fa) (w 0x22c2335c47d0d3a 0x235400b467199fe 0x34633480d112ba 0x19ac68a84ab0ce1))))) (q (q (q (q (w 0x1f82068c0d10a36 0x11f424f80d108ce 0x5c093895c81a3 0x49e06884e509b2) (w 0x126c1f18d7914c9 0x126c4af83fa8937 0x345442183c708fa 0x33fc233812701a2)) (q (w 0x34467f8da50a2e 0x39a446a800c81a3 0x306a093c7d7005e 0x339224dc4db09d6) (w 0x148c33a4669835a 0xcc33d45238c76 0x275c4c48cb68cd7 0x19de62188da8ce7))) (q (q (w 0x1f942358d5b1b1d 0xbb44eb872b18e6 0x19ee42b81c503d6 0xeec113822f0b05) (w 0xe243588d3705da 0x1cac3c787c50bde 0x194446c86cd0c9a 0x28c42ba85530b5a)) (q (w 0x22ec1d6800911a2 0x89c01b867a844f 0x187442b800901c6 0xbb645d83ad008e) (w 0x2ecc003802f1ce1 0xeb400482ed05c6 0xf2c69b42ed9176 0x1dcc20f801308a2)))) (q (q (q (w 0x185423f81e90ade 0x2b46698bb3094a 0x283220fc8bb075a 0x127432888d915be) (w 0x15d430a861d0b5a 0xc8417a88851462 0xb8440381990c46 0x107e45d83ad083e)) (q (w 0x69c4038d411199 0x185424e82270332 0x22ec1d6861d1462 0x2d146558884844f) (w 0x89c3e288570d62 0x127432888d90c9a 0x15d430a861d0b5a 0x89e45d83ad1462))) (q (q (w 0xf9c2da84150869 0x241238e7107d6 0x13a440344358c46 0xbb40d38199119a) (w 0xeb4176c4351176 0x10d607182271176 0xfac1f384170add 0x226424e82470c2a)) (q (w 0x38c1138435008e 0x11e45d83ad0c46 0x11c5d982ed0949 0x11e20f88bb075a) (w 0x1e443028d090c01 0xbb663d88da844f 0xeca20bc41509f5 0xece27d85f70b6e)))))) (q (q (q (q (q (w 0x204c3f88507033d 0x19d430e890f121a 0x67e23585e90bde 0x204c448819b15d1) (w 0x91c11f86230632 0x1940cf88f7038a 0x122c02388d6833f 0x23a44e28886808f)) (q (w 0x1f9c6218b45032e 0x67c47288e71012 0x12ec2358467008e 0x42c040858901aa) (w 0x137c2658cd3005a 0x11441d9847f098e 0xf8420a846708d6 0xeca023c3ad07ce))) (q (q (w 0x34e41d68d0b1282 0x65e2a2818a81ab 0x2ee2a780bb0bf9 0x1f4016804b19a5) (w 0x9140f5404b875a 0x640978890833f 0x2434409890f0c52 0x17a42f7861d0a46)) (q (w 0xfac2ba869d0b5a 0xeb401680371646 0x162425b40199af6 0x6623e8d7b0032) (w 0x8fe73481c51375 0x122c11f852d00e1 0x35426384fb1cd2 0x6ec0f5423f81a2)))) (q (q (q (w 0x39a462186230b46 0x243411f88128377 0x39a41f5802f0376 0x6426384fb082e) (w 0xeb406883cd01aa 0x35841eb4019808e 0x1f146f640d587e6 0x19fc12286b10bf2)) (q (w 0x12c21e8d8f03d6 0xeb473883d707ba 0x7144098019008e 0x35b465441bb921a) (w 0xecc23f84cb19a6 0x3540dd83c91b4a 0x17e206ac019008e 0x10f47388d8f033e))) (q (q (w 0x26940548ab7006e 0x3544a0886b0b6e 0x6446b8047075a 0x114401890e806f) (w 0x2042d682ab0be2 0x6640cb85fd0176 0x334c1cb858901a6 0x12c21f8d8d087a)) (q (w 0xf5c486861507ba 0x28c42ba8e7118aa 0x204c01b89271ba6 0x6402383ad1662) (w 0x16dc34585f4806f 0xf7421e8cff1b1a 0xdc0048e7107ae 0x661d680470032))))) (q (q (q (q (w 0x1dc3d987bd09f5 0x334c43582e30c2a 0x6400382a50b6a 0x1c340854019875a) (w 0x127425286150902 0x4a00cc3ad0032 0xe643d980771a1a 0x347430a847f0942)) (q (w 0xeb4598849d11f2 0x114459540378032 0x120409984a10732 0x27b2023c3ad1662) (w 0x22c2069c01308a2 0x17bc04082470c4a 0xf84518856f08d6 0x3fc1cb839b07ce))) (q (q (w 0x34c598804719a6 0x6401b84f309c2 0x12c5914047875a 0x6401b84e1008e) (w 0x15ac1fd4019875a 0x86c30a813301a6 0x2cc41708a1919a6 0xde1d68019015a)) (q (w 0xf8424e84670765 0xe5c1fa83fb0732 0xeb400c80ad1662 0x11745a94047806e) (w 0x1854229404b81a6 0x12c02340d38ad6 0x11e00c80d3075a 0xff401b81b300b5)))) (q (q (q (w 0x2d4c23584cd1932 0x34c2008cf70aae 0x127426380ad1662 0x11c23f83ad0032) (w 0x17bc17a85748097 0x62a02dc61d0c46 0x2bdc6a740d5832a 0x23943f880d50317)) (q (w 0xf9c0298051186a 0x38c64c805b0096 0x127426684c719a6 0x2d4c235844708fe) (w 0x2cc406980470802 0x12e1d68019015a 0x1fc4430819b0315 0x17bc312881311ca))) (q (q (w 0x28c42b781df05ea 0x2d4c223846b0096 0x11fc2008cd301c6 0xdc06980471932) (w 0xeb45988019015a 0x120423f81328033 0x11e399819c806f 0x12e54385e71639)) (q (w 0xf9402a80530639 0x16e02f806080a3 0x17e2dd81e50ae9 0x19f2030c9ff11f9) (w 0x14bc28740d38bce 0x31542ec850e81ab 0x14602d80508267 0x23ea099c13307ad)))))))) (q (q (q (q (q (q (q (w 0x62e0f981fd1bb6 0x65e32985dd07ed 0x2de05b8659120d 0x255c49885071341) (w 0x6b42338d1a833f 0x8fe3448cd08377 0xbf2122ce1705d1 0x33fc430424783ca)) (q (w 0x2184593803e854b 0x161201fc2a510b2 0x146c66042a58f2e 0x40c0ba42e38d1e) (w 0x1a3c66043ad8116 0x18dc3d984bc8767 0x18a1ebc60f0c22 0x339c3d44063814e))) (q (q (w 0x125c2038c5a814f 0xb7e21582de87bb 0x16f44ec830d068d 0x17441e143e788ba) (w 0xb8a1e1c73d0f46 0x1764497441789de 0x2d41c4441f9836 0x3bc58140b38166)) (q (w 0x281c66a443588e2 0x27a424a860b0c06 0x1aec208443d8d52 0x28d4350865a887f) (w 0x1e403988b08903 0x85c4ac4073807e 0x14d401f40798262 0x1276092831c892b)))) (q (q (q (w 0xed600683b518e1 0x2c62250c3cd17d9 0x1b44f144a58c16 0x44424044c781e2) (w 0x132e39986d30dea 0x2ddc1cf83a11139 0x3e607c843c873f 0x377221ecb2711ad)) (q (w 0x94401f44cd8a12 0x77e0ef803e84a3 0x3a64259893b09ad 0x2fac1e6883489df) (w 0x14d62eb8d268a5f 0x11f468581f11835 0x27473b41f1879e 0x293a2a2c191031a))) (q (q (w 0x82c1d2454f8336 0x38d416a8c7d062a 0x2f603d80bc8aa7 0x64426980a11bad) (w 0x554520852106ee 0x19840ca82d50602 0xb544a544d38332 0x38d44c344d389a6)) (q (w 0x2392269c2d509a6 0x69c2698377020e 0x88405080bc89a7 0x387c045812b1936) (w 0xc5419088e4817b 0x2f61bb82d5017a 0x2f471a855306a5 0x20243f38e1f06ee))))) (q (q (q (q (w 0x135c0eb836a817b 0x154c63e83150416 0xd4e1bb82d51c6a 0x1e8425983211865) (w 0xe8c2368cd919c6 0xb543d68689047e 0x321a9c35306ee 0x1a2411f8669150e)) (q (w 0x4ac09283530a42 0x66426980bd06ee 0xd4e0ca81a3034e 0xd4c0aa86871025) (w 0x69c0cc84d3017a 0x2cbc05ec1950346 0x240d388e482ab 0x3a8205ec0bd02aa))) (q (q (w 0x11c45554155834e 0xf540c1816a86a7 0x15434d416b8116 0xdae0d387e68307) (w 0x1e941bc89d516d1 0x40c07e83a5011a 0xc6414f8e0d06da 0x20c447281070722)) (q (w 0xdac0ca81a705aa 0x322418a436d8346 0x22c70683a5005e 0x40c1ed82f905f6) (w 0xdb40d388311c3e 0x65416a81a306d6 0x284234802a805f 0xac54f8e2a8057)))) (q (q (q (w 0xb541b983150532 0x5ae081816a8057 0x186c3f68c21191d 0xfec1cd80091c66) (w 0x38ac200839907ea 0xb5422d83a502d6 0x5ae092812b025e 0xac0b58a9f1085)) (q (w 0xae01780bd032a 0x2f60d18a9f0fe1 0xba015c02f0056 0x2a7c01740bd817a) (w 0xdfc047869a82d7 0x2074706888113f6 0xdb62368843013a 0xe940f185311161))) (q (q (w 0xdb41a083731c1a 0xac05e816b1086 0x204a015c195005e 0x2a7c0aa402f8332) (w 0xba015c02b005e 0xeb205ec02b0642 0x5ae2a28881066e 0xe941d681831161)) (q (w 0x5ac1bf808f1066 0xb5418e84571c76 0x38ec0b8416b88da 0xb0c40e8c17030a) (w 0xdcc70683a5011a 0x38ac0b5418388da 0xdfa0b5c183075a 0x18c40508303011e)))))) (q (q (q (q (q (w 0x8220c2c46d074a 0x115c0518e2b1b7a 0x11b42768e3b06fe 0x52c07e816e8607) (w 0x614181816b02df 0x2f40d187f10306 0x210c0ca802b0642 0x69c472802b0642)) (q (w 0x21c2015c02b0642 0x18d454840bd88ce 0x60e59388b082d7 0x210c62188b50edd) (w 0x6161ca81830e9a 0x210a181c6890a8d 0x17921d1c39519fe 0x2413085f51886))) (q (q (w 0x76c01f4261872a 0x2e5c283848303b7 0x1a143a6876f1562 0x1e940d382610d16) (w 0xfcc22e874b0746 0x98645883b90836 0x127c0d380e302ad 0x310c021876f0fd6)) (q (w 0x99c5a287750c46 0x11f438583a30f4a 0x1922133c643072a 0xa9c53187890f82) (w 0x1e941ce8267007e 0x243bf87470746 0x98423e870b0c4e 0x9861ca87731086)))) (q (q (q (w 0x210c1308b27108d 0x132c3c54261872a 0x10ec0e68a63162a 0x1dfc3b789ff1042) (w 0x69c42180091886 0xe541ce838b0e4e 0x9841d187a50e8e 0x210c621884a84cf)) (q (w 0x15fa1f9c39507ab 0xe8c3d283f5968a 0x1dfc133803f04c2 0xfcc1ca88430012) (w 0x16541fa803e84cf 0xe8c3d280090efe 0x99c1ea82610e8e 0xe52130c8b1072a))) (q (q (w 0x1dd2133c2611662 0x3d417d8321030a 0xe540e08aad01c6 0xe8c3d2874b0c52) (w 0x2fcc1308d010e9a 0xf5413388b10736 0x60c3a64185872a 0x178a0e0c0150307)) (q (w 0x68c1b54261825e 0xdae3448d3284cf 0x4321cac8ef0cd5 0x1a244f8410d8032) (w 0x82600582088747 0x12a1eac59d0b65 0x17341b4404b8c76 0xfce1028b1286d3))))) (q (q (q (q (w 0x307a1fac59f1475 0x5414b43fb8b3a 0x106e6e3866a852f 0x2ea018c1ab0061) (w 0x303c1eb40bb88da 0x65e32a819687af 0xfa15fc2bf007d 0x76401f42c18582)) (q (w 0x75e0eb803e83b3 0xfa191c323007d 0xaec01f42c5858a 0xae615c803e8577) (w 0xfa03fc07f007d 0x77401f407780ee 0x120e71a803e83bb 0xfa105c20b007d))) (q (q (w 0x83c01f420d841a 0x85610a803e841f 0xfa109c213007d 0x1f401f41e183c2) (w 0x90e121803e80fb 0xfa11ec23d007d 0x10c01f42118422 0x92e125803e8087)) (q (w 0xfa124c249007d 0x93401f424f849e 0x8861128220807f 0x7aa0f6c22503d9) (w 0x89404041eb844a 0x936112832c8103 0x18fa0bfc22502fd 0x3bc1154225834e)))) (q (q (q (w 0x8ae0ef857281df 0xe6c45889350add 0x7aa196c397030a 0x7ae2b78573050a) (w 0x134e458823d0c45 0x1e92298cab10305 0xe5c5e5454599fe 0x28a44e28b3b0eea)) (q (w 0x310c0d3876f0306 0x20a40858d410f4a 0x14c43a5847d030a 0x1bca298c8b1072f) (w 0x154e0d185478186 0x15be3dd8c430edd 0x19c43d283230eea 0x188c29887730306))) (q (q (w 0x1b2c32c84808aff 0x310c2d4876f0e56 0x7ac3a381cd059e 0x614393838b0afe) (w 0x69c29887730736 0x7ae0c186710f4a 0x3c4073875f0dd1 0x22ac14781a70c42)) (q (w 0x7ae0f588b08a63 0xf840408c550175 0x119c02183eb1ab6 0x240f58185153e) (w 0x2ee25380818d22 0xc8463d8dc70edd 0x1e940d3818303d6 0x101c65d43e18176))))))) (q (q (q (q (q (q (w 0x1e0429d8ca70a7e 0x3a407987610eda 0x328c2388b191bfe 0x10c2bfc1a7023a) (w 0x1dd44ff876f18f6 0xe2c05d87a507c2 0x243bf81eb0e4e 0xe2e2b781828177)) (q (w 0x129c1c580810f49 0x2041db87748103 0x884269438b83d6 0x87418a826306f2) (w 0x100430d866f0c82 0xe2c342825b0732 0x2043ba82d50642 0x190c1cd80bb0e96))) (q (q (w 0x7ac45880090306 0x22c40f581da8103 0xcb40de85728177 0x15120c1c39b030a) (w 0x20405d8183054e 0x2d82040c1eb1162 0x22c05dc2c50362 0xddc22182a88117)) (q (w 0x2020c1c12f1a8a 0x11d435041bd8422 0xea45d341eb9a4a 0x15d41d88bc30aea) (w 0xfbc5ef81fe843b 0x10400286d70292 0x11240434005819a 0x1460c82530a6e)))) (q (q (q (w 0x32d4541840f1142 0x24b435c871113d2 0x10409186950ebe 0x204433986cb0282) (w 0x24b2002c0cd01ea 0x14091816112de 0x19cc36581410082 0x2672002c0cd01ea)) (q (w 0x8c00e82e50c16 0x25f43fe40218042 0x140ae86df1336 0x19cc36581410042) (w 0xaec134400581ea 0x1b1409c40238582 0x4e604e8220819b 0x2b625580ad0f49))) (q (q (w 0x56c16e8de51835 0x286c25b87a51916 0x20c41d783a7133e 0x330a0ffc47d0e4a) (w 0x86c6c9425385de 0x276a12dc2e11432 0x17ec12987b509c2 0x60e296818284c7)) (q (w 0xaa603e80770101 0xb961e882150b25 0x28da056c1ff0159 0x6405641ff8752) (w 0x188a056c47d0e4a 0x61c40e42ef8646 0xb740de41879c1a 0x2020dec987130a))))) (q (q (q (q (w 0x6440a5814d014a 0x310c47440a5831a 0xcb60ef84b0831b 0xde6257842f0959) (w 0xc121c5c55d0c99 0xc161588c2b1bc2 0x75c70f8e0d0681 0x92a1cdc83103ba)) (q (w 0x2dc21dbc31504f6 0x6da1e8c3650b9a 0x202001c00301ce 0x27405183e184a6) (w 0x20341498d16813b 0x155459a866512d2 0x7442b242938c52 0x7462d88aa50b62))) (q (q (w 0x195c1fb84150619 0x5ae31a85bd02d6 0x70600580110381 0x318a0ecc1d9007d) (w 0x174c172430d96ce 0xfbe1078e3885cb 0x3400980170101 0x4e27584db001b)) (q (w 0x65c00bc9cf1a01 0x70632181c103be 0x10062dd82c10bfd 0x202207c1df0ae9) (w 0x42c5ff44158762 0x28409c442f85ba 0x1474289800c8273 0x942221c82f194a)))) (q (q (q (w 0xd5213fc27f050a 0x4c42e1447583ae 0x11d2098c4830422 0x34a1a5c4830696) (w 0x17c307832506a2 0x34e296822b081e 0x32115c2e70019 0x1a2411f8475950e)) (q (w 0x134e051800c8963 0x1bda26dc6890649 0x1aac0a3862d05a2 0x51e15b87050daa) (w 0x5400580110101 0x29641f3800c8017 0x4631a868117a2 0x37e200ac4671329))) (q (q (w 0x137470c43e78762 0x1fc5c681b107d2 0x136a275c00b08d2 0x136e344800b0802) (w 0x13b426e841f0019 0x14643448cc10016 0xc4c13d8248883f 0xc4e0f085d484f7)) (q (w 0xc24242805d0731 0x2acc1e684a1169e 0x5ac291800c80bb 0xbda0b5cbd10d02) (w 0xafc06342f785ae 0x317a046c1ab011a 0xc52063c3ef0c1e 0x2a3215fc21306ee)))))) (q (q (q (q (q (w 0x1ab44bc8bc10046 0x1a244ee85d30a42 0xe6605082208613 0x12160818b6305f9) (w 0xf9a123c337048d 0x6221f3c1e900f6 0x53c01843998732 0x164110414f8a4e)) (q (w 0xf5620683d48943 0x2b8c32680250f3d 0x8aa206c9390eb2 0x14643448afd0b42) (w 0x19e431d800c8457 0x137628c8689047e 0x19345718bbf07a9 0x176c1fb43d59272))) (q (q (w 0x8da289cb4702d6 0xc0443f86a11a4a 0x14762dd8c9c846f 0x2522291c0750101) (w 0x137c00645378a0a 0x150c5e8860d0a8b 0x15be0ef803e8acb 0x2fdc28783ef152d)) (q (w 0x1721f7c00b0ba6 0x90c18b405d8016 0x34ac26980c48a1f 0x15ce16284d38356) (w 0x322c1c4590019 0x624295816708ca 0xd3c1b980a115c2 0x29640d5812f068e)))) (q (q (q (w 0x14ac1b840a18016 0x4bc22c80a3103a 0x138a0b3c00b0356 0x361a0c4c7330d62) (w 0xd1e1b182cb034e 0x1fc21a7c6130cb9 0xdc655b8b250ae6 0x2c30685430a51)) (q (w 0x2e940f8833088b3 0x2c23e8d0b195a 0x63c50c87c888cb 0x11f44d58ba104c6) (w 0x1d8c040418f8016 0x9a416d83168a57 0x224a2b9c00b1c1a 0xbbc0718ae502ae))) (q (q (w 0x16160d38c410c3a 0x42292c5250019 0x52c04040118016 0x23c14d8d2f02e2) (w 0x29640d587c90b7a 0x9e4006417188d6 0x23222c4c5b71ac2 0x1d6c639459d964e)) (q (w 0xb740c38c068b43 0x20cc11080811b3e 0x3404780350536 0x2c23581670356) (w 0x61e2d08580806b 0x240978aa70069 0xa6e1788382806b 0xdac34486690019))))) (q (q (q (q (w 0x1f3c00642f1835a 0xb9e34782e7107a 0x306a181c4670605 0x1564198415182a2) (w 0x2e9426f81f1156e 0x7c60058d0b08ca 0x32aa198c2110631 0x1384006436b940e)) (q (w 0x1f40ec44df89e6 0x98c279800c83b3 0x63e005818f0bf6 0xebc1fe83c71071) (w 0x1fba129c25300fa 0x98e3bc88d31312 0x11665e889a508b1 0x243429c84ff0ac9))) (q (q (w 0x1b2c36986cd0f02 0xb7c29f44e18016 0x24e439887810a72 0xb7e36586d10da6) (w 0x55c089897f121d 0x69c076847d0e2a 0x10ac4f483dc89e7 0x14e429f87110d96)) (q (w 0x231c4088cbd0ce6 0x3b40d3890109e6 0x243427f8b9689e7 0x15960978ba90d3a) (w 0x19434e8a390a51 0x138469181410226 0x3b40d38565121e 0x6da270c4f31122)))) (q (q (q (w 0x10401086b10312 0x1b0c0a08761051e 0x10ac1ee8d3b0712 0x14e429f872b0d96) (w 0x138446388110ce6 0x3b40d388af1202 0x27140f8890c8043 0x9940a84041834e)) (q (w 0x2b0c04084b901fe 0x94c02088910e4a 0x204c23e818f121e 0x228207fc00b0042) (w 0x125c29f8027080e 0x26243c089b90922 0x3d436586d313ae 0x305412a8922804f))) (q (q (w 0x14fc5c284cd080e 0x138c49584970a72 0x275c4c487310f02 0x69c36586d10da6) (w 0x3054491415181ea 0x112c05a87330312 0x33c29c853f0ec2 0x19c035812304c6)) (q (w 0xdc40a886c30282 0x22bc48084a714b2 0x2ac448680f5034e 0x2434008890f068e) (w 0x204c07f88c71562 0x1b0a067c8e50042 0x3d433980050d96 0x2ea444840058336))))))))) (q (q (q (q (q (q (q (q (w 0x66c22c890f02ae 0x3fe40980ed11ca 0x1b6420880010291 0x6745078c2b0d7a) (w 0x2efc32686490c56 0x26f43e2815d02c2 0x19fc354872b0d62 0x73407f890d0d9a)) (q (w 0x66c076801911e2 0x33c47289011026 0x1c9463683e08003 0x119207fc47d0ec6) (w 0x22444e2890d09ea 0x69c0c7890f01fe 0x2392000c00111ca 0x22b40b840218042))) (q (q (w 0x28605081670247 0x55c0c388910fe2 0x2ac44868011121e 0x8440980f5034e) (w 0x33c4728001118e 0x257446a87c88003 0x257446a800c8023 0x33e00582688043)) (q (w 0xdba0a4c00b0749 0x2c1fb41678016 0x6260058b7482e3 0x8620c7c00b0f61) (w 0x2c22d41b78016 0x8660058c1a83e3 0x1d02129c00b0965 0x2c70642558016)))) (q (q (q (w 0x99600584d684c7 0x2202134c00b10a5 0x2c53043478016 0x436005810c86df) (w 0x36ba1d2c00b0b0d 0x2c1a843e18016 0xfde005860c86a3 0x1e6a208c00b1ba1)) (q (w 0x2c25e44598016 0x38600580e088b7 0xe8a227c00b089d 0x2c19243a38016) (w 0xc60058030864b 0x65a232c00b0935 0x2c4e341978016 0x126e005890a8923))) (q (q (w 0x27d2259c00b09dd 0x2c05244b98016 0x9ee005827a814b 0x34a011c00b0045) (w 0x2c1db40d38016 0x5ae005816a876f 0x53a184c00b0611 0x2c289414f8016)) (q (w 0x9445f98d428017 0x3225ec08100fa 0x11a404c44cd93a2 0x78401e83eb0aea) (w 0xfb201ec07d0762 0x8428d8a5b0c2a 0x43c01e80011586 0x21ca04cc00101a2))))) (q (q (q (q (w 0x264155889106c6 0x34446380f50f26 0x4115890f005e 0x78623284188133) (w 0x119c04c851b0766 0x113a04cc00101a2 0x282444881c51cd2 0x231c07a8629138a)) (q (w 0xfb6000846701a2 0xf41f684db121d 0x264233890d021e 0xf600080d1005e) (w 0x4bc603850f1a85 0x22441ad82c9073a 0x27145148a0501f2 0xbc04c890d0c52))) (q (q (w 0x406888c71026 0x4a416084bc8133 0x14641948cbf0312 0xc0c20c83cf0d12) (w 0x119c01e8099121e 0x76207cc00101a2 0x20425e80210622 0xe8c6cf82c11572)) (q (w 0xc0c20c83cf01f2 0x26448785190d12 0x40688467007a 0x2661e682c6807b) (w 0x3e601e84170001 0x22446358e3b19c1 0x3e4486862906d6 0x3d401e841f121e)))) (q (q (q (w 0xf600080d1118e 0x260c2f28c6b1121 0x100c43888fb053a 0xf406888c70f26) (w 0x8ac48784671026 0x146c62840f98002 0x23ec0f98113079a 0x231c2b38a7f1a0e)) (q (w 0x43e01e800101a2 0x22446358e8505c5 0x360c3848933021e 0x8ac48780f911e2) (w 0x406888c701ea 0xb245ed40f9807a 0x28a4502889106b6 0xf41268629138a))) (q (q (w 0x3e44868813005e 0x2040898126821f 0x24cc4d481290d3e 0x231c07a8cab0e12) (w 0x13f428c803d01a2 0x43c48780f90d12 0x3e6000840311f6 0x147404083b103cd)) (q (w 0x22441d187f71b3e 0x243c344851901f2 0x27ba07cc001021e 0x1fdc12c8221025e) (w 0x23ec06588910746 0x146407c852f11e2 0x231c07a810f121e 0xf4126800101a2)))))) (q (q (q (q (q (w 0x32e0008417007b 0x146c694812f0021 0x2434314836b1122 0x119c20f890f0196) (w 0x34446380f5007a 0x9f429c40018002 0x1b3409d87790226 0xf616f81408023)) (q (w 0xdac52581351c9d 0xb2c31489c506c6 0x3e6272800c8197 0x23a470180cb110d) (w 0x43e16183468197 0x4d64418ab11125 0x2c9c67f83230195 0x33fc45e40cb8c46))) (q (q (w 0x230455888fc8313 0x2054076815683cf 0x24442c2889309be 0x8ae17781a7164e) (w 0x69c36686cb0021 0x4623e8c6d0456 0x137c27d891f0101 0x20a46208ce9075e)) (q (w 0x2784636801101c6 0x4623e8533164e 0xe5c10c80650619 0x269c09484bb0282) (w 0x13fc2848aa7004e 0x24dc5c481130232 0x2444482858f06c6 0x9e59381a71192)))) (q (q (q (w 0x9c0d38ab107f1 0x9c1778134804f 0x622008cb270022 0x4406541199562) (w 0x19b4110831c8023 0x42c21786b30cde 0x346068a39005a 0x31b407f869d154e)) (q (w 0x56c30e8b27025e 0x5fc39280090032 0x44016c47d0c46 0x5446a740cb8a66) (w 0x1440a80350fe6 0x22cc46489110b1e 0x4d425382290022 0x160658b27004e))) (q (q (w 0x8b411786090199 0x369c50482e90f6e 0xe243f182b1006a 0x1b4c35889eb18e6) (w 0x1f143dc83650e66 0x225c50986291452 0x440028ab11196 0x8a400481e7034e)) (q (w 0x2c9c0138135094e 0x34401640058196 0x440028e030232 0x762002c001164e) (w 0x310c00240118582 0x4e40c840018002 0x6ec47240058622 0x3312013c4ff0a0e))))) (q (q (q (q (w 0x6fc09d402d86fe 0x32e0d389ca806b 0x381a066c46b1865 0x10fc0b040ff834a) (w 0x26f40378df31ad2 0x278c26387890da2 0x3b433f870f0e22 0x42e0e6819b059e)) (q (w 0xfd2066c0cd0fe1 0x38744ab819f03ee 0x1a045d141198d92 0x391424d4135921e) (w 0x69c01a41398a86 0x47416f813e806b 0x446b88af1122 0x3b401e4151834e))) (q (q (w 0x2b44365419f834e 0x1aa44de8160834b 0x13a447682f08377 0xddc33484b083cf) (w 0xec0a341f78d12 0xa444eb893901ce 0x354404b8717127e 0xb2c08e8d2d06c6)) (q (w 0x6fc0a0403b8c52 0x38ac039808a812f 0x14541a34073824a 0x2a0427383b28117) (w 0xfc404281ba828f 0x1434285806b10be 0x21607681a50282 0xb404d80a31b49)))) (q (q (q (w 0xebc04287f1035e 0x348c4638d431472 0x50403284670c96 0x23940a3890d034a) (w 0x22bc48084ff0a0e 0x235c017881301da 0x84c13440858002 0x2f4c4bd88908137)) (q (w 0x235c0a3868111ca 0x243c40984ff0002 0x102c3a741bb810a 0x1cac0b08cb10166) (w 0x1aa436689bd1322 0x3b42808505033e 0x8ec1ff8da482c3 0x262453788c70032))) (q (q (w 0x446b81410d96 0xc3c33c419f81da 0x9fc3e4803f0c76 0x327455c83ff050a) (w 0x104423382c10802 0x2b3c3f8422b8d12 0x67c032822b00de 0x446b89471122)) (q (w 0x23940cfc68901da 0x243c0dd890d02c2 0x22bc409802f010a 0x13fc00088d71202) (w 0x9c24d890e810b 0x235c4868a8109ea 0x2ac4463402789fe 0x13fc0d68d1b02c3))))))) (q (q (q (q (q (q (w 0x9c28388e508ce 0x6ee00088d7010a 0x1d7c6d586fb1895 0x1e7422c422b80d6) (w 0x8ac3f881ab1866 0x4ec089811b022e 0x22443b182df0282 0x13fc48088af128e)) (q (w 0x231c4768ab7034e 0x6ec48780271562 0x8ae00088d7010a 0xfc2116c1a705bd) (w 0x4fc42f822f859a 0x24044578371045a 0x23b42828501034e 0x23c446b81bb121e))) (q (q (w 0x9c55888c70032 0x8ac0788001010a 0x1f242ec8b10845b 0xfc44c384050c26) (w 0xb7c09f80b70226 0x22bc116824d02a2 0x14040d384ff1202 0x6ec48788ed0a0a)) (q (w 0x9c55888c711ae 0x8ba0a8c001010a 0x118a033c067120e 0xdc426981cd0556) (w 0x54403280670fe2 0x23b44788ab70456 0x141455888c70032 0x240445781a70a02)))) (q (q (q (w 0x4042802711ae 0x9a0a8c1bb121e 0x79c46380011562 0x6ec487815111ca) (w 0x1882013c4ff010a 0x2d44042c3650e7e 0x2a0400c88f1026a 0x3b40178901115e)) (q (w 0x32c4bd88910236 0x446b8813004e 0x243437d89f28197 0x204c07680270196) (w 0x51c27c837e8197 0x40a3ca81026b 0x20320a8c0cb11ca 0x255c39587c50992))) (q (q (w 0x188438489d70d62 0x192c463801911e2 0x243c3148b5106ca 0x23942338901115e) (w 0x46c0a8890d0196 0x9c01780ed129a 0x3b600088d71026 0x204c0768521033d)) (q (w 0x54406588e5005e 0x2d4408d80848197 0x23c448088af129a 0x24340d38a810032) (w 0x216013800111ae 0x3b623582c51865 0xdbc4a6811d1121 0x69c042890f17fa))))) (q (q (q (q (w 0x2a0427a88d7004e 0x2160658001121a 0x119c34784f90369 0x2a0427a808511ca) (w 0x2160658001121a 0x20342148bef0b9d 0x1ac44ab89910f8a 0x24f431087090e22)) (q (w 0x1544314836506be 0x8d448088af121e 0x9c0d3894d0236 0x64478800111ae) (w 0x5460428ab1118e 0xe2201ec1a70079 0x275c49c87310a62 0x67e0d386cb0da2))) (q (q (w 0x24f43948cbb14ed 0x1a0c302860b0d32 0x67c08b823505d2 0x67e0d3894d0236) (w 0x264439580b30a79 0x23ea0dac71113ae 0x6d46d9806b033e 0xdc44578901007a)) (q (w 0x69c065815111da 0x23c4013800111ae 0x21455888c70032 0xb241098d44833f) (w 0xf40da82e9033e 0x251c44888af06e2 0x231c0a888ed0226 0x69c4a680cb1562)))) (q (q (q (w 0x446b8085004e 0xb6c22c8c32807b 0x9340c389870fe2 0x5444768ab7007a) (w 0x231c44881130ec6 0x69c5588947129a 0x32c013800111ae 0x275c13a403d810a)) (q (w 0x154c159872b008a 0x1ac3af86a115ae 0xdc4046808a808b 0x1eba035c7f108ce) (w 0x1d7c1108ad704d6 0x934036831b06da 0x1143f88e9900d6 0x44c08d809700ca))) (q (q (w 0x2404457894d05d6 0x6b400088d708ce 0x224401e88e50196 0xd7c1b2835b02ae) (w 0x243c013808516a2 0x2c94039806a808b 0x277c295406b8fe2 0x6b41b6816100db)) (q (w 0x2244035824d0fe2 0x446b890f0b4e 0x21401380450346 0x1ce065803d11ca) (w 0x1db435881c70f6d 0x231c244891d06ca 0x4ac619806d0556 0x240c0398113024a)))))) (q (q (q (q (q (w 0x169c448806b037e 0x119c0658901115e 0x446b803d11ca 0x1fc4042890f004e) (w 0x2242022c0450346 0x148446381f7118a 0x423388d710da 0xf447280cb004e)) (q (w 0x1ccc059403d808a 0xeec256894f0eda 0x19425183e508de 0x18e1e58062808b) (w 0x844031821b0f91 0xe9c1d781851c56 0x1141b8406b8ec6 0x1ac251847f156e))) (q (q (w 0x38c013891300ca 0x3d446384f5034e 0x27fc44880cb007a 0x446b80a911f6) (w 0x1c4c3984045921e 0x151c15580cc80d7 0x46c350806b0712 0x9c48088af008a)) (q (w 0x1d8c0d380e701e2 0x23ec4ff88910196 0x243c00088d70152 0x11601e80f5118e) (w 0x1654035c4cb0461 0x1140d380e7039a 0x240445780a911f6 0x231c00c88f1004e)))) (q (q (q (w 0x235c487803d01ea 0x1ca42a940458002 0x84c07f82810d42 0x240445788fb0232) (w 0x1b63dd8891034e 0x244c4a7844900cd 0x22bc0368cbb00cf 0x8d407380f11202)) (q (w 0x235c4878629127a 0x23c401381a70002 0xf407a88c70032 0x154a036c045121a) (w 0x217c35083f10fb6 0x3b43f8806d0236 0x39c0788901115e 0x69c314893d046a))) (q (q (w 0x1d8c00c88f1004e 0x24343dd88910196 0x446b890f008a 0x1b601e80f5118e) (w 0x26fc3508e1d0cb1 0xd7c036808911c6 0x154411a893d06ca 0x69c022890d0c52)) (q (w 0x3c40138901115e 0x231c00c88f101ce 0x235c487803d01ea 0xdfc68d40458002) (w 0x239423389b3035a 0x231c07180cb008a 0x4e2022c03d01ea 0x3d446380cb09ea))))) (q (q (q (q (w 0x31fa036c045007a 0x446b81a7004e 0x22c2039c06d121a 0xb9404d82130022) (w 0x2c44313893c8023 0x1f2421385d907e2 0x21648088af1c8a 0x2b5c43b855f0d2d)) (q (w 0x22ac1c480c3051e 0x1ccc3588939040e 0x14f43c087790eee 0x10141f88cbb0892) (w 0x1b9c00888fb010a 0x224463c875f0ec6 0x44c08e811b10be 0x2404457837100e6))) (q (q (w 0x9c11a80e701e2 0x23c400088d7034e 0x23b4036890d0032 0x32c01e80f5118e) (w 0x1d6c55d4011808a 0x734434407398e6 0x231c00c88f10022 0x2434013803d01ea)) (q (w 0x19a008c1a700da 0x39ac0f34027846a 0x11400888e51366 0xf407180f5118e) (w 0x28f433140118196 0x11636e815e807b 0x19e08285eb163d 0x1b60d08647131d)))) (q (q (q (w 0xa3c15881cd07a9 0x264c58388690ef2 0x203a042c66b0a72 0x1c844df8de10c5a) (w 0x25e2e48b708117 0x7da04dc4e71501 0x11c3e240a98a42 0x131a023c6290c92)) (q (w 0x2f640ce40b38396 0x33659388d88197 0x4fa07ac12b0101 0x32ec16682df0d6a) (w 0x4160d38ca30782 0x384c10285d10549 0x1bf44df875f0f46 0x4662aa82cb1b56))) (q (q (w 0x384c3e2871f023d 0xb2c2d78b990c9a 0x142c0d1803a823f 0xee08e85a7025a) (w 0x4ac0de81250101 0x33cc46d4139837a 0x55e67988ca82a3 0x33445a82ef1109)) (q (w 0x4418380010022 0x4400086770002 0x22ec00c88ce82bf 0x148c06241618002) (w 0x11ac04e81ab1762 0x6a41c487e50556 0x201c3b185a90e56 0x22140b081cd1376)))))))) (q (q (q (q (q (q (w 0x22ec00488d11442 0x4406681a702be 0x400886770002 0x2760008011060e) (w 0x33404e848b0671 0x42000c0110002 0x134000409d8c3a 0xe0c3c6813a818b)) (q (w 0x380a0afc72b0d96 0x4b20b0c8931792 0x371c443412d823a 0x1a2c3488161025a) (w 0x4b60088001013a 0x664470803b110d 0x1a2c0b0812d034e 0x44000809d0d22))) (q (q (w 0x253c013844c8077 0x47c37e81190ea2 0x23d40068105084e 0x641b08a190436) (w 0x205c07180f101ce 0xd465180c919da 0xb2c08e81a70e2a 0x225447488ff1212)) (q (w 0x31401d8ae51196 0x1a44342800910fe 0xbbc0008011013a 0x5fc31140278022) (w 0x23d201ac0270022 0x141c434403b8032 0x1a440e688df034e 0x2c9c30e88eb11fa)))) (q (q (q (w 0x4401380090032 0x1a94040409d8002 0x42073c46b1a96 0xb3c03540f1964e) (w 0x6447981cd0b2a 0x2740138dc901e2 0x1ae0008507034e 0x228c49285950725)) (q (w 0x4161c780190eca 0x2c9c3e58939176d 0x141c082806b17ce 0x4404e8001004e) (w 0x1204158800280d7 0x1ccc3588aa10712 0x69432c8a130f8a 0x33fc46e40038166))) (q (q (w 0x16bc6f941058032 0x255c3c386970526 0x1ee43df86b113d6 0x7342858a130f8a) (w 0x18a42aa859503a2 0x238c5fc86a08233 0x4444a2891b06fa 0x16a437687650f96)) (q (w 0x73400080030232 0x1554013859503a2 0x380c314809d020a 0xe008806b01e2) (w 0xa088ccff113d 0x4142ca8111184e 0x27403580f11c06 0x2c1a001c011004e))))) (q (q (q (q (w 0x21400188c31856 0x40138507034e 0x1814122406b86be 0x199c4fe89d71322) (w 0x1ac394872b0e62 0x230c05986a10cb6 0x23044948953112e 0xc0088009010a)) (q (w 0x40138507034e 0xc0c4801080d7 0xef401e400380d6 0xa01ec50d0b96) (w 0x23fa001c001009a 0x39a026c0091886 0x17443b189690776 0x2dc21987f50f4e))) (q (q (w 0x1de43c780b918e6 0x16a440b872b0d96 0x16542aa89110216 0x22dc465803b164e) (w 0xd4001804d004e 0x60d380010022 0x2013c5010469 0x1e12000c0111886)) (q (w 0x400880031886 0x2cf40064001818a 0x4610583148007 0xb9a01ac5110019) (w 0x36c040403b89ce 0x1ae2788544809b 0x21666685df01a9 0x160a04ec263180d)))) (q (q (q (w 0x2f542c440b388be 0x31615c8a7a816f 0x35604288ed0019 0x18ac26289450289) (w 0x36e498850108ee 0xc7c4a880370999 0x1d7a01bc4e91366 0x6b401b40e7822e)) (q (w 0x4bc67a8020806f 0xffc26c80f881e3 0x148407cc0190476 0x42e734800c820b) (w 0x13ac0ff85170069 0xb7424e403580fe 0x4662be8cf08223 0x47e000834d19bd))) (q (q (w 0xd3421b861905f9 0x47a096c00105c2 0x76a08fc4f512a2 0x77c74441458002) (w 0xb8408f41618002 0xd145ac411f8002 0xde42f0417f8002 0x1d7c23c8c370c66)) (q (w 0x474180887f0e72 0x406880ac830b 0xb5410b8b5c815b 0x24cc6cd41878002) (w 0x1ca430289b48313 0x67e0d0880f0706 0x91a0dac49107d1 0x6ee000859b0c2e)))))) (q (q (q (q (q (w 0x2c1c3bc82b10819 0x12320dec1a113e6 0x3de238895501ee 0x27a439987c310cd) (w 0x9c29f80f70ec2 0x103207bc1a10cd6 0x1e043bc87331642 0x6840de850501ee)) (q (w 0x85404040f78cd6 0x1c1c15b41bd8626 0x1642ec8444837f 0x204248800d00c6) (w 0xec415484bf1786 0x129c0698439067e 0x39a427f890f1202 0x30a031c00103be))) (q (q (w 0xfc47108de10656 0x140450f8b190e42 0x18c46b811d08e2 0x10ac22389011896) (w 0x69c29c88c70ac2 0x12ca031c8b50032 0x2c94069c0010356 0x22d448780630fe2)) (q (w 0x1032031c561088e 0x2fd400c88c70ab6 0x1e043bc87331272 0x872031c1a700c6) (w 0x16dc68081c78c2a 0x19ac48688d70397 0x6446381df00c6 0x3244df40638002)))) (q (q (q (w 0x140450f80ab06c2 0x21fc46b811d131a 0x2ae0d388911202 0xcfc26089c90351) (w 0x21fc62580ab094e 0x69c29c842b1202 0xa5c61940ab8ac2 0x2ac3f882530356)) (q (w 0x158429c844709fe 0x18c45a890f034e 0x2ae000889110fe 0x8dc5df8bf503dd) (w 0x1ccc3698939162e 0x69c3c0877911a6 0x6446380ab039b 0x224443f80631202))) (q (q (w 0x2bcc1448a888157 0x17b45ac41d18896 0x864051844508b2 0x1fc46e681231866) (w 0x14fc27f850903a2 0xd8c31789010a72 0x64463800b121e 0x16dc13c8ab7034e)) (q (w 0xc12091c001069a 0x1b4c52e8b17046e 0x1e0446987330e3e 0x2dc47d81fd0246) (w 0xd340d38901118e 0x400c800b121e 0x19ac48688d70a96 0x644638d770156))))) (q (q (q (w 0x443f889100c6 0x22d40e5890c80c7 0x406e88d703be 0x1d3c20380a68157) (w 0x18bc29c853f0a12 0x2de1b18a890336 0x1b4c6cc8b870b49 0x1e0446987330e3e)) (q (w 0x66c48080ab016e 0x2ae00c88c706c6 0x9bc08a801d12ed 0x50447d836106ba) (w 0x35cc69d8a0f0276 0x235c39587170d96 0x10d43ac832f104e 0x64463810d121a))) (q (w 0x243c000819b1202 0x102472e40ab8156 0x353c1ee874f13d2 0x4363ac86ca816f) (w 0x45609d84a51401 0x18c4098e2d0155 0x224400c88c710fe 0x2ae00081db00c7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,1153045214296375456),(2,4665503911648129457602633107906601),(4,2040039),(5,1148557008570081332),(6,14631420108),(8,7010591510958326538280),(9,139103322218702),(10,123709823836320),(11,1153060608197230756),(12,1876181),(15,153933775552517),(16,123709488201878),(17,12483698728),(19,563003285842878496),(20,31132127499066211769253910),(21,12281348129),(22,9150598491436335333521),(23,16644276257),(24,77077212061951150754242612),(25,16979255381),(26,8449622213883170267176),(27,123709353599124),(29,1139534415682789589),(30,4686022490507453284431),(31,792724804889280552),(32,9150553451586334236727),(33,136901613223976),(34,1589788262594199564),(35,572025874904490001),(36,633902076201855196124281471180),(37,140203639136446),(38,8523413693779380682884),(39,959370085729984564),(40,7674728344656025108615),(43,136901412487222),(45,896320791733747847),(46,140203236532439),(47,125907236134964),(48,76170812710020873307480119),(49,136354811265121),(51,1148538315530027191),(53,139103053717710),(54,4612122919274128392221),(56,139649050722388),(57,53329065590801),(59,9195020328),(60,968374537145409671),(62,9195003944),(63,9731907624),(64,9798992004),(66,140203236384958),(68,4612235513110284541984),(69,170158797699029966205144363584085859598365),(70,7674624743720103247912),(74,8117504253867792375965),(75,1720506457818898494),(76,127008694263941),(77,1139547060267884758),(78,968374537145385126),(79,4422080338314117699579800034803847),(80,9335169512214403195025),(82,67102393526067036201074820),(83,4685909890619889082397),(84,140202833535133),(85,125906295988264),(86,118211795673184),(89,14631444625),(91,25577672615941118528489537314315567477058242347028),(92,108210667240147478122979360),(93,8301741978034784763944),(94,139104194699489),(95,123709353599123),(96,1153061708313116883),(97,21475205137),(98,7674633752568625430568),(99,1148544913472086056),(100,32439284269078),(101,31433842382079912048730120),(102,136903559970902),(103,12483674284),(104,15101255893),(105,1148532264726044808),(106,9408879926217474031773),(107,127008962437172),(108,138554371768461),(109,1022623706332129856048354246684),(110,69825498636343),(111,1153045213423575185),(112,8523364151436378562692),(115,14647106643978392485892),(117,6530426655509198405654),(118,1116979029049745448),(119,871612556682229075378531115037),(120,8302034750496356696221),(122,100615448576132),(123,262473515053051194208889937949),(124,1148556458545889493),(125,207993875794555024665588318212),(126,86321663205428),(127,1261061223454220295),(128,117107988783156),(129,86321663090740),(130,140204645818581),(131,1121500773102043188),(132,117107988668468),(133,125908712800420),(134,154489773006868),(135,8191178624776166097041),(136,104465886920851),(138,3136194211402997743636),(140,115457101795687592563761191),(143,139104060350621),(147,8449622213886458642565),(148,14899929235),(150,139102516445341),(152,968374534258720808),(153,77077507525141292794757254),(154,1139547060267827413),(155,140203236384913),(156,1148519072331235368),(158,6288240255593688089911211581579286),(162,2039848),(163,139104865755350),(164,103915527053364),(167,9408825852231861542964),(168,1121520016635707478),(169,9298010288047657279635),(170,15033663521),(171,1121520016501489748),(173,15436906723),(175,15348519832275042697236),(176,1139536614907412520),(177,8191210138977971642510),(179,140200551833772),(181,1148557009174061108),(182,3689731647101267607581),(183,8117414157133615882292),(184,139100905914420),(189,8228238752157111845004),(191,140754468774075),(193,9408807852129016610960),(194,983027765787542158171166523396),(195,104465886994567),(196,124825649627337668176429078),(197,9408956496197231910951),(198,136904231075936),(199,1139534415078260870),(203,9335047911177784369204),(206,175924612145169),(207,4612122901679794602013),(210,18858631293),(212,175928370339857),(218,968388278892953732),(219,140204712845364),(220,1139528367697264668),(221,125905692500116),(222,1040457419212341288),(223,14905189913230779416592),(224,633901773121809521683376537640),(225,139102516387973),(227,9150648035981313892516),(228,10920940921525658525704),(229,1139547060536271012),(230,106692315744444344575647785),(233,6896281738756178232941160849121286),(234,6004316231099598000573751083728900),(235,95118829191208),(236,792728653314170920),(238,90718635196456),(239,125905154768936),(240,76472970819354333479076048),(241,828757449729155124),(242,125905692565556),(244,125905155432500),(245,14943393970311716192260),(246,1026915284114505769),(248,7859141735599918260276),(252,17614360242809067532587891706348871684),(253,314474552821451150514035548201),(260,7674683292164526555269),(261,100617059360808),(262,96218475716648),(263,127005338427432),(264,100616522227752),(265,127005875298344),(268,119861197504711),(269,120410818715796),(271,12013690932),(272,1035923583015108649),(273,1035927981531652230),(274,119995037618713352267440157),(275,38387453524891682654838822),(276,7181353014),(283,122414069849558378078060548),(285,140202833854684),(286,101716034101288),(287,140202833731774),(288,175928370511920),(289,101716033871912),(291,8449410521610939695156),(292,6789194543930004275240),(293,828759099600830504),(295,828759099600601128),(296,828759099466383400),(297,1148515222295814196),(298,9335115471767049961629),(299,38085074311363111413989420),(301,8265100725002743578676),(303,1153061709118447799),(304,100615448461398),(305,12819292332),(306,1148513574035103796),(307,15033565217),(312,14020966716627682312237),(313,1724948479425716256),(317,472950223541218124266982146088),(321,846777896961876020),(323,11437445230550092996630),(326,136903425769556),(331,77077212075463598836686900),(333,75320707514388),(335,828762948495392820),(339,1026874047126208553),(340,9799016488),(343,47834460299286),(348,97318524297256),(349,11879702568),(351,9408879910273146044456),(352,11879686184),(354,11879456808),(358,4612140935321233915921),(361,14227914836),(362,12282388532),(363,12550823988),(364,140204444344510),(368,117108525670452),(370,140203235794984),(374,1121513967308488790),(377,103916265316404),(378,101715899752500),(379,846779546632224820),(380,846777896961998900),(381,828760198978109492),(382,846774597487591476),(383,846777896022474804),(385,140202833838295),(388,140203236532264),(400,136901614297140),(402,140754602877100),(403,237502900903956),(406,8449437548705657290792),(407,4612068841989846761484),(408,6789226075723526103080),(410,1022421581367271574),(411,103915459944500),(413,1139534965237276850),(414,59243416400315122732539956),(415,311992929939422362203222278210),(416,855785096552300596),(417,103916399468596),(419,8191178622027387027601),(420,6936696433976699617332),(421,1139511322648936488),(422,139100905775156),(423,1139540462862303411),(424,17114325164),(425,572025877991956500),(426,846777897297674292),(427,1148536114761842854),(428,1720444885033271351),(435,1878070867561734170),(436,38387896246749454301323311),(445,1842008532686258180),(447,136354543165644),(453,1711436584924782661),(454,32040223973969267557703684),(456,828762946817654836),(458,1878068120661958733),(460,4665424676533369262663500282511401),(461,67706635124487806859509800),(463,1416241616613740123146443372425425981437902868),(465,1148541614467506348),(466,1153060607593136180),(469,1121496923536261172),(470,66497856775238581174181940),(474,1031444175261040773),(475,57128534202866953104949288),(476,1026937276964839556),(479,108202698242201285713911815),(481,7951590967784583843016944327966766),(482,1468229558850871302),(488,1720444885033345071),(489,1148544913740849359),(491,9335183030712484421782),(492,9445872477611964604468),(493,828760199582089268),(495,76169374120717993496444980),(496,140751448563901),(499,8449315932274064138292),(503,9408879931164336685096),(504,15053020595190753755202),(505,31435871780660140451487751),(506,33551455035463848864268334),(507,140204712902876),(509,32946918338680239438708780),(512,1153047412648288296),(519,1062975419294580776),(521,9371981930071911170222),(522,125907303022726),(524,1026942225304125638),(525,572010484829167648),(526,8449437545956878884916),(527,140202833797277),(529,14942254559605991596053),(530,436900846740586551),(537,886471457437845056170932953120),(538,47834460512285),(540,118208037281844),(541,16711606324),(542,16980295766),(544,140204712501300),(545,1153061707440627872),(553,117112082309172),(555,1013423728363749521),(556,12483698833),(557,8191336271657402204310),(560,1148536114828992564),(569,127001042673703),(570,1153061706165485758),(573,990910129816969268),(577,101717106917416),(578,66497856856305024539598900),(579,8449437548707335872564),(583,8449437545957482864692),(584,118210855846020),(585,1013431426018943109),(586,1031427681042202664),(588,959351393092788276),(592,1035923583015182377),(596,886396504000112941366606348311),(597,118211795263540),(600,140202833707198),(602,1153060607593127988),(604,140754602811564),(615,1139536614906896436),(616,55011880739633654970171446),(617,8043717261627418091656),(618,9335083923479846879284),(622,1148541614467678398),(623,121510330744989),(655,1139534415615606868),(658,122609976590540),(663,140203236507863),(666,127008022847654),(667,12986944724889436946449),(669,186922815889476),(672,1148557009844887604),(673,140204712829133),(678,1144014920800567422),(679,563017030140821533),(681,1819630179841818641),(684,13960265861),(688,23623114832),(689,14056905430107952029764),(693,125909249073204),(695,8449401510561984184360),(696,572025878663061566),(697,828762948428464278),(703,262474421747415905180771082281),(709,120960574447668),(710,959370087072161844),(716,262475026394806660183716544552),(717,125909249400884),(718,136903425753172),(723,572025878461734967),(725,71952842159593967436249659777931689988),(737,828762947891413044),(738,1130504672546816052),(739,127008962355252),(754,1144045712428351662),(761,842263300809064500),(765,140202162692303),(771,1017935026518900883),(791,572010485097414688),(792,67103057689934427164221585),(807,1441205211233640465),(812,1261055727171272711),(815,16980377696),(819,572024229194088480),(821,8322211925),(838,75566055071188231870718099),(848,1823994134176776196),(849,311992928758686608703602655273),(853,1769972931565568044),(854,140203706269883),(855,3449113),(857,1126024165952250003),(872,3514649),(873,3547417),(876,3318043),(877,3350811),(881,3547421),(885,12988021090697735307280),(887,3449129),(888,3481897),(892,14352044320389790793794),(894,14499618272979467206722),(895,1819512527466643500),(896,15237402456538739040278),(897,32038674262801896899411984),(908,3137847),(911,3547447),(912,14942340130748496445506),(913,1400686560898859058),(921,3547457),(922,1265563178176782358),(923,563009333559427104),(924,3252551),(925,3468379745756368781332),(932,14610298737421724516418),(935,32039854998555396720312336),(940,229256563695636),(945,117110270566547),(947,3449175),(948,3837386685926659776553),(957,3210116313280856645670),(962,139654687866976),(963,3449189),(969,139103590686896),(985,15369781453),(986,140202431144134),(989,572025878663061559),(1002,1026937277233332422),(1007,1031437027898433672),(1019,122060220588167),(1020,1724912745834659862),(1029,4686022494356415168544),(1037,1071971074282225837),(1038,7674624745370176069774),(1039,1130525566690705558),(1041,1148541615004549255),(1045,16912449632),(1049,936844940499099788),(1051,140754603163823),(1060,1013406683718885509),(1071,1842020080779714564),(1079,96721740135360661652807709),(1084,9408969982263881269300),(1086,138552828133500),(1087,1491011),(1114,69827377766455),(1116,1787965339640979460),(1119,1878069770868924493),(1137,1819524075560099884),(1142,140202431127709),(1165,1720444885033271358),(1166,1540282755446382614),(1168,1261054627055542277),(1176,3383639),(1177,3383607),(1180,3416445),(1182,37783433323428041827393568),(1191,29319919505397767626555414),(1194,186922815889428),(1195,3383679),(1205,423386199433068564),(1208,25568870432),(1210,3579091736498884837398),(1216,7932847631706153353351),(1219,1148519072331612310),(1220,3416405),(1221,1765480330611507246),(1222,10330613578273650974737),(1224,3514721),(1225,53332622688288),(1229,3449173),(1235,14899929223),(1236,17114521735),(1237,1148554258851471495),(1240,4685720720192743718944),(1241,123709353992340),(1243,140752589652128),(1247,262470492037476332793191841836),(1250,69827377422368),(1263,123709353599109),(1264,14430126215),(1268,3514709),(1269,3383655),(1275,1144045712428294318),(1287,21475229725),(1289,25502408829),(1292,117111746961556),(1294,1531279404348096589),(1295,32040113279987428408877073),(1297,1396185707164614694),(1298,186923755413509),(1299,14093884498193632993367),(1300,69827377479712),(1302,2629929),(1313,819740899793092629),(1316,1270064574820999191),(1318,563017030140936224),(1319,563017030140821536),(1321,32040297760945562395926534),(1324,139102919516317),(1326,1441221703438303264),(1335,186922815889437),(1344,139104865665236),(1346,3579091736499086163988),(1347,140754602909886),(1348,34087612088337),(1351,31433584114148782228250632),(1356,176480005865580),(1359,16711950520),(1360,1441221702901375008),(1363,14698602646),(1365,572025877857714196),(1371,16644784337),(1373,1261061224729329681),(1375,115457101795687044351639596),(1376,118210789040275),(1377,1117010917370028164),(1379,15385147574503101579341),(1381,1261030437799829509),(1383,140754602958993),(1384,27985436797),(1387,1783483730447679532),(1388,779210707002597512),(1389,186923084324932),(1391,21542969452),(1393,229256563695684),(1398,10957834409676634619940),(1401,34087612104721),(1402,9334908288592877338781),(1407,115465033918169381509677135),(1408,2287643984012358369288),(1410,1265558230038773780),(1411,53332622573600),(1412,563005481778749472),(1413,14508622639546173476732936),(1416,1148555359906676919),(1419,1261038134985228295),(1420,382851050450894868),(1423,140203706245310),(1424,175924880678944),(1426,136348636086288),(1427,2072825),(1431,140203236532407),(1434,314470321470415540720478142508),(1440,114358336675909),(1446,1153061707440324783),(1458,1071978770998018193),(1461,116558702747783),(1464,1720444885033402430),(1468,4686035998008270110752),(1472,210562987048992),(1473,4685909895568832315421),(1487,1040435979809603719),(1490,136354408882380),(1494,122060220809239),(1496,7674638256169058181253),(1500,25502392427),(1501,7707627648060377677519267037806658),(1503,25502392379),(1505,136353871487108),(1506,1720444884831576111),(1515,1396146124343336982),(1517,968378385838825650),(1518,1261054627659644933),(1525,140203236540631),(1527,1711436586065633325),(1528,175930383753248),(1529,108312969494662),(1536,1040432131183337622),(1538,68916594074378699415814276),(1539,968378385771675814),(1540,2988723844902211919876),(1541,4685968444562810036279),(1542,76170591758968490734878868),(1544,563017030878871584),(1546,122408425186410819356295234),(1547,932341890627543180),(1550,14021056788617746849869),(1554,1720444885033271343),(1556,15503843494),(1561,9150521906049991196817),(1562,1116972981131706408),(1564,31434358890913976117501960),(1567,103065538357658600845492244),(1569,2089209),(1570,968375087236792383),(1573,1585320400316006417),(1576,8523395679381877997718),(1582,562984041973022742),(1587,208915598770267),(1589,123709488226487),(1590,14430126287),(1593,21475172369),(1595,118211459817607),(1597,17114800312),(1599,4612122919274128080918),(1617,436899197472735254),(1618,140752589668512),(1619,1540278906820018231),(1623,69827377422365),(1624,193520556703773),(1626,186922681532445),(1631,140754602934447),(1632,140752589668572),(1656,1720444884832075831),(1657,17114800353),(1660,563017030140936221),(1662,1040453574143393927),(1663,2040033),(1666,1396185707164614678),(1672,14430101639),(1674,15101255815),(1682,1824004582758588422),(1683,130857387614374),(1684,1013431975909367965),(1693,175928370511901),(1698,1148518522240155798),(1702,1067478470241157318),(1703,1261061224729313297),(1707,8301958157414907936913),(1714,15827756821937528242205),(1716,983009019209995691255138590738),(1720,828762948495523990),(1723,136351858475049),(1728,2576128491667288936085707345477676),(1738,1010197459362780702218998349890),(1739,262470492037476332790507159556),(1742,115154243070420634778779670),(1743,122060220588179),(1746,1117016417478811854),(1749,119687567288493311217205314),(1750,563009330270674961),(1756,5132068671078403787905528015323292),(1758,8191210155471317213326),(1760,631425591512791666821495521437),(1761,1153045214363517085),(1764,69827377766487),(1775,855785096552431751),(1780,8781663611061588770958),(1786,123622995615119366364069896),(1791,1072088113765475416817134805024),(1792,3837138962656239206417),(1800,1153061707440685213),(1806,10367642179909597126688),(1807,1008906931979452512),(1813,136351724003460),(1814,136349911523349),(1816,1144000075715485717),(1819,9150287691929185067090),(1821,1117016417478754461),(1826,140204377366732),(1828,170979897286676),(1830,2150175607069896720337864199553028),(1835,255044968012293734397450125334),(1837,671106171855872082),(1839,136904298971296),(1840,5054687129612434276374),(1844,15369609380),(1845,1148554259522642124),(1854,4685909891720541372436),(1868,936844940499099784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2044d38d110a49 0x48e00087b30ad6 0x166c1a884b908e9 0x16720e8c0010f66) (w 0x39841f541db8032 0x15d455385ef0226 0x2040f483b1076a 0x48c30a89e118da)) (q (w 0x13fc5c141e78002 0x79c21c8129102a 0x244447e81fd06c6 0x187462181a70086) (w 0x19ac0668623164e 0x15c000800903b6 0xd0c17b41db80c6 0x22d414641ef8002))) (q (q (w 0x1cc3fa41f78032 0x12dc1f5811300f6 0x48c04086150762 0x7fe00089a70872) (w 0x48c08a86151759 0x13fc0ff81291c62 0x158429c88db088e 0x23fc0e6857f03fa)) (q (w 0x22d40d380091212 0x45662181f7028a 0x744132860f106d 0x1ec3ee41f78002) (w 0x17bc089807307d6 0xec41da8575154e 0x2784636808103d2 0x187421c81230c2a)))) (q (q (q (w 0x2da0ffc00100c6 0x4342a785090a06 0x7fc3ff8a4319f2 0x223462188950c52) (w 0x6444181a70156 0x18c43f81db022a 0x372462188948157 0x21fc08a80ab110a)) (q (w 0xf9a031c1db00c6 0x19ac06640ab8002 0x1d403d8080821b 0x167c6ce8bb880eb) (w 0x1ee0fe811d0afe 0xbea08ac001066d 0x40f141db8002 0x7fe000834083c7))) (q (q (w 0xbf2102c00105f1 0x417f42078002 0x85e0008348842b 0x40210ec00105c1) (w 0x408441018002 0x8ae00082f48213 0xb5210fc001043d 0x416b422d8002)) (q (w 0x79600081e4845f 0xbca0f4c00103d1 0x41a642318002 0x9160008354846b) (w 0xe42083c001020d 0x40a4424d8002 0x9a600083aa8293 0xf6a13ac00107b1))))) (q (q (q (q (w 0x41ef42798002 0x5c6000817084fb 0x107213fc001053d 0x421c42818002) (w 0xa260008878850b 0x6da147c0010881 0x422941b78002 0x3ee00080fa8523)) (q (w 0x7c2149c001054d 0x414141f18002 0xa7e00084608507 0x121a152c00108f5) (w 0x424742a78002 0xb1e00084988567 0x94a165c0010955 0x425a42538002))) (q (q (w 0xb5600084ce859f 0x9920eac00103a9 0x42a042658002 0xb6e000856a85af) (w 0x162a16ec0010749 0x42c642df8002 0xb8e000833c85c3 0x35a173c00109a9)) (q (w 0x42e140d78002 0xbae00085c485d3 0x13a177c0010875 0x42e3404f8002) (w 0x3f600080fc85e3 0xc2179c0010641 0x414b40318002 0x40e0008102852f)))) (q (q (q (w 0x17ca17ac0010759 0x40cb42f78002 0x17e000805e832f 0x77a021c0010085) (w 0x40ee41df8002 0x5be000816e83bb 0x120a015c0010055 0x40eb42f98002)) (q (w 0x96e000825a83af 0xcb217dc0010929 0x41a542fd8002 0xc16000839a85ff) (w 0x702183c001081d 0x409841c18002 0x2e000800a8263 0x91a0b5c00102d5))) (q (q (w 0x424242478002 0x53e000814e861b 0x48a000c0010add 0xfaa187c617043e) (w 0x11ac03a89e1082a 0x79c09182670c2a 0x5140fe861d050a 0x18c1b1800911be)) (q (w 0x48c0aa89c48247 0x18c4728b2711ce 0x48e03188e5031a 0x7cc580807f04cd) (w 0xd8c128824b00ca 0x31ec0f788e90046 0x10e08e81df0086 0x39244c48ac703a5)))))) (q (q (q (q (q (w 0xc2c01e83c10e2e 0x4741b1862903f6 0x42a01ec1fd08e2 0x7dc16c8a8703ca) (w 0x7da03fc68506b6 0xc2c72480e30376 0x23a4342807f0217 0x202402181fd007a)) (q (w 0x238443f855b086a 0x22f408e800911be 0x434466801900c6 0x6445e88e50246) (w 0x11540e0403d80c6 0x232434781610a3e 0x11540cb40438032 0x1a3c0b080170026))) (q (q (w 0xf467f890d03be 0x3f461a81b48027 0x25c2fc40178206 0x304439485ad12ae) (w 0x5c17b80230706 0x119c01a87f10346 0xd8c67f862903be 0x271200bc03d0026)) (q (w 0x33fc00b8035805e 0x1372009c013007a 0x39a4652802102fa 0x4c48785190d12) (w 0x4e0ef803d19fe 0x1e4c13a829d019d 0x2434347817f017a 0x20200bccff1aee)))) (q (q (q (w 0xc3c15940218206 0x35dc68a82850102 0x4c00b803519fe 0x71a009c03d19fe) (w 0xc940e881e50b76 0x243c3448cff002f 0x4e01e8cff0026 0x1e4c1b182ab0051)) (q (w 0x66402182d302ae 0x6e4540811d0066 0x6443e82d5087a 0xbdc01180008053) (w 0x4ec09f80e300ca 0x4740ef81f3034a 0x26241ca81d28067 0xc2c1e087171c92))) (q (q (w 0x2021c11d0ef6 0x68c3f88b25058a 0x156c02181f30066 0xd4480862906c6) (w 0x6446385a70a1a 0x33c07e82f68003 0xce0ef820f037a 0xcc6148e3b0a91)) (q (w 0x6b400088fb05e2 0x235c01a85a709fe 0xa443f846719fe 0x3aa000c03d0026) (w 0x172472f85fd032a 0x1f441ac8b7109fe 0x7f408e830b0e3e 0x231c16988bb0d22))))) (q (q (q (q (w 0x10a019c46706c6 0x165c0ea404383fa 0x294c3cc86e500d2 0x1bc407986fd0df2) (w 0x1c5c38d8e49072a 0x155c2c881f30616 0x142c286804311f6 0x4740fd85a70776)) (q (w 0x21fc2ad890111ae 0x4019862906c6 0xf400980290032 0x992000c03d19fe) (w 0x2d340674029997e 0x119c34484010046 0x100401488128067 0x243c7358689086a))) (q (q (w 0x33fc73488c711ae 0xa60ef801908ce 0xd6c11f8e3b1c21 0x204c08580438d12) (w 0x474344818b086a 0x6446388d7121e 0x4c0008cff0052 0xbdc0674001807a)) (q (w 0x221c67f88908027 0xa000c00100c6 0x119c27681ad1b86 0xe0d68691136e) (w 0xd9c36d8a491a09 0xa64df83f105a2 0xf643e810d1501 0xeda031c16f0101)))) (q (q (q (w 0x8b448681710416 0x417d82f903be 0x1fe00082f90c46 0x231a04bc12f0ae5) (w 0x417c80190c46 0x1a4c2008096817b 0xedc10586430cc2 0x8b417d82f903be)) (q (w 0x102c261833f0002 0x14e40ae84470856 0xc9c3bc86e31962 0x23944098759065e) (w 0xac17e80e3115e 0x129c114807f017a 0xedc10581490602 0xbec11682f903be))) (q (q (w 0x417c86230002 0x33c1998bda812f 0x266c24b839d00be 0xbf40718a130f7e) (w 0xbe40ef83b70416 0x17e00082fb045a 0x243c1d1825d0065 0x404b814500be)) (q (w 0xc1a02fc0bd00fe 0x4e432680390b5a 0x255448789e90f86 0x38c46b88e51cfa) (w 0x401582f905fa 0x32d4041838c8073 0x1efc205899b0e9e 0x284c2158503065e))))))) (q (q (q (q (q (q (w 0x2934114889b100e 0xc042ad8e7d149e 0xac17c82fd01c6 0x18a402f80bd0002) (w 0xd4c466408380fe 0x52417e80e30106 0x2f402f83b70416 0x8b417c81df00fe)) (q (w 0xfea041c00105f6 0x1f0c205864d04ee 0x1de44f485050ac2 0x25540138a85065e) (w 0x23a446d88170eb2 0x82c0a48083116e 0x156c01c8c7b076e 0x38c17d81df045a))) (q (q (w 0x401582f905fa 0xe605e805f00fe 0xf84735863d0cf1 0x77c2338e690066) (w 0x243c344800105f6 0x38c46b84711556 0x1fc00082f905fa 0x33fc05e805f0072)) (q (w 0x6bc00240338072 0x17e00c88c68073 0x27a03fc00105de 0x1543ef83fd05ce) (w 0x8844fb85e516d6 0x11ac05085f90546 0x6415582b50fe2 0xcc00080d7045a)))) (q (q (q (w 0x2bd406740558b6e 0x8b4142808100f2 0xcec1eb8db88107 0xf943ef856d174a) (w 0x8c404185b70032 0x98c097822d062e 0x40e581e503d2 0xa8c2fc409788d6)) (q (w 0x25c1e78221057a 0x19403787f108d6 0x2742db803301ae 0x411681cb03ca) (w 0x8c40418e2d1616 0x98c0f98055062e 0x7140f281e9013a 0xcc116812f0396))) (q (q (w 0x1fc33080010056 0x2c4874055921a 0x202005c055121a 0x146c68a81271b3e) (w 0x402acc6b025e 0xac514400b8016 0x38b2041c0010016 0x140c05b80050356)) (q (w 0x293c27f8509034a 0xac15a87f1149a 0x22bc18084a70452 0xc5c60380330c52) (w 0x4bc116808306b6 0x239406b807f0016 0x25c432440838002 0x18a4000802b0106))))) (q (q (q (q (w 0x15600080550016 0x156c6b287310705 0x20e01980010056 0xddc1ab852d0009) (w 0xad43f881ab053e 0x401980d7045a 0x2eea04bc055121e 0x158429c842b183a)) (q (w 0x1cc44c489391322 0x204c04b82410e56 0x129c114802b0106 0x15445780010602) (w 0x20e03f800b11ca 0x204c5df8d650f85 0xab4158809704ae 0x129c114802b0ab6))) (q (q (w 0xcc00580550602 0x2e03f80010106 0x99402c8163048d 0x406b822d0442) (w 0x59410340598066 0x2040b1819303d2 0xa1402c80790542 0xd5c09781830366)) (q (w 0x1e62968001045a 0x140d5816d1025 0xa7c1ab852d00f2 0x156c041835b0016) (w 0xac01980d7045a 0x154487807f0002 0x38c1238e2c800b 0x5a005c001045a)))) (q (q (q (w 0x15448780050d12 0x7a40818206800b 0x41778004802f 0x8841538b6a800b) (w 0xbb202ac27f04c6 0x235a03cc00105e6 0x1541264083800a 0x8b400c81070632)) (q (w 0x4179803301ae 0x2b44071815e8033 0x1e400c82610502 0x8b404182f3019a) (w 0x15600280010056 0x17c3358dc911c9 0x6b4052407980aa 0x13b402880628107))) (q (q (w 0x6b4000822d0752 0x4116801680a3 0x1fc41618c32802f 0x2c1238a8901fa) (w 0x4116835b04c6 0xdfc0c8400b8066 0x8c40a48e690542 0x16b454c8c7280c7)) (q (w 0x40c05585750fe2 0xdfa04bc1e90762 0x27604183350f66 0x20c0c882590941) (w 0x35c00b805106fe 0x8b418e81ad0066 0x8b418e80630002 0x5e23381ad0002)))))) (q (q (q (q (q (w 0x272028c0970065 0x1447158017054e 0x1e471b84670016 0x11c433580010c52) (w 0x2ada005c05500be 0x64a00bc37700ce 0x17e40a585b91c8a 0x61c14c82a10102)) (q (w 0xddc116831d0bb6 0x39a472240518002 0xc74132805903ca 0x1660008377045a) (w 0x18e16d81330ab1 0x35c02c818700a2 0x146000801706ee 0x14409580631c55))) (q (q (w 0x156c07b8813002e 0x2404457803301ae 0x2394002800106ee 0x15402f800b121e) (w 0x97c30787b2800b 0xddc00286890962 0x16000800b121e 0x387c15782b31011)) (q (w 0x1a4420d80190226 0xbcc015822d0c3e 0x15403f8001000a 0xabc15988168017) (w 0x31ec00c81130a9a 0x141798055045a 0x6005807f0002 0x235c46380411121)))) (q (q (q (w 0xa0c040400591ca 0xa0c0f6400b85c2 0x40408480808033 0x1060ee81da8067) (w 0x40412640518212 0x4c40288ac30102 0x8b4463829305f2 0x2a02ac001000a)) (q (w 0xc6c105821102e2 0xbe411682ff04c6 0x15602a88d68017 0x15445e80ad1199) (w 0x640f74005800a 0x301200cc001045e 0x116a02ac0010922 0x24c30c8059974a))) (q (q (w 0xa140ba8055061a 0x2604106841280bf 0xee40a681770046 0x20402a83e502e6) (w 0x414282a90922 0xd3c2de805880c7 0x5ec62840598c32 0x774248805500c6)) (q (w 0xaa402f8207047a 0x95202fcab7050a 0x8c01f828b041a 0xee42de865d0c72) (w 0x1244040805507ca 0xaa411a822b0206 0x16402f40558002 0x296455b8055046a))))) (q (q (q (q (w 0x207c32e4055850a 0x12441f283b90b7a 0x8d402c80550506 0x296455b82850552) (w 0xd8c4c940558002 0x27144864059834e 0x17e4728891034e 0x1541f284f70771)) (q (w 0xa141548bc30922 0x1560008a59156e 0x14fc1f880b51be9 0x1c7436889911896) (w 0xfc0f98a231362 0xbdc10380230592 0x8d402a81dd0206 0x16427f850900be))) (q (q (w 0xa1415480ed0fe2 0x18bc480887f0916 0xd8c33088e5034e 0xe7c053403f9122) (w 0x1561b18b83034e 0x2624357899101dd 0x166395872d0e62 0xfc4098e2d00a9)) (q (w 0x240447888e50526 0x443f80051122 0x2040f18262807f 0x8b40978285062e) (w 0x311202ac13105f2 0x2c40df405f845a 0x102c1c283d1182a 0xcbc527872b0f96)))) (q (q (q (w 0x23ec48686290eb2 0x98c109826b05fe 0x2e0c097831705d2 0x1544098e2d00be) (w 0x2394015829305f2 0xc041168229115e 0x235c0008005007e 0x4240ee8214800b)) (q (w 0x14d201fc2e10102 0x3f40104055841e 0x18e0a280048043 0x18a033c0010525) (w 0x30e203cc0010526 0x1fe3f3826700de 0x2b640108bf30025 0x1d463b8e9907d6))) (q (q (w 0x1fc0d5828508d6 0x7f41b188dd0b2a 0x1e446f82f3110e 0x403180050012) (w 0x1fc2e48b648027 0xd8c46e8595044e 0x239a041c00103fa 0x4c3114097964e)) (q (w 0x271404b4013800a 0x1e40098155000a 0x25e17788868027 0x1600280790026) (w 0x18c00282931199 0x447840058002 0x18e1e580808027 0x35c203cc0dd0009)))))))) (q (q (q (q (q (q (q (w 0x377a04ec2f90416 0x93a04fc2f90422 0xfc32e80770be2 0x2a0203bc17105ba) (w 0x2e00284a70016 0x1de067863900ed 0xaec12782df0551 0x38ac005407780ee)) (q (w 0x2a0417c822d00a2 0x24344488005094e 0x5140028dc900f2 0x4b42df81ec8017) (w 0x1e600081c3023e 0x69c28382b1160d 0x141c0d389928143 0xd941af8ad6814b))) (q (q (w 0x204c11280a1014a 0x14480850700f2 0x19ac463800b121a 0x36c3bb4079800a) (w 0x2862838b350a72 0x19644a7801b01cd 0x3874218842d0102 0x28447d8abf173e)) (q (w 0x22449e88af144e 0x1eec448822d034e 0x18a428388f119f2 0x1b643b18b810002) (w 0xd6c1af88e315ae 0x69c04489010ae2 0x33e440987bb1122 0x4314850711e2)))) (q (q (q (w 0x6c1398c248037 0x2c0028507034e 0x108c471401b80f2 0x2c2473e897516f2) (w 0x23c446381a708e2 0x1e400d88af1202 0x400580050a0e 0x1e613c81ec8037)) (q (w 0x15c0048b2700c1 0x15e00d800505de 0x202a030c6290ccd 0xd7c47186d90142) (w 0x56449e808900c2 0x1344444888d1116 0x69c3dd862910fe 0x2417780010a0e))) (q (q (w 0x15c00d800b000a 0x2c32f88e68017 0x1c0408c830a8037 0x1408e893312ae) (w 0x55409f405786c6 0x20c1f4825b00ca 0x1fc3b4846b0776 0x1b240a281fd0b2a)) (q (w 0x4741b184ff00ae 0x6c31488dd0b4e 0x2c00488df000a 0x12a448d401b8002) (w 0x41c18c835b03e6 0x27ac179822d0226 0x6c04b407f92ae 0x61200dc00b11ca))))) (q (q (q (q (w 0x7e08e8b17003e 0x238444f8a1d1b01 0x6c45e800508e2 0x20e000800b11ba) (w 0x18a423887231a09 0x47400d88bd0cd6 0x1fe204bc0050016 0xb4404183d10406)) (q (w 0x1ee43ab8271012e 0x15c2d383630e52 0x239400488df0aaa 0x19ac31488dd023a) (w 0x14005801b117a 0x396c13440578002 0x221c47282f3060a 0x22f4335847100ae))) (q (q (w 0x20e00580050036 0x11ac13186310291 0x38c3f38279040a 0x69409f813b00de) (w 0xabc48e880909fe 0xbcc116893100fe 0x15c443802b0aaa 0x1400d88bd0cd6)) (q (w 0x2446f80830b2a 0x400588dd11ca 0x19640f586fe80ff 0x1d5c5f88aa117ba) (w 0x22403f87290d92 0x238444f802b0106 0x22f4335862911ba 0x15c44380050036)))) (q (q (q (w 0x3302002c0010016 0xec347846703c2 0xf1c249400b8002 0x34a400a80810faa) (w 0x345423381ad050a 0x87401b40158002 0x1d8c07a809c8037 0xde116805103e2)) (q (w 0x23c401dccff0009 0xbcc54f40578002 0x2e28d800a80ff 0x13200ac51b0029) (w 0xf340708ac10c2a 0x63a026c4670132 0x2c41540838066 0x20ac21e80050a66))) (q (q (w 0xd2005c0050a66 0x5600280d1002a 0x1b4c49c82710279 0x1f443e587330e3e) (w 0x33fc00a800a812f 0x146c0784015800a 0x2664488005035a 0x6743f8804d0071)) (q (w 0x1f1460382f90e66 0x28a4509835b00be 0x8b401580991026 0x33fc002851b1122) (w 0x560058005002a 0x235a01cc5af0c89 0xe00280150006 0x2c0018caf100d)))))) (q (q (q (q (q (w 0x1446b807f110a 0x6c01a4003802a 0x11cc5b8400b800a 0x24cc4ab87010616) (w 0x51c005890c802b 0x22440028003094e 0x15f45b8405f85f2 0x24cc4ab87010616)) (q (w 0x1c1c2a982b680ff 0x2fbc50e87210702 0x1fc39487b90eae 0xd8c08e805706d2) (w 0x142c28684710c52 0x2ea04cc0030b4e 0xb1412185f901b2 0xeec3f8859308da))) (q (q (w 0xa5452e877b0346 0x2dc42e483f5178a 0x169c285850d006a 0x543dc80390e52) (w 0x2404457809911f6 0xbe4448811d06c6 0x2434314805f118e 0x1400184a7028e)) (q (w 0xf12050c00100ae 0xc2c0148ca70402 0x1f2c3e6871f0ece 0x1d2439c80a10fa2) (w 0x543dc8bef0072 0x1434285809911f6 0x231c23884350b4e 0x474457890100be)))) (q (q (q (w 0x243402b862906c6 0x1400184a7028e 0x1dea014c2f91122 0xa1a050c57b0af2) (w 0x302c3e88d810e3e 0x2fbc01c80a119e2 0x4742aa807f0f72 0x11c402b862906c6)) (q (w 0x166203fc0030b4e 0x23ec00a87b90072 0x169c286850b00fe 0x18a4014805f118e) (w 0x4741b18147121a 0x15c00282f91122 0x22bc4808003094e 0x20c10680768053))) (q (q (w 0x2a0434782cf05ba 0x14299882b0136 0xa4005805f894e 0x54c163400b8006) (w 0xfc019808104f2 0xa6c124403f80a2 0x9f40eb82c101c6 0x84404f835b04c6)) (q (w 0x14401b8e2b007e 0x2c448822d0056 0xc014805f0c86 0xde03f80988017) (w 0xadc5e2871917ad 0x47431483810aa6 0x1c8438383630006 0x1ca43dc803917de))))) (q (q (q (q (w 0x142c01b88fb002a 0x4741b185a70a1a 0x18a4457890100ae 0x2c463802900be) (w 0x77471540158006 0x27c010821503fe 0x2740208e2a806f 0x27c01b80210292)) (q (w 0xcc40104037845a 0x4540f182151c56 0x8b401b826303ae 0x11c471b80151122) (w 0xa402f800b118e 0xbac346400b8006 0x52c08a8d5703da 0x212461980fd02de))) (q (q (w 0x560008e3b035a 0x116416181490031 0x17245b28015057a 0xeec67887f109fe) (w 0x119c04b8af30b4e 0xd400d88c703f6 0x35dc0a3890d0c52 0x2c253800506c6)) (q (w 0xc448811d1202 0x403c81da802b 0xf8c02d80328033 0xb403a89b3074e) (w 0x21ba014c22d05be 0x115c3e28e2b0e66 0xa46d28a130146 0xd6c02387f1035e)))) (q (q (q (w 0x4d4409890d1452 0xc25384670036 0x54002802b0016 0x7245168b208037) (w 0x246c57f8d948053 0xdec4988957072a 0x3a408d87290e56 0x2a24579838701e6)) (q (w 0x19ac3148471056a 0xd6030866a805b 0x5bc715810f1865 0xdcc318403785ea) (w 0x82471540398292 0x207413183471b7a 0xe401b8e3b0146 0xb43f8803509fe))) (q (q (w 0x6b401588af1202 0x119c33584711c6e 0x1cd409f4005800a 0xe845828bdc805b) (w 0x46c08b8d250d42 0x1a4692403588e2 0x3492016c02d0e76 0xe5458c86cb0cb2)) (q (w 0x238c01a802d1b02 0x224238836506be 0x15c001866b0c52 0xac00d88c7000a) (w 0x2c48088af002a 0xfda001c03b0006 0x12e4035800d0a4e 0x162a18681051e))))))) (q (q (q (q (q (q (w 0x992005c0030785 0x243a00ac08d0572 0xc46b890d036e 0x2a04002890e8037) (w 0x243400d8003094e 0xb626f82a48037 0x127c606821f0c0d 0xb44d480330102)) (q (w 0x344165847d0bf6 0xc48788d70c86 0x7ac1df800a805b 0x24e45df86ff0d56) (w 0x15544c48a251312 0xde1ae8382806b 0x1aac3bc84330015 0xdc2aa80b9006a))) (q (q (w 0x24c171400b834e 0xf94248821903ba 0xcfc25f8adb073a 0x14e42b084470892) (w 0x1e544c488bf1322 0xc15481a70f1e 0x2e061800a806b 0x264429c84331775)) (q (w 0x1cac3988939117e 0xc0d385550016 0x2b6c2ae8c668017 0x22fc49c8989067e) (w 0xd8432740398006 0x158422480388077 0x1b4c3c080398a72 0x28940f588b901fe)))) (q (q (q (w 0xec56b86ff1312 0xfe06181a7006e 0x248411b88b901fd 0x1bfc56b803f0d96) (w 0x69c06180370076 0x1cc44c88038806f 0xd400580370e56 0x21fc14280ed0fe2)) (q (w 0x231c0d388d71202 0x4c00d8891005a 0x2e000857702b6 0x239200ac0151865) (w 0x235c487800b083e 0x10ac604400b8006 0x14e413780af003a 0x1de450781411962))) (q (q (w 0x1d6419780590d96 0x204c716802f1202 0x88c0ec401d918e 0xc9465f84910582) (w 0xc0c20c83cf0252 0x428c868908ce 0xb4005801d11ca 0x4c00d857702b6)) (q (w 0x400188d7121e 0x14141de806c8017 0x24e41c58ae2805b 0xf041f984af0eca) (w 0xd623885550242 0x2044d9882301f1 0xde4ef80bf043a 0xe628284491cad))))) (q (q (q (q (w 0x26fc2d88adf0185 0x287c1b08039059a 0x99201cc1a7023a 0x6ac059808d018a) (w 0x23b401c87f1164a 0x23940d38ca30192 0x190c009887f006e 0x47448789010036)) (q (w 0xde001800b1122 0x1cdc32684070ac5 0x16c439b403f8b5e 0x1c0a020c08b0e9e) (w 0x1e1c1c4856904da 0x101c3e287bf0e66 0x1042d787370c9a 0x32401c8c5d06c2))) (q (q (w 0x4742aa802d1946 0xe408288e48073 0x21fc01b8813005e 0x240400d86430026) (w 0xc0058891121e 0xd41668d96805f 0x2c6407480f31946 0x109428281a7023a)) (q (w 0x2cc00a403588e2 0x2c940d5814f052e 0x38c27f80350fe2 0x21fc0d38b19084a) (w 0x11c408e890f1202 0xbc46384351026 0x4c00d88910016 0x370448740138006)))) (q (q (q (w 0x14840d680030002 0x10d4409801311ca 0x6c321802f118e 0xc0058891121e) (w 0x20414486b28017 0x8b41ba80108027 0xcc009401185f2 0x75c13d82448027)) (q (w 0xc6418a805302ce 0x1440f880130422 0x4e00882f9045a 0x5601081490429) (w 0x243c17c829f11ad 0x4e200dc0030016 0xc005890f05f2 0x19e42f68250805f))) (q (q (w 0xbe432486271622 0x13fc001890f06ee 0x1f44c3811312d6 0x1f0c3358e2d045a) (w 0x544098a6f13d2 0x44017800703ba 0x243c00988c705f2 0x6c2bb815b0016)) (q (w 0x32003c0010006 0xa2c30b85c107a6 0x8c0ee8091040e 0x1ab404082650292) (w 0x23b41428cfd018e 0x23ec2e9821d0a5a 0x235c23e890f000e 0xcc606400b8006)))))) (q (q (q (q (q (w 0x5ac1e689ab0f6a 0xc23e890f0ba6 0x243c46b805d0016 0x2e001800711f6) (w 0x84102823d040d 0xb9469386170292 0x23ec2e98beb00aa 0xc48788d7000e)) (q (w 0x5ac486800b003a 0x23c402e85d311ca 0x235c487800711f6 0x206a005c0010006) (w 0xfbc55b800d0046 0x13fc58f80850d5a 0x47462e8c7f06b6 0x174c002890d034e))) (q (q (w 0x224400388fb0016 0x1dda008c003121e 0x287a009c7810b56 0x53c02587f106b6) (w 0x17046a683c9001a 0x4c29f84470bf2 0x38c21a88131202 0x47458c80e901e6)) (q (w 0x174c16981a708e2 0xc000890f11f6 0x31c35682650046 0x10d4409890f0ba6) (w 0xb4c238842509fe 0x21fc448800b0022 0x2e001800711f6 0x243c003830911f5)))) (q (q (q (w 0x2e001800b11ca 0xbe448782bf11f5 0xc003800b045a 0x87c00c4007828a) (w 0xd840fa819e8017 0x14dc4df4011800e 0x2efc324862b0027 0x36b449c89910b5e)) (q (w 0x67415a872b0e62 0x5600381a11612 0x66235807501a5 0x305c16f8169009d) (w 0x2864269800d00ea 0x11640d5846b0436 0x1fd200dc21d05ee 0xfa400d8065151e))) (q (q (w 0x69c00683bb08a2 0x28642ca81fd0ed2 0x243c00488ff0436 0x47403888f5043a) (w 0x400180070526 0x1c15a8e008037 0x1aac4c581888043 0xa4364836106ba)) (q (w 0xfa4032813f1602 0xef401087f508d6 0x16540fe87690776 0x66c487800911fe) (w 0xa4c08e801b102e 0x1c00188f51212 0xbbc487401b8002 0x6e001801b112a))))) (q (q (q (q (w 0xc00d8785121d 0x8e03380068037 0x4fc3f8806501a5 0xa6003811d131a) (w 0x312c01d80c30025 0x4740d38ca30192 0x1b4c3c086d10e62 0x30cc5d8800a8027)) (q (w 0x4c3f882530356 0x8744768ab70052 0x1c62181a71202 0x1b4c498801e8017) (w 0x19343e287b90e3e 0x2b5c28280410b5e 0x445848c7f002a 0x324651800b1026))) (q (q (w 0x69c6bb8005121a 0x310c478890110fe 0x1c00d8023023a 0x6c62188910002) (w 0x2e62188e4800b 0x252002c01b000a 0x99426f83a708ba 0x8b4600808501aa)) (q (w 0xb5c486401186ee 0x165457640159886 0x7cc47d82330aaa 0x351400881cf004a) (w 0x2aec6a7811301f6 0x22bc478822d0cb2 0x643f8806f02b2 0x40038c430ec6)))) (q (q (q (w 0x1b4439881a88023 0x643f882b50022 0x310c14981a70ec6 0x4600080070036) (w 0xad41668dab160d 0xfc3a4401f800e 0x1b2011c027005a 0xe9c6d583e50776)) (q (w 0x4dc58f800d080a 0x165401140258ba6 0x50c0224023800e 0x101416386eb010e) (w 0x9458f800d00ea 0x8c47d85d3026e 0x1d5435d801f0fe2 0x44c08b885f1ad2))) (q (q (w 0x23c458488af1202 0x69c5658c430526 0x23ea00fc001000e 0x1946b480250046) (w 0x4ec09f87f101ca 0x22bc480801f00e6 0x310c0d3829311e2 0x34ea00fc001000e)) (q (w 0x1cc45df83890d46 0x7c36586d11272 0x204c5848377002e 0x310c48088f10022) (w 0x6c00a81a70602 0x140008003000e 0x18a002c01b0016 0x3046f482c70522))))))))) (q (q (q (q (q (w 0x17640be818102f2 0x148411d8da5047e 0x6c34484431886 0xa344634005800a) (w 0x2632002c003000a 0x400382930026 0x414988e48017 0xbbc44a4011800e)) (q (w 0x5624580048027 0x1a00dc003121d 0x10840b7401f8352 0x6a43f84023842e) (w 0x329c03a8b40804b 0x1d843b6814b0a76 0x14fc6ff8031088e 0x73427f80e30fe2))) (q (q (w 0x742128b190016 0x19ac23881a7023a 0x23c445789010022 0x1400d889111ca) (w 0x2e0008015000e 0x23c01188330291 0x52c09283988047 0x640d5800f0222)) (q (w 0x8e2007c00706ee 0x25545128bbf03f2 0x1cb44c489390dde 0x1bc15a801f0e56) (w 0x240447d800f0fe2 0x23c40158b09115e 0x400280070cd6 0x640d58022801f)))) (q (q (q (w 0x14e40748e4c8047 0x26444aa8a250cb2 0x1cb439889890d5e 0x1fc400f80278e56) (w 0x21400684050046 0x240400785d3163e 0x5c478802b115e 0x4003800506ee)) (q (w 0x340118024801f 0x23ec2e98b1f010a 0x5c1bb800f0b2a 0x23c4472800b003a) (w 0x1c00d80110cd6 0x9c0008015000a 0x21458f800d080a 0x3c2ca88fb0ba6))) (q (q (w 0x23c4480801d06ee 0x19ac005802b115e 0x1400d88e50022 0x2e0008015000e) (w 0x1fc403782b50195 0x23ec2ca81fd159e 0x107c344852f1026 0x4003851911e2)) (q (w 0x3600d800b1122 0xe8c12c822106ad 0x14643fb822d009a 0x34003800b0036) (w 0x148414b8018801b 0x10c57987f10362 0x235c08e84351026 0x3e00280071122))))) (q (q (q (w 0x38b43138c3f14dd 0x1554054881304be 0x23c43448b2f11f6 0x3c46b8471007a) (w 0x1400d800b001a 0xa4a005c001002a 0x1e140008007094e 0x2a006c00b0006)) (q (w 0x36006800f9886 0x165445b807b0219 0x2c00488ff11ea 0x1c001800d11b6) (w 0x23a40098001000a 0x2c62180030016 0x2c00681508023 0x23d200bc0030022))) (q (q (w 0x4008800b19e6 0x37c3fa40198006 0x47421a8021102e 0x190c0048c430092) (w 0x7f400b800d021a 0x2c34880190b2a 0x5400280030022 0x23fa000c0070002)) (q (w 0x2c0048001001e 0x3c00940018006 0x80030016 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h28 h30 h32 h44 h46 h58 h59 h64 h79 h100 h108 h116 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753081 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3947,(R u1 Z5 1),(R u1 Z5 1)⟩,Z953,(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨(R Z188 u76 76),Z4052,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1107 85),(R u121 Z2100 121),(R u120 Z3292 120)⟩,⟨⟨Z495,(R Z4156 u60 60),Z495,Z495⟩,Z1341,Z2383,Z3525⟩,⟨(R u79 Z758 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2616 u59 59),Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,Z985,(R u101 Z1940 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u79 Z334 79),Z4086,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1167 85),(R (R Z2167 u108 108) u122 122),Z3325⟩,⟨Z532,Z1424,(R u79 Z2418 79),Z3591⟩,⟨(R u32 Z793 32),Z1732,(R u37 (R u21 Z2719 21) 37),Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4011 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u101 Z1998 101),Z3155⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,(R u120 Z1221 120),(R u37 Z2290 37),Z3395⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1496,Z2475,Z3649⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,(R u120 Z2795 120),Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4031 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1065 85),(R u120 Z2051 120),Z3211⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,Z1282,Z2362,Z3456⟩,⟨(R (R Z697 u30 30) u46 46),(R u32 Z1558 32),Z2560,Z3715⟩,⟨Z925,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2850,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3952,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨(R Z272 u5 5),Z4057,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1112 85),Z2112,(R u120 Z3298 120)⟩,⟨⟨Z505,Z4160,Z505,Z505⟩,(R (R Z1365 u28 28) u59 59),Z2390,Z3563⟩,⟨(R u79 Z771 79),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2636,Z3780⟩⟩,⟨⟨⟨Z61,Z3995,Z61,Z61⟩,Z996,(R u37 Z1959 37),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z346 79),Z4090,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1171 85),Z2188,Z3333⟩,⟨Z554,(R (R Z1443 u76 76) u96 96),Z2425,Z3614⟩,⟨(R u32 Z797 32),(R u100 Z1750 100),(R u101 (R u85 Z2745 85) 101),Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4015,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1036,Z2020,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,Z1235,(R u101 Z2307 101),Z3432⟩,⟨(R (R Z644 u5 5) u15 15),Z1543,(R Z2483 u108 108),Z3665⟩,⟨Z896,(R u100 Z1797 100),Z2806,Z3881⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4036,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2055 100),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u12 Z463 12),Z4140,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2368,Z3505⟩,⟨Z717,Z1571,(R Z2566 u58 58),Z3721⟩,⟨Z929,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2888 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u37 Z1915 37),(R u121 Z2940 121)⟩,⟨⟨Z290,(R Z4062 u60 60),Z290,Z290⟩,(R u21 Z1133 21),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z3307 120)⟩,⟨⟨(R Z511 u76 76),Z4167,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1375,Z2409,Z3569⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1677 1) 37),(R (R Z2644 u116 116) u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1008,(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨⟨Z369,(R Z4098 u60 60),Z369,Z369⟩,(R u32 Z1193 32),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨Z558,(R Z1470 u30 30),Z2429,Z3618⟩,⟨Z818,(R u100 Z1754 100),Z2771,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1041 u116 116),(R u120 (R u100 Z2043 100) 120),Z3198⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),(R u101 Z2316 101),Z3437⟩,⟨Z651,(R Z1547 u96 96),(R Z2487 u108 108),Z3690⟩,⟨Z901,(R u100 Z1801 100),(R Z2830 u56 56),Z3886⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4041,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1080 21),(R u57 Z2067 57),Z3245⟩,⟨⟨(R u12 Z473 12),(R Z4145 u60 60),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1317,Z2372,Z3512⟩,⟨Z721,(R u79 Z1595 79),(R (R Z2589 u116 116) u122 122),Z3752⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),(R u120 Z2900 120),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3982,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨(R Z297 u69 69),Z4082,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),Z2148,Z3319⟩,⟨(R u12 Z520 12),(R Z1391 u123 123),Z2414,Z3575⟩,⟨(R u32 (R u12 Z789 12) 32),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1014 u28 28),(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨Z378,Z4102,Z378,Z378⟩,Z1214,(R (R Z2220 u108 108) u123 123),Z3372⟩,⟨(R (R u12 Z586 12) u28 28),(R u85 Z1487 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),Z1763,(R u120 Z2791 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u120 Z2047 120),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),Z2356,Z3447⟩,⟨Z671,(R Z1552 u96 96),Z2537,Z3708⟩,⟨Z921,(R u100 Z1845 100),(R u120 Z2840 120),Z3900⟩⟩,⟨⟨⟨Z179,(R Z4047 u60 60),Z179,Z179⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R Z3260 u123 123)⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,(R Z1337 u122 122),Z2377,Z3519⟩,⟨(R u79 Z753 79),(R u79 Z1599 79),Z2600,Z3759⟩,⟨Z943,(R u101 Z1892 101),(R u120 (R Z2908 u116 116) 120),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3948,(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57)⟩,⟨⟨Z258,Z4054,Z258,Z258⟩,(R u85 Z1108 85),(R u121 Z2102 121),Z3293⟩,⟨⟨Z502,(R Z4157 u60 60),Z502,Z502⟩,Z1352,Z2385,Z3545⟩,⟨(R u79 Z761 79),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2618 u59 59),Z3775⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,Z988,(R u101 Z1941 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z335 79),Z4087,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1168 85),(R Z2168 u122 122),Z3327⟩,⟨(R Z538 u15 15),Z1429,Z2420,Z3596⟩,⟨(R u32 (R u12 Z794 12) 32),(R Z1734 u36 36),(R u37 (R u21 Z2720 21) 37),Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1023,(R u101 Z2000 101),Z3158⟩,⟨⟨Z403,Z4118,Z403,Z403⟩,(R u120 Z1224 120),(R u37 Z2291 37),Z3399⟩,⟨Z618,Z1532,Z2476,Z3651⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1787 u36 36),Z2796,Z3878⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,(R u85 Z1066 85),Z2052,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,Z1288,Z2365,Z3458⟩,⟨Z698,(R u32 Z1560 32),(R Z2562 u58 58),Z3716⟩,⟨Z926,(R (R u100 Z1866 100) u108 108),Z2851,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3953,(R u65 Z22 65),(R u65 Z22 65)⟩,Z967,(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨⟨Z284,Z4058,Z284,Z284⟩,Z1128,Z2117,(R u120 Z3301 120)⟩,⟨⟨(R Z506 u76 76),Z4161,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R Z1366 u28 28) u59 59),Z2394,Z3564⟩,⟨(R u79 Z772 79),Z1659,Z2639,Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3996,(R u65 Z62 65),(R u65 Z62 65)⟩,Z999,(R u37 Z1960 37),(R u57 Z3111 57)⟩,⟨⟨(R Z349 u69 69),Z4092,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,(R (R Z2191 u44 44) u59 59),Z3334⟩,⟨(R u79 Z555 79),(R (R Z1445 u76 76) u96 96),(R u79 Z2426 79),Z3615⟩,⟨(R u79 Z805 79),(R u100 Z1751 100),(R u101 (R u85 Z2746 85) 101),Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1037 u116 116),Z2026,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4123,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),(R u101 Z2310 101),Z3433⟩,⟨(R u79 Z645 79),Z1544,(R Z2484 u108 108),Z3668⟩,⟨Z897,(R u100 Z1798 100),Z2823,Z3882⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4037,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1076,(R u120 (R u100 Z2056 100) 120),Z3239⟩,⟨⟨(R u12 Z470 12),Z4141,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R Z1312 u28 28) u58 58),Z2369,Z3508⟩,⟨Z718,(R Z1579 u15 15),(R Z2567 u58 58),Z3722⟩,⟨Z930,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2893 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3958 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z291,Z4063,Z291,Z291⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),(R Z3313 u96 96)⟩,⟨Z512,Z1384,Z2411,Z3570⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1678 1) 37),(R (R Z2645 u116 116) u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1010 u28 28),(R u37 Z1972 37),(R u57 Z3124 57)⟩,⟨⟨Z371,Z4099,Z371,Z371⟩,(R u32 Z1196 32),Z2214,Z3341⟩,⟨(R Z562 u76 76),(R u85 Z1475 85),Z2435,Z3619⟩,⟨(R (R Z829 u76 76) u96 96),Z1755,(R Z2776 u56 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4021,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),(R u100 Z2044 100),Z3200⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),(R u101 Z2317 101),Z3439⟩,⟨(R u79 Z656 79),(R Z1548 u96 96),Z2488,Z3691⟩,⟨Z903,Z1808,(R u120 Z2837 120),Z3896⟩⟩,⟨⟨⟨Z173,Z4042,Z173,Z173⟩,(R u21 Z1082 21),(R u57 Z2070 57),Z3246⟩,⟨⟨(R u12 Z474 12),Z4146,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1325,Z2373,Z3514⟩,⟨Z722,(R u79 Z1596 79),(R (R Z2591 u116 116) u122 122),Z3755⟩,⟨Z936,(R u101 Z1889 101),(R u120 Z2905 120),Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,Z982,(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z298 u69 69),Z4083,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),Z2161,Z3321⟩,⟨(R u12 Z521 12),(R Z1392 u123 123),(R u79 Z2415 79),Z3577⟩,⟨(R u12 Z790 12),(R u101 (R u65 Z1704 65) 101),Z2700,Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1015 u28 28),(R u101 Z1995 101),(R u121 Z3143 121)⟩,⟨⟨Z396,Z4114,Z396,Z396⟩,(R u120 Z1215 120),(R (R Z2221 u108 108) u123 123),Z3375⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u85 Z1488 85),(R (R Z2459 u46 46) u64 64),Z3639⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,(R u120 Z2792 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1061 85),(R u100 Z2048 100),(R Z3207 u122 122)⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),Z2358,Z3449⟩,⟨(R Z693 u46 46),Z1553,Z2541,Z3710⟩,⟨Z922,(R u100 Z1848 100),(R u120 Z2841 120),Z3901⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4048,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1104 85),(R u57 Z2083 57),(R Z3262 u123 123)⟩,⟨⟨Z484,(R Z4151 u60 60),Z484,Z484⟩,(R Z1338 u122 122),Z2379,Z3521⟩,⟨(R u79 Z754 79),(R Z1601 u96 96),Z2601,Z3760⟩,⟨Z944,(R u101 Z1894 101),(R u120 Z2909 120),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3950,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,Z1905,(R u57 Z2925 57)⟩,⟨⟨Z262,Z4055,Z262,Z262⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R u120 Z3295 120)⟩,⟨⟨Z503,Z4158,Z503,Z503⟩,(R (R Z1363 u28 28) u59 59),Z2387,Z3546⟩,⟨(R u79 Z764 79),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2620 u59 59),Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,Z1957,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u79 Z343 79),Z4088,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1169 85),(R (R Z2169 u108 108) u122 122),Z3328⟩,⟨(R u79 Z550 79),Z1435,(R u79 Z2421 79),Z3610⟩,⟨(R u12 Z795 12),(R Z1735 u36 36),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4013,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1027,Z2009,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z404,Z4119,Z404,Z404⟩,(R u120 Z1227 120),(R Z2299 u46 46),Z3417⟩,⟨(R (R Z639 u5 5) u15 15),Z1533,Z2477,Z3661⟩,⟨Z883,(R Z1788 u36 36),Z2797,Z3879⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,(R u85 Z1068 85),(R u120 Z2053 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u12 Z460 12),(R Z4138 u60 60),(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R Z1309 u28 28) u30 30),Z2366,Z3488⟩,⟨Z700,(R u32 Z1562 32),(R Z2563 u58 58),Z3718⟩,⟨Z927,(R (R u100 Z1867 100) u116 116),Z2858,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z287,Z4059,Z287,Z287⟩,(R u21 Z1130 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3302⟩,⟨⟨(R Z507 u76 76),(R Z4165 u60 60),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1369,Z2399,Z3566⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u116 116) u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R u37 Z1961 37),(R u57 Z3112 57)⟩,⟨⟨Z353,Z4093,Z353,Z353⟩,(R u32 Z1187 32),(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨(R u79 Z556 79),(R (R Z1446 u76 76) u96 96),(R u79 Z2427 79),Z3616⟩,⟨(R u79 Z807 79),(R u100 Z1752 100),Z2753,Z3835⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1038 u116 116),(R (R Z2034 u36 36) u56 56),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4124,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3434⟩,⟨(R u79 Z647 79),Z1545,Z2485,Z3670⟩,⟨Z898,(R u100 Z1799 100),Z2824,Z3883⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4039,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1077 21),(R u120 Z2057 120),Z3240⟩,⟨⟨(R u12 Z471 12),Z4142,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2370,Z3509⟩,⟨Z719,(R u79 Z1591 79),Z2577,Z3724⟩,⟨Z932,(R u37 Z1875 37),(R u120 Z2894 120),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3959,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨Z293,Z4064,Z293,Z293⟩,(R u21 Z1142 21),(R (R Z2142 u46 46) u58 58),Z3317⟩,⟨(R u12 Z515 12),(R Z1389 u123 123),(R u79 Z2412 79),Z3572⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2651,Z3791⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1011 u28 28),(R u101 Z1985 101),(R u121 Z3132 121)⟩,⟨⟨Z372,Z4100,Z372,Z372⟩,(R u32 Z1199 32),(R (R Z2217 u108 108) u123 123),Z3351⟩,⟨(R u12 Z566 12),(R u85 Z1481 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3620⟩,⟨Z830,Z1757,(R Z2777 u56 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1052 21),(R u120 Z2045 120),Z3204⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3443⟩,⟨(R u79 Z657 79),(R Z1549 u96 96),(R u57 Z2490 57),Z3696⟩,⟨Z908,Z1811,(R u120 Z2838 120),Z3898⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4044,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1083 21),(R u57 Z2074 57),(R Z3258 u123 123)⟩,⟨⟨(R u12 Z475 12),Z4147,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1328,Z2374,Z3515⟩,⟨Z723,Z1597,(R (R Z2593 u116 116) u122 122),Z3756⟩,⟨Z941,(R u101 Z1890 101),(R u120 (R Z2906 u116 116) 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3984,(R u1 Z36 1),(R u1 Z36 1)⟩,Z983,(R u101 Z1938 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z331 79),Z4084,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1159 85),(R (R Z2164 u108 108) u122 122),Z3322⟩,⟨(R u12 Z522 12),(R Z1393 u123 123),Z2416,Z3578⟩,⟨(R u32 Z791 32),Z1712,(R u37 (R u21 Z2710 21) 37),Z3810⟩⟩,⟨⟨⟨Z87,Z4007,Z87,Z87⟩,Z1017,(R u101 Z1996 101),(R u121 Z3144 121)⟩,⟨⟨Z400,Z4115,Z400,Z400⟩,(R u120 Z1218 120),(R Z2222 u123 123),Z3378⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u85 Z1490 85),(R (R Z2460 u44 44) u64 64),Z3644⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,(R u120 Z2793 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u120 (R u100 Z2049 100) 120),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4133,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1277 121),Z2359,Z3452⟩,⟨(R (R Z694 u30 30) u46 46),(R u32 Z1554 32),Z2553,Z3712⟩,⟨Z923,(R u100 Z1851 100),(R u120 Z2842 120),Z3902⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4049,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1105 85),(R u121 Z2093 121),(R Z3263 u123 123)⟩,⟨⟨Z491,Z4152,Z491,Z491⟩,(R Z1339 u122 122),Z2380,Z3522⟩,⟨(R u79 Z756 79),(R u32 Z1614 32),Z2613,Z3762⟩,⟨Z945,(R u101 Z1895 101),(R u120 (R Z2910 u116 116) 120),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3951,(R u65 Z19 65),(R u65 Z19 65)⟩,Z957,(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨(R Z270 u5 5),Z4056,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1111 85),(R u121 Z2109 121),Z3296⟩,⟨⟨Z504,Z4159,Z504,Z504⟩,(R (R Z1364 u28 28) u59 59),Z2388,Z3550⟩,⟨(R u79 Z770 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2632,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,Z990,Z1958,Z3105⟩,⟨⟨(R u79 Z344 79),Z4089,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1170 85),Z2170,Z3331⟩,⟨(R u79 Z551 79),(R (R Z1441 u76 76) u96 96),(R u79 Z2424 79),Z3613⟩,⟨(R u32 (R u12 Z796 12) 32),(R u100 Z1749 100),(R u101 (R u85 Z2742 85) 101),Z3825⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4014,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1029,Z2011,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z405,(R Z4121 u60 60),Z405,Z405⟩,(R Z1229 u96 96),(R u101 Z2304 101),Z3427⟩,⟨(R (R Z640 u5 5) u15 15),Z1536,(R Z2482 u108 108),Z3663⟩,⟨Z894,(R u100 Z1796 100),Z2804,Z3880⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4034,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1069 85),(R u120 (R u100 Z2054 100) 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u12 Z462 12),Z4139,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2367,Z3500⟩,⟨Z705,Z1566,(R Z2565 u58 58),Z3719⟩,⟨Z928,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2887 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u37 Z1912 37),(R u121 Z2939 121)⟩,⟨⟨Z288,Z4060,Z288,Z288⟩,(R u21 Z1131 21),(R (R Z2139 u44 44) u46 46),(R u120 Z3304 120)⟩,⟨⟨(R Z508 u76 76),(R Z4166 u60 60),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1372,(R Z2408 u15 15),Z3568⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u116 116) u123 123),Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1002,(R u37 Z1969 37),(R u57 Z3117 57)⟩,⟨⟨Z365,(R Z4097 u60 60),Z365,Z365⟩,(R u32 Z1190 32),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨(R u79 Z557 79),(R u21 Z1461 21),(R u79 Z2428 79),Z3617⟩,⟨(R u79 Z812 79),(R u100 Z1753 100),Z2770,Z3841⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1040 u116 116),(R u100 Z2042 100),Z3187⟩,⟨⟨(R u1 Z421 1),Z4125,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3436⟩,⟨(R u79 Z648 79),Z1546,(R Z2486 u108 108),Z3689⟩,⟨Z899,(R u100 Z1800 100),(R Z2829 u56 56),Z3885⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4040,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1079 21),Z2064,Z3241⟩,⟨⟨(R u12 Z472 12),Z4143,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1316,Z2371,Z3510⟩,⟨Z720,Z1592,(R (R Z2588 u116 116) u122 122),Z3733⟩,⟨Z933,(R u37 Z1879 37),(R u120 Z2899 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3960,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨(R Z295 u69 69),Z4081,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1144 21),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3318⟩,⟨(R u12 Z516 12),(R Z1390 u123 123),Z2413,Z3574⟩,⟨(R u12 Z788 12),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2668 u36 36) u56 56) u60 60),Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1013 u28 28),(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨⟨Z374,Z4101,Z374,Z374⟩,(R Z1205 u56 56),(R (R Z2219 u108 108) u123 123),Z3352⟩,⟨(R u12 Z567 12),(R u85 Z1482 85),(R (R Z2457 u44 44) u46 46),Z3632⟩,⟨(R u21 (R u1 Z836 1) 21),Z1758,(R u120 Z2790 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z441 65),(R Z4130 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),Z2325,Z3446⟩,⟨(R u79 Z660 79),(R Z1550 u96 96),(R u121 Z2516 121),Z3707⟩,⟨Z920,Z1817,(R u120 Z2839 120),Z3899⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4045,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1086 21),(R u57 Z2076 57),(R Z3259 u123 123)⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,(R Z1336 u122 122),Z2375,Z3517⟩,⟨(R u79 Z752 79),(R u79 Z1598 79),Z2594,Z3758⟩,⟨Z942,(R u101 Z1891 101),(R u120 (R Z2907 u116 116) 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3985,(R u1 Z37 1),(R u1 Z37 1)⟩,Z984,(R u101 Z1939 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z333,Z4085,Z333,Z333⟩,(R u85 Z1166 85),(R (R Z2166 u108 108) u122 122),Z3323⟩,⟨Z528,Z1422,(R u79 Z2417 79),Z3579⟩,⟨Z792,Z1729,(R u37 (R u21 Z2716 21) 37),Z3816⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,Z1018,(R u101 Z1997 101),(R u121 Z3150 121)⟩,⟨⟨Z401,Z4116,Z401,Z401⟩,Z1220,Z2276,Z3380⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u85 Z1493 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3645⟩,⟨(R u85 (R u65 Z868 65) 85),Z1784,(R u120 Z2794 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),(R u100 Z2050 100),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4134,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1280 121),Z2361,Z3454⟩,⟨(R (R Z695 u30 30) u46 46),(R u32 Z1557 32),Z2554,Z3713⟩,⟨Z924,(R u100 Z1857 100),Z2849,Z3904⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4051,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1106 85),(R u121 Z2096 121),Z3291⟩,⟨⟨Z492,Z4153,Z492,Z492⟩,(R Z1340 u122 122),Z2382,Z3524⟩,⟨(R u79 Z757 79),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R Z2615 u59 59),Z3763⟩,⟨Z946,(R u101 Z1896 101),(R u120 (R Z2911 u116 116) 120),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
