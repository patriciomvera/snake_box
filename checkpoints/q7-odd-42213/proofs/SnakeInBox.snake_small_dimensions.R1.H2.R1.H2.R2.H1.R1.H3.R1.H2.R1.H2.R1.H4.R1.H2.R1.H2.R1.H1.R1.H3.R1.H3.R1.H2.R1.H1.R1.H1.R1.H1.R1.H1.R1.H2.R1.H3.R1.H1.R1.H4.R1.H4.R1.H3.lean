import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s2574673 : Store4 := (node (node (node (node (node (lf 57349) (lf 846776247694688404) (lf 2056419) (lf 12080472116)) (node (lf 82209907429036952849072136) (lf 14295867589) (lf 3375385) (lf 16644964464)) (node (lf 855771900466610318) (lf 51132995510293) (lf 3490133) (lf 855771900466610318)) (node (lf 1532079) (lf 16712016103) (lf 16644177936) (lf 1532079))) (node (node (lf 2483200005) (lf 4094124083) (lf 2056315) (lf 1597547)) (node (lf 10182836929063844724740) (lf 57729259987013) (lf 3457321) (lf 10182836929063844724740)) (node (lf 1859747) (lf 16644776088) (lf 3539297) (lf 1859747)) (node (lf 1433647) (lf 2056427) (lf 16644243480) (lf 1433647))) (node (node (lf 13355901063) (lf 16980091067) (lf 1139548160517701820) (lf 14227783764)) (node (lf 47830433718279) (lf 7315497029) (lf 3408183) (lf 47830433718279)) (node (lf 3154436103) (lf 193520556802128) (lf 3408241) (lf 3154436103)) (node (lf 3288702993) (lf 1957999) (lf 1335392) (lf 3288702993))) (node (node (lf 84122371432583) (lf 175926021586976) (lf 3326211) (lf 876640)) (node (lf 14563877001) (lf 62128917192783) (lf 3260743) (lf 14563877001)) (node (lf 11342766245) (lf 61029808136231) (lf 3391869) (lf 11342766245)) (node (lf 3959857203) (lf 13577312604388730732592) (lf 116559507521576) (lf 3959857203)))) (node (node (node (lf 1335429) (lf 170427658059798) (lf 1859763) (lf 138550545711156)) (node (lf 7674638256168252833928) (lf 1630279) (lf 3490073) (lf 7674638256168252833928)) (node (lf 6509830169) (lf 1531274456545656852) (lf 3424599) (lf 6509830169)) (node (lf 3288703013) (lf 16712081641) (lf 92369177608216) (lf 3288703013))) (node (node (lf 13221666949) (lf 12550824091) (lf 2072827) (lf 2031811)) (node (lf 14295408787) (lf 12101532530700077023300) (lf 3195179) (lf 14295408787)) (node (lf 10773096719422698307588) (lf 68725987057755) (lf 3457383) (lf 10773096719422698307588)) (node (lf 7449468967) (lf 68726792233005) (lf 12080021539) (lf 7449468967))) (node (node (lf 22541666164743) (lf 16980091053) (lf 17249050873) (lf 15772319828)) (node (lf 10256777027746147745798) (lf 14832771277) (lf 3350935) (lf 10256777027746147745798)) (node (lf 127005338443943) (lf 1859683) (lf 3506545) (lf 127005338443943)) (node (lf 7583703057) (lf 13503516619794991923246) (lf 1335403) (lf 7583703057))) (node (node (lf 92919001391241) (lf 581699) (lf 3514795) (lf 16912449632)) (node (lf 14832607373) (lf 62128917192777) (lf 3457353) (lf 14832607373)) (node (lf 11342749833) (lf 13208364209916567142438) (lf 3506557) (lf 11342749833)) (node (lf 12550840499) (lf 9445818464106941382832) (lf 11275165736) (lf 12550840499)))) (node (node (node (lf 1597575) (lf 16711590041) (lf 16712130791) (lf 14228676692)) (node (lf 1220629) (lf 47833655336967) (lf 3309861) (lf 1220629)) (node (lf 10805780625) (lf 990910679573102740) (lf 3277149) (lf 10805780625)) (node (lf 7315365933) (lf 1117024664621465768) (lf 10201137176) (lf 7315365933))) (node (node (lf 2617319431) (lf 8389107771) (lf 68727731888189) (lf 704584)) (node (lf 117110136316053) (lf 12101532530700077006856) (lf 3211569) (lf 117110136316053)) (node (lf 11342749829) (lf 68725987057741) (lf 3244397) (lf 11342749829)) (node (lf 16040583343) (lf 16175177933) (lf 1597603) (lf 16040583343))) (node (node (lf 40133852209157) (lf 516143) (lf 141304157634800) (lf 786518)) (node (lf 13745439023113) (lf 13758931085) (lf 3473729) (lf 13745439023113)) (node (lf 1384489) (lf 15906414757) (lf 3252619) (lf 1384489)) (node (lf 132503030849681) (lf 1080995317913796782) (lf 2031651) (lf 132503030849681))) (node (node (lf 11611021453) (lf 1630403) (lf 3211529) (lf 16644882534)) (node (lf 990895282853200012) (lf 16107839692) (lf 3244363) (lf 990895282853200012)) (node (lf 876591) (lf 9076870068535266164902) (lf 9663963152) (lf 876591)) (node (lf 33538661720085) (lf 1007667) (lf 138549740404776) (lf 33538661720085)))) (node (node (node (lf 1089541) (lf 16644472984) (lf 17249018089) (lf 1597536)) (node (lf 29138736029701) (lf 56630687883271) (lf 3309863) (lf 29138736029701)) (node (lf 811043) (lf 188022327394326) (lf 3440993) (lf 811043)) (node (lf 15906218149) (lf 1007723) (lf 126454038577176) (lf 15906218149))) (node (node (lf 4765048839) (lf 8389107757) (lf 1711436585126035516) (lf 1925192)) (node (lf 1237015) (lf 15705145538) (lf 3473717) (lf 1237015)) (node (lf 1368103) (lf 14832804045) (lf 3285391) (lf 1368103)) (node (lf 62125695688745) (lf 16980484301) (lf 14228414548) (lf 62125695688745))) (node (node (lf 40134926082057) (lf 4228358177) (lf 3227907) (lf 16107044950)) (node (lf 1261021641035644936) (lf 5436465223) (lf 3178821) (lf 1261021641035644936)) (node (lf 10920940892388331929636) (lf 129757540286628) (lf 3244411) (lf 10920940892388331929636)) (node (lf 132503030800529) (lf 13577312605488510992432) (lf 98967321215016) (lf 132503030800529))) (node (node (lf 9731956871) (lf 46734412161093) (lf 3178773) (lf 2031723)) (node (lf 1319067) (lf 5839151123) (lf 3457357) (lf 1319067)) (node (lf 1417379) (lf 62129454243881) (lf 9664266256) (lf 1417379)) (node (lf 1387141674136010772) (lf 1666398938913718322) (lf 116560312827956) (lf 1387141674136010772))))) (node (node (node (node (lf 155655) (lf 4228177943) (lf 2056403) (lf 15772057652)) (node (lf 6493974569610265067656) (lf 117111747289221) (lf 3408153) (lf 138554572243056)) (node (lf 1318945) (lf 1531274456545771588) (lf 3539285) (lf 1318945)) (node (lf 1925295) (lf 15638257833) (lf 138548129792016) (lf 1925295))) (node (node (lf 4630683653) (lf 8254890043) (lf 8389615707) (lf 16107044931)) (node (lf 10182981044251920580612) (lf 40136939708425) (lf 3506473) (lf 10182981044251920580612)) (node (lf 1351717) (lf 8255152219) (lf 3342691) (lf 1351717)) (node (lf 3288719399) (lf 1941613) (lf 138548666662936) (lf 3288719399))) (node (node (lf 13356032135) (lf 12685058221) (lf 1153060608667254972) (lf 14227865684)) (node (lf 5838675991) (lf 7315628109) (lf 3473719) (lf 5838675991)) (node (lf 6912598055) (lf 193520556802080) (lf 3441009) (lf 6912598055)) (node (lf 7583703085) (lf 62129856897103) (lf 15435874339) (lf 7583703085))) (node (node (lf 92918464454791) (lf 175925887369248) (lf 3350935) (lf 1925216)) (node (lf 7969714099905612644488) (lf 53331750395977) (lf 3375433) (lf 7969714099905612644488)) (node (lf 11879653543) (lf 13208364209916567371846) (lf 3416479) (lf 11879653543)) (node (lf 3557187603) (lf 141303419363565) (lf 11274993704) (lf 3557187603)))) (node (node (node (lf 1597573) (lf 170428463366166) (lf 1728691) (lf 589891)) (node (lf 1543675923) (lf 47834058006599) (lf 3522841) (lf 1543675923)) (node (lf 6509830161) (lf 990910679573217428) (lf 3473751) (lf 6509830161)) (node (lf 4094042157) (lf 16175145129) (lf 98966247473176) (lf 4094042157))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 16980598971) (lf 16912449603)) (node (lf 117110136283283) (lf 12101424440460528091144) (lf 3244331) (lf 117110136283283)) (node (lf 10773132750418740527108) (lf 68725718605909) (lf 3506535) (lf 10773132750418740527108)) (node (lf 7449600047) (lf 13429734148749316948012) (lf 12080930868) (lf 7449600047))) (node (node (lf 40133852209159) (lf 1135011022429913260) (lf 17249050865) (lf 131955623329876)) (node (lf 10268893331) (lf 15906513101) (lf 3375425) (lf 10268893331)) (node (lf 127004935774343) (lf 13060772241828601151522) (lf 3539313) (lf 127004935774343)) (node (lf 91882494582086001678942224) (lf 16175194343) (lf 1925283) (lf 91882494582086001678942224))) (node (node (lf 1206988890464952324) (lf 680003) (lf 3547567) (lf 15435915366)) (node (lf 846764701211852940) (lf 53331750363153) (lf 3490121) (lf 846764701211852940)) (node (lf 15637749897) (lf 9076870068535266394310) (lf 3539325) (lf 15637749897)) (node (lf 12148170899) (lf 9445818463007429755056) (lf 15771959336) (lf 12148170899)))) (node (node (node (lf 1335443) (lf 16711491737) (lf 2023655) (lf 704579)) (node (lf 29138736029715) (lf 56629748359175) (lf 3326245) (lf 29138736029715)) (node (lf 303139) (lf 188022327492678) (lf 3318163) (lf 303139)) (node (lf 12685025453) (lf 893035) (lf 116558433779736) (lf 12685025453))) (node (node (lf 4764803079) (lf 68723570860085) (lf 1711436586065690716) (lf 786504)) (node (lf 14295408773) (lf 745549) (lf 3375413) (lf 14295408773)) (node (lf 12148121765) (lf 68725718556749) (lf 3309933) (lf 12148121765)) (node (lf 8781505959783715618958) (lf 16175177901) (lf 589859) (lf 8781505959783715618958))) (node (node (lf 40134925950981) (lf 1564859) (lf 3162371) (lf 15435874390)) (node (lf 18143619768329) (lf 15906611405) (lf 3506497) (lf 18143619768329)) (node (lf 26940786663461) (lf 129757943185604) (lf 3449251) (lf 26940786663461)) (node (lf 97318390276241) (lf 1974385) (lf 2031779) (lf 97318390276241))) (node (node (lf 13758505101) (lf 1728707) (lf 3326217) (lf 138553901154406)) (node (lf 990895282450497676) (lf 1728595) (lf 3260747) (lf 990895282450497676)) (node (lf 483363) (lf 9076870067985174806694) (lf 92368640737296) (lf 483363)) (node (lf 1387141674136125476) (lf 811091) (lf 12080144436) (lf 1387141674136125476)))) (node (node (node (lf 1409359877) (lf 16644374680) (lf 17249018073) (lf 15435874371)) (node (lf 46730922074117) (lf 98531217785703672605851654) (lf 3375401) (lf 46730922074117)) (node (lf 1351843) (lf 136903762026649) (lf 3473761) (lf 1351843)) (node (lf 15906349229) (lf 1941739) (lf 10201423896) (lf 15906349229))) (node (node (lf 11208302727) (lf 68723570810925) (lf 1153060609606910172) (lf 16107044936)) (node (lf 1677910035) (lf 1679437) (lf 3506485) (lf 1677910035)) (node (lf 3154452519) (lf 16980353237) (lf 3309935) (lf 3154452519)) (node (lf 7583703087) (lf 16980484269) (lf 704547) (lf 7583703087))) (node (node (lf 79790579942186610048679940) (lf 4228259873) (lf 3252619) (lf 2031702)) (node (lf 1261025489527685128) (lf 1712209) (lf 3227973) (lf 1261025489527685128)) (node (lf 10920940888539839889416) (lf 129757942939812) (lf 3309947) (lf 10920940888539839889416)) (node (lf 1080961229026328744) (lf 111225344864161882050265136) (lf 11274838056) (lf 1080961229026328744))) (node (node (lf 11745239183) (lf 46734143692805) (lf 3227925) (lf 2031851)) (node (lf 1564833) (lf 14295916691) (lf 3375445) (lf 1564833)) (node (lf 1532077) (lf 57731273269289) (lf 9664380944) (lf 1532077)) (node (lf 12148170917) (lf 2056439) (lf 12080300084) (lf 12148170917))))) (node (node (node (node (lf 9518817198302440767492) (lf 170428463464486) (lf 2056371) (lf 131953475846196)) (node (lf 7674566190327676371080) (lf 14295801989) (lf 3424537) (lf 16913465468)) (node (lf 2214797329) (lf 1531274456545771540) (lf 3359063) (lf 2214797329)) (node (lf 1053944579064430754) (lf 136905372803303) (lf 10200834072) (lf 1053944579064430754))) (node (node (lf 4630814725) (lf 12819341499) (lf 8389615675) (lf 16107724912)) (node (lf 10182981059645083369476) (lf 57729796874309) (lf 3522857) (lf 10182981059645083369476)) (node (lf 29140078370853) (lf 1810525) (lf 3359079) (lf 29140078370853)) (node (lf 4228259887) (lf 68727060930637) (lf 11274616867) (lf 4228259887))) (node (node (lf 1122313) (lf 139100905971885) (lf 2056431) (lf 126458065109076)) (node (lf 5838659603) (lf 100344827939109294114897932) (lf 3506487) (lf 5838659603)) (node (lf 6912532487) (lf 193520556703776) (lf 3457393) (lf 6912532487)) (node (lf 3288670225) (lf 62129856897071) (lf 15436374118) (lf 3288670225))) (node (node (lf 84122371432581) (lf 1597507) (lf 3416479) (lf 16107044960)) (node (lf 1269907) (lf 62127843418185) (lf 3408201) (lf 1269907)) (node (lf 11342766217) (lf 13208364209916567371814) (lf 3441021) (lf 11342766217)) (node (lf 483379) (lf 9445818464107210014928) (lf 11275075624) (lf 483379)))) (node (node (node (lf 1204359) (lf 12148088985) (lf 1126035161941164210) (lf 1597512)) (node (lf 12013756563) (lf 56630151028807) (lf 3178789) (lf 12013756563)) (node (lf 1319065) (lf 972894631594852500) (lf 3490135) (lf 1319065)) (node (lf 7315267629) (lf 16712016041) (lf 10201096216) (lf 7315267629))) (node (node (lf 7231862348606289805445) (lf 1548349) (lf 2056379) (lf 16913031292)) (node (lf 12147957909) (lf 12101532526851584983048) (lf 3309867) (lf 12147957909)) (node (lf 11611218085) (lf 53332555767885) (lf 3539303) (lf 11611218085)) (node (lf 12819243183) (lf 13429788191944845393964) (lf 548899) (lf 12819243183))) (node (node (lf 40134925950983) (lf 1564735) (lf 17249018097) (lf 16644735060)) (node (lf 10268893319) (lf 14832738501) (lf 3408193) (lf 10268893319)) (node (lf 127005338427527) (lf 1892579) (lf 3359091) (lf 127005338427527)) (node (lf 97318524493969) (lf 16175194287) (lf 16107044899) (lf 97318524493969))) (node (node (lf 9731940485) (lf 811075) (lf 3383707) (lf 15772467302)) (node (lf 990879889287708812) (lf 62128917192721) (lf 3539273) (lf 990879889287708812)) (node (lf 8560081976655523119240) (lf 9076870068535266394278) (lf 3383707) (lf 8560081976655523119240)) (node (lf 837768498751226002) (lf 1007715) (lf 131952670539816) (lf 837768498751226002)))) (node (node (node (lf 1597587) (lf 12080971928) (lf 17249018103) (lf 1597526)) (node (lf 46730922074131) (lf 56630687948871) (lf 3211559) (lf 46730922074131)) (node (lf 319523) (lf 188022327492630) (lf 3375457) (lf 319523)) (node (lf 15906250925) (lf 909419) (lf 10201251864) (lf 15906250925))) (node (node (lf 2617368583) (lf 4094074925) (lf 1711436586065690684) (lf 15435874376)) (node (lf 14295670933) (lf 12175328519692063703106) (lf 3391797) (lf 14295670933)) (node (lf 12148056197) (lf 12839492372788973043788) (lf 3342701) (lf 12148056197)) (node (lf 1450033) (lf 139104396091597) (lf 1335368) (lf 1450033))) (node (node (lf 40133852274697) (lf 1564847) (lf 3187075) (lf 876630)) (node (lf 18143619751945) (lf 15906480269) (lf 3522881) (lf 18143619751945)) (node (lf 22542605918217) (lf 129757943185572) (lf 3187075) (lf 22542605918217)) (node (lf 132503030833321) (lf 62129722695761) (lf 16912449571) (lf 132503030833321))) (node (node (lf 13758734477) (lf 1859779) (lf 3293453) (lf 16107044971)) (node (lf 990895282853150860) (lf 5839167571) (lf 3293515) (lf 990895282853150860)) (node (lf 10994736881380318609442) (lf 1908841) (lf 98965710602256) (lf 10994736881380318609442)) (node (lf 1387141674136125460) (lf 811059) (lf 13087703092) (lf 1387141674136125460)))) (node (node (node (lf 2483101701) (lf 1531963) (lf 16712016089) (lf 15436636262)) (node (lf 46732801155093) (lf 13356253318) (lf 3408169) (lf 46732801155093)) (node (lf 1368227) (lf 16644776148) (lf 3490145) (lf 1368227)) (node (lf 15906218125) (lf 1958123) (lf 15771828248) (lf 15906218125))) (node (node (lf 13355786375) (lf 12685107381) (lf 1153060609606910140) (lf 2031688)) (node (lf 47830433718291) (lf 6241787981) (lf 3522869) (lf 47830433718291)) (node (lf 2751782919) (lf 16980353229) (lf 3342703) (lf 2751782919)) (node (lf 3288703017) (lf 15906480301) (lf 1335382) (lf 3288703017))) (node (node (lf 79791760533807327459983364) (lf 175926021685296) (lf 3260675) (lf 16912449622)) (node (lf 1261025489527668744) (lf 53331750412361) (lf 3293509) (lf 1261025489527668744)) (node (lf 10920940892388331929608) (lf 1892455) (lf 3342715) (lf 10920940892388331929608)) (node (lf 1466419) (lf 13577312605488510795824) (lf 13087604776) (lf 1466419))) (node (node (lf 44532435656713) (lf 11953832472922519257092) (lf 3277077) (lf 16912449643)) (node (lf 1269903) (lf 116562394103954) (lf 3391829) (lf 1269903)) (node (lf 1925293) (lf 62129453998121) (lf 9664462864) (lf 1925293)) (node (lf 12685058213) (lf 2023651) (lf 12080382004) (lf 12685058213))))) (node (node (node (node (lf 1106053) (lf 170428463464470) (lf 1859795) (lf 16644472884)) (node (lf 7674638256168252850316) (lf 954875284410613892) (lf 3473689) (lf 7674638256168252850316)) (node (lf 53328528744465) (lf 1531270608053633044) (lf 3408215) (lf 53328528744465)) (node (lf 1417261) (lf 136904835915945) (lf 10939990040) (lf 1417261))) (node (node (lf 11074183301) (lf 12685107355) (lf 13946297033705294348346) (lf 2031683)) (node (lf 12147925139) (lf 57729259970569) (lf 3162411) (lf 12147925139)) (node (lf 29139809902597) (lf 53332555817045) (lf 3408231) (lf 29139809902597)) (node (lf 4228243495) (lf 68727060930605) (lf 11275624488) (lf 4228243495))) (node (node (lf 13745036271623) (lf 16980091061) (lf 1153058960071049406) (lf 14227955796)) (node (lf 5838659591) (lf 14027432133) (lf 3522871) (lf 5838659591)) (node (lf 88859811084653856798556166) (lf 1585320401323032608) (lf 3482023) (lf 88859811084653856798556166)) (node (lf 7583703081) (lf 13503521126143666798638) (lf 876579) (lf 7583703081))) (node (node (lf 92918464454789) (lf 565315) (lf 3449251) (lf 2031712)) (node (lf 1532059) (lf 62128917192781) (lf 3424585) (lf 1532059)) (node (lf 11879653541) (lf 13208337187768711561254) (lf 3473789) (lf 11879653541)) (node (lf 417811) (lf 9445818464107210014896) (lf 126455112319016) (lf 417811)))) (node (node (node (lf 1335431) (lf 16711590057) (lf 2040055) (lf 14227767363)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 3227941) (lf 7748434236364146507923)) (node (lf 1319057) (lf 990909030104334484) (lf 3539287) (lf 1319057)) (node (lf 7315234853) (lf 136905372803241) (lf 13087473688) (lf 7315234853))) (node (node (lf 1105927) (lf 4094124085) (lf 2072701) (lf 14227767368)) (node (lf 14295441557) (lf 12101532530700077023240) (lf 3326251) (lf 14295441557)) (node (lf 12148088997) (lf 68725987057749) (lf 3178861) (lf 12148088997)) (node (lf 16040452263) (lf 16980517101) (lf 1335363) (lf 16040452263))) (node (node (lf 22541666164741) (lf 516155) (lf 141304224751857) (lf 138552693194836)) (node (lf 1253401) (lf 15906480325) (lf 3440961) (lf 1253401)) (node (lf 783718705347707014) (lf 15906709701) (lf 3391859) (lf 783718705347707014)) (node (lf 132503030849705) (lf 16040911023) (lf 16107462768) (lf 132503030849705))) (node (node (lf 112709673787525) (lf 1614019) (lf 3178761) (lf 131956831289446)) (node (lf 990895282853200020) (lf 132505178579089) (lf 3162443) (lf 990895282853200020)) (node (lf 876589) (lf 9076843046387410583718) (lf 83572547584016) (lf 876589)) (node (lf 1482805) (lf 1007699) (lf 16644374568) (lf 1482805)))) (node (node (node (lf 873787397950718084) (lf 16644473000) (lf 16712130793) (lf 786499)) (node (lf 46732801122323) (lf 56630151012359) (lf 3227943) (lf 46732801122323)) (node (lf 417827) (lf 1540278906820018198) (lf 3408225) (lf 417827)) (node (lf 12684992677) (lf 876643) (lf 10201333784) (lf 12684992677))) (node (node (lf 2617434119) (lf 8389107765) (lf 1711436586065559612) (lf 876616)) (node (lf 117110136283269) (lf 1679555) (lf 3424565) (lf 117110136283269)) (node (lf 6641602578041397330052) (lf 139103053717709) (lf 3244399) (lf 6641602578041397330052)) (node (lf 3288719401) (lf 139104396091565) (lf 14227767331) (lf 3288719401))) (node (node (lf 40134926016521) (lf 4228358193) (lf 3195139) (lf 1925206)) (node (lf 1261025489527685140) (lf 8707854109071898083468) (lf 3547567) (lf 1261025489527685140)) (node (lf 10920688686960707141640) (lf 127558517031076) (lf 3219847) (lf 10920688686960707141640)) (node (lf 132503030833297) (lf 13577312605488510992464) (lf 16912769148) (lf 132503030833297))) (node (node (lf 918828891648401540) (lf 1613893) (lf 3457297) (lf 16108052592)) (node (lf 12819112091) (lf 6107619411) (lf 3342667) (lf 12819112091)) (node (lf 1433773) (lf 62129454243913) (lf 9664225296) (lf 1433773)) (node (lf 1387137825643986964) (lf 679987) (lf 12080185396) (lf 1387137825643986964)))) (node (node (node (lf 4630585349) (lf 4228358203) (lf 1153058410315186392) (lf 1925187)) (node (lf 46732801122309) (lf 44535120453701) (lf 3424553) (lf 46732801122309)) (node (lf 1466531) (lf 14564360344) (lf 3514795) (lf 1466531)) (node (lf 8707709976289488437388) (lf 1925347) (lf 131951596797976) (lf 8707709976289488437388))) (node (node (lf 11208417415) (lf 139100906021045) (lf 1153060609606779068) (lf 16912449608)) (node (lf 1677910023) (lf 6241755205) (lf 3359031) (lf 1677910023)) (node (lf 6912548903) (lf 138553297895628) (lf 3375473) (lf 6912548903)) (node (lf 62125695672361) (lf 9298240007368015970476) (lf 786467) (lf 62125695672361))) (node (node (lf 79791760605864921497911300) (lf 175926021685280) (lf 3293443) (lf 15435874400)) (node (lf 14563877013) (lf 62127843434569) (lf 3342661) (lf 14563877013)) (node (lf 10920940892388331913224) (lf 57731273252903) (lf 3375485) (lf 10920940892388331913224)) (node (lf 434227) (lf 13577312605488242360368) (lf 11274879016) (lf 434227))) (node (node (lf 44533509398537) (lf 11953868503918561476612) (lf 3277079) (lf 16913358972)) (node (lf 1564815) (lf 1744981) (lf 3424597) (lf 1564815)) (node (lf 1433763) (lf 16175145191) (lf 15771762704) (lf 1433763)) (node (lf 12148056213) (lf 2023635) (lf 126455917625396) (lf 12148056213))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a213c399084d 0xa541894687851e 0x8b419d84408d13 0x12142a985188d17) (w 0x1a3e17a83148d1b 0x1a4623685050631 0x1a5606d86938902 0x1a5e0ef809d03e9)) (q (w 0x138c34cc56d0a09 0x1a762b684be8d37 0x145c34fc5630ac1 0x1a8e06180d68d43) (w 0x1202352c3af0875 0x36c18a86a78d32 0xfdc18a46a980aa 0x10ec201830a8d57))) (q (q (w 0x1abe214843a8d5b 0x3aa358c2f50609 0x5a053c0e5014e 0x1502359c0cb019a) (w 0x112435746b58d3e 0x1ae630386090d6f 0x164431e831b0c5d 0x14142b684fa8d77)) (q (w 0x1afe2b184cc8d7b 0x1452360c429087d 0x15341fc46c38ada 0x8442f7454d88da) (w 0x112420f420d841a 0x1b1e2a984b68d8b 0x1b2629485470a15 0x13f2365c69d0965)))) (q (q (q (w 0x1b3e28b86cd8ac6 0xc4c282c6c30a09 0x1b4628f851c8d87 0x1b561a286d389a6) (w 0x13fa36bc6bf0969 0x15a421b46d98aa6 0x176410986068db7 0x10a421e420d841a)) (q (w 0x1b7e34e84ca8dbb 0x7da080c10d0201 0xe8c22046e183be 0x15b429f46e3864a) (w 0xebc22146e58a4a 0x12b428984f48dcf 0x12ba374c175056a 0x10fa257c17508c6))) (q (q (w 0x43407146eb848e 0x2b405785f88ddb 0x1bc619d830a8ddf 0x1bce1a286d304c1) (w 0x5a37ac5630969 0x12ea314c5d30c52 0xc1c0fb85010a3e 0x98a37cc1df0def)) (q (w 0x147c28046fb8dae 0x1bfe2b685248dfb 0x1aca256c4ad02e9 0x97a359c5bd0c2a) (w 0x1b1c2b247018dbe 0xb1c16583528d8f 0x8442fc470385e2 0x1afc2b047058b26))))) (q (q (q (q (w 0x12d42b1849c8d7f 0x127c2a984ce8e0f 0xa76138829c8e13 0x54410a470b8086) (w 0x14262a985088e1b 0x1464387c55309cd 0xd14389c2af0e23 0x12ac2a884588e2b)) (q (w 0x6641df4717800a 0x61238cc35306ae 0x154c24f4245848a 0x91238dc543093f) (w 0x158421b4245847e 0x1a8421b471d88ca 0x11b425f82088e3f 0x1c860ef81f288db))) (q (q (w 0x139627e856309c9 0x812391c19506a9 0x9240c2472583be 0x118c23047278482) (w 0x53e08e814e88c3 0x1b441a044638086 0x1cae28b83428e53 0x1314286c51f0a19)) (q (w 0x115426c827c8e5b 0x1cc615a84ef0e5f 0xd5a399c31f083d 0xba41a2473584ee) (w 0x1a8635083468e6f 0xd0c39cc6d304bd 0x1b0e36183428e77 0x97a39ec2f50625)))) (q (q (q (w 0xd1a36bc1f50dae 0x1c7c1a1473f85d2 0x1d0e21681848e83 0xc64396c72d0411) (w 0x15da3a2c0c303be 0x147c2754747821e 0x57415784eb8946 0x71c1be82e90e93)) (q (w 0x122e235848a8e97 0x140421b83ef0609 0x12ec23384690aca 0x8dc34b84b7896e) (w 0x12280c09d065e 0xc1222cc45b08b2 0x15941fb846709fe 0x116e25b843703ea))) (q (q (w 0x119e1d1812306b5 0x129227fc0910611 0x11ac26344a588d6 0x1d360a48184898f) (w 0x1d3e174837d055d 0x12f2370c09d0dc1 0x1c5c0ba44bd88d6 0x1cd609187348e2f)) (q (w 0xfc425bc4b703e9 0x1d4e17482a88ea3 0xad2255c4ab02e9 0x8f40c244f189e2) (w 0x1afc21c423d8486 0xc0c1f784368d7f 0x1d5623284fd0ac2 0x1d5e17480590bd9)))))) (q (q (q (q (q (w 0x146c2a2c5470a89 0x1d6e1a383e10eb3 0x101637584050401 0x120a3aec04501b9) (w 0x2223afc4b50ac6 0x11ac2a54761821e 0x13a2235c4d507c2 0x1d8e24384e98a8e)) (q (w 0x372046c08d03d9 0x3f404147638ec6 0xba4176857881fb 0x1d9626782608af3) (w 0x1d3e02c87630e9d 0x120a3b1c3bb06a9 0x1da618387678d9a 0x115622a84530009))) (q (q (w 0x12823b5c6990965 0x1db624384a18a8e 0x114e002872f08a5 0x1d0a397c72d062d) (w 0x14741a147438742 0x11a613184d308d2 0xc1427e84650e55 0x147605f80da89fb)) (q (w 0x133c242c5530909 0x111a3b7c0d70e57 0xa141ab47718852 0x1dd61fb83168ee7) (w 0x372395c72b01b5 0x39407747778132 0x7d41f884368ef3 0x119623284b50ac2)))) (q (q (q (w 0xd1225ac0b90411 0xc422b0c3190a0a 0x394047477b850a 0x1df63698346811f) (w 0x126a3bfc2e90ac1 0x12fe25f856d8ada 0x92a3c0c5050681 0x7141314227844e)) (q (w 0x1e0e18d841e8497 0x1e1613086df0415 0x8523c3c411083d 0x1e2e067878983de) (w 0xd5c3c6c2cf06a9 0x1dbe3b782628f1f 0xfa61f482cb07cd 0xdf40ae876d01b9))) (q (q (w 0x1640ae479180b2 0xd8a3cac37d0f27 0xd341b7479787e6 0x3d23ccc4110702) (w 0xf3c0c2479b80e2 0x139627282b08f3b 0x1e7e34786bd0609 0x150a3d0c3f306cd)) (q (w 0x1af418b45538aa6 0x1af617a828f0d62 0x1492294c5470a51 0xa241b945258ada) (w 0x139e2a984e68adb 0x154e09c828906dd 0x8aa3d1c7a1062d 0xe8c1ac422b81ce))))) (q (q (q (q (w 0x1e9e1d7843c8f4b 0x18ea3d4c43d0cfd 0xdba3d5c659051e 0x1004223403d807a) (w 0x121b9c41306e6 0x104c1b6446188c2 0x1ebe1e084468f5b 0x1352273c4e707bd)) (q (w 0xbd43cf44d589ae 0x1cc61d2873089af 0xf420f6c11f03d9 0x9cc17e43d1873a) (w 0xa1e137828685fb 0x4da1dfc39b077d 0x8a404641378236 0x8a61c983ac811b))) (q (q (w 0x51a1d5c3930755 0x99c13f4147822a 0x9f6133827c84ff 0xf1a14dc2690535) (w 0xe541e443ad872a 0xd2e1cb834a878f 0x4aa094c1130251 0xe4c398412b8226)) (q (w 0x117e22f80048793 0x1222bc4570009 0x129c0ba400588ba 0x5d6254817488bb) (w 0xad2253c4ef0569 0x13d415a44a989e6 0xad627b82b489df 0xd2a162c4f90589)))) (q (q (q (w 0x153c1fc434b8a46 0x13ce2ae842687f3 0x109a27ac55b084d 0x158c1fc44278ab2) (w 0x11de2a3847687f3 0x1222162c5470589 0x155422e44898a3e 0x129e2aa84a688bb)) (q (w 0x5d222bc55708ad 0x154423d41758aae 0x123e2a8848e88f7 0x136a24bc551092d) (w 0x14e427044db8aa2 0x1629c800489c3 0x11d2254c5390951 0x144c26e44758a26))) (q (q (w 0x117e289845e89bb 0x124a277c51309dd 0x132423944938992 0x9ce139801688e7) (w 0x5a137c26f002d 0x99400b44c98c42 0x9c6138801684cb 0x5a13ac275002d)) (q (w 0x177400b42b7856e 0x13e6306801689ef 0x5a289c611002d 0x189400b451f8c5a) (w 0x14e630a80168a47 0x5a2a3c61d002d 0x186400b454f8b1e 0x5e2fa80168aa3))))))) (q (q (q (q (q (q (w 0xae200ac0150571 0x2c15c45558b62 0x4600882b88017 0x23215cc5cb0aa9) (w 0x1724264408d823e 0x9962d78264823f 0xd2a13ac12104e9 0x169c27b434b8232)) (q (w 0x13de2da84f88993 0x147a289c5b90a25 0x173c291451f8bae 0x14e62de85388a47) (w 0x153a2a3c5c50a8d 0x17042a8454f8b0e 0x5e2d580168aab 0x10e21e4c2670791))) (q (q (w 0xc3419284070f4a 0x78438b45578622 0x5431441e383c6 0x156633d800b0022) (w 0x156e2fb828f0bfd 0xc6417c829108b1 0x42439f455d862a 0x163e17482b08ac7)) (q (w 0x116222dc75108b5 0xb9c15a45b18176 0x7a411545cb85c2 0x36c101815c8457) (w 0x17d60e382628bbb 0x18361c9839507b1 0x184608a811302b1 0x1776252848b0bb9)))) (q (q (q (w 0x8a627785330451 0x2ec30ac1e7040d 0x11f6002847c8c33 0xc2a30ec13f06cd) (w 0x189619d8621816a 0xc2a169c2d3087d 0x4f4104462d816e 0x1e403880828e63)) (q (w 0x16c605f85b08ea3 0x19f23cfc05901b5 0x1e961c98399086a 0x10da3d8c3990865) (w 0x99c18147b3884a 0xfd41b347b584d6 0x6940d1820a8f6f 0x1ec61c987b08347))) (q (q (w 0x1eca3dcc18b0871 0x11f405247b38462 0x14723ddc08b08fb 0x6343dc451d8092) (w 0x6dc0de84ac8f73 0x2c00885388f7b 0xac23dfc657002a 0x572388c3450e22)) (q (w 0x944384c2610e12 0x1c4e38983468f83 0x1f0e24284cf04bd 0x36a3e2c33d0ab1) (w 0xedc21e47c78916 0xab23e4c185048a 0x131c29647cb84ee 0x1f3e2a684fa8f9b))))) (q (q (q (q (w 0x36a3e8c4490db9 0x1f4e0ae876d8eda 0x148426a85dd04c1 0xd0a3eac1c7068a) (w 0xbac38847d7865e 0x1a3634683448e23 0x19dc00a80110a45 0x132c34e82068fb3)) (q (w 0xe9c35f82628fb7 0x7a410046bf8472 0xdac0d7814e8fbb 0x12143b241af86de) (w 0x1f7e09f87848ecb 0x1f42384c13f0e11 0xc9437542d385a6 0x1f8e03980f48fc3))) (q (q (w 0xed61da83370d5d 0x111a043c07b010d 0x20a357c3cd04aa 0x113420f47e580f2) (w 0x1ed430747e7881e 0x9f426e85328fd3 0x50c10244dd8756 0x514104414384a2)) (q (w 0x12b4255845f0b62 0x99c154860a8a67 0x1c2c1b647eb84d2 0x1fbe20787ed86d6) (w 0xd023f8c2370869 0xbac1a247f385d2 0xbf420647f5820e 0x1fe61d1835a8fef)))) (q (q (q (w 0xc5201dc03b0079 0x141418a403d87de 0xbb43ad47fb8686 0x1d641a347fd8392) (w 0x1a8421c47ff87be 0x200637283688d43 0xd523d0c7a10d0d 0xc3a1d9c3b30266)) (q (w 0xd341aa435186a2 0xfb415283669007 0x14a428a84370682 0x142c34c869f0eaa) (w 0xcbc17a86870a0e 0xd341a942a5851e 0xd343f648058702 0xc523f6c4110702))) (q (q (w 0x1b241b348078186 0x202e34c83169013 0x203619482f70ff5 0x8e43dcc7b904c5) (w 0x45408b8204901f 0x204e06183169023 0x7d240ac34d0819 0xcbc3da481783be)) (q (w 0x206608480d68f6b 0x204a40dc3c10fd9 0x99240ec26b04d2 0x187240fc0150016) (w 0x1102410c26d04d2 0x1a6439e48238772 0x9ac210854c904b 0x84c2ed482784da)))))) (q (q (q (q (q (w 0x20ae1c486229053 0x2082416c4290d5d 0x1f6c12f482186f6 0xfe60ef83f88fb7) (w 0x20be2088385083d 0x16323c3c3810f0d 0xebc1aa48318426 0x20d61de81369067)) (q (w 0x20de156869b1025 0xdf40e384e70551 0xf041e5862305d2 0x185c10985db0fda) (w 0x139e13382690c16 0x188c17481090ac1 0x20e606182690796 0x20ee22384010fdd))) (q (q (w 0x107a41ec1fd06a9 0x36a41fc3ff069e 0x1434343484180aa 0x2074418452b8a56) (w 0x210e05780e29063 0x48c41384b303e5 0xebc11683550876 0xc2a413c1df0dce)) (q (w 0x4440f484585f6 0x6741df461f8c3e 0x211e1a68356903f 0x186a424c38d083d) (w 0x66c1df484b9042 0x20562088814909b 0x20c2427c40f1091 0x20e42c648318d32)))) (q (q (q (w 0xddc30d87ed0426 0xba441884e30fd6 0x186a418c6170c16 0x2074410858d09ce) (w 0x1fac27186990dfe 0x176c30582e906fa 0xf7a418c6171062 0x20c43094839838e)) (q (w 0x214611b81f29063 0x1a1c1bb869b0fd5 0x1fae135860b05d2 0x188a415c8311055) (w 0x20ac20f8831089a 0x1bfc425482b881e 0x1ed427d84e789ce 0x185c18d860f0c16))) (q (q (w 0x139c305460f9056 0x10ec200882689cf 0x139c27d87e9064a 0x17cc307862b075e) (w 0x188c226831b0422 0x188c1c4882b1062 0x222273c8291062 0x187c177c2ef00e6)) (q (w 0x1542bb874703b2 0x188c08480db008a 0x143c24580c31062 0x182c273858d103a) (w 0xf2c3f645778c2e 0x176c410861b0c1f 0x207428585290aee 0x139c2c688310c46))))) (q (q (q (q (w 0x91c3d344e78c16 0x139c30945778852 0x1636225882c89cf 0x10ea273c4e70c4d) (w 0x187e21483af0896 0x8223a3c23704bd 0x5428947b58d56 0x1fa632480110016)) (q (w 0x8f4115c2530455 0x75c0e881850e86 0x93c045871683a3 0x1c5e10281430412) (w 0xdc240ec41306d5 0x4da1b8c3cb0826 0xd4c0cb88218056 0x10ec200882786aa))) (q (q (w 0x20a622783af0dce 0x34e15780d30689 0x20ae04b809f08c1 0x153a416c32f0ea9) (w 0x16740058011002a 0x30c35582069063 0x612425c6990d3a 0x10fc21d819b044a)) (q (w 0x19dc00587d890a7 0x7d242ac3390fb3 0x33437641e383c6 0xd661de83588ddb) (w 0x123c06387310251 0x215e25684ab08be 0x8ec0f9818f0871 0xa6a42cc69f0dea)))) (q (q (q (w 0x1494308429b85b2 0x173414781c706ce 0xdd41c083890b86 0x214216cc119022a) (w 0x13d2292c113022e 0xcbc196832709de 0xf2c2e682e90682 0x1a1c39e85c30516)) (q (w 0x16b40b9840f088e 0x204412682f50b8e 0x1a42d241738842 0x13d60e481c70ae2) (w 0x16a411b86fb0a49 0x55c38385248ae3 0x84410985a90b4a 0x13d42d6c113022a))) (q (q (w 0x175422685cd008a 0x8442b844f58892 0x15c620d80e30206 0x15c40e382130b49) (w 0x11242e685d509ea 0x16a227ac091089a 0x11242ea85250422 0x45410484c10dea)) (q (w 0x13d627a80b9022e 0xd9a2b8c7c301ad 0x171e08c8115051e 0x184237dc5c30b66) (w 0x30c1044707838e 0x1cb639683148f87 0x1dc237dc3850df5 0xf7a428c3cb0826)))))))) (q (q (q (q (q (q (q (w 0xba40e386110e36 0xb3c143471b86fa 0x45c08a87c290b7 0x16410785a48f87) (w 0x424262848901b6 0x8442c280c30f86 0x17442dd85bf0b66 0x217e175834690bb)) (q (w 0x21742d486f50a49 0x218426087c290c3 0x1f9c1ba86fa90c7 0x40c02288428df7) (w 0x17340e382630b5a 0x84c18d85a50df6 0x174442e85a9046e 0x161429384cd0b6e))) (q (q (w 0x130410480b910c6 0x45608b811510c2 0x153436881730b65 0x12cc25d84f50d32) (w 0x45c11b8525096e 0xbd442e85a90232 0x1fba08ac115065e 0x4542df41198796)) (q (w 0x218426041158ba2 0x1b2c3e14115822a 0x21742d481130dc2 0x454431858482e7) (w 0x184412b81f2822b 0x131c25284bd1022 0x45c1bd85c70a5a 0x12de42e85a90226)))) (q (q (q (w 0x111c2e683c10e35 0x13d6408824d10a2 0x1e9c2e6837d0e0d 0x1bd425081f3045a) (w 0x45c27a84c10986 0x16fc42e85a90226 0x174425b85c30822 0x16cc08a85d50852)) (q (w 0x16142e882130b4a 0xb642d9417382e6 0x1744224817285b3 0x7ca0b9c1150baa) (w 0xcec214843f045a 0x45c3e184c10dea 0x16dc42e85a90226 0x161408a85d502e6))) (q (q (w 0x5cc2db840f0f06 0x45e201830e8227 0x4542ea84490225 0x45625e852c8227) (w 0x44a0b9c38d0225 0x44e0b985a505b2 0x17420b9c2bd0669 0xe1408c41138226)) (q (w 0x44e08985ba8233 0xa1a16cc33d0875 0xd4c19e802b8056 0x1e9c200844306aa) (w 0x9b6136834a896f 0x21421a5c2d5103d 0x112c2bb44f58896 0xb4e21482d28a4b))))) (q (q (q (q (w 0x1afa114c3930451 0x112416945778386 0x16161c4882885a7 0x3c22d2c1090fa9) (w 0xad22d4c2cd05a2 0xd422d6c327065a 0x10fc22184050806 0xd4605a82470676)) (q (w 0x114a201c4e50605 0x30c26b44058226 0x113c1d784b688a7 0x1a7434c87b4896f) (w 0xd54166802a89af 0xbe405e83168057 0x1a3a2d9c28f09cb 0xd8a2dbc0d70d4e))) (q (q (w 0x30c06c45bb851e 0x170e05e83148b7f 0xc0a2e3c28f062d 0x118420282b50656) (w 0x79c10445cd8226 0x6a41e341e7818a 0x115423c80a08353 0xe743ce40a18226)) (q (w 0xd04282868e8ba3 0x31c0504505865e 0x3222eac0c3018a 0x3261038205006e) (w 0xc3a308c3bb0875 0xaf41a146a7880e 0x44c22a46bf868a 0x16089800488ab)))) (q (q (q (w 0x118222bc11308ad 0x44c22c44618226 0x117e089845e88b3 0x12ba256c1130959) (w 0x44c25544af8226 0x1176089845c8957 0x15720bac11302e9 0x44c374455d8226)) (q (w 0x1b8608987bc8d97 0x1eea23ec11308f9 0x44c2d846e98226 0x14ce08985328b63) (w 0x78a37dc1130e2d 0x44c41541e38226 0x44e08988568e0f 0x165238bc2db07d5))) (q (q (w 0x192a38dc65b0636 0x51a3cec59f0636 0x144224cc45f0932 0x12b20b9c1730952) (w 0x1c6c32044a988be 0x17c22a846e8e37 0x4a422f849080bf 0x1ed617483de88df)) (q (w 0x15522dbc0c30b6d 0x198c00a800b0022 0x1ef623082b48f77 0xaa23e1c24f0dc1) (w 0x3d23eac2dd0516 0x3d207cc0f301f2 0x1d320cdc19d0336 0x84237419d823a)))))) (q (q (q (q (q (w 0xc4a237c1f303ea 0x1c1c136474d8516 0x282408c28f0522 0x4e42b640a18116) (w 0x77c06182068adb 0xe6c1d0843c903f 0x20ae1bf836c9053 0xe741b6804306d5)) (q (w 0x4fc3924843873e 0x215e3ca863890a3 0x152242ec3a70d95 0x103c22347298e52) (w 0x218e1c0866c90c3 0x135a432c413088d 0xa414348678186 0x8241fb881290d3))) (q (q (w 0xe6c1d0843a90d7 0xd54410835290db 0x20861cf839b02fa 0x1fba437c0c50629) (w 0xdfc33d839f073a 0x21c60c1817d03b6 0x10441c3816306d9 0x21c41cf839d0cf6)) (q (w 0xe6c0b3835482c7 0x21b433f4871873e 0x1e8614787a090db 0x31c3d148738cae) (w 0xcbc43647a38532 0x4fc439486d864a 0x1a640b1866d06f6 0x21b41a085150dfe)))) (q (q (q (w 0xb6c20787830c92 0xe741cd844d07ca 0x42437941638c72 0xb6c0b1859d0c93) (w 0x113422383e5049a 0x76c331867b081e 0xe840be88710bd6 0x6d41cd8183073a)) (q (w 0xf96084826082c7 0x10ce211832b0865 0x76a379c7b70409 0x5f433d838d0712) (w 0x57a0b1c1630306 0x8dc3d4417d80b2 0x76e1cd83a1045a 0x1e0e34c86ff0f41))) (q (q (w 0x1b2a3d4c4af0a79 0x7c413147b7878a 0xe7c1cd835483e3 0x384074808290db) (w 0x424085859d0afe 0x198c07d80ff0e76 0x103c223841f049a 0x20a4116839d02c6)) (q (w 0xe841cd843b064a 0xdb4421814e81d3 0x3a433f40fb8822 0x60c1ce80fa81d3) (w 0x1c0440f40fb873e 0xe84126886081ff 0x3fc32b414f873a 0x84c2ce814f0212))))) (q (q (q (q (w 0x3a41078603046e 0x127c42b40e98cc6 0x71c0848261099e 0x2084108859d0cc6) (w 0x17ac07d866d027e 0xf9c33b814f01d2 0x3a61cd839d02c6 0xa3c1bb80d30631)) (q (w 0x84441040d385d2 0x1bfc2dd40fb8426 0x58e22480e8829f 0x195c0c1c699100d) (w 0x4fc17988570936 0x7ec2f5840d038e 0x3ec2ce83a1041e 0xe743f7866d082a))) (q (q (w 0x3a42268677073e 0x34c32b41fb90da 0x12ec34c84e90da2 0x18e40f984b30972) (w 0x7ec301823703be 0x198c33b886d0246 0xe743f7844d0cda 0x16740b1867f073e)) (q (w 0x19da069c0e901f6 0x34a074c0d30712 0x1b942dd40fb871a 0x7ee057830c82c7) (w 0x71c31c82e90c91 0x111c12680fb0bd6 0xe840698419082e 0x3ee33180e9073a)))) (q (q (q (w 0x132c34e885110c5 0x180c0e381db04ba 0x167410982110bd6 0x111c12680e901f6) (w 0x105c20c839d0742 0x24c29940d381a6 0x3ee11681f481d3 0x1ef20edc0bb01ad)) (q (w 0x794102430d8126 0xe7622e852e8737 0x11621cfc0590561 0x9721d0c4ab027a) (w 0xca42e54415838e 0x118220bc343068a 0x10d220cc0bd0182 0xa72119c4250466))) (q (q (w 0x70c12e40418082 0x6341eb441f8472 0x4243a3418d87be 0xcc018886a884b) (w 0x2cc3bd40338186 0x14be03086ec88bb 0xd922bfc2510225 0x4fc3c1436587da)) (q (w 0x16ee06384588b3b 0x7ca2f5c1450f45 0x12f412e872502a6 0x11fa0a9c4d5098e) (w 0x1162002c0c9000a 0x34c33d40c9813e 0x11fe063846081a7 0x572301c3d70ce9))))))) (q (q (q (q (q (q (w 0xe643f84639838e 0x9543b846498726 0x1ef232bc413079e 0x57a331c27b0516) (w 0x1532336c01b0042 0x7e22a6c399072e 0x28233bc125046a 0xd3440e40a189ce)) (q (w 0x19fe1bf867b8796 0x6e60df81b90955 0xcce199832b09e1 0xc8e191822309e5) (w 0x13ce304861f0c09 0x9e613c82910cc5 0x20aa331c0c5062d 0x1bb6209834d0796))) (q (q (w 0x1c06148804d0559 0xd4a1b4c13f06d1 0x31430a47a38802 0x1fbe1dd81368c2b) (w 0x612403c1c707c1 0x34c393418581a6 0x8f6069823c8e4f 0x91238cc0d30e31)) (q (w 0x34c005424581a6 0x4606980108017 0x1f2200ac0d30029 0x34c42947c981a6) (w 0x74606981d0903b 0x812069c0d30339 0xd9c1d683f50356 0x4aa0cec13f06d2)))) (q (q (q (w 0x2c00b412b831e 0x6ae12884ac831f 0x151a410c0150a3d 0x20a600580150022) (w 0x63e00a8011031d 0x1322415c85908dd 0x612421c00b002a 0x8dc21c485384aa)) (q (w 0x21861f881f290af 0x2082423c383108d 0x12b2410c00b0022 0x17f2431c22f046a) (w 0x10da435c597013a 0x96c1f0486190c2 0xe2c1d7835a84b7 0x21c6148831690db))) (q (q (w 0x21c2439c2550e4d 0x4bc4234871818e 0x20e03d8082908f 0x612023c04701b5) (w 0x6120e7c1cf03aa 0x3d4077807101ce 0x1ec08040ef8e4e 0x7560cb84428203)) (q (w 0x51a421c0111085 0x79c30a8875834e 0x25404d846090ef 0xe2c1d787a290f3) (w 0xa741b747a38d4a 0x171a43ec38710f7 0x112436046c98d92 0x21fe09687628d83))))) (q (q (q (q (w 0x220606580cd0c51 0x8ae0c287430455 0x204a3a1c10b10bd 0xa3c31e48099012) (w 0x1314286868e90bf 0x1d4603187509107 0xd5c1aa82cf077d 0x221e26a854a910b)) (q (w 0xd5c1aa802910b5 0x216e02280d88053 0x36a3a8c1d30ea1 0xa542b048898066) (w 0xe9442e488b85c2 0x2236107866690bb 0x1540e4876501b5 0x223e08487fa8ecb))) (q (q (w 0xcbc448c0c305ea 0x83c2d0888d1127 0x22560dd8260911b 0x1682441c883040d) (w 0xee42ac48979122 0xc9412384411133 0x1a1433388970852 0x544106820f111a)) (q (w 0x225e1438718911b 0x17f23b2c1050ec9 0x1124424489b911a 0x226c207832f0c12) (w 0xc7c448888d0c0e 0x8342c582ff1136 0xa2424c88d02a2 0xa3c338834d0706)))) (q (q (q (w 0x1c8c0b6488d8c7a 0x1aac0fa412d825a 0x1c8e37a882a8d57 0x81c0f987b30afd) (w 0x131c25e869f10b2 0x77c11b850f0a0e 0xaa441284e28aff 0xc0415a82df0516)) (q (w 0x1a3a16fc8490e0e 0x19c2415c4b30d32 0xc5c144867b10be 0x116c04b809f0afe) (w 0x8dc31382f50172 0x1c4a33dc38b065e 0x19c408582eb051e 0x59403486ed0b02))) (q (q (w 0xc7408680e3008a 0x18f40b2c66705fe 0x168433d845b0122 0x199c2808237065e) (w 0x19ee424868508a2 0xaa2389c10b0ff9 0x30c415469b8d36 0x84c435859703ea)) (q (w 0x8dc33d81ef03be 0x84c33d47fd9092 0x217e28b83409057 0x1a3a391c0c70e46) (w 0x27c2bfc0970afe 0x2124197823708b6 0x1bf421186da90d7 0x31c38385cd0b96)))))) (q (q (q (q (q (w 0xbd417382e110d6 0x8dc22d809f012e 0x1412170c849065e 0x25c0ef81510e46) (w 0x2124197823708b6 0x141417482e08a0b 0x84c226859f05c3 0x212427387fd0a02)) (q (w 0x4242db45058cf6 0x168c2e6c09d0b97 0x212428286691056 0xe761ce83aa8a0b) (w 0x19ee17487810d0d 0x116a36dc2e90b21 0x2e444080190afe 0xcbc42482370c4e))) (q (q (w 0x116c04881648aff 0x15fc1978849046e 0x594170868082cb 0x199c31e85a10c4e) (w 0x140433341658d0a 0x596342884902ca 0xb8618286cf0681 0x165a2bfc2130b45)) (q (w 0xc7c42746cf8426 0x1e0617f82130e47 0x21f20b2c50502ca 0xa543de45058822) (w 0x42c38847bd8532 0x1ff601882ae8e23 0x20ae08581c904c1 0x11403487110b01)))) (q (q (q (w 0x1cbc27487fc8e23 0x1ff643882910a16 0xd04196832705bd 0x1a3c3fe86990a2a) (w 0x212417481df05ea 0xc043fc871285bf 0x1a4388858104ee 0x2e4071816b02d2)) (q (w 0x434313809105be 0x7d412c834482d7 0x131c25e8515040e 0x77c347850f0d32) (w 0x1a64446873c85bf 0x1c4427d812301c6 0x18f417a83070df2 0x4a237cc2ff063a))) (q (q (w 0x1c460fa81f7046a 0x1cf4182832704f1 0x12cc25d86990dfa 0x9ec22a848d0e22) (w 0x2e406380c50df2 0x1a04174816b05be 0x199c18e810d0896 0x59417a82ff0c7a)) (q (w 0x16840ef81510c4e 0x1b54415416b9092 0x199a16fc2ed0216 0x5ae424816b0b9a) (w 0x12360a282990e5d 0x12a612782510951 0x18420d5c24f0355 0x226421d46118852))))) (q (q (q (q (w 0x5ac0b287c50852 0x143c25e869682d7 0x16dc347888304b2 0x16de06181df013a) (w 0x5960b5844902c9 0x10fa37cc2130b3d 0x5943c047138e4e 0x3943fb416582d6)) (q (w 0x1d641a2408d811a 0x31c246475987ae 0x4f4148872e891b 0xf0429583688f03) (w 0x14ae1478429088e 0x1ed23fbc29d035d 0x4e43cc47f98a8a 0x4f439647fd8512))) (q (q (w 0x1fbc1ab472d818e 0xfc1b747ef86a6 0xdbe1e7836c807f 0x54005801109ed) (w 0x21263af81f89057 0x104c0c280d306dd 0xede1db818486df 0xe241a6802b1009)) (q (w 0xff441387a68057 0xe2422783af07f6 0x1b74357872687fb 0x16d436ec3af0852) (w 0x209e31e844f07fa 0x12da427c25310a5 0x171436e44b78712 0x140c25e881690a7)))) (q (q (q (w 0x7ca435c2f5060a 0xd240918367022a 0x67208ac35306b6 0x131c34c86ff0d12) (w 0x9dc181850309f6 0x1234383853d022a 0xf4c17a81df027e 0x8b41c48325075e)) (q (w 0xdec147886b09ce 0x8b4227832510a6 0x161401582ff096e 0xae17f83fd075e) (w 0xff401585ab0db9 0x210a015c44f104e 0x85c0158585067a 0x4561bf88028057))) (q (q (w 0xb620cec3d10ee1 0x10a441582d98772 0xb4c0c743d18892 0xff60848263045a) (w 0x13ee21482d90fb1 0x1fbc29ec0070fed 0x1504366830704ee 0xd343f683c11072)) (q (w 0xdf417a84110702 0x8b440b46dd85d2 0x1ac41928429087e 0x152c2a084bd0d9a) (w 0x8a425e86768fb3 0xf0c19683270a1e 0xbd4217867b0d0e 0x21cc3b8422989ce))))))))) (q (q (q (q (q (q (q (q (w 0x8a420785c50fa2 0xf841ef83a30782 0xba40e386dd0fb2 0x1c9a114c4fb06fa) (w 0xe641fc432d8cae 0xaa438388110b5a 0xd0418087010faa 0x150c2a4870f0da2)) (q (w 0x1fb41e088390a82 0xba41be84e705ea 0x1a1c180869a8a93 0xba417a867b051e) (w 0xc9439483e08d37 0x10a43e8843f0746 0x10a416c88288dbb 0x13ec1be85490d36))) (q (q (w 0x4243a742298452 0xcb6196843e89f7 0x10a42a4c2d91085 0xb643dd42298452) (w 0x8a6114869b8852 0x1d8a380c3a3100d 0x19aa0eac3bb03aa 0xe541cb860d02c6)) (q (w 0x8a6224822882c7 0x11242d587270db9 0xe5e0e387ed079e 0xc942a287010d71) (w 0xdf4189867b0a16 0x10bc2ff855b05d2 0xba41be83968c1b 0x17f417a86050c1a)))) (q (q (q (w 0xf4401582290bb2 0x19b4275858e8057 0xf0c3db42298036 0xf4636a8262872f) (w 0x4940f944eb8216 0x19b601582168c1b 0x1e0236ac04d02b9 0x10c419146dd818e)) (q (w 0x99e13384048647 0x9e2115c23d0455 0xe4c42e427984d2 0x10c613487bc880b) (w 0x21da1cbc395072d 0x43c3a840038006 0xae413881ae8e03 0xb6400880150016))) (q (q (w 0xe042148449069a 0x1642df474f8822 0x10a43f084528b7f 0x91416944538892) (w 0x1642122c2551062 0x1f223a8c02b08a6 0x8443a8478184a6 0x8442cc47518056)) (q (w 0x8442c382448f6f 0x112420782f50a56 0x91622987b706f6 0x1622229c5cb0bc9) (w 0x1d4412284530422 0x19ba015c02b0e9e 0xeda122c37d06f6 0x1c9c21f84430856))))) (q (q (q (q (w 0x84c2248722876f 0xae015842b85fe 0x110e082805501b9 0xac30385b70b41) (w 0x1ae03582c488a7 0xd4a162c4010881 0x9042ac83b90b52 0x104c43f808d06de)) (q (w 0x10a408685d3069a 0x14ae3e2861e811b 0x14ac34083770c79 0x114c17f808d0ce2) (w 0x19e4336816b06ea 0x1f341b344538056 0x16a6015863c86cf 0x10a432b878109e9))) (q (q (w 0xc9430f45cb8896 0x1a1c28386cd060a 0x174c17a85cb0ce2 0x1a042d4802b08a6) (w 0xde40ac45cb8056 0x11b623684808c3f 0x94414587a9078d 0x1ed44038191049e)) (q (w 0x98c13086870e7a 0x146c26a86990a8a 0xbd41a285210a2a 0x1c8e17481c706fa) (w 0x18a405380730ab1 0x2b4071806100ca 0x40c0858581048e 0x19e417f831d0e46)))) (q (q (q (w 0x29e06185a10172 0x172c229802b0cce 0x91c37147238b52 0x151428a88070682) (w 0xbd418a850b0d32 0x114c371c2e906fa 0x1c8c2e585a90852 0xac333802b0bde)) (q (w 0xdbc11f87dc8e47 0xd343b18029047f 0xdd41bb8671025e 0x172c2d4872302d6) (w 0xac2e9867905fe 0xfd4397402988a6 0x1d2a015c0c31012 0x30c447436f827e))) (q (q (w 0x1bac192889088a7 0xb6441884490852 0x84433684490852 0x29c37145a98cda) (w 0x149434084290c7a 0x29e33685a90bde 0x29c33384490d35 0x131c29486f2814f)) (q (w 0x2222292c50f0a16 0x16a634e8699090a 0x1b122e5c4cb099e 0x1a6e18f866d881e) (w 0x18f4215c42b014d 0x1b8e215852a8d8b 0x19c417f83750119 0x1b14371868106ee)))))) (q (q (q (q (q (w 0x168433c80a702d6 0x10ac0148607013a 0x234097823e811b 0xddc338834d10fe) (w 0x24436286e30d02 0x5ac1ba85d30052 0xa62158679014e 0x47409083cb0f59)) (q (w 0x23e17d808e811b 0xcb204ec69301ad 0x1f2a053c4290892 0x8bc370416b8512) (w 0x1b405980f4847f 0x2ce0d6818480db 0x6b61a681310ee5 0x29a215c0a90ef1))) (q (q (w 0x199c32185c10676 0x29e01480c31032 0x3ee3dd80fb05a5 0x8d40fc818904c5) (w 0x51c000855c8d27 0x30c27384ab092e 0x13d439b86748d8b 0xd7408486930d8a)) (q (w 0x9340ef80c30412 0x3ec40f8251049e 0x134c290821903be 0x122c37a869d0d32) (w 0x29c24184810912 0xcec19640a782a2 0x20640538632865b 0x438846e38186)))) (q (q (q (w 0x12ac2478497028e 0x19e433381090d26 0x120c37a815106ba 0x944127848909a6) (w 0x1a740ef8209103e 0x606186e30902 0xcd414d84e10a21 0x1afc1a282f70072)) (q (w 0x42418a83190686 0x1484104800101f6 0x122c37a869d0d32 0x10bc37184830902) (w 0x77c061835d0052 0x62c3624001814e 0x81c105857103ca 0x1a740d186990212))) (q (q (w 0x29e06188190902 0x93427a87370c09 0x14841fe85f7014e 0x2064244848b09a6) (w 0x181c30085fd0212 0x30c1ae81510002 0x125c0014001842a 0x1682001c4ab08be)) (q (w 0xcec38940a78002 0x164c2c3832c81f7 0x29c22484290052 0x5413740018002) (w 0xa04053c2b90022 0x9ac1894147850a 0xa4434a418b84d2 0x44a0d1c0c10096))))) (q (q (q (q (w 0x7c40af4113824a 0x122425084d303e3 0x9a60e380db090e 0x44a0abc12502ad) (w 0xcb2089c4e703be 0x9540d9426b8852 0xf3c0a481cd00f6 0x9a203dc10f01de)) (q (w 0x17ba0d9c05906fa 0x1aa42c081b300f6 0x174c34080c30212 0x24419086f105e6) (w 0x18f400086670676 0x9aa03dc0290c9a 0x193403d85d30896 0x12940f8407b8052))) (q (q (w 0x14841a241b389aa 0xba408481c70366 0x9aa0d9c37d00b2 0x6cc2d341f18b82) (w 0x4842e785b50a0a 0x7c4135800f023a 0x23413541f18892 0x7c622481f1070a)) (q (w 0x3ec069800f0a09 0xd343f683cf042a 0xcec21f82410c22 0x2069c4290892) (w 0x1fa2000c07b03e2 0x16e432b872705a6 0x1ec01480010892 0x1ee19b818e8003)))) (q (q (q (w 0x10bc35c83b9031d 0xa400085f900f6 0xc52120c5a103e3 0x11e4051426985ee) (w 0x7ca051c4e708aa 0x21ba135c0a30042 0x43c077429b85f2 0xdf4011822881df)) (q (w 0x22e04580a28453 0xae617481c707a1 0xa42c980d30481 0x1e404240d383e2) (w 0x216063873080f3 0x205a0f8c0210145 0xe243f3424184d6 0x35c3af881684d7))) (q (q (w 0x1bd434c86aa865b 0xcd606b84830902 0xf462c080550c79 0x7b21a7c34f0621) (w 0x95440e43fd84a6 0x212406e443f8852 0x11e60a387a288ab 0x1cbc10483f306cd)) (q (w 0x30c01583f706cf 0xaa1f9c13f0057 0x20f2247c13f051e 0x1a9437385850802) (w 0x18d224bc389075e 0x916122863b06f2 0x6aa247c37b091d 0x1386131825f0386))))))) (q (q (q (q (q (q (w 0x62e0c5829b08fd 0x16ea23fc2e30569 0xe5430144f5818a 0x7c13f43958726) (w 0x198a288c2af0552 0x16c238845705f2 0x17ac15482af003e 0x1182154c4e7051e)) (q (w 0xc622b8c0990126 0xd7e34c84d706be 0x135e06082990631 0x15722c2c2f90b85) (w 0xb3c220455d89ea 0x16e6140830e8883 0x18da0d9c1b309f5 0xe5633a839505d2))) (q (q (w 0x1fc21d0c13b0741 0xdf43da45bb8746 0xeae16083aa8b87 0xdaa2f5c10b0689) (w 0x1bda231c36d08c6 0xf72301c12704f6 0xa42fd4657910e 0x7c18446638bf2)) (q (w 0x1484245809b01ba 0x35a184c5170d9a 0xaa00dc0db0036 0x1182015c1450532) (w 0x1a7424286190036 0xd1214cc4cb099e 0x120428a80db00fe 0x98613080c31096)))) (q (q (q (w 0x986130884b0995 0x1aa640787b30955 0x10e33f80430dd9 0xad2306c23b0c19) (w 0xe041ab46ab8652 0xde440085c28d73 0x1b16147877e8d7f 0x48c1f885bb06b5)) (q (w 0x7e611b81f903ea 0x5e421783811109 0x19b20bcc1210236 0x84c2d345bb8702) (w 0xa1c18d87e68dc7 0xd5c1aa82cf0012 0x174c090811b0712 0x14343d084f68dcf))) (q (q (w 0x214426184c50a52 0x174c10880170b7a 0x240098379027e 0x143637385cf001e) (w 0x67620784490339 0x49c25584f506cd 0x126c25981590c1a 0x4fc0ef85c90b5e)) (q (w 0x1e0c147824f04a2 0x9340ce85d709ee 0x4fc1bc81c70a1a 0xd7437385cf02fe) (w 0x174c10880170b7a 0x3c00480130b0e 0x5e2e985870dc6 0xa4289831b0b75))))) (q (q (q (q (w 0x5c2e281790bae 0x161c2e985bd0dce 0x5e00780090026 0x48408e800f10f5) (w 0x48408d8354823b 0x5fe19e882282f3 0x77c04b809f0009 0x32604b80c8800b)) (q (w 0x46e090811b0f1d 0x3c00980090c51 0x10441c0811c8243 0x486090850d8b8a) (w 0xa3c17480c30ac1 0x5c2c3c1090a53 0x4c00485390242 0x1b7c1f24121801e))) (q (q (w 0x48609085b48b5f 0x17022dac76b1025 0xc406c41218242 0xcae19584368b77) (w 0x171627082390355 0x172604a809b08bd 0x1c6227cc12109f1 0xadc137827507a6)) (q (w 0x211c26445d38242 0x1b7e19783408baf 0x151a371c381035d 0x9bc1bb837d0bae) (w 0x174a2ebc4f90242 0x9d4371438d871a 0x48410782710ba7 0x84441846e78822)))) (q (q (q (w 0x83c264828f07e6 0x1efc2eb86e70a8e 0x175e09082b709f2 0x19ea2a8c1210aa1) (w 0xa428f86e7865e 0xadc3df82f509f2 0x1c622a8c5510242 0xf4c2a885470702)) (q (w 0x1efc014826f04ea 0x34a2a8c121056e 0x161c2a746eb8426 0xe3437585470426) (w 0x48415b87bf0bae 0x48415b87bb09f2 0x7ee18d81fa871b 0xa3c0fd83f30a9d))) (q (q (w 0x10bc38c83810a8e 0x9cc137827507a6 0x132427c87bf06fa 0xadc2a88513071a) (w 0x6040f641fb8242 0x10341c083fd033a 0x7ec28f84290fde 0xf4c2eb838d081e)) (q (w 0x484139826f04ea 0xb3422041818c52 0x24c22b419d8802 0xbd42da869683f7) (w 0x92e085824a84e7 0xade37a869f10c1 0x1ab21c6c3ed086d 0xfce1858311107e)))))) (q (q (q (q (q (w 0xd1a1fec76d02bd 0xd4a1a3c2e30662 0x187a220c3890762 0x1df412544c9838e) (w 0xa3c1b344f985d6 0x7040d54513827e 0x154616e85608383 0x12c0a2846d01b5)) (q (w 0x12c01b80da88db 0xfe01f81ae8b6b 0x13c024858508f9 0x30402381ca835f) (w 0x12b40ba845f0962 0x11e131825f034a 0x306076822701e9 0x1140aa84b501c5))) (q (q (w 0x72e1a686b882ab 0x89e17d80ab0615 0x1c320dbc1b707c9 0xe2c1f5430b819e) (w 0x154c18c43eb8762 0x12c6061869910ce 0xe041a68041007d 0x1e1a01fc2130822)) (q (w 0x10fa020c0d30636 0x1afc1e0877100f6 0x17dc2ad813f038e 0x103c2d585fd041a) (w 0x182422480410bfe 0x17f408486c480f7 0x162c06185ff0bee 0x1824224804100f6)))) (q (q (q (w 0x182419d85fb09e6 0x20e2020c6090cc6 0x1c7c1a0407b85d2 0x20ea25ac32f087f) (w 0x9ac30244f3881e 0xdf40df83e08aa7 0x16fc3b386b0837f 0x39e07380ea8b57)) (q (w 0x3ae028804b08b1 0x175e33f80430539 0x1b2a130c10904c1 0x41c420461f8d12) (w 0xed622583b4820f 0x7ea225c57f0be1 0x64c05941fb8132 0x1bc16b40b3844a))) (q (q (w 0xafc133406f8506 0x148a112c307060a 0x4842e742838302 0xafe39585f48243) (w 0xb5e2f186390cb1 0x1652183c13306b1 0x178a1acc5930052 0x19a2291c5e10052)) (q (w 0x1a0c2f8863f00f6 0x173e0a3835280f7 0x18e632680290cb5 0x51c2e788350395) (w 0x2012331c381069a 0x82a168c2d505a2 0x16c422c80a50b76 0x21d410440a588f6))))) (q (q (q (q (w 0x234090447b840e 0x6b61c181ac811b 0x5fa2ddc44d105d 0xa2c2a8417f8852) (w 0x5ce15e81728aa3 0x180a289c37b0a25 0x2fc2364603813e 0x13e608584f888db)) (q (w 0x12354c7b10d51 0x119c15b400589ce 0x1a7c13b830110ae 0x66c0604467846e) (w 0x2c141419b8696 0x36c05f88788d5b 0x21e40ed40bf81ba 0x2fc028804b08c2))) (q (q (w 0x21640d5873a817f 0x175422f823703be 0x31436683030046 0x13f43fd8517018e) (w 0x8e19782f50fae 0x30407a81970059 0x81a016c2c9058e 0x18ca0cbc221043e)) (q (w 0x2a442241db891e 0x8861e7822a843f 0x1a1a163c6a706ad 0x4fc1bd828f0a4a) (w 0x123c31f44fd85ea 0x1e5425f820a8bab 0x101c1ff86e28417 0x89600f822487ff)))) (q (q (q (w 0xf2c341837d0c7d 0x101e34285f10fda 0x101c339837b0c7d 0x8442d144078be2) (w 0xd541678820897f 0x48c1c0834d0396 0x6441ed46a78d0a 0x56413e83a105d2)) (q (w 0x109c0dc83030566 0xfe41e082230646 0x18ac33e826d0fda 0x116426f86cd0ce6) (w 0x7dc383809f012e 0x129425e854503e6 0x18ac28785070a16 0xbd439684070d0a))) (q (q (w 0x1a9c33485f103be 0x1ca441c41918ce6 0xba4145818b0b5a 0x1fb431f83c10c06) (w 0x19f40c8873d0d1e 0x17c433482f50c56 0x1a1433981df080e 0xb3c29e82868317)) (q (w 0x62e0c586088323 0x1bf40f3822502b5 0x12e425d869d0942 0x4fc37b81f70966) (w 0x56e17a81df091a 0x5620dcc7830935 0x101c31f81b9038e 0x6e60c585f1027e)))))))) (q (q (q (q (q (q (q (w 0x31422f81ab09f9 0x17c4315867d0a26 0x18fc17a81df091a 0x88e2f88127024a) (w 0x62e304818b0372 0x8fa0dcc2230c11 0x7dc0ac809f08be 0x130c37a84a103e6)) (q (w 0x101c315867d0982 0x77c24685f1027e 0x88e0dc82f50c12 0x89633e82350355) (w 0x12e425087c302b1 0x27c22f82250e42 0x56a112c62b0cfa 0x8940fb84b30f06))) (q (q (w 0x4fc203822310a2 0x18240ef848d0be2 0x56a111c1b905ea 0x88c06280970a26) (w 0x77c20385f10372 0xa241b8415b8c12 0x79c18b81390373 0x7dc259869d0d32)) (q (w 0x77c17a80c5012e 0x18fa111c685070a 0xc14193873d04f2 0x12cc25d86990dfa) (w 0xbd433e86f703ee 0x19cc11181df0cd2 0x1a640dc873c83ef 0x7ca0dcc685070a)))) (q (q (q (w 0x19f40dc84b310c6 0x27c22f813903be 0x18ac09e813b03ee 0x4ee30486730446) (w 0x12840f9823f02b1 0x81426084c30dea 0x19f404f822508be 0x4ec0fb81df0c56)) (q (w 0xbd439684070446 0x1a0c0ad867303be 0x4ee2f886090316 0xd3408a81910395) (w 0x10441c2813b0246 0x62c341815b0ce6 0x84408ac68505fe 0x183c339413b8d0a))) (q (q (w 0x1f1c2a5413d8d0a 0x18fc02c807b0212 0xf0409d85a30186 0x19a4339813d0fda) (w 0x1ee20385f10d0a 0x12fc03d85d50be1 0x13ca08ac685022a 0x1a1209dc44d0796)) (q (w 0x19a209ec1150afe 0xc7a09ec13d0b9a 0x83c020415b819e 0x4563428115027a) (w 0x1e4a09ec2110d09 0x1f6a0c5c6e10742 0x8a0c8c23103ca 0xa6420b40238212))))) (q (q (q (q (w 0x134c0a081b98da2 0x30c0dd83e50f0a 0x6e426941418212 0x8c05241b98186) (w 0x131c24586150036 0x12ac25784170a42 0x30c0848191083e 0x18042f980410282)) (q (w 0x133c2d481b88047 0x180408480230996 0x8e06180410be6 0x81a052c0c30b95) (w 0x79634e86990eea 0x48c3cc816b0395 0x127c0ae817d0272 0x22520b5c0590e1e))) (q (q (w 0x3ac22f86a90b8a 0x206406d80950096 0x145c26a848b0d3e 0x1f9a0fbc73f0a42) (w 0x9ec0fb4223871e 0x1d6a112c109065e 0x36c21c82a704ae 0x148428b848b0d3e)) (q (w 0x8fe17481090e7e 0x2440e182390edd 0xc9419883110d96 0x101411285f9047e) (w 0x1814011824f04a2 0x30c2a8880d0446 0x42402085f30c02 0x176413b85fb0bfa)))) (q (q (q (w 0x1aa111c5f70616 0x10e423a84ef0472 0x146c26a869f0b8a 0xba439f85210a2e) (w 0x41c128824f080a 0x11f2035c1090036 0x12c035832f0536 0x121440c80db0036)) (q (w 0x15442f986010a12 0x42402080c3101a 0xcc4277406b8bfa 0x133c28c85c50ac6) (w 0x203403582258212 0x180401180c30aa2 0x17f408480410be6 0x17dc30282230bf6))) (q (q (w 0x19ec2ff422384d6 0x17f417a8041065e 0x28418b423f8bee 0x1a6418186b10546) (w 0x170c2a0853f0d9a 0x71c11f87ed0782 0xbd41118053009a 0x17f42fd832f0bee)) (q (w 0x88c2c5820d0082 0x84c2ec40a18aa6 0x187212bc2230b16 0x144c1fa83f70d92) (w 0xfc2ff855b04f3 0x1bbc08880e30172 0x95c02b837d0aea 0x17dc050826b0c0a)))))) (q (q (q (q (q (w 0x88c2c585fb008a 0x17fc2ad836e807f 0x83401f85fb0bfa 0x163a050c2230b16) (w 0x1294387815f0e6a 0xf042e1854b0a86 0x2841c0834d0fda 0x71c01f85fd06fa)) (q (w 0xfe111858b041a 0x28619782f50605 0xfe2a9803f0bed 0x2e628b83ef0e39) (w 0xc6c2fc823f0bf5 0x1ca42e14223807e 0x71c11187ed0782 0x10419785f705d2))) (q (q (w 0xfc18d85f90bfa 0xa9412c86c28447 0x4fc17a832f09fa 0x18142eb85ff0ab6) (w 0xc6c2fc85f70446 0x1042fe803f0bf6 0x139423e4223841a 0x6c06d82a30096)) (q (w 0x1424242806b1032 0x8c2a8880d044a 0x1042f986010186 0x150a011c5fd0212) (w 0x1fb41e0883902d6 0x1061be81c705d2 0x17dc08c80230c09 0xc7c17f85fb0b16)))) (q (q (q (w 0x9441f24023807e 0x7dc2d884ab0376 0x148426a85770612 0x1cfc28b869f0f66) (w 0xa2c38a406b8212 0xd34011411985ba 0xbdc36140238446 0x7de2c385fc82d7)) (q (w 0xd6c0b387170ac1 0x17f40a3818f0762 0x42410a844d0712 0x162c0fb86050bfa) (w 0x156c18f858b0186 0x17fc11185f7007e 0xd12011c5fb0046 0x6c218403f85ba))) (q (q (w 0xe9c0df418f8632 0x3440cb84aa837f 0x181a0cbc61901d6 0xdfc1d940238046) (w 0x1ce42b141f7869a 0x45432742238212 0xb0426e42258cba 0xdac0a6829c847f)) (q (w 0x5361a6846306da 0xc3212bc65704c5 0x24c237427b8132 0x119c3aa427d83ea) (w 0x1a0c280864a850f 0xfc43f842898b3e 0x1b421581808533 0x6060e4825680db))))) (q (q (q (q (w 0x13c214cc29903e9 0x24c06880eb0aa2 0xa8e230841681a3 0x1fa2152c3a30fa1) (w 0x2443ae42a7867a 0x48c13b81ca8567 0x1724150818a85ef 0x1ecc407809b012a)) (q (w 0xbd427385ab0606 0x1b341488029022a 0x121c25084830d3e 0x7d20c5c48909a6) (w 0x8a150c1df046e 0x83c01143058422 0x7ac05582008617 0x12bc20b80468157))) (q (q (w 0x7cc3d282630312 0x1a7c24486d10996 0x1304262869d0dea 0x8dc04c80930212) (w 0xc401c8694808f 0x93c02382090932 0x139c11b80ff04a2 0x24c0ef81090186)) (q (w 0x15e40c040318132 0xce4060810f0b06 0x20841d183bd0696 0xd343f685cf0782) (w 0x3fc126813b0d06 0x8940488109070e 0x41ae81510062 0x202023c0cf03de)))) (q (q (q (w 0x1a7423b8209006a 0x6ac240848708be 0x139c02a8765020e 0x1b201ac2e90212) (w 0x6ac22f810f005e 0x207a036c67d09ce 0xd431f40818b5e 0xce433e806d0b06)) (q (w 0x93409d88210d06 0x8940ef80c30102 0xd606781ef0002 0xce42c1810f0fc5) (w 0x4ec34188210392 0x3d407b80f280db 0x2084040c33900ea 0xd74286806d109e))) (q (q (w 0x11c1168235006a 0x2640498091070e 0xd740a88031044a 0xc606781ef0002) (w 0x125423d80390139 0x5441ae867d02ea 0x33c0f780010212 0x93c12881df0412)) (q (w 0x2064240869d103e 0x134c34982a10186 0x206424184890dea 0xc608480c30062) (w 0x105c25782510281 0x1ee201ac10909ce 0x120c244869f09a6 0x93c01a40398472))))))) (q (q (q (q (q (q (w 0x134c05281b90da2 0x642023c10909ce 0x65c02f406d849e 0x504130825f0c2a) (w 0xcc00d804709ce 0x1484263848b01b6 0x1b401a85150d32 0x6aa023c0c30212)) (q (w 0xcc02382510006 0x122c34c80db0036 0xd42908515098e 0x30c084806d09ce) (w 0x6e018830a8007 0x94c41881cf07d1 0x11341e5813b0426 0xe1c1ae850d0df2))) (q (q (w 0xce0e484ea8063 0x70c010855d0955 0x7d40f98251049e 0x12f434c825f04c6) (w 0xd14290851509aa 0x11e17481df09ce 0x29606382910631 0x3ce1948423087d)) (q (w 0x11e2cd80470b21 0x153c033802d00dd 0x304076870101ca 0x20c419c80730336) (w 0xcc2b780470206 0xc42c983d3085e 0x12f40fa809103de 0x1b6c00d823703be)))) (q (q (q (w 0x173a016c01b0062 0x164c1c383a3069a 0x1d3436540478036 0xca41f781c30376) (w 0x10e411987f107ba 0x139c016854b008e 0xcc440d823705d2 0x143c2b580470872)) (q (w 0xc2c2cd8237005a 0xf4c018402d8b22 0x1be0698594808f 0x112c01682130b29) (w 0x544023859f00de 0x84c2cb8213041e 0x11e010845e805b 0xcbc11b828708b5))) (q (q (w 0x5941ea885f00df 0x8dc19787b10872 0x7cc17b830281a7 0x15ac2b284bd0db2) (w 0x77c11b803101a6 0xb417a832f070e 0x1601b80048063 0x165410780310045)) (q (w 0xbfc10983590b46 0x812016c6cf005a 0x131c0ef8207000a 0xc63078664800b) (w 0x4201bc1df02a5 0xb43c440d38cc6 0xd541de883081ef 0x5c1e7822b0266))))) (q (q (q (q (w 0x8c3f68381069a 0x84409b401781ee 0x111440a40f7805a 0x4cc0f685cf05fa) (w 0xd3407b817b077a 0x3600687ed0702 0x3407bc78d0395 0xb420887f70022)) (q (w 0x14f41c0834d002e 0xb4208834d0702 0xdc04284a8801b 0x5e0ef84e7098e) (w 0x132a016c2810021 0x11842fa82f90306 0x139c01a84170472 0x13c061810900da))) (q (q (w 0x6bc40c40498092 0x148428a848b0d32 0x12606184e70092 0x122c11c85210069) (w 0x1b402480db057e 0x23413840358212 0xdb41f181788093 0x9c43858385105e)) (q (w 0x13e20882750506 0x89c02780b70ef5 0x83c1ff862c809f 0x104402785d3009e) (w 0x17c2027c227041e 0x17a42f185ed0006 0x1e601d8078811b 0xb418881ff0395)))) (q (q (q (w 0x1ab2016c023009e 0x51c38c404f8022 0xce42dd834d0702 0x10ca016c02d0676) (w 0x15a415a817d0256 0x140c37e82e5094a 0x124419983030806 0x25443c85c908b2)) (q (w 0x16fa04ac0590136 0xa2c14880950ed2 0xbd402c84e7106e 0x13e00a804e812b) (w 0x26e1a6853d112d 0x1794035c32f00d5 0x17b42f1852300f6 0xd742f485df0bc2))) (q (q (w 0x88203dc00d09ce 0xd340a6809b060e 0x484011809504ee 0x256112837d038e) (w 0x104404a80410cc1 0xb41c0807b001a 0x190a04ac023041e 0x1ec00680950082)) (q (w 0x256011820f005a 0x3404a80410ca1 0x8c107802d00f6 0x12040c5880a812b) (w 0xcbc17a80c30f3e 0x19d432586590212 0x1ec00680950cca 0xb41128023041e)))))) (q (q (q (q (q (w 0x18c4449862e80f7 0x34112807b0c66 0x16ec1c0866d005a 0x1ee0ad800c805b) (w 0xd3407b4095805a 0x106c1a8409b8702 0x2de01680950046 0x126c0f287fd0415)) (q (w 0x30c1fe817d04b2 0x71c1be800d00b2 0x81c12c80da81ef 0x126c251869d0912) (w 0xce403a80f881ff 0xdb41e787bb0456 0x102407f87950272 0x3dc091820103ba))) (q (q (w 0x10742e08411045a 0x179405a81c700b2 0x30c0188633041e 0x254016800d0ca2) (w 0x26c3dd40758046 0xdf4006817d0246 0x83c2f281c70c66 0x8f41e784f281ef)) (q (w 0x1eec19c807301ea 0x1284268825d049a 0x40c082857d01ee 0x71c05a8075057e) (w 0x106c20e85e500b2 0x19440618031041e 0x3404a85c10c66 0xc5203ac02d0046)))) (q (q (q (w 0x3de00680c305e6 0xf040e183a707b9 0x13cc2f68757011a 0x1e7c06d85f10276) (w 0xd74240853f01ae 0x23600680c300ea 0x122c0c3800301ad 0x17c41a285210456)) (q (w 0x30c01180590bd2 0x1a3406d400385d2 0x30c1ae82e90006 0xc3a001c02306a2) (w 0xf3c0018855028e 0x3dc208811d09e6 0x2d420e808d0d32 0x34067831f06a2))) (q (q (w 0x4ec0118075005a 0xb420d802d083a 0xc2c00680750212 0x1ae273806a8007) (w 0x178c32c80410019 0x4ea001c00300ea 0xe1858003070a 0x4844278081009d)) (q (w 0x8c0d8823d016a 0xc7c3f680030242 0x183c016800d019e 0xc307863a8007) (w 0x18dc01a85de805b 0xb4001809505fe 0xc2c00680c300ea 0x12b412881b6805b))))) (q (q (q (w 0x10605d8818806b 0x18c203ac21d0ba1 0x18fa016c02d0006 0xe001802d016e) (w 0x1efa016c2d3009d 0x7bc000807b066e 0x20600680cf0006 0xd3400381ad0fed)) (q (w 0x1adc1dc8010811b 0x23409b81610a0a 0xc0f7841103aa 0x1ec20d8381069a) (w 0x26c3df407b8102 0xc0f7800100f6 0x13a000c00d019e 0x43c3407b867a))) (q (q (w 0x1e2c00140018892 0x14043204081801a 0x1a5c25884b2812b 0x224159819a816f) (w 0x12ec2bd8489021e 0x95c0f981b50392 0xb4419c83a30246 0x7bc3df85cf0136)) (q (w 0x190411b810903be 0xd341c087030a02 0xf042eb865905d2 0xc000865d0fda) (w 0x2ee3288631001a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980582631),(1,16711999540),(2,130869393196104342948741141),(5,1671301),(6,16711999512),(8,1671303),(10,1671315),(11,8782545827965852218809440375291908),(13,9187518973136522108953),(17,1474612),(20,16979255381),(21,468430991934038023),(22,139104932987068),(24,136904700723296),(25,508960089576013841),(26,1000352269719303057131539079193),(27,1950092727538851881),(28,1265580220942229536),(29,9076843046387410083975),(30,188024743452694),(31,1585320400450560032),(32,1261061223655571475),(33,16175128711),(35,14942159957622517809158),(36,8560329691126360490116),(39,1966284),(47,178283314408939000453610389508),(53,37783101304552712588304409),(54,68723436421142),(55,15385629461313302994997),(58,1076487316078608443),(60,4990047236500344288641421721829511),(61,16980508893),(64,16711999656),(65,6494042131851214160008),(66,1396163716596441095),(67,7674638264415596716172),(69,3099161103420054618116),(70,1108013067185856645),(71,959364587232329875),(74,7821982490538356940825),(77,136904701485220),(78,3210048738393241862164),(80,12544348973408069525572),(81,3099161102320341663748),(82,188022327418887),(83,13691822212),(85,959370086870974611),(89,105016045478050),(91,4990047236500343743664629418991641),(92,1589839394113216572),(93,16711999574),(95,123622995615123215392964633),(96,76170444013856571874508940),(100,14647097636781151133702),(104,1182071540036068061029989426087454395779424265),(105,75264155626138407890116740),(115,846779545021481100),(116,3456759802610970293228242346074146392454111236),(117,14647043593583743614985),(119,9335043388883439091857),(121,563003285842821180),(125,9445872513898264248482),(126,6493974575108024533128),(128,7010550962617083674769),(137,51509734987502575367690101888523583492),(138,138546787311701),(139,1130524467044843668),(140,31435650370187261385113608),(141,15570935971),(143,80273342496875),(144,1966243),(148,1315075283132653572),(150,8560307158836116242568),(155,810742502202318980),(158,138550613057660),(161,170431214927919),(163,1745093),(167,124825649627337671062511689),(170,6288081815591667270534361824665609),(171,89462466222551896017911816),(177,69517404073944176476626992),(181,3579082731498989207584),(185,307041169708493863709477290050),(186,1769972931565568044),(191,16980222140),(194,102266259734690),(198,13577312605488242360365),(199,465552803077886750912658966577954018213906),(206,1139535514053419196),(209,391853301903335431),(212,1648378493358686247),(213,222108462866476),(214,127007888580741),(217,34155733401264833100587033),(223,111225787599515054718165033),(224,1819512527802212369),(232,1085467027878199441),(237,463923544016101401),(241,51177427936563469212387987540404125700),(242,1860034479557951510),(243,170430141087763),(248,3099219650764966346758),(251,132506654777517),(252,114859317102682050759401492),(253,14499438108649850052614),(262,10268082216),(271,120960776315027),(273,34155733486834875892203545),(274,16913170556),(276,34155733401252737667211269),(277,99517480665250),(286,103915996954786),(287,4132561604457372418052),(288,762596453855854163665327636486),(290,131956831232041),(293,1441205211099373585),(301,111225344855152482161516577),(306,80273342496835),(307,2804229396311381688324),(308,188022595969046),(309,16712081624),(310,27381252195),(311,887298196832829572),(313,3210116313280722411545),(314,124804368744580),(316,31435871731112847163596822),(317,2150158270771006118239077379776518),(318,6247145584145743035067464222449670),(319,1459212463857246212),(321,131951194325124),(324,76171182027723709994508341),(332,114859316620748507757060116),(333,22951944211),(334,1630342),(336,169333179719700),(337,58488567395543243858251839327531220996),(338,139104932561005),(339,139103053709396),(340,487341180580491557492088282619628262457360),(346,15053020595190753755202),(347,15385147558008749203492),(348,4169401049958414884896),(354,1139540463332327612),(355,8560280159230396498068),(363,89469365845299857287593992),(364,140754468946125),(367,62128917037073),(368,3579082728200118861844),(375,8892253978219376681096),(386,16711360564),(387,1017926228882399405),(388,13023815693936053395461),(389,16711491636),(405,14020088513048997437500),(406,2213847997219260776468),(410,26296350424615403810635796),(419,12987070831176427577376),(421,138554573168781),(423,8744806150612281106580),(424,140754468642997),(431,1860044377377398806),(434,13208422760010325221414),(435,31435871731111196553953302),(436,13208364209916567142441),(441,9445804949457486725286),(454,1711436584522055740),(458,1657456611449176161),(459,279808000370424893023302664236),(461,170428463538214),(462,33853944816841031409844268),(463,99135754491495030840434713),(464,262463237744544753136515039236),(469,1639371844329447468),(470,1648379043718479918),(473,1085495068713197741),(474,139104395894989),(475,9445872508950931685538),(479,1135039063399170220),(483,1648378493358686254),(484,309519165997544756919897989124),(488,136349105725449),(501,9445818447612454764713),(505,77380587629354832205881492),(514,309519165997544756919495245870),(522,1441214007326769193),(524,15089828501747556081668),(530,11806479210458009477145),(536,262474421489161483201370275844),(544,1121528813534683332),(545,1261048029516038161),(549,1135044003616849944),(553,436899747228958745),(554,18135842811238431282331656),(555,1769950938648330244),(557,4612100396326377136148),(558,120960776315013),(559,1823994134176776196),(560,1842008532686258180),(562,15385147558008749203476),(563,126039076547071979991506965),(564,436899745416740896),(565,11843318661460032880688),(566,3800358069446904061959),(567,6247145584145743035067464222392326),(569,3350793),(572,9445872508950932005033),(573,93702598165043754723098630),(575,1010191112170163810792387452994),(580,3514649),(581,3547417),(582,463918595878305799),(583,463918595274252313),(585,3350821),(587,9445872513350387859624),(588,252559716987521837668862312452),(592,3481897),(594,3547433),(595,14352044320389790793794),(598,1819512527466643500),(602,4612235510913945960508),(603,1139547611097366716),(606,3547445),(611,3547447),(612,10920981455021548027940),(618,3547457),(619,1540287703248216071),(621,3252549),(624,14906410425567597264928),(627,67),(628,3481929),(631,14942340130748496445506),(632,14610298737421724516418),(634,1787976885251268612),(635,80273342496840),(636,3579082721601572380689),(637,34155733401264832295149588),(639,1531305793096949828),(640,563003285439946777),(642,9187519004477435986054),(648,812186592599899358982828531782),(649,3800421132487279058966),(654,1261030437799796743),(655,1134987379439861884),(658,12654934865555545899046),(660,34155954870289455863037977),(661,16980574449),(663,972861642084851847),(665,421967749342159459622477478531062644752388),(668,80273342496854),(674,3481969),(675,1035908187637710950),(676,1153060609606352936),(678,227056332455986),(679,684627416702812184),(680,3579060206902842753046),(682,80273342496864),(683,940899719710343969995888762940),(684,2031820),(688,3579060207452397240342),(689,12987016787981905764377),(694,9076870067985173766183),(696,15089733919008555704326),(706,188022327025683),(707,4169428084752130842649),(710,139104731668655),(718,15237479035876024066089),(722,34155991763773752843902984),(729,12618036865012607426579),(730,10330505465492771381255),(731,47834460495897),(732,990909030104408212),(737,111225344864155832655675433),(739,12618036865013211799574),(740,14942245541958624911366),(743,129757943185621),(747,1974503),(750,1072087508416955247032837283848),(757,193520556703761),(762,1441214007192395808),(769,25692699261630871540932613),(774,11363757328498919055401),(776,140754468700333),(780,170428463259667),(782,13208337187768711561257),(783,465523892308099012833568045482388725547052),(784,990910679573217461),(786,1139529467276443829),(788,136349240836228),(796,16980574420),(804,208915598762037),(822,139104932921560),(827,1387137825308483604),(829,34155954870292205582041161),(831,16175128774),(835,1540287703248683081),(836,1540287703248683087),(837,1139548160517644349),(840,227054990180374),(841,11807303344999421444116),(842,3210048738393241862152),(844,3383639),(845,1139547610493386904),(846,3383607),(847,3416445),(848,37782916796576829731733536),(849,1261055726567235604),(850,1153060609606951132),(853,1010196854899879905402200621122),(855,1153058960071073967),(857,84122774044758),(858,3121521),(859,139104932954332),(861,119302649348120),(862,31133234447846165530722324),(863,2292184663154700393794777030926374),(864,139104932823228),(866,34155954870289455863037974),(867,3121461),(869,262470492037476332793191841836),(870,3416405),(872,3514721),(873,2892097),(874,89464347903039054343880711),(875,2287666510258040471572),(878,3210102804130436554759),(879,1585335794821406800),(880,1819512527466668073),(882,3023207),(883,309519165776215358181449809993),(884,25389877416324768745963524),(886,16175128742),(890,3416373),(893,51509735027119074365772026651791638532),(895,3383655),(897,131956966441169),(898,1121512861085368344),(899,15089819494550180372486),(900,31435871618509110637756424),(903,3449161),(909,119302783664152),(912,169328817643556),(914,170428463489062),(915,139100905914530),(921,9445854497302006890648),(926,188022327517254),(928,4612235510914415558688),(929,1585320401322975249),(930,391851654045286425),(931,1441220604396478496),(932,257515709381291302889053274120),(933,34155733401264832295256072),(937,99136086640987943144570948),(938,15385147558010427047996),(940,34156213174255431157678112),(944,936845489248239752),(952,1153060609338491070),(953,1044959372659425413),(955,10330415389651463372805),(961,15237479035876024066086),(964,11275534389),(968,279796513545776008663348224020),(971,13208364209916567248966),(973,8117414164280642797713),(974,9187559531922454118424),(978,208924121587772),(979,1153060609606951100),(981,131948912369735),(983,1153058960070656111),(984,208915598762076),(985,208915598639163),(991,1671254),(992,31433842409103159684497416),(999,1535794549719973938),(1001,257506036793998641153001570312),(1003,1585335794821406752),(1005,279256165601509398),(1007,3800308528752095395862),(1009,8117490733720645304465),(1010,6493974569610130817159),(1011,136905372795096),(1013,508963389251969091),(1017,1585329197751697481),(1018,1585320400047513617),(1019,9076843046387410337926),(1020,128452537793668148296753200),(1023,279807698175895011507852148768),(1030,4612122917624860639254),(1031,14020966716625668907040),(1035,169328817643540),(1038,77380587633858430155210914),(1039,1396163717401845785),(1042,227054990303302),(1044,15436709990),(1045,1671240),(1046,15385147560759206117436),(1049,1139543212446990500),(1057,13691584552),(1062,1135039063399170237),(1063,12819202210),(1064,1396172513494868009),(1067,1711436585126035509),(1068,15385147558008279416877),(1069,1261083213888143380),(1073,1819512527668027438),(1074,1153058959534121150),(1075,227054989918233),(1076,116561924366485),(1078,1139543210030604452),(1088,136349710737540),(1093,34155954870289456265691158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574673,get4 s2574673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3de21a86c7102d 0xa07cc0eb01b5 0x16d424c40ff846e 0x24c263848b0412) (w 0x3fc3d280f70ad6 0x139c1ae839902e2 0xc061800103be 0x34a083c00d0176)) (q (w 0x1fdc00181ef000e 0x1e208834d0702 0x18ca08ec1510101 0x2ec08e85df0036) (w 0x8ec0ba412b801a 0x120c37a881700ea 0x4b424a81fb01ae 0xdb4017803b08f6))) (q (q (w 0x82409c81a70a0a 0x139c208835d103e 0x2ec061800303be 0x1d61a68387001a) (w 0x48c04d83bf06a9 0x3fc2378721030e 0x36c06b804b0126 0x130426286f50912)) (q (w 0x40ef84e700ea 0x4ac1e981210186 0x2041c3800d0176 0x3da025c34d0006) (w 0xe6408380ff0132 0x12c00680030726 0x424025c11d0256 0x1e42aa4075801a)))) (q (q (q (w 0xef419c80c10152 0x6b42e7804f0696 0x20432187030afa 0xe0411b8105016e) (w 0x7bc2088075069a 0x40c1e980010006 0x12e00680bb0096 0x1d604680d30fed)) (q (w 0x12c1128151000d 0x6c2f840078002 0x19a400680bb000e 0x852003c0010096) (w 0xc0f780cf0036 0x400686690176 0x192c1a680748003 0xe0400381ef0822))) (q (q (w 0x6c00080030a02 0xc42eb80bb001a 0xaf41cb4001800e 0x1322001c3d907c2) (w 0x8b40164007827e 0x26406c400d83ea 0x2d4011401b80a2 0x1140e88760805b)) (q (w 0x8c2d380c30d2a 0x17b42b980730212 0x177c14782e90fea 0x42f3834505b6) (w 0x63a018c5e30212 0x145424586990b0a 0x20342f480310a42 0x42f382bb0186))))) (q (q (q (q (w 0xc62f885e30212 0xc6018820d0b11 0x171c025c2f30b71 0xdd414081f880a3) (w 0x9437a84e9055a 0x1ddc22a8483090e 0x13c420c80eb0132 0xaec2f485db056a)) (q (w 0x12c3444075846e 0xce4084805100ea 0x179c2ef85b3051e 0xca40b5404b8002) (w 0x1064075877680a3 0x13c407c82b509e2 0x15a424586d1007e 0x176c2d9804b0ad6))) (q (q (w 0xa3c02882bb0bd2 0x42f381090bbe 0x35c06880da8097 0x1e405e807480f3) (w 0x122c34f8515007e 0x12c28785070d32 0x176c2ef828f00a2 0x42f382bb0bd2)) (q (w 0x69430f403f8212 0x109413183f703c2 0x134c0fa86930652 0x122437a84650d32) (w 0x42411b84830902 0xfc04886a30097 0x179c2f485db0212 0xc4201fc2bb0002)))) (q (q (q (w 0x2bc03ac3390502 0x178c01f85890636 0x119a018c5f10062 0x141c2f6882d0712) (w 0x179c2ef86870cf6 0x8dc22d82f50002 0x17842f885e3065e 0x32201fc20d0062)) (q (w 0x114c2c44079891a 0x17c419782f5007e 0xc62f180310bc2 0x116a01fc0ad0045) (w 0xcc42324081846e 0x1a82025c4830096 0x8a046c2e7074a 0xca43a0409b83d6))) (q (q (w 0xc442140a98846 0x2b618f826a8063 0x8a05ac2430045 0x80401140b18162) (w 0x2ee0f48022816f 0x8a05ec12f0045 0x4d401140d18266 0x3660f7821881a7)) (q (w 0x4da075c1ef042d 0x7f401140f783de 0x3fe123802281f3 0x8a083c23d0045) (w 0x744011411d8c4a 0x4ae1a880228243 0x302096c22b0045 0xc1c01140c183de)))))) (q (q (q (q (q (w 0x4ce1d98022825f 0x8a09ac13d0045 0x7dc01140ab8156 0x8e3108022826f) (w 0x4ee32680010c89 0x4f60ae856d055d 0x14ca0a0c339009d 0xa4329414d8612)) (q (w 0x2ec206413b8276 0x1e6c09640bb885a 0x1b5422f4153820e 0xcc4046415b8742) (w 0x1bd434f8298811b 0xa6014811482bb 0x45611b833b0cb9 0x159c002854504b5))) (q (q (w 0x8dc21c86a10ad6 0x10ea002c32f0102 0x196a03dc42900f6 0x1bec00641618426) (w 0x56416b8125003a 0x152c26384a5097a 0x18c435f85c30526 0x4fc32886130caa)) (q (w 0x196c0ef80010ca6 0x5842f18659038e 0x8b415283e0801b 0x132c318841505d2) (w 0x2144261869d0a8a 0x341e08771049a 0x43298659038e 0x103c0b085e30ca2)))) (q (q (q (w 0xf9a006c65b0892 0x1c9a00ec7710166 0xe241d7801d079a 0x112421485bd0f4e) (w 0x3632d840f001a 0x93421087af06c9 0x1bfc2b58725086e 0x8dc25984bd0d3a)) (q (w 0xd6c16680c0803b 0xbbc1d8807303ae 0x7439081230f7e 0x38419784f90af6) (w 0x18c43f3871b01be 0x434067844d0712 0x3432e840f046e 0x5842f1813f0ca2))) (q (q (w 0x7632d80010ca6 0x127437d804d05ad 0x4fc30986550982 0x1b941b2404d8bc6) (w 0x108c059c3970b86 0x13434f87b3086e 0x27c00283a7074a 0x18c4197808105d2)) (q (w 0x194406786130e36 0x4fc006865d046e 0x77c32d80010ca6 0x178c00e8659038e) (w 0x2cc318400582c2 0x1ecc21b82c10846 0x1a7c416885910ae 0x8dc00086530c26))))) (q (q (q (q (w 0x1a026c32f038e 0x130424e82d702aa 0x204048804d0167 0x3432e810d065e) (w 0x5842f1813f0ca2 0x77c32d80010ca6 0x136002801d0cb2 0x178c09f810d0165)) (q (w 0x196c000865302c2 0xa4c3a540b38cb2 0x8a409f81550df6 0x1acc07140df838e) (w 0x130c25082d7008a 0x48c2ab828501be 0x1a7c40b87210c1a 0x18c405780b30dea))) (q (q (w 0x1954002804d0c82 0x8dc328810d0c26 0x194c09f800d0cba 0x19640ef865b0002) (w 0x160b085e3003a 0x194c002837b0c61 0x5842f1865b0002 0x23a002c65b060a)) (q (w 0x30c196400d8136 0x1bfc3cb8312803b 0x1361e182950d32 0x17aa047c0d1016d) (w 0xce43f140b385d6 0x37e227849681a3 0x17bc21484490a91 0x38401885e481c3)))) (q (q (q (w 0xba436f40318bde 0x38e166833e81c3 0x98a0aac4ff016d 0x12b203ec07d00fe) (w 0x27203fc4e702b6 0x108c195409d8186 0xd54200843c82b3 0x3fc1d78389089e)) (q (w 0x5860a8878882b7 0x56e0ad8165800a 0x56c19d80f9096d 0x37e0a8816501be) (w 0x11e205ec0bd0061 0xcec06f8031089e 0x113c1fd873282b7 0x59c1f54165871e))) (q (q (w 0x113c16682c910da 0x140b286a50f7e 0x56c06f8031089e 0xd843fc848681bf) (w 0x16427d879101ba 0x56e08481c706f2 0x59617480590b49 0xde400285950c62)) (q (w 0x194401880010ca6 0x13a0b5c0df0cb2 0x13e224842905b2 0x4243ac83a300f5) (w 0x142ca865105d2 0x1964329863106ee 0x421484470782 0x1ee224840f01be))))))) (q (q (q (q (q (q (w 0x50c0a64171849a 0x45426386410c32 0x158c1118521045e 0x77c19286510212) (w 0x954427881d030e 0x16f4309865500f6 0x142ca80010ca6 0x112421480df0cb2)) (q (w 0x5ac18581710c62 0x286050802880f7 0x22a06fc13f0e91 0x4242be408b8042) (w 0x42c2cb41158ade 0xcec1534105820a 0x5ae1c48628829b 0xa0c1c4811b014d))) (q (q (w 0x452053c62904de 0x1f5c0144105820a 0x46e1c9839c822b 0x5720b8c37b0b39) (w 0xbb4019415d846e 0x54e08781528067 0xc2089c1270225 0xe3c01841278426)) (q (w 0x5e60e9803082eb 0xc20bdc38b0061 0x764018417d8706 0x60e0e680308303) (w 0xc2034c0690061 0x18c018406780ce 0x5260a4803080c7 0xc20a5c14b0061)))) (q (q (q (w 0x59c01841318262 0x5a60b4803082cf 0xc20c3c30b0061 0x54407b403182da) (w 0x5b60a8821a81ef 0x3aa0c4c1510721 0x8dc02540eb82a2 0xebc0b583528097)) (q (w 0x147c13a80a70506 0x5ae05e835682a3 0xd4c1ab819901ed 0x62e0bd816a81ef) (w 0xc120c7c1270c51 0x29c141838901ee 0x3de0c7862904ea 0xb8c19883a90d41))) (q (q (w 0x118422f82b50356 0x24c27b846d0aa2 0x1f6c00e880d0132 0x47c13281df0186) (w 0x8dc07b854f0212 0x42a381510aaa 0x153a08fc6290a72 0x151c27b80f7091e)) (q (w 0x29c141818b0002 0x14e408f862904ea 0x19e4000866a814f 0x546197885681ef) (w 0x62e1d8828106b5 0x29a043c183010d 0x1c22065c0cd0196 0x3361bb8059038e))))) (q (q (q (q (w 0x19b419d834f0d6d 0x44a0c7c0af0cd2 0x79c0a18007049e 0x12e434e84a1040a) (w 0x1e09f81df0966 0x1bfc2b5838d0c39 0x1dca089c4b3097a 0x4c60be834d0262)) (q (w 0x1c820c8c1c70fbd 0x22e11b82a10116 0x31c045831b031d 0xc140ef80070a26) (w 0xbfc18d826b0cca 0x197c31980cf0cc2 0x1cf2045c1270002 0x4fc30681ab0a4a))) (q (q (w 0x12ca0c7c02903be 0x31422f818f104a 0x77c30185130dba 0xa3c1bd86610c2e) (w 0xc1417a80010cbe 0x49c319808b0c86 0x6ac1cd408b8cce 0x46a0c7c1bd0dc2)) (q (w 0x18c3f2411b8586 0x4400a80a6832f 0x2f41ad400b8016 0x123c339401182f6) (w 0x6660458650802b 0xd8a0cdc2ef0015 0x3c05341a5852e 0x552004c0130012)))) (q (q (q (w 0xd6c1aa82770812 0x99c1e181a4801f 0x10dc1d283c907da 0xcbc41681590872) (w 0xb2c17840138d3e 0x2260388089033e 0x21320aac1990b2d 0x4443f14159859e)) (q (w 0x2ee05d8184833f 0xe7a047c0b5011d 0xba42b1815b0602 0x216411f8150816b) (w 0x20b41d5843882a3 0x18320d2c32f0d3e 0x172402041a783be 0x66a020c4e708be))) (q (q (w 0x8dc01b406580ca 0x18c0338282806f 0x6be43181e2835b 0x19c07680e5023d) (w 0xbbc19c807300c6 0x52405d40638302 0x24376834d026e 0x2ee057819e80cf)) (q (w 0x66a088c11105dd 0x1a408fc181021e 0x5261628832826f 0x16020c0c1270b21) (w 0x16620cdc2eb026e 0x49c2c9419f824e 0x16641bb85908363 0x6de0be8354836b)))))) (q (q (q (q (q (w 0x93c0e1802101d1 0x98c0a187210542 0x135426384bd084a 0x582010c1df046e) (w 0x2bc2cc40e9819e 0x29c01380888373 0x3c40cb80e5035a 0x9240bb810f01de)) (q (w 0x9e004807102f2 0x20a038c16906b5 0xcbc32540838306 0xcbc32240898d06) (w 0xa4c13d40ef8ce6 0x9413f40f1851a 0x4f20b4c2ab004b 0x2a09ec4a109d2))) (q (q (w 0x240c241778672 0x60e004872682f3 0x482083c009020d 0x2409641218012) (w 0x61600483b6825b 0x213a07dc00901f5 0x240a941978012 0xadc09281a48013)) (q (w 0x60c0738178824b 0xf0409e40838106 0x42c3a187ff0a36 0x71c1be82e900ae) (w 0x18bc280863e81cf 0x19142808672827b 0x57c01282b082a7 0x152c2a184a50e1e)))) (q (q (q (w 0x15c419a402587be 0x57e0d18551056a 0x35a0bcc34d036d 0x1354270404b8096) (w 0x98a06bc45f0a1e 0x424025418388d6 0x11408f83d08097 0x134c349811a835b)) (q (w 0x122437a846502ba 0x37611b80dd0906 0xd9a03ec4d500f9 0x10da08dc1df027e) (w 0x145434f8699007a 0x46a01ec7f30a2e 0x2e433d411b851e 0x1da05cc2e90682))) (q (q (w 0x2ea03bc3b90776 0x6403b40bb8282 0x1a2c0d580f508be 0xcc16f822d046a) (w 0x43433c86270b02 0x18f4052829b0d02 0x2bc214833b0cb6 0x20a00cc0d90c72)) (q (w 0x9c03bc55900e6 0xcec057801900d2 0x6606c810d0c72 0xa84390804709c1) (w 0x29400c8685046e 0x135425e86990536 0x189c1a285210a2a 0x1a04174865b0cf2))))) (q (q (q (q (w 0x2bc03b40198c7a 0x43431c833b004e 0x64c07e402780d2 0xce405d80ed0182) (w 0x11e039810d015e 0x25c25e80c708dd 0x148428b803d10b2 0x1934070832f0102)) (q (w 0x1a1411b8559008e 0x42c2c08069004e 0x36431381df0032 0x3ac340865b0c7a) (w 0xa6c114845e8033 0x2140d382a10356 0x131c25e80370d32 0x77c0e3854b0a7e))) (q (q (w 0x1d1c0e08262804f 0x2940f84037846e 0xa84390803d8536 0x148428a84bd0d32) (w 0x33c17f819b068a 0x8dc00c863d01b2 0x5ec03740478cb6 0x145c08a40698032)) (q (w 0x196c023864d00d2 0x64295868501d6 0x6409b80d8808f 0x3ac023810b0b02) (w 0x1a7c0a887548033 0xcbc040809f046e 0x6600c8666808f 0x1a61bd828f01bd)))) (q (q (q (w 0x1972002c0050b29 0x5431f406f80f6 0x40278672802b 0x1de027801880e7) (w 0x1bc03985870c7d 0x1de00c80770cd2 0xf5c1e081970ee1 0x1a4430883a30a7e)) (q (w 0xba420784490d6e 0x1ee19d828f06ee 0x20e03b81810031 0x1c3c10182df0551) (w 0x146434c86ff0f06 0x21617483770a2a 0xb5404381270209 0x1adc081800b0596))) (q (q (w 0x10a422480fb0676 0x1ec1748085068a 0x6403780730106 0x1dc225807702aa) (w 0x8b415c40738032 0x431a81090d82 0xa3c0d940778676 0x5cc34c826880f7)) (q (w 0x17d423481830996 0x1b0435b822d0746 0x71c01486370c16 0xde419d81091116) (w 0x1bc061807700f6 0x18fa03bc0730032 0x403b867300f6 0x1de039801900de)))))))) (q (q (q (q (q (q (q (w 0x18cc000848f0cbd 0x1cc03b801900de 0x1ee22483f280ef 0x42cc81b90636) (w 0x46a041c33b0032 0x2bc03d408586f2 0xa435d833b0b22 0x1ee00c806f00ee)) (q (w 0x28c22f8677035d 0x1c35f8053078a 0x4fc0638069018a 0xba414784e7038e) (w 0x58c051c085010f 0x4041837900f6 0x71c00c806f0052 0x1ee03b815500e6))) (q (q (w 0x21c00080850ce5 0x19f400086730052 0x1dc0aa807b0c7e 0x1ce00c806f00e6) (w 0xa4039804f0c9d 0x1a0a039c01900de 0x64039804f809e 0xd14010852080e7)) (q (w 0x1954329863105d2 0x1cc00c80010c26 0x1ad41ca40778212 0x30c0af407b8c92) (w 0x430d866b0c6a 0x2a404680770032 0x20e03982370212 0x26404984d70545)))) (q (q (q (w 0x8400e850f0a42 0x14a431b8109046e 0x1cc03b80830fd6 0x24c06b40218212) (w 0x30c00e83190132 0xa3c0d186610c2e 0x1944000865f0c66 0x640108073046e)) (q (w 0x137c172827e80ef 0x3542b882af055a 0x12f4274801b0542 0xc64287850b0916) (w 0xddc14780c30056 0x1cc17f863300ee 0x185c00c80010cbe 0x11fa00dc0210ca2))) (q (q (w 0x11b42a885610ae2 0x860ef80c3013a 0x1eac31d810900a2 0x19bc33a862300e6) (w 0x199432c80190002 0x40cf401b8036 0x1c8401e81f48057 0x13b427184bd0d32)) (q (w 0x4a4390403d83be 0xf0c259853f031a 0x137c2538493009a 0xabc288801f09b2) (w 0x166c273803d0ea6 0xcc417480f3051e 0x6d411b85990172 0x1417f86bb0002))))) (q (q (q (q (w 0x6418d807302aa 0x11cc02d404d8036 0x144415784df003e 0x29c01e802f0ea6) (w 0x87c17482ff08ba 0xddc19283310066 0x8dc01580b9051e 0x1cc00280190302)) (q (w 0x7e026801b02aa 0x1664017c59b0145 0x64000831b0d76 0x6c0aa800505fe) (w 0x1d40054033803e 0x13600081b9007b 0xbe002802f0b21 0xbc028c0af0079))) (q (q (w 0xbfc00d8155009a 0x7e00c801f0066 0x7c3ce80510b3d 0x6e17f801b0032) (w 0x77c27a80790d79 0xbd4373401f85ea 0xce04a8650805f 0x190a026c1530cbd)) (q (w 0x8dc147858704e6 0x136000842f009a 0x62028c13d0c65 0xcc2178051009a) (w 0x62026c0730036 0x6c2028c04d0056 0x6c00c8181005e 0x134002815500e6)))) (q (q (q (w 0x6fc00b405180a2 0x8dc07080270a42 0x20404f809705d2 0x10bc07786450c6a) (w 0x1ec00284e70036 0x1cc00c8001048a 0x91403d80a2804f 0x9c03980190002)) (q (w 0x1cc002802f000a 0x4c260405b804e 0x69c00b86fb0a5a 0x77c09f8007091a) (w 0x27c04b82f5046e 0x16c317832f0102 0x144122807b004e 0x1342738155000a))) (q (q (w 0x6c03980190002 0x4e0938018800f 0x1cc21786650512 0x130200bc0070036) (w 0x183437d8531024a 0x123409f8113003e 0x27c11b82f503be 0x1eac31d82450102)) (q (w 0x188c00c80010cde 0x196432580890cea 0x6c039842f0cca 0x55a003c017000e) (w 0x92c37d818f00ba 0x1334260849d08e2 0x4fc023845f08ae 0x8dc17a81df091a)))))) (q (q (q (q (q (w 0x5e04f80970a02 0x110c022811f0af5 0x93c128848901ba 0xf4c15086d70976) (w 0x8dc08481df000e 0x1c8200dc01900de 0x133c37a870f02d2 0x8dc02a8037099a)) (q (w 0x15ec0878062803f 0xad416e800b003e 0x1954198832901e2 0x26422f806f0122) (w 0x6c2b884df0126 0x194c328810908da 0x1c31881df0002 0x7e30986410032))) (q (q (w 0x9e01b86d30e85 0x43c01bc0630015 0x117c00f80270af6 0x6c04880990126) (w 0x194408481df08da 0x195430980070c62 0x190403780010ca6 0xca00dc0e90032)) (q (w 0x6400d806f05fe 0x7e2c680fa8037 0x30c147880d0041 0x4ec1da8828804f) (w 0x1c00c80010ce6 0x1c214801e8067 0x15408f8582803f 0xa3c0618695008a)))) (q (q (q (w 0x1c00f86690212 0x193a00fc01b0066 0x103c00f40338d36 0x1c0ba80cf0066) (w 0xed4415401f8032 0x612019c0070c7e 0x11e207858d029a 0x1c00f80330c9e)) (q (w 0x216c08f401f8032 0x7425d81050912 0x8dc06180cf0542 0x2c15d815e803b) (w 0x6c00c80010cd6 0x15ac25e827c8067 0x11b4013816f0c92 0x139c084880d0066))) (q (q (w 0x8dc00d80c303be 0x15408f857c804f 0xa3c0618695008a 0x40c01b81048067) (w 0x244013865f0066 0x6c00380cf003a 0x17a013c0190002 0x15840a2850f00fa)) (q (w 0x1d1418c86950067 0x203400582bb0862 0x18cc31a86370212 0x9c00e80990126) (w 0x6400084e7000e 0x7611b801b0186 0xc6434a80210065 0x2c15d84310e8a))))) (q (q (q (q (w 0x12c40680990126 0x191432386430212 0x139c00f8237003a 0x64000801b0186) (w 0x742db801a803b 0x6e0038019089a 0x110200ec0010c69 0x6a00fc00b028e)) (q (w 0x11a00dc0cf02c2 0x77c1204021889a 0x2a019c237004f 0x12ca01bc007076a) (w 0xf9c39083c1029e 0xec41a4812302ce 0x14005801f0316 0x640ba844d0036))) (q (q (w 0xdc2d18237000e 0x6c00c81270056 0x48c0c5800a808b 0x1c1af84b30e42) (w 0x1c2023c01b000a 0x10d408f83a3028e 0x1a1c05983ef0ade 0x12f434c86d10ad6)) (q (w 0x31c01384b30976 0x8dc0228047018a 0x1401580370b46 0x1c00d8175024e) (w 0x6400d81b10032 0x7e200801e804f 0x1914015c31b04d5 0x1c00d80010b32)))) (q (q (q (w 0xac0b040378032 0xae0138019000e 0x12cc01080330449 0x144c06280c702e2) (w 0x9c01b802b03be 0x6c00280070032 0x6413580068043 0x55400d80210d76)) (q (w 0x2b400c40218036 0x8400982ff000e 0x28421187ce8027 0xd04171829f09e2) (w 0xcbc04080c90516 0x4c36e84e70052 0x1401082f503be 0x8439e85170036))) (q (q (w 0x9b4283801b000a 0x8dc00383d3024a 0x20406485310e0e 0x1b742738029065e) (w 0x8417a81df0026 0x4335801b000a 0xeb41b440278032 0xa3c1bd81430d12)) (q (w 0x9c26085070a4e 0x3242988537024a 0x4c36e82370102 0x139c00383d303be) (w 0x14014832f05ea 0x6c0aa80210036 0xae00d8591004f 0x5c2a6855f0f61))))))) (q (q (q (q (q (q (w 0x4c040801d03be 0xbd427383d30032 0x1c045832f004e 0x6c00280290056) (w 0xcc435540078042 0x5e068800a8027 0x156200cc0070419 0xc1400380ff02fe)) (q (w 0x6e0038135000e 0x4c403382fb0091 0x10c33f841302f6 0xec018401d800e) (w 0x102c05b40218296 0x1c01680ff023a 0x1c0c340278642 0xc600d816c8057))) (q (q (w 0x2f4342801b004d 0xac013c031000e 0x168c00a806e8063 0xc401380010036) (w 0x9c224812a802b 0x168200ac007002a 0x3200dc007041a 0x5641ab400d800e)) (q (w 0x54217817d02f2 0x2a013c007017a 0x3405380610222 0x2c409080650196) (w 0x2192005c007021a 0x41c08b83cf04aa 0x1c00b814702ee 0x15c0e28068802f)))) (q (q (q (w 0x2c2c0403185d6 0x34c3b9400b8062 0x343144033800e 0x10c1bf80331102) (w 0x2c40058671069a 0x2e00381990c7a 0xa0419c80f9058d 0x6242c085590176)) (q (w 0x18f4058835d0062 0xf1a006c0070332 0x14ec01281a90f82 0xca427884ef09b6) (w 0x42c07381190662 0x71c1be84e700ae 0x5c2c0402585d2 0x19c41a68413004a))) (q (q (w 0x1144340810d001a 0x10bc17f81990016 0x18f433c80b1002a 0x168400c8005000e) (w 0x3620481328017 0x1b2c01183250071 0xc5c128834705e6 0x122c34c81e50a42)) (q (w 0x139c0d680db0902 0x1b406783210cf2 0x30c0848551101a 0xa3c00386670c7a) (w 0x54340801d0ce2 0x5e31e800b0cb6 0x18a200ec6c50ce1 0xefc05581950042))))) (q (q (q (q (w 0x104c013816b059e 0xd340be81790262 0x42400b83d3003a 0x18f405e8015085e) (w 0x199c005865b0186 0x2c067816d000e 0x1c016808e8017 0x1c0c3800a802f)) (q (w 0x8a414986e8803b 0x860ad874b0fa6 0x3400b402380b2 0x36003800b0712) (w 0x34096801f0d5d 0x36003800b089a 0x3432c81c70041 0x4fc02c837b081e))) (q (q (w 0x18c43288109003a 0x2c00082ff0ca6 0x5e003800509ce 0xf200fc28f04f1) (w 0x32010c007005a 0x1452006c00b081e 0x118400987f302e2 0x1d2c35f80530786)) (q (w 0x314006879d038e 0xdec09f801f018e 0x166c2cc8155051e 0xbfc010831b0d76) (w 0x400b84e7002a 0xa009c01d0016 0x14fc2fa83430472 0x4fc43384cb0a2a)))) (q (q (q (w 0x6441288405038e 0x18ec08480c31116 0x424406806d048a 0x2c00084e7002a) (w 0x4c247800d0186 0x123c3198017003a 0xe00e80170026 0x4c12281650c69)) (q (w 0x4001866f003a 0xc32f800d0016 0x402001c00b0002 0x394047812d032e) (w 0x19405388810136 0x43401f81210a5e 0x175c338400b800e 0x1602006c63d0062))) (q (q (w 0x6c18e800d0016 0x2e32d80030b42 0x4ba006c02f0051 0x4b4004833f01c6) (w 0x1fa004c0070006 0x4e4118823903ce 0xdcc25a84c7094a 0xa7421085210452)) (q (w 0xf3c43287f305c2 0x14bc00481a104aa 0xd3420980e70b02 0xdf4174800d0ce2) (w 0x71c01f863d063a 0x2c34084510032 0x18e417a8029065e 0xc32686790b42)))))) (q (q (q (q (w 0x21a2004c0070cb6 0x522005c0b7033a 0xcbc34283af01fe 0x2f4001864d064a) (w 0xd0c009c00702f6 0x156200ac1090d02 0x694116800f0762 0x203c31e80bf0a6a)) (q (w 0x135424586cd0d3e 0x42400a85210a2e 0x1a04009817b017a 0x3e00380030c9a) (w 0x20cc00884090015 0x3c34283af01fe 0x1a0400180bd02f6 0x203c01a400b800e))) (q (q (w 0x1a7c28e80410f66 0x145c18484d50916 0x2a007c1090a42 0x2406784e702da) (w 0x1934014865a8017 0x1ac31e40118006 0x44001864d0cf2 0x1c12004c0090016)) (q (w 0xc142cf400b8006 0x1c18280088023 0x1c0c380088027 0xc00980ac802b) (w 0x1c00480110012 0x5e014806e8023 0x4400180cf0159 0x3c3eb40198012)))) (q (q (q (w 0x19d40848015001f 0x24008804f065e 0x4600180190c96 0x2e003800b0011) (w 0x16642c8800d0009 0x4400480010026 0x8c31740058016 0x71c1e98001048a)) (q (w 0x1e0038109027e 0x5400484e7002e 0x2e00880050006 0x177427685210169) (w 0x71c08480cd00b2 0x424197800e801b 0x1c00686370016 0x42738015048a))) (q (q (w 0x1400883d30012 0x1ac00b40078006 0x1c07b86450c6a 0x1400480010006) (w 0x160aa80038022 0x432f81db0055 0xc33386510006 0xa)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  intro h15 h27 h28 h32 h44 h58 h59 h64 h78 h79 h92 h100 h111 h114 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2574673 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1339 u122 122),(R u121 Z2939 121),Z4044⟩,⟨Z378,(R u114 Z1755 114),Z3432,(R Z4162 u60 60)⟩,⟨(R u79 Z771 79),Z2135,Z3713,(R u79 Z771 79)⟩,⟨(R u85 Z1066 85),(R u114 Z2675 114),(R Z3915 u60 60),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1452 21),Z3105,Z4093⟩,⟨(R Z480 u14 14),Z1821,Z3512,(R Z480 u14 14)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3764,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1129,(R u101 (R u85 Z2746 85) 101),(R Z3937 u60 60),Z1129⟩⟩,⟨⟨(R u65 Z129 65),(R u78 Z1536 78),(R Z3209 u122 122),(R Z4114 u107 107)⟩,⟨Z521,(R u37 Z1911 37),Z3574,Z521⟩,⟨(R u27 Z953 27),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3827,(R u27 Z953 27)⟩,⟨(R u32 Z1196 32),Z2806,(R Z4000 u112 112),(R u32 Z1196 32)⟩⟩,⟨⟨Z172,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3327,(R Z4135 u112 112)⟩,⟨(R u92 Z611 92),Z2019,Z3647,(R u92 Z611 92)⟩,⟨(R u92 Z1017 92),Z2613,Z3874,(R u92 Z1017 92)⟩,⟨(R u57 Z1242 57),(R Z2885 u64 64),Z4023,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u121 Z2943 121),Z4048⟩,⟨Z405,Z1765,Z3437,Z405⟩,⟨(R u32 Z796 32),(R (R Z2143 u44 44) u58 58),Z3719,(R u32 Z796 32)⟩,⟨(R u21 Z1077 21),(R u114 Z2684 114),Z3922,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1490 85),(R u127 (R u121 Z3132 121) 127),(R Z4098 u60 60)⟩,⟨(R u78 Z492 78),(R Z1839 u44 44),Z3519,(R u78 Z492 78)⟩,⟨(R Z906 u50 50),Z2332,Z3789,(R Z906 u50 50)⟩,⟨(R u21 Z1142 21),Z2773,Z3983,(R u21 Z1142 21)⟩⟩,⟨⟨Z149,(R u78 Z1546 78),(R u127 Z3291 127),Z4119⟩,⟨(R Z534 u15 15),(R u101 Z1933 101),Z3613,(R Z534 u15 15)⟩,⟨Z969,Z2488,Z3831,Z969⟩,⟨(R u32 Z1202 32),(R Z2832 u63 63),Z4007,(R u32 Z1202 32)⟩⟩,⟨⟨Z184,(R u37 (R u1 Z1672 1) 37),Z3337,(R Z4139 u112 112)⟩,⟨(R u78 Z717 78),Z2028,Z3656,(R u78 Z717 78)⟩,⟨(R u92 Z1029 92),(R Z2619 u59 59),Z3878,(R u92 Z1029 92)⟩,⟨(R u121 Z1268 121),Z2910,Z4028,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1436 92),(R u121 Z3027 121),Z4082⟩,⟨Z459,Z1774,Z3495,Z459⟩,⟨(R u78 Z814 78),(R Z2169 u122 122),Z3746,(R u78 Z814 78)⟩,⟨(R u21 Z1085 21),(R Z2698 u100 100),(R Z3928 u100 100),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1504 32),Z3168,(R (R Z4104 u100 100) u107 107)⟩,⟨Z501,(R Z1844 u44 44),Z3546,Z501⟩,⟨(R u114 Z925 114),Z2343,Z3813,(R u114 Z925 114)⟩,⟨(R u85 Z1170 85),(R u114 Z2791 114),Z3992,(R u85 Z1170 85)⟩⟩,⟨⟨Z156,(R u32 (R u27 Z1558 27) 32),(R (R Z3316 u96 96) u112 112),(R (R Z4124 u107 107) u112 112)⟩,⟨Z567,(R u101 Z1938 101),Z3617,Z567⟩,⟨Z989,(R u114 Z2586 114),Z3854,Z989⟩,⟨Z1218,(R Z2855 u103 103),(R Z4011 u60 60),Z1218⟩⟩,⟨⟨(R u78 Z287 78),(R u101 (R u65 Z1698 65) 101),Z3352,(R Z4151 u60 60)⟩,⟨(R u78 Z721 78),(R (R (R Z2058 u100 100) u103 103) u112 112),Z3665,(R u78 Z721 78)⟩,⟨(R u21 Z1052 21),Z2645,Z3898,(R u21 Z1052 21)⟩,⟨Z1305,(R u57 Z2925 57),Z4032,Z1305⟩⟩⟩,⟨⟨⟨Z35,(R (R u92 (R Z1443 u91 91) 92) u96 96),(R u92 Z3096 92),(R Z4086 u112 112)⟩,⟨Z473,Z1785,Z3505,Z473⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3760,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1109 85),(R u37 (R u21 Z2720 21) 37),Z3933,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1515 32),(R (R Z3184 u58 58) u64 64),(R Z4109 u100 100)⟩,⟨Z512,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),Z3568,Z512⟩,⟨Z936,(R u78 Z2373 78),Z3823,Z936⟩,⟨Z1189,(R u114 Z2796 114),Z3996,Z1189⟩⟩,⟨⟨Z161,(R u32 Z1609 32),Z3321,(R Z4129 u107 107)⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1959 37),Z3632,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1011 u28 28),(R (R u114 Z2592 114) u122 122),Z3869,(R Z1011 u28 28)⟩,⟨Z1227,(R Z2881 u64 64),Z4017,Z1227⟩⟩,⟨⟨(R u79 Z331 79),Z1723,Z3412,(R Z4156 u60 60)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u57 Z2080 57),Z3675,(R u111 (R u79 Z754 79) 111)⟩,⟨(R u85 Z1061 85),Z2654,(R Z3906 u100 100),(R u85 Z1061 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4039,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1358 27),(R u121 Z2940 121),Z4045⟩,⟨Z400,Z1756,Z3433,Z4163⟩,⟨Z777,(R (R Z2138 u44 44) u58 58),Z3715,Z777⟩,⟨(R u85 Z1068 85),(R u114 Z2677 114),Z3916,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1456 21),(R u57 Z3111 57),Z4095⟩,⟨(R Z481 u14 14),Z1822,Z3514,(R Z481 u14 14)⟩,⟨Z883,(R u37 Z2284 37),Z3774,Z883⟩,⟨(R u21 Z1130 21),Z2753,Z3938,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1543 78),(R Z3210 u122 122),(R Z4115 u112 112)⟩,⟨(R u27 Z522 27),(R u37 Z1913 37),Z3577,(R u27 Z522 27)⟩,⟨(R u27 Z954 27),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3828,(R u27 Z954 27)⟩,⟨(R u32 Z1197 32),Z2812,Z4003,(R u32 Z1197 32)⟩⟩,⟨⟨Z173,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3328,(R Z4136 u112 112)⟩,⟨Z613,Z2022,Z3652,Z613⟩,⟨(R u92 Z1020 92),(R Z2615 u59 59),Z3875,(R u92 Z1020 92)⟩,⟨(R u57 Z1245 57),Z2887,(R Z4024 u107 107),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u121 Z2944 121),(R Z4079 u100 100)⟩,⟨(R u1 Z408 1),Z1770,Z3439,(R u1 Z408 1)⟩,⟨(R u32 Z797 32),(R Z2166 u122 122),Z3721,(R u32 Z797 32)⟩,⟨(R u21 Z1078 21),(R u114 Z2686 114),Z3923,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1496,(R u121 Z3138 121),Z4099⟩,⟨Z495,(R Z1840 u44 44),Z3521,Z495⟩,⟨(R Z908 u50 50),Z2335,Z3791,(R Z908 u50 50)⟩,⟨(R u21 Z1144 21),(R Z2776 u50 50),Z3984,(R u21 Z1144 21)⟩⟩,⟨⟨Z150,(R Z1548 u96 96),(R u127 Z3292 127),Z4120⟩,⟨(R u79 Z539 79),(R u101 Z1934 101),Z3614,(R u79 Z539 79)⟩,⟨Z972,(R Z2511 u50 50),Z3832,Z972⟩,⟨Z1205,(R u127 Z2837 127),Z4008,Z1205⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u37 (R u1 Z1677 1) 37),Z3339,Z4148⟩,⟨(R u78 Z718 78),Z2029,Z3658,(R u78 Z718 78)⟩,⟨(R u92 Z1035 92),Z2641,Z3879,(R u92 Z1035 92)⟩,⟨(R u121 Z1271 121),Z2911,Z4029,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1440 92),(R u127 (R u121 Z3036 121) 127),(R Z4083 u107 107)⟩,⟨Z462,Z1775,Z3496,Z462⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3756,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1104 85),(R u37 (R u21 Z2710 21) 37),Z3929,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1507,(R (R Z3179 u58 58) u64 64),(R (R Z4105 u100 100) u112 112)⟩,⟨(R u78 Z503 78),(R u37 Z1875 37),Z3563,(R u78 Z503 78)⟩,⟨(R u114 Z927 114),Z2346,Z3816,(R u114 Z927 114)⟩,⟨Z1180,(R u114 Z2792 114),(R Z3993 u100 100),Z1180⟩⟩,⟨⟨Z157,(R u127 (R u79 Z1595 79) 127),Z3317,(R Z4126 u107 107)⟩,⟨Z570,(R u101 Z1939 101),Z3618,Z570⟩,⟨Z990,(R (R u114 Z2588 114) u122 122),Z3861,Z990⟩,⟨Z1220,Z2859,(R Z4012 u60 60),Z1220⟩⟩,⟨⟨(R u78 Z288 78),(R u101 (R u65 Z1703 65) 101),Z3359,Z4152⟩,⟨(R u78 Z722 78),Z2064,Z3666,(R u78 Z722 78)⟩,⟨(R u21 Z1053 21),Z2646,Z3900,(R u21 Z1053 21)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z2926 57),Z4036,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u92 (R Z1445 u91 91) 92) u96 96),(R u92 Z3097 92),Z4089⟩,⟨Z474,Z1788,Z3508,Z474⟩,⟨(R u85 (R u65 Z862 65) 85),Z2265,Z3761,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),(R u101 (R u85 Z2736 85) 101),Z3934,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1518,(R Z3205 u122 122),(R Z4110 u100 100)⟩,⟨(R u27 Z515 27),Z1905,Z3569,(R u27 Z515 27)⟩,⟨(R u27 Z941 27),(R u78 Z2374 78),Z3824,(R u27 Z941 27)⟩,⟨(R u32 Z1191 32),(R u114 Z2797 114),(R Z3997 u107 107),(R u32 Z1191 32)⟩⟩,⟨⟨Z162,(R u32 Z1614 32),Z3322,(R (R Z4130 u60 60) u107 107)⟩,⟨(R (R Z590 u28 28) u44 44),Z2011,Z3635,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1013 u28 28),(R (R u114 Z2593 114) u122 122),Z3871,(R Z1013 u28 28)⟩,⟨(R Z1230 u96 96),Z2882,Z4020,(R Z1230 u96 96)⟩⟩,⟨⟨(R u79 Z334 79),Z1727,Z3415,(R Z4157 u60 60)⟩,⟨(R u111 (R u79 Z760 79) 111),(R u121 Z2100 121),Z3707,(R u111 (R u79 Z760 79) 111)⟩,⟨(R u85 Z1062 85),Z2657,(R Z3908 u107 107),(R u85 Z1062 85)⟩,⟨(R u92 Z1316 92),(R u121 Z2935 121),(R Z4040 u107 107),(R u92 Z1316 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u121 Z2941 121),Z4046⟩,⟨Z401,(R u114 Z1758 114),Z3434,(R Z4165 u60 60)⟩,⟨(R u32 Z794 32),(R (R Z2140 u44 44) u58 58),Z3716,(R u32 Z794 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2678,Z3920,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1475 85),(R u57 Z3112 57),Z4096⟩,⟨(R Z484 u14 14),Z1830,Z3515,(R Z484 u14 14)⟩,⟨Z894,Z2329,Z3784,Z894⟩,⟨(R u21 Z1131 21),Z2767,Z3981,(R u21 Z1131 21)⟩⟩,⟨⟨Z141,Z1544,(R u127 (R u111 Z3251 111) 127),Z4117⟩,⟨(R u27 Z528 27),Z1931,Z3578,(R u27 Z528 27)⟩,⟨(R u27 Z956 27),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3829,(R u27 Z956 27)⟩,⟨(R u32 Z1199 32),Z2813,Z4004,(R u32 Z1199 32)⟩⟩,⟨⟨Z178,Z1659,Z3331,(R Z4137 u112 112)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2023,Z3653,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u92 Z1023 92),(R Z2616 u59 59),Z3876,(R u92 Z1023 92)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2906,(R Z4025 u112 112),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1434 92),(R (R u121 Z2945 121) u122 122),(R Z4080 u100 100)⟩,⟨(R u65 Z449 65),Z1771,Z3488,(R u65 Z449 65)⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z2167 u122 122),Z3722,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1080 21),(R u114 Z2688 114),Z3926,(R u21 Z1080 21)⟩⟩,⟨⟨Z87,Z1500,(R u127 (R u121 Z3144 121) 127),Z4100⟩,⟨(R u78 Z497 78),(R Z1842 u44 44),Z3524,(R u78 Z497 78)⟩,⟨(R u114 Z922 114),Z2340,Z3792,(R u114 Z922 114)⟩,⟨(R u85 Z1157 85),(R Z2778 u50 50),Z3989,(R u85 Z1157 85)⟩⟩,⟨⟨Z151,Z1553,(R u127 Z3295 127),(R Z4121 u60 60)⟩,⟨(R u79 Z543 79),(R u101 Z1936 101),Z3615,(R u79 Z543 79)⟩,⟨Z981,(R u121 (R u114 Z2516 114) 121),Z3833,Z981⟩,⟨Z1214,(R u127 Z2841 127),Z4009,Z1214⟩⟩,⟨⟨(R u78 Z284 78),(R u37 (R u1 Z1678 1) 37),Z3341,Z4149⟩,⟨(R u78 Z719 78),Z2031,Z3660,(R u78 Z719 78)⟩,⟨Z1038,Z2642,Z3881,Z1038⟩,⟨(R Z1282 u91 91),(R u57 Z2923 57),Z4030,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u92 (R Z1441 u91 91) 92) u96 96),(R u92 Z3085 92),(R Z4084 u107 107)⟩,⟨Z463,Z1782,Z3500,Z463⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3758,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1106 85),(R u37 (R u21 Z2716 21) 37),(R Z3930 u107 107),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z100 1),(R u32 Z1511 32),(R (R Z3180 u58 58) u64 64),(R Z4107 u100 100)⟩,⟨(R u78 Z504 78),(R u37 (R Z1888 u5 5) 37),Z3564,(R u78 Z504 78)⟩,⟨(R u114 Z929 114),(R Z2354 u14 14),Z3817,(R u114 Z929 114)⟩,⟨Z1182,Z2793,(R Z3994 u100 100),Z1182⟩⟩,⟨⟨Z159,(R u127 (R u79 Z1599 79) 127),Z3318,(R Z4127 u107 107)⟩,⟨Z576,(R u101 Z1941 101),Z3619,Z576⟩,⟨Z992,(R (R u114 Z2589 114) u122 122),Z3866,Z992⟩,⟨Z1221,Z2871,Z4013,Z1221⟩⟩,⟨⟨(R u78 Z293 78),(R u101 (R u65 Z1704 65) 101),Z3378,Z4154⟩,⟨(R u78 Z723 78),(R u57 Z2067 57),Z3668,(R u78 Z723 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2647,Z3901,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u57 Z2927 57),Z4037,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1447,(R u92 Z3098 92),Z4090⟩,⟨Z475,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3509,Z475⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3762,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),(R u101 (R u85 Z2742 85) 101),Z3935,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u78 Z1532 78),(R Z3206 u122 122),(R (R Z4111 u60 60) u100 100)⟩,⟨Z516,(R u37 Z1907 37),Z3570,Z516⟩,⟨(R u27 Z944 27),(R u78 Z2375 78),Z3825,(R u27 Z944 27)⟩,⟨(R u32 Z1193 32),(R u114 Z2798 114),(R Z3998 u107 107),(R u32 Z1193 32)⟩⟩,⟨⟨Z163,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3323,(R Z4131 u107 107)⟩,⟨(R (R Z591 u28 28) u44 44),Z2016,Z3639,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1014 u28 28),Z2594,Z3872,(R Z1014 u28 28)⟩,⟨Z1235,(R Z2883 u64 64),Z4021,Z1235⟩⟩,⟨⟨Z371,(R Z1735 u50 50),Z3417,Z4158⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z2112 u107 107) u109 109),Z3708,(R u111 (R u79 Z765 79) 111)⟩,⟨(R u85 Z1064 85),Z2666,(R Z3909 u112 112),(R u85 Z1064 85)⟩,⟨(R u92 Z1325 92),(R u121 Z2936 121),(R Z4041 u112 112),(R u92 Z1325 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u121 Z2942 121),(R Z4047 u60 60)⟩,⟨Z403,(R Z1760 u100 100),Z3436,Z403⟩,⟨Z795,(R (R Z2141 u44 44) u58 58),Z3718,Z795⟩,⟨Z1076,Z2682,Z3921,Z1076⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1481 85),(R Z3129 u63 63),(R Z4097 u60 60)⟩,⟨(R u78 Z491 78),Z1834,Z3517,(R u78 Z491 78)⟩,⟨Z897,Z2330,Z3786,Z897⟩,⟨(R u21 Z1140 21),Z2768,Z3982,(R u21 Z1140 21)⟩⟩,⟨⟨Z146,(R u78 Z1545 78),(R u127 Z3259 127),Z4118⟩,⟨(R u27 Z532 27),(R u101 Z1932 101),Z3579,(R u27 Z532 27)⟩,⟨Z959,(R (R Z2461 u44 44) u64 64),Z3830,Z959⟩,⟨(R u32 Z1200 32),(R Z2830 u63 63),Z4005,(R u32 Z1200 32)⟩⟩,⟨⟨Z179,(R u37 (R u1 Z1666 1) 37),Z3333,(R (R Z4138 u60 60) u112 112)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2025,Z3654,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u92 Z1026 92),(R Z2618 u59 59),Z3877,(R u92 Z1026 92)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2907,Z4027,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1435 92),(R u127 (R u121 Z3026 121) 127),Z4081⟩,⟨Z455,Z1773,Z3491,Z455⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z2168 u122 122),Z3724,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1083 21),Z2691,Z3927,(R u21 Z1083 21)⟩⟩,⟨⟨Z88,(R u32 Z1501 32),Z3158,(R Z4103 u100 100)⟩,⟨(R u78 Z498 78),(R Z1843 u44 44),Z3525,(R u78 Z498 78)⟩,⟨(R u114 Z924 114),Z2341,Z3810,(R u114 Z924 114)⟩,⟨(R u85 Z1168 85),(R u114 Z2790 114),Z3991,(R u85 Z1168 85)⟩⟩,⟨⟨Z155,(R u32 (R u27 Z1554 27) 32),Z3301,Z4122⟩,⟨Z565,(R u101 Z1937 101),Z3616,Z565⟩,⟨(R Z983 u91 91),(R u114 Z2579 114),Z3835,(R Z983 u91 91)⟩,⟨Z1215,(R u127 Z2850 127),Z4010,Z1215⟩⟩,⟨⟨Z286,(R u101 (R u65 Z1692 65) 101),Z3351,Z4150⟩,⟨(R u78 Z720 78),Z2053,Z3661,(R u78 Z720 78)⟩,⟨(R u21 Z1048 21),Z2644,Z3895,(R u21 Z1048 21)⟩,⟨Z1288,(R u57 Z2924 57),(R Z4031 u60 60),Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u92 (R Z1442 u91 91) 92) u96 96),(R u92 Z3087 92),(R Z4085 u112 112)⟩,⟨Z469,Z1784,Z3501,Z469⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2194 u44 44) u59 59),Z3759,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1107 85),(R u37 (R u21 Z2719 21) 37),(R Z3931 u112 112),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1513 32),(R (R Z3181 u58 58) u64 64),(R Z4108 u100 100)⟩,⟨Z505,(R u101 Z1890 101),Z3566,Z505⟩,⟨Z930,Z2372,Z3821,Z930⟩,⟨(R u32 Z1187 32),Z2794,Z3995,(R u32 Z1187 32)⟩⟩,⟨⟨Z160,(R u32 Z1608 32),Z3319,(R Z4128 u107 107)⟩,⟨(R (R Z588 u28 28) u44 44),Z1957,Z3620,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1010 u28 28),(R (R u114 Z2591 114) u122 122),Z3868,(R Z1010 u28 28)⟩,⟨Z1224,(R Z2880 u64 64),Z4014,Z1224⟩⟩,⟨⟨(R Z296 u69 69),Z1712,Z3395,Z4155⟩,⟨(R u79 Z753 79),(R u57 Z2076 57),Z3670,(R u79 Z753 79)⟩,⟨(R u85 Z1060 85),Z2653,Z3904,(R u85 Z1060 85)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2928 57),(R Z4038 u100 100),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1449 21),(R Z3099 u122 122),Z4092⟩,⟨Z479,Z1819,Z3510,Z479⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3763,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1128,(R u101 (R u85 Z2745 85) 101),Z3936,Z1128⟩⟩,⟨⟨(R u65 Z128 65),Z1533,(R Z3207 u122 122),(R Z4112 u100 100)⟩,⟨(R u27 Z520 27),(R u37 Z1910 37),Z3572,(R u27 Z520 27)⟩,⟨(R u27 Z945 27),(R (R Z2376 u109 109) u112 112),Z3826,(R u27 Z945 27)⟩,⟨Z1195,Z2803,(R Z3999 u112 112),Z1195⟩⟩,⟨⟨Z164,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3325,(R Z4134 u112 112)⟩,⟨(R u92 Z607 92),Z2017,Z3641,(R u92 Z607 92)⟩,⟨(R Z1015 u28 28),Z2604,Z3873,(R Z1015 u28 28)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2884 u64 64),(R Z4022 u100 100),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z372,(R Z1737 u50 50),Z3427,Z4159⟩,⟨(R u111 (R u79 Z770 79) 111),Z2117,Z3710,(R u111 (R u79 Z770 79) 111)⟩,⟨(R u85 Z1065 85),(R u114 Z2674 114),Z3913,(R u85 Z1065 85)⟩,⟨(R u92 Z1328 92),(R u121 Z2937 121),Z4043,(R u92 Z1328 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
