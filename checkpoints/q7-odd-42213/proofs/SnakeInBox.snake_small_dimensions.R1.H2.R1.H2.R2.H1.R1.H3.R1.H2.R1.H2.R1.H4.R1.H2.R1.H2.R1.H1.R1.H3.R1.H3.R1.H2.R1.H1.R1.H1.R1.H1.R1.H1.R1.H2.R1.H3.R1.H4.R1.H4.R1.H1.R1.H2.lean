import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2533956 : Store4 := (node (node (node (node (node (lf 57349) (lf 1466535) (lf 1153045214564909264) (lf 3342663)) (node (lf 918828891648401540) (lf 5436399625) (lf 9298240007368015970476) (lf 16107044888)) (node (lf 17593863929864) (lf 7583965261) (lf 1728691) (lf 139652204838996)) (node (lf 10994736881380318609442) (lf 14564376788) (lf 3187075) (lf 10994736881380318609442))) (node (node (lf 4630585349) (lf 1548475) (lf 1099005867595432100) (lf 3211615)) (node (lf 936845489248256140) (lf 1695939) (lf 140203907735759) (lf 17046986878)) (node (lf 12617678988) (lf 1008921229322190992) (lf 8523833403) (lf 131956831289446)) (node (lf 11611185293) (lf 68725718605909) (lf 3326231) (lf 11611185293))) (node (node (lf 2617434119) (lf 581699) (lf 9076870068535266394310) (lf 3309935)) (node (lf 29138736029715) (lf 15906480325) (lf 62129655382064) (lf 14362001460)) (node (lf 1368227) (lf 51132995624981) (lf 1153060609606975724) (lf 1368227)) (node (lf 11745419407) (lf 69825364451415) (lf 3260711) (lf 11745419407))) (node (node (lf 13745036271621) (lf 1630279) (lf 2056427) (lf 15771762704)) (node (lf 1252013892092182534) (lf 14966989007) (lf 679987) (lf 1925187)) (node (lf 15503581351) (lf 52232641372183) (lf 1153061709118619870) (lf 15503581351)) (node (lf 16174686353) (lf 17114587355) (lf 3178813) (lf 16174686353)))) (node (node (node (lf 1204357) (lf 4228358203) (lf 1153045214564909264) (lf 3260747)) (node (lf 13892722831) (lf 5369282568) (lf 62129856897071) (lf 1335336)) (node (lf 1269907) (lf 6510223377) (lf 2007253) (lf 15772336214)) (node (lf 1433763) (lf 6376104027) (lf 3260675) (lf 1433763))) (node (node (lf 4630814725) (lf 2072765) (lf 61029808365639) (lf 3342687)) (node (lf 1543675923) (lf 1925339) (lf 131407143362735) (lf 14227767336)) (node (lf 122056126677134) (lf 6107603027) (lf 16980598971) (lf 16108052592)) (node (lf 15906218125) (lf 68725718556749) (lf 3211553) (lf 15906218125))) (node (node (lf 11208302727) (lf 1630403) (lf 9076870068535266164902) (lf 3219847)) (node (lf 46730922074117) (lf 1695823) (lf 132507057856689) (lf 1925172)) (node (lf 29140078370853) (lf 46734747664404) (lf 1139548161054703804) (lf 29140078370853)) (node (lf 1450033) (lf 12913288357382577635406) (lf 3195179) (lf 1450033))) (node (node (lf 22541666230281) (lf 5839052807) (lf 62129722466349) (lf 286744)) (node (lf 14429642899) (lf 16040714439) (lf 2007267) (lf 16107724912)) (node (lf 22542605918217) (lf 51682885550102) (lf 141304359002353) (lf 22542605918217)) (node (lf 3557187603) (lf 9371954918371161194702) (lf 3277119) (lf 3557187603)))) (node (node (node (lf 1335431) (lf 4228341787) (lf 1892579) (lf 3211601)) (node (lf 1187857) (lf 876621) (lf 69826438291503) (lf 14228414548)) (node (lf 14698111123) (lf 132506252353743) (lf 16577781975) (lf 126458870415456)) (node (lf 4094042157) (lf 8255168603) (lf 3211529) (lf 4094042157))) (node (node (lf 13221601413) (lf 174830805049390) (lf 60480052543558) (lf 3342691)) (node (lf 3422740499) (lf 6241787981) (lf 62129856946257) (lf 876584)) (node (lf 53328528744465) (lf 102157552558725185994768402) (lf 2072701) (lf 17047576702)) (node (lf 7449485359) (lf 12839492372788973043788) (lf 3178789) (lf 7449485359))) (node (node (lf 11208417415) (lf 5704884293) (lf 1925227) (lf 9664004112)) (node (lf 10182981044251920580612) (lf 6375989319) (lf 9445818464107209818288) (lf 14227767363)) (node (lf 11611185285) (lf 972894631594852500) (lf 69826438225983) (lf 11611185285)) (node (lf 62125695639569) (lf 123710025162959) (lf 3326251) (lf 62125695639569))) (node (node (lf 79790579942186610048679940) (lf 98531217821735768159698950) (lf 16175177933) (lf 548888)) (node (lf 14429642887) (lf 16040714383) (lf 2023651) (lf 17047249022)) (node (lf 22542538801160) (lf 135804250415255) (lf 17249067249) (lf 22542538801160)) (node (lf 33538661834789) (lf 53332689952801) (lf 3178821) (lf 33538661834789)))) (node (node (node (lf 873787397950718084) (lf 68723570860085) (lf 15906414757) (lf 3244381)) (node (lf 2951695233922430500872) (lf 1695949) (lf 110621361574202983892762670) (lf 1335403)) (node (lf 103364428988556) (lf 123709085556881) (lf 8523849851) (lf 138553498501216)) (node (lf 7315365933) (lf 16846119067) (lf 3162391) (lf 7315365933))) (node (node (lf 1105927) (lf 2105521) (lf 131407277777095) (lf 3162479)) (node (lf 10403094675) (lf 7315628109) (lf 62129789829200) (lf 17046683688)) (node (lf 319523) (lf 14698602707) (lf 68727664902236) (lf 319523)) (node (lf 7449600047) (lf 69825498701915) (lf 3326245) (lf 7449600047))) (node (node (lf 1122313) (lf 117111747289221) (lf 1007723) (lf 117657408552976)) (node (lf 116558232961156) (lf 6375989263) (lf 1007699) (lf 15033172035)) (node (lf 56628003282983) (lf 1098997070629994644) (lf 69826371108926) (lf 56628003282983)) (node (lf 132503030849681) (lf 15101321423) (lf 3326257) (lf 132503030849681))) (node (node (lf 11611021453) (lf 963883583311200390) (lf 132507057627309) (lf 15033171992)) (node (lf 18143619751945) (lf 7583965263) (lf 2056403) (lf 14227955796)) (node (lf 483373) (lf 9076770979996205891734) (lf 17249050849) (lf 483373)) (node (lf 32988906012708) (lf 53332622835744) (lf 3342661) (lf 32988906012708))))) (node (node (node (node (lf 155653) (lf 1368215) (lf 123709958062288) (lf 3162443)) (node (lf 1171471) (lf 5436383241) (lf 1957999) (lf 16912449560)) (node (lf 1269787) (lf 5436448785) (lf 9224480056518695862450) (lf 123159664394326)) (node (lf 1433773) (lf 15034163414) (lf 3195139) (lf 1433773))) (node (node (lf 1409392645) (lf 16980091067) (lf 1099008066618687652) (lf 3244383)) (node (lf 936845489248256136) (lf 1794255) (lf 140203907735727) (lf 426024)) (node (lf 14966546583) (lf 1080978823360118928) (lf 114248139091603012690067514) (lf 138553901154406)) (node (lf 15906218149) (lf 53332555767885) (lf 3244315) (lf 15906218149))) (node (node (lf 4764917767) (lf 680003) (lf 9076870068535266394278) (lf 3342703)) (node (lf 46730922074131) (lf 13758931085) (lf 132507192107185) (lf 15033172020)) (node (lf 1466531) (lf 51132995510293) (lf 9445872513900345131196) (lf 1466531)) (node (lf 16040452263) (lf 69825364418639) (lf 3309863) (lf 16040452263))) (node (node (lf 22541666164741) (lf 5839118407) (lf 1941613) (lf 131951059927056)) (node (lf 1252047976952643590) (lf 16040730831) (lf 67076786634802) (lf 1597547)) (node (lf 15503515783) (lf 51682885648454) (lf 1153061709118554334) (lf 15503515783)) (node (lf 1080961229026328720) (lf 14967038159) (lf 3326269) (lf 1080961229026328720)))) (node (node (node (lf 1335429) (lf 4094124083) (lf 140752589619408) (lf 3293515)) (node (lf 11745222791) (lf 5369266184) (lf 69826572574799) (lf 1335348)) (node (lf 1532059) (lf 7583965201) (lf 17114783975) (lf 131955757547606)) (node (lf 1532067) (lf 6241869907) (lf 3293443) (lf 1532067))) (node (node (lf 10000343173) (lf 16980091053) (lf 61029808365607) (lf 3162467)) (node (lf 1812111379) (lf 1053962173398220994) (lf 8855513644349823500462) (lf 14362001448)) (node (lf 14899429526) (lf 5704933395) (lf 17114816731) (lf 16912449643)) (node (lf 1433647) (lf 12839366271999406669900) (lf 3244321) (lf 1433647))) (node (node (lf 13355786375) (lf 1728707) (lf 9076870067985174806694) (lf 3309947)) (node (lf 46732801155093) (lf 5436465223) (lf 9445818464107210014928) (lf 16107044916)) (node (lf 29139809902597) (lf 50583239688212) (lf 1153060609204256956) (lf 29139809902597)) (node (lf 26941189333009) (lf 123710025195735) (lf 3244331) (lf 26941189333009))) (node (node (lf 1677860873) (lf 6912794631) (lf 13429734148749316948012) (lf 1335320)) (node (lf 1237127) (lf 13893165199) (lf 2007251) (lf 16912449603)) (node (lf 26940786663433) (lf 122610110881991) (lf 141304359002337) (lf 26940786663433)) (node (lf 11289668610479358230546) (lf 1843297) (lf 3309887) (lf 11289668610479358230546)))) (node (node (node (lf 1597575) (lf 8254906427) (lf 15235326117) (lf 3162451)) (node (lf 26940249612297) (lf 876623) (lf 69826438094895) (lf 14362632278)) (node (lf 14698373275) (lf 123709085573265) (lf 2023655) (lf 15033262176)) (node (lf 7315267629) (lf 4501428942933745877018) (lf 3178765) (lf 7315267629))) (node (node (lf 11074183301) (lf 1548465) (lf 60480052543526) (lf 3178861)) (node (lf 5570224147) (lf 7315529805) (lf 62129856946225) (lf 1925160)) (node (lf 158331889188880) (lf 14430150867) (lf 68727732019293) (lf 138554572243056)) (node (lf 4228243495) (lf 12839492374438441812044) (lf 3195173) (lf 4228243495))) (node (node (lf 13355901063) (lf 5704818693) (lf 893035) (lf 9664102416)) (node (lf 10182981059645083369476) (lf 7449731143) (lf 9445818464106941382832) (lf 14228676692)) (node (lf 94569074278532) (lf 1098997070630109332) (lf 69827176546398) (lf 94569074278532)) (node (lf 11216124826914795126800) (lf 140202833862871) (lf 3178801) (lf 11216124826914795126800))) (node (node (lf 9195012228) (lf 127008023109831) (lf 16175177901) (lf 1597464)) (node (lf 18143619768341) (lf 8781650092566125265038) (lf 2023635) (lf 117661971955796)) (node (lf 26391030841352) (lf 9076798002144061571270) (lf 17249067233) (lf 26391030841352)) (node (lf 33538661834773) (lf 53332555735073) (lf 3195205) (lf 33538661834773)))) (node (node (node (lf 1089541) (lf 68723570810925) (lf 1099008067021586628) (lf 3277149)) (node (lf 97316511015053) (lf 1679555) (lf 140203907735783) (lf 1925283)) (node (lf 10335977612) (lf 132505178579089) (lf 8389615707) (lf 139653010145376)) (node (lf 11879686309) (lf 1126021967331868826) (lf 3211543) (lf 11879686309))) (node (node (lf 1543577607) (lf 17181409456) (lf 131407277777063) (lf 3211631)) (node (lf 12013707411) (lf 14027432133) (lf 62129789829168) (lf 548916)) (node (lf 417827) (lf 14430134419) (lf 68727664902204) (lf 417827)) (node (lf 4058562945784431820814) (lf 53332690001999) (lf 3162407) (lf 4058562945784431820814))) (node (node (lf 22541666164743) (lf 13758931077) (lf 1941739) (lf 123154966773776)) (node (lf 1237015) (lf 7449731087) (lf 1007667) (lf 15033983072)) (node (lf 56627600613383) (lf 1761367) (lf 141304358887647) (lf 56627600613383)) (node (lf 11879686289) (lf 17114603743) (lf 3227955) (lf 11879686289))) (node (node (lf 13758505101) (lf 1035941177349128326) (lf 16980484301) (lf 15435874328)) (node (lf 17593863946260) (lf 5436465169) (lf 2056371) (lf 15772319828)) (node (lf 483375) (lf 9076798002144061472918) (lf 17248952545) (lf 483375)) (node (lf 32988906012692) (lf 53332488618016) (lf 3162439) (lf 32988906012692))))) (node (node (node (node (lf 9518817198302440767492) (lf 135251876954262) (lf 140752589668568) (lf 3195211)) (node (lf 9731956871) (lf 5369282628) (lf 69826572574823) (lf 17046683672)) (node (lf 155035032051730) (lf 62128917192781) (lf 2072821) (lf 126458199326806)) (node (lf 1532077) (lf 15034163412) (lf 3227907) (lf 1532077))) (node (node (lf 2483200005) (lf 1548461) (lf 1099008067021340836) (lf 3293535)) (node (lf 936845489248239752) (lf 1925327) (lf 140203773452495) (lf 548904)) (node (lf 14966546575) (lf 1728595) (lf 17114833147) (lf 139653412798566)) (node (lf 12684992653) (lf 68725987057749) (lf 3293467) (lf 12684992653))) (node (node (lf 4765048839) (lf 811075) (lf 8781695141208057757862) (lf 3252619)) (node (lf 46732801122323) (lf 15906480269) (lf 141303419347177) (lf 15435874356)) (node (lf 1859747) (lf 50583239802948) (lf 1153060609606975676) (lf 1859747)) (node (lf 16040452239) (lf 12913153249393756520526) (lf 3326247) (lf 16040452239))) (node (node (lf 1677795333) (lf 6912860231) (lf 68727060930637) (lf 138548129792016)) (node (lf 1237139) (lf 14027448463) (lf 2023669) (lf 1925315)) (node (lf 1035923583015338118) (lf 51682885648406) (lf 1153061708850118878) (lf 1035923583015338118)) (node (lf 1466419) (lf 17114587351) (lf 3162431) (lf 1466419)))) (node (node (node (lf 1597573) (lf 8254890043) (lf 1859683) (lf 3342667)) (node (lf 13892968591) (lf 647245) (lf 69826572574767) (lf 1335363)) (node (lf 1794203) (lf 62128917192721) (lf 17114783959) (lf 138552827412566)) (node (lf 1053944579064430754) (lf 8255152219) (lf 3326211) (lf 1053944579064430754))) (node (node (lf 13221568645) (lf 174826577149998) (lf 56631493189671) (lf 3228003)) (node (lf 3422724115) (lf 1679437) (lf 9372026984762365821102) (lf 15033172008)) (node (lf 14899429518) (lf 6107619411) (lf 17114816699) (lf 16913358972)) (node (lf 3288719399) (lf 12839492374438441861204) (lf 3293473) (lf 3288719399))) (node (node (lf 11208351879) (lf 1859779) (lf 16175145191) (lf 9663873040)) (node (lf 46732801122309) (lf 6376005711) (lf 9445818464107210014896) (lf 16912449588)) (node (lf 10773096719422698307588) (lf 119311307415701) (lf 2089087) (lf 10773096719422698307588)) (node (lf 62125695688745) (lf 140202833862875) (lf 3260715) (lf 62125695688745))) (node (node (lf 2751602697) (lf 56630687948871) (lf 13429788191944845393964) (lf 327704)) (node (lf 14429642887) (lf 16040845519) (lf 2007219) (lf 16913031292)) (node (lf 26940786647049) (lf 122610110881943) (lf 17249067261) (lf 26940786647049)) (node (lf 1532083) (lf 53332690051153) (lf 3326271) (lf 1532083)))) (node (node (node (lf 1335443) (lf 1126003273486450842) (lf 15906709701) (lf 3277139)) (node (lf 44533509529617) (lf 876635) (lf 110620845065368920025317422) (lf 15033720928)) (node (lf 10403094669) (lf 132505178595473) (lf 2023639) (lf 15772418144)) (node (lf 4094009381) (lf 16846151899) (lf 3178773) (lf 4094009381))) (node (node (lf 13221666949) (lf 2105533) (lf 56631426072614) (lf 3309933)) (node (lf 3025491222364862709779) (lf 6241755205) (lf 62129856716849) (lf 16107044904)) (node (lf 158336117121040) (lf 14698586323) (lf 68727731888189) (lf 139654083887216)) (node (lf 3154436111) (lf 1826911) (lf 3227941) (lf 3154436111))) (node (node (lf 13356032135) (lf 11953868503918561476612) (lf 909419) (lf 13087408144)) (node (lf 14295408787) (lf 5302181903) (lf 9445818463007429755056) (lf 14362001475)) (node (lf 1368103) (lf 9002984002601856041108) (lf 69827176546366) (lf 1368103)) (node (lf 11879702673) (lf 15101321431) (lf 3211569) (lf 11879702673))) (node (node (lf 1207006484530044932) (lf 118211393151111) (lf 139104396091597) (lf 14227767320)) (node (lf 13745439023113) (lf 1712209) (lf 2023603) (lf 123159530176596)) (node (lf 26391030824968) (lf 8191327264458147414166) (lf 141304224686305) (lf 26391030824968)) (node (lf 29140480991253) (lf 53332622934096) (lf 3227973) (lf 29140480991253)))) (node (node (node (lf 1409359877) (lf 1423171021246464044) (lf 1099008067021586596) (lf 3293533)) (node (lf 792713258540826760) (lf 1794253) (lf 132507192058063) (lf 16107462768)) (node (lf 12617728148) (lf 132506252353681) (lf 8389615675) (lf 15435915366)) (node (lf 15906250925) (lf 53332555817045) (lf 3227927) (lf 15906250925))) (node (node (lf 2617319431) (lf 1597507) (lf 128108608413863) (lf 3244399)) (node (lf 7748434236364146507923) (lf 15906513101) (lf 508967238280806448) (lf 1597492)) (node (lf 811043) (lf 14698569875) (lf 68727664771132) (lf 811043)) (node (lf 11879702695) (lf 69825498701911) (lf 3211559) (lf 11879702695))) (node (node (lf 1677795335) (lf 14295801989) (lf 1958123) (lf 126453501706256)) (node (lf 47830433718291) (lf 4058707078566841466894) (lf 811091) (lf 15436636262)) (node (lf 10846892702916925472774) (lf 52232641470535) (lf 9445881521099734106334) (lf 10846892702916925472774)) (node (lf 16174686381) (lf 140202699612375) (lf 3277107) (lf 16174686381))) (node (node (lf 13758472325) (lf 5436399685) (lf 16980484269) (lf 876568)) (node (lf 13745371906056) (lf 62128917192783) (lf 1859795) (lf 131955623329876)) (node (lf 876591) (lf 9076798001593970114710) (lf 1157564759124345056) (lf 876591)) (node (lf 29140413874196) (lf 123710025179345) (lf 3211591) (lf 29140413874196))))) (node (node (node (node (lf 1106053) (lf 1531963) (lf 140752589668560) (lf 3244363)) (node (lf 11745239183) (lf 4698177544) (lf 62129856897103) (lf 327715)) (node (lf 155037179789339) (lf 7584096337) (lf 16980549845) (lf 14362173526)) (node (lf 1925293) (lf 1794139) (lf 3252619) (lf 1925293))) (node (node (lf 4630683653) (lf 16980091053) (lf 1892455) (lf 3318163)) (node (lf 1204243) (lf 1794243) (lf 140203773452463) (lf 1597480)) (node (lf 10335993998) (lf 5839167571) (lf 16980599003) (lf 16107044971)) (node (lf 15906349229) (lf 68725987057741) (lf 3178785) (lf 15906349229))) (node (node (lf 10134560903) (lf 1614019) (lf 9076843046387410583718) (lf 3187075)) (node (lf 29138736029701) (lf 1062963875027648652) (lf 132507057856721) (lf 876596)) (node (lf 1351717) (lf 50583239802900) (lf 1153060609606910140) (lf 1351717)) (node (lf 1071953480082833550) (lf 12913288357932669026382) (lf 3162411) (lf 1071953480082833550))) (node (node (lf 2751537157) (lf 6912925767) (lf 68727060930605) (lf 139647641436176)) (node (lf 14429642899) (lf 14966972615) (lf 2056437) (lf 16107044931)) (node (lf 26940786663461) (lf 47834259308566) (lf 1148555360443678942) (lf 26940786663461)) (node (lf 3959857203) (lf 17114587343) (lf 3211583) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 4228341811) (lf 13060772241828601151522) (lf 3178833)) (node (lf 927837190414786694) (lf 745549) (lf 69826438291535) (lf 1597603)) (node (lf 12550627475) (lf 101553901350691461298487312) (lf 2089207) (lf 139652339056726)) (node (lf 3288703013) (lf 6376087635) (lf 3350935) (lf 3288703013))) (node (node (lf 11074117765) (lf 174830805049402) (lf 61029808136231) (lf 3309923)) (node (lf 5570207763) (lf 5436448837) (lf 1974385) (lf 15435874344)) (node (lf 14899396750) (lf 5839151123) (lf 16846119099) (lf 17046683755)) (node (lf 4228259887) (lf 12839492374438441861196) (lf 3326241) (lf 4228259887))) (node (node (lf 13355835527) (lf 1613893) (lf 16108036326) (lf 10939924496)) (node (lf 10182836929063844724740) (lf 7449747535) (lf 8892402629997261095088) (lf 17046683700)) (node (lf 10773132750418740527108) (lf 1098997070630109380) (lf 69827243663455) (lf 10773132750418740527108)) (node (lf 62125695672361) (lf 15101321435) (lf 3309867) (lf 62125695672361))) (node (node (lf 2751668233) (lf 56630687883271) (lf 16980517101) (lf 426008)) (node (lf 1761431) (lf 14966972559) (lf 2056439) (lf 17046683715)) (node (lf 26391030841380) (lf 119311441649815) (lf 141304358904033) (lf 26391030841380)) (node (lf 1466515) (lf 53332690051105) (lf 3350935) (lf 1466515)))) (node (node (node (lf 1597587) (lf 1548349) (lf 15637979301) (lf 3178845)) (node (lf 2951623176328392572936) (lf 12175328519692063703106) (lf 110621361578709332567638062) (lf 15436374118)) (node (lf 12684845197) (lf 132506252353741) (lf 2056315) (lf 131956428636256)) (node (lf 7315234853) (lf 14967070875) (lf 3277077) (lf 7315234853))) (node (node (lf 13221798021) (lf 17248526513) (lf 60480052314150) (lf 3342701)) (node (lf 10134659219) (lf 7315497029) (lf 62129722499121) (lf 16912449576)) (node (lf 303139) (lf 14295916691) (lf 68726792364093) (lf 139654889193596)) (node (lf 7449468967) (lf 53332690034775) (lf 3309861) (lf 7449468967))) (node (node (lf 7305658333200028598407) (lf 14295867589) (lf 876643) (lf 116557896908816)) (node (lf 14295408773) (lf 7449862223) (lf 1007715) (lf 14362894422)) (node (lf 25841275035655) (lf 1098995421161226388) (lf 69827176415294) (lf 25841275035655)) (node (lf 16174686383) (lf 140202833862863) (lf 3309873) (lf 16174686383))) (node (node (lf 9731940485) (lf 127008023044231) (lf 139104396091565) (lf 14362001432)) (node (lf 18143619768329) (lf 6510223439) (lf 2056419) (lf 126458065109076)) (node (lf 385069) (lf 9076798002144061571222) (lf 17249050865) (lf 385069)) (node (lf 33538661720085) (lf 53332622934048) (lf 3293509) (lf 33538661720085)))) (node (node (node (lf 2483101701) (lf 1423205656064114732) (lf 1062977070576468132) (lf 3342685)) (node (lf 936828446616682632) (lf 1925325) (lf 132507192058031) (lf 16912769148)) (node (lf 12617728140) (lf 1080987069898670284) (lf 8523833435) (lf 15772467302)) (node (lf 12684992677) (lf 68725987057755) (lf 3277079) (lf 12684992677))) (node (node (lf 4764803079) (lf 565315) (lf 131407143297191) (lf 3285391)) (node (lf 1220629) (lf 14027432077) (lf 62129789599792) (lf 14227767348)) (node (lf 1351843) (lf 1744981) (lf 68726725247036) (lf 1351843)) (node (lf 16040468655) (lf 69825498701903) (lf 3227943) (lf 16040468655))) (node (node (lf 2751537159) (lf 954875284410613892) (lf 1925347) (lf 9664552976)) (node (lf 47830433718279) (lf 14027448519) (lf 811059) (lf 876611)) (node (lf 10847144907794593103878) (lf 47834326425623) (lf 1153061709118619886) (lf 10847144907794593103878)) (node (lf 132503030833297) (lf 14967070935) (lf 3309875) (lf 132503030833297))) (node (node (lf 13758734477) (lf 4765294601) (lf 15906480301) (lf 1925144)) (node (lf 17593863946248) (lf 6510223437) (lf 1859763) (lf 138552693194836)) (node (lf 876603) (lf 123709622509781) (lf 3162371) (lf 876603)) (node (lf 32988905898004) (lf 141302345441489) (lf 3227975) (lf 32988905898004))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8a291c4590a45 0xeec1b1473984ce 0x14642ab473b84da 0x1cfe19383648e7b) (w 0x1d0629c84d90689 0x102a3a1c4d90aad 0xb0c04047458ae6 0x152c27385468e8f)) (q (w 0x152e06581fa8a8f 0x10923a4c26706d1 0x110a20fc41f09d2 0x1552212c4f509fe) (w 0x1ac07f474b890a 0xf641e782aa8e9b 0x1d4627083648e9f 0xd461ac84eb06a1))) (q (q (w 0xdda1acc327068d 0x13cc1bd47538a1a 0x18fc2e0437586ea 0x1b2c23786cc86f7) (w 0x1bf423786fe8b83 0x14942b685448eab 0x1d6632486048eaf 0x10123adc5250a89)) (q (w 0x1d7e1ed875d8ae6 0xd8c3b0c4d90aa5 0x1d9629285428ec7 0x3823b3c56b0eb5) (w 0x11bc2a347698b36 0x1db628386be8ed7 0xa5c2e786270c15 0xb6c3b1476f8302)))) (q (q (q (w 0x163c2e842d585aa 0xccc1a942db8302 0x1d8e294818c8ba3 0x188a3b8c50706a5) (w 0x16822cec59d0c8a 0x11d42a345a18b1e 0x1dce08480188c47 0x155a3bac50106f1)) (q (w 0x149c1cd47778a3e 0x1dee27083488ef3 0x15622e7c5cf0301 0x4441cd477d890a) (w 0xf6c097433d867a 0x1e0628c853c8eff 0xc7c15d82bd0835 0xb9c1cb83e88f07))) (q (q (w 0x7ea3c2c12f024e 0x1d6431d478789c2 0xd8a3c4c495052e 0x1b4326478b877a) (w 0x1e3e32285848f1b 0x9523c8c0050b96 0xa5c30185810be2 0x143c786068f27)) (q (w 0x118c29d478f852e 0x1e5e27d85668f2b 0x27a3ccc10d0735 0x8ac0c6479b80f6) (w 0x163c2c642238446 0x16360f685028457 0x4122c7c3390a5e 0x14e2055c3470156))))) (q (q (q (q (w 0xc1c1fa479d8a32 0x1e860a384208f3f 0x9e23d1c30707f1 0xc1c1fd42798492) (w 0xb7c23c82aa8f4b 0x11e612484d3099a 0xa223d3c52d0319 0x1eae03787a9860e)) (q (w 0x123d6c30d07f1 0xd1a2c2c5870b0a 0x8ea2c3c1fd09c2 0x4c41fd41bd837a) (w 0x1ec6085812a8f5f 0x14e23d9c463099d 0x18cc23547b5856e 0x1ede14b86030b02))) (q (q (w 0xd2a3dcc10b023d 0x1e440c047bb8196 0x1ef603782888f23 0x161a3d7c3070f5d) (w 0x172c0c045878196 0xd1c26c85388b97 0x1f0603782868f7f 0x14f2303c607052d)) (q (w 0x1e623e1c34509b2 0x7f23e2c52b07c2 0x7f23e3c0cb0ef6 0x1ac32847c98196) (w 0x10723e6c06f0f97 0x136c2ab47cf88fa 0x1f4e1d183448fa3 0x15fe2c0857f0009)))) (q (q (q (w 0xda22c0c1090255 0x11843d347d581b6 0x1f5e1d283f68f4f 0x19243ecc5e70459) (w 0xaaa3edc2970c0a 0x7b410a47dd821a 0x1f86292855e8fbf 0x10823f1c0c70201)) (q (w 0x42408e47e584ba 0x1fa603c80a08fcf 0x1fae0fd84db0a79 0x48408e80770ee5) (w 0xc241fc4773869a 0x1fbe12e83508fdb 0x7ec3f8c0bf06ad 0x1aac1de86b88fe7))) (q (q (w 0xcdc0f785028feb 0x1fe6196878a8fef 0x3543fdc1090179 0x1ffe19b81ef0ffb) (w 0x274051807b063d 0x200e086811c9003 0x14ea402c33306ed 0x1882403c4670436)) (q (w 0xf243acc2970eb2 0x202e0e0808e9013 0x4bc09582eb0fb9 0x5ca3eec2490e9e) (w 0x93c1a8480d80de 0x204618584c0901f 0x10c2409c06f01f9 0x205e1b3881589ba)))))) (q (q (q (q (q (w 0x154a40cc30b0511 0x129c0c6481b890a 0x207e1e88372903b 0x208619c83cb06e5) (w 0x1454074833b06f1 0x14541e985609047 0x884112818c904b 0x20a61ed8560904f)) (q (w 0x17ca415c24f0845 0x68409045f38c92 0x123c248876e905b 0x20c626e8434905f) (w 0x10c2419c4110885 0x14642a9483589ae 0x1af4364874e906f 0x20e6185828a8e9f))) (q (q (w 0x21c0e3483b80da 0x20fe0858214907b 0x2092402c37f1009 0x42c08e48258ae6) (w 0x210e23184229083 0x1332422c2670e15 0x12c2234847889a 0x212e24288369093)) (q (w 0x113a426c4110895 0x13dc2af484f8896 0xa2a428c50b0896 0xaf42054853849e) (w 0x8ae115800490ab 0x10442268511088d 0x21660ce842290af 0x199a42dc06d0515)))) (q (q (q (w 0xd9a42ec73503a2 0x99c21b485f84ce 0x218e043812e90c3 0x21961858485097d) (w 0x12ea433c46309a1 0x7040974869890a 0x21b6017812090d7 0x21be23185170a91)) (q (w 0x21c632681d10d01 0x272439c7a70abd 0x150a43ac049009a 0x104422048778a0a) (w 0x21ee28c855490f3 0x15942b084a30f4d 0x21fe27b842290fb 0x13bc2b248818a82))) (q (q (w 0xc43a345638ac6 0x1d1e026880a8acb 0x9ea255c45d0955 0x91c12f427b8492) (w 0x5960a0816484bf 0x1202256c45d0959 0x4fc0a9448188b6 0x11b6229846c82a7)) (q (w 0x572235c45308d5 0x4e40af415d8272 0x4ee09d81ea82bf 0x9520f5c2430661) (w 0x9041384255847e 0xcc622a849684e3 0x125224bc4550931 0x115c207449588aa))))) (q (q (q (q (w 0x53609b814c881f 0x1f3a0a7c137029d 0x14243f244998a0a 0x1f9628288808f9f) (w 0xb5223cc18708f1 0x115441742d58786 0x1dce12387729017 0x122c5c58b0009)) (q (w 0x162400245838b06 0x16262e38180800b 0x6022e3c5c90301 0x176c09d41818b9a) (w 0x17362ee813a8b93 0xa5a09dc5df0275 0x181414b45db8c06 0x177e30482968bbb))) (q (q (w 0xa5a301c60b052d 0x18540f542978c1a 0x7ae30981ea8c0b 0x103a304c62d081d) (w 0x18bc207460b8c62 0x103e315840e8c1b 0x1792291c64b0a45 0x191c2cc45e58c8e)) (q (w 0x16ee32385ba8b33 0x18e22fdc6470bf5 0x191c2c446138c8e 0x176e32385da8b13) (w 0x103a0f5c64703d5 0x19242d9440f8c8e 0x160e32485828b67 0x17722e3c6490b8d)))) (q (q (q (w 0x19142da45dd8c92 0x16fe32285be8b6b 0x17fa2fac6450be9 0x19142e445ff8c8a) (w 0x182632286088b93 0x602002c63f0009 0x18fc2ef41818c7e 0x169631385a48bbf)) (q (w 0x17da2d6c6270b59 0x189c30e45f78c4e 0x187631386248c2b 0x180a2c5c6270b15) (w 0x17bc2f646038c4e 0x16e62f785b88bdb 0x178a2e2c5ef0b89 0x17bc2d745e38bde))) (q (q (w 0x17662f785d88b5f 0x622f7c6e50031 0x92c00c42a18542 0x91e12380188497) (w 0x62312c6e30031 0x92400c423d847a 0x93612680188493 0x6214dc29b0031)) (q (w 0x1a9c00c42a7854e 0x18ae36980188c4f 0x62316c6ed0031 0x1ba400c462f8de2) (w 0x18e636b80188c63 0x6231fc6dd0031 0x1b6c00c46458ce6 0x192635e80188c8f))))))) (q (q (q (q (q (q (w 0xaaa00cc6550031 0x1a3c1554017802e 0x3600682aa8c97 0x192a009c0130555) (w 0x1a6c2f742ab8d36 0x189634c86248bdf 0x93211ec68d0479 0x4f4305424d828a)) (q (w 0x183609e860c8c17 0x1822207c13d081d 0x1a24313413d827a 0x189e348862a8c13) (w 0x18ba315c69f0c59 0x1a74318462d8d42 0x18c634986388c5f 0x191231cc6970c7d))) (q (q (w 0x1a54323463f8cd6 0x191e34586488c8b 0x1e4200cc64f0031 0x52c324c1e903ce) (w 0x111a325c1ff03f6 0xc5c265464f8a26 0x99c362465588e2 0xcbc13485848ce7)) (q (w 0x1b12347c36506d2 0x5d2353c6cb090a 0xd5a35ec1d100d2 0xca43c746d3849e) (w 0xc1c14546d78656 0x1b763bd81fa8db7 0x151c2a2819d0ec5 0x5640ad87908dc7)))) (q (q (q (w 0x1ba629285608dcb 0x1bb60ed81d50319 0xa5a378c3b90eed 0xde23b1c2fd060a) (w 0x115425d477789f2 0xce43cc477b88a6 0x167a3c7c52707be 0x11b23c8c0e3000a)) (q (w 0xd1a417c6030c6a 0xe741a248818652 0x221628686e89107 0x5ee117817b0461) (w 0x2212117c085025d 0x165a118c56d07ca 0x21bc2a94597800a 0x18b2442c4b910df))) (q (q (w 0x221e398800d0026 0x8ba444c4630971 0x115425c488b81da 0x1bc07f488d88a6) (w 0x224624284b8911f 0x114c22c853b0e55 0x22562f0821c9127 0x14e422c820d0b12)) (q (w 0x116429c48978a7e 0x226e28e853c9133 0x22760d781b10aa9 0x227e121823f0689) (w 0x22860d781b10ab1 0xa223b2c56d0ec9 0x15c411d48a384c2 0x74c2c485d2914b))))) (q (q (q (q (w 0x183e2ed860e8ba7 0x5c244cc4531131 0x14fa09bc139026e 0x17dc2eb41398322) (w 0x34e2cb80d28baf 0x4022cbc0430869 0x165a453c0630192 0xf9439b45978082)) (q (w 0x186c06183b09153 0x22ae30385df0b0a 0x7aa456c22d0aa9 0x7ae1a0838b015e) (w 0x154a1a0c4fb0a89 0x1cd2457c45908aa 0x1cda458c56d0aee 0x22c645887330ae2))) (q (q (w 0xd5a459c49b0ac5 0xb3c2a948b58666 0xa2245bc3bf07f2 0x2a406948b985ee) (w 0x22ee01b824681a7 0xa2a45ec06f0201 0x58410248bf8612 0x230e01281709183)) (q (w 0x22d209cc1930271 0x4fc45d48c5849e 0x231e07782049177 0x155a464c63d0929) (w 0x78439a48cb877e 0x14842aa48cd8cce 0x22418a80a0919f 0xabc159874091a3)))) (q (q (q (w 0x21f40ee823a91a7 0x6643db48d58ae2 0x2366321849491af 0x110a46dc51b0a79) (w 0x18c246ec49f02c2 0x1c2400b800d0026 0x2386199837c91bf 0x21ca471c3290689)) (q (w 0x21ce2b881dd03ae 0x154a472c1e10475 0x9841ba48e78906 0x23ae03b80a091d3) (w 0x22ea2a1c5290a85 0xee430148ed8026 0xee430348ef877e 0xca444148f1877e))) (q (q (w 0x1cc400b88869107 0x23ce1f28700910f 0x23d60ee81d70319 0xdf247bc5fd04e1) (w 0xdca47cc0db04c2 0xcec12548fb87c6 0x76404380a091fb 0x22fe03588be91ff)) (q (w 0xbdc14282d107f1 0x240e1f285669203 0x10c2482c5f70c69 0x1fb2483c2cf0596) (w 0x15d42a047ed8262 0x142c24d88729213 0x2126024884890e7 0xd3a485c50906a9)))))) (q (q (q (q (q (w 0x10fc0b2490d882a 0x1f82487c0550386 0x21c09349118ada 0x245618684c09227) (w 0x210a48bc3a50d6d 0xb9c13d4919849e 0x10c248dc37906ee 0x108248ec48704ca)) (q (w 0x1ce248fc4e509e2 0x104420e48319062 0x39407586089243 0x249619983789247) (w 0x12ea493c2290ead 0x32c1a349298392 0x37406f822a9257 0x24b630382970d1e))) (q (q (w 0x98c16ac2d505b9 0x93c1a742dd8916 0x24c60358838925f 0x249240cc06b1031) (w 0x48c08d493381e2 0xe241c78346926b 0x90c0658348926f 0xd41a94939847e)) (q (w 0xe9444f493b869e 0x24f61148544913f 0xd4a49fc4a30ac5 0xc7420349418a12) (w 0x142c24d855c9287 0x251e17a8402928b 0x2526121824106cd 0x252e23785050a81)))) (q (q (q (w 0x12844a6c3d70ac5 0x2546172812e929f 0x254e11f8241050d 0x54a4aac51106f1) (w 0x8a42a341a38346 0x25662bd840692af 0x254a4adc5051279 0xf6c2b1495d80de)) (q (w 0x12841f3856292bf 0x258628385488943 0xde22dac5b50299 0x10c24b1c37705ce) (w 0x14c1bb49658906 0x3b41be496786e6 0x25ae028837892d3 0x25b6121824106c5))) (q (q (w 0x19c23d6c1310f59 0x13e44b3495d92ba 0x21542a3496f89de 0x25c6242887a90ab) (w 0xd4a4b9c3db080d 0x11bc2a14975866e 0x25de0d484808a87 0x158a493c507124d)) (q (w 0x9224bcc2e105c6 0x53c0ba497b92ce 0x25fe0d3848092fb 0x121412282410861) (w 0x260e2b885609303 0x261619c83df06ed 0x106a4c3c33906ed 0x13f44c4c4210346))))) (q (q (q (q (w 0xbd4203498b89d6 0x263e2ba876a931b 0x15024c8c5150409 0x1414292846f0ad2) (w 0x26560db83309327 0xd3a4cbc50f0acd 0x6840a949998a0e 0x267628782049337)) (q (w 0x10c40aa84830f2e 0x5c3134797886a 0x267e37d8013001a 0xdd41bb827711f9) (w 0x6fc25648fd8a22 0x268e28584409343 0x269615c8389052d 0x54a2c6c5130b19))) (q (q (w 0x6dc0ae49a7806e 0xa124d4c431086a 0x11941808539056a 0xa2407b83f89357) (w 0x8a42bb8546935b 0x314066822a935f 0x1f0e1d287c29363 0x3400980170c7d)) (q (w 0x8ac4d249b38cfe 0x14f40fd853b004a 0x19240fd49b583f2 0x26de10d853c8c93) (w 0x23c13982ef06f9 0x26ee23f84229373 0x26f60e282f10955 0x107a09bc06f026d)))) (q (q (q (w 0x58441949bf849e 0x2706077837c9067 0x4023b0c76106c9 0x72411d49c380d2) (w 0x126c28587e0938b 0x272610b8548938f 0x4bc0e282f10959 0x273615b82849397)) (q (w 0x158a4e7c5df0c09 0xdf24e8c483076a 0x154a4e9c56709f2 0x15824eac519077a) (w 0x9f41fa49d78a16 0x19a409b868693b3 0x19a62ba894a826f 0x102a343c4f906ad))) (q (q (w 0x3ac09749db85c2 0x20ce289883293bb 0x24424efc1ed107d 0xe943f549e18a1e) (w 0x278e2fa88f08fd7 0xd4a4f2c03704bd 0x279e199850706fe 0x1e8a4f4c2290c45)) (q (w 0x91430649eb876a 0x4f6122813c8c1b 0x103a305c2450c15 0xb144bb4245848a) (w 0x24e649c8670881f 0x27a22b4c569138d 0x78445249778aee 0x150e2828542914b)))))))) (q (q (q (q (q (q (q (w 0x2692499c5151265 0x114c41749a588a6 0x26e628889b8905f 0x112216ec3c305b9) (w 0x234a222c44509e2 0xbe416e44498752 0xe741d1829685bb 0x234e00b88ec89e3)) (q (w 0x5c23c6c06f0f19 0x250a476c15b00b6 0xb042a349438ade 0x271e17a82888583) (w 0x27a619780dd06cd 0xe0420249ed84ce 0x27c628786e893df 0x1b4a4f9c2670861))) (q (q (w 0x1b4e1b18285064a 0x275e292856d13ad 0x5724fac4dd068d 0x3741b249f7807a) (w 0x177431083c693f3 0xea43da834493f7 0x15fc2ca80ce93fb 0x63c0a740cf826e)) (q (w 0x112c22e881c93ff 0x5c00c481d8a16 0x28063308013001a 0xfd24edc9db0809) (w 0xf4c1be4a03874a 0xc5c2034a058a1a 0x6b40db84be940f 0x282e1bf89989413)))) (q (q (q (w 0x12e425f8193105d 0x283e1c78604941b 0x146028805506e9 0x284628f83c10aa5) (w 0x4dc1e083c30edd 0x28560f3854a9427 0x285e18c83130019 0xd5a50cc56b13e1)) (q (w 0xfda50dc4e909fa 0x202a50ec3f90562 0x4dc325480b826e 0x1b9609b86e48c97) (w 0x122bfc1370afd 0x4dc2c14005826e 0x1b5e09b86d68b07 0x1612115c1370455))) (q (q (w 0x4dc2c54585826e 0x173e09b85ce8b17 0x172a16dc13705b5 0x4dc2c445cb826e) (w 0x171e09b85c68b13 0x1a3a0c0c1370301 0x4dc44b468f826e 0x1e4609b8790912f)) (q (w 0x174a3b7c1370edd 0x4dc45545d3826e 0x34e09b80d29157 0x1922496c1371259) (w 0x4dc4da4649826e 0x4de09b89b0936b 0x18224d8c2f70edd 0x177c30d4a1f81aa))))) (q (q (q (q (w 0x186e13584348bbf 0x28860a6858b0b6d 0x5762e585bf02b9 0x1912511c307097d) (w 0x1c5400b800d0026 0x289e1158296944b 0x28a617b82630509 0xdda494c4631251)) (q (w 0x28ae19d851501d2 0x6a60d481a70241 0x28b62ed86170755 0x7e40fd80251441) (w 0x69c0ce823a9443 0x154c16684b8833b 0x4dc30541a78916 0x1da2517c26704d2))) (q (q (w 0x2a406747698b06 0xeec1db86069463 0x28d60d884949467 0x85251bc251144d) (w 0x21da10ac4f709fe 0x107243bc45b08c2 0x112a4f2c41b13ca 0x8643b74a3982aa)) (q (w 0x28f602582789477 0x181a51fc44d0885 0x9dc4b44a41827a 0x290e13c844a92d3) (w 0x20aa522c06d02e9 0x5d4145882b828e 0xc24523c45f08b6 0x32c3644a4980da)))) (q (q (q (w 0x56c36b83491366 0x291c17d830302e6 0x93c12f806d0036 0x280435986e108a2) (w 0x1bec14f82a9054a 0x108c0a38a4485f7 0x117c22d82fb0607 0xaa41528a010d66)) (q (w 0x72418142fb853e 0x784500845f08b6 0xc0e14f82a9054a 0xdfc49988230bdd) (w 0xa1c130826711be 0x1b415482a5053e 0x93c524825d0e2a 0x1acc0e482fb0606))) (q (q (w 0xaa415281e11402 0x32c07e42fb853e 0x26cc2f7c0db0607 0x1b40b98155040a) (w 0x1bec15482a5053e 0x139427685090d92 0x7240f08a0105f6 0x1acc15482a5053e)) (q (w 0x21de114887685f7 0x101a500c45d12bd 0x12fc2a982f5076a 0x29262428a22948b) (w 0x117c22d844f0839 0x143c2af4a4b8a12 0x1ca2526c45d08c2 0x29163968519148a)))))) (q (q (q (q (q (w 0x21dc5228a491449 0x7245268731090a 0x1ca415482a5053e 0x1dba17dc23905f6) (w 0x8642e74a4588ce 0x240e28689029493 0xa12527c45d08c2 0x14542814a5184ce)) (q (w 0x294e22f84610666 0x1aca52ac50b0abd 0x51c4df4a57901a 0x29660348172937f) (w 0x295a52dc06f10a5 0x1c7a52bc1c902aa 0x1bc5234a5d889a 0x81413087d494bf))) (q (q (w 0x2986289844b0fab 0x81436485ef0df5 0x93c21184ed0a12 0x1bc0ba8287028e) (w 0x112c130845b0392 0x1c7c289845f14ae 0x26cc359845d05f6 0xaa614f82a50552)) (q (w 0x1bc0ba882b050d 0xbee359845f08b6 0x17be20e89a70835 0x138a415c32f09c5) (w 0x142c4884a57827a 0x298e027812e9223 0xd601a80b90491 0x24ea505c3331415)))) (q (q (q (w 0xdd2532c5070666 0x8ac3004a6781de 0x20c6133883094d3 0x29ae28d83a10a71) (w 0x5d2536c50f1051 0x3143b44a6f80de 0x25ae02a896a94e3 0x1dba539c2db0c85)) (q (w 0x146429d4a758912 0x99c4d6836894ef 0x99c3de4a79860e 0x170e2c585c294f7) (w 0x13744f94a7d9352 0x8243b74a7f8e72 0xc1c1de83f49503 0x2a1628d876e9507))) (q (q (w 0x2932543c04f04f5 0x11744234a4d8ae2 0x211e154845b0e52 0x18cc523819308d5) (w 0xad437d85db0a12 0x1e0429d839f074a 0x1cb428c823b042e 0x1ef4145826510ee)) (q (w 0x114438a86b300de 0xbd452687310dc2 0x116c394845d09a2 0x108a523c71f0552) (w 0xcc0a94a89828e 0xccc21183551517 0x116c0c3850906fe 0x85c0fd4a8d88be))))) (q (q (q (q (w 0x3f43c881e90476 0x2a3437d80cb04a6 0x9ac133824f0e12 0x1ac36482890516) (w 0x1c7c523831d0cc2 0x117426882f5108e 0x1ca415486e108b6 0xe7c1fa48478cfe)) (q (w 0x228e03788a2948f 0xcc546c2350241 0x61c20f815300ee 0x1acc037828b049e) (w 0xbd414f82a50642 0x116c22e82a9099e 0x1b9214fc7290af6 0x6c06082190436))) (q (q (w 0x54c0b881fd03f2 0x1b842288187028e 0x289a0c3c6c90d66 0x142452942a58182) (w 0x1bec1d2892a8643 0xc860f284e10642 0x94c495c6d7068d 0x1bec1d280cb04a2)) (q (w 0xc840c384230a12 0x99c132824f0e12 0x11443de828b04d6 0x1bc370845f08b6) (w 0x154a0c3c6c90d66 0x14641f6839f1016 0x23bc24885528643 0x11ac31986350b12)))) (q (q (q (w 0x86410d83210a72 0xc8628c86e108a2 0x22d44a080390ee5 0x1c2428483330456) (w 0xa5c37d80a9017e 0x1f8c07f8101125a 0xfb41f9839f074a 0xc2433083210f02)) (q (w 0x8d40c382ff05ee 0x1bc37084510d36 0x15dc39686c90d66 0x15ec38a8a4d0e62) (w 0x79c0fc41878e52 0xa7c0c38a5c8643 0x123c2a941878e52 0x61c423429f877e))) (q (q (w 0x9c06941878cfe 0x8ac2fc82548cc3 0xf541bf84028d37 0x1dce1e08a268e53) (w 0x211e19683c106c5 0x1e02526c5890c65 0x183c1874a53945a 0x7bc07287fc8c1f)) (q (w 0xad41fd47fd866e 0x21da52ec2ff0516 0x285436448778af2 0x11441d08a8f8ede) (w 0x142452f4a918dc2 0x19fc548853c94bf 0x61c245848d0a32 0xe4c06181049527))))))) (q (q (q (q (q (q (w 0x1dbc2d28329068e 0x2a4c10485370b9e 0x119c2328a5f0df6 0x1cf437084510982) (w 0x14642a9848b091a 0x29ba54ac1870cfe 0x11441d0876f032a 0x4d254bc2b10dc2)) (q (w 0x2a662e785ad8b5a 0x1bc4088175032a 0x2a54258853b0412 0x114439e8553091a) (w 0x1c5443b872d0a32 0x2a5633f86b3030e 0x24dc3b782191429 0x122c37d86c90196))) (q (q (w 0x297c2338465091a 0x1b8422884c1097e 0x296254dc1870cfe 0x21ec54881350366) (w 0x269423384b10b5e 0x146437087810a76 0x21dc3968449059a 0x29660c3867f0e2a)) (q (w 0x9c07c80cb12f9 0x162447189370b62 0x238e37084510ede 0x18c02d80f91255) (w 0x14dc47181b302e6 0x154410484bb08ce 0x61c33f86e108a2 0x138c19383c48aa3)))) (q (q (q (w 0x1774105860d0c42 0x14e41c48a970c06 0x154443d848d0962 0x1b84228844914b2) (w 0x1cb454d82cd0a32 0x19fc0c3871510ee 0x1126289844a8417 0x20340aa82fb04c2)) (q (w 0x2a5410586fb0a12 0x1acc22f845d0e3e 0x154452c420b8cfe 0xb3438a88770e5a) (w 0x292c0a38a6e85f7 0x25c423282fb0df6 0x1214434881b097e 0x1464257820b084e))) (q (q (w 0x61c38a88770e5a 0x2a02105c67f0d66 0x14e429d83a10752 0x1cf42a9848b0966) (w 0xbee28c86e108a2 0x26942a8c5af0269 0x146437087810a76 0x82454c48e385f6)) (q (w 0x154414b492b88a2 0x21ec25985390712 0x1b8422888e31256 0x73c17d81d10a32) (w 0x1c5443b872d039a 0xb443de4551830e 0x11941d4853892fb 0xbec4be85511497))))) (q (q (q (q (w 0x1c5443b872d0a32 0x61c0e781cd0cfe 0x5c40aa84488aa3 0x9841278423028e) (w 0x142403787bd0516 0x117438f85510df6 0x112633f845f08b6 0x21dc396892b11c5)) (q (w 0x73c0e681d10e2a 0x1f24364445f830e 0x10c421b84df02ce 0x25c4242845f05a2) (w 0x21dc39685191036 0x59e0c3867f0e2a 0x1e0422fc3891459 0x1f622a8c6e108a2))) (q (q (w 0x1f66104871f8b8e 0x59c4be84510aa2 0x206c4b884b908ca 0x1cb428c8449090a) (w 0x73433f871510ee 0x61c359820b039e 0x21ec495853a82cf 0x73c0b384b5096e)) (q (w 0x146410581d1039a 0x61c38a88770e5a 0x2a4c2a941678d66 0x82e43b872d0a32) (w 0xca42d280ab0725 0x14dc104876f0b9e 0x1b8422884670416 0x154c245848d0e7a)))) (q (q (q (w 0x61c43b872d0a32 0x13041048a968157 0x61c33f85390a76 0x82c23280aa8417) (w 0x1cf42a9848d0916 0x61c43b872d0a32 0x1e041c48a8e8157 0x21dc39686e108a2)) (q (w 0x32c10e420b8e2a 0x1dbc2c489370bc2 0x1b2210ec6e108a2 0x154610e84498432) (w 0x12fc233848d0416 0x61c43b872d0982 0x82e38a80ab0cfe 0x2a44471c1b31019))) (q (q (w 0x12c443d84670f02 0x61c38a88770e5a 0x238c10e492b8cfe 0x12c443d892b0412) (w 0x1c5443b872d08ce 0x2a5a495c67f030e 0x14ec25d848d0892 0x1464105892b0a72)) (q (w 0x19fc0c388770e5a 0x12fa105c7150156 0x82a495c2cd0916 0x1464055892b1496) (w 0x61c38a88770e5a 0x19fc2588a5e8157 0x7dc069420b830e 0x4040ba8041004a)))))) (q (q (q (q (q (w 0x14ec406806f01fe 0x146437085530416 0x19fc35988770e5a 0x114422f40d38df6) (w 0x114438f445f8dc2 0x117c3c0820911c6 0x119c232820b10f6 0x24ac37d88770e5a)) (q (w 0x1c540b380ab01a6 0x117e0c386b30cfe 0x13041c482b11459 0x34c495845f0a72) (w 0x146437084510156 0x61c38a88770e5a 0x1e02055c1670d66 0x82410e40d39522))) (q (q (w 0x119443d897d01a6 0x73417d84b3096e 0x19fc43b872d039e 0xea42a840d3830e) (w 0x34c0d385390a76 0x21dc396851905f6 0x61c0e781cd0cfe 0xd743de40d38e2a)) (q (w 0xf1453d860d09c6 0x17743b78621041e 0x11443c083890c06 0x12dc0e781cd0dc2) (w 0x12cc2a9887b08ca 0x21dc39685190156 0x61c359867f0e2a 0x73c0e684510fb2)))) (q (q (q (w 0x1cb405584b310f6 0x1acc0c3871510ee 0x12cc25b855312fa 0x1c5443b872d0a32) (w 0x1acc055867f030e 0x14643ec853a82cf 0x87622888770e5a 0x1cf217dc06f0515)) (q (w 0x1cb40e781cd043a 0x876359818710ee 0x117e37084511459 0x117c15a82b105f5) (w 0x69c29c821d0712 0x146405580d302ce 0x19fc35988770e5a 0x1522055c715030e))) (q (q (w 0x116c23082290a0a 0x59e0d9817281a7 0x1cb210ec2290a91 0xaa411d40d381a6) (w 0xfac2a685310afa 0x1e04154c217095e 0x82a22dc187074a 0x14640c385530966)) (q (w 0x61c1058a2288bf 0xdf2105c45b0df6 0x154628a80ef1146 0x1c24199820b096e) (w 0x1bec22f83b5077a 0x82e0c3867f08b6 0x61c10582a90a75 0x1acc05580d30a32))))) (q (q (q (q (w 0x1cc42b98a008157 0x158a105c7150156 0xe2429c42a98ae6 0x3cc1ac445b8a36) (w 0x240c38443598e7e 0x11841d287d706b2 0xc1c52f435988ba 0x82c06983590df6)) (q (w 0x61c35980ab0e62 0x37c115445f8cfe 0x293c384471581ba 0x117423089968e13) (w 0x1cc422f845d876a 0x82429d445f8156 0x2fc1c1835288c3 0xfac29b81fb0a12))) (q (q (w 0xb4c51d472d8416 0x1b8422884b90a76 0x1d4426c83250e5a 0x73c0e6836506d2) (w 0x1cc41ac86fb06b6 0xfd41d3839f0156 0x1acc22f80d30cfe 0x5c21acc20b030e)) (q (w 0x1614243815f0296 0x171c2e5876f0b7a 0x192c29b82190972 0x37406f80f701e6) (w 0xfd41cf83a706b2 0x73c0e686e108a2 0x19fc22f80d30d92 0xd660c3820b0d66)))) (q (q (q (w 0xfcc29c851d1509 0xd6418282fd096e 0x73410586e108a2 0x1acc22f80d3039e) (w 0x112429d4305830e 0xbf425b876f0a3a 0xfdc1fc8a1d073e 0x82c3708451060a)) (q (w 0x117c06981cf039a 0x14ea069c1870d66 0x1dbc0c3c51d0432 0x1cc406987088417) (w 0x117439840d38156 0x172a055c0ab01a6 0x6443b740d3891a 0x12fc0c984b885fb))) (q (q (w 0xd661d1876e860b 0xfea224c2690b09 0xac425c44518746 0xa1222ec4650a72) (w 0x201222fc2cd05a2 0x4ba33fc51501de 0xc9c4fe46b38e8e 0x1b861858a088d93)) (q (w 0x255a37dc5210e95 0x35c3f747098af2 0x1cc60aa84368e5b 0x10ca3a5c0310241) (w 0x121440d87d789ae 0x16242f0821e8fdf 0x228e272844a90ef 0x10ca471c2290475))))))))) (q (q (q (q (q (q (q (q (w 0x14f2481c1b30372 0x664260492b874a 0x2806066858492fb 0x28ee02d80df01f9) (w 0x12fa525c04502e5 0x28c2527c2d7059a 0x1cfc1b18a318086 0x286252cc671064e)) (q (w 0xa40ba4a1987b6 0x29ee168836694bf 0xd9a540c1950b9d 0x2a1638a822b04de) (w 0x11640bf85cd09c5 0x2a3e1c684e28b9b 0x250a548c2d3106d 0x16c525494387b6))) (q (q (w 0x292e38a822b06ce 0x236a2e6c4570b99 0x22840b34a938742 0x5d40d6815e952b) (w 0x1c542784a9782e2 0xd1c1f783bb01f6 0x1140b84a9b864e 0x37c02d8367153b)) (q (w 0x2a8624b84b8953f 0x138c0a781790275 0x16f42db838d152e 0x182c0378263125a) (w 0x37438a85830b16 0xad41b1824101be 0x152428b85528277 0x142e6813a9547)))) (q (q (q (w 0xd8c12080df01ba 0x173628e853a8277 0x53c0b9817702bd 0x4ea552ca9713fe) (w 0x2a5a09dc36304ce 0x99c5524aa78b8a 0x160c2c585bd0b6e 0x1c9a554c0c901ea)) (q (w 0x27fc54f4aab8972 0x292e2dc8a4b0456 0x2a92291c52309c5 0x160c2c585bd0b6e) (w 0x2ab62018712953f 0x27fe0b889ff02e5 0x13040e68139112d 0x2abe4528726912f))) (q (q (w 0x2ac61b3827f01f9 0x2a6c1f780210201 0x2a6e1938349068e 0xd22559c10b024d) (w 0x7fa558c3271562 0x28643674ab58a6e 0x26255bc6cd0d86 0x173c0e58173036a)) (q (w 0xa541c684e303ce 0x5241d78075026a 0x99c13e860d152e 0x162c09d827f0202) (w 0x16f42d487150c3e 0x3742bf85930b06 0x1cfc06f83630482 0xc9c1a38349056a))))) (q (q (q (q (w 0x20dc3af872e80eb 0x24b41c084550e26 0xad403a83a104c6 0xd6c19f83470692) (w 0x1d619383630482 0x118c55288690b81 0x1c24114823b0392 0x1b0c3668ab70af2)) (q (w 0x8240dc822c8133 0x26720dac8370e7a 0x143c2c9c82909f6 0x10bc41b86cf0ae6) (w 0x2644ff8aa502aa 0x1d406580f50d86 0x160c2c585bd0b6e 0x1cfc06f80dd01b6))) (q (q (w 0x1d619383630482 0x1dba04cc42f152d 0x90441b88af05a6 0x32412983488c3f) (w 0x1d61938075156f 0xbd41668aad052d 0xd8438a87bd0702 0x2ac411f83b506b6)) (q (w 0xd2415a8937067e 0x2ab603a8327068e 0x235646a822510f9 0x1b0c1da833f13dd) (w 0x146436482969573 0x1ef2364c3c10786 0x27ba55dc2d1059a 0x15cc55c4abd8af2)))) (q (q (q (w 0x1b0c1ad83c10d9e 0x1aec55d82969573 0xa341e34abb8d8e 0x1b243148ab91576) (w 0x1b0c5258abd0d9a 0x32c06186bb0d8e 0xc9c1ad833f155a 0x2ada03ac075076a)) (q (w 0x2a5a03ac075064e 0x171c16b85bd0862 0x5c40ba81ad0ede 0xd2409d873e8d93) (w 0x26209dc327068e 0x90414b8a0d0b8a 0xb4c442409982e2 0x1b3c2bb86cb0132))) (q (q (w 0x72411487570476 0xa41f981750a0a 0x1b3409d8063114e 0xd241ce83a3074a) (w 0x37c1938363068e 0x374554873f0d8e 0xd8c120873f01be 0x2abc3974099864e)) (q (w 0x22bc32f84b90452 0x4ee22984550e56 0x90438a8263052d 0x6440d68876910b) (w 0x7fc0b8817503ce 0x4ec44280290f92 0x9fc08083f30262 0xd241ce83a3074a)))))) (q (q (q (q (q (w 0xd8c04c80cb068e 0x27c204cc3270e7e 0x2294329413b8ada 0xfec36582170262) (w 0x4ec36688970a7e 0x13c41a282af056e 0x3240618a4b052e 0x1aec36386cf1536)) (q (w 0xef41dd83b5064e 0x225e03a8099076e 0xe94395813b0e5d 0x24e406583471536) (w 0x2641da83bd112e 0xc8a03ac32700ea 0x102c4ed885508de 0x1c2411480910af2))) (q (q (w 0x16a409a86b70702 0xcfc44285830742 0xad435886a506b6 0x26635680df01ba) (w 0x13bc37181bd0409 0x14142bc85450476 0x6e430f41bd8156 0x262191c8370e7a)) (q (w 0xd8c13f810104a6 0x32c1a383490e7e 0x26603a83270d46 0x144c304804d0409) (w 0x137c4d486af0212 0x6c01487c903ca 0x36c35285c50e2a 0x15cc4f7461f81be)))) (q (q (q (w 0x187c14b83c30d72 0x36c1b0812b025e 0x2641da89371562 0x1a941ad833f0d5a) (w 0xd1c1a482b50d62 0xc9c03a86a30196 0xb4c0dc87da8133 0x1d5c35c85530fa2)) (q (w 0x7fc26d81e7042e 0x221428280290f92 0xe9439f83630d6e 0xad404c8a9b073a) (w 0x1ac406583470692 0xc9c03a86a30d4a 0x16c42df8aa480eb 0x2a9204cc5db0c0e))) (q (q (w 0x91430585b10b8a 0x138c1c680988b63 0x26654f80b10b62 0x16c61298263144d) (w 0x187e13681590edd 0x2623edc20d09c5 0x1ce4129826304fe 0x26602182b5064e)) (q (w 0x26242ac02114bd 0xd8c39f80750ce2 0xd1c1a4867d064e 0x111a04cc075064e) (w 0x74461488582c6 0x740128174912f 0x116422b84e2914f 0x27c62de8a969187))))) (q (q (q (q (w 0x292e16582d30971 0x297e1b180430ed1 0x2a6e2c585b713fd 0x19c439f832714bd) (w 0x114c3ce872a94bf 0xd8c0138a30953f 0x19c4193873f068a 0x29c2518c09900ea)) (q (w 0x6440ff4a71819a 0x147c14b4aa58292 0x15642ab82d31553 0x2abe0c98174955b) (w 0x19ba558c6710ed1 0x14141a04ab780ea 0x19ac2bc8341837a 0x1cfc06d80750452))) (q (q (w 0x9fc1338a969573 0x3140668a5e9577 0x1d455c8678957f 0xe8410c83229573) (w 0xd8c0f481fb0d06 0xc9c1a38349056a 0x115441b872a8647 0x10bc41b821e9583)) (q (w 0x16242df85e1152e 0x79c0d68aa50b96 0x7f40ff817102ea 0xd8c021814b0042) (w 0x2b0e19383490e7e 0x7a40fe81490645 0x29c45608ac314be 0xc9c1b180430ce2)))) (q (q (q (w 0x21402b43238e7e 0x2ae41918ab680af 0x1cec54b432380ea 0x166c2cf85dd06f6) (w 0x187c2df8a9686f7 0x38230fc1710b96 0xd1444183a306f6 0x296400e8027004a)) (q (w 0xd8c02188af0ce2 0x26439f80a9064e 0x155a012c32300ea 0x87a1bdc5210412) (w 0xe9445784f10bc6 0x7a40fd826306f6 0x19c40a5814914be 0x1cee193834706c6))) (q (q (w 0x7f40f48ac314bd 0x19c453888af0e76 0x1cfc19383630086 0x961918075004a) (w 0x1a7411187670e2d 0x14143f2846f0e6a 0x12f2191c0ab049e 0x12f60e68173036e)) (q (w 0x113424d84111345 0xc5c009808e8e77 0x101c0978311063a 0xc8c341408f8156) (w 0x172c0d584bd1162 0xe84271846d03ce 0x16c413e860d071a 0x162c13f863704ce))))))) (q (q (q (q (q (q (w 0x52c0a4822b0b0a 0xad43388327028e 0x160c2de8aba84fb 0xc9c1b180430692) (w 0xe8410f427f8e7e 0x6b42c4861f0bc2 0x840b88175154a 0x7f40ff81e704fe)) (q (w 0xd2415a867104fa 0xc9c1b18043068e 0x98c2ed427d8e7e 0x9fe15a83af0c2e) (w 0xc8e13182671481 0xad413f853509c6 0x14143ab868484ff 0xc9c13f83a10d06))) (q (q (w 0x148a1c6c2170ce2 0xebe13183230c06 0x7ea291c60d09c5 0xd2413e81e9071a) (w 0x19f41938363068e 0x9f601280750132 0x172a1c6c50f0fc1 0x181a2f0c1cf039a)) (q (w 0xc823b3c3a90742 0x1d455f43218432 0x2a4558427d84fa 0xa5c2e2815e8fc3) (w 0x2ada2e2c26304ce 0xadc29f427d84fa 0x297e2b989728fcb 0x7ea4ecc9d90689)))) (q (q (q (w 0x16c40f483af0fb6 0x4dc1a483270646 0xc9c1ce83a309e2 0x19c433e89d904c6) (w 0xc9c39f83630086 0xc8c1d289d88647 0x9403a832706c6 0x264c365432384fa)) (q (w 0x7436d86cf0d9a 0x2641a1807514b2 0x9413e83a50646 0x941918a30804b) (w 0x2660268164804b 0x9f612882690b61 0x482191c03f1539 0xec0b8407f80fe))) (q (q (w 0xc8e19183670082 0x1a041d7c46f135d 0x266a39fc0750d06 0x266e2118993805e) (w 0x1c6a4ecc6e50865 0x8ea518c56d0af2 0x120c11487651252 0x1a14282856d0ac6)) (q (w 0x9403a8683076a 0x263425c473f8e7e 0x27264e481fa9253 0xd6c19f8abd0cf1) (w 0x941de83b500ea 0x1cfe03a86830e7e 0x19f42d8876906cd 0x16c6338832703d2))))) (q (q (q (q (w 0x5641e3880b086d 0x17743b7813d0c42 0x5a414443c78c0e 0x6ea52cc60b086e) (w 0x5ec144816d02d2 0xf0c52c85ed05b6 0xf1c16682d905ae 0x86429a827f09c6)) (q (w 0x230c0fe81fb0292 0xd1c1d483a50b62 0xc9c3388349126e 0x7340e5830e82d3) (w 0x18440ab828902e6 0x17743b7826900be 0x6ee298889282f7 0xb341b3803b0511))) (q (q (w 0x5ec187c2d105b3 0x19c40f381f10376 0x5ea0ddc3230292 0x7ec10c827f05b2) (w 0xc8c0a481bb1186 0xd1c1d483a502d2 0xc9c3388349126e 0x19f430f86c882d3)) (q (w 0x137c0f3821b035a 0x7f40ff817102ea 0x5a4000814b0042 0xd1c1a489370752) (w 0xd9a0b4c3270ce2 0x160c2de87691576 0x33419381f50646 0x29ea0bdc671018a)))) (q (q (q (w 0xc8c2c287670ed2 0x19c406280cd064e 0x7cc0bd83451126 0x5a4193853103ea) (w 0x28bc1c884e282f7 0x19c43b4836704fa 0xc9c46180c5019a 0x104424d8a3e8377)) (q (w 0x143c2b0427d8a16 0x5a40bd81ba84ff 0x19c418789fa8377 0x2a4c3f283271186) (w 0x6ec19181f70f02 0x5a4193817b0686 0xb6603a80250e7e 0x17c31a87a908d5))) (q (q (w 0x14fc15b860304d2 0x7dc16c83bb076e 0xd0c0dd83230292 0x5ec46181690ce2) (w 0xc9c03a80250e7e 0xb4407083668377 0x4dc00282970b3e 0x3140668671064e)) (q (w 0x9a402f828681c3 0xe241d480e1026f 0x5ec46181bb068a 0x1cfc012807502d2) (w 0x12142914025864e 0x9455b40e18a9e 0x5a609d86ce804b 0x54a0bdc44d0835)))))) (q (q (q (q (q (w 0x118c54441bb88fa 0x5ee208817a85b3 0x1b142e086cb0a0a 0x636055818c861f) (w 0x209a111c0ab0445 0x2ac3ee43278156 0x36055800c8723 0x1bb21e3c0ab0dc5)) (q (w 0x2ac00945238156 0x5e05580168027 0x285a29fc0ab11e9 0x2ac469454f8156) (w 0x13040d884968157 0x275c362459f8972 0x19c406745b18d9e 0x170644c872a819f))) (q (q (w 0x12e424b81cd0981 0x187e06d885e8c23 0x21ea364c00d0c8d 0x2252371c1b70366) (w 0x5a436646ed8b12 0x5c009863882d3 0x1d4336473f801a 0x4c3644025804a)) (q (w 0x143c43e4075802e 0x3400b86088d93 0x1f762cb89a88ed3 0x1f9629e84db03f1) (w 0x209e34080cb0d95 0x63243ec0870139 0x48408e80790216 0x128c26848958446)))) (q (q (q (w 0x23d60cf854691a7 0x1da24d4c51b0725 0x122425f47698026 0x285e00d822a93af) (w 0x1912517c253146d 0x8aa51bc0e501d6 0x155251fc0c30192 0xec1434a59891a)) (q (w 0x7e2538c26906ce 0xc442034a7b832e 0x1ec40c64a898aea 0x2a4e24684ba8f63) (w 0x2a762f681e70459 0x8ea158c2b10509 0x6643764aa58a7e 0xd1a55bc1b91563))) (q (q (w 0x127c2214ab9874a 0x2afe1ec8a889577 0x28ca560c4851069 0x22745494ac38b0a) (w 0x2b1624289f29527 0x101a522c4651489 0x3e4145474f8e9e 0x4bc4de8566958f)) (q (w 0x1b7601486dc9593 0x2b2e1d483a10edd 0x280a566ca4d08d5 0x14845264a03860e) (w 0x120c4f94a4d88da 0x2b4618b840a959f 0x46a569c3db0809 0xc3425f4ad5821a))))) (q (q (q (q (w 0x2b5e10b8120861b 0x13fc0f68abb0319 0x21da55dc513040a 0x2b6e1048ad9832a) (w 0x101a56ec3090511 0x216a56fc2e705be 0xbb43744ae18612 0x1ce2571c5250abe)) (q (w 0x4c44e14ae5876a 0x5d42df85e09387 0x8fc5174ae7952e 0x28be0378302847f) (w 0x14fa574c19f02a5 0x1e12575c23b107e 0x6ec2104aed838a 0x14fa0ddc5050836))) (q (q (w 0x129c48845438a86 0x14a43ef49118446 0x2bb42234aef8216 0x7b41008425031a) (w 0x11de23b818c95db 0x139c578c1130735 0x277c0c64af389d6 0x17bc0cd841c93bf)) (q (w 0x2bde293876895eb 0x2bb2490c44d1241 0x11f44ef4aed89fe 0x11ec2a049df8a92) (w 0x150427b85ee95f3 0x16e02d80fe95f7 0x12622e1c5c302bd 0x23aa24cc47d11ea)))) (q (q (q (w 0x67c21148f58a9e 0x1ea602f87a895fb 0x7e253ac48714e9 0x5640b94aff8292) (w 0x2c0e28988c09603 0x290a582c05f02e5 0x716046808b038a 0x20a2521c37f14c9)) (q (w 0x144c46e4a658ae6 0x2be62828af891bb 0xc3a121c2430dad 0x114c522430f8a62) (w 0x291622a8a748daf 0x17120e2c1c10389 0x90455645c584d2 0x277e28289de94eb))) (q (q (w 0x171246ac57111a9 0x22bc53a42418482 0x277e11189de8b8b 0x289e1808067144d) (w 0x15142a3852908ed 0x1ac08044778446 0x13bc27d820494eb 0x2c1e0cc84ba955b)) (q (w 0x92a431c8630f61 0x289c1434b0982c6 0x162c5404a27850a 0x125e53984969503) (w 0x7f2539c10d0255 0x67c2f74b0b8296 0x812586c4111242 0x98406d844709fe)))))))) (q (q (q (q (q (q (q (w 0xef4289878b06ca 0x2c46075862c961f 0x2c4e27b84e90a89 0x1fea58ac1e903f9) (w 0x58c30480d5066e 0x1fee4918513040a 0x263a58bc0df06c9 0x2c66226846f161a)) (q (w 0x2c6e06a83370ee1 0x16c61da83bd0b61 0x1fd258ec32315cd 0x1a1258fc3b50276) (w 0x2c861da83bd0276 0xd42488c9110ead 0x2c8e12e87cf0066 0x2c9611d81d5078d))) (q (q (w 0x15a43804b278452 0x1fe44964b298dfa 0x1ae403282f70502 0x40450e83f91222) (w 0x1a243548507163e 0xd6c45e86a50d62 0x2bbc29147f9804a 0x1a4432b82290476)) (q (w 0x11dc0eb823a95df 0x2982596c2291657 0x6fc0b084fb077a 0x8ec1e385450cce) (w 0x8a44888b13164a 0x81406d8812965f 0x141c59781430282 0x4c4289802515de)))) (q (q (q (w 0x19442838b26965f 0x9459786890d52 0x2b9a597c7f90262 0x952598c1ff06f6) (w 0x17c454186db056a 0xef4598814b0afe 0x1be435f86fd0e02 0x37451d85770da2)) (q (w 0x15b4012842701ee 0x7f2598c7f9165e 0x2b9e5738b3383ce 0x14042a4890d088d) (w 0x2141028aad0f0a 0x1044396862f02c6 0x1e163ff85070a26 0x198a486c1e50409))) (q (q (w 0x5045844b358f0a 0xd3c06b8501040a 0x2cd436d824f06a2 0x2cc428387ff0706) (w 0xfac1ad80db01ee 0x15b42bb85130262 0x204c59787f90452 0x35c28087fa9613)) (q (w 0xa2c1278351069e 0xfac07b83070706 0x94354850706b6 0x7c54047fb8d6a) (w 0x7f40fd848d0412 0x1d8401f832f0e86 0x3f41b283690ea2 0x15b435a86b90ff6))))) (q (q (q (q (w 0x1ac43518b1f0aee 0x2cbc1ad8b090d4a 0x584486401f8ff2 0x144c10b822303f6) (w 0x11f40b0818c8ff3 0x151c27d8529040a 0x141c289866b0a8a 0x9433a866b0ff2)) (q (w 0x11f420a8aec8ff7 0x2ab42808961069e 0x1ffc31f8163040a 0x1cb428385130cd6) (w 0x19d41f5835b0706 0x19ac06d87f9004a 0x36c3fd856d0cde 0x288a3ffc01f0cde))) (q (q (w 0x112c11d84830392 0x1dac3fd82030d02 0x172a101c4110a26 0x1d0c1bd81b90d1e) (w 0x80c2b686850ec2 0x7ec0a4814b042e 0xda43a8826103fa 0x19f459087ff06ca)) (q (w 0x7c338866f0cda 0x80e0a58a96803f 0x16a42d385830b76 0x1dc06b81208ff7) (w 0x2436044812e8fff 0xe042054a8187b2 0x27bc1e7899f0632 0x78a576c5791502)))) (q (q (q (w 0x141458c83410312 0x8a4384823b033a 0x941ad80db15da 0x1aa437a88130af2) (w 0x22f43564189804a 0x1fee3fd813483c7 0x1b0c36c86ad084e 0xf1c0b08aac95db)) (q (w 0x277a1e3c23b0a8a 0x16f4556815f0356 0x52c0b9858302aa 0x15dc38b8ae703a2) (w 0x78c07b8aed078e 0x141c06d80dd0ff2 0x1a5436c87130312 0x1b0c21386ad1476))) (q (q (w 0x7c3568813003e 0xf1c0a08aac82bf 0x50410241e38a8a 0x144c0f187f90286) (w 0x8a40f143c781b6 0x204c2bc850701b6 0x141c59287ca83c7 0x3f411486890af2)) (q (w 0x141c0f186a3078e 0x7c0c4815f0af2 0x12a456f844a82bf 0x11ec0c689b302c2) (w 0x1514294852708fa 0x15e428985471626 0x19d433c866b0a0e 0x57c0c4c229004a)))))) (q (q (q (q (q (w 0x10943ea401f803e 0x13642a98483088a 0x57e28983bd161e 0xf04196851f0725) (w 0x15ac1ed86e883c7 0x212402b43c78a16 0x10960f381fa80af 0x1f9a222c0d50c8d)) (q (w 0xc4c4cf44a981aa 0x126624c8afa8ad7 0x13ec28b88e714c1 0xbec3b446e989ee) (w 0x48417a80810626 0x2062a3847d080e 0xaac0098017048d 0x11da3e5c25d04ae))) (q (q (w 0x25223eac14102c2 0xb4c46447e781ea 0x1fe61b487610d1e 0x296a409c05d01fd) (w 0xcb430383570602 0x21261b2868f064a 0x20417382ed0881 0xe0c3e5825d082a)) (q (w 0xd5c3b8824f0582 0x151458984f90a4e 0x141c1ad822912ae 0x20600f80bf0a26) (w 0x1daa464c58313e1 0x3cc42448e78452 0x22bc05f87a305ba 0xe044ed4849877a)))) (q (q (q (w 0x4841cb82c5133e 0x8a43848abd023a 0x943f68aee93bf 0x2044ef86f5077a) (w 0x7c05f802506b6 0x6a459285648103 0x13e41ab82290242 0x58c02b45658a8a)) (q (w 0x28dc32d8261082a 0x258441d82870496 0x13e427e824f0062 0xe0c037877106a2) (w 0x12a409085130d2a 0x1bd435682290e2e 0x7c05f802506b6 0x15e04085770af2))) (q (q (w 0x1e8c183824f158d 0x1ad405f838306a2 0x212220ac3bd06b6 0x141c1de80c712da) (w 0xd9406d87849077 0x1dc43f683250cc6 0xef42a6835b0706 0x2fc20a883b0452)) (q (w 0x95220ac5770af2 0xbec2bf82b50be2 0x1eac1838a8304d2 0x189a3c2c0c1018e) (w 0x47409080770212 0x1bf43c286a89077 0x9402b84150da2 0x15e0408577003e))))) (q (q (q (q (w 0x1bc36d8383101d 0x105615782868103 0x204a02dc0df00b5 0x1594384478581be) (w 0x1b0a2b2c2290af2 0x1b2c35185650102 0x1afc00f80bf06b6 0x15c012876d0d16)) (q (w 0xd940dc8742901f 0x2c623b0c7f90ec2 0x1ba23fcc0250eda 0x16c411485450faa) (w 0x203c2bb87f90d86 0x109c01280570eda 0x149c19a879880af 0x1c6c35085648b63))) (q (q (w 0x15c05f8507124e 0xf1c37a46e9803e 0x15c01286e90e02 0x18ec4d2859e878f) (w 0x160c11583650f4a 0x28a453880f501f2 0xd44192824f0db6 0xd6c18383830ee2)) (q (w 0xfac06080c7017e 0x15c21386ef0e6a 0x167e49383c7003e 0x95415b84bd1541) (w 0x15fc2c185f10c76 0x1eac17d826304d2 0x109c18386a900de 0x30406380250da2)))) (q (q (q (w 0x15c012859f0dfa 0x2cb21e3c3c7003e 0x15c2b486a10aee 0x12bc5948507078e) (w 0xf1e02b8025078e 0x1b3c01289270d7d 0xd9202bc3c700ae 0x15a61e083c7865a)) (q (w 0x6222b2c0bf0ac9 0x1654068418980ae 0x34a068c6710afe 0xc0426084bf08d2) (w 0x5ba069c6070bc2 0x2c0c44a44698292 0xd9457080db0c9a 0xd442808325049e))) (q (q (w 0x9433a866b0ee2 0xd6c1c183bd017e 0x15c00f866d07d6 0x7e02b86850312) (w 0x19d4283866b1221 0x7e00f8057004a 0x236202bc085013d 0x1414490418985b6)) (q (w 0x167e19a83528b2b 0x2c32374c50f15c5 0x2caa3b6c46f089a 0x13741b147718a0e) (w 0x1dc611487708fab 0x51415583350a05 0x141c49e47f98286 0x204e18b8768901f))))))) (q (q (q (q (q (q (w 0x108c424ca8b06ad 0x24f61e6894491b3 0x25161da848314fd 0x23624e8c9d1102d) (w 0x150411384f709f2 0x6f22a0c47b0a8e 0x6f62b280fd01b6 0x151403784fb0d3a)) (q (w 0x8a434086b50a0e 0x1a8428381bc8acb 0x203c037822909f6 0x92a0dec6b90d0a) (w 0x13e457c80130556 0x1f2c4cc8b1b0e5a 0xc441ec8408901f 0x277e05f80fc9333))) (q (q (w 0x1dac27b82270bdd 0x6324a5c46f1296 0x1d5c35c41d983b2 0x141c3ad47578a0e) (w 0x245433349f18452 0x118c592873510ba 0x27c428386a10a8e 0x1d5e47382290eae)) (q (w 0x1df440d82130459 0x206c26c873890bb 0x2c941848662922b 0xef434e850707f2) (w 0x1e8c47387570452 0x198a3abc757077a 0x1a743408131164a 0x271426049f18a0e)))) (q (q (q (w 0xc1c2a384631453 0x1d5c11488e713e2 0x118c2278afa8eaf 0x27c6283842710d2) (w 0x8a4283875b0e35 0x27144f8475b8eae 0x151c23e801f0e22 0x8a447387570e2e)) (q (w 0x177c1d847578eb6 0x177e03187148763 0x2772031c0630fc5 0x22bc397475b810a) (w 0x27162bb875691cf 0x27762a981b90929 0x113a4f8c01f0e41 0x51c211841f0822))) (q (q (w 0x13040ba824f08c6 0x216e0e8806d10b6 0x28de2ed85a70265 0x99c192892f050d) (w 0xef403789f10e72 0x14c435a88b10d02 0x15dc1ad83830a0e 0x1aba497c3eb0eae)) (q (w 0x19b43fa8a79003e 0x7c39249f186b6 0x19ea52dc68514f2 0x1cb44c54a61803e) (w 0x93c1a7801f089e 0x296c48a8a6105f6 0x27c418385770a0e 0xd6c1c187570ada))))) (q (q (q (q (w 0x277c040498b87d6 0x1a1403787ab06c2 0x24bc4f8898b077a 0xfac1ad87570ada) (w 0x24be2bb86b48103 0x262e22984551555 0xa24142802104a9 0x277c2fa8a3293bf)) (q (w 0x31c060822a93e3 0x1dc62bb87709467 0x296e26e835d0861 0x265652d89950869) (w 0x1f2a52dc0e51621 0x151c11388d9157e 0x242427c852709ee 0x27142ba850708de))) (q (q (w 0x242613387c0844f 0x6ea4e2cafd11b1 0xe0c484824f1646 0xd6c4f9840d0cf2) (w 0x1d5c51884850d5a 0x20438887170102 0x1262040c227089e 0x101c20682f51112)) (q (w 0x245424283b513e6 0x15e450c86b90933 0x113c28386af0d6a 0x6f23abc081044e) (w 0x249c28386810932 0xa5c50b81ba8933 0x10dc22b840d02b6 0x93c15782dd13e6)))) (q (q (q (w 0x99c48489ed0f7a 0x15942428a1112ba 0x6ee4938499037a 0xb1c2a381a515f5) (w 0x1f2c39f83fd08f6 0x141c1ec83cf101e 0x216c593865c834b 0x1c8434b840705ea)) (q (w 0x113c0dd8507034a 0x15e43ab8081044e 0xa434d40818102 0x20340ba830102b6) (w 0x27b403789090f7a 0xcd43e241a584ce 0x6f607582048377 0x29f2113c32f13f1))) (q (q (w 0x1b9a1fec26713da 0x9bc40b44999302 0x58c0de426f81be 0x20600f8080837b) (w 0x70c21f82e90955 0x158c27c8aad06fa 0x6320e1c50f0ac2 0x14b446e844108f2)) (q (w 0x21cc52a84f70a56 0x224a23cc5710936 0x15cc09d823b042e 0x724183871307a6) (w 0x1cbc393877b1316 0x113423c45658e0e 0xc1c4c545658aca 0x1a642b2473f8e4e)))))) (q (q (q (q (q (w 0x1c1c397871d0a2a 0x1d5e18384b88acb 0x138c07e80b30f21 0x11640f881f70296) (w 0x7c603786df08ae 0xfcc11d85711315 0x1430284e28ef7 0x4043f180c103e6)) (q (w 0x7c40ba81c90ef6 0x1b7c14a86b100de 0x114c22c853b042e 0x115c22a843104d6) (w 0x1cbc39585c1074a 0x19f411886c70aca 0x1be20f8c7070e5e 0x36c1bf806f0606))) (q (q (w 0x10c41308a0506e6 0x209436386b109f2 0xf4c28a845708aa 0xdfc1b945c18e26) (w 0x7c42e046058666 0x159439787070cfa 0x127624e887883e3 0x18a22b2c4eb06e5)) (q (w 0xa4c1e2822d0bda 0xa4e14a817d02fe 0x239a2e0c27b06f9 0x115422c85550526) (w 0xa4e0f883eb0a9a 0x10c222cc7cb069d 0x22d222bc45708aa 0x2fc06586f90a0e)))) (q (q (q (w 0xfb412788bd153e 0x239c3de828707e2 0xe1236fc06f0a9a 0xdd41be877b8666) (w 0x3bc35886df04c2 0x153428a88e7076a 0xa4c36387130cfa 0xd1a0f8c1f10e0e)) (q (w 0xed453342938f0e 0x16143b380d08dbf 0x254420147878ce2 0x103420e47c587b2) (w 0x239e15b846a90f3 0x1f5648382cd0fa9 0x20fa4a8c1df0319 0x9ea27ac4ef09ea))) (q (q (w 0x23e4144498192ce 0x1e3c4f748f981fe 0x21ac10245b18b62 0x262e02a820490d7) (w 0x1b02460c8c10319 0x9fa4f9c6bf004a 0x9431349f9879a 0xf3c2d84a178102)) (q (w 0x15e4293895a8b63 0x256e2bc895a9433 0x148c37e88650cad 0x8a411d81c90a86) (w 0x7c04087010dee 0x256c29485250af2 0x14a404086908a53 0xb044ed82aa8a53))))) (q (q (q (q (w 0x1a441bf8a0b0452 0x195a160c5790d26 0x1bf417a831310b6 0x1aa42828a89080e) (w 0x11ec384486587a2 0x28642bc8865133e 0x25ea432c5290de6 0x203c1e886051456)) (q (w 0x1454199837f1486 0xc4c42d8658901f 0x2a24203870b05ea 0x203c1ec86ab0a0a) (w 0x237a4adc5791432 0x203c4ad87cb0a82 0x15e4160850510ca 0x1b02160c5291432))) (q (q (w 0x3f2294c0250196 0xd0432c80db00d2 0x1a4c2828229164a 0x9433b85290d56) (w 0x213a034c5790582 0x2ab2160c2610906 0x22740b945298e8e 0xaac07783408a83)) (q (w 0x1c2423d80691432 0x2702155c5790452 0xaac1e8840705be 0x15e4114854509f2) (w 0x1a628280690a2a 0xaae46f8025133d 0xd0616f801304f5 0x1592384c3d50809)))) (q (q (q (w 0x13bc3bb456589ca 0xefc24585588eef 0x213e2338a20901f 0x9f639d805504f9) (w 0xdca432c21b15fd 0x28b24adc2490496 0xc2c42d497b8786 0xb6c31b846c9417)) (q (w 0x28661de891488db 0x20c2515c3270241 0xf0439c4a31876a 0x20437a4a43865a) (w 0x2044f94a71804a 0x28c42b14a7d8d82 0x28c613384370906 0x100a2cac46f0b29))) (q (q (w 0xe241b14a898632 0xad41584a8b865a 0x2a7e25b89de8563 0x1fe23acc7590789) (w 0x99414247f98a56 0x11bc2114907920e 0x2a860a2813f0a0a 0x143417582f113a5)) (w 0x31450042f1825e 0x2806195834693a7 0xbac13d4aab818a 0xabd86ea)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,16980435031),(18,712789),(26,7342691439533838475398),(40,999917878961823879),(43,936828446482432135),(45,391835709717291015),(49,238713322386694149),(52,2072801),(58,119860593524788),(63,112712559730836),(64,16980287575),(71,77380144799411771765276822),(76,126455515504783),(85,981897982156251301),(103,1918569481602930360324),(104,3099161102320341663748),(105,8032148673972105493696688343695401),(112,122106193763040056035655730),(155,47833319546887),(156,68725651152941),(157,17114833118),(158,26643054691),(166,1315075283132653572),(167,1315079681447600132),(169,11544076420),(174,32038674249289998237229062),(175,8560329672983143260247),(178,126455515504774),(179,283753167957860360),(180,122054247415860),(189,1099010816069132484),(192,1806001728584532012),(195,68726724976693),(196,277332120402588641210264829996),(198,102266259734690),(206,17181810861),(209,15906152580),(210,279805581928462826309717139481),(211,572024230469533775),(212,15906218132),(218,1432214508881559613),(221,17114554581),(222,135255433822343),(225,9445881515600565166230),(226,9076838540038198648975),(236,8892168410377017901201),(241,572007736318550042),(245,1751951388109856789),(248,876630),(257,88859811116179601865359365),(261,20771378196846996932004104412875571244),(266,124807187751066),(270,139105000128748),(273,139100905914530),(275,51682885181459),(277,1842008532686258180),(279,122055858200711),(280,17114833111),(286,80273342496835),(287,32039855016569794759639046),(288,32039855025575894637199399),(289,32039670540121858879045636),(290,26106183779),(291,887298196832829572),(292,896305396087570564),(293,950348591616016516),(294,124804368744580),(298,1459212463857246212),(303,116561924366468),(311,495452589698260999),(312,12027736550504854511622),(316,117661570228358),(317,126457663250566),(318,140203907670151),(319,140754603163870),(329,414377898989232148),(331,15053020595190753755202),(333,923326993851793540),(335,572024229798355023),(336,932334193106534532),(338,17614096554156082120614521895129235460),(339,986377388634980484),(340,140203706294494),(341,981902380739707084),(344,6241755206),(352,74357793392918043961450567),(362,38387453479846891496267846),(364,1099002567046570021),(365,1842030525603495980),(366,69826572378191),(376,1148539965200261270),(381,43985028849689),(382,2150158270771006118243477641109550),(385,382835107062530056),(386,62129789599789),(390,508967237542346769),(391,1139518465381285940),(400,68723436593188),(401,391858250309730311),(403,12685000866),(408,13503584177088541343790),(414,137453853434003),(416,1035947775090065607),(424,118761551593620),(428,17614238568165740802326436309092384812),(442,999917878962077846),(445,69825297096763),(454,140754603188462),(456,123708749963414),(471,2072817),(472,307041169708493863709275947074),(483,51683154124822),(510,255045269985399623436778651652),(519,138554573168781),(522,44535388880904),(527,129757942939812),(530,32989308690452),(546,959348643239854132),(548,14647106646730057334788),(552,436895898468458528),(555,7181492294),(556,9002993011450579665102),(557,68726725271643),(558,563017031214809165),(559,6375989316),(560,563017030878879803),(564,238717171549937702),(565,1639371844329504812),(566,37480722275684918933962796),(571,9445872510601608413346),(572,9408947495606926762146),(576,1135039063399170220),(586,13503521126143398363182),(587,311994441502579288907440308268),(588,131949919002691),(590,9076883579334148350150),(592,140754603090127),(596,14295728275),(597,1080995317645164718),(598,1144046262788145326),(606,4169450593401734242312),(632,123314344747336099095494722),(634,16577429691),(657,102266460979345),(660,1130516766235164815),(671,132503634845858),(672,4686022459718040338440),(673,9445872508948784226466),(675,140754468831420),(677,382838957232504857),(679,1013429776952729733),(680,8191322758101015535641),(689,140754603065566),(690,1103503968993730758),(692,69825095983126),(693,68010121088617062100770900),(703,1751936540138848260),(704,14899396755),(705,1769950938648330244),(706,1787965337157812228),(707,414377898519330841),(708,1751958533056086060),(709,1823994134176776196),(710,9224471042172615540923),(711,9076897086833690337467),(713,9445881518899300974742),(714,139104396042404),(715,56631425687559),(716,3186967),(718,2875671),(719,1098998720098902164),(720,3350807),(722,3318043),(726,222657547345936),(727,3350817),(728,140754468741339),(729,3219749),(730,1787953244006555652),(732,3350821),(733,3186983),(735,3252519),(736,609136020754357694537386868870),(737,30830043577577798159613956),(738,15053115172981817532478),(739,1769972931565568044),(740,1787960941393371154),(741,1783483730447679532),(742,68726724984891),(743,1819512527466643500),(744,1098997070764351636),(745,33853833920188962826453008),(747,2662705),(748,3350833),(749,14352044320389790793794),(750,14499618272979467206722),(751,123615875086324775648419849),(752,14610330271413866733609),(753,3350845),(754,3187007),(758,3350847),(759,1099008067021586604),(761,3219781),(762,3252549),(763,3318085),(765,3187015),(767,3252551),(769,14942340130748496445506),(770,9076811516241478590662),(771,14610298737421724516418),(772,80273342496808),(773,27381252195),(774,27112816739),(775,2271892347914856037619194541916176),(776,906210194089666827543739220009),(777,3187055),(778,3318109),(781,56631425810439),(782,3318111),(783,83020040822866),(785,1153060609002676412),(786,80273342496875),(787,954843394345042004),(789,1134987379439861884),(790,1143994578694602878),(791,1080944183911415920),(792,963850593599782998),(796,1035908187637710950),(799,80273342496792),(802,1008886589873487968),(803,80273342496820),(804,2150098844208105591415719610859524),(805,2150098844208105591415721020260358),(807,1044962122311188646),(810,9445818464106941522125),(816,25389988159855548839403526),(820,139105000104161),(825,126449676247092),(831,123709958054101),(835,1130537661184376980),(839,14647138180723541983236),(845,25390246427791075900964868),(851,1080990362929848372),(857,999912378182320272),(862,508929300297359377),(868,9445881516150320627874),(873,73752333976052207662530630),(875,309519165997544756919495245870),(877,62128917086216),(878,3136216737647807332357),(879,118761685827679),(880,62125561405457),(881,69827377356839),(882,2150190453584585897409895756611588),(884,140754603188431),(886,3910984495093021786156),(888,69825498669118),(893,572019281995743291),(900,140752589619415),(906,15089828501747556081668),(911,477416199010238508),(916,123709488275664),(918,14497259653),(920,91816603738182),(924,56631157776466),(925,140203907670214),(926,69827377741886),(927,16107004001),(928,563009333223923780),(929,69825297276990),(930,140202833805520),(931,113260906021007),(932,56631157776406),(933,108314513014917),(934,17593863946257),(935,1153045213625286708),(936,51682885394454),(937,9408839395470833500310),(938,1067469668241768532),(939,62129789829217),(940,262472306053458114634320543810),(941,14899355783),(942,140202833854680),(943,17114603736),(944,314470623664994976676175855620),(945,123314603042287727034376258),(946,1148557009576886460),(947,119688268305299409180672066),(948,119860593524776),(949,140754468872380),(950,1139544862318452925),(951,262470492037476332793191841836),(952,139104395894946),(953,21103644603738431038246131261432184836),(954,9076770979995400429718),(955,1130522268155822230),(956,1139532766213980314),(957,123159866695891),(958,572019281996005438),(959,140202833264782),(960,69827377725500),(961,73753330478607133639844046),(962,47830903496711),(963,2535563671855190409825249164050436),(964,2271904730338006202848682145497134),(965,572010484829143110),(966,9664012297),(967,16980336855),(968,3173137230899041058820),(969,262470492258846274375257702404),(970,130300517498940),(971,77078097798398462548262982),(972,137453853434066),(973,936861432166858888),(974,69827377856604),(975,62128917299292),(976,1099005867595431973),(977,62128917299232),(978,62128917282848),(979,1148555905367113890),(980,508960088904769543),(981,508960088904769561),(982,508960090515251217),(983,508960090381033489),(984,999894786331918486),(985,8892402627796626964589),(986,563017029805252677),(987,277331515939624790701357154348),(988,12617998476),(989,414377899526103065),(990,43985163067417),(991,563009333223923732),(992,38487470710809),(993,563003285440069692),(994,123709555335318),(995,382843355278901273),(996,382835108740366361),(997,119861063303365),(998,9663881225),(999,1044959372659425413),(1000,69825297104947),(1001,436895898602676292),(1002,463918595811434566),(1003,67627347927078),(1004,477416199211565100),(1005,441397847553171506),(1006,10847149439983603220503),(1007,137451571470490),(1008,108099036849946628),(1009,238708374114467845),(1010,563000534983155748),(1011,391850002898657289),(1012,936845491127328910),(1013,4612122914324513988628),(1014,53332622385169),(1015,572019281996005414),(1016,1098995421161226261),(1017,73752334255331457840357426),(1018,1144031959606616104),(1019,9224480056518695886995),(1020,631423777976447753293267566755),(1021,16949604221003732905445971806512021510),(1022,1745043),(1023,117110606012549),(1024,72543814246061062355009672),(1025,14698381460),(1026,9076811516241478590614),(1027,563017031214342189),(1028,311992929939422362203222278210),(1029,314470321470415540720478142508),(1030,26391030841369),(1031,572019281593229374),(1032,62129655119889),(1033,8892344073304957108264),(1034,60480052420678),(1035,495452589698629654),(1036,62127104794641),(1037,572024230469492830),(1038,631419243840446821342454792354),(1039,74357239914028594649227462),(1040,9076811514592278274246),(1041,118761685827731),(1042,140204511600855),(1043,131948912222229),(1044,1153061709118619873),(1045,549493036447842323),(1046,103365704196244),(1047,37480722203628425615786028),(1048,56631157776422),(1049,130857454854319),(1050,67627347927110),(1051,69827377872990),(1052,62126970511368),(1053,7822266245356387876948),(1054,1071953480082833553),(1055,137451571470514),(1056,12617998484),(1057,1099002567047020653),(1058,1080981565830127687),(1059,69825095983174),(1060,9002970490152766767269),(1061,572025879736934494),(1062,1108016365720617126),(1063,20771479616315401206964439781539463174),(1064,9445881514501657378982),(1065,13221101576),(1066,37936372719621),(1067,1085494518219325606),(1068,9003029029250066129060),(1069,9003092034008606122001),(1070,11732701250161270833198),(1071,56630687973398),(1072,60480052453414),(1073,999893686149103761),(1074,562979093835259945),(1075,9445818464105330507885),(1076,572019282331623472),(1077,1108007566070636694),(1078,103365167186053),(1079,76473560948479821878239326),(1080,1080943078694789144),(1081,1148550411634221218),(1082,792725353370058887),(1083,4575269945379467411500),(1084,1099008067021078627),(1085,69827377872958),(1086,792729751416569992),(1087,1130537662727880868),(1088,50583642480660),(1089,53332421550148),(1090,9076843046387410583687),(1091,1144034165945630846),(1092,130299712094288),(1093,122060220276871),(1094,7584178256),(1095,22542136057878),(1096,572019282331623504),(1097,16912310332),(1098,1139506374109200529),(1099,22542538678277),(1100,8389484636),(1101,68725651243067),(1102,69827176046639),(1103,68725986992195),(1104,69825296998447),(1105,9039976579837755703462),(1106,140203907317905),(1107,26391030702085),(1108,1135029716073300092),(1109,168797668150216573936684183442075429158916),(1110,11732701255109542625326),(1111,8523702366),(1112,141295700902000),(1113,1153061708514517214),(1114,1098996520874180756),(1115,572024229395554336),(1116,53331616120840),(1117,108312969494662),(1118,22542136057876),(1119,53330877554705),(1120,74357461139829146827112598),(1121,7181320242),(1122,1098996520873787461),(1123,135254360080550),(1124,252559716803036370987714134020),(1125,572024229395554366),(1126,1144011620587798544),(1127,69826370846779),(1128,1085481321462112396),(1129,77380661380311125580972207),(1130,1148553161084747938),(1131,277331515939624790701357154365),(1132,73753182877625798433996972),(1133,68725651497020),(1134,1085495069049110703),(1135,981902380337037398),(1136,9076798001594171441302),(1137,17181941936),(1138,140753663131793),(1139,1639371844329447468),(1140,999917878961684551),(1141,936845489248256133),(1142,463893304023654407),(1143,122408425186410819356295234),(1144,119688342092277903713206338),(1145,1004420928631717972),(1146,8302016714654820188293),(1147,14462706768234515324934),(1148,609133602644441458769033109512),(1149,9076770979996205965510),(1150,69823657410009289765077124),(1151,1085481871150817420),(1152,53331616104480),(1153,56631426015279),(1154,2990405),(1155,56631426146372),(1156,463918594938707993),(1157,972894631594852500),(1158,122059683446929),(1159,16040648871),(1160,1148557009576845474),(1161,96217603424401),(1162,572019281996005463),(1163,1134960438653132840),(1164,1099002564899086405),(1165,74357424381469331744276614),(1166,62129319985231),(1167,135805256892580),(1168,1099010816069132452),(1169,10134519848),(1170,9076770979996407218326),(1171,17114833109),(1172,9445746397708823674988),(1173,563017030140862524),(1174,2150168177918503742550628370685956),(1175,141304223629352),(1176,62126970576913),(1177,972895731307823239),(1178,122605681148044),(1179,52232909922324),(1180,5704802357),(1181,1098997070630109317),(1182,77380661420846272550281435),(1183,1153061708514443439),(1184,118761551708308),(1185,140203907621009),(1186,131406605639767),(1187,123709958062161),(1188,5839020054),(1189,1153060609204297960),(1190,1153061708313141455),(1191,1153061708514468047),(1192,8892168410377152118929),(1193,548872),(1194,8523368657784919343254),(1195,17181941996),(1196,132506252460240),(1197,609133602681357510002217107588),(1198,548905),(1199,140754603065569),(1200,1139548160517644476),(1201,9076770979996205965462),(1202,131398552535110),(1203,9076798002144061571207),(1204,9076838537839242788999),(1205,9076770979996205637767),(1206,6308945987),(1207,1130525566757953671),(1208,572025879736934462),(1209,140754602959056),(1210,1098997070629601427),(1211,16980517069),(1212,140754602827983),(1213,21103644606216729521921505224951431234),(1214,508950742452011053),(1215,1135039063399170237),(1216,609136020754362200886062203079),(1217,1148555360443703518),(1218,1108005919353659542),(1219,9076798003793396162710),(1220,1099005867595432068),(1221,1107994921686712455),(1222,140752589668433),(1223,139104395993276),(1224,118209446723734),(1225,1351821),(1226,60814736668099663551592576886139109446),(1227,140204511707358),(1228,1153054010859258063),(1229,1099008066618687629),(1230,140199679279254),(1231,981901280825409620),(1232,1144046262788145329),(1233,9408911461862038323398),(1234,15053034108739421585474),(1235,13221855397),(1236,4612109407376003186714),(1237,563017031214538822),(1238,3579091732649788776471),(1239,16980517100),(1240,2150175605558518084890695901233196),(1241,119860593524760),(1242,170161456337575601869779096912309474443270),(1243,563017029805056045),(1244,571993285661066193087746924678),(1245,9003029034199143522468),(1246,131957436235919),(1247,129757941899301),(1248,1108007568553951430),(1249,436871705521192977),(1250,73753182877625798433996989),(1251,14026326024),(1252,76473782561670205083631636),(1253,1144046262788276374),(1254,59928753053766),(1255,2150158273189152981948456065581074),(1256,77380660758736853313044502),(1257,14647097636781151133702),(1258,572025879535558743),(1259,508963388110798895),(1260,18279035132505849540092631231546671108),(1261,140752589619407),(1262,906210496653181138927253831743),(1263,1459212464125739078),(1264,17114833134),(1265,98229908794118235862171714),(1266,9003074085040837787852),(1267,1139534415213011092),(1268,47833453633555),(1269,122603130593312),(1270,56630687506451),(1271,1153045214564892884),(1272,2150175607069896756374361692749890),(1273,14363033652),(1274,54432000286740),(1275,1324083581899038729),(1276,1153061709118447835),(1277,311992929976338370547801489474),(1278,563017029335531597),(1279,10773132748769539981316),(1280,50583239294995),(1281,563012082338611285),(1282,9408852905719624155286),(1283,1153054010859307213),(1284,62127776063527),(1285,1099010258057371665),(1286,307043285955867485617433182274),(1287,14757823148216879308818),(1288,69826371084375),(1289,2576128491667288936085707345477676),(1290,382838957635182617),(1291,1139490979067232343),(1292,572019281996030039),(1293,124808865546388),(1294,53332622811168),(1295,959348643239854120),(1296,163426221028544491710826299398),(1297,62129789739056),(1298,1008926177124515936),(1299,18777495598732707489532599266479063046),(1300,1153024866284044368),(1301,95668384465036),(1302,262472305979671137239970709570),(1303,382835108136296470),(1304,1153061699252314150),(1305,15089733919008555704326),(1306,13503521126143398363185),(1307,262470492037476332791513939984),(1308,9076870067985174806567),(1309,391835709247488007),(1310,117661570228361),(1311,15089819494548301324294),(1312,32040297801484556246286402),(1313,69825901322327),(1314,279808000370424893023302664236),(1315,563003286044237904),(1316,122106119944511073196294188),(1317,62129655373895),(1318,314474251217284636099943448620),(1319,62128782958640),(1320,56630687957060),(1321,21104029996758301810114578389641216060),(1322,1153061709118554343),(1323,1787996129121157170),(1324,572024230469156911),(1325,139648111247486),(1326,53331481591816),(1327,17114603728),(1328,139095066730520),(1329,122059146576007),(1330,140204511772897),(1331,122060287959238),(1332,1472713363241877508),(1333,68726725238869),(1334,140754603163873),(1335,26391030824985),(1336,139103254085719),(1337,14899962006),(1338,17593863929873),(1339,69827377856572),(1340,4169428084752600719385),(1341,490925348289396781),(1342,16980295732),(1343,60480052510807),(1344,123708950888593),(1345,572019281593335895),(1346,1012666085185398941849200246788),(1347,126457663250575),(1348,1013431976446238865),(1349,51133398310982),(1350,17248190604),(1351,441403896880578610),(1352,572025878461669447),(1353,572024230469533743),(1354,4685896367724969664520),(1355,10847144905045612494854),(1356,32040076255883895471611920),(1357,163423802734129347192120459268),(1358,1842006885767995438),(1359,97927160843884165482463281),(1360,139104395755683),(1361,76473561164686140237529182),(1362,1153054008375984290),(1363,15089896041998809366534),(1364,123315119627687931564097602),(1365,50583239565331),(1366,16845684886),(1367,490917101146767368),(1368,4021867623168180912174),(1369,12550586510),(1370,4612176961917619044372),(1371,33551713361930227492012084),(1372,563003285440184340),(1373,72846340961457692071968918),(1374,69521425955105631666036870),(1375,139104395993295),(1376,572024780225306694),(1377,2150175607069896720337864199553028),(1378,572019281996038231),(1379,360325355799781397),(1380,77078245480486929828659350),(1381,2535563671855448907461402672087084),(1382,33853944816841031409844268),(1383,131398552535127),(1384,1153054010859258061),(1385,140754602959064),(1386,14698053772),(1387,9933258813),(1388,4575269945379467411493),(1389,4575269946479180365861),(1390,53331011706888),(1391,140752589545671),(1394,122602459422802),(1395,2292174759330531198236552450867206),(1396,12684927108),(1397,9445858998149902123170),(1400,1126021967331868859),(1401,134705074364603),(1402,1099008067021586609),(1403,1139548708260118568),(1404,140754468946125),(1408,463897153052680200),(1409,127005539819670),(1410,26391030841351),(1411,508967235126427693),(1413,238718270792957957),(1418,29139474219027),(1419,423386199231766535),(1422,2292174759331785761493245459988488),(1426,9445872510598051545233),(1433,32439150084116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533956,get4 s2533956 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533956 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdce1fa83b506e5 0x2642570c2df04f5 0x5040a18ae381de 0x1424444842295db) (w 0x1a5c289844b0906 0xbec1308267049e 0x4fc31f86090f56 0x189c18381450282)) (q (w 0x540058693004a 0xda2444caed0022 0x214c45a4aef84c6 0x108a429c0bf01f2) (w 0x12e425284630f96 0xa8c14e87f895f7 0x4fc2418afa8ff3 0x283257dc509028a))) (q (q (w 0x11943a040e181c2 0x1bc304474184a2 0x136c29a81fa95fb 0x2bfe18c80a48a6b) (w 0x162c19683c1162d 0x31c06580c10756 0x6cc1204b098c2a 0x5cc143887b1422)) (q (w 0xbec03784b70962 0x119434c86090c7e 0x4fc2848423049e 0x943138463028a) (w 0x2c50b869f0d42 0x146429d8011002a 0x2c50b869f0d42 0x2a62586c011002a)))) (q (q (q (w 0x7dc0ba86bd039a 0x222434c80ff01fa 0x5400580110c8e 0x36c31f860900de) (w 0x5040a18513040a 0x191c58682190436 0x540058a170d3e 0x2182587c6970022)) (q (w 0x212c22e8a130366 0x864587848512e2 0x1a8428c8b0d0436 0x1a7c32386990d1a) (w 0x4400a800b142e 0x1ef425a88168d33 0x267430480db034a 0x5040a1866b04ce))) (q (q (w 0x2c00a80110d1a 0x2b7c13c468d8d32 0x14243fc8afa8d3f 0xd6c2b9869f0896) (w 0x1a5434686970a16 0x1a6419f80111112 0x25ca0a2c141028a 0x1a642b9814505ea)) (q (w 0x1a420a2c8890d2a 0x25020a2c145004a 0x2b5c29d468d817e 0x18c234ac463081e) (w 0x50c0a0814515c6 0x51600580150022 0x270234cc0ef10c5 0x5143fcc24b0492))))) (q (q (q (q (w 0x9244f5837c9113 0x14e24b9c1450496 0xea43a049eb88ca 0xc0417c87588e83) (w 0xd0c1c2837295af 0x9c21b9c3eb067e 0x118c2f88a4b0bf6 0x51c014842304aa)) (q (w 0xfd407982b515ce 0x191c19f89730a12 0xde41be8385076a 0x189412680db0086) (w 0xd6c1258249048e 0xfac31f806f028a 0x142442945fb860e 0x3fc1b9862712e7))) (q (q (w 0x1eac36d85fb01fa 0x5141258249060e 0xdce31f806f0a2a 0x191a2fdc37f1215) (w 0x2fc2fd86270196 0x36c1ea837c8bf7 0xdcc51285fb01fa 0x924123860900de)) (q (w 0xa6c15382a10496 0x109c28a863f028a 0x20dc1da89c086e7 0x14540a2824b0492) (w 0x17ee1b98639090a 0x17ee2fd80690c55 0x1fe60a285150ff1 0x171c3b181cf097d)))) (q (q (q (w 0x21742f385ed0c12 0x147c242823d0c4a 0x206c0d982131036 0x28943fc83b50fde) (w 0xa6c15082a70bf6 0x84e1b98639028a 0x108a1b9c087064d 0xdfc1a744818902)) (q (w 0x6560ca83588bf7 0x36c0658afd01f9 0x1cf41da837d0c7e 0x92c12480690c56) (w 0x191c28a8213028a 0x1f240ca81fa86b3 0x1f442908347091a 0xed42ab87430ab2))) (q (q (w 0x8f431280cb0ff2 0x2894378880f0c8e 0xa9c14d82a106b2 0xa9c4d98213028a) (w 0x6560a2829b0542 0x120c28182010895 0x1df42ac85170c72 0x1cf431585070aae)) (q (w 0x92c124824d076a 0x84c28a81950c4e 0x65628a8889028a 0x27040ca83e50c59) (w 0x14340a2824b0492 0xd420cac1950c5a 0x54c2404213817e 0x108c0cf882c86b3)))))) (q (q (q (q (q (w 0x66c42c41a98352 0x91c1c1834e8903 0x237c01286270496 0xa9c14d82a1032a) (w 0xb6429d4559828a 0x120411d42d983fe 0x12bc2b98359044a 0x237c50b8247049a)) (q (w 0xa9c14d82a1032a 0x2923a1c559028a 0x6411d807907fe 0x85c1ac8a0b0902) (w 0xd5c05f864705b2 0x91c12684af069e 0x18ac01286270496 0xa840ca88df142e))) (q (q (w 0x15640a282a70536 0x18b428c860900e6 0x237c50b862b0e86 0xa9c14d82a1032a) (w 0x116c1b14019828a 0x142400c42d9865a 0x65446f80250c4e 0x514153829b0542)) (q (w 0xc1c1db83f48033 0xd661e58966832b 0x4022acc4d906cd 0x20da330c0ff0cc2) (w 0x247c22347438916 0x160a223c44d0822 0xc6444347638182 0x1741fe47ef8626)))) (q (q (q (w 0xe9c1fd43fd80ca 0x9cc24e47f985fe 0x294172809c893b 0x39c076862c85cb) (w 0x60e0c184ac905b 0x9d42818395110d 0x259c499841304ae 0x14542848333069e)) (q (w 0x3c402a89908827 0x68443a899080ab 0x3c401981530336 0xdf41da87ed0cce) (w 0x1c6c078851500aa 0xccc316841306fe 0x1b3c0fe81e50066 0x3543428147017e))) (q (q (w 0x233426740558e02 0x6863338315095e 0x1c04209c5090ba1 0x1bc35c44ad80aa) (w 0xdf2267c261050e 0x93c26785d18a2a 0x133e38083330d0a 0x2aa0d0c2ed0341)) (q (w 0x1ae2055c1a107be 0x2ac39a830705f6 0x1c6c12788bf0832 0x95c1bf8685099e) (w 0x2f2055c4ad0e02 0x44619e811109f6 0x68602e804101fd 0x15428480ab1169))))) (q (q (q (q (w 0x105c45a40ab8e02 0x15438085090156 0x9cc40f405581de 0x104432740ab8a22) (w 0x6ac0a8818c85db 0x162c08c85cf0216 0x1a8400d802f0066 0x79c0f486ef0e5e)) (q (w 0xd9c01f81ff0436 0x20439b81fd09c2 0x1b3c06d80fd028e 0x296a08cca5b0e1e) (w 0x46608c80bf10da 0x105e3f289a50a75 0xb4435c83230456 0x13840f4875106ce))) (q (q (w 0x51c37781f909b6 0x36c38780810e6e 0x1c0408c82170d9e 0x105a191c0550036) (w 0x31c1b38a8505a2 0x136c27081e90ea2 0x54a20bc1f903fe 0x15408c819f0646)) (q (w 0x3d420b41198e02 0x23040aa872502e2 0x14241ab84f3040a 0x7fc4d381e5017e) (w 0x85c0cf822103f2 0x1cdc36786ef0d42 0x67e35c81470102 0x264c0a980330241)))) (q (q (q (w 0x15ec35e87348443 0x1ae44e1871b0476 0xb843f783e88647 0x4bc09380a1072e) (w 0x18b41918667010a 0x48405f803301aa 0x264c0cf82210336 0x1c0408c870f028e)) (q (w 0x95202ac68500aa 0xf7c3e54119855e 0x6440c781fe8337 0x9843ba8204833f) (w 0x886219843102aa 0x256a170c27311f5 0xc8e47e80ed01ce 0xe5e188831700e9))) (q (q (w 0xfa607880e90c8d 0x101420583cb072d 0x102617a8408882f 0x1066329806d0511) (w 0x19bc3398a9f0349 0x17d449486c50d76 0x28441da83c30c0e 0x1b2c353845d1096)) (q (w 0x9428c86c70d76 0xd6c53e86cd0d8a 0xc743398418895b 0x1034567441985ea) (w 0x142426a84cb15ea 0x1d3a265c0250d7e 0x12b420c84cb08e2 0x8b2256c6c50d46))))))) (q (q (q (q (q (q (w 0x6940e68a9f08c2 0x17d443d80250ce6 0xf0c14b85ed0c0e 0x11743638a111096) (w 0x29f436685190d8a 0x1a8c33786bb06b6 0x12b42bd86cb0d4e 0x11861758a86834b)) (q (w 0x1404102886b0131 0x3bc097846106fa 0xed436080998a2a 0x69436586c51096) (w 0x12b403486cc895b 0x15ec1bf8416895b 0x1bb40e48b00882f 0x85c10481990476))) (q (q (w 0x1d62265c53d0a72 0xbd43de84cf85a2 0x132c1d083a9080e 0x1aec43d8837076a) (w 0x14642bd83eb0d8e 0xe5a265c6a300de 0xf540958407021a 0x1a8c03780fd01b6)) (q (w 0x28fc135828689e7 0xea414b84f30686 0x1b0436386bb0742 0x14fa1d4c6a300de) (w 0x66426686ed040e 0xea429e853908c6 0x132c2418491091e 0x15ec363868b0cde)))) (q (q (q (w 0x12b420b86bf0a32 0xea636281a50d82 0xea436685051295 0x20f21d4c4ad0af6) (w 0x12b6193841782c2 0x2352265c3270475 0xf8c0cd44cd87ca 0x13ce08680748337)) (q (w 0x150a327c1cf0981 0x11622a1c1d70446 0xe5428146a18a12 0xd4c05b80bb06ee) (w 0x104428885090666 0x2ee288849c816f 0xe563e5847102f5 0xd343e583df0221))) (q (q (w 0x9dc49941118666 0xd3449d8646869b 0x11642848333016e 0xccc17085090666) (w 0x60c46c42e18a22 0x28443a82bd0896 0x20320c1c4110a12 0x60c0e489a11472)) (q (w 0x35406b8647010a 0xf9403a807b06ae 0x3bc1be83df07c6 0x1b6c3298261049e) (w 0x1a8c037885b0f56 0x104428885090666 0xdfc36183070cde 0x4420c1c6cb05c2))))) (q (q (q (q (w 0x1d405bc0b701ce 0x17bc0a984710842 0x113405d84110a12 0x1f2a004c0090306) (w 0x24239841b016e 0x113405d84110a12 0xcc1ab40098306 0x10842398848816f)) (q (w 0x1134208850902f6 0x9dc0b188568223 0xccc088825d0c8e 0x1742004c1830012) (w 0x1742c2418381de 0xd3647c82e180ca 0x261a22cc0ef0255 0x9f413c449d870a))) (q (q (w 0x228c505427d8e76 0x1b40b981550822 0x140e36586a303a2 0x18404b80230201) (w 0x186239817a8047 0x1d204bc5f513bd 0x150a0bdc3df07c6 0xefc45545438aee)) (q (w 0x1af612887d28ba3 0x155a05dc44d0175 0xb4c14246ef93ba 0xb4e1df82f70aa6) (w 0xa14145803f04e1 0xefc17b83f48e9f 0x14e455b88368eeb 0x146439e87810412)))) (q (q (q (w 0xe3c05789ce8fa7 0x1aec33088be8fcb 0x1fbe19f806b0072 0x4c432983e51115) (w 0xddc2808ae2903f 0x9dc4aa405180a2 0x212600486c4907b 0x11123aec3d30eb9)) (q (w 0x251c142444581ae 0x180c2f581b490b3 0x17ae2bd8ad0836b 0xa64350c3330d41) (w 0x1e6403a429d853a 0x3b41ba896f04ea 0x104c199844502f6 0xd41cd429d853a))) (q (q (w 0x3b41ba4035869e 0x952209c28504c2 0x1544351485d8bea 0x4ba2a8c66f0666) (w 0x27a1b8c08906e2 0xfa407e807700b2 0x23fc4a8409f81b6 0x191c435c07711d6)) (q (w 0xdf4084810b04ea 0x2241b8809f0252 0xa7433783330d16 0x27e04f812886e3) (w 0x11140c6807915a9 0x14bc04f8085010e 0xdc403a810d0f32 0xbd433783330d16)))))) (q (q (q (q (q (w 0xc2432983070d96 0xa741bf86c30aa2 0x4a6098874c813f 0xa74199836f0305) (w 0x4ac04484f286e3 0x154632984f3825e 0xdfc36183710252 0xa1a094c66f053a)) (q (w 0x19823a6c2890232 0xc2445f82890086 0x4a407a80f30aa2 0xcfc35d809f06e2) (w 0xa741bf86c30cde 0x4a628488b4813f 0x1a2c09082250d31 0x404337437180f6))) (q (q (w 0x222c22283708aa3 0x231445f409f813e 0x154405f88f909ca 0x194c098806b0612) (w 0x1b0c3378333013e 0xc9a04fc29d06fe 0x1ec090837191fe 0x2822a8c68b088a)) (q (w 0x15462a88661810a 0x1f4c436c9770d99 0xc6c0f08550910f 0xc9c08e455180f6) (w 0x2140438125088a 0xc9c3dc411d8d16 0x2582092c1d50a46 0x8ec43a857d155a)))) (q (q (q (w 0x1a2c0928121088a 0x1b3442588488f73 0x28415e87b90452 0x1544365811d024a) (w 0x1fb4329817b00f6 0x1b0c04f83b506da 0x1a2c2a6829d06fe 0xb4094409f8cde)) (q (w 0x4240438647013a 0x1a2c090811b064e 0xdfc3ae411b888a 0x46a08ec09f0d9e) (w 0x1b3c40f868b024a 0x19bc08e86c3013e 0x1dc1f484f28237 0x1b3c1f2811b00f6))) (q (q (w 0x1b0c0988653013e 0x181a08dc66f023a 0xcf403a82c9069a 0xccc36386bb014e) (w 0x27c367850d0cde 0x142412e88b4853b 0xa741b6c647069b 0x15842b886cb060e)) (q (w 0x27c367811b0a1a 0xa76222811d0d86 0x3fa279c44506d9 0x181c27980a705c2) (w 0xa7429580750592 0x46c36386bb01b6 0xa7604f86cf0cde 0x1b2c27385710ab9))))) (q (q (q (q (w 0xa241278307116a 0xba430382e1050e 0x143436386bb0592 0x474361809f0d9e) (w 0xcf2279c2610cde 0x29c27980750a56 0x143414e837d088a 0xdb4199809f0d9e)) (q (w 0x223c351429d888a 0x28a19ec66f01b6 0x23e432982f50a46 0xe6c03787ef0226) (w 0x12c03a86a30a56 0xcf41be804f04ea 0x1434199868b053a 0x27c367866f0236))) (q (q (w 0x1e6a14ec11d0d86 0x1fbc47c865305ea 0x13c02586a300de 0x1434199833d06fa) (w 0xcf604f86cf0cde 0x9ea279c5711165 0xdb22a8c2990012 0x11142a8837d01d2)) (q (w 0x1434199829d067a 0x1b0c04f86cf0236 0xe9c1cf83e5023a 0x47436189270d9a) (w 0x1d208ec09f0d9e 0xb84303429d8376 0xdb60368132867b 0xc601882c304bd)))) (q (q (q (w 0x1f52222c0c70ec5 0xcbc51342cb8596 0x2acc2914551865a 0x5cc0aa884c8abb) (w 0xbec14384b504c2 0x29342a9475d80de 0x1d1c0934763906e 0x1e6e0f6810b040a)) (q (w 0x3f23dcc99b058d 0xb642ed47d58f9a 0x107c08c84630be2 0x1fbe12781470052) (w 0x65c47389050231 0x1cc4463481f8052 0xddc1ba850104c2 0x13743ee484981de))) (q (q (w 0xeb23eec36906c6 0x1b421d6c3b3051e 0x18ba1d9c6eb0102 0x9dc442462f8032) (w 0x51434e46eb8a26 0x40148a96828b 0x176c2de85f104aa 0x14b440e469d8bba)) (q (w 0x6f628981bc910b 0x1aa4444c0250d55 0xb1c1ff85929117 0xdf42ad823a858f) (w 0x112c16383830666 0x108c4c981630a26 0x54c24085090822 0x14243e5842315d2)))))))) (q (q (q (q (q (q (q (w 0x18bc07584110026 0xe045028384858f 0x3ac16382050a02 0xb1e31781630a26) (w 0x11fc0c681ed0379 0x144c22584a7058e 0x18bc00981630822 0x1f2c20d42c7828a)) (q (w 0x6341c0847f0903 0x13b40f68439094e 0x15cc55682050abe 0x9dc02984110a26) (w 0xb1c0a281630026 0xb1c13b83830c5e 0x142424042c78c5e 0xb0c15f87b88903))) (q (q (w 0x8e40e342bf858a 0x2952161c4a70abe 0x104411c8af50872 0x1074574823a858b) (w 0xb142088a550872 0x58c10284ed155a 0x2a3431780530a26 0x104427682bf01b2)) (q (w 0x2ab4161818d08fe 0x58c10281ed009e 0x51431780530a26 0xd3a161c62f0026) (w 0x1f2c10282c58a02 0x58c28982c30a12 0xb0e3178053058e 0x164e19483a11351)))) (q (q (q (w 0x26c2451c2091561 0x28741fb83f9073e 0x12d440686a29157 0x1e4402080430512) (w 0x1aec08080c30192 0x6d429d40c3804a 0xa1c14482510962 0x12cc40640c98916)) (q (w 0x1d640aa86a314d6 0xc9427e89fd0896 0xfac35d86c70306 0x12d61da84830a2a) (w 0x159a061c0c301fd 0x22fe28b84d712ca 0xac43ce82b31399 0x23160dc88369183))) (q (q (w 0x42c09648c78e7a 0x5165508144825b 0x1282374c56d0dd1 0xf5433f44a18ae2) (w 0x236629589f88cff 0x1db21acc33906b1 0x15dc23b476d8a0a 0x11e6287847888ef)) (q (w 0x11b2178c3e705e1 0x1444191446d88a6 0x221627b88848647 0x622451c4531145) (w 0x15dc4a5418988aa 0x1a3e4b6868e91f7 0x271247ec0c11629 0x1bc1fe49058a12))))) (q (q (q (q (w 0x88628a822087fb 0x1b320dac8af0369 0x1f7a457c6830196 0x44e29783270226) (w 0x24f2297c3cf080d 0x29da3efc56f0a56 0x101a485c21708c6 0x34317491f8ae6)) (q (w 0x24ce08681091253 0x138a082c10503c5 0x1bba0f1c8c31482 0x2aa432182970782) (w 0x1b5c1d5879c9187 0x14f249ec5db0c2e 0x11424a3c51b0712 0x3a42e0445185fe))) (q (q (w 0x25d2074c515001e 0x20437b45c181aa 0x24dc3ac494b804a 0xc4c1e8840292a3) (w 0x256e1688a9092ab 0x20da4b0c2b513d5 0x1aa24b2c2cf059a 0x10da4b6c6b70102)) (q (w 0x29ca4b7c1b30372 0xf3c202497587c2 0x15964c08564930f 0x1c324c0c4a70f4d) (w 0x4c4332467f8cfe 0x266e3a487609327 0x268629583e10ac1 0x60a4d2c14b0455)))) (q (q (q (w 0xec24d3c33907be 0x26c616889a98712 0xd1c194832b047d 0x177c08049b38696) (w 0xef446345df81f6 0x1e9446a86ca9383 0x27161fb83b50d16 0x27124e6c52311d5)) (q (w 0x1b3c08d850d023a 0x51c48c411b813e 0xc1c53782fb0982 0x1a8c4f984110a12) (w 0x265208ec66f0392 0x145c4cb491989ba 0xbfc14282b70a72 0x1b1c31d85dd074e))) (q (q (w 0xedc1dd83b50d76 0x158a4cac3bd0d9e 0xef436783b50ae2 0x56435149c58d96) (w 0x99c4e28483086e 0x5545568982938b 0x36c1da8483086e 0x1b3c133850f10be)) (q (w 0x1cc45564983877a 0x260c4ca89970662 0x1b2c42f80db138a 0x99c1ad8a7d0d9a) (w 0xef436783bb076a 0xb8417f82888e63 0x246431d863d0bba 0xef41dd83b70e62)))))) (q (q (q (q (q (w 0x27b413386bb0d8e 0xfcc3e947318cde 0x9c3ee8331117a 0x24b414385bf0c82) (w 0xff40db86070c06 0x26b421882cb05fe 0xda441884dd065a 0x1aec36387310e72)) (q (w 0x29f436682670cde 0x6d452943fd86b6 0x1aec36388c1091e 0xd6c53e86cd004a) (w 0x13741338431065a 0xb8420a82888e63 0xcc431d863d0bba 0x160c2de89f68663))) (q (q (w 0xa243de802100ba 0x1cc419882cf120e 0xcbc19686bb0d8e 0x99c21a8431036e) (w 0x56421942cf89ba 0x98c45c44158912 0x96612c83508b7b 0x101a0ecc1df03b1)) (q (w 0x13ac2b2463d95ca 0x1cc617b83f88acb 0x29aa3c2c7850455 0x1f7631b829708d6) (w 0x6d437784b114ed 0xe7c1de851913aa 0x22dc3018641074e 0x109c35d86c707f2)))) (q (q (q (w 0xe9c1cf83bd0a32 0xef41fb801f0d9a 0x1e74451853c9063 0x142449048a38a32) (w 0xda407b82889173 0x1cf445183f312b6 0x1b3441883bd1382 0x12b411d40f7803e)) (q (w 0x1a2c257811d0afa 0x275424183eb06b6 0x12b6367801f0d9a 0xe9c25680f70f11) (w 0x270439e88a3073e 0x20c4098865313aa 0x109c35d86c7077a 0x3de367801f0d9a))) (q (q (w 0x256c4b287bd0d45 0xe5a256c01f0d9a 0xae42688789070e 0x173429f878108c6) (w 0x17b411682070412 0x231c41b86430906 0x1aec363868b0dde 0x20c6365857b0a32)) (q (w 0xbec19a824f0221 0x9435f82f5072e 0x44635186c30d96 0x101c1da88310e79) (w 0x1b2c213857b0222 0x12b400f86cd0d86 0x83c05685c88223 0xd8430381e301fa))))) (q (q (q (q (w 0x28442aa845d06ba 0x9842258483106e 0x146421386bb0d8e 0x2b6208801f0d9a) (w 0x1f0446088470d39 0xa454d433580de 0x89c41b84830eba 0x1b3403781710d76)) (q (w 0x16b42db44ad803e 0x3fc07e889713fe 0x2b40aa84ad06c2 0x1424505833504d2) (w 0x1b1c16e86a300de 0x1b3428984270d76 0x12bc01286bf003e 0x2b636780f70222))) (q (q (w 0x2b8c55d84ed00c1 0x1bc143824f01de 0x1a8c34582ed04c2 0x5444904061889a) (w 0xcec23886470bde 0x269c0c1807509d6 0x104422686eb0176 0x208a07bc837076a)) (q (w 0x1db445d898f070a 0x12bc213830f0b2a 0x446208844d0dd6 0x10fc08880f70d99) (w 0x186241809f00c2 0x7340e786df0ec5 0x288c25c826104a2 0xe1418387ab0db6)))) (q (q (q (w 0x27c35f86c70d86 0x3bc4e540f780de 0x1a43668837076a 0x120c03086cb01ee) (w 0x1a8c36780ad0d82 0x1d423187b880c3 0xbe43ac838714d6 0x1f043de824f05ea)) (q (w 0x2b8c130827309da 0x144c35d86c70896 0xfac36086a30822 0x12dc53587588223) (w 0x13ac211430f85f2 0x98412784630306 0xc3c14482fb0972 0x5544068171028e))) (q (q (w 0x20dc1f583b50222 0x104435d86c701ee 0x1afc3a086a300de 0x1ef2088c6c1013e) (w 0x12d453582610962 0x1a8c35d86c70eb2 0x27c35f87410a32 0x184088848b0d82)) (q (w 0xc3e1f586cf015a 0x9842d785030269 0x40c2c980c9052e 0xc3c07783d50256) (w 0x1aec36383eb0186 0x122c3a0851900de 0x18436586a30222 0x2b4360809f0d7e))))))) (q (q (q (q (q (q (w 0x98436f40c38d9e 0xe141d287ab0fa6 0x1a8c36380c30d86 0x2b4360809f0d7e) (w 0x13c2061c6cb0d9e 0x5541fa89ff0b72 0x984129844b0dbe 0xc1c3d586db0916)) (q (w 0x1a4361838501ee 0x1b1c36580c30d9a 0x1bc20885130d76 0x27c35f80610d46) (w 0x30e36780ad0d82 0x1b342dc89650fb9 0x9441298595029e 0x1ef41438147031e))) (q (q (w 0x554130817102e6 0x12bc22684430882 0x1044030806f0186 0x1afc28986bb0d8e) (w 0x1b3c05686c1013e 0xc7420140618d46 0x30e4b2860e815b 0x1dd43c0837b0311)) (q (w 0x186030866e8193 0x1fba07bc44d08f1 0x1f040b882f90602 0x554012806f0f7a) (w 0x1b1c4d1844304c2 0x1a8c03085130d76 0x29f436686cb0822 0x2362081c6c10cde)))) (q (q (q (w 0x1b0c16181118ae6 0x9e43d5800f000e 0x3dc36586a304c2 0x1fda003c68b00c2) (w 0x1f3c3e586470a56 0x58c0b881470842 0x1bc00382ed02aa 0x1a8c2898103094a)) (q (w 0x1a2c03080f70822 0x40e33789f30a12 0x191c0f780e50409 0xb140de414f8a26) (w 0x18416387cb031f 0x1d6a007c00f0a12 0x12940a7800f07c2 0x40c50586530876))) (q (q (w 0x1a2c03080f70d96 0x3e35189f30a12 0x14243e589bb00e9 0x53e20782e480eb) (w 0x1b0c2b983d7080d 0x93c17d86db05ea 0x1e9c03a814f0846 0x51c0e487f70a56)) (q (w 0x5c4406864700e6 0x112c0aa816102c6 0x1bc2088513001e 0x29f43658a0b0ca6) (w 0x1a2c03080f70cde 0x3e35189f30a12 0x25fc0a7802b0241 0x51c0e48423081e))))) (q (q (q (q (w 0x112c0aa8171101a 0x14242088299094a 0x299203ac25d00de 0xd441ab838309f2) (w 0x53c01580a4829f 0x120c2b98850829f 0x203425d86c302aa 0xaf40a781c9023a)) (q (w 0x47633789f308c6 0x163410383251639 0x5c40aa8885103a 0x1044213814702a2) (w 0x103c08e829c829f 0x97403a814f0846 0x104428986c7001e 0x1b2c505865300de))) (q (q (w 0x3dc360866f14fa 0x27cc284868b00c2 0xaa4361400f8d46 0x10e400387ab05ce) (w 0x1a8c081800f04c2 0x18407b86cb0cde 0xdbc20440078d16 0x1b0c1e985730386)) (q (w 0x19bc13087ab0f7a 0x1a8c03080070d96 0x1d607781c2801f 0x1c081c3d30ae6) (w 0xf94533411d80c2 0x24007811d070a 0x1842798061000e 0x1e003806107ca)))) (q (q (q (w 0x1b02004c4ed0a91 0x3e13086730c0a 0x14e2030c50f0f2d 0x4761d383f50566) (w 0x21220a7c5771549 0x53c3538279870a 0xe9436681690452 0x46c22c86bf0216)) (q (w 0x1b141f5868b0a2a 0xfb44f8414f800e 0xac401286bb0d8e 0xff20b4c0070ce6) (w 0x1b1436081690f46 0x25dc3654169800e 0x5ec1d287a30d9a 0x46c0a786bf076a))) (q (q (w 0xff4362414f82d2 0xe141ba4169800e 0x224042827b053b 0x1b0408d80ef025e) (w 0xc24183865302d2 0x53c1fb83fb076a 0x2af20a7c3eb000e 0x1c097838500a2)) (q (w 0x3bc08d851507d6 0x1b2c363888680a3 0x5ec1fa86cf060e 0xaa602883b507ca) (w 0x1b141fa830707f9 0xace15486c1000e 0x143c45f896113e1 0xef40b482850d9e)))))) (q (q (q (q (q (w 0x1b3415983b507e2 0x1b0453e80250ce6 0x1b1435d86c70552 0x19ba0b4c14f000e) (w 0xfbc00386c514f2 0x882154c14f02d2 0x206c24284d7070a 0x3bc02883e50d9e)) (q (w 0xfac15486c10236 0x5a41f780070d8a 0xe94436414f829e 0x46c02886bf02f6) (w 0x1441fe86c080a3 0x1b140b4814f0d96 0xb3c39c4051800e 0x10642578407076a))) (q (q (w 0x15ec35186c50cde 0x46e00380510d86 0xe5c19c83990f31 0xf54077812b080e) (w 0x46c36086c30af6 0xdfc204411b80a2 0x1a8c42f87bd0d82 0x13740aa820501b6)) (q (w 0x120c27d8431086e 0x143c2b1827f001e 0x14436180070d8a 0x1b0422781a4801f) (w 0x1b0c003811b013e 0x15cc007409f80a2 0x1b0c04f86cf07b6 0x2732007c66f00a2)))) (q (q (q (w 0xfa450586530a9e 0x70c273852d137a 0x23641ed88250ac6 0x113c1d486cf0ae6) (w 0x1a2c00789f30d46 0x46c36580510d86 0x119c3274007800e 0x146250827c801f)) (q (w 0x138a04fc3b90dad 0x194145411b86be 0x5a615a87b4829f 0x15820bdc693064d) (w 0x21f20d2c50b0a56 0x15720e1c327024a 0x244c193409b8136 0x29643db4117822e))) (q (q (w 0x1cf42aa82d70ede 0x4b609685228443 0x1bfa154cac11035 0x18ba159c70d004a) (w 0x1faa161c0d701aa 0x139c57542c78196 0x130c57a42cf89da 0xb9e1e7879885cb)) (q (w 0xc3e04080250df9 0x2ae219ac2191135 0xf8c0c1435f864a 0x4ac1778126872f) (w 0xe660f4882a85df 0x1c021d4c3d30d91 0x1c02181c6850606 0x26fa1ebc70f004a))))) (q (q (q (q (w 0x13d43cd43e988c6 0x5a419487b687fb 0x14f40cc83470696 0x1b92204c5190f7e) (w 0x8a4472440f90aa 0x11bc2a184d48833 0x20da21cc577089a 0x7fa21dc3bf0926)) (q (w 0x119e10d8a77032e 0x75c29f83271081 0x11e64a5870488df 0x1cf2249ca710e05) (w 0x31c15244ad8e3e 0x7ec0608a20854b 0xb8e171831e896b 0x3218fc2d11011))) (q (q (w 0xf340d244c384b6 0x1ffc2548018834b 0x31c0608784879b 0xa5c27ac5df09ab) (w 0xfe450e839f05ee 0xb74496450387ee 0x281c03e89348a57 0x24b22a1c2e7001a)) (q (w 0x964006454f95de 0x82e403820a84b3 0x25322c1c58311ed 0x26a41fc44a5894a) (w 0x5c00989288b1b 0x165628f87588b27 0x1b5a2d6c5270555 0x2e412345b98916)))) (q (q (q (w 0xe6e1a7893b0736 0x1d322e4c7ab0e65 0xeac44c45df84d2 0x86c53d853a8bdf) (w 0x191e18887688c0b 0xd4a329c07b0ed1 0xd62938507006a 0x19be32887cd15b9)) (q (w 0x19ce19c83df15e1 0x1da2345c4850ead 0x17ae4c385eb1332 0x222a34ec46513bd) (w 0x2352353c9270462 0x160235dc50d0d12 0x1afe1f2858181ce 0x1aa4360c0d70699))) (q (q (w 0x1dec1ba46c3874a 0x1944011866c8d8b 0x248c0978083010a 0x3ea011c01b0c12) (w 0x8c336871509aa 0x1a941dd82970ffa 0xe241f783ed0d62 0xe943548007074e)) (q (w 0x8e1da813b0d6e 0x4bc02786c30c11 0xccc07786bf0306 0x4ec35b83a50d52) (w 0xed401186ab0107 0x26e04d81248047 0x13561e6823b01d6 0xc9c11984a7082d))))))))) (q (q (q (q (q (q (q (q (w 0x19b453c86af09aa 0x248c08b44a78d12 0x8dc04380a111d6 0x194a11bc689064e) (w 0x4bc2ae80a107ce 0x8dc1e680eb010a 0x213211bc1bb0d12 0x27443a86af0096)) (q (w 0x1da4336807b14f2 0x4bc2ae83e70ab6 0x1a241e680eb010a 0x153a2adc1bb0a1e) (w 0x36c491866d0036 0x1ad22a7c6b10d4a 0x1da418d8235094e 0x75404383e70142))) (q (q (w 0x894193811710c6 0x129a0eac1bb0d12 0x75445286b50ab6 0xe9c2a783a50d52) (w 0x8c35386b7073e 0x19443f6866c83ab 0x20a011c02303aa 0x8e01186ab07ca)) (q (w 0xe14065835f0ea5 0x21430486c10d52 0x1c33687af0ca2 0x235435f812f0d6a) (w 0xfac34483e501de 0x1da2041c0230a1e 0x1ba409d83dd15f2 0x20c35b856d0a4a)))) (q (q (q (w 0xf3209dc8890107 0x24320eac07b10ea 0x1ec1b8435f87ce 0x4c417a865111ca) (w 0xed43b483f707ea 0x1a242b888d50942 0x2841b984d486e3 0x1a2403d8125046e)) (q (w 0x1824491822e846f 0xaec1c1835101ae 0xc1c1fa83b5046e 0xd52117c7fd07d6) (w 0xb42b384e709f2 0x23ac04e838305c6 0x4b449180d700ee 0x1da41f3808906be))) (q (q (w 0x1ad43d78651045e 0x1aa433681bb06e2 0x143c01180830276 0x8e35c868907d6) (w 0x218c04388f51245 0x148c11d8225064e 0x14b41ed88d90d12 0x8c35685731052)) (q (w 0xe02016c6b90a1e 0x7240c1823b120a 0x1f3414484bf04c2 0x1da456982bb057a) (w 0xb420382f512f2 0x13dc27c85630906 0x15cc46c882907b6 0x1ab435c850f0cda))))) (q (q (q (q (w 0x31c07e402d8046 0x99c4e3408380ca 0xf6c27986af080e 0xb435a86b90ae6) (w 0x1f34356837f0d56 0x1a1a09dc0230cda 0x250c09d422f89ce 0x1ad435c80230d5a)) (q (w 0x1ab42b985eb005a 0xb435a86b90046 0x1aac1e986ba8277 0x1ab409d86a9004a) (w 0xb435a86b90046 0xb607386088047 0x255c23a878f0ed1 0x1eda073c4af125e))) (q (q (w 0x4ee3dd819902d2 0x270408e837b0edd 0x1ac435286ab0fea 0x14e429e81990a9a) (w 0x182211bc0230a32 0x228425f42e38ffa 0x9844ef4355891a 0xe9435483330306)) (q (w 0xed418383fb01c2 0x17d447783b9077e 0x40417080b10166 0x3ec35286b111e2) (w 0x2b52070c54d0fea 0x1da4304849d01ae 0x29404e831b010a 0x38435a81df11a2)))) (q (q (q (w 0x29c28a869900f2 0x16417087cd01b6 0xfac344810101f6 0x23c42a687f5076a) (w 0x21aa053c6b10d4a 0x1ff434c8609030a 0xb7c175866f0d12 0xf8c0c1826104ea)) (q (w 0x23ac03940e18666 0x12c57041858146 0x118403c87e9013a 0x11845708184813b) (w 0xd04086812684eb 0x12c02980a30636 0x118433781e104ea 0x14c13a404b84c2))) (q (q (w 0x288c23081c9025e 0x98415483b50cde 0x1abc02586b5090a 0xcc304404b8046) (w 0x108c090811f0172 0x14143b4847b00f6 0xe9435b878f0452 0x29a019c30707ea)) (q (w 0x90c51f834707de 0xcc1dc83bf052e 0x944129805d0822 0xc1c1428289049e) (w 0x1ac401286ab0cde 0x1e72019c0230d4a 0xe94460892b11ae 0x28e1df83b90a32)))))) (q (q (q (q (q (w 0x1adc05cc50511f5 0x1ac4352844d0146 0x245a13ac6b50046 0x120c3d940e781ce) (w 0x10e435b88370f3a 0x113407383f505ea 0xcc35a81e104ea 0x94355827304ee)) (q (w 0x8c025866f0d12 0xe1c240403384c2 0x1a943db844d0822 0x39e35a84630d62) (w 0x1bc441b81b90191 0x66407340c98772 0x1dd4460879d0f02 0x98401180330d52))) (q (q (w 0x32411b82730096 0x6640258775084e 0x326011879d0f02 0xc1c34e89e307e9) (w 0x1a94460879d0192 0xcc01182610d62 0x39e11483cc8193 0x78423b849f082d)) (q (w 0x9dc07382378d6a 0x1adc4b685070d56 0x12c33786890192 0x32601986a904c2) (w 0x141c3378689046d 0x9dc07386a90d6e 0x19bc35b896d0d56 0xcc35482610096)))) (q (q (q (w 0x70c077811681cf 0x14aa11bc277079a 0x19411b86ab0fea 0x1a94183828900b2) (w 0x19bc2a686890d62 0x98415880330d52 0x39c1cf804b0046 0x25944d642378192)) (q (w 0x27544e083690f12 0x1ac435286ab0fea 0x18ec37742758a9a 0xaa617b83ed0bba) (w 0xbae3ff84a90c11 0x70c03b802d022d 0xa2402c868905d6 0x8dc13a82770552))) (q (q (w 0xac40738519073e 0x19bc01986a90192 0x1a94011804b084e 0x287a016c2610d62) (w 0x14741cc404b81ae 0xf44188895880b3 0x39e1dd87308193 0x1da208bc25706a1)) (q (w 0xf8c3b441c387be 0x95e1cf83f6846f 0xb8213ac4e10c09 0x21449942a993da) (w 0x2a04095812f1512 0x1ec3448a2a8563 0x11c55981d88683 0x182404280570142))))) (q (q (q (q (w 0x23fc1a080d701aa 0x21fa023c07b0d12 0x14241ca405789ce 0x36c1e78a728143) (w 0x2564503864683b3 0xed44cd43418af6 0x8c35286b50682 0x2584134869a86e3)) (q (w 0x146418589310512 0x17cc2ef844486e7 0xdc41b981350b52 0x1a9407e80c70182) (w 0xdce012802307d6 0x12341e0845d052d 0x53419085cf118e 0x37438a858b0b6e))) (q (q (w 0xe5628c880701be 0x177418585a90269 0x22741e0845d097e 0x146416e88c7091a) (w 0xd844608a1287bb 0x6042f4822d0e7a 0x17340f3884e8303 0x4041ee81810432)) (q (w 0xb74403839500ca 0x31c06f80dd0a32 0x1ac43528007072a 0x1dca0c0c02305ba) (w 0xe56460836913d2 0xf76246889d097d 0x201c10c81e70969 0x41c05a43f78a32)))) (q (q (q (w 0xf041ae81e90182 0x173c34785850b4a 0xa041ee83f70b96 0x17428c8807072a) (w 0x1be205ac2dd1292 0x21a2083c72b0102 0x23fc1114197832e 0x14bc4cf862300f6)) (q (w 0x1a4418e8575157e 0xe562bc84068447 0x16c420bc3190ad5 0x1bda1cac39507fe) (w 0x1c04379801f122a 0xffe1da83db07aa 0xe5611186fd072a 0xffe11183ff0df9))) (q (q (w 0x7c37b861f0561 0x1e3c3bc86f3064a 0xffc2018417021a 0x3a111c223072a) (w 0xac63b7893d060e 0xe560b483010515 0x15440f180b106cd 0xa04141858512de)) (q (w 0x29641ee80d308ba 0xb7428c817d091a 0x1bc338806700be 0xa0e037867c82fb) (w 0x1bb416d860b0731 0x117418084850c9e 0xa0c06982b10b0a 0x14640be86d714ee))))))) (q (q (q (q (q (q (w 0x19c4033805f05ba 0x2c452b417d80de 0x3c2e785cb0b16 0x245446383650502) (w 0xa5419683c106c6 0x19c02f851902fa 0x1f220bec06f0ce2 0x5d2141c34909c2)) (q (w 0x16b42a2417583a2 0xe042bc850513b6 0x8a42bc854708f6 0xd9616b87588563) (w 0xd9e06686dd03fd 0x24dc1e2859d01c5 0xe6639e887b05ae 0x1aac0e4814b14dd))) (q (q (w 0xd9c10b85730476 0x36403f43ff8de6 0xb24084810d11be 0x24dc1e2812b0f62) (w 0x6ac0dc8837076a 0x166c2d085c70c52 0xffc1eb839901c6 0xfac1b382170432)) (q (w 0xacc06d86930e0e 0x4001801b0562 0x6e33b86f3019a 0x12fc17a83810e89) (w 0x7242b9895f0906 0x165c0b0870480ff 0x79426f8649133a 0x85c19381fb0356)))) (q (q (q (w 0x1a4c383807f0476 0x32c00d80db0daa 0x1d1200dc6f30ae6 0x253c46f8381062e) (w 0x15cc46c801b0e16 0xc5c1e788de8037 0x15ec4f7840b13b6 0x6d203fc70b0702)) (q (w 0x10c4d9864b0742 0xed41ee828912b6 0xe04205840505ea 0x1b54383874100de) (w 0x1aac28c86f30196 0xf5c03f82b10566 0x2544425401b8036 0x28f415f8afe81b3))) (q (q (w 0x282c22588df0cb2 0x13b4280820105ce 0x104428984af09f6 0x12cc535820a8403) (w 0x804102815502e6 0x120c24687c50472 0x1c142898951106e 0x28bc06d801b01b2)) (q (w 0x1b5438383eb00de 0x119c28c87410702 0xac415986f30196 0x1ef4355401b8d56) (w 0xacc00d896512b6 0x1d7c1eb401b8562 0x1c33b83810036 0x554160841e8037))))) (q (q (q (q (w 0x118c25f828909d2 0x282c0b9824f028e 0x20e40ba88110616 0x36625781d100da) (w 0x146453581a70415 0x7460a481fe82eb 0x39607580e50c61 0x234a00dc01b00fd)) (q (w 0x281a03fc3270466 0x23644a788df07b6 0x219c53b42018af6 0xafa105c2170466) (w 0x14fc085811f042a 0x120c105823b059e 0x281c18b83b5106e 0x15ec34980690e1a))) (q (q (w 0x10bc3a642158e1e 0xb242fc8643092a 0x52c0a488df05b6 0x29bc0b982070226) (w 0x8ec0e4853f03ae 0x20dc0dc84830416 0x1c1c4ac83b50e7a 0x1bc034870d067e)) (q (w 0x1c3c2bd86ab0cee 0x6c3498201042a 0x26dc3db41d78e16 0x5a41c38a2d0f3a) (w 0x1ef417d88df12b6 0x8540eb82f50622 0x1aac100870f0a32 0x1b5438383eb0cee)))) (q (q (q (w 0x1c3400d870b067e 0x2c2a0ebc00700d2 0x227417e4201818e 0x69c25d845b0412) (w 0x117441b887b14ee 0x52c4ec420b8a32 0xdfc3504215948a 0xac628688e08467)) (q (w 0xa7c1d3839f0f6d 0xafe28c853d0a76 0x86c0b7819314ed 0x287430342c18292) (w 0xb3e06380f30b0a 0xb9e37f867f0e31 0x1a433c880d0d59 0x1adc406868285fb))) (q (q (w 0x13b44e442fd85fa 0xbf21b3c1e509f6 0xcf20d7c1af0366 0xa141d0832b05f2) (w 0xbf61a58349050e 0xcf62c285ab0269 0x1c2a1c0c149155d 0xae423543999416)) (q (w 0x27e1ee809e8743 0x8643ce877507ea 0xffe28c83070f02 0xe860bc83a1030d) (w 0x10e62b8817b0475 0xc6c4bc83e111bd 0x14b40bd883e87c3 0x1a4c21c853f03da)))))) (q (q (q (q (q (w 0x19dc3f6865882f7 0x85c3ca807e83db 0x15c434988e507c2 0x24fc1da870303da) (w 0x5ec251855f0a2e 0x143c385857103ae 0x5ec251838d0e1a 0x192203fc70b0ae2)) (q (w 0x5240a584df082a 0x275a0bdc1ff03f6 0x264c34141d7839a 0x14e029898a83db) (w 0x121c136881506c5 0x944b643638776 0x2860508768871b 0x30a056c0ad0fa9))) (q (q (w 0x93c143828500d6 0x230405680bf06a2 0x1ae401a82610d6e 0x1f7c1ac83cb1042) (w 0x1a9434486b1070e 0x1444257866d07d6 0x100201ac33306fe 0x30e18b837f0af6)) (q (w 0xccc05580350141 0x1ca201ac0db06fe 0x30c3b440a18622 0x1592050c3d50142) (w 0x2b405f835309ca 0xd405082a30796 0x19b41bf833301b6 0xd3c1278858806b)))) (q (q (q (w 0xdd41bb826109ca 0xd41bf83330143 0x93c209403587aa 0x1394277834f0736) (w 0x259c02540ab8666 0xbd418c85930156 0xccc34487d50e52 0x12e1ea80bf06fe)) (q (w 0xf5402580db0141 0xd4336837f0666 0xd61bf83331282 0x12e199837f1281) (w 0x1f5406d839106e9 0x2fc1e8829912aa 0x12c01a837f0cda 0x2862b7894e806b))) (q (q (w 0xdc405a837301fd 0xe3404180230d62 0x35c491812a8157 0x2b61e78803021a) (w 0x8ec1ec83fd0a7d 0x1ad42bd834111ca 0x2b405580db0302 0xe341f58689000e)) (q (w 0x85c33680350d56 0x230c2f6822c8157 0x6041e3893c815b 0x1a941c68023015a) (w 0x2d613382630d62 0x2d4061c9471459 0x29dc28c853d0572 0xe3433680230156))))) (q (q (q (q (w 0x1ac4352833f07d6 0x2d601a86ab04c6 0x1a944a3835d03c5 0x8c28c853d0572) (w 0x190458481fa8303 0xfac35286ef000e 0xfdc35142998046 0xae410781810532)) (q (w 0x2ac53b85190a7a 0x1a941c6866d0046 0x1aac134826704c6 0x30c4634181806a) (w 0xfac19f82630d62 0x29dc28c853d0572 0x1aac1c680230156 0x60405a86a5006a))) (q (q (w 0x1a94358897a816b 0x30e01183eb067e 0x60611685e50c2d 0xae406188c70756) (w 0x2a2c19f83eb14ee 0x1464055853d016a 0xd4355838d0046 0x1ac416e8a2c8533)) (q (w 0xae41f5833f0d4a 0x2ac29e8a8b14ee 0x1aac1c680230a32 0x204c26842a3806a) (w 0x28b429f81d90592 0x20dc1b482070906 0x1ad42bd80c30532 0x1a2405a8a8b0546)))) (q (q (q (w 0x146429e82b908c6 0xe3401180ab14ee 0xcfc1f580350d56 0x30a05ac6b10d4a) (w 0xae405a873d128e 0x14640558a770a7a 0xd4355838d0046 0x8b41908006806b)) (q (w 0xb842f386db0052 0xe7c30385dd125a 0x270435286b11506 0x146408e873d044e) (w 0xe3401a86ad077a 0x228c10c853c8157 0x2ac3c4839f015a 0x275435286b104ce))) (q (q (w 0x146408e873d1382 0x1ab41c6895b077a 0xb3c0fd40ab806a 0xbdc4d640ad836a) (w 0xcb406f8007015a 0x2ac3c5836909c2 0x14641de8227023a 0x1ab41c686a50d62)) (q (w 0xfc11540ab806a 0x2ae0558022815b 0x8a023c31b008d 0x2ac33640b58a9a) (w 0x118403c89b88157 0x2fc0978121009e 0xed4053837d0f62 0x6e441b851501de)))))))) (q (q (q (q (q (q (w 0x1a240d58327074e 0xa5c16d8221009f 0x1a9428c88b7074e 0xb8a061c6b1073e) (w 0x304115834d0072 0x30c23380bf018e 0x14f41d3839f052e 0x2ac355833314ee)) (q (w 0x146445b86b10d4a 0x30e01180350d5a 0x1f9424881f303c5 0x13c39e8555014e) (w 0x22dc35586a50d62 0x11ac3ce404f8a32 0x1dbc319804f0f4a 0xcfc35286b10bb6))) (q (q (w 0x22dc05586ab0666 0x86c01a86ad0a32 0x29e1dc8256809f 0x30c05387f9009d) (w 0x13e01a86ad0046 0x4741da802d0305 0x146405586ab0666 0x29e01a86ad0046)) (q (w 0x162447788c50de1 0x1dd431986350f6e 0x4ba061c53708d6 0x3b404282c90386) (w 0xe7c1f782eb036a 0x1aac01a86ad0d4a 0x1da20e1c2170156 0x6d41c380e181c2)))) (q (q (q (w 0x1dd405586ab0d4a 0x60a0dac0350d5a 0x11c0e181b5076a 0x194405586ab0666) (w 0xd4356802d0262 0x14dc0d3876e836b 0xffc18383dd073e 0x1a9435881b50d6a)) (q (w 0x86c28c80350d5a 0x29e0278023014e 0xbca0dac3df046d 0x1da40448315005a) (w 0x1aac0da80350d5a 0x43422c41c38156 0x11c0da81c303b3 0x120c0dc85b90d6a))) (q (q (w 0xe7c1f788370e7a 0x19440538a770a7a 0x2ac355804f0262 0xd435680230a32) (w 0x434070404f8d4a 0x1ab402381b508b2 0x11e05586ab006a 0x1ad43d1830712e5)) (q (w 0x1aac3f68651008e 0x8640f381fb0156 0x23c2023c0350d5a 0xe9c06380470b6a) (w 0x79c190853d03f6 0x1ac402781790432 0x146401a86ad0d4a 0x30a023c66d0046))))) (q (q (q (q (w 0x11c351404f8332 0x11c49386b6808f 0x30e11487fe814f 0x38605586c10d55) (w 0x11ec429836715c5 0xed40da87a303aa 0x1a24042855d025e 0x1ab418382290a0e)) (q (w 0x11c35b866d006a 0x2ae05586ab01da 0x1f8c52e83b90ba1 0x4c43f687af14ea) (w 0x1a9435886510f9a 0x12a430480390156 0x38433680350d5a 0x1ae402386b70452))) (q (q (w 0x1daa01ac007014e 0x8a401a86b5125e 0x87201ac0470d6e 0x1a4356868b08c6) (w 0x1adc282881b0a2e 0x32457b40479096 0x222a053c66912ee 0x1f52055c0350192)) (q (w 0x8fc2718a3f0162 0x9ac2148243052e 0xa2c144825304a2 0xc743b487cd070e) (w 0x1a9435882f5062e 0x2562064c0350d52 0x19b405580c907aa 0x1adc28c8837091e)))) (q (q (q (w 0x11c35a888b014e 0xebc35a40a7806a 0x474104804e8193 0x1cf449583a50f3a) (w 0xebc35b404f8a32 0x1ad405386ad009e 0x1aa435286b1008e 0x236a023c023006a)) (q (w 0x29e50a876f1596 0xdec29b88810b71 0x12342458175014e 0x32c41b874108ce) (w 0x29c03486b6814f 0x19b435286b1000e 0x2d435c80350d52 0x48c3bb40a78d6a))) (q (q (w 0x11ec03d8549023e 0x8a45338505036a 0xfd432883a50d6e 0xe1418387ad005a) (w 0x1ad444580a70d5a 0xb633680350d52 0x1abc016844d0171 0x13c01140a7808e)) (q (w 0xd435486a50d62 0x941ea86aa8173 0x1aca070c0350d52 0x120c220844306de) (w 0x1014203831d106e 0x144420880230af6 0x9435580bb01c2 0x1adc25780b90d5a)))))) (w 0x1aa4016844d014e 0xb602386af006a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(3,52),(4,1139548160517439667),(6,119860593524869),(7,563012081197359145),(9,119860593524871),(11,119860593524883),(12,80273342496881),(13,123709421158486),(15,16980435031),(17,1032232),(18,712789),(22,770088),(24,14228693133),(25,896269657865256985),(26,1744936),(37,123709488275604),(39,314474553042897654390150832194),(40,140203907670230),(41,135253286338695),(42,139649050722388),(43,138004548583588),(44,4612127419023585878035),(45,391835709717291015),(48,9408839359179432673350),(49,238713322386694149),(52,2072801),(58,1153061708447334615),(63,140202094755926),(64,16980287575),(65,29138736037893),(71,77380144799411771765276822),(75,1787975236923785286),(76,15436857559),(77,97317651923089),(78,1035937327514755217),(79,172884214058004657791098390959241954869306),(80,140203907621071),(81,2576175538527417584764665373179970),(85,132506252337192),(86,15089756444153048276996),(90,2089000),(91,9002970490152766709893),(93,132506655056079),(97,139102516289669),(100,16979460136),(103,1918569481602930360324),(104,3099161102320341663748),(105,8032148673972105493696688343695401),(108,135247513853969),(114,117657878691926),(115,53332153065504),(116,8486502191235264528531),(123,140203907670178),(129,140203840512215),(130,85233956170207278378991634),(131,68176902283348),(136,17114603739),(137,120409074024610),(139,118761551667348),(140,1459212464192790532),(141,4501446954582133850135),(146,97317651882124),(148,118211795779732),(150,999896434928132238),(155,47833319546887),(156,68725651152941),(157,11419342039569402678664148703043545189478358753305),(158,26643054691),(162,16980148387),(166,1315075283132653572),(167,43985028718597),(169,11544076420),(174,32038674249289998237229062),(175,8560329672983143260247),(178,126455515504774),(179,283753167957860360),(180,68727664648261),(186,21104030014093089727869058983903273006),(189,2292174759633242354063866371145734),(190,314474553079705566995408035849),(192,191869007380526),(193,122060220809414),(194,936845489248256134),(195,68726724976693),(196,33854018585804027250196524),(198,102266259734690),(199,9003051558245735366791),(202,508960090381574231),(203,4685981958108189401125),(205,122609976647877),(206,17181810861),(207,29140346839060),(208,21442624430087),(209,15906152580),(210,1153061707843379419),(211,572024230469533775),(212,1099002567047094420),(215,68176163889199),(221,17114554581),(222,15503605895),(226,9076838540038198648975),(232,270245117720600596),(234,64382863906322722646532209),(235,508963388110790697),(236,14899962071),(241,302088200514816231442559287346),(245,1751951388109856789),(246,1134986279256858657),(248,876630),(256,238718270792998917),(257,88859811116179601865359365),(261,38388006967750141965844546),(265,118761551593493),(266,10323037393357644022820088854518409713798009364498),(273,1139534415011127380),(277,1842008532686258180),(279,138003005079700),(280,17114833111),(281,1013429777355940046),(286,80273342496835),(287,32039855016569794759639046),(288,32039855025575894637199399),(289,32039670540121858879045636),(290,26106183779),(291,887298196832829572),(292,896305396087570564),(293,950348591616016516),(294,124804368744580),(298,1459212463857246212),(300,8043753310768690528389),(303,116561924366468),(311,495452589698260999),(312,12027736550504854511622),(314,563017029201076269),(316,74357203047562045127770215),(317,126457663250566),(318,1148550411634524366),(319,140754603163870),(321,3136252766444759228436),(329,414377898989232148),(331,15053020595190753755202),(333,923326993851793540),(334,8265141262350884061334),(335,572024229798355023),(336,932334193106534532),(338,2150158270771006118239077379776518),(339,986377388634980484),(340,14647178713120188342281),(341,981902380739707084),(344,9408839394920943370390),(345,138552828133500),(351,2576175538527417611787361373880364),(352,4686035973815725793318),(353,131955690741894),(354,1098997070629994675),(355,4612122914324513988633),(357,56630687965263),(361,572024229395554372),(362,38387453479846891496267846),(364,563009333156831302),(365,1842030525603495980),(366,69826572378191),(368,1787965337627672585),(370,9003096606887668105393),(371,1134975282261442644),(374,127558852591782),(375,13892796566),(376,140202162643094),(381,43985028849689),(382,20771479608893503959267709070445060116),(385,9371900821838244265992),(386,62129789599789),(390,508967237542346769),(391,139104327958615),(399,311992929939422362203088019522),(400,68723436593188),(401,8523395679932774629508),(403,12685000866),(408,171520924371703910905134321813794618286098),(410,68725651234869),(414,29016654789597514235428868),(424,118761551593620),(426,572019281391910959),(431,140201625305233),(433,508963389251969103),(434,274854728797776962301364633666),(438,1297059234885861385),(442,999917878962077846),(445,69825297096763),(448,490921499461754888),(458,563017031214538760),(459,118211594543302),(460,9003092089534345977873),(464,13429792697192867651637),(468,77380661380305078736748706),(470,1567320846489067604),(471,2072817),(472,307041169708493863709275947074),(473,68175560081475),(486,959370084454809713),(491,139652339761278),(494,572024230469304367),(500,127550664253477),(507,2576175538828173128982547298197510),(511,38388006967742994066194485),(516,2576175538527417562241169208393748),(519,17614360203194986275473738957488185362),(522,508963389318750249),(523,8302016734450324480084),(524,140754468872337),(527,129757942939812),(530,32989308690452),(541,572025878662996015),(546,14499438108649850052614),(547,8892371083906732310692),(548,14647106646730057334788),(552,53332018831392),(555,7181492294),(556,14899929242),(557,68726725271643),(558,563017031214809165),(559,6375989316),(560,15436669071),(563,572025875709927444),(564,238717171549937702),(566,4575283464424686731308),(567,132503030743188),(572,139103657705574),(576,8707908162163903733966),(585,139103255052384),(587,311994441502579288907440308268),(588,131949919002691),(592,17114734799),(594,1153061707843379407),(596,14295728275),(597,1080995317645164718),(598,38388006936216145125294124),(606,4169450593401734242312),(609,119860593467525),(613,140749300940962),(614,1148553161084690594),(615,262472306053458114634186285122),(632,123314344747336099095494722),(633,140203907670238),(634,123615875086331373792002073),(641,20771337609746078179342376382230691865),(657,102266460979345),(660,1130516766235164815),(666,563017579627978772),(671,132503634845858),(672,4686022459718040338440),(673,5192915901400552931151704545722501),(677,382838957232504857),(684,67625804152854),(689,140754603065566),(692,69825095983126),(703,1751936540138848260),(704,14899929235),(705,252565762797351157964002607108),(706,1787965337157812228),(707,414377898519330841),(708,1751958533056086060),(709,1823994134176776196),(710,20605184110272661353157096541172285472),(711,9076897086833690337467),(713,131956026753228),(714,2576170584953502769928000296812610),(715,56631425687559),(716,3186967),(719,1098998720098902164),(727,3350817),(729,3219749),(733,3186983),(734,53332153065480),(735,3252519),(736,134154915848339),(737,30830043577577798159613956),(738,15053115172981817532478),(739,1769972931565568044),(740,76171181631376703397109785),(741,1783483730447679532),(743,1819512527466643500),(745,33853833920188962826453008),(747,2662705),(748,3350833),(749,14352044320389790793794),(750,14499618272979467206722),(751,11953882019111395975172),(752,14610330271413866733609),(753,3350845),(758,3350847),(759,105181158474429108314603596),(761,3219781),(762,3252549),(763,3318085),(765,9003024536098215444676),(767,3252551),(769,14942340130748496445506),(770,563017027187785773),(771,14610298737421724516418),(772,80273342496808),(773,27381252195),(774,27112816739),(775,2271892347914856037619194541916176),(776,906210194089666827543739220009),(777,3187055),(778,3318109),(781,56631425810439),(782,3318111),(786,80273342496875),(787,954843394345042004),(789,1134987379439861884),(790,1143994578694602878),(791,131951194325124),(792,963850593599782998),(796,1035908187637710950),(798,9445746390011571003474),(799,80273342496792),(802,1008886589873487968),(804,2150098844208105591415719610859524),(805,2150098844208105591415721020260358),(807,508966136889843753),(810,9445818464106941522125),(816,936845489248239751),(825,137453652074683),(831,1135030815450693718),(838,118761551708181),(842,9298240007362243960954),(844,999917326320287889),(847,1153045214027899014),(862,53332018872397),(864,14430150789),(866,8265141262350816952470),(873,73752333976052207662530630),(875,309519165997544756919495245870),(877,62128917086216),(880,62125561405457),(881,69827377356839),(882,2150190453584585897409895756611588),(884,17114833103),(888,69825498669118),(893,572019281995743291),(900,140752589619415),(906,15089828501747556081668),(911,477416199010238508),(918,14497259653),(924,56631157776466),(925,140203907670214),(926,69827377741886),(927,16107004001),(928,68727060734029),(929,572025879736860751),(931,113260906021007),(932,56631157776406),(933,108314513014917),(934,1459212463454093316),(935,12027736550504988786756),(936,51682885394454),(937,9408839395470833500310),(938,1067469668241768532),(939,62129789829217),(940,262472306053458114634320543810),(941,14899355783),(944,314470623664994976676175855620),(946,1148557009576886460),(947,119688268305299409180672066),(948,119860593524776),(950,139104396042429),(951,262470492037476332793191841836),(952,139104395894946),(954,69825498677327),(955,1130522268155822230),(958,572019281996005438),(959,140202833264782),(960,69827377725500),(961,73753330478607133639844046),(963,2535563671855190409825249164050436),(965,572010484829143110),(966,9664012297),(967,16980336855),(968,3173137230899041058820),(969,262470492258846274375257702404),(973,1107998770581389456),(974,69827377856604),(975,62128917299292),(976,1099005867595431973),(977,62128917299232),(978,62128917282848),(980,508960088904769543),(981,508960088904769561),(984,999894786331918486),(987,277331515939624790701357154348),(988,9003074081741094887620),(990,43985163067417),(991,563009333223923732),(992,38487470710809),(993,563003285440069692),(995,382843355278901273),(996,382835108740366361),(997,119861063303365),(998,9663881225),(999,1044959372659425413),(1000,69825297104947),(1003,67627347927078),(1004,477416199211565100),(1005,441397847553171506),(1008,108099036849946628),(1011,391850002898657289),(1014,53332622385169),(1016,1098995421161226261),(1017,73752334255331457840357426),(1020,68725986926624),(1021,16949604221003732905445971806512021510),(1022,1745043),(1024,72543814246061062355009672),(1026,9076811516241478590614),(1027,563017031214342189),(1028,311992929939422362203222278210),(1029,314470321470415540720478142508),(1030,26391030841369),(1031,572019281593229374),(1035,495452589698629654),(1036,62127104794641),(1037,572024230469492830),(1039,4132561611055247695909),(1042,140204511600855),(1043,131948912222229),(1046,1144032512986611838),(1047,37480722203628425615786028),(1049,130857454854319),(1050,67627347927110),(1051,69827377872990),(1053,7822266245356387876948),(1054,8523368657784918950023),(1057,1099002567047020653),(1058,1080981565830127687),(1061,572025879736934494),(1065,73752408055754778074095637),(1067,1085494518219325606),(1069,9003092034008606122001),(1070,1787975236655292420),(1071,56630687973398),(1072,60480052453414),(1073,999893686149103761),(1074,562979093835259945),(1079,76473560948479821878239326),(1080,1080943078694789144),(1081,1148550411634221218),(1083,4575269945379467411500),(1084,1099008067021078627),(1085,69827377872958),(1089,53332421550148),(1092,14361993256),(1094,7584178256),(1095,22542136057878),(1096,572019282331623504),(1097,16912310332),(1098,1139506374109200529),(1102,69827176046639),(1103,68725986992195),(1107,26391030702085),(1108,1135029716073300092),(1109,2535563673064706714421764238442528),(1110,11732701255109542625326),(1111,138546787295253),(1112,141295700902000),(1113,1153061708514517214),(1114,1098996520874180756),(1116,1085497268072259748),(1118,22542136057876),(1119,9408947485154250383430),(1120,69827377602630),(1123,69827377741871),(1124,252559716803036370987714134020),(1125,572024229395554366),(1126,1144011620587798544),(1127,69826370846779),(1130,1148553161084747938),(1134,1085495069049110703),(1137,17181941936),(1139,1639371844329447468),(1140,999917878961684551),(1142,463893304023654407),(1143,122408425186410819356295234),(1144,119688342092277903713206338),(1145,1004420928631717972),(1148,609133602644441458769033109512),(1149,139104597450984),(1150,29139474259987),(1152,53331616104480),(1153,56631426015279),(1156,463918594938707993),(1157,130304812507261),(1159,16040648871),(1160,1148557009576845474),(1165,74357424381469331744276614),(1166,62129319985231),(1167,140202833854672),(1170,9076770979996407218326),(1171,17114833109),(1173,563017030140862524),(1174,2150168177918503742550628370685956),(1179,52232909922324),(1180,5704802357),(1186,131406605639767),(1187,68725852823612),(1192,2150173131189781296628164591108116),(1193,548872),(1196,132506252460240),(1197,69827377619015),(1198,548905),(1199,140754603065569),(1201,9076770979996205965462),(1202,69827377635407),(1204,9076838537839242788999),(1205,9076770979996205637767),(1207,56629546967087),(1208,572025879736934462),(1210,17114554518),(1214,508950742452011053),(1216,9408970012505484394658),(1218,1108005919353659542),(1220,1099005867595432068),(1222,140752589668433),(1223,139104395993276),(1224,118209446723734),(1227,140204511707358),(1230,140199679279254),(1232,140754603131099),(1234,123615100264526885496700934),(1237,563017031214538822),(1239,16980517100),(1240,307041169782294350802862006338),(1241,3911124121526621863942),(1242,170161456337575601869779096912309474443270),(1243,563017029805056045),(1244,571993285661066193087746924678),(1248,572025878663061551),(1249,436871705521192977),(1256,77380660758736853313044502),(1257,14647097636781151133702),(1258,572025879535558743),(1263,1459212464125739078),(1264,17114833134),(1266,9003074085040837787852),(1267,1139534415213011092),(1270,56630687506451),(1271,1153045214564892884),(1272,2150175607069896756374361692749890),(1274,54432000286740),(1277,311992929976338370547801489474),(1278,563017029335531597),(1280,50583239294995),(1281,563012082338611285),(1282,9408852905719624155286),(1283,1153054010859307213),(1284,62127776063527),(1285,1099010258057371665),(1286,307043285955867485617433182274),(1287,14757823148216879308818),(1289,2576128491667288936085707345477676),(1290,382838957635182617),(1292,572019281996030039),(1293,124808865546388),(1297,62129789739056),(1298,1008926177124515936),(1300,1153024866284044368),(1302,262472305979671137239970709570),(1303,382835108136296470),(1304,1153061699252314150),(1305,15089733919008555704326),(1306,13503521126143398363185),(1307,262470492037476332791513939984),(1309,391835709247488007),(1313,69825901322327),(1315,563003286044237904),(1316,122106119944511073196294188),(1319,62128782958640),(1320,56630687957060),(1323,1787996129121157170),(1324,572024230469156911),(1325,139648111247486),(1326,53331481591816),(1327,17114603728),(1328,139095066730520),(1329,122059146576007),(1330,140204511772897),(1332,1472713363241877508),(1333,68726725238869),(1334,140754603163873),(1335,26391030824985),(1336,139103254085719),(1337,14899962006),(1338,17593863929873),(1339,69827377856572),(1343,60480052510807),(1344,123708950888593),(1345,572019281593335895),(1349,51133398310982),(1350,17248190604),(1351,441403896880578610),(1353,572024230469533743),(1354,4685896367724969664520),(1355,10847144905045612494854),(1356,32040076255883895471611920),(1358,1842006885767995438),(1361,76473561164686140237529182),(1363,15089896041998809366534),(1365,50583239565331),(1366,16845684886),(1370,4612176961917619044372),(1372,563003285440184340),(1373,72846340961457692071968918),(1377,2150175607069896720337864199553028),(1378,572019281996038231),(1379,360325355799781397),(1380,77078245480486929828659350),(1381,2535563671855448907461402672087084),(1382,33853944816841031409844268),(1387,279806488954918483400961171522),(1388,4575269945379467411493),(1389,4575269946479180365861),(1393,14429864102),(1398,1761443),(1401,134705074364603),(1409,127005539819670),(1410,26391030841351),(1411,508967235126427693),(1412,67294743390343628106073905321132367893),(1426,9445872510598051545233),(1433,32439150084116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533956 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1ff813b0cd9 0xe943ce86a50d62 0x1aa401185191256 0x8c1dc83bf006a) (w 0x2792023c02d0d6e 0x12e45068463055a 0xee41df86b5060e 0xb4352802311f6)) (q (w 0x120c2828531006a 0xc8a053c0470822 0x106c20e8037070a 0x104428283b50d12) (w 0xd41f58047005a 0x19cc419818c8173 0x11f423d87690a4e 0x29c22082730172))) (q (q (w 0x14442088689008e 0x82c5358364808f 0x1ac403486b71182 0x1ab41ad802d0d4a) (w 0xd435486b508c6 0x12340ba40a78046 0x29a05cc8c10416 0x10442208261008e)) (q (w 0x163c0c640a78a22 0x1da428884111066 0x1a24053847308e2 0x1444208844104e6) (w 0x1c3e3866c814f 0x106c20e824f028e 0x104401a86a9014e 0x32c55a8586814f)))) (q (q (q (w 0x3841f482fc81c3 0x1d0405a86b90172 0x32c35286b10d6a 0x2d601a86a90cda) (w 0x1da411d8af30a7d 0x2d42bd83270caa 0xb41da86891066 0x9cc13080470d5a)) (q (w 0x1adc28884110882 0x29e05380070a0a 0xed40c1890f15c5 0x13b427580a7005a) (w 0x2d43a084ce81db 0x24dc35286b10d6a 0x1aa4016866d0196 0xb9426540b5806a))) (q (q (w 0x1a2405a849f0af6 0x11c356841106b6 0x263a05ac0ed014e 0x51c141411d8eda) (w 0x32c20d841d049e 0x118c56b84b8823f 0x1ac40658937023e 0x19b401a86a90d4a)) (q (w 0x2d435b811d0d6a 0x1ab4208835b005a 0x3b40538483008e 0xcc0c14047800e) (w 0x1aa457185010cda 0x10f414e4033806a 0xed401a86ad0066 0x108c23181a68067))))) (q (q (q (q (w 0xd2449b824f0eb2 0x13ac19281510196 0xdf412587b10cda 0x1ac421e816302c2) (w 0xd6c1da86a50d12 0xd435485110822 0xfac003844d0d6a 0x18242618842814f)) (q (w 0x98413b82730172 0x19b43e48183028e 0x2b8c0f284ed0a02 0x1164084810d014e) (w 0x10441da86a50d62 0x146422686b50e82 0x1aa400380690d6e 0xb40778033006a))) (q (q (w 0x1c2019c023008e 0x3e400e809304d6 0x16441a586db050a 0x171c1d1825108a2) (w 0x288c36b8193141a 0xc1c1dc83bf0eae 0xd435486a50d62 0x171a023c6af090a)) (q (w 0x188425f84b90326 0x1ac43ac83c50602 0x1c6242835b0d4a 0x24dc33680cb000d) (w 0x24e01a86a9005a 0x1abc016804700e2 0xf40ae40478066 0x10dc14484b90326)))) (q (q (q (w 0x11c16882f9149e 0x1abc242802d0d62 0x1bec357403d8066 0x1c2a5866c808f) (w 0x1aa40238209041e 0x28243eb4047806a 0x1214183807187ba 0x121403840a78d5e)) (q (w 0xc04049875880e3 0x1a943588071059a 0xf405386af06b6 0xf60168033008e) (w 0x15ec0778a73011d 0xf435a802d076a 0x145413c40478356 0xb41da8491006a))) (q (q (w 0x11e01986af008e 0x23e12882ff0509 0x1d62049c03d0191 0xa2414582d104a2) (w 0xc743b487cd070e 0x2ac4ac82f5062e 0xed435286b10cda 0xf435a835b005a)) (q (w 0x29e1f580350d52 0x3e42c58a49019d 0x1144145832b003a 0x1edc12882ff13fa) (w 0x1e7413581991366 0xefc1d2892b0146 0x1ab2055c5190772 0x24c35b80ab014e)))))) (q (q (q (q (q (w 0x1a94358803d008e 0x1abc01680350d52 0x6b43eb402d8066 0xb40114033913a) (w 0x8e01a86a91112 0xcac01f80cd14d1 0x23c1a586db0e9e 0xb618382510d7a)) (q (w 0x195a01ac9d31365 0x139406c403d8446 0x183c04b404790b6 0xf0c16a408f8c0e) (w 0x186a049c965091e 0x7a40a5817b0dca 0x7ec0ff84df03ce 0xa1400e80ac812f))) (q (q (w 0x21c4186401d8516 0x1efa053c6810c9a 0x10c3c840ab874a 0x118c1148764815b) (w 0xc1c51440b58a0a 0x8a4381856d016a 0x134a05ac07f00d2 0x126c13e887305be)) (q (w 0x2e622685710e76 0x2892064c209119d 0x622067c3e307be 0x6bc52c40ed85ae) (w 0x476232889081f3 0x91a091c0570a91 0x242431c413b95da 0x18bc22680230cd6)))) (q (q (q (w 0x1a5a0bac247049e 0x1f04130826705da 0x91c0a0824f0046 0x19ac09d863102ea) (w 0x36c4ce413b848e 0x4820a1c1410286 0xd2c10b80bf0062 0x4ec0a241758f86)) (q (w 0x18bc3b881458c56 0x3bc155417b8c56 0x514150829b054e 0x14541bc419382f6) (w 0xaac12582490326 0x514150829b054e 0x5161f5817b070a 0x18ac0a280690c89))) (q (q (w 0x5ee01283b2828b 0x392083c025020d 0x143c4d040e581de 0x33e1ea80ce8327) (w 0x962089c18b0225 0xcec074418b81ae 0x6662b783a881d3 0x2b320d3c455092d)) (q (w 0x13b416241ad88a6 0x70e22987b6836b 0x24a019c1b10065 0x14c434a409384da) (w 0x7ce2578a0a8363 0x11a107c4550661 0x13c0674047895e 0x60c1f2862d076a))))) (q (q (q (q (w 0x92400c823d0c4a 0x189c0a2829b0496 0x87628485fa819f 0x29da110c7d9057d) (w 0x884111c21b0702 0x18b439e88370372 0x18940c183e5076a 0x92c1248019047a)) (q (w 0x1c10e8a25028a 0x92c09d863f00de 0x8c15082a70536 0x33c317844d0c72) (w 0x12040d184208033 0xde41ea83850a12 0x93428a80e50306 0xa9c12582490276))) (q (q (w 0x6600c835b0542 0x342067c50d0999 0x1fc40ff40af815e 0x14ec26d87f281a3) (w 0x3440a3842308c6 0x2bb400c40d18a12 0x120c1f788368033 0xdfc2bd870881cb)) (q (w 0x54c26484228347 0x18b20dcc1dd1312 0x118c2638a7714be 0x7fc0a384210846) (w 0x14240dc823b042e 0x15ec0a2824d0276 0x242c26841dd8c5e 0x18f431c421d8476)))) (q (q (q (w 0x10842118447098e 0xc94125813f0282 0x15ec34f850906ae 0x18c4126813b0c5e) (w 0x4fe0ee80bf0032 0x217a0a0c5090845 0x18e4192824b0286 0x142413e8383069e)) (q (w 0x64318813b0c5e 0x50e31784a1027e 0x171c06f87510c09 0x146411685e7088a) (w 0x7761de873d1382 0xc840ee84670e3d 0x18b41de873d1382 0x18c409f86450286))) (q (q (w 0x18940a2863f0032 0x131410e41dd847a 0x26240a081b9098e 0x120c0ee81470a12) (w 0x18bc0a1862d13aa 0x19140a2824d0276 0x4ee00c8631027e 0x189c00c80250c61)) (q (w 0x4ee00380198276 0xefc1f683dd0edd 0x1bca09fc519074e 0x2140b2414387aa) (w 0x4960928660828b 0x1d32017c02f02a5 0xbe44ef41538bf2 0xb8411586070bf2))))))) (q (q (q (q (q (q (w 0x1582032c06500ba 0x4ea0dcc5631302 0x1ca0eec7fd024a 0x286c0a040738056) (w 0x24242ac824f0362 0x87619f805504ce 0x58c0c6810f0275 0x192c1fb410f82c2)) (q (w 0x63610c8001018e 0x19d2110c32d09c5 0x11e2113c6830102 0x246a115c35b003e) (w 0x10c07e423792d6 0x864212403f807e 0xc844d28296847b 0x12e2123c6d708ca))) (q (q (w 0x4da0d3c00f034e 0x91c303800110ba 0xac414e400188ca 0x1f2c094424784f6) (w 0x54412d80568253 0x2dc4c4405788fe 0x142427b84f90842 0x12940d28592816f)) (q (w 0x4c006813a82a3 0x4400c400d802e 0x14c50240138016 0x66402b801901e2) (w 0x3a427c84fb0026 0x3428783d3104a 0x4a00bc1110142 0xdfc3844013802a)))) (q (q (q (w 0x3a6043814480af 0x138419682011259 0x35c2a140f18e72 0x13fc27e8019040a) (w 0x714046808b09ee 0x132c24f8161038e 0x4e28980130ffa 0xf94564401980ae)) (q (w 0x14c12340578a1e 0x265c1ba850105d2 0x14e28783e506ee 0x7203ac3e500e9) (w 0x25f200ec0c50686 0x25d4006408b8322 0x93c0ba408d85e2 0xe2c54740c5874a))) (q (q (w 0x2844d0800c828b 0x4409d41758ade 0x1a0a005c0150016 0x9403f401180d2) (w 0x6661af800c802b 0x6a0d2c0250e05 0x1414488401b804a 0x32c05541c58016)) (q (w 0x56e0ad8b04840b 0x2d2123c26b0f51 0x22a205ac0250462 0x1d4a118c3b51406) (w 0xe14077805309f2 0x14e05a854d0462 0x119426e83290429 0x2ab40748746842b))))) (q (q (q (q (w 0x3bc02b82f1025e 0x280410d821480af 0x8142c3823d1572 0xe9433b80cb058e) (w 0x24e405a80530566 0x14e011802503e2 0x1c14074c3e500ad 0x1e42029c02500a6)) (q (w 0x28bc4fa814b0b2e 0x1b9c34088270b0e 0x1ccc1d28aab004a 0x14c0118721016a) (w 0x14c07481a480a7 0x59205ac10300a7 0x2d400d40e98382 0x2d60e2805380a6))) (q (q (w 0x59610c851d1255 0x2aac2c283350b95 0x10fc57141c19272 0xddc27c85010ace) (w 0x142c1c280ef06ea 0x14e081805307ca 0xca4501831f0f55 0xacc1028ab908ca)) (q (w 0x1c0c33b80cb016a 0x9438386d50a9a 0x14c00d80530046 0x6c012870a8037) (w 0xb44218401b80a6 0x119426e8809090e 0x227c0558ab9126e 0x6e00d800680a7)))) (q (q (q (w 0x2ae1c288e90f55 0x23cc07786750dea 0x8c00d86fd0a9a 0x6fc47140b58206) (w 0x2784374856d0956 0x6c05a86f3003e 0x9041db8a46803f 0x15fa081c3071412)) (q (w 0x17c42c4824500b2 0x5c40e6814b04aa 0x3c0378103101a 0x1661348267060e) (w 0x61c081c4bd034d 0x16f4133805908ca 0xc1c03787ab05f6 0x19d400f86ff00b3))) (q (q (w 0x1bf436886f90a9a 0x6c37980230dea 0x3a200dc007016a 0x2d44f7401f809a) (w 0x6c1ed801b0ae6 0x13600580ce8037 0x12bc00a80b58036 0x281c0ba40158036)) (q (w 0x5e00b8006819f 0x22ca074c05f047d 0x33a0bac56f07a6 0x3c2067c50f0ade) (w 0xed40d3c06f0b7a 0x1be400d800b11aa 0x1bcc01186f70da2 0x3400382ad002a)))))) (q (q (q (q (q (w 0x2d433a84a10326 0x1bd400d85710a1e 0x23cc27940b5802a 0x6c05a80150a9a) (w 0x6c02880b4837f 0xed450340b5837e 0x99c3de82cb01e2 0x1c33a80170de6)) (q (w 0x444050800d055a 0x15c436886f90dee 0x5405a80230036 0x540ba80b8802b) (w 0x5600580b50036 0x48200bc13114e9 0xb84143407d80fa 0x2d62c683fa8143))) (q (q (w 0x2e60bc81c3030d 0x2bc231887909c5 0x79c0c381470296 0x2be190823d0a3a) (w 0xb0c317823500f9 0x3bc4b487fd011a 0xccc286805700ea 0x2740c14015802a)) (q (w 0xf94026801480af 0x1361d78682802b 0x285203ac5770831 0x1f440fd407d86f6) (w 0x17b43b7822d0116 0xe7449c80cb09e2 0x22e1aa807d0746 0xf8c34c408d8916)))) (q (q (q (w 0xd1400e8348813b 0x9940338243052e 0x220c142828b055a 0x23f200ec24f04be) (w 0xde43c884fd0f42 0x5d6130824f04a6 0x28bc3d582fb01b6 0x25741f58685070a)) (q (w 0x1c941238307089e 0x8c1ad85150e6a 0x33402941bf802a 0xe94501800f0382) (w 0x75c0df85050e6e 0x1cd43928307048e 0x541ad81f10046 0x106c01b801c80a7))) (q (q (w 0xe741c9401d883a 0x148446782110772 0x94c236882f0486 0x10cc0b5828b04a2) (w 0x118c00e840d123a 0x75c5118757060a 0xc1c4ae8247090a 0xbec0218174803b)) (q (w 0x19ec0778a2f0f56 0xc1c00e8515070a 0x7c4011895d07d6 0x164a01bc50506b6) (w 0x11ec23e878f013a 0x270c08f8663013b 0x2c28288270d02 0x47e11b8ae2819b))))) (q (q (q (q (w 0xe143408a2f01b6 0x145406684ff09fa 0x8c22783eb006e 0x2c04e403780a6) (w 0xe14077811e813b 0x145400e84eb09da 0xfac01b87230e66 0x8c227835b03e2)) (q (w 0x27c501401d80a6 0x102201bc519060e 0x1e743ba8037104e 0x7401bc3a502ca) (w 0x7c4011895d00a6 0x32443b401d86b6 0x1e440a388fc80a7 0x93c129809d0846))) (q (q (w 0x28bc3d582fb0086 0x14140f986670d0a 0x1cd4183835b12ba 0x1a1204fc411002a) (w 0x280c1da80ef0156 0x1cd401183eb0e6e 0x74011809f002a 0x2ae4378756813f)) (q (w 0xfd401683b9146d 0xc1c213877507f6 0x1eac0218034819b 0xb406688f1145e) (w 0x292016c77507ea 0x1e0c44a807b00e6 0x258c581843d001a 0x13ec3bb8aad107a)))) (q (q (q (w 0x2c942a4823909f2 0x14142088511013a 0xd6005878f0452 0x22f41f7808d0155) (w 0xfac01a864d0196 0x7c4282822901de 0xb4183804706b6 0x7c44ae83eb070a)) (q (w 0x11c00e842706b6 0xb6011809f060e 0x1f41aa8ad903f5 0x1e441da80b111fa) (w 0x10c130825306ea 0x3bc51787ab05f6 0xdc1c28683115e 0x25741f58307005a))) (q (q (w 0x27c1ad81f10046 0x198c0778034805b 0xe1441386811386 0x1cca039c02307d6) (w 0x25740168073006e 0x741ad81f10046 0xf8c097401d813e 0x246a016c0ef0112)) (q (w 0x51c192841f089a 0x8140708ab90cc2 0x11c403d831b018a 0x261403a800d0e6e) (w 0x3bc33388cd005a 0x1a141c280cb1386 0x8c1f580150a2a 0x48a039c01d095e)))))))) (q (q (q (q (q (q (q (w 0x13dc01881a9005e 0xbe28285490242 0xc614280e90511 0x20d2046c149043d) (w 0x27e14f848f04ca 0x2360fd808d03f9 0x178c56c8a950b89 0x7a447e808d03f6)) (q (w 0x1f401f82530f22 0xfcc1f787bd05f6 0x32c0378a2f117a 0x7c41d283a3009a) (w 0x1a0c03a864c809b 0xc4065830900eb 0xc9413083470146 0xee4077837706ea))) (q (q (w 0x2aac28a84af076a 0x150456c40318eea 0xa4c4d9804109b2 0x28bc2c3807d068e) (w 0xc2403a80cb00de 0x1dd4018804f07ea 0xfac0398385009a 0xd6c0f8802312ba)) (q (w 0x288a00ec01d095e 0x7f2018c48d039a 0x11a2026c1fb15b6 0x2b8c38f8155039e) (w 0x1be402681e503ce 0x5400e87010062 0x2ccc43b404f8046 0x17c033864902da)))) (q (q (q (w 0xae436d864f0982 0x1bc440783b1056a 0x1be44ae8531009e 0x743808031060e) (w 0x1dba027c023002a 0xe7c11e813f0e86 0x13c37f8467074e 0x1c0401886f912ba)) (q (w 0x13e0118015003a 0x364017809d0cad 0x8a401186fd0a2a 0xbec33a402f803a) (w 0x2fc0174073860e 0xbe00e86fd009e 0x17c43d5895b0bb5 0xe7c37c82550cea))) (q (q (w 0xad4013802f0dfe 0x257437e804f00e6 0x7400a87010046 0x14c43aa89ae805f) (w 0x256c4ef404f895e 0x173c3b785f705ee 0x19d2039c23d08ce 0x6cc44e817300de)) (q (w 0x1ce28c86f900e6 0x1cf41f788bd0ce9 0x1ce1cf83a700e6 0x70c2fb825505a5) (w 0xe8419086350296 0xe9c28c8179030e 0x5545714075873e 0x219416081e500fb))))) (q (q (q (q (w 0x70c0fb853a811b 0x10ec0d9889d02de 0x8c4ae808d0e3e 0x7438085190df2) (w 0x229c12a40a3802a 0x17fc4058a350e9e 0x23c404686410bea 0x21ec46583ed11de)) (q (w 0x1cc03a80a30e7a 0x1bfc28c83a7073e 0xd6c01784af009e 0x1c0437c802312ba) (w 0x22017c01d002a 0x11142fe400989f6 0x15c34c404f84e2 0x15e005833907be))) (q (q (w 0x1ce18983190019 0xa92051c21b03a1 0x22d2058c26504d6 0x316161813b0e96) (w 0x25a2014c02904a9 0x298c0c140cd8a22 0xc6c03d812481c3 0x31c0fe40e98016)) (q (w 0x8ca08fc2550052 0x53a090c3cb07a2 0xac546412384a6 0xac11c80a48057) (w 0x1de03b8407027f 0x26a0a7c2bd0011 0x174c0b9409b8016 0x140400f899082db)))) (q (q (q (w 0x26e200fc4610306 0xc9a070c12f01c2 0x2c291416f8016 0x6a6005853e82eb) (w 0x2aea0d9c00b0f61 0x2c43141bf8016 0x71600586988387 0x4b20e7c00b08dd)) (q (w 0x2c07b412d8016 0x74600584ca81ef 0x772087c00b021d 0x2c09241dd8016) (w 0x2e00581b8824b 0x20ba00fc01f025d 0xcc0b941b98772 0x124438f415982b2))) (q (q (w 0x15c0ef81c2840b 0x15a451641df87be 0x85603d81dc8423 0x1c7a10dc13509e9) (w 0x87e1e0873d118e 0xaec0de82c3045d 0x142c5328a5f09f6 0x1e6a116c57302a2)) (q (w 0x7840d4810b05de 0x14a2117c1d10217 0x33a118ca6d094a 0x2c432540cf87b6) (w 0x75c28c83b9100e 0x54a119c26b060e 0x6dc21a42358e2a 0x8de022874c836f)))))) (q (q (q (q (q (w 0x2c1a11cc8c111dd 0xefc2a9423f8322 0xfc14442418916 0xed447c403f80ba) (w 0xefc1d842498fda 0x1e9452e80cb0772 0x1bc4ae88bd0f46 0x3bc36281828497)) (q (w 0x180454e804c8307 0x122c1d882710de2 0x141c42980ab007e 0x1e7c15a802f067e) (w 0x1b6c4ae8183076a 0xc1c3d5826100de 0x8ac39f824b0062 0x9361bd88768157))) (q (q (w 0x4ea055c2290155 0x141c3fe80c3031e 0x5241f7824c831f 0x7a447e8aab03f6) (w 0x28bc091803f0f22 0x19640c786f30196 0x8ac05583830e0a 0x1bc36d824f12ba)) (q (w 0x92c0988031060e 0x214c0fd40ab8e7e 0x5bc58181e509da 0xbc04d823b042e) (w 0x3bc0c183b50f3e 0xbe3d58261060e 0x1bc40de81e50099 0xd441d880bf0586)))) (q (q (q (w 0x9416e8a83056a 0xbc1c1870d0566 0x2ac2be872303da 0x93c39f895d0496) (w 0x8c018806f0db6 0x2ae0c68792809b 0x1e7c39e839f0e3e 0x3c01886db12ba)) (q (w 0x14640378395060e 0x1dba0c6c7ab12b6 0x256c0c683b90156 0x14640078037072a) (w 0x1eac39f895d009a 0xc403786db060e 0x32c4d8404d8046 0x22f43d187a514ba))) (q (q (w 0x2ae3d5806f12ba 0x4920c6c01d0e01 0x6f403d8009057a 0x1e3c1f183cd001a) (w 0x199c0c1818d0452 0x2ac11581310e1e 0x1c943d582610e6e 0x1fb40178666831f)) (q (w 0xc1c0c183b507f2 0xbe01187ab04c2 0xbc387802500b1 0x1c940c785310afa) (w 0x8c39f895d009a 0x13600e86fc805f 0x2404021c043009d 0x2fc45a824f0f82))))) (q (q (q (q (w 0x141c4ae88bd111e 0x13e187870b009a 0x260de809d0011 0x198c11484a9018a) (w 0x134283804f0262 0x1c84399830f0e16 0x9740fb80d0809f 0xe40d0813b02e2)) (q (w 0x25741ad83330f22 0x22f4060806300de 0x1c2c1de8502831f 0x223c208818f0343) (w 0x71a0f6c73f12ba 0x1e04043816101ca 0x39611d821702de 0x52c38583bd0ec1))) (q (q (w 0x26c53780db01de 0x4c433180e50392 0xdc37e87fd03da 0x1cd402785310afa) (w 0x1cfc4ae802f0e42 0x147c1d8402f8046 0xc1c40d879f0116 0xadc4ae87ab04ca)) (q (w 0x1bc36d84850eae 0x1d5c18282b70372 0xc1c36d895d090a 0x13e3d5826500de) (w 0x774045c14f15c5 0x49c006811503aa 0x22d404d8085072e 0x12a4199882d0276)))) (q (q (q (w 0x8a43c780c30a0e 0x1c3c39b8667031a 0x1cfc0558131009e 0x93c3d5826704c2) (w 0x8ca027c06f0db6 0x212c08e871f0412 0x3c0eb87ab12e2 0xa2055c95d060e)) (q (w 0x17d40b8800d055a 0x10bc0e4839700ae 0x61c25c84c10bc2 0x199c02a841f08c6) (w 0x634023833f0666 0x93c02780ab0e1e 0xc1c36d826104ce 0x113c39f806f0f56))) (q (q (w 0x13e011802f084e 0x93c3e0826b0f21 0x223c05f80c1116a 0x2ae4ae8063117a) (w 0x1ec024808b0249 0xf8c042800d1002 0x8a404d801f018a 0x1ff4077878f0a0e)) (q (w 0x2ac09886630093 0xc3c385804d0a0e 0xd6c055404d884e 0x257439f85090342) (w 0x1e0403a871e80f7 0x20dc39e82170922 0x7c04d83b50476 0xdc21380ef011a))))))) (q (q (q (q (q (q (w 0x3c200fc95d0e7e 0x1c2c42283bd1182 0x1ec0988663003e 0x15f439980370dfa) (w 0x13c39a809f009a 0x8c4ae873f005e 0x94417c8950803f 0x60c13087c10f7a)) (q (w 0x29c4389895d076a 0x241e6402f8926 0x36432d80098452 0x1c5c38884930a22) (w 0x28bc06d8034806f 0x196c01b83850dea 0x1c44249851101b2 0x7c01187190e2e))) (q (q (w 0xde2138048806b 0x124c28a80d90cb6 0x7c38b8719006a 0x8a455140498046) (w 0x1bd4065809d005e 0x141406c865b0092 0x124c01a84850a2a 0x1c6c38b80230e32)) (q (w 0x1ff40c7402f803e 0x22f420880cb0dea 0xd6388806f01fe 0x182c14b81f50441) (w 0xb7402d84f51192 0x22f406080350e06 0x14641ca895d00c6 0x171a01ac71300de)))) (q (q (q (w 0x8ec2d4816f0356 0x8f4024c09b026a 0x1c5c3898519100e 0x66c0e2404d8cb6) (w 0x8ec10c822501a2 0x3bc199809b0092 0xd43898519100e 0x144c06c865b0822)) (q (w 0x5c2024c7170e22 0x7dc2fb858b046e 0x257419a853d0b9e 0x7340b38a58809f) (w 0x22e11e8a9880f7 0x146403d88070196 0x36c026409b80de 0x13a026c06f01fa))) (q (q (w 0x31c06080f30422 0x12438182dd009a 0x144c06c809b0dea 0x201c4ae8711006a) (w 0x146403d8713072a 0x1ef201ac06f0e2e 0xe240588a2d12ca 0x22f406580c1009e)) (q (w 0x1464037895d00c6 0x27b452180008093 0x26438181a505ba 0x1214425820b076a) (w 0x15f403d8035084e 0x1c4c01785310a32 0x1bc00f87170e36 0x19d200fc02312ba))))) (q (q (q (q (w 0x24326402f803a 0xbc3408307008e 0x1a0c011801f0cf2 0x1a0c5308677003e) (w 0xc82004c01f0cf6 0x17fc2e7874f0052 0x23bc1de83a50bea 0x1fe43d183fb11e2)) (q (w 0x11c3264035860e 0x171a023c681060e 0x3942d48175040e 0xd402380910266) (w 0x1464403857d0482 0x257433d80090a62 0x19e434280310cfa 0x2600f86810046))) (q (q (w 0x286433b8037005d 0x1a140048485014e 0x7c34080230cf2 0x173a01ac01f0d06) (w 0x212c4778509015e 0xbc19f8035023a 0x286422783050cee 0x242138247090a)) (q (w 0x19e434283070062 0x257400f86810cfa 0x11e439140098046 0xb0c0da81bc803f) (w 0x6c00f803186a2 0x93c00480150706 0xd6011806f0db6 0x1c1201bc2130479)))) (q (q (q (w 0x93c01a80590062 0x6c19f854d0db6 0x257400480150706 0xd6011873f00de) (w 0x16c28180c11585 0x257403188bd0ff2 0x9a40a58aa6808f 0xe7c144892d052e)) (q (w 0x25741f783f3074e 0x136023806f0b7a 0x93c1b0821301f9 0x1bc1f882fb0512) (w 0x3ac096818480b3 0x16e1f3835f0112 0x16c0c582150019 0x13402c83f505ea))) (q (q (w 0x6ec02381310cc6 0xd4385822b0e66 0xe0c00d80230e7e 0x1c3201ac009002a) (w 0x13600d8015124e 0x13404082670b91 0x38c041404d8036 0xf243cf40038006)) (q (w 0xc12a828f074e 0xb6c2cd86210bf2 0x99412780370b8e 0x3c12386db03ae) (w 0xcfc38583070f56 0x69a007c73f00de 0x11c3de82ff07e2 0x2574026800f04ce)))))) (q (q (q (q (q (w 0x153401a873f0046 0x2400a83830036 0x66201ac6ad001f 0x2fc06d859f022e) (w 0x196c03788bd01fe 0xbe43de40378a12 0xa454b404d84c6 0x1ef4308826908ca)) (q (w 0x16a42f9806f05f6 0xa62d386130b76 0xbd402d87cb0061 0x153409a81bb0052) (w 0x196c3888717067e 0x1c4428580d9006e 0x6c1c184930e32 0x543818035009a))) (q (q (w 0xa600787170012 0xc613389d10e91 0x20c42f832d0f25 0x16c0c58988806f) (w 0x6ec2848061081a 0x3c41da803701b6 0x1ef412782f50602 0xd42278909009a)) (q (w 0x109c13388190cb6 0x1c4c36c87030052 0x6c19f800f0e2e 0x3e00480150706) (w 0x7940de40298cda 0x1704299813b03c6 0xd7431d86110e5a 0xfec1db89f10bba)))) (q (q (q (w 0x19c43fc87a301ce 0x142433d83070cfa 0x65201ac33f044e 0x11942ee4059873e) (w 0x169c30985a90c22 0xa3413189de80b7 0x16e2d485f300b6 0x142c06c81330069)) (q (w 0x89c02c805b0cf6 0x19f400a8677060e 0xa42a6833f0ce2 0x6c33c86810706) (w 0xa60078009002a 0x8614480210f25 0x10d4020816b02b9 0x135c2ac84890272))) (q (q (w 0x26ac19a84b90982 0xa2401083a708ca 0xa41b1826714a2 0x19dc183822700b2) (w 0x19c4340867d0cf2 0x6c00a833f001e 0x1742c140098012 0x20c07d80ff0182)) (q (w 0x3c0218100801f 0x1c32007c2f90502 0x1a4004402180d2 0xd613089248053) (w 0x4ec039813f03a1 0x42408681db00f2 0x4bc04380850366 0x36c021c3d50256))))) (q (q (q (q (w 0x199433f86ff145e 0x1c8c386851101b2 0x16601480090046 0xfc4ad8acb0381) (w 0xc2c40c812307ba 0x32c11e8519100e 0x139401a87c0807f 0xccc1a88353049e)) (q (w 0x20ea02dc37f006b 0x50c01c81c3044a 0x36432b80db0f22 0x36c02d86f70a22) (w 0x3fc05f80cb0182 0x1bc4ae8063117a 0x1bc34680fc80b7 0x48440240618666))) (q (q (w 0xdfc28a806101b6 0x1da030c0230012 0x434042813b082e 0x116432b812f0212) (w 0x14540a180d901de 0x257401f809a80ef 0x241f58077007f 0x5c40fa814480ef)) (q (w 0x18543a680450756 0x173c2fa813d0b0a 0x304037895d0b96 0x1bc1ca8807009e) (w 0x7a452b40458182 0x1e443b382430a6a 0x282402082f91366 0x734537880d0296)))) (q (q (q (w 0x1d044ae80d91532 0x1444065823d0146 0x1dc39287010606 0x241f5805b00c2) (w 0x106011806f00b2 0x93c3e0800f05f5 0x61c0a384630282 0x1bcc02284110642)) (q (w 0x257403188bd0196 0x31c022400f8e0a 0x20da02dc8070116 0x256c2588039136a) (w 0x9743e082fb0c62 0x51c2088141049e 0x8640f38321030e 0x2fc06081b100b6))) (q (q (w 0xfc37987fd0116 0x1ec007851301b2 0x25740378519100e 0x8c020870f0e0a) (w 0x7c402c800907d6 0xc042ca877c801f 0x1c40d780f905f2 0x16603486fe8083)) (q (w 0x16e0cf819703fd 0xc1417a81210805 0x1552030c37f090a 0x7ec26d81e70e3e) (w 0xfac020848500a6 0x1644f382e68083 0x10405f80cb07d6 0x32c01e86fe8083))))))))) (q (q (q (q (q (q (q (w 0x8fc030830b00b6 0xf62428041060a 0x162c020c26b0e99 0x2401e802080b3) (w 0x16a010c00f0932 0x1a439b403d847e 0x25ba010c0090042 0x40438f80710502)) (q (w 0x14644038971047a 0x2594032828880b7 0x117442587590162 0x30406584850a32) (w 0xa043c880fe80c3 0x1c7c038896f04d6 0x30403089470432 0x212c4b8805b018e))) (q (q (w 0x53202dc519100e 0x169c2d985990006 0x9ac09a81fd0b52 0x240c4b7830b09be) (w 0x201c4b8871f00e2 0xe11e805b0a32 0x25bc185826b0679 0x251c10c871f00e2)) (q (w 0xc06380c100c2 0x212c28c880700b6 0xfac35c849912e2 0xe00780090042) (w 0x1c7a01ec4850079 0xe24027405b847a 0x16c06380c100c2 0x1ec22e8049007e)))) (q (q (q (w 0x212c28c8485100e 0xfe037895d12e2 0x109c024c3d50131 0x8401f870f00b7) (w 0x3c00483eb0006 0x6743dc400383e2 0x2c0a887cb00e6 0x104428585730222)) (q (w 0x1cc52f400b8a12 0x14241cc8659001f 0x6c00a81bb0046 0x1612001c0090006) (w 0x1fea010c5bf0406 0x3f406e851301b2 0x8c03788bd1476 0xd6c00483eb003e))) (q (q (w 0x1cda01fc00302f6 0x1861ad83d70102 0x3e42aa80c90e3d 0xf426f84d703f6) (w 0xfc0308485158a 0xc00483eb020e 0x4d4370880c807b 0xfe2d585cb0bc2)) (q (w 0x18e14882950bdd 0x3740108619007e 0x22f40518a3b01fa 0xfac011895d00de) (w 0x1c7a01fc23d004a 0x8f44b8846712de 0x2a64206841480e3 0x15412785090842))))) (q (q (q (q (w 0x22f4051844f07ae 0x206401180711212 0xfc213826708ae 0x241f5803d047a) (w 0xf6001802506b6 0x942fa85df0041 0xfe03780c1018e 0x1c62d1810501a5)) (q (w 0x17e43a6860b0235 0x13d407f852103ce 0x186409a83ad00e2 0x144c06c803f0b56) (w 0x31c012802300de 0xb740bd81070182 0xf41f5835b003e 0xfe001800900c2))) (q (q (w 0x205c51980f502a5 0xfc133848504de 0xc012817b00c2 0xa1a01fc03d018e) (w 0x1863c986070892 0x15a410f80df07ed 0x182038c519100e 0x2a4a03bc025072a)) (q (w 0xfdc30385cb08ca 0x1464403805d05c2 0xb7428c807100ee 0x79c306814480bb) (w 0x13c03b80451612 0xb7406080c7004a 0x1bc1ca807b100e 0x304063805d0a32)))) (q (q (q (w 0x1763f38952808b 0xe42bf4045808a 0x85c30b865f079a 0x1be444980630616) (w 0x31c0128045111a 0xe602e85310182 0x119408140458d72 0x1dc030851d0602)) (q (w 0x1c6026806f004a 0x9743e58a5b1501 0xe1c28d81b10282 0x14240f9866700e2) (w 0x30406380bf0822 0x9402a872f00ba 0x1141ad83d70e4a 0xc01e803f0072))) (q (q (w 0x1da01cc00907d6 0xb7452188c100ca 0x99c22b80250a32 0x872032c6b9008b) (w 0xf5c032806f046a 0x17401c8267008a 0x2fc06380c1007e 0xc012835b007a)) (q (w 0xf62b9895e8073 0xd6c00f822d0011 0xfe00180390036 0xc0407883b5123d) (w 0x8c02687bd05ea 0x41c0bd803f04ce 0xfe00180390012 0x1161ed875b0799)))))) (q (q (q (q (q (w 0x143c11680d90cb9 0x2401c801b0046 0x3e088800e8037 0x6e00480390036) (w 0x11202ec0f50469 0x31c02e4045842e 0xcd4207886080cb 0x2a2c40384b1096e)) (q (w 0x3c44fd851b05b2 0x242402687bd0602 0x27b422b802312ba 0x153401f801b04ce) (w 0x241f580030072 0x21ea00dc6b50007 0xe638f873d01da 0x3840b9850100f9))) (q (q (w 0xfe0d586630396 0x8ec052802b0275 0x76c03c8073010a 0x6ac0d9803f02de) (w 0x4bc08681090072 0x1c8439383d508b2 0x1a439980150e6a 0x8f405180fd01b6)) (q (w 0xae034873300de 0x2fc065804b0df9 0xc004801b0056 0xd8446086068057) (w 0x172c10f88c70786 0x12940058230807f 0x1cd42b9877f07b6 0x36c06e8021007e)))) (q (q (q (w 0x28ec11e80a301fa 0x1bc01286fd0e42 0x1b9c393830f0e66 0x7d40ab89b48017) (w 0xf0c537817303ee 0x30403788c7113a 0x2c2431a40218a32 0xe40c383a10572)) (q (w 0x304063806f009e 0x1bc11180210a32 0x8411687348043 0x1bf439083eb0016) (w 0x1c9c1878733004a 0xac385801b0dce 0x21ea005c0030012 0x119c405876f12de))) (q (q (w 0x99c0498a431182 0xaa4030402b847a 0x23040158607018e 0x27b413380931486) (w 0x143c05b8a64807f 0xac37e824f0e6a 0x16c38580251212 0x109c22787270dce)) (q (w 0x3bc01a404b8e66 0x32c37e80bf06fe 0x17401b40358096 0x24243de82cb055e) (w 0x31c01a870b108a 0x1c9c373804b0196 0xc005801b0052 0x2e33680038012))))) (q (q (q (q (w 0x4600180110011 0x205c013803b0fc1 0xbe4243845f0512 0x6e133867113f6) (w 0x6c53f84b10da5 0x193407780428037 0x2433b851101b2 0xc33d800b0d02)) (q (w 0xa62b481e2804f 0xe5403d8a130959 0xd628c880702fa 0x1e1c3f0832f0051) (w 0x10440a0824f026e 0x51c0a5846308ca 0x8f41908187066a 0xb7428c803503ce))) (q (q (w 0x2c33e86810ce2 0x19d453086830cf6 0x9e0018027004a 0x1934013800f0d09) (w 0x2c340851301b2 0x3e00180090cf6 0x1a1442583b50131 0xc3408677002a)) (q (w 0x9e008800f084e 0x205c4b780a90001 0xac24289710416 0x99c01282dd1486) (w 0x2fc545801a8003 0x11404b853d0a76 0xf6c45f88071356 0x1934133800907d6)))) (q (q (q (w 0x9433a850903e6 0x9c00086850a1e 0x19f4005800f0022 0x600186710d02) (w 0xe09883090491 0x2639280150e09 0xa1a005c07f0e1d 0x2007c0ff015a)) (q (w 0x7437f4011875e 0x9840cd81828037 0x1b044c4824f0f82 0x4208844d0a12) (w 0x1c3438c801b0e46 0x8ba00dc0230022 0x1bfc51780db0af6 0x104422688dd0cfe))) (q (q (w 0x6c000870d0a22 0x6e01180110e46 0x7bc06a810f0179 0x4ec23980db066e) (w 0x52c3e788b90ec2 0x5540b18171028e 0x12bc208844d02be 0x7c1de806f12ba)) (q (w 0x8ba00ec35b0566 0x73c00c402781b6 0x15ec01380fd017e 0x7438c82b300de) (w 0x23741ad801f0a26 0x8ac0008411089a 0x6c1ad801f0046 0x407b87368033))))))) (q (q (q (q (q (q (w 0x8ac00c835b003e 0x160409d40198036 0x1b044c4819b019a 0xccc208844d0a12) (w 0x227437181728037 0x59403a401d8a32 0x88c4ae8039066a 0x1bd200fc06f003a)) (q (w 0x28540a384631172 0xe410c8321030e 0x1c44037801d0446 0x138a00fc4af003e) (w 0xe84319824503d6 0xe40f3823d066a 0x1bc00e82230a32 0x6400084af03e2))) (q (q (w 0x8f401c40278046 0x2754389402988ce 0xa200fc01f08aa 0x74012895d0042) (w 0x60443d402180de 0x840bf845500c6 0x9400e801f07d6 0x9c00c802300de)) (q (w 0xa00ec001095e 0x6c0c6400380d6 0x7e257800b002a 0x2ec50381d90019) (w 0x1c6c000857b07aa 0x12bc0058015003e 0x2600e80090002 0x4ea00fc0510001)))) (q (q (q (w 0x1ff432e802181d2 0x4c40c9800d0316 0x1bdc02385710942 0x9438e87250e22) (w 0x4ec0b181be804f 0x22e43e7847314b6 0x1543fe8411089a 0x9c00f80250e02)) (q (w 0x74004835b0706 0x6600080190046 0x296a013c0cf0e49 0x4c0e7810b01ae) (w 0xa61eb857b0a26 0x9c014849b0079 0xd6c00e80010032 0x9ac11c40098012))) (q (q (w 0x173c38f858b0e7a 0x1fe40b48ac68033 0xee4058401d85fe 0x124443d883712de) (w 0x2e2013c519003a 0x282014c335073e 0xe7c05886070f26 0x31c065829f136e)) (q (w 0x6428c801d0182 0xa7c0f880270052 0x146400e80c1018e 0x162c17080408033) (w 0x16200ec5cb0bee 0x742e740278bee 0xa65388718803b 0xcb416b81b7041d))))) (q (q (q (q (w 0x1d2442f881709ba 0x21da015c9ed04ce 0x7fc0f38033033e 0xce0a5820114de) (w 0x14c43b84290fb5 0x23f405981fb0292 0x3f4019879103d2 0x1bc0ac895d03e2)) (q (w 0x10bc43d403384d6 0x28c2e9871f02e6 0x5640f88033047a 0x7ea01ac01700de) (w 0x165c2e984df06f6 0x934325403782b6 0x67c5374037806e 0x8f425640398292))) (q (q (w 0xd43de83f1006e 0xe407e88bd002e 0x1bc0ac895d03e2 0x7ec26f8596806b) (w 0x2540b940378c96 0x138c2d7842b026a 0x1d6408c838f0bf2 0x8341bd820112a2)) (q (w 0x14c43b848f03ce 0x56401b8035117a 0x1bc07e803903e2 0x1f043de82af12ba) (w 0x6b422d40338066 0x187424783c5051e 0x173c38f85570aaa 0xdc01982190a32)))) (q (q (q (w 0x25740f88159006a 0xce01c806f01fa 0x1ff400686c10041 0x199c466802d00ae) (w 0x542138017031a 0x5e25780330016 0x5400b80490e35 0x12bc01984270016)) (q (w 0x5e01180090002 0x56c08f85d703a5 0x2d43c8800f0612 0x223c00e8a5d03ce) (w 0x25740f8806f02b2 0x1b940b6400f813e 0x154c50784e2803b 0x74c0b9842f085a))) (q (q (w 0x9ac22280050baa 0x7429081e70196 0x31c060815903e2 0x56a002c95d00de) (w 0x17e42bf85d903a6 0x4c4002874d0be2 0x31c0658019001e 0x257403781590182)) (q (w 0x257401385ce800b 0x30406380cb00de 0x32c1d782e6801f 0x102002c4af000a) (w 0x18cc31a857f0bee 0x3c00283350742 0x30406380cb095e 0x25740f8806f02b2)))))) (q (q (q (q (q (w 0x1d3421788ac800b 0x7e42fc85e709b6 0x5c40c88a33088a 0x5e40a48a6f11da) (w 0x257406380cb000a 0x4a2002c06f02b2 0x199c077802d03be 0xccc38d85150006)) (q (w 0x2c00a87010346 0x32c05f8427095e 0x240008017000a 0x256401440038046) (w 0xbd401283bd007e 0x242415780f1076a 0x115c3de82cb12ba 0x22c44c6400584ce))) (q (q (w 0x86a005c4af0052 0x8f40d685af0396 0x239c40f863714de 0x2574257800b05b2) (w 0x27ec01c82af004a 0x3c41da88bd07e2 0x1ef41658909055e 0x2574002826708ae)) (q (w 0x94002802b00ca 0x8c4ae800304ce 0xe00084af0012 0x9d43c540058cda) (w 0x6c00040098a32 0x2e001867b005e 0x281c42b836b0815 0x5cc0068155062e)))) (q (q (q (w 0x7840d4878d0226 0x113446e81d10392 0x19ec00280bb0822 0x2c33c80010af6) (w 0x44341400b8006 0x1d419a400d8006 0x20dc102873c801f 0x1a1433e8099076a)) (q (w 0x12bc0078427002a 0x2c00286710002 0x19dc00a8685001a 0x68c33c40118006) (w 0x19dc000833f0022 0x12433c40118006 0x2c2138011005e 0x32005c0030cee))) (q (q (w 0x54342800b011a 0x2e00280030cee 0x171c2de85a906d9 0x275400788ab0312) (w 0x9433889c1077a 0x3ac06b813a801b 0x1ff4009822f039e 0xd6c208844d11ba)) (q (w 0x2c00180250cea 0x19ec28980010af6 0x94113800d0cf2 0x12bc33e80050016) (w 0x7a006c0030002 0x170a008c00b06b6 0xb040f4805f00ce 0x3430281770446))))) (q (q (q (w 0x19c400886850a32 0x140058025044e 0x173a006c0030cf6 0x3e01289c1001e) (w 0x2e403681590edd 0x180c00788c1011e 0x9452180931182 0x25142af400f84ce)) (q (w 0x5542878aad04fe 0x15c401880db1462 0x46006800b0002 0x88c004806d011d) (w 0x290c04988c1001e 0x1a12004c267004a 0x89c00680090022 0x19f4002800b004a))) (w 0x425780030ce2 0xe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h52 h58 h59 h64 h78 h79 h91 h92 h96 h100 h110 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2533956 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 (R u91 Z1369 91) 92),(R Z2482 u110 110),Z3651⟩,⟨(R Z296 u69 69),(R u36 Z1825 36),Z2803,(R Z3936 u76 76)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z2023 36),(R u121 Z2944 121),Z4123⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3318,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z39 1),(R u96 (R u78 Z1529 78) 96),(R u114 Z2591 114),Z3752⟩,⟨(R Z403 u80 80),(R u101 Z1894 101),Z2840,Z4016⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R Z2059 u100 100),(R u57 Z3118 57),Z4150⟩,⟨(R u85 Z1108 85),Z2335,Z3430,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1672 1) 37),Z2641,Z3824⟩,⟨Z462,(R u101 Z1937 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4040 u90 90)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2124,(R Z3205 u110 110),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1167 85),Z2394,Z3503,(R u85 Z1167 85)⟩⟩,⟨⟨Z152,Z1765,(R u101 (R u85 Z2746 85) 101),Z3913⟩,⟨(R (R Z533 u15 15) u27 27),(R u101 Z1986 101),(R u57 Z2928 57),Z4092⟩,⟨(R u91 Z980 91),Z2188,(R Z3260 u95 95),(R u91 Z980 91)⟩,⟨(R u96 Z1228 96),(R u79 Z2424 79),Z3598,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),(R Z2486 u80 80),Z3666⟩,⟨(R u79 Z335 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2813,(R Z3982 u84 84)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z2029 36),(R u121 (R u114 Z2980 114) 121),Z4128⟩,⟨(R u85 Z1065 85),(R u37 Z2278 37),Z3323,(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u96 (R u78 Z1542 78) 96),Z2606,Z3757⟩,⟨(R u1 Z408 1),(R u101 Z1901 101),Z2851,(R Z4023 u84 84)⟩,⟨(R (R u79 Z772 79) u80 80),(R u57 Z2070 57),(R u121 Z3138 121),Z4155⟩,⟨(R u85 Z1112 85),Z2346,Z3470,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1698 65) 101),Z2645,Z3868⟩,⟨Z474,Z1958,Z2898,(R Z4045 u90 90)⟩,⟨Z894,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3209 u110 110),Z894⟩,⟨Z1182,(R Z2408 u15 15),Z3519,Z1182⟩⟩,⟨⟨Z158,(R u36 Z1774 36),Z2769,(R Z3920 u76 76)⟩,⟨(R u91 Z554 91),(R u101 Z1996 101),(R u121 Z2932 121),Z4096⟩,⟨Z992,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3292,Z992⟩,⟨(R u57 Z1245 57),Z2429,Z3610,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1461 21),(R u121 (R u114 Z2516 114) 121),Z3690⟩,⟨Z353,(R u37 Z1876 37),Z2824,Z3996⟩,⟨(R u78 Z651 78),Z2045,(R u121 Z3039 121),Z4134⟩,⟨(R u21 Z1078 21),(R u37 Z2290 37),Z3352,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3774⟩,⟨(R u1 Z420 1),(R u37 Z1907 37),Z2862,(R Z4028 u84 84)⟩,⟨Z795,Z2086,Z3158,Z4161⟩,⟨(R u21 Z1133 21),(R Z2354 u14 14),Z3488,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1723 36),Z2700,(R Z3900 u84 84)⟩,⟨(R Z481 u14 14),(R u37 Z1969 37),Z2909,Z4081⟩,⟨(R u114 Z928 114),(R Z2165 u110 110),Z3231,(R u114 Z928 114)⟩,⟨Z1201,Z2413,Z3525,Z1201⟩⟩,⟨⟨Z162,Z1791,(R u114 Z2791 114),(R Z3926 u76 76)⟩,⟨(R u91 Z558 91),(R u101 Z2000 101),(R u121 Z2936 121),Z4102⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2206,(R u96 Z3299 96),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1293,Z2444,Z3632,Z1293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1507,(R u114 Z2586 114),Z3745⟩,⟨(R Z376 u136 136),(R u101 Z1889 101),Z2832,Z4007⟩,⟨(R (R u78 Z718 78) u80 80),Z2052,(R u57 Z3106 57),Z4139⟩,⟨(R u21 Z1085 21),(R u101 Z2322 101),Z3422,(R u21 Z1085 21)⟩⟩,⟨⟨Z88,(R u96 (R u92 Z1650 92) 96),Z2626,Z3818⟩,⟨(R u65 Z437 65),(R u37 Z1913 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4033 u84 84)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1144 21),Z2385,Z3496,(R u21 Z1144 21)⟩⟩,⟨⟨Z141,Z1756,(R u37 (R u21 Z2720 21) 37),Z3908⟩,⟨(R (R Z509 u76 76) u90 90),(R u37 Z1973 37),(R u57 Z2924 57),Z4085⟩,⟨Z943,(R Z2169 u110 110),(R (R (R Z3236 u59 59) u64 64) u191 191),Z943⟩,⟨Z1218,(R u79 Z2417 79),Z3551,Z1218⟩⟩,⟨⟨(R u78 Z287 78),(R Z1813 u100 100),Z2795,(R Z3931 u76 76)⟩,⟨Z576,(R u36 Z2017 36),(R u121 Z2940 121),Z4118⟩,⟨(R u21 Z1046 21),Z2220,(R u96 Z3306 96),(R u21 Z1046 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u92 (R u91 Z1375 91) 92),(R (R Z2483 u80 80) u110 110),Z3661⟩,⟨Z300,(R u36 Z1831 36),Z2806,(R Z3938 u76 76)⟩,⟨Z618,(R u36 Z2024 36),(R u121 Z2945 121),Z4124⟩,⟨(R u85 Z1060 85),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3319,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z40 1),(R u78 Z1536 78),(R u114 Z2592 114),Z3753⟩,⟨(R Z404 u80 80),(R u101 Z1895 101),Z2841,(R (R Z4017 u84 84) u90 90)⟩,⟨(R u79 Z763 79),(R Z2060 u100 100),Z3129,Z4152⟩,⟨(R u85 Z1109 85),Z2340,Z3445,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1677 1) 37),Z2642,Z3825⟩,⟨Z463,(R u101 Z1938 101),Z2889,(R Z4041 u90 90)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2135,Z3206,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1168 85),Z2399,Z3505,(R u85 Z1168 85)⟩⟩,⟨⟨Z155,(R u36 Z1770 36),Z2753,Z3914⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 Z1987 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4093⟩,⟨(R u91 Z982 91),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3261 u95 95),(R u91 Z982 91)⟩,⟨(R Z1231 u84 84),(R u79 Z2426 79),Z3604,(R Z1231 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1452 21),(R (R Z2487 u80 80) u110 110),Z3668⟩,⟨(R u79 Z343 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2814,(R Z3984 u90 90)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z2030 36),(R u121 Z3036 121),Z4129⟩,⟨(R u85 Z1069 85),(R u37 Z2281 37),Z3325,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u78 Z1546 78),Z2607,Z3765⟩,⟨(R u1 Z411 1),(R u101 (R Z1904 u69 69) 101),Z2855,(R Z4024 u84 84)⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u57 Z2074 57),(R u121 Z3143 121),Z4158⟩,⟨Z1129,(R Z2351 u14 14),Z3471,Z1129⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1703 65) 101),Z2646,Z3871⟩,⟨Z475,(R u37 Z1959 37),Z2906,(R Z4046 u90 90)⟩,⟨Z897,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3210 u110 110),Z897⟩,⟨Z1188,Z2409,Z3521,Z1188⟩⟩,⟨⟨(R u36 Z159 36),(R u36 Z1775 36),(R Z2776 u50 50),(R Z3921 u76 76)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 Z1997 101),(R u121 Z2933 121),Z4099⟩,⟨Z995,Z2201,Z3293,Z995⟩,⟨(R Z1256 u27 27),Z2435,Z3611,(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1462 21),(R u114 Z2577 114),Z3697⟩,⟨Z370,(R u37 Z1880 37),Z2826,Z3998⟩,⟨(R u78 Z654 78),Z2046,(R u121 (R u91 Z3040 91) 121),Z4135⟩,⟨(R u21 Z1080 21),(R Z2299 u173 173),Z3372,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u92 Z1643 92) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3810⟩,⟨(R u1 Z421 1),(R u37 Z1908 37),Z2863,(R Z4029 u84 84)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u121 Z2093 121),Z3166,Z4163⟩,⟨(R u21 Z1140 21),(R Z2355 u14 14),Z3489,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1727 36),(R u37 (R u21 Z2710 21) 37),(R Z3901 u90 90)⟩,⟨(R Z484 u14 14),(R u37 Z1970 37),Z2910,Z4082⟩,⟨(R (R Z930 u84 84) u90 90),(R Z2166 u110 110),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z930 u84 84) u90 90)⟩,⟨(R Z1206 u32 32),Z2414,Z3545,(R Z1206 u32 32)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z1808,(R u114 Z2792 114),(R Z3927 u76 76)⟩,⟨Z566,Z2009,(R u121 Z2937 121),Z4114⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2217,(R u96 Z3300 96),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1294,Z2450,Z3633,Z1294⟩⟩⟩,⟨⟨⟨Z35,Z1518,(R u114 Z2588 114),Z3746⟩,⟨Z382,(R u101 Z1890 101),Z2837,Z4008⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z2053,(R u57 Z3111 57),Z4140⟩,⟨(R u85 Z1103 85),(R Z2325 u110 110),Z3424,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R (R Z1656 u80 80) u95 95) 96),Z2627,Z3820⟩,⟨(R u65 Z440 65),(R u101 Z1932 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4036 u90 90)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1154 u151 151),Z2387,Z3498,(R Z1154 u151 151)⟩⟩,⟨⟨Z149,(R u114 Z1757 114),(R u101 (R u85 Z2736 85) 101),Z3909⟩,⟨Z512,(R u37 Z1974 37),(R u57 Z2925 57),Z4086⟩,⟨Z946,Z2170,Z3245,Z946⟩,⟨(R u96 Z1222 96),(R u79 Z2418 79),Z3557,(R u96 Z1222 96)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1814 u100 100),(R u114 Z2796 114),(R Z3933 u76 76)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z2018 36),(R u121 Z2941 121),Z4119⟩,⟨(R u21 Z1050 21),Z2221,(R u96 Z3310 96),(R u21 Z1050 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3642,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u91 Z1393 91) u95 95),(R (R Z2484 u80 80) u110 110),Z3663⟩,⟨(R u79 Z331 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2811,(R Z3939 u76 76)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z2025,(R u121 (R u114 Z2977 114) 121),Z4126⟩,⟨(R u85 Z1062 85),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3321,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u96 (R u78 Z1540 78) 96),(R u114 Z2593 114),Z3755⟩,⟨(R Z405 u80 80),(R u101 Z1896 101),Z2849,(R Z4020 u84 84)⟩,⟨(R u79 Z765 79),Z2064,(R u121 Z3132 121),Z4153⟩,⟨(R u85 Z1110 85),Z2341,Z3447,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1678 1) 37),Z2643,Z3854⟩,⟨Z469,(R u101 Z1941 101),Z2896,(R Z4043 u90 90)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3207 u110 110),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1171 85),(R Z2404 u15 15),Z3506,(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u36 Z1771 36),Z2767,Z3916⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 Z1988 101),(R u121 Z2930 121),Z4094⟩,⟨(R Z985 u84 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3262 u95 95),(R Z985 u84 84)⟩,⟨Z1235,(R u79 Z2427 79),Z3606,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1456 21),Z2488,Z3670⟩,⟨(R u79 Z346 79),(R u37 Z1873 37),Z2815,Z3991⟩,⟨(R u79 (R u78 Z648 78) 79),Z2031,(R u121 Z3037 121),Z4131⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2284 37),Z3327,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2610,Z3769⟩,⟨(R u1 Z414 1),Z1905,Z2856,(R Z4025 u84 84)⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u57 Z2076 57),(R u121 Z3144 121),Z4159⟩,⟨(R u21 Z1130 21),(R Z2352 u14 14),Z3473,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1704 65) 101),(R u114 Z2674 114),(R Z3895 u76 76)⟩,⟨Z479,(R u37 Z1960 37),Z2907,(R Z4048 u90 90)⟩,⟨(R Z906 u50 50),Z2158,Z3211,(R Z906 u50 50)⟩,⟨Z1189,Z2411,Z3522,Z1189⟩⟩,⟨⟨(R u36 Z160 36),Z1782,(R Z2778 u50 50),(R (R Z3922 u76 76) u84 84)⟩,⟨(R u79 Z556 79),(R u101 Z1998 101),(R u121 Z2934 121),Z4100⟩,⟨Z1001,Z2203,(R u96 Z3294 96),Z1001⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2437,Z3612,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1496 u95 95),(R u114 Z2579 114),Z3703⟩,⟨Z373,(R u37 Z1885 37),Z2829,Z4000⟩,⟨(R u78 Z702 78),Z2047,(R u121 (R u91 Z3041 91) 121),Z4136⟩,⟨(R u21 Z1081 21),(R u101 Z2316 101),Z3412,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u92 Z1645 92) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3816⟩,⟨(R Z429 u137 137),(R u37 Z1910 37),Z2869,(R Z4030 u84 84)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u121 Z2096 121),Z3168,Z4164⟩,⟨(R u21 Z1141 21),Z2382,Z3491,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1737 u50 50),(R u37 (R u21 Z2716 21) 37),Z3905⟩,⟨(R u78 Z492 78),(R u37 Z1971 37),Z2911,Z4083⟩,⟨Z936,Z2167,(R (R (R Z3233 u59 59) u64 64) u191 191),Z936⟩,⟨(R u96 Z1216 96),(R u79 Z2415 79),Z3546,(R u96 Z1216 96)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1809,Z2793,(R Z3929 u76 76)⟩,⟨Z567,Z2011,(R u121 Z2938 121),Z4115⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2218,Z3304,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1296,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1521 u14 14) u32 32),(R u114 Z2589 114),Z3747⟩,⟨(R Z400 u80 80),(R u101 Z1891 101),Z2838,Z4010⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z2057,(R u57 Z3112 57),Z4148⟩,⟨(R u85 Z1106 85),Z2330,Z3425,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1659,Z2630,Z3821⟩,⟨Z455,(R u101 Z1934 101),(R (R Z2882 u52 52) u184 184),(R Z4037 u90 90)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1156 85),Z2388,Z3500,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u114 Z1758 114),(R u101 (R u85 Z2742 85) 101),Z3911⟩,⟨Z516,(R Z1983 u167 167),(R u57 Z2926 57),Z4090⟩,⟨(R Z957 u27 27),Z2181,Z3258,(R Z957 u27 27)⟩,⟨(R u96 Z1223 96),Z2420,Z3559,(R u96 Z1223 96)⟩⟩,⟨⟨(R u78 Z291 78),(R u36 Z1819 36),(R u114 Z2797 114),(R Z3934 u76 76)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2019,(R u121 Z2942 121),Z4120⟩,⟨(R u21 Z1052 21),Z2222,(R Z3311 u124 124),(R u21 Z1052 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2466,Z3644,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1447,(R (R Z2485 u80 80) u110 110),Z3665⟩,⟨(R u79 Z334 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2812,(R Z3981 u84 84)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z2028 36),(R u121 Z2978 121),Z4127⟩,⟨(R u85 Z1064 85),Z2276,Z3322,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1541 96),Z2594,Z3756⟩,⟨Z406,(R u101 Z1898 101),Z2850,(R Z4021 u84 84)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u57 Z2067 57),(R u121 Z3137 121),Z4154⟩,⟨(R u85 Z1111 85),Z2343,Z3469,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1692 65) 101),Z2644,Z3866⟩,⟨Z473,(R Z1957 u110 110),Z2897,(R Z4044 u90 90)⟩,⟨Z883,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3208 u110 110),Z883⟩,⟨(R Z1180 u95 95),(R Z2406 u15 15),Z3517,(R Z1180 u95 95)⟩⟩,⟨⟨(R u36 Z157 36),(R u36 Z1773 36),Z2768,Z3917⟩,⟨(R u79 Z551 79),(R u101 Z1995 101),(R u121 Z2931 121),Z4095⟩,⟨Z990,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3263 u95 95),Z990⟩,⟨(R u57 Z1242 57),(R u79 Z2428 79),Z3608,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1458 21),(R Z2511 u50 50),Z3689⟩,⟨(R Z349 u69 69),(R u37 Z1875 37),Z2823,Z3992⟩,⟨(R u78 Z650 78),Z2035,(R u121 (R u91 Z3038 91) 121),Z4132⟩,⟨(R u21 Z1077 21),(R u37 Z2287 37),Z3328,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1576 u15 15) u27 27) u32 32),Z2613,Z3773⟩,⟨(R u1 Z415 1),(R u37 Z1906 37),Z2859,(R Z4027 u84 84)⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u57 Z2080 57),(R u121 Z3150 121),Z4160⟩,⟨(R u21 Z1131 21),(R Z2353 u14 14),Z3475,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1712,(R (R (R Z2698 u84 84) u100 100) u124 124),Z3899⟩,⟨(R Z480 u14 14),(R u37 Z1961 37),Z2908,(R Z4049 u90 90)⟩,⟨(R Z908 u50 50),(R Z2164 u110 110),Z3225,(R Z908 u50 50)⟩,⟨Z1195,(R u79 Z2412 79),Z3524,Z1195⟩⟩,⟨⟨(R u36 Z161 36),Z1785,(R u114 Z2790 114),(R (R Z3923 u76 76) u90 90)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u101 Z1999 101),(R u121 Z2935 121),Z4101⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2205,Z3298,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2439,Z3613,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,(R u114 Z2583 114),Z3742⟩,⟨(R Z375 u136 136),(R u37 (R Z1888 u5 5) 37),Z2830,Z4004⟩,⟨(R u78 Z705 78),Z2051,Z3105,Z4137⟩,⟨(R u21 Z1083 21),(R u101 Z2317 101),Z3417,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1647 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3817⟩,⟨(R u65 Z434 65),(R u37 Z1911 37),Z2875,(R Z4032 u84 84)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2100 121),Z3178,Z4167⟩,⟨(R u21 Z1142 21),Z2383,Z3495,(R u21 Z1142 21)⟩⟩,⟨⟨Z139,(R u114 Z1755 114),(R u37 (R u21 Z2719 21) 37),Z3907⟩,⟨(R u78 Z503 78),(R u37 Z1972 37),(R u57 Z2923 57),Z4084⟩,⟨Z942,(R Z2168 u110 110),(R (R (R Z3234 u59 59) u64 64) u191 191),Z942⟩,⟨(R u96 Z1217 96),Z2416,Z3550,(R u96 Z1217 96)⟩⟩,⟨⟨(R u78 Z284 78),Z1811,Z2794,(R Z3930 u76 76)⟩,⟨Z570,(R u36 Z2016 36),(R u121 Z2939 121),Z4117⟩,⟨(R u21 Z1044 21),Z2219,(R u96 Z3305 96),(R u21 Z1044 21)⟩,⟨Z1305,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1524 u14 14) u32 32),(R u114 Z2590 114),Z3749⟩,⟨(R Z401 u80 80),(R u101 Z1892 101),Z2839,Z4014⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R Z2058 u100 100),(R u57 Z3117 57),Z4149⟩,⟨(R u85 Z1107 85),Z2332,Z3427,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1666 1) 37),Z2639,Z3823⟩,⟨Z459,(R u101 Z1935 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4039 u90 90)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2117,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1159 85),Z2390,Z3501,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1760 u100 100),(R u101 (R u85 Z2745 85) 101),Z3912⟩,⟨Z521,(R u101 Z1985 101),(R u57 Z2927 57),Z4091⟩,⟨(R Z962 u27 27),Z2185,(R Z3259 u95 95),(R Z962 u27 27)⟩,⟨Z1224,(R u79 Z2421 79),Z3560,Z1224⟩⟩,⟨⟨(R u78 Z293 78),(R u36 Z1822 36),(R u114 Z2798 114),(R Z3935 u76 76)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z2022 36),(R u121 Z2943 121),Z4122⟩,⟨(R u21 Z1057 21),Z2250,Z3317,(R u21 Z1057 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2478,Z3645,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
