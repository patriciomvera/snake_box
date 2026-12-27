import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965710602256) (lf 57349) (lf 57349)) (lf 101716705222821) (lf 1630279) (lf 69826438291503)) (node (node (lf 10268778629) (lf 116561118134336) (lf 10268778629) (lf 10268778629)) (lf 35737416622097) (lf 8707854109071898083468) (lf 16712130775)) (node (lf 12147957909) (lf 12953526441) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 122058542629006) (lf 1432213954964701230) (lf 140202699579599) (lf 3277107))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 483363) (lf 14027382981) (lf 16040960209)) (node (node (lf 9731956871) (lf 1597547) (lf 9731956871) (lf 9731956871)) (lf 106114751766673) (lf 16040714383) (lf 1153058410180837560)) (node (lf 18143619768329) (lf 1531963) (lf 16711885013) (lf 3227907)) (node (lf 303139) (lf 17114325167) (lf 15906414757) (lf 3260741))) (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 745549) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466515) (lf 5704933395) (lf 68726792364093)) (node (lf 155035032051730) (lf 35738221977645) (lf 14967070875) (lf 3277077)) (node (lf 12148121765) (lf 106115557171377) (lf 495452590436827174) (lf 3244369))) (node (node (node (lf 22541129293831) (lf 136350717116456) (lf 22541129293831) (lf 22541129293831)) (lf 7449468967) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 46730922074131) (lf 139654620758136) (lf 46730922074131) (lf 46730922074131)) (lf 9002857885867424759956) (lf 46734747664404) (lf 69827243663455)) (node (lf 14832607373) (lf 12953559213) (lf 14832804045) (lf 3326245)) (node (lf 15503581351) (lf 1614019) (lf 1925347) (lf 3309933)))) (node (node (node (node (lf 286727) (lf 116557896908816) (lf 286727) (lf 286727)) (lf 828759099802173604) (lf 12027664488512300269574) (lf 17114718439)) (node (node (lf 11342585993) (lf 15772155968) (lf 11342585993) (lf 11342585993)) (lf 35737416572945) (lf 7449747535) (lf 2089207)) (node (lf 117110136316053) (lf 16711622825) (lf 9076798002144061571270) (lf 17249067257)) (node (lf 4362346521) (lf 12953575599) (lf 1144036915530088654) (lf 3309885))) (node (node (node (lf 2483200005) (lf 126454038577176) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 14564253833) (lf 17248919761)) (node (node (lf 13892706439) (lf 16912449603) (lf 13892706439) (lf 13892706439)) (lf 12953460905) (lf 5436448785) (lf 8389615675)) (node (lf 17593863946248) (lf 4228341811) (lf 1117012018962530456) (lf 3318163)) (node (lf 1351717) (lf 35738356162593) (lf 134155586797732) (lf 3211591))) (node (node (node (lf 2617368583) (lf 16643981347) (lf 2617368583) (lf 2617368583)) (lf 12684992677) (lf 745539) (lf 2023669)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 29140480991253) (lf 14430150867) (lf 563017030879117372)) (node (lf 14698111123) (lf 11658630518499585720364) (lf 6241869909) (lf 3211543)) (node (lf 1368103) (lf 141300197695649) (lf 1108016365720846502) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 12080144436) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 7315529805) (lf 16980582645)) (node (lf 46732801155093) (lf 12416606375) (lf 121510599237829) (lf 69827176546398)) (node (lf 990895282853200012) (lf 139100905971885) (lf 1826911) (lf 3260711)) (node (lf 26940786647049) (lf 1613893) (lf 2072813) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 15771762704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802157192) (lf 13893165191) (lf 17114718383)) (node (node (lf 9731940485) (lf 14227767363) (lf 9731940485) (lf 9731940485)) (lf 97318524493969) (lf 14027448519) (lf 2039929)) (node (lf 117110136283269) (lf 136902151184565) (lf 1108007568621101254) (lf 141304224751809)) (node (lf 1319057) (lf 140200686117039) (lf 51683221176352) (lf 3244351))) (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 14564335753) (lf 140753462198448)) (node (node (lf 44533509398537) (lf 117661971955796) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 14027448465) (lf 17114833147)) (node (lf 119309428072601) (lf 16845889723) (lf 8255152219) (lf 3211529)) (node (lf 10773132750418740527108) (lf 35738289045536) (lf 61029942616135) (lf 3162443))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 1679555) (lf 2007219)) (node (node (lf 3422724115) (lf 139653412798566) (lf 3422724115) (lf 3422724115)) (lf 29140413874196) (lf 14430134419) (lf 141304224522429)) (node (lf 12684894363) (lf 12953559227) (lf 8389369941) (lf 3326231)) (node (lf 10847144907794593103878) (lf 9445602264933595480224) (lf 197920146923560) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 126455917625396) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 6241755149) (lf 2072821)) (node (lf 10182981059645083369476) (lf 135252682408114) (lf 9003002018649834406036) (lf 141304358985919)) (node (lf 14966841505) (lf 1564735) (lf 8523604055) (lf 3244331)) (node (lf 468396903785332744) (lf 1679557) (lf 16980484269) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (lf 876589) (lf 127008023109831) (lf 131407143362735)) (node (node (lf 13758472325) (lf 15435874371) (lf 13758472325) (lf 13758472325)) (lf 11879702673) (lf 16040714439) (lf 1153058410315284664)) (node (lf 1252047976952643590) (lf 136902151184553) (lf 119311441764505) (lf 3162371)) (node (lf 12953329809) (lf 17114325179) (lf 1859683) (lf 3350935))) (node (node (node (lf 11074183301) (lf 12885426211) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 118760544960648) (lf 140753327751344)) (node (node (lf 2951695242168969035784) (lf 136353669906516) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1482931) (lf 1712273) (lf 17114816699)) (node (lf 972878685320454292) (lf 1548349) (lf 14832853203) (lf 3326221)) (node (lf 99517145063557) (lf 141300197744825) (lf 495453140528414790) (lf 3293515))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 1794255) (lf 2023603)) (node (node (lf 14161240211) (lf 16913358972) (lf 14161240211) (lf 14161240211)) (lf 101716973625493) (lf 51132995510293) (lf 9445872513899808129212)) (node (lf 14832607387) (lf 16980091067) (lf 139103053766869) (lf 3195173)) (node (lf 11342766215) (lf 565315) (lf 876643) (lf 3309929))) (node (node (node (lf 11342520455) (lf 138550545711156) (lf 11342520455) (lf 11342520455)) (lf 8781505959783715618958) (lf 14832738501) (lf 2007221)) (node (lf 12147925139) (lf 12953526453) (lf 1761367) (lf 9445881521099734106302)) (node (lf 122056529363086) (lf 11732696719620923932718) (lf 12913288357382577635406) (lf 3178801)) (node (lf 101716168335525) (lf 1613957) (lf 15906480301) (lf 3342715))))) (node (node (node (node (node (lf 155653) (lf 105562780467216) (lf 155653) (lf 155653)) (lf 97318121808009) (lf 56630687948871) (lf 69826438094895)) (node (node (lf 11342520453) (lf 117660629778496) (lf 11342520453) (lf 11342520453)) (lf 35737416605737) (lf 1695823) (lf 2040055)) (node (lf 14295441557) (lf 12953526425) (lf 47834259308566) (lf 141304359002361)) (node (lf 1318945) (lf 12953575611) (lf 14967038159) (lf 3178813))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 876603) (lf 14564253893) (lf 16040960177)) (node (node (lf 11745239183) (lf 1925315) (lf 11745239183) (lf 11745239183)) (lf 12953460909) (lf 8781650092566125265038) (lf 2056315)) (node (lf 18143619751945) (lf 4228358203) (lf 14564368537) (lf 3252619)) (node (lf 319523) (lf 1581121) (lf 134156258132164) (lf 3293509))) (node (node (node (lf 1543577607) (lf 15435874339) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 876621) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824083) (lf 6107619411) (lf 68727664902236)) (node (lf 1269907) (lf 68723839311925) (lf 14698569883) (lf 3293461)) (node (lf 11611185285) (lf 141300197728441) (lf 127008828350631) (lf 3293521))) (node (node (node (lf 22541666164743) (lf 138549740404776) (lf 22541666164743) (lf 22541666164743)) (lf 4228243471) (lf 1679437) (lf 1859763)) (node (node (lf 46732801122323) (lf 139654889193596) (lf 46732801122323) (lf 46732801122323)) (lf 9002839869819446395028) (lf 50583239688212) (lf 69827243663423)) (node (lf 846764701211852940) (lf 139101174472877) (lf 16980353237) (lf 3162407)) (node (lf 15503515783) (lf 1630403) (lf 2056427) (lf 3342701)))) (node (node (node (node (lf 548871) (lf 117657408552976) (lf 548871) (lf 548871)) (lf 792726454291169416) (lf 12027736546106338197510) (lf 16040911055)) (node (node (lf 11342651529) (lf 136352327729216) (lf 11342651529) (lf 11342651529)) (lf 11215841098488869093392) (lf 6375989319) (lf 16577781975)) (node (lf 12147925125) (lf 16711622809) (lf 999917878962176198) (lf 141304358969537)) (node (lf 4362346513) (lf 1581247) (lf 6376104017) (lf 3326269))) (node (node (node (lf 4630683653) (lf 10201423896) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 14564335813) (lf 17248919729)) (node (node (lf 13892968591) (lf 16913031292) (lf 13892968591) (lf 13892968591)) (lf 11879653521) (lf 1513254010252525584) (lf 8523833435)) (node (lf 17593863929864) (lf 12819341499) (lf 1794139) (lf 3326211)) (node (lf 29140078370853) (lf 35738221944865) (lf 1099008066618687652) (lf 3227975))) (node (node (node (lf 2617434119) (lf 16912449571) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 876635) (lf 2056437)) (node (node (lf 1204243) (lf 15435915366) (lf 1204243) (lf 1204243)) (lf 33538661720085) (lf 14698586323) (lf 68726725247036)) (node (lf 12550627475) (lf 11658900736126696767532) (lf 8389369947) (lf 3227927)) (node (lf 56628003282983) (lf 7121298999747529801888) (lf 1108012517094375590) (lf 3293533))) (node (node (node (lf 9739988966106397196292) (lf 13087703092) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040468655) (lf 6241755205) (lf 2040053)) (node (lf 46732801122309) (lf 12819308711) (lf 121510599237781) (lf 69827176546366)) (node (lf 990895282450497676) (lf 16980091061) (lf 6376087639) (lf 3326247)) (node (lf 57727649128457) (lf 46734412128261) (lf 1941709) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (lf 385069) (lf 15503909063) (lf 16040714415)) (node (node (lf 11611021453) (lf 14228676692) (lf 11611021453) (lf 11611021453)) (lf 11879702697) (lf 14966989007) (lf 141303956283577)) (node (lf 47830433718291) (lf 101716973658265) (lf 1108007568553951430) (lf 17249050817)) (node (lf 1581217) (lf 17114341567) (lf 6308986912) (lf 3277119))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 128655344124076) (lf 118761216065732) (lf 130857723101360)) (node (node (lf 2951623176328392572936) (lf 126458065109076) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3959857203) (lf 1712333) (lf 16980599003)) (node (lf 119309428007049) (lf 12550824091) (lf 6376087635) (lf 3227913)) (node (lf 99517413531813) (lf 35738154827808) (lf 61029808365639) (lf 3195211))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 1794253) (lf 2056439)) (node (node (lf 5570224147) (lf 16643981419) (lf 5570224147) (lf 5570224147)) (lf 32988905898004) (lf 14698569875) (lf 9445872513900345131228)) (node (lf 14832328853) (lf 139101174472891) (lf 8389369933) (lf 3293467)) (node (lf 11745435815) (lf 9445602264933327044768) (lf 1925227) (lf 3162467))) (node (node (node (lf 9731907719) (lf 12080472116) (lf 9731907719) (lf 9731907719)) (lf 12819226767) (lf 14027432133) (lf 16980549845)) (node (lf 10268876947) (lf 135252279705766) (lf 9002984002601856041108) (lf 141304358887615)) (node (lf 14966546575) (lf 69823350956091) (lf 8523604047) (lf 3260715)) (node (lf 468400752277372936) (lf 13758931077) (lf 15906480301) (lf 3195259)))) (node (node (node (node (lf 1597587) (lf 92369177608216) (lf 1597587) (lf 1597587)) (lf 385059) (lf 118211393151111) (lf 140203773255855)) (node (node (lf 13758734477) (lf 15436636262) (lf 13758734477) (lf 13758734477)) (lf 106114751766697) (lf 13893165199) (lf 9445854497302812229816)) (node (lf 1253401) (lf 136902151184537) (lf 16711885015) (lf 3187075)) (node (lf 10805780625) (lf 1564847) (lf 13060772241828601151522) (lf 3178821))) (node (node (node (lf 13221666949) (lf 548899) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 118761216065672) (lf 1007715)) (node (node (lf 79724190736521) (lf 138552693194836) (lf 79724190736521) (lf 79724190736521)) (lf 12550840499) (lf 1728595) (lf 16846119099)) (node (lf 972878684850651272) (lf 35738222026805) (lf 16846135515) (lf 3326223)) (node (lf 12148088997) (lf 106115691323553) (lf 495453140528414758) (lf 3342667))) (node (node (node (lf 891803995215036551) (lf 126455112319016) (lf 891803995215036551) (lf 891803995215036551)) (lf 4228259887) (lf 1925327) (lf 2056419)) (node (node (lf 945853788618653843) (lf 17046683755) (lf 945853788618653843) (lf 945853788618653843)) (lf 103915996881045) (lf 50583239802948) (lf 9335178535360133824700)) (node (lf 12684894357) (lf 106115557138605) (lf 14832853205) (lf 3227941)) (node (lf 15503532199) (lf 581699) (lf 1007723) (lf 3178861))) (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 15906480325) (lf 16443416757)) (node (lf 14295408787) (lf 12416622761) (lf 52232641470535) (lf 9445881521099733975230)) (node (lf 122058542678170) (lf 1432213955031851066) (lf 140202699612375) (lf 3211569)) (node (lf 101716705222823) (lf 14295867589) (lf 139104127393965) (lf 83572547584016))))) (node (node (node (node (node (lf 286725) (lf 9664225296) (lf 286725) (lf 286725)) (lf 101716168319113) (lf 56630151012359) (lf 13503516619794991923246)) (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 5436465223) (lf 17114783975)) (node (lf 99516071190661) (lf 16711688377) (lf 51682885550102) (lf 17249067261)) (node (lf 35736342700049) (lf 12953575611) (lf 17114587351) (lf 3244349))) (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 13356277897) (lf 17248936145)) (node (node (lf 13892722831) (lf 16643981379) (lf 13892722831) (lf 13892722831)) (lf 11879686289) (lf 1712209) (lf 8523849851)) (node (lf 17593863946260) (lf 4094124083) (lf 136903762026649) (lf 3260675)) (node (lf 417827) (lf 35738356260913) (lf 134156258132132) (lf 3342661))) (node (node (node (lf 2617319431) (lf 876579) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 745551) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 136353804124246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 5839151123) (lf 68727664902204)) (node (lf 1532059) (lf 68723839311917) (lf 9224371956933029675162) (lf 3326229)) (node (lf 12148056197) (lf 141300197728433) (lf 131407143297191) (lf 3195219))) (node (node (node (lf 13745036271621) (lf 139649252048936) (lf 13745036271621) (lf 13745036271621)) (lf 7449600047) (lf 5436448837) (lf 1728691)) (node (lf 29138736029701) (lf 9002857884217955877012) (lf 121510599237843) (lf 69827243532351)) (node (lf 990879889287708812) (lf 16980123837) (lf 16980353229) (lf 3211559)) (node (lf 1035923583082487942) (lf 1728707) (lf 1941613) (lf 3211631)))) (node (node (node (node (lf 286739) (lf 126453501706256) (lf 286739) (lf 286739)) (lf 828755251310133384) (lf 14430101703) (lf 16040911023)) (node (node (lf 6198790635083801870468) (lf 138551351017536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11215908654132681342992) (lf 7449731143) (lf 2023655)) (node (lf 14295408773) (lf 106115288703145) (lf 1108007568621101266) (lf 17249067201)) (node (lf 1297071879269580816) (lf 17114341567) (lf 6376103969) (lf 3162431))) (node (node (node (lf 4630814725) (lf 15771828248) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 14027366537) (lf 15906513073)) (node (node (lf 927837190414786694) (lf 17046683715) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460881) (lf 1712335) (lf 8523833403)) (node (lf 101715094446217) (lf 12685107355) (lf 6376104027) (lf 3350935)) (node (lf 29139809902597) (lf 35738289143856) (lf 134156257886372) (lf 3293511))) (node (node (node (lf 4764917767) (lf 17046683683) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 12175328519692063703106) (lf 2007267)) (node (node (lf 1543675923) (lf 15772467302) (lf 1543675923) (lf 1543675923)) (lf 32988906012708) (lf 14295916691) (lf 141304224768221)) (node (lf 14698373275) (lf 11658900734477227950124) (lf 68725718605909) (lf 3277079)) (node (lf 56627600613383) (lf 9445602264933595545776) (lf 1108016365720617126) (lf 3342685))) (node (node (node (lf 9740061023700435124228) (lf 116560312827956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 7315497029) (lf 16712114389)) (node (lf 10182836929063844724740) (lf 104465954128038) (lf 9003002018649834406084) (lf 69827176415294)) (node (lf 990895282853150860) (lf 16980091053) (lf 8523604059) (lf 3162411)) (node (lf 216195324652584968) (lf 1459208065340948484) (lf 1941677) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 138548129792016) (lf 1597573) (lf 1597573)) (lf 368675) (lf 14430036103) (lf 140203773452495)) (node (node (lf 13758505101) (lf 14362001475) (lf 13758505101) (lf 13758505101)) (lf 106114751783057) (lf 16040730831) (lf 141303956054201)) (node (lf 47830433718279) (lf 136901614280857) (lf 14564384981) (lf 17249018049)) (node (lf 10805780625) (lf 1564859) (lf 6308888608) (lf 3309887))) (node (node (node (lf 11074117765) (lf 11274616867) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 972891882010476680) (lf 1153052362329948336)) (node (node (lf 2951695242168969052172) (lf 14227955796) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3557187603) (lf 14027432081) (lf 16980598971)) (node (lf 828750302635262088) (lf 16845856923) (lf 4501428942933745877018) (lf 3293449)) (node (lf 95119098552453) (lf 106115691421857) (lf 56631493189671) (lf 3244363))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 1925325) (lf 2023651)) (node (node (lf 10403094675) (lf 16644923512) (lf 10403094675) (lf 10403094675)) (lf 103916265447589) (lf 8043744303020015894674) (lf 9445872513900345131196)) (node (lf 12684845197) (lf 12685107381) (lf 68725718556749) (lf 3293473)) (node (lf 96218610196615) (lf 9445602263833815416992) (lf 893035) (lf 3309923))) (node (node (node (lf 92919001325703) (lf 15772057652) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 14832771277) (lf 16980549813)) (node (lf 99516071190675) (lf 135252682408102) (lf 9003002017000365523092) (lf 141304358756543)) (node (lf 14966841487) (lf 69823350956079) (lf 69825364451415) (lf 3309867)) (node (lf 468400752277356552) (lf 1745093) (lf 16980484301) (lf 3219847)))) (node (node (node (node (lf 106662426886276) (lf 98966247473176) (lf 106662426886276) (lf 106662426886276)) (lf 483375) (lf 127008023044231) (lf 9372022478413690945710)) (node (node (lf 918828891648401540) (lf 876611) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 16040845519) (lf 1121531563521802424)) (node (lf 18143619768341) (lf 136901614182553) (lf 14564384921) (lf 3195139)) (node (lf 12953329817) (lf 17114325167) (lf 1892579) (lf 3195205))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 118761216049288) (lf 1007699)) (node (node (lf 97316511015049) (lf 139652204838996) (lf 97316511015049) (lf 97316511015049)) (lf 12148170899) (lf 5839167571) (lf 9372081034554964132026)) (node (lf 972878685320454280) (lf 68723839311931) (lf 14832853147) (lf 3178773)) (node (lf 11342749829) (lf 141300197744817) (lf 468430992672604198) (lf 3178833))) (node (node (node (lf 1122313) (lf 11275165736) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 1794243) (lf 2056403)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 6936804533563976614036) (lf 414377900465750036) (lf 9445872510601273245884)) (node (lf 14832377997) (lf 12953559221) (lf 16980353243) (lf 3260709)) (node (lf 127004935774343) (lf 680003) (lf 1941739) (lf 3195245))) (node (node (node (lf 9731907717) (lf 12885450816) (lf 9731907717) (lf 9731907717)) (lf 35737416622121) (lf 13758931085) (lf 17114800375)) (node (lf 117110136283283) (lf 12416622745) (lf 52232641372183) (lf 9445881521099197104318)) (node (lf 999903581619568782) (lf 11732696719620923932718) (lf 14967070935) (lf 3195187)) (node (lf 97318121824393) (lf 13758931077) (lf 1957999) (lf 9663963152))))) (node (node (node (node (node (lf 155655) (lf 13087408144) (lf 155655) (lf 155655)) (lf 6789194545579406164104) (lf 56630687883271) (lf 13503584176538449985582)) (node (node (lf 10268844169) (lf 12885778496) (lf 10268844169) (lf 10268844169)) (lf 35737416605713) (lf 6376005711) (lf 17114783959)) (node (lf 117108257235077) (lf 12416524441) (lf 122610110881991) (lf 141304359002305)) (node (lf 2214797329) (lf 140200686117051) (lf 17114587343) (lf 3277117))) (node (node (node (lf 1409392645) (lf 117657945423896) (lf 1409392645) (lf 1409392645)) (lf 1433773) (lf 14564335815) (lf 17248936113)) (node (node (lf 11745222791) (lf 16644595832) (lf 11745222791) (lf 11745222791)) (lf 106114751733905) (lf 5436465169) (lf 8389615707)) (node (lf 13745371906056) (lf 8254890043) (lf 16711884953) (lf 3293443)) (node (lf 811043) (lf 35738356260897) (lf 129757540286628) (lf 3162439))) (node (node (node (lf 4764803079) (lf 1925155) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 876623) (lf 67076786634802)) (node (node (lf 7674638256168252850312) (lf 138552827412566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661834773) (lf 102157552558725185994768402) (lf 68727664771132)) (node (lf 1794203) (lf 68723570810925) (lf 1810525) (lf 3162391)) (node (lf 810742502202318980) (lf 141300197695665) (lf 1108016365720846534) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 105565196386356) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 6241787981) (lf 9224480056518695862450)) (node (lf 46730922074117) (lf 9002857885867424645268) (lf 119311307530389) (lf 69826438225983)) (node (lf 990895282853200020) (lf 12685058221) (lf 1135028616763703500) (lf 3227943)) (node (lf 1384489) (lf 1859779) (lf 1639370194860736556) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 9664552976) (lf 548883) (lf 548883)) (lf 828759099802173576) (lf 15503843527) (lf 17114718415)) (node (node (lf 1207006484530044932) (lf 139650862661696) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 106114751783081) (lf 7449862223) (lf 2023639)) (node (lf 14295670933) (lf 106115288703129) (lf 1108004270019068102) (lf 17249050873)) (node (lf 1319065) (lf 12953575599) (lf 6308986960) (lf 3211583))) (node (node (node (lf 10000343173) (lf 136349643374616) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 14564237449) (lf 140753462198480)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 7084346957107568115856) (lf 14027448465) (lf 114248139091603012690067514)) (node (lf 119309428007061) (lf 16845873339) (lf 6241869907) (lf 3178761)) (node (lf 10773096719422698307588) (lf 35738289143840) (lf 1892455) (lf 3342663))) (node (node (node (lf 4765048839) (lf 98967321215016) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 1695949) (lf 2007251)) (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 32988906012692) (lf 14698602707) (lf 141304224653533)) (node (lf 10805797013) (lf 106115557187765) (lf 6241820749) (lf 3293463)) (node (lf 10846892702916925472774) (lf 9445602264933595545760) (lf 66527500754985) (lf 3211615))) (node (node (node (lf 84122371432583) (lf 117659824472116) (lf 84122371432583) (lf 84122371432583)) (lf 11745419407) (lf 7315628109) (lf 16712114357)) (node (lf 10182981044251920580612) (lf 1107989974287270054) (lf 8117540287063797563540) (lf 69826371108926)) (node (lf 14966595739) (lf 9298023808194401697964) (lf 6376054863) (lf 3195179)) (node (lf 468400752277372964) (lf 14295867589) (lf 16980484301) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 139647641436176) (lf 1204359) (lf 1204359)) (lf 483373) (lf 15503777927) (lf 140203773452463)) (node (node (lf 11610988677) (lf 14362894422) (lf 11610988677) (lf 11610988677)) (lf 12953460911) (lf 14966972615) (lf 1153058410315284696)) (node (lf 1252013892092182534) (lf 106115288604825) (lf 136903762043093) (lf 1157564759124410560)) (node (lf 12953329817) (lf 17114325179) (lf 6174670880) (lf 3326271))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 114362498449544) (lf 140753461969072)) (node (node (lf 2951695242168969052168) (lf 15772319828) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 11289668610479358230546) (lf 14027432081) (lf 17114816731)) (node (lf 972865490711117960) (lf 9224227824150620029082) (lf 14967087323) (lf 3326217)) (node (lf 11611218085) (lf 106115691389105) (lf 61029808136231) (lf 3260747))) (node (node (node (lf 13355835527) (lf 116559507521576) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 1695939) (lf 2023635)) (node (node (lf 14161191059) (lf 16912449643) (lf 14161191059) (lf 14161191059)) (lf 103916265447573) (lf 1744981) (lf 9445872513900345000124)) (node (lf 14832328845) (lf 139100906021045) (lf 12839492372788973043788) (lf 3178789)) (node (lf 127005338443943) (lf 1597507) (lf 909419) (lf 3342691))) (node (node (node (lf 10268778631) (lf 136351522422836) (lf 10268778631) (lf 10268778631)) (lf 16040452239) (lf 15906513101) (lf 2007253)) (node (lf 117108257235091) (lf 135252682358950) (lf 9003002018649834291348) (lf 9445881521099734106334)) (node (lf 104464343318670) (lf 1432179870104240174) (lf 69825364418639) (lf 3326251)) (node (lf 97318121824421) (lf 14295801989) (lf 16980484269) (lf 3277179)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 876591) (lf 8486466157489704943750) (lf 17248936173)) (node (node (lf 1216014783430647814) (lf 1925187) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879686313) (lf 14966972559) (lf 1153058410315055288)) (node (lf 13745439023113) (lf 9150449853405299277976) (lf 136903762043033) (lf 3219847)) (node (lf 12953329809) (lf 2089151) (lf 15906660517) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 14227767331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 647245) (lf 1007667)) (node (node (lf 97317584773257) (lf 126458199326806) (lf 97317584773257) (lf 97317584773257)) (lf 1532083) (lf 6107603027) (lf 2072701)) (node (lf 7969822190145161560200) (lf 68723570860085) (lf 16846151899) (lf 3227925)) (node (lf 99517413499013) (lf 141300197744801) (lf 495453140528185382) (lf 3211601))) (node (node (node (lf 13745036271623) (lf 15771959336) (lf 13745036271623) (lf 13745036271623)) (lf 4228243495) (lf 1925339) (lf 2056371)) (node (node (lf 29138736029715) (lf 138555109113976) (lf 29138736029715) (lf 29138736029715)) (lf 9002857885867424759972) (lf 50583239802900) (lf 2089087)) (node (lf 14832607393) (lf 139101174472885) (lf 139103053717709) (lf 3309861)) (node (lf 11745419399) (lf 811075) (lf 1958123) (lf 3244397))) (node (node (node (lf 92919001325701) (lf 13087801408) (lf 92919001325701) (lf 92919001325701)) (lf 26941189333009) (lf 15906611405) (lf 16712130791)) (node (lf 10268876933) (lf 16711622837) (lf 51682885648454) (lf 9445881518900173848766)) (node (lf 122058542678158) (lf 1432213955031851054) (lf 17114587355) (lf 3227955)) (node (lf 101716168335497) (lf 14295801989) (lf 69826438291535) (lf 92368640737296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13fa357c5db0d5d 0x1b6a472c4030ade 0x196417a48e78ac6 0x3a409242ed85da) (w 0xb7432882e685eb 0xb9e15c82f085bb 0x1402474c6a50dd9 0x92c0b148eb897a)) (q (w 0x18f426d48ed8492 0xe4411948ef8d86 0x18f43764387870e 0x11f623e809c91e3) (w 0x1b6636e864b0db1 0xb8236ec0e9059d 0x1422479c35d061e 0x4247ac6870b02))) (q (q (w 0xbda47bc06300ce 0x8cc1ce86f904e2 0x23e636c835906da 0x169e2d3864d0b59) (w 0x7fe0ff81fd0795 0x17222d6c2770159 0x140247dc6590cc6 0x3ec00e48fd8c8a)) (q (w 0x23fe27684f10076 0x13be27b864f09dd 0x13de33986b10da5 0x1432480c4bd09bd) (w 0x195c28849038d0e 0x1446206850b8a16 0x444482c3f709e5 0x1da63f48768920f)))) (q (q (q (w 0x2426445831d10a1 0x22ea485c5e910f1 0x194c369490d8bd2 0xc4c1878850921f) (w 0xe141c782329223 0x21dc290886c870b 0x245629088809227 0x148c45c49179116)) (q (w 0x148441249198a4e 0x21b248dc919105e 0x1c1c36b491d8a46 0xc6c484491f8d62) (w 0x1c2c381888c8637 0x238c388888e9243 0x192434f49219242 0x1fd43d9469f8d42))) (q (q (w 0xc6c18b88608d43 0x1ac436b431b9212 0xd7c33a891e9213 0x249625e84fe9247) (w 0x16a493c6690d2d 0xe7c1764929882a 0x1a241cf82f09257 0x24be2f485a2925b)) (q (w 0x24c6181830710a1 0x24c440d8301103d 0x24d6496888e9267 0x20ba49bc4130a1d) (w 0xc6c40d881f0632 0x24e631e86e88637 0x244440d830d103d 0x24f61f784ec9277))))) (q (q (q (q (w 0x1b5226ec4bd09b9 0xae4496493f8d62 0x250e20a850a9283 0x45a4a2c18f0279) (w 0x63c0bb49478e92 0x252e32c82e09293 0x21da4a6c29b0465 0xfbc277494f8a4e)) (q (w 0x254e0c7817892a3 0x2556337866910f1 0x255e4aa86830d39 0x1d3a4acc5e90db1) (w 0x19cc45c47298e52 0xc5c427474f8cd2 0x21b2488c91110ce 0x1ee24adc6750ce6))) (q (q (w 0x89422687750fa2 0x257e308823292bb 0x76417949618bbe 0x3f415e82e092c7) (w 0x259e15483cc92cb 0xb724b4c4150039 0xdc4178496b8366 0x25be1c983d292db)) (q (w 0xce436b4971832e 0x1cb43bb49738a8e 0x193c2874777844a 0x25d634084150d3a) (w 0xbc24bbc4c909e1 0x76417649798d12 0xbc24bec38b12f7 0x19d436b497f8582)))) (q (q (q (w 0x1614481498186d6 0x26160c781369307 0x21b23a5c7ef0e95 0x13c24c3c1010206) (w 0x11824c4c5630ce6 0x213a4c5c55b0ac2 0x10ea4c6c2fd060e 0x1d424c7c43908e6)) (q (w 0x264608b87518e5a 0x724c9c2430465 0xc1c42e48a7914e 0x15942f786d8932b) (w 0x266625e84e0932f 0x16524cdc4150a1d 0x1a342e6499d8ae2 0x26861b582e0933f))) (q (q (w 0x8ca4d1c1d305d9 0xf8c4b449a5872e 0x269e35586ec92d3 0x26a632b866505e5) (w 0x11824d5c68905e5 0x191427049ad8aba 0x1dd63ba8224935f 0x1b4a4d8c4990c39)) (q (w 0x151247cc8f90ca2 0x8424d9c4d30292 0xa7c31c49b5853e 0x23c428049b78be2) (w 0x674080813e9373 0xae433a89a09377 0x26f6154820e9343 0x26fe0ce836507a9)))))) (q (q (q (q (q (w 0x23fa4e0c0390b51 0x14ec33348ff9316 0xfbc08684ee9317 0x1334230801d0ac2) (w 0x254247fc8ff0996 0xfd427949c38ac2 0x271e0438136938b 0x10f24e4c5e50b49)) (q (w 0x1b1a4e5c4a500ba 0x11dc2d149cd8d4a 0xbfc40e49cf88e6 0x17ac31949d18616) (w 0x19ac34e49d3894a 0x275e07f813e93ab 0x125c4ecc5410b11 0x16a24edc17f02ee))) (q (q (w 0x1aec33349dd87ea 0x278632282ce93bf 0xf8c207852111fd 0x19b441688ff80b2) (w 0x24f62af893c93c7 0x181422686a10fc9 0x16924f2c3750fcb 0x27a60f789e78352)) (q (w 0x1bda4f5c19102fd 0x1fbc39049ed8d62 0x27c6008877113df 0x17944f9c3e90b45) (w 0x27de1b4823293eb 0x27da4fcc54709e9 0x27ee17089f786ae 0x113400889ef0f69)))) (q (q (q (w 0x27f62f286c493df 0x4438e871f128d 0x27fe2b884fe8e3f 0x1b0a500c5e50b45) (w 0x15124fac4db13ea 0x15742a24a03828e 0x17d42d14a05828e 0x282619c82e0940f)) (q (w 0x282e1ac836d0465 0x16924d6c5651359 0x1cb43954a0d8376 0x1cb615e80da8e57) (w 0x8ca4e4c9c90d85 0xb8c17083950492 0x72507c2b905ce 0xafc3334a1181f2))) (q (q (w 0x28561c582f09427 0x20ca4f9c9f309b5 0x1e6c1f64a1793fe 0x11343d88a198e36) (w 0x287607c89a09437 0x268250fc2bf0465 0x1c2450b4a218216 0x10042098827097a)) (q (w 0x50250bc9e3104a 0x104c41340cf819e 0x288e35286c28283 0x199a512c56909fd) (w 0x17ec1194a278d66 0x1b5c35986b508c2 0x17ee4d68a0b0db2 0x1b0a4d6c19307a1))))) (q (q (q (q (w 0x10044ff4a299402 0x5044f18825097a 0x28ae0d482d08283 0xf3a0a0c1411065) (w 0x1a8c3634a2d8706 0x207c1a182eb0df2 0x5042a8830513a2 0x1a642e289e3104a)) (q (w 0x28be3358a170cfe 0x141c2b48925104d 0x19a435886970dee 0x28bc41845078802) (w 0x209450b81410a0e 0x5062e2867f13c6 0x1a5a283c1890b25 0x191416849258cd6))) (q (q (w 0x17cc23049e381d2 0xf8c31b86310922 0x108c2a88a28942f 0x1be432586a30d2e) (w 0x91c3174a2985d6 0x19ac34c4a2f8c6e 0x171433f8a291463 0x145c34b4a298b86)) (q (w 0x6241d74a338cda 0x1a5a51bc343146b 0x28ee3368a398a42 0xeca500ca010d89) (w 0x109c31b4a3d8686 0x22dc50b8232947f 0x290651f86970cda 0x290412384270c5d)))) (q (q (q (w 0x192c35c82330d2e 0x1bfc37c857f0bc6 0x8cc2138a2e848f 0x1a6434f866d116e) (w 0x78412382eb072e 0x91e51485c50cfe 0x1a5a1cbc6b90465 0x9ec1d94915922a)) (q (w 0x1a444898343147e 0xbfc48a81890b8a 0x245633f8697060a 0x2452514c1450465) (w 0xe1248ac1410cd6 0x28fe1ea83d306c2 0x19fc5184a418326 0x17943614915922a))) (q (q (w 0x291631e84de9487 0x291e39187210021 0x27260d4866b1391 0xd0c16782d30c7e) (w 0xc145184a498aa2 0x293633585a29497 0x292a527c9c905a1 0x170c524888f0cfe)) (q (w 0x24540a080e9048e 0x292e32284de9493 0x6a42d34a518aa2 0x170c5288a4e94a7) (w 0x3a452485510d4a 0xf42524c9150282 0x292c1684a4f833e 0x29460a2817a9497))))))) (q (q (q (q (q (q (w 0x27fa52ac3390d8d 0x104c4378a57897a 0x1a40944a598802 0x297617f887a94b7) (w 0x296252fc67f0d32 0x19ac34c8a5f05fe 0x19fc12389151492 0x245626789de848f)) (q (w 0x1fb2524c3430d8d 0x11b43614a598eee 0x29860fb85a694bf 0x1ec438d87db0bcd) (w 0xe45084a63889a 0x78450f82f09423 0x299e06e84e294cb 0x199a534c2b905bd))) (q (q (w 0x8cc53282bf0662 0x75c1194a6b83c2 0x29be1b886ea94db 0x29a24f8c9f10449) (w 0x3a45254a718382 0x29d631f82ce94e7 0x2926524834301d2 0x89253bc851109e)) (q (w 0x18f436147718ee2 0x1ed42264a7989be 0xd3e1a7823294f7 0xd561b383550465) (w 0x18f43634a7d9112 0x238a540c4db14ff 0x280a541c7090e1e 0xb42542c6b70afe)))) (q (q (q (w 0x9241704a87935e 0x29ae0e08a6a9513 0x952545c0e905a1 0x2440b64a8d8126) (w 0x2a4617f8a68951f 0xb9a549c5f70db5 0x17dc2d24a9585fe 0x2a661f484e0952f)) (q (w 0x4254dc63f0dd9 0xf2a38dc71b0e32 0x28441704a9d8716 0xae417f83551522) (w 0x7406b8a6a9423 0x170c54882e10072 0x236433f82ff0572 0x2a52535c3e300b2))) (q (q (w 0x16a40e082330656 0xbfc34e842314d6 0x23642e1867f03c2 0x1c8447b812a94d7) (w 0x118c22687b50e46 0x1c0435b840f08c2 0x15a42b7856b11c6 0x140c27f89ff0226)) (q (w 0x171433f840107c6 0x22a442588d911ae 0x286438c47218312 0x1c8444647198022) (w 0x76c18282eb10c6 0x29ac43c80e9097a 0x1c8e0a08413118e 0x1a6425e89ff1241))))) (q (q (q (q (w 0xe7c39047b58cfe 0x218c25e89ff11c6 0x1ed420080e903b6 0x100453588790e46) (w 0x19ac20988c70282 0x154407489008e43 0x1ed61f484da8e47 0xe5a47bc5690b25)) (q (w 0x15442c943978bc6 0x1c0435189f49243 0x19fc1cf89210ad2 0x12f433585c30b8a) (w 0x28424fac1890aa2 0x237443d8a1983c2 0x19ac02c83e313ea 0x2374508887a93eb))) (q (q (w 0x2224508886694d7 0x27d40f08a6b0e16 0x27fc335805907c6 0x2a2a4fac4bd0802) (w 0x1c02508c1a1034a 0x2a7e35b8a6b8afe 0x29ca4fac72313e9 0x1c2c46486a51392)) (q (w 0x15442e18a491106 0x504209824713ea 0x1641f18a189393 0x21bc4618a198cd6) (w 0x1c8412389f51392 0xf2a390c1410826 0x1e3c1bb49c98332 0x11343d987f513eb)))) (q (q (q (w 0x2a8e15f83369543 0x140a552c70f0e41 0x1ac437c4aa7897a 0x2aae46185fa9553) (w 0x2aac52b88dd0bf5 0xbac554840107c6 0x103c34c85c503c2 0x19fc3908669154a)) (q (w 0xc1444147218826 0x2aae1828698954b 0x994302837314b1 0x17ea52cc6e90dda) (w 0xf8c2078521116e 0x1c84334867f0d2e 0x104c45845fb83c2 0x2abe2528594955b))) (q (q (w 0x27ea2fdc70f0bf5 0x148434e49fb8572 0x16a2559c2ff1563 0x64c1e54ab587fe) (w 0x19bc33f8ab2956f 0x2acc45b8a189567 0xd741704a198e42 0x1c0255cc0dd1567)) (q (w 0x2af62b48abb873e 0x165255fc0e50255 0x28f41418a590912 0x22d441f85af0dd2) (w 0x1a9438a88810312 0x22f42b88709117a 0x5040ed88570e12 0x22ec1238a1910da)))))) (q (q (q (q (q (w 0x1c8455685fb0e42 0x91e0a181668283 0x17ee0a0866d11fd 0x1b1a390c0930189) (w 0x169247fc2cf0c7e 0xa9406241f783ee 0x2ab61ff84ee9433 0x602560c3f509d9)) (q (w 0x15c44324ac381aa 0xb043334ac590b2 0x50c06d4ac7899a 0x133416080fb1593) (w 0x2b361cc87009597 0x12ec4ff870911b9 0x17ec2f188c30cce 0x104c51d85c30802))) (q (q (w 0x19fc290869d05d2 0x1a720a0c1410cda 0x149c4ea45c38a4e 0x50633f81410616) (w 0x13c22fdc085018d 0x51c0b34a3b8ac6 0x2b460c78138959f 0x137a569c0d502f1)) (q (w 0x13242864ad581ba 0xcd4199866695af 0x113435087ce8667 0xcb41b745798af2) (w 0x1a8635c8acc865b 0x4fa3e7c26f0159 0x2b36293831d0116 0x165a56cc2890765)))) (q (q (q (w 0xc2c34e4adb8aa2 0x2b7e28f8add8cd6 0xc5618a866f0d39 0xd3a570c18b0b2d) (w 0x714171434f86b6 0x17ee15585fa95c7 0x2b9633782ff0d31 0x2b9e33782ff0d39)) (q (w 0x10f2574c0810879 0x19b45584aeb8062 0x18dc23b86309563 0x2bbe05180c695db) (w 0x1a3c578c4d10a1d 0xd441b0823295e7 0x1e763fa879c86a3 0x257257ac05905e5))) (q (q (w 0x21da57bc5ff0c02 0x16742e44af98cd6 0x2bf613681e495f7 0x2bf257fc0510279) (w 0x143c17982f115ea 0x275634189d495fb 0xa5c11983511459 0x1ba2516ca3f0546)) (q (w 0xa8c1c24a3f8d4a 0x275a580c3cf07aa 0x28c13c49d78102 0x2c160f082ee9607) (w 0x171a583c145066d 0x17a436a4b098bfa 0x264e13489929617 0x5fa586c0530b95))))) (q (q (q (q (w 0x198c1714b0f814e 0x1cac0084b118c9a 0x167434585ca8e57 0x2c5614b834e9627) (w 0xf541e98389069d 0x2b8e33c8ae2962f 0x31a58cc0a302fd 0xe744d24b1b8142)) (q (w 0x2c7613882ee934b 0xae4173826d05e5 0x2c8634682e6963f 0xb8a591c4170875) (w 0xdc41764a899512 0x26941734b258392 0x2ca601a816c964f 0x283a595c6a30db5))) (q (q (w 0x1a245934a0f963e 0xe3434482e6964f 0x2cbe05284a2965b 0x168a598c3970df1) (w 0x8ca599c5eb07e2 0x2c2259ac36306a6 0x2cde3748b098802 0x1be259cc6710da9)) (q (w 0x16742e34b3b8cbe 0x2cfe1c582ec967b 0xe5a5a0c6a50dd5 0x2d0e37f86fb0c22) (w 0x2c5658b8b151601 0x1bea58bc65b0b55 0x2d161cb82330732 0x1bf637e86530dfd)))) (q (q (q (w 0x11f22d6c4a10b59 0x1543e74037806e 0x1af62f186bc88fb 0x107a30ec5df0c39) (w 0xf9426a441f87c6 0x1bfe2ef89b089ab 0x2a523e7c66f1521 0x1a0451949b18d06)) (q (w 0x2a463418ae49467 0x2502572c2f91659 0x4044794b2d85fa 0x179e2ea85e691e7) (w 0x7420e7c1a3039d 0x69415b41d18346 0x131e1ee84c6856f 0x10221f6c3d907d9))) (q (q (w 0xf6c205440987b6 0x181e2eb86068817 0x166a302c5d70c09 0x6840d7459b8bb2) (w 0x6c60d081b0835f 0x27724ddc30f1375 0x19c454b49dd8cee 0x2ad633b8ab4952f)) (q (w 0x25d24abc30912ad 0x1a3453249758a36 0x285e1158a1694cb 0x2bda4fdc67513f5) (w 0x1ac447c4af78bae 0x1c9e393801091f3 0x4238ec71d0021 0x1db411240118e4a)))))))) (q (q (q (q (q (q (q (w 0x1db63b782248e4b 0xada112c7730449 0x1e0415b476f8efe 0xade3be82b68ee7) (w 0x11323bec7b10899 0x1edc226477f8f66 0x1ec63dc844c8f03 0x131a226c7bb0899)) (q (w 0x1f5c2cd44c78f8a 0x1ede3ea859a8f67 0x1aba2cdc7d30b35 0x1fe435747b98fee) (w 0x1abe3f986ae8f77 0x1d1a3c6c7f10f19 0x1fc43b147478fe2 0x1e9e3f887a68ec7))) (q (q (w 0x1df2392c7f10e49 0x1fc42cd477d8fe2 0x1d663fa87588b37 0x1c723e2c7f50fb9) (w 0x1fd43b6471d8fea 0xade3fa82b68edb 0x131a3bfc7f50efd 0x1fd435744c78fea)) (q (w 0x1cce3f787328d5f 0x1d6a39fc7ef0e7d 0x1fbc3b3475b8fde 0x1e7e3f7879e8ecf) (w 0x1dba3d5c7ef0f55 0x1fa43ae476f8fde 0x1e863f487a08ebb 0x892008c7e90021)))) (q (q (q (w 0x1fa43c042258fd2 0x1cd63e887348f03 0x1d4a3a1c7d10e85 0x1f443aa47538fa2) (w 0x1e8e3e887a28eab 0x1f0a3d6c7d10f59 0x1f443e547c38fa2 0x1c9e3e887268f97)) (q (w 0x1e5a3d8c7d10f61 0x1e6439d47978f32 0x1d863cc87608e77 0x1cda3b5c7990ed5) (w 0x1e643a247378f32 0x1e2e3cc878a8e8b 0x7239cc7990e71 0x115c00e47999146))) (q (q (w 0xf961f2801c88af 0x721f0c3e10039 0x228400e47d1907a 0xf5e1eb801c8fa7) (w 0x721f1c3e30039 0x114400e43e787ce 0x117622e801c88a3 0x723eac8550039)) (q (w 0x21fc00e47d79126 0x1fa6455801c8fbb 0x723f7c8af0039 0x226c00e47f1912e) (w 0x1fd6411801c8fe7 0x723fbc86b0039 0x6c230401d900e 0x5600a84608037))))) (q (q (q (q (w 0x25f200cc01908c1 0x69c3d944618602 0x1ede0d387b68f67 0xbb22cdc1a70b35) (w 0x1a3c57e47f994ca 0x208e34488f8900f 0x20f615a82b313e1 0x215616982cf035a)) (q (w 0x5400c801b114d 0x1a342e5486b91aa 0x1b5a449c1db10ff 0x26944bc489784a2) (w 0x3dc08387d49137 0x228e30486309143 0x22ae4d481d907c9 0x1722457c60911f5))) (q (q (w 0x25f630488f983b6 0xf4a532c6890b3a 0x194436b4afd8712 0x2d2619c83b2968f) (w 0x27ba5a5c03905bd 0xb3a5a6c4c1097e 0x7344f84b4f935e 0x1ac437d49f18396)) (q (w 0x6a40e481ee96a3 0xa8414a823296a7 0xa861b883ca852b 0x1f5a4d3c56d134d) (w 0x19742874b5581f2 0x2d6615d8b0696af 0x2d6e0d181a103dd 0x1acc2be84cf1409)))) (q (q (q (w 0x2d7626880da940b 0x2d7e07c8143057a 0x2d8608c80110e99 0x2d8e15c82f91429) (w 0x3742704b658d1e 0x2da62a484da96cf 0x2dae2a4856d0b25 0x2d425b6c58516a1)) (q (w 0x8741bf4b6f8d0e 0xbe4534421d86f6 0xd34112878686f7 0x1d06008874086ff) (w 0x1b5a5b8c1911005 0x103447a4b7388fe 0x160c2be886a91eb 0x6400d87dc96eb))) (q (q (w 0x643f74b77802a 0x3125bcc8dd002a 0x1f4064417382e6 0x1c1c5a84b7b8122) (w 0x2c6e0398b1a96fb 0xf425bfc54709bd 0x1ab41bb4b818726 0xbe41e54b838f2e)) (q (w 0x5425780c8970b 0x3025c3c09100fa 0xbc25c4c0a10126 0xe2c5c24b8b85f2) (w 0x176c36288d6970b 0x1e0c1a44b8d8baa 0x2e461938725171f 0xc8c1be82250f25)))))) (q (q (q (q (q (w 0x1b0c2ed8b9086fb 0x176c3614b918d96 0x2e5628a84f09727 0x160c2854b97821e) (w 0x2e6e35486c69733 0x2e765bd8b1b114d 0x2dea483c67b120d 0x9743754b9f8972)) (q (w 0xf6426d4ba184b6 0x9743774ba387ba 0x1c1c49f4ba584b6 0x2ea615c82e4974f) (w 0x7c25d5c1931701 0x1c345c04bad8352 0xa3439287789703 0x12ac3be87bc8ef3))) (q (q (w 0xae417c82e08f7b 0x132428a850c975f 0x2c0e1cd8b029763 0x2d425d9c70513d9) (w 0x1c145b74bb5873e 0x2ede3b7877096df 0x9c44fb4bb98652 0xd6c5a14bbb8bbe)) (q (w 0x1c3417c838d079a 0x2e4e2ea8b9286b7 0x2ef60d181a103e1 0x2e6a5dfc2390d95) (w 0x6645c04bc1867a 0x1d063a080f09787 0x223a5e2c1931701 0x1342de4bc78b0a)))) (q (q (q (w 0x2f2e03181189793 0x2f3603380e70255 0x238a5e4c04b1791 0xd7c5344bcf8b0a) (w 0x238a5e8c2f90cea 0x12aa5e9cbd115ca 0xf325eac4450882 0x3842ab4bd7871a)) (q (w 0x29ec3c08a470f92 0x2f6e049823297b3 0x1ba25eec5f10709 0x1bb25efc5db0bae) (w 0x223a5f0c3730d5a 0x238a5f1c7050e26 0x2f8e5f1888d0e1a 0x171a5f2c4b90c65))) (q (q (w 0x2fa63048be78826 0x2db25f5c4c909e9 0x1ba25b6c6870e0a 0x2fb62b985950912) (w 0x2e5a5f7c373075d 0x2e2a5cbc67b0992 0xf41f04b8b8572 0x38406984de97e3)) (q (w 0x2efe11d8bbe97e7 0x24da5fac6090e01 0x2e2a5fbc4c90a2a 0x1c341e84bf98d1e) (w 0xe241c18bda97f7 0x13d25edc3cb0192 0x2ffe2648bfd821e 0x2dda600c3710dd9))))) (q (q (q (q (w 0xab440b4b779112 0x301635686ea9807 0x19d41b485f1127d 0x29425880c4980f) (w 0x182c20c84a29813 0x302e2c180a50962 0xf8a484c7051211 0x11a44774c0d8036)) (q (w 0xa8c1e848ef88ca 0x1c341c981931686 0x30463f68604981f 0x1be2609c6b5160d) (w 0x2f7431c4c15870e 0x18242e44bdd87a2 0x2fbe19e8bee982f 0x306613e82830ee9))) (q (q (w 0x172260dc3750761 0x301a60ec60d03c2 0xa8c5a14c1f8e0a 0x1c34344838d06b6) (w 0x5400c87f086b7 0x2e72610c8c30036 0x1e4c1c04b9d8322 0x309632d87009847)) (q (w 0x266a613c68f0a19 0x1a1c287499b8d1e 0x1bea614c4150992 0x1ac43828c07134a) (w 0x30ae0e481f0980f 0x136a616cbe112b9 0x15744354c2f897e 0x1ad436d4c318aca)))) (q (q (q (w 0x30d65ba850a9867 0x30de38683871685 0xa8c14b83871661 0x43c5d74b318e1a) (w 0x30aa61cc67b06ba 0xab45274c2b8352 0x12e40cc8bdc949f 0x2bb25eec713055a)) (q (w 0x1c343048b310c12 0x30f62fe86e89877 0x172c2e382710465 0x1b5c2f8865b0d6a) (w 0x104c21d4c3f8db2 0x12b4259886a9883 0x12c40c880c29887 0x1ad436a4c45814a))) (q (q (w 0x312630685cc988f 0x1ec2625c01917e1 0x29ea626c5730ada 0x2da2627c5730ada) (w 0x6c5bc4b69897e 0x19842894b7991ba 0x314e2c288bc98a3 0x2dda62ac5fd0ddd)) (q (w 0x24fa62bc57d0b06 0x151c2c94c598e06 0x3176254859698b7 0x317e15182970465) (w 0x318628986610b95 0x303620684151819 0x241a631c0fd07c5 0xfcc21e49078992))))))) (q (q (q (q (q (q (w 0xeca633c4b518cb 0x160c2844c69868a 0x1f421d4c6b881a 0x1f46334c6d8972) (w 0x1cc25c843a98cf 0x10ec019843298df 0x31ce07e84f298e3 0xb8263ac3390d95)) (q (w 0x2dcc62c4b4b9696 0x31de30886f896e7 0x31e614c80a30189 0x31ee30883a10df1) (w 0x1a5a582c39b1609 0x224263ec67d0e12 0x16143804c7f9746 0x320e02784089903))) (q (q (w 0x179c1f687a30fc1 0x137c120802b190b 0x322602e820a990f 0x322e24484850b71) (w 0xbba646c2870765 0x17943654c8f83a6 0x14262bd85089923 0x16ea5f4c68717d1)) (q (w 0x1a8c31d87010bfa 0x5042e44c938d8e 0x325633e81418b8e 0x1af264bc3430d89) (w 0xb82378c6f10662 0x17a436d4c9986be 0x5e413980ac9937 0x125c20f4c9d82f6)))) (q (q (q (w 0x328603b87d4993f 0x2aa2651c41315e5 0x317c57e4ca58d12 0x329e5808353166a) (w 0x2cc2654c1430fa9 0x169a655c6850c12 0x1445864cad8bca 0x32be2f58638961b)) (q (w 0x2cd41e68623174d 0x792658caa90c22 0x32ce02c82710b8a 0x329a65ac7071551) (w 0x26a42874ca78e26 0x32e603b83e4996f 0x1f5265dc2bd0fa9 0x65409e4cbd80f6))) (q (q (w 0xce46484cbf80de 0x2c4658885a89923 0x1c02660c4a5086d 0x24c0644cc38b5a) (w 0x192432a85a8998b 0x332626584f4998f 0x330a5bec68916f9 0x70416e4cc38cbe)) (q (w 0x17b40e085a49997 0x333e2ce85a4999b 0x4d2668c7090d31 0x2932669c0ff00f6) (w 0x9d458e4cd58b3a 0x335e264850e963b 0x13ba66cc0f90fa9 0x1a6266dc52107ea))))) (q (q (q (q (w 0x158c48f4cdd8e1e 0x3a426f4cdf86ca 0x17a44878cdc99c3 0x1324276490f8cd6) (w 0x339628d869c99c7 0x3372673c67d16a1 0x42c5714cdd8cd2 0x33a613381e495c7)) (q (w 0x3362538c36714e1 0x15ac2c94cd98216 0x2efc1d94ceb8a96 0x14cc26f4ced868a) (w 0x3a427045338a5a 0x199a677c3d907ba 0x33ce3358cf18b3a 0x2e8a67ac6a50c8d))) (q (q (w 0xd9436b4cf78aa2 0x33ee0c4812499f3 0x5fa67ec6110df9 0x27fc456427784ee) (w 0x2ab60868aac99ff 0x2012680c2250f71 0x171a681c137010e 0x1a1430a8d05881e)) (q (w 0x34260dd82dc9a0f 0x1bde34286090ded 0x342e1ee83db13fd 0x2f9a686c523026d) (w 0xf6c2814d0f8d16 0x19c43694d1187ba 0xf5a68ac5e91a27 0x271268bc01b002a)))) (q (q (q (w 0x346626489c58cee 0x1b6268dc24d038d 0x347e2f48d1d86ca 0x24da690c08b0275) (w 0x19c467c49378d16 0xc3416e4cf98e0e 0x19e45a5430d8376 0x183c2c386fc9a47)) (q (w 0x239e33988e69a4b 0x19c435883630da9 0x1d6c0d74d278bee 0x34ae1fa85a69a53) (w 0xf3a696c31d0d39 0x145c2864d2f832e 0x34ce0ca89c69a63 0x34d60ca80850269))) (q (q (w 0x13ca673c70319cd 0xec269bc4f108f2 0x19ac6684d398512 0x34f63358c7c9a77) (w 0x34c269fc67f0d2d 0x21a2698c6810992 0x16926a0c89119de 0x19fc4924d438bd2)) (q (w 0x351616a85a4924b 0x18da6a3c3f50b45 0x149c6964d498556 0x1454339893c9a5b) (w 0x40c51d493d8992 0x2d9c09b4a3b8ce6 0x4ea5b3c3d907ba 0xf2a1e4c1370792)))))) (q (q (q (q (q (w 0x12b421e4d4b870a 0x353e67b88a89a9b 0x250a6a8c1830b25 0x19d46a04d538b06) (w 0x3744e24d418ce6 0xc361ae830c9aab 0x151c6894d5781ba 0xaa431c4d138bd2)) (q (w 0x356e26684f09ab3 0x311a68bc0191a2d 0x227c68b4c478bd2 0x357613486349a2f) (w 0x16a26afc4cd1389 0x17409b4d618b3a 0x2c2e3388b0a9ac7 0x1bf266fc67319bd))) (q (q (w 0x10ca6b2c493092a 0x104c2e64d6787ea 0x19fc67945cd8d16 0x35a61a182cc99e7) (w 0x3226b5c5470b2d 0x2c2a6b6c4b7012a 0x18da6b7c6b106d6 0x12543184d71895a)) (q (w 0x1cfc3c24d738c72 0x35de2ce85a29aeb 0x272c2cb4d7987ea 0x15a42ca49cb8256) (w 0x10342568d669af7 0x35fe30986309afb 0x136a6c0c07708ad 0x14644bb4d838aa2)))) (q (q (q (w 0xfd467149778212 0x2bcc6c0843899c7 0x360644f8c0d1a2e 0x3616267857d0a19) (w 0x10f26c0c68f1b02 0x36066c08d878966 0xdc417b81c903e5 0x21f4144818b0762)) (q (w 0x226440385cf0606 0xf5c16084d1126e 0x21c03b8853100a 0x22946c0805d0116) (w 0x1432403c68f15ba 0x1a3c6c24d81899e 0x36242598d169b13 0x20421e84390922))) (q (q (w 0x40c2794807900e 0xc41eb4d898cee 0x198c16080510b52 0x362e17882ed0ca2) (w 0x19842d48d1b0b45 0xb045648d1b8c9e 0x4b4040807707ae 0x26126c6c2fd060e)) (q (w 0xf641ee84e101ba 0x363c6c488909b1f 0x41c4c24d899b1a 0x363c4488d891a36) (w 0x362617e83071b1a 0x4ec2d480dd1455 0x362c15886510cc6 0x22b4344839f125a))))) (q (q (q (q (w 0x36241ee83db13fe 0x22b26c4c807112a 0x21a427f8571165a 0x22541ee83db1b12) (w 0x3dc6af4807900e 0x357e03b813c81ef 0x1fe26c4c39f05ed 0x353a6c5c89f134a)) (q (w 0x353e12685a30ce2 0x28a26c6c6510b51 0x1c040bd8d4f0c2e 0x19c4358818f0b52) (w 0x148c4488cf71152 0x1674346889f073e 0x201a514c569100e 0x28a427f4d4f8a3a))) (q (q (w 0xf741ed8d4f112a 0x353e28e88949453 0x28a445688071a16 0x363e34782f69453) (w 0x191c44a8d918562 0xdc437386e309fe 0x364e1ef83dd07b6 0x1ac42f487050da5)) (q (w 0x1a2455d4d958ce2 0x15a42fe86b11b2f 0x13fc2dc88a9115a 0xf741ed8cf713fe) (w 0x187c2d14d9987be 0x194433186fb0e02 0x1a241cf892d0cbe 0x27fc27f88ad0ad2)))) (q (q (q (w 0x214c18383dd07b6 0x22544488d990b9e 0x2264403851d0a46 0x149c4524a299452) (w 0xbca403c8071452 0x14c65b4a2983b6 0x4e26ccc68f00a2 0x1a3c56b4d9b8206)) (q (w 0x36761fa880695af 0x149c56ec68315b9 0x36862a386da9b3f 0x368e15c867905c5) (w 0x369609c842f0269 0x138406e818f100e 0x367444883d907ba 0x36a6045813c9b4f))) (q (q (w 0x227c2f487051045 0x136c2a38cf71152 0xf641ee8d9d1122 0x60c0c58d029047) (w 0x138406e830310fa 0x22446d383dd07b2 0x63c6b14d039b3a 0x340c1d982cb03ea)) (q (w 0xc1c429830310fa 0x22441ec84e101ba 0x369c17e88691b3a 0x92c0e34d0387ba) (w 0x225428e8d029ac7 0xf6c41188ad13fe 0x27fc6a74d0387ba 0xf741ed8823115a))))))))) (q (q (q (q (q (q (q (q (w 0xa24402819b138e 0xf7427080dd1a06 0x214c181887d07b2 0x36744488da7060e) (w 0x134c0a480da9047 0x10942e3860b1a2e 0x78c1eb80f3026e 0x167434683f105d2)) (q (w 0x208c1fc85cf1132 0xc2c452830710a6 0x2d9a0a4c8071b4e 0x367444885cb084a) (w 0x173c44c859d0d1a 0x229418388531046 0x5244038da70616 0x182467f4149831e))) (q (q (w 0x147421188950b8e 0x2264346859d0292 0x229442988230b9e 0x201c6d3830b060e) (w 0xf5a0a4c3dd07b6 0x6f417b84170582 0x362c18f81f91126 0x16742d485a3049a)) (q (w 0x3402212c6890292 0xc9c1a1834104ae 0xafc32382cd0466 0x20ec1ee889f0562) (w 0x112622483df113a 0x25e417b81f9063d 0x168c0d4824d0892 0xb141d181490b52)))) (q (q (q (w 0x1702224c8ad0d12 0xbdc2fe88078392 0xf6c32d86630e02 0x1124411c68907be) (w 0xfd41cf84251132 0xb141d189ff115a 0xf6c1ee84ff0ad2 0x22443488677112a)) (q (w 0x10960a4882119de 0x1a8c3708d971159 0x2eda224c5fd0ad2 0x20ec5dc83af064a) (w 0xe02192c00f113a 0x73c14183b11b26 0x1dcc15b87690f1e 0x3c0058325042e))) (q (q (w 0x191c0c482610392 0xf6c2dc85bd0892 0x52441083df07ba 0x24b42b888ac8017) (w 0x2c2e7885305f6 0x22541ee83db09fe 0x2e21288690572 0x2252007c6891b11)) (q (w 0x52429442619a16 0x52c19b44498d22 0x8cc1cb83d716cf 0x27740e081c505aa) (w 0xe7c15c889f0b3a 0x3c0f081e30892 0x984456839f12f2 0x226421288690572))))) (q (q (q (q (w 0xbec170400b8016 0x10962f4871684c3 0x368a224c5150015 0x20125dbc2fb0376) (w 0xa0c14c81f500d2 0x8cc21583250c66 0x1a8c35a85a30c8e 0x227c2f486db0cb6)) (q (w 0x62463f854707be 0xdac17281c10352 0x2edc4298cf71152 0xf741ec84e101ba) (w 0x33bc43486790572 0x52441084491122 0x16f42dc81cb0bfa 0xf6c5db88530b9e))) (q (q (w 0x374677886907be 0xf640a4882109c2 0xc961ee84491122 0x20846a0836b05c9) (w 0x2d9a402c2b90292 0x71411983d70d6a 0x27ec40282eb0382 0x7840f188a906aa)) (q (w 0x167420985cb19ee 0x138406e83251132 0x224467788690572 0x227c005868f0892) (w 0x52441083d907ba 0xf641ee84e08017 0x11261c58b7c864b 0x20162ce88231131)))) (q (q (q (w 0x27742d1824d186d 0x1a241fa8677113e 0x15a4456838b100a 0x145444a84ff13fe) (w 0x2c43e83dd07b6 0xbe415c8ab8900b 0x33bc4348679064a 0x52441088051122)) (q (w 0x2fa2005c00b10fa 0x6c3eb43258b3a 0x201645b8019002a 0xd54411c39916b1) (w 0xa9414c8233072e 0x3cc07f87d693f7 0x2b7e3478ade9573 0x25325acc40314ad))) (q (q (w 0x14c20f494d851e 0x2d9e219843d0932 0x11325bec6850b8d 0x2fda5dcc46f0a5a) (w 0x1a345094bf78d16 0x31fe01e81c69427 0x196c2d28a4d0492 0x1c3c2f489590da6)) (q (w 0x34062ce889299ff 0x1b62597c4af165d 0x30ca681c3650e26 0x1caa619c2331416) (w 0x2a0268bc0e301d6 0x6c3fa4d418aa2 0x353e41680150032 0x362626680fd0e59)))))) (q (q (q (q (q (w 0x8ca652c9a51949 0x1b4c1288d8b8656 0x1cac5dc4d938dae 0x1b1c16786c50052) (w 0xc0c1764bb9859a 0x20f41674d9d88fa 0x338e33b8ce2907b 0x142634384cf0a11)) (q (w 0x4fa6d3c3470d8d 0x4d209fc08b0a46 0xb438f4dab810e 0x136416782d3056a) (w 0xb3411f86ca8e3f 0x12142054dad868e 0x6840d28d689b5f 0x275c07987d09b63))) (q (q (w 0xc2c5684db38272 0x36d625e864695a3 0x36de29380dd15a1 0x20d26d8cdb1106d) (w 0x8ca6dcc5cf176e 0x26c458f839514e2 0xbfc341866f108e 0x36f623986329b77)) (q (w 0x20e2558c6831561 0xe246474dbf86ba 0x370e1f485a69b83 0x2c9a6e2c84706a9) (w 0x14544834b279512 0x371e2a38b2a920f 0x372607a81050fa1 0xe5411982451a45)))) (q (q (q (w 0x1f440dc802f0422 0x2c7c17381d901f2 0xbec15c884705e6 0x372e0c385949a47) (w 0x348c3248dc505bd 0x82216fc2fb0572 0xb7c0e982ed04d2 0x33d216fc1bb05f6)) (q (w 0x19d441f884b097a 0x33d60d381a50cf6 0x2aca16fc2df176d 0x1ff2559c2b90c92) (w 0x9ec14485fd1606 0x2acc41c8b5b0b76 0xb7c41a81a70346 0x212434688431b72))) (q (q (w 0x168421b4ab39b76 0x10043fe84b90c66 0x7c42de828900ba 0x69c0d081a316b6) (w 0x36e416f8dbf106a 0x9c41338dbb1092 0xae432482e305c2 0x2c7c559868d1086)) (q (w 0x348e25c843c9567 0x2c1257dc1e115f5 0x36fe15c8b058d1a 0xbb26e2cbe50ff9) (w 0x12e421b4dcd8736 0x373e1f484010ffa 0x13842de805d00d2 0x6840d184bd03e2))))) (q (q (q (q (w 0x1f426e8c5cf034e 0x374441f811101fa 0x37340ef8dc91032 0x210c58f868f1082) (w 0x212455980dd1b7e 0x2ace16f88351b76 0x16f4144805d1b9d 0x12f45ad81f109c2)) (q (w 0x68c2e7810f107e 0xb7c41a81a70342 0x2acc06e82f91072 0x2bea6dfcdbb1092) (w 0x210c6e4c68d0c1a 0x2c4a6dfcdbf1b9f 0x1eac3f34dd18826 0x16ec24686070812))) (q (q (w 0x240d186df0b7a 0x21242e7821b034e 0x374e16f88351b76 0x12e431984250c6d) (w 0xa242fe84258ffa 0x68c5ad85bb04f6 0x21242e78839034e 0x20d46dd82f91ba6)) (q (w 0x36fc6e4884305be 0x374c4214dbf9566 0x18da6eacdc91ba7 0x17f43fe84b90e2e) (w 0x2d6c2dd827b0512 0x375e41c81a70346 0x2d6c13d82891b89 0x20e416f88350bd2)))) (q (q (q (w 0x36e46ea8dd705f2 0x37244218dbf1092 0xb7c41a8ab305f2 0x68c2dd85fd1b76) (w 0x37244218db9034e 0x37166dd88491b7e 0x14a268ccd19107d 0x12e421b843b07ea)) (q (w 0xa2402e84010ffa 0x68c5ad81f10b7a 0x372627c81a70342 0x36fc16f88351b72) (w 0xbe441c82fd1b8a 0x373c6dd88491566 0x1344513801a9567 0x16942d18bf107e2))) (q (q (w 0x15a42894a278bd2 0x1a9432386e90976 0x17f43058a271096 0x2fa40f185c7109a) (w 0x211c0d28dd10826 0x210c2ce868d034e 0x151c5214db98b9e 0x15c43744a438b46)) (q (w 0x37164268dbf8d4a 0x6a6e7c5fd0c12 0x17ac3e882330d76 0x27742d181c50382) (w 0x191c25e883f07ea 0x69c42381a50d46 0x17240f186791566 0x1a342ce85c7081e))))))) (q (q (q (q (q (q (w 0x36ec42485cf1086 0x21326eac2df106a 0x13fc35285691576 0x375433384bb0c8e) (w 0x6946e785c70802 0x210c2ce868d034e 0x19e46dc88410b9e 0x36ec42482df106a)) (q (w 0x368426d4abb8572 0x8cc41f86b5097a 0x168c0e083e907ea 0x212c4fb85e90b4a) (w 0x211c6dc88411576 0x167433c8ab30572 0xb7c41a85cf1086 0x20e255dcdbb1092))) (q (q (w 0x66c3fe82890716 0x2d6c1738101026a 0x6840d181f100ba 0xbf416f88351576) (w 0x192415c88f29bab 0xa242124dd79baa 0x16ec2fe8dd71072 0x3754344868d1086)) (q (w 0x36ec5ad827b034e 0xb7c41a8abb0346 0x16ec2fe8be4884b 0x14025f2c1a70346) (w 0x371c2c949399272 0x62433a89f70dd2 0x2acc42387170ae2 0x182442685fd0c72)))) (q (q (q (w 0x1a43fe84b90c66 0x9ec0d081a303e2 0x20e46e4884316b6 0x20d42128abb1032) (w 0x27226e3cdbb05be 0x2d6c13d86ed06e2 0x109440c80690ffa 0x2aec0d081a303e2)) (q (w 0xd3c17c82df106a 0x2b944268ab3108e 0x375662d86da9393 0x33d4280884b0242) (w 0x2724351863d0d4a 0xd3c572884d0ae2 0x206455988471b8e 0x6840d181f1084a))) (q (q (w 0x371e16f88351576 0x4842d08cc10b29 0x27fc280837b0802 0x15c44e4863d19ea) (w 0x211c1a78ae5109a 0x109440c805d1566 0x2aec0d081a303e2 0x27266e382df106a)) (q (w 0x2b9635285e91095 0x181425587c30fd5 0x164c23386e917da 0x33062b881890b2a) (w 0x12ec33383970e2d 0x15a4350884c99eb 0x33d432384ff0d4a 0x373c31b85c70802))))) (q (q (q (q (w 0x17a42ce82331096 0x12e434686790bda 0x272441c8dc91086 0x69c42381a51b8e) (w 0x2d6c13d8ab30572 0x109440c80690ffa 0x6840d18dbb03e2 0x272616f88351576)) (q (w 0x2b9442683251ba5 0x2e2a572c9c91082 0x20fa67ac2330706 0x1b0c2a38b970aa2) (w 0x179457285e91096 0x1c5a572c9c91082 0x182c58981e3144e 0x1a3c209859d17d2))) (q (q (w 0x289c2dd8842944f 0x12e431c86330bfa 0x9ec0d388470346 0xdec0e08cf4944f) (w 0x211c33c8a27069e 0x2aec5598dbb0572 0x27244208ae50d1e 0x109440c80690ffa)) (q (w 0x6840d18b5b03e2 0xb7e55d82df106a 0x4f21bdc0690255 0x6c3e844259b32) (w 0x2a5a4e4c0150032 0x14544e24a278382 0x20fc55dc4c91567 0x2c4e33089dc95cb)))) (q (q (q (w 0x33d630486851551 0x1fb439bc73700d5 0x7c45ad86070512 0x173c2dd85bd0806) (w 0x68400480050346 0x1ff2303c21b034e 0x129425c85950316 0x2f9e2ce8be69b77)) (q (w 0x144a6e3cb5b1069 0x36d26e4c7010cba 0x4d26dac1a7034a 0x15444804dcf831e) (w 0x375e2f386c49ba7 0x16ea6ecc6850df5 0x127400c4ddb8b9e 0x75e0eb8c489bbb))) (q (q (w 0x2712624c1971a95 0x20fc6a5c1030a46 0x378603a81349bbf 0x69c32384bb1bbd) (w 0xb7c6d84ddf834a 0x67c25c8bda9b63 0x9ec02e80690ffa 0x211c0d18b5b03e2)) (q (w 0x61c2c94bdb8342 0x16f45f284fb0ffa 0x17942d1859d1086 0xfd427a85470d86) (w 0x12ec0d381a30cee 0x15842ad89c889f7 0xaa427d4be5908e 0x69c3238bdb106a)))))) (q (q (q (q (q (w 0xce406e8db11072 0x6840d282d1059a 0x206441f82df106e 0x19dc27a4bdb9bbe) (w 0x17f46e24de387ea 0xaa431c86330e1a 0x167442185cf106a 0x179433b83f50b46)) (q (w 0x151c5f284ad0d86 0x191c25d8bdb1bc6 0x3746d88839034e 0x20dc0d081a505a2) (w 0x20fc558884905be 0x378c2ce8a4297b7 0x173c421867707ea 0x2d6c13d84fa9487))) (q (q (w 0x212416880dd1486 0x20dc32384bb060a 0x20fc0d281a705be 0x2f6c18088350342) (w 0x377c40c8db11072 0xb3419c8bc489f7 0x20dc0d081a50552 0x20e4352884d05be)) (q (w 0x183c6b84a439b62 0x19f4385869697b7 0x30526b8c66d0a42 0x16742d185ed0e1a) (w 0x1a14304867707ea 0x35c442485cf1086 0x290c41a8db11072 0x1a9442686a3108e)))) (q (q (q (w 0x2fee0cf8bfa9487 0x7c413d80690ffa 0xe34180883516b6 0x20625adc1a10346) (w 0xb3419c8b5b0606 0xb7c41b81a1034a 0x20e452186a5109a 0x2d6e41f84fb1b62)) (q (w 0xf2c13d813f1b8d 0x213440c819d071a 0x3746d888390d4a 0x684166833905a2) (w 0x290c16f8837034a 0x1bea09fc83f09f6 0x1a2428085690e1a 0x25341e54c15871a))) (q (q (w 0x2ef415f8193106a 0xe3460a811f12f2 0xb441668339027e 0x20dc0d08847034a) (w 0x213431e86a305be 0x36c441c8a430d4a 0x84209fc83f09f6 0x2d6c09f44fb837a)) (q (w 0x290e3048c94827f 0xe2c426870d079d 0xc0c0ce8db50d4a 0x36c416688390672) (w 0xb7c41b81a1034a 0xc2434e4b5b827e 0x284441b4c158d06 0x35c640c8c9585be))))) (q (q (q (q (w 0x1ed209fc13f16b6 0x22c09a47b58a8e 0x168c217813896b7 0x210c33885e90b3a) (w 0x68c02e81f10b9e 0x2d6c41a81350342 0x36d6424813f1096 0x1abc30387a90815)) (q (w 0x23ac2b8848b0ad6 0x4fc11080090a06 0x26443dd4607897a 0x3400485710ad6) (w 0x19c464d46af8442 0xfa464dc4db0a8e 0x36ec20084369b8b 0x4fc30386af09fe))) (q (q (w 0x1ff2303c849097a 0x1740f68289010e 0xc0c41c8dc50c0e 0x1a8c09f884b0346) (w 0xb3419c81a70c8e 0xb7c41b8db50342 0x69464a8819097a 0x1c145854607906a)) (q (w 0x36d418386068d5f 0xb42303cc951032 0xb7c41b81a1034a 0x181c6ddc0dd1b6b) (w 0x181e64a8819031e 0xd2c1f687a10f0d 0x1a0c18486989b8f 0x3796293869a9bbf)))) (q (q (q (w 0x28441688db71031 0xb7c41b81a1034a 0x379e3418d2c9b6f 0xb4a303cdb70c0d) (w 0x37ae19c8de981ba 0x37b619c85630dad 0xb326f7c65d09e9 0x34ba6f8c3d10672)) (q (w 0x19cc6f64d2f862e 0x37ce3088b349bdb 0x28ea6fac29115dd 0x212c6f6865d0a46) (w 0x28ee303883f027e 0x141a58d7501dd 0x35d61108215001a 0x6941668a3b1031))) (q (q (w 0x28ee16f88370342 0x35d6303813f1ae9 0x69426186ab0c8d 0x45c4dc4ded834e) (w 0x242ca8df7874e 0x155a6fcc571001a 0x37dc2c94dfb88ce 0x15c46f68df91bf6)) (q (w 0x1d1c3e68705109a 0x35d4077873d0e8a 0x69451d8db5059a 0x6840068009000a) (w 0x20dc303813f1096 0x15c4283400585be 0x20d2006c0050013 0xddc47840ef8602)))))))) (q (q (q (q (q (q (q (w 0x4743c185010f1a 0x36d416685930696 0x6840d2800d0ae2 0x4fc110821b042a) (w 0x3600282df106e 0x165408e83771371 0x1e243c687cb1bf6 0x86c10a834b0f06)) (q (w 0x15c4303813f0442 0x121431e89fe842b 0x1f1c3be821b97da 0x6242ca8dfb08ce) (w 0x36d46f682cd042a 0x20ec0d081a50ae2 0x20dc303813f108a 0x16006800505be))) (q (q (w 0x2c1a006c68d15f5 0x15a45574215857e 0x158c38286d68443 0x213435882cd0672) (w 0x19cc0d081a5000a 0x4fc4258607107e 0xeca002c2df106e 0x31ac5f2413f8312)) (q (w 0x69416880dd09e2 0x19b426486810342 0x20dc00288410a2e 0x154447f460785be) (w 0x181c6db883e8e8f 0x1e2642389c88c0f 0x1e361fc80810871 0x142c4c784cf1bb9)))) (q (q (q (w 0x328c3e88b0d126e 0x167420985c70f1a 0x1442088470d16 0x1f1e24a861c8f1b) (w 0x36e23e6c6310c72 0x20d458581f10cbe 0x4dc09c805d060e 0x19c400288410346)) (q (w 0xb3419c8db501ba 0x20dc30388490342 0x1f460c781a505be 0x1f4241dc5650da5) (w 0x1f4600288410a3a 0x158c422ca11107d 0x1e224c7c2df106e 0x18c431c861308e6))) (q (q (w 0x168c01e81c70526 0x1acc1b68a0b0b4a 0x17a468a89590cb6 0x263c33882df108e) (w 0x24da3e8c7d11032 0x19cc5ca498f8a3a 0x27262b189b98992 0x265a3e8c7d11095)) (q (w 0x36c43e8484b86ca 0x1455988409477 0x1a940d386470976 0x20dc508883f034a) (w 0x28b23e8c7d105be 0x20e44238a118606 0x1f4440c81971476 0x28ec41c8db501ba))))) (q (q (q (q (w 0x1ae462f8df08fa3 0x20dc0d08847034a 0x28ec41c838d05be 0x3ba557c7d1109a) (w 0x210c2dd8a2d0b9e 0x2abc37c85fd0c12 0x69c42381a3071a 0x21343438a3b1072)) (q (w 0x212400288410fa2 0x28ec41c81930c0e 0x69e2098d0081df 0x147428a88451031) (w 0xb7c41b80051082 0x4f46cc8db28fa3 0x1442087d1032e 0x2b9442048458602))) (q (q (w 0x36d406e80e9000a 0xb7c41b88451032 0x1f441838d20908b 0x13c43398716908f) (w 0x1434287849717ca 0x1b7c3e880ef0d1e 0x181c64a883f0992 0x211c40c80051082)) (q (w 0x21166da884501ba 0x211e03f8dbb0275 0x13443e883071156 0x20fc6b880051082) (w 0x28ee00288410992 0x28ec3e88d551b69 0x1142557cc95107e 0x1e2416081d9108e)))) (q (q (q (w 0x15ec2c0897905da 0x206418389030dea 0x144208a3b155e 0x211442687d101de) (w 0x173c3c688428deb 0x20d43e886071092 0x66c3fe46078dea 0xf2409b88390512)) (q (w 0x1740d181ef0fa2 0x3bc16880dd177a 0x20dc0d286f5106a 0x3462077c1a105be) (w 0x3740778819192a 0x21040d081a505a2 0xb7c41b87d1000a 0x36d42648d5481df))) (q (q (w 0x181c40c8c95107e 0x1442087d101de 0x3be0a48820800b 0x1eca0a4c3df0f6d) (w 0xf7c2cd41a187be 0x6963348c588347 0x349a16fccef01dd 0x1c1467a43c98e0e)) (q (w 0x181e28a8ce28b37 0x25da07bc52301ed 0x147465146f58cf6 0x1e36389884a8f13) (w 0x2f0a3d9c67b17fd 0x19fc0a047b7855a 0x1f46342897c8283 0x311a3fec67914e1)))))) (q (q (q (q (q (w 0x1a3c66b48198ce2 0x20d6387890e9043 0x35ba41bc68f12c5 0x14546be48398e0a) (w 0x21061838de0907f 0x2dca421c68f196d 0xbe458a48458d62 0x21263448c06908f)) (q (w 0x30a2425c6851875 0x19ac67f484d8a2a 0x258e3428bf4921f 0x34ea4bbc7071961) (w 0x1c0c42249798cfa 0x212e22a884a908b 0x204a477c55511dd 0x229a4bec8610112))) (q (q (w 0x113251dc86100f2 0x312a538c5490a9e 0x18c0f84aaf8036 0x1438c4ab3839a) (w 0x2b9615286388e33 0x1c3c5484afb8be2 0x2dce23d86d8962b 0x2e5626281130a05)) (q (w 0x37625dac6891769 0x199a5dec6b10e0e 0x2cb44714bc38d12 0x14025f2c8791062) (w 0x7641064bf58226 0x100c4f74bff80ea 0x1447584ff0226 0x301e0888c6293df)))) (q (q (q (w 0x136a614c42309e1 0x1c6461dc44d0a9a 0x136a623c0050e56 0x3b2625c55514be) (w 0x1cf6002871b0e7a 0x6c262cc31316b5 0x6c00e4c63846e 0x32564088019002a)) (q (w 0xbb2658c70313d9 0x98265bc38b0602 0xd1436342618572 0x32360c28c8c99af) (w 0x59c139824f1b15 0x93e0bd895302ca 0x9ce35585750dd1 0x1b724a9c7af0815))) (q (q (w 0x17dc3694ce38566 0x193433084f499df 0x1654233859299eb 0x1a04387892688cf) (w 0x29660028a58924f 0x215257bc00515ed 0x144f84855800a 0x1c6e002871a93e3)) (q (w 0x1c72008c0050021 0x145a6471d800a 0x1cae002872a969b 0x1c9a523c005148d) (w 0x143ba4727800a 0x1dde00287768eeb 0x1c923b8c0050ee1 0x143b64725800a))))) (q (q (q (q (w 0x89600282248edb 0x2d825c8c0051721 0x146164b61800a 0x2576002895c985b) (w 0x1de260cc0051831 0x141bf4779800a 0x2f660028bd886ff 0xdf23a0c0050e81)) (q (w 0x1438f437d800a 0x20f6002883c8e3f 0x345a5dcc0051771 0x129431c4005800a) (w 0xd0c4e64cff84f6 0x1d40ec820e9a2f 0x349e3878dde9a33 0x34ee07980ff114d))) (q (q (w 0x1f226aac3071061 0x1c9c3ba47818f02 0x1ef4143895c8f93 0x35c62ce88f89adf) (w 0x35d612682430c65 0x32c26bec71b0e5d 0x19a46934cb18cfa 0x362e2bb86ee9a4f)) (q (w 0x164a6d8c5710b25 0x1bba6d9c56b0a92 0x191c3dc8db58ae2 0x17bc259862e8f73) (w 0x36e6395844c9b6f 0x36ee2b2855d1a9d 0x2d4429b849d1a9d 0x248c23f8707196a)))) (q (q (q (w 0x1a241af8675174e 0x248c1e483869247 0x13446134923905a 0x37662f48638974f) (w 0x151c2a886db1061 0x5ac0b7816c9bbb 0x5be23c8b7282d7 0x5b25b9cdf31969)) (q (w 0x267a129c25304a2 0xbf458f4de194da 0x37b618182f0963f 0x251a6f8c6650cae) (w 0x89461149478e3a 0x37ce17d8a689847 0x1a2c0ee841d0b95 0x37de28e89c683bb))) (q (q (w 0x29ea39ec0cd0e79 0x287a6fcc56f0ad6 0xbb41788a1f83a6 0x226a6fec3090d06) (w 0x1c0250fc2ed143e 0x1a345144dff934a 0x41c29184ee9453 0x198c19b410787ee)) (q (w 0xaa442f4e018cb6 0x17742f18b389c07 0x35c63468d709673 0x2362702c55109bd) (w 0x17742a385510db2 0x177433b8d469c0f 0x15c44744d478bc2 0x382e6a388b69c13))))))) (q (q (q (q (q (q (w 0x177c2e480590b8d 0x4044164e0d8bc2 0x29ec3d5840a9c1f 0x380e2e78e029c23) (w 0x31fc188842b0d3d 0x19ac52685a50c5e 0x17742ef822b0e2a 0x61c2cb43118bc2)) (q (w 0x26ec1ae8d4f1c0e 0x351c215842d116e 0x16943178c7f094a 0x17742ef822b0b46) (w 0x116c1568c950bc2 0x2eba34fc45508be 0x22dc2a884e301ba 0x16941f48c7f07ea))) (q (q (w 0x1c4c1e288d90b46 0x17842ee822b0d3e 0x1a7e28e850c878b 0x15c40c38c21105a) (w 0x15442c785970ad2 0x11542ef862f094a 0x26ee2ee845f08b6 0x2372703c1c905dd)) (q (w 0x177c2f186f91376 0x169c1f484e29377 0x381c0f781a90596 0xf1c46e8551139a) (w 0x22dc46c89bb0e1a 0x19e433b867110ea 0xf14324864f0ca2 0x325418888d51c06)))) (q (q (q (w 0x116c22a827b055a 0x217c1c585dd08be 0x1a043358ce48623 0x26ee0158a1a878b) (w 0xc42701c0dd1bc5 0x1a1437c43118552 0x13fc25e8e0a9c27 0x100452b8e0a9c2b)) (q (w 0x384c46e868d0b8e 0x343c46185e30716 0xc4446685df0bc2 0x38660d48dc29c2f) (w 0x254a70dc68d0b8d 0x239c46c49538e56 0xc4434688cc9c3b 0x19444f38a8a9c3f))) (q (q (w 0x2e2c17888750562 0x17842ee8d47116e 0xe2c70b83c71c3e 0x115422d845f1a9e) (w 0x177c2f088f888ab 0x19a436948f98d1a 0x168a70bc5dd0bc6 0x8ac70fc5a518fe)) (q (w 0x37b2710c5e10bba 0xaa471086490ca2 0x115622a82c50716 0x4d26f6c4c50c8d) (w 0x25fc3cc4e2381fe 0x32d63428cb492ff 0x115443a868d1715 0xc4618888cd0716))))) (q (q (q (q (w 0x11562a386db11b1 0x502712c3030271 0x22da713c5e10bbe 0x12ec25e86670cf6) (w 0x230a714c5e10bc6 0x178470d4e2b8826 0x17746e14e1b8bbe 0x148c660882c9b87)) (q (w 0x18f447888b706ea 0x230c2b889ff14ae 0x23742098cc18802 0x8ac15780af0b5e) (w 0x38b611783111112 0x2af62ef85e31579 0x17846878e151185 0x10047168abd0bbe))) (q (q (w 0x1a2c66088dc9c5b 0x2bc2d78e2d0d0a 0x2224117822b055e 0x3541f140af8622) (w 0x104c70d403b8076 0xec175817a81ab 0x65421e8d33027a 0x19446ea4cc1810e)) (q (w 0x6242ee85e305e2 0x22240c4827b1692 0x38a427f4dd58622 0xdc46ea82e9063e) (w 0x330441681890762 0x15c4200888904f6 0xc4411582af0972 0x12e43178717045e)))) (q (q (q (w 0x383406a88c30b12 0x177c46e868d0b92 0x17842ee845f08b6 0x8bc11582af1c4e) (w 0x2be70d80af0622 0x1a142008abd1c29 0x3fc07983e281ab 0x38aa660c19b026e)) (q (w 0x2be70d80af01aa 0x3562f085dd1419 0x2ba4d4c9a90a19 0x23a446c40af91f2) (w 0x283606a887491f3 0x62c6eac2ab1021 0x1152706c3111112 0x38342b8859311d2))) (q (q (w 0x19242ee85e30672 0x9ec1d6868f1186 0xbb222ac3111112 0x6146ea4e0d860e) (w 0xc444448e0d105a 0x222413d83b306e2 0x151c0044dd58622 0x178c1a188d90db6)) (q (w 0x375450683390bba 0x11541b88e0d105a 0xc44444868f1186 0xd0c70e44558c92) (w 0x28362ee85e30672 0x115622a868911b9 0x12f42d187b50db5 0x283446c88b70ce2)))))) (q (q (q (q (q (w 0x17742f183390686 0xac41774dd58bc2 0x38560d48201059a 0xfa445b8d4111b1) (w 0x16942d386770ce2 0x37541d683711c2a 0x115413d85e10bba 0xda6eac3111112)) (q (w 0x151c06e816d0556 0x23641b78a81169e 0x19dc33883e9116e 0x60c70a85a50b4e) (w 0x8ac1d683b306e2 0x9ec2f085dd0462 0xde16283111112 0x3a4416851d0275))) (q (q (w 0xfa42a384e301ba 0x168c36d82010406 0x236445b86710b4a 0xdc19c8343141a) (w 0x17742f18dd51186 0xc4444484550bc2 0x35633c80d4806f 0xde01b823190ea)) (q (w 0xbca1b7c18905e9 0x1dda22ac6830572 0x2362506c33b0682 0x21c21d4dd59c2e) (w 0x385e3498e209c2b 0x22dc70dc5511491 0x1a5c334866d11b2 0xbfc41688751c2e)))) (q (q (q (w 0x1a0c18888890616 0x1a7432882f29c3b 0x387601b86831c3a 0x177c34a84b90c5d) (w 0xc4411582af0bba 0x292443a4e27845e 0x1c3c46c84550aa2 0x148425c88b70c5e)) (q (w 0x17742ef8527105a 0xc4411582af1112 0xdc70e8e27045e 0x2bcc63783e088ab) (w 0x16a524c43318da 0x21d2636c0730142 0x29c40028dc506d6 0x2d644cc84db080e))) (q (q (w 0x351c45b84bd14ae 0x227c2e985e307d2 0xabc25c862f0e2e 0x177c2ee822f0456) (w 0xdc05788cd0dbe 0x27e26a3c31108aa 0x2433984cd15a6 0x1f441685290f32)) (q (w 0x10cc04380bd017e 0x18bc38b843718da 0x8bc11582af0972 0x1b7c2c485df0bba) (w 0x115401b845f08b6 0x230c6a383111112 0x11561b889ea817f 0x107c4ff80a111e2))))) (q (q (q (q (w 0x16242b880bf0802 0xabc22f845b1186 0xdc36f822f0456 0x388205fc311015e) (w 0x363c4f5c6510572 0x292420a879893f3 0x37dc28e80f301fe 0xdc41d88189105a)) (q (w 0x222413d819113f2 0x8ac01b82af0972 0x2fe05f822f0622 0x7d24fcc51d1c29) (w 0x27ac17b4a49835a 0x351e6be806a93d7 0x22240c489211c15 0xe7c4f54d7d8622))) (q (q (w 0xdc05f88dd0d12 0x151c2a88dd4806f 0x27ae0c483b0817f 0x34d26eac0f30f31) (w 0x1d6c3b84e1581e6 0x1a9c2a686c29c3b 0xb3c06e8df69c53 0x38b607189469c57)) (q (w 0x7f602881fd03c9 0x20860f280591041 0x7da717c0590a1d 0x7de01b85e10bba) (w 0x14544104e318cee 0x7f41fa84349043 0x16411582af0972 0xc4401b822f03ca)))) (q (q (q (w 0x11541d841fd815e 0x148c2c4882d0312 0x117c22d86df03fa 0x222411582af04f6) (w 0x20840f280550622 0x7f6057822f006e 0x1be43828d7d11b1 0x177c2f18abd073e)) (q (w 0x148c63744558d12 0x7f446e8455105a 0x1641158311055e 0x8bc057803703ca) (w 0x25b41d641fd9c62 0x194433888d90686 0x3540fb88750c92 0x7ec188888904f6))) (q (q (w 0x6a41664455806e 0x16f42028a1a9043 0x11b431d86a70e32 0x1b1c365802b01c6) (w 0x174c1a188ff1a82 0x233401b81c9113e 0x15441888889015e 0x217a202c1fd116e)) (q (w 0x177406a867913d2 0xdc0e4827b0bc2 0x19c40fb8e2093d3 0x27a443a840511b2) (w 0x23641a18d40880b 0x298443a867107d2 0x173c42f80d503ee 0x233401b85dd080a)))))))))) (q (q (q (q (w 0x22240fe88b7015e 0x62470741f78622 0x2fc6e184e283fb 0xb140e381f711aa) (w 0xdc11781e50026 0x3a41158455015e 0x1c3c70d88d8817f 0x7dc46a8889017e)) (q (w 0x149c65f40bf8622 0x8ac18581e5055e 0x2bc01b822f08aa 0x20b418881f711aa) (w 0x25d426a40bf817e 0x19bc17f82b90cce 0x178c26b80bf10ea 0x79400b85e108be))) (q (q (w 0xdc11784550d06 0x5e0fb88d5015e 0x235400b8ab1116d 0xbfc70b403783ee) (w 0x11540fb88d5006e 0x1a647138696806f 0x22dc33684550d06 0xdc0fb88d5002e)) (q (w 0xde35286c4802f 0x17742ef80170c61 0xbfc1848e20815f 0x7de2a889cc817f) (w 0x18ca115c4bd09b5 0x17742ef8a4d0856 0x1a0c34e80170bc2 0x152c57b43118cd6)))) (w 0xc4434980be880b 0xbf815e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,572007736049934361),(5,14563614787),(6,15973802159),(7,17114218662),(8,1805979735667294212),(10,1053962173398220933),(11,1925297),(12,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(27,69827377856572),(29,896324638145159302),(87,2097387),(95,2040043),(103,155035032051733),(106,15772065961),(119,548888),(123,14295441555),(131,120960574496901),(159,35738154827801),(160,136905171460322),(164,27112816739),(181,1004423675800354956),(183,1153060606586691772),(185,67405289081771745413832844),(208,27381252195),(209,26106183779),(210,1148557009912430780),(211,15503909033),(215,1315075283132653572),(216,1315079681447600132),(231,1324083581899038726),(232,1324114368627269638),(235,1108012515215138985),(238,1040455773166313607),(251,69827377668156),(254,1058445428234133537),(255,58337681405923517195878537),(266,137451705696443),(269,572004986868326432),(270,174830805057599),(272,14966988832),(274,1806001728584532012),(277,50583374045252),(280,15771967540),(291,990895282853150867),(295,70730351792704423048978580),(297,1067474069577007252),(304,1098981675319500948),(313,69826371084375),(315,1076482369484349600),(330,1053948428160475281),(336,7121289990348714803263),(347,1769946542883889170),(366,846777897163456660),(367,5704802357),(371,135252682408117),(374,12752191654),(378,382835107532316694),(390,106115020169364),(394,1121531561642467481),(397,833231906056503320),(402,17114652887),(406,9298023808193998979227),(409,9076897086833086128283),(423,1053948428361834670),(424,128655814009006),(426,128655545508014),(429,140202632290485),(439,382841706011369494),(445,184665178586120209),(446,38085074315869460290191404),(447,37480611392548597437677612),(450,128655814025388),(451,1148546560793501868),(459,140204578291884),(482,16711868600),(484,140204712665261),(491,80273342496835),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(502,178125984538628),(514,2576175538225075431371720677081132),(516,1468220762757849094),(517,1468229558850871302),(527,1035945575865442438),(530,7969961814928219381895),(548,140204712902849),(550,15053020595190753755202),(552,112709740839044),(555,113809252466820),(558,120406322233476),(560,12953395335),(563,6308864032),(574,113260906021007),(611,14499546213186808733714),(618,981902380739747986),(622,414379000178704404),(631,990910679573102740),(635,9445881522748330311893),(637,828759099801927813),(643,51683221053465),(644,1148538315999994054),(645,122060287959238),(648,122060287959247),(665,52232909922324),(700,311992929939422362203222278210),(717,140204712976574),(723,15839297700),(726,131401304367238),(737,1121531563521540249),(742,130857387614374),(755,200118431744044),(765,7674606730971398152334),(770,1648378493358686254),(771,14765711573),(782,1144045712428351662),(847,1108007568553951385),(848,1148553160883421371),(855,140204713132220),(862,1144052860663316666),(876,1153060608667254972),(878,382838957232504857),(888,1157563659545428159),(890,990910129817165977),(891,1153061709118496990),(894,1153061708313116862),(895,1144045712428294318),(908,2804215883863232135172),(909,1751936540138848260),(910,1769950938648330244),(911,1886474563802689492889026456379398),(912,7674638263316085088398),(913,562997787881807897),(914,1751958533056086060),(915,1823994134176776196),(916,3318039),(917,1842008532686258180),(918,945855437886095507),(921,3252489),(922,3318025),(923,15089544747482167164932),(924,3350797),(925,3350799),(926,19949194593124084025966596),(927,3252501),(928,25389877416323669033009156),(929,3318037),(930,3350805),(931,562996686692458516),(933,3252503),(935,139104663568468),(936,3350807),(937,3318043),(938,3318049),(940,3219749),(941,3252517),(942,3285285),(944,3350821),(945,3186983),(947,3252519),(948,3285287),(949,3350823),(950,1769972931565568044),(951,1787960941393371154),(952,1783483730447679532),(953,1801471740275482642),(954,1819512527466643500),(955,1842030525603495980),(956,32038895664264827462058000),(958,14352044320389790793794),(959,14499618272979467206722),(960,12876304794493026664514),(964,127008022667411),(965,3350845),(966,16980222145),(971,3350847),(972,129202415255684),(974,3219781),(975,3252549),(976,3285317),(977,3318085),(979,3187015),(981,3252551),(982,3318087),(984,14942340130748496445506),(985,990910129817288885),(986,121509256011858),(987,140200686092433),(988,66463915080413077098492932885202812978),(989,15053110685878018850874),(990,32039854998555396720312336),(993,3318097),(994,3219821),(995,1144045712428376238),(996,262463237744553761983627837444),(997,3318109),(998,9445877009802451091630),(999,136901815607460),(1000,140203236540585),(1001,80273342496875),(1002,756685010740740136),(1003,954843394345042004),(1006,864771401797632064),(1010,274854729019115366590001463342),(1012,1134987379439861884),(1015,1143994578694602878),(1016,963850593599782998),(1017,1035908187637710950),(1018,684627416702812184),(1019,810728206269186100),(1020,1053969319149895852),(1022,12349513901),(1026,981901280825409620),(1027,752161617823416390),(1036,140754468438203),(1040,90713736257586),(1041,1148555356550946997),(1050,139104932823224),(1051,968375086901174407),(1052,17114833077),(1053,9445872513900345131213),(1054,2150098844208105591415719610859524),(1055,14430150863),(1056,761196308224704647),(1057,972895730301075622),(1058,9408979025203169960124),(1059,1153050160420790432),(1060,1148557008905683125),(1061,140203236368577),(1062,140202162692231),(1066,2150098844208105591415721020260358),(1077,1117012568181407864),(1087,127008761233574),(1097,127008761233577),(1099,77380587633871627382128813),(1101,1148546560189415596),(1104,7859069664260307075112),(1105,1153061708178972848),(1107,1116972980930379896),(1109,950360687787524228),(1111,140203236155558),(1138,56630687973455),(1139,1139548160517644476),(1140,69827377741886),(1141,51682885672982),(1142,779213455983067284),(1143,68725181653069),(1144,69825297276990),(1145,1098984424098644121),(1146,1148536666665402575),(1147,14966030368),(1148,1135036307237224510),(1149,130857387319462),(1150,51682885394454),(1151,563000534983155732),(1152,50583374045204),(1153,1148539965267435730),(1154,9002984002601855647877),(1155,118211795656837),(1156,1148557009576755388),(1157,130304208502836),(1158,130306355986516),(1159,1139547609687818408),(1160,833250047998459944),(1161,977380083239649332),(1162,74357940935341591244529842),(1163,977386680309416000),(1164,119307280253012),(1165,119305065365528),(1166,977380085454241844),(1167,9408979022452780179644),(1168,68725785665568),(1169,9408978994412616089624),(1170,140754200355032),(1171,139104932790487),(1172,968365188880334983),(1173,17114267814),(1174,17114267826),(1175,139104597328068),(1176,101715093749800),(1177,101709120864280),(1178,864792295471300672),(1179,127008090284242),(1180,572017632124526614),(1181,833265441161150488),(1182,139102651064525),(1183,9445881522748867313852),(1184,17114267829),(1185,122060287959175),(1186,118759605084296),(1187,2435078316766309433348),(1188,104463940657294),(1189,9113790554088039424148),(1190,1053948428160475305),(1191,977380085454536756),(1192,990910679573176468),(1193,30830486412040401280090116),(1194,136905640345652),(1195,1121515065813467188),(1196,140754468700348),(1197,139104663273524),(1198,262470492037476332793191841836),(1199,1148549312323993772),(1200,140203773083820),(1201,1148555359436914878),(1202,9002970478057333629075),(1203,9445602264933595545769),(1204,118210855846020),(1205,6936804533563641110676),(1206,135252279705663),(1207,9445881489759491457184),(1208,9445881489759491457177),(1209,9445872513900343959613),(1211,631425893670531656723845333176),(1212,17114800312),(1213,104465954054279),(1214,1116968032187777040),(1215,9076856534643485229188),(1216,1153060609606779061),(1217,140202229817554),(1218,118757524668552),(1219,84122639433780),(1220,1139529467276443796),(1221,74357940935342691024781490),(1222,101715093651496),(1223,127008023134361),(1224,1841985443277717510),(1225,1053947328648847525),(1226,101715094102056),(1227,140754468577468),(1228,47834460618772),(1229,118761685926023),(1230,69824827490336),(1231,130857387475110),(1232,139100570427540),(1233,104465954103465),(1234,140203437580460),(1235,8523571262),(1236,9076798002144061358246),(1237,140200082030758),(1238,1153027620231151792),(1239,46733808001044),(1240,16711663797),(1241,1126021967399051411),(1242,828757450534715528),(1243,1153060606787821737),(1244,1139531666433941652),(1245,32039854985043497856811029),(1246,869295894495019144),(1247,9445872482560236716185),(1248,1099002567046897797),(1249,118761551667348),(1250,118761551708308),(1251,972865490711117969),(1252,139102651064468),(1253,7969876195949173481492),(1254,69827377725500),(1255,134155586904269),(1256,136901613223960),(1257,130855642464337),(1258,16711876792),(1259,972878685320454277),(1260,1144036915261587611),(1261,9371909869178868465806),(1262,15168348324),(1263,74357940935341590908985522),(1264,45633759518740),(1265,382851601616109593),(1266,21103746043025664075431042373938323519),(1267,134156258132005),(1269,35738289045529),(1270,9445881522749001547998),(1271,1182079707477549035912689670677829907248103428),(1272,2150190453584585897409895756611588),(1273,9003074081733309276242),(1274,1765446242529656878),(1275,1139539361270243502),(1276,968388282382753937),(1277,1148546559988080785),(1278,130300517498940),(1279,69824827506758),(1280,9003029029246576050236),(1281,1126021967399051474),(1282,16980336855),(1283,1139544861311606980),(1284,9002839869819446263869),(1285,139103925936302),(1286,15089914069593136472110),(1287,9076897091229387759764),(1288,1153050160420618393),(1289,9224471042172615540923),(1290,135252883734706),(1291,9445804942310728138925),(1292,7674624745369370738828),(1293,32039854985043497856811012),(1294,139100570427539),(1295,9408893424370630099113),(1296,139100570427525),(1297,69827377856604),(1298,122601385640006),(1299,139103388999853),(1300,127005942497449),(1301,90713266470932),(1302,1153050160420815008),(1303,140753461969069),(1304,140754200477880),(1305,140754200223957),(1306,35738289143833),(1307,562985691710398489),(1308,1153058410315284693),(1309,9150242661430939549736),(1310,562985691106377760),(1311,69827377872990),(1312,1153050160420815024),(1313,140204444541154),(1314,67626139820052),(1315,1787965337157812228),(1316,3837161484502867968005),(1317,414377898519330836),(1318,136905037201604),(1319,1153027620231151761),(1320,122058542899360),(1321,15839297573),(1322,103912238432348),(1323,69824827531334),(1324,314473646127153998484904353836),(1325,184665178586136593),(1326,1144051206965936180),(1327,563017029805252677),(1328,1062957276078612647),(1329,32947139699609123953328172),(1330,17114652841),(1331,81919790981188),(1332,1098981675520925860),(1333,9408965512754617868478),(1334,8634116660276118233255),(1335,105011884277870),(1336,15053020596840490975298),(1337,414377898519330841),(1338,67623992074260),(1339,475423382946137693177195593753),(1340,563009333223923732),(1341,14610298737421724516418),(1342,864795044452089920),(1343,68725651431484),(1344,563000536661000252),(1345,141303955308668),(1346,140202498285778),(1347,382843355278901268),(1348,9002839869819446468756),(1349,382835108740366361),(1350,8707709976289488437393),(1351,8117414157133011886213),(1352,17181909173),(1353,9335178535359059820717),(1354,136905707995317),(1355,139103388934308),(1356,108307600261140),(1357,69825297104947),(1358,869298094524989600),(1359,1148553160883396798),(1360,2150158270771006118245127244169262),(1361,1126004373065261210),(1362,1121513967375269952),(1363,47834460635158),(1364,9445881522749001547966),(1365,1153058410315284673),(1366,120960776315013),(1367,8634058124478226407589),(1368,16711852216),(1369,3837386660635610390535),(1370,124259109470341),(1371,869299194305118384),(1372,954847243642388564),(1373,14430150804),(1374,140204243247199),(1375,238708374114467845),(1376,1098999269854716114),(1377,999903580881313934),(1378,1144031964371345448),(1379,9224480056518695886995),(1380,115460667506835),(1381,1745043),(1382,1121489226686472340),(1383,990912327162527892),(1384,136903694426260),(1385,999887088206897294),(1386,81919790981202),(1387,122060287959253),(1388,292766963879641105),(1389,68725181644832),(1390,16711876761),(1391,16711868569),(1392,50582904119313),(1393,101167217918085),(1394,1153051260938985617),(1395,136905708208309),(1396,972891881875906693),(1397,972891881876004997),(1398,140753461944496),(1399,7674638264415596716168),(1400,1108004270018969747),(1401,118761685827731),(1402,1107994922089595015),(1403,314470321470415540720478142508),(1404,134702254981172),(1405,1153060606787821713),(1406,9445602261634255282336),(1407,7969822193993922060423),(1408,9445786914167585177760),(1409,1071953480082833553),(1410,127005942497455),(1411,1126004373065261234),(1412,1108012517093662791),(1413,140754468946108),(1414,1108012517093875847),(1415,999903582626250887),(1416,9002893914664443609236),(1417,14295916708),(1418,16980582581),(1419,1130537662727880868),(1420,999903582626250897),(1421,936845490254913671),(1422,1108016912322150575),(1423,135252078354585),(1424,127006345199797),(1425,1040450275138142343),(1426,12348547111),(1427,77078024065484060171321492),(1428,8117414159882596286597),(1429,9335151509363249086587),(1430,17114243225),(1431,1071978770998018193),(1432,9408947493957793226929),(1433,16376414413),(1434,1139539361538744494),(1435,74357461319945091019423815),(1436,140754468823228),(1437,9445881518900173586611),(1438,135255904018630),(1439,12953518246),(1440,69827377872958),(1441,9445881518899099844780),(1442,77380661402828025145704620),(1443,9445872513898734125235),(1444,103908211294240),(1445,9002857885867424759941),(1446,262468981064678267941168398340),(1447,382843355748802580),(1448,9445881522749001416894),(1449,752191854459879465),(1450,7822234720708013883476),(1451,1130538760897487046),(1452,572013783364051023),(1453,828755250907390100),(1454,968371786755506323),(1455,14429888659),(1456,3173137230899041058820),(1457,16510361781),(1458,14429986997),(1459,8818579613909079687364),(1460,6107603012),(1461,69825095966752),(1462,140204712845502),(1463,1148557008100319422),(1464,105563921317904),(1465,77078356160948071067795645),(1466,1117015317564457080),(1467,981897982156210240),(1468,1144034165945630846),(1469,936845490254913669),(1470,1148548762367180998),(1471,121501739794452),(1472,1148524020469465248),(1473,15090008677071349866542),(1474,869298094323663008),(1475,70730204146703035830247557),(1476,6494033124651959386247),(1477,135252883783861),(1478,16912310332),(1479,14314961665113761153068),(1480,37782916774043436552929324),(1481,8389484636),(1482,47833453633555),(1483,120960709206197),(1484,118761685901510),(1485,68725651243067),(1486,9150521906049252991096),(1487,96767761850501),(1488,69827176046639),(1489,6174711875),(1490,69825296998447),(1491,122060287959187),(1492,1098981675319459988),(1493,1153061705292939440),(1494,743151115872550920),(1495,1098984424568430740),(1496,135254830145749),(1497,1148557009711120606),(1498,140754603188446),(1499,12148088980),(1500,170161456337575601869779096912309474443270),(1501,1139542110049312935),(1502,9408979015306088816830),(1503,68725651152941),(1504,68725651284027),(1505,9408965511654300860594),(1506,140200686092464),(1507,1004420927289540672),(1508,468430992672219143),(1509,84023517487858735846146057),(1510,382828510462550021),(1511,1135029716073300092),(1512,139101174407332),(1513,869294244891705468),(1514,184724061036560),(1515,9445881489759759958192),(1516,168797668150216573936684183442075429158916),(1517,140754602811568),(1518,1139539361538736273),(1519,8523702366),(1520,69825297129531),(1521,141295700901952),(1522,1134976383651840024),(1523,135255904018647),(1524,140203236540631),(1525,9003002018100078477460),(1526,69827176292384),(1527,572025876515348512),(1528,108312969494662),(1529,414377896640176147),(1530,423386199231766547),(1531,15503909077),(1532,118210453553333),(1533,9408708776786176376977),(1534,9003002017000365523125),(1535,828755251175825543),(1536,105011884277854),(1537,1144020420103487504),(1538,69826370846779),(1539,959376134184804486),(1540,932341890627543180),(1541,127008023109777),(1542,8634058129426028748932),(1543,1148553159809441980),(1544,1837529677708247086),(1545,1139515171947372722),(1546,136905573990569),(1547,1148553160413692070),(1548,14905446628855839596585),(1549,571992890025566240),(1550,135255434215599),(1551,140204712566957),(1552,981902380337037398),(1553,4649056922773817245740),(1554,9408947493957323702462),(1555,122060287959250),(1556,73752592523266994566897812),(1557,752191854459822088),(1558,21103644601263457654040081686669410348),(1559,50583642480708),(1560,1139547059999326328),(1561,76473561164711435246616748),(1562,9150557956290641444984),(1563,9408947491757964665004),(1564,14295769269),(1565,8275532635339373413657462557933634),(1566,131400163344478),(1567,5192923330552647002326580954972348),(1568,1040450275608494216),(1569,136354073288824),(1570,113809185407112),(1571,20771337580031890127038055711911231492),(1572,70729281737446155435212953),(1573,563017029335531597),(1574,14942434715137905098818),(1575,14610393321811133169730),(1576,1108010317802823878),(1577,1004420928631717972),(1578,131400163115070),(1579,1004420928095387712),(1580,815244452025278612),(1581,14831829024),(1582,50582702522385),(1583,128655813984433),(1584,9076838537839242690726),(1585,1315079681783144452),(1586,972891882479747205),(1587,118761014304901),(1588,562985690770808864),(1589,1108004270019068111),(1590,108862792409223),(1592,118761216065669),(1593,73752444949314404689027219),(1594,103912238317660),(1595,9445881521099733713071),(1596,936844940499099788),(1597,1153061709118619823),(1598,140204444647640),(1599,887308094182588581),(1600,9408965512754617835710),(1601,1468220762757849127),(1602,490934145456111620),(1603,32946623168259260972310589),(1604,792726454291169289),(1605,468430992672694351),(1606,292766964148019217),(1607,9076653869361316356265),(1608,130304812490844),(1609,42374132388109497791028127430919815206),(1610,981897982155816976),(1611,563017030878896181),(1612,76473560971029160861778068),(1613,9335178504563673677892),(1614,8191282198221545406598),(1615,1035950524204638342),(1616,6198795139782940852264),(1617,127008090284179),(1618,9445881522748464644268),(1619,1139539361538703520),(1620,756689958543065128),(1621,1148546563343655089),(1622,13154680941),(1623,140751448678576),(1624,1148557009912447198),(1625,131404995559591),(1626,9408979019154983493822),(1627,12953395366),(1628,950343643813716100),(1629,6678527591384127406120),(1630,50780529785106249844572200),(1632,7969889740290744451206),(1633,631423777164660390964994629766),(1634,7674638263316085088392),(1635,16577495204),(1636,9003002020299101733012),(1637,846777897163530388),(1638,134155586674861),(1639,134156258173092),(1640,1148554810687914168),(1641,828750302635237509),(1642,136905037242564),(1643,563017029805154349),(1644,815243901531111464),(1645,136903963353236),(1646,139104933036216),(1647,140204712829121),(1648,414377900465627161),(1649,382838957635182617),(1650,1121531563521794232),(1651,1148557009912316094),(1652,1035925232349929606),(1653,68725584355360),(1654,563000535318634528),(1655,9445872513900345000109),(1656,9224480056519031406770),(1657,1126036811544150194),(1658,1022438075987951764),(1659,8389304387),(1660,1148557009979408577),(1661,35735805804564),(1662,1153061707239112879),(1663,140753326710833),(1664,15503769769),(1665,139104060408001),(1666,1108016365720846543),(1667,140203236540623),(1668,846777897163497620),(1669,8523538499),(1670,959354691829006472),(1671,130857387704535),(1672,5839020054),(1673,140754468946013),(1674,140754468946140),(1675,572025878327337013),(1676,828759099802067079),(1677,950367285595668612),(1678,1153060608667254977),(1679,140754468700353),(1680,972878685924434068),(1681,118760410325128),(1682,140754602811582),(1683,16980582569),(1684,1787953244006555652),(1685,15839436964),(1686,1121531563521417369),(1687,9445602264933595422873),(1688,136904097587413),(1689,118757524668561),(1690,828755250437587089),(1691,9002984002601856114836),(1692,292768063391268881),(1693,1116976830227726456),(1694,17114800344),(1695,1153058410180960472),(1696,68725181546556),(1697,139104597328036),(1698,9003074081739819655349),(1699,19948161548430509430849540),(1700,1153052360450580625),(1701,14295908505),(1702,118761148940424),(1703,981897982155882520),(1704,10805297244),(1705,118761685901447),(1706,1135008822265348120),(1707,106115020169237),(1708,1153051260939149481),(1709,9003002018649833898131),(1710,9445804952206936891567),(1711,972878685320454279),(1712,134155922342052),(1713,810740302977540228),(1714,1153061706366836926),(1715,118761551691974),(1716,562985691106394148),(1717,14831714336),(1718,923334691372802184),(1719,17614096561584327188230061121174118446),(1720,15973802153),(1721,140753327743152),(1722,130855843766437),(1723,134156258173124),(1724,134156258173141),(1725,14965932064),(1727,1153051260871901359),(1728,1108007568822436055),(1729,68725181661252),(1730,135254628827351),(1731,118761014722696),(1732,117110136324243),(1733,572017631654699070),(1734,124257968742564),(1735,118210252128422),(1736,118210252030003),(1737,633901773896676369865131942062),(1738,17114833116),(1739,140204511707358),(1740,972895729361166471),(1741,972894629849727129),(1742,7600927857560291246223),(1743,2039961),(1744,9335178535360133562461),(1745,101167217803412),(1746,887310292400414868),(1747,563017029805056045),(1748,972878685924491417),(1749,828750302635262097),(1750,563000534513369133),(1751,1468229559052197894),(1752,69825163092000),(1753,50033618231328),(1754,69826371051582),(1755,140754468847821),(1756,262470492037476332790507159556),(1757,1139532215585275928),(1758,1071986467445186736),(1759,69827377872983),(1760,9076667380160198467753),(1762,9335178509518388240466),(1763,307032101879285932216369381380),(1764,77078097870495646521802942),(1765,51682415419409),(1766,12349464742),(1767,101165338624136),(1768,15503909030),(1769,68725315903508),(1770,1058430035071910020),(1771,13429792702689284948012),(1772,140754468602032),(1773,4464607518428148080678),(1774,619043772825396592919198736408),(1775,140754200461481),(1776,71939720383737310022566057),(1777,120960574963860),(1778,9445854497302811967641),(1779,136905573605529),(1780,81917643235364),(1781,103913848479780),(1782,549493036447842323),(1783,9261364524271848161428),(1784,116011430297753),(1785,1098981675319500964),(1786,7674633757517434462344),(1787,968361891083747473),(1788,14610298740171107565634),(1789,12839492372788973043793),(1790,1121524962827796649),(1791,77078245480485830585467052),(1792,1022421581635739802),(1793,120960574963733),(1794,68725181661204),(1795,1107989974287269927),(1796,69827377684542),(1797,1925204),(1798,104464947396761),(1800,262474119257666047147430658054),(1801,9445881521099197178046),(1802,828755250437578897),(1804,15838257189),(1805,562996687028002841),(1806,1319612968828518444),(1807,9003074081739215569064),(1808,134156190646440),(1809,828750302635163781),(1810,972883633122779284),(1812,68726725238869),(1813,64985666451520366804639794),(1814,210469755910001258964296187908),(1815,9076770979996205637767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x382a188c5710b1d 0x61c22ac5970aa2 0x18cc25284b91022 0x23642ee85df002e) (w 0xb3222fc8890e26 0x17fc37446938566 0x117c05746998ae6 0x1c943ed40af905a)) (q (w 0x12940c4845488bf 0x5c2ee85df0c66 0x18ca22ac0af105a 0x25d600b85dd0bbe) (w 0x124013847117b1 0x2dc05c81f30256 0x14b42b9828900d2 0x12e42cb85951022))) (q (q (w 0x227c2e98975094a 0x62438288dd10be 0x20b422a88d9015e 0x343c4ce88c28093) (w 0x173c31988cd094a 0x17842ee85df0092 0x1c1446e885f002e 0x115446c80af0312)) (q (w 0x12641680bf11aa 0x12940c48d130b2d 0x177c2f180490c6a 0x20b405780170bba) (w 0x8c2024c45511b2 0x3744dc88b701d2 0x2de2a388d90256 0xfb45d884e1116d)))) (q (q (q (w 0x291c09280d30d1e 0x174c6278bd90f3e 0x15cc2b4852d113e 0x382a05cc5711186) (w 0x19402f80b90a9e 0x20442b888c3016e 0x129425c85970b2a 0x5c2ee85df0c66)) (q (w 0x23640c4870511ba 0x2bc22a80490c62 0x20b400b85dd0bbe 0x2be0748b4e8093) (w 0x2f9a05bc3731809 0x34409240b98d16 0x8c61ae8b8481a3 0x1c6222ac76d13e9))) (q (q (w 0x158c303447181c2 0x23ac08e89008ba7 0x44c08a872a905b 0x1aa419f86c4913f) (w 0x235617d82e6919b 0x25d62a8882d1241 0x2af24dcc38b07a5 0x27a62b888dd0d12)) (q (w 0x1dd24fac0dd176d 0x5fa55ec37506e6 0x12f46254be788fa 0x32fe1ae83ca98df) (w 0x344e3cc80f30091 0x344a6bec48d0899 0xbb44eb813915fe 0x1dac0e74aff8092))))) (q (q (q (q (w 0x12433a88f29a27 0x62c4084dc38572 0x18cc25284b90b2a 0x382e00b85dd0bbe) (w 0x3162707c8dd0ae2 0x63c0244c598202 0x389e31d85ba9c2f 0x7943468cd312fd)) (q (w 0x5fc1768d9d00aa 0x116c11783030716 0xd2a669c049032e 0x2bfa6cec7250f06) (w 0x27342a888b70a46 0xf4c19c871311b2 0x12418180170796 0x38c638988d895ff))) (q (q (w 0x1240cb838b15fd 0x2bfe707888911ba 0x382a707c6711c41 0x25fa4f4c88913d2) (w 0x16ac09a80510066 0xb3c16680dd0352 0xbb402485e10bba 0x25fe03f8e228b57)) (q (w 0x19441e583390b55 0x24b40cb88750562 0x27a4181838d165a 0x2bfc02480170d12) (w 0x27a62a98c5c8b57 0xf2a57fc56b0899 0x34a43b84e21833a 0x97c13285ba9c67)))) (q (q (q (w 0x1ec5af87989c6b 0x7f409a881100a2 0xebc02481830316 0xbf417382f306e2) (w 0x230c34780490572 0x383c38b41fd8b56 0x5c2ee85df0c62 0x320444481fd017e)) (q (w 0x230c34785df0bc6 0x84205fc3710b56 0xb343cc81a900fe 0xbb415882c103b2) (w 0x5c05f830705e2 0x16ac461868f0092 0x22241b881fd10ea 0x177c2f18c80817f))) (q (q (w 0x237454d8e2a8bc7 0x1a3c02485e31903 0x20440c185ab1186 0x21d405f83af0316) (w 0x32022f1c88903fa 0x62c40885e3073e 0x230c02483af0306 0x22240fe88750b56)) (q (w 0x279c16640bf817e 0xac432885e10bba 0xc0c5fc82f110ea 0x16ac46180490d1e) (w 0x60c65f41fd817e 0x1786024830f002e 0x22dc31a85511c61 0x16542a384a50dea)))))) (q (q (q (q (q (w 0x17742ef85e10b26 0x16ac4618049002e 0x177e1b881fc8bbb 0x2fa2f0c51d1a41) (w 0x23e446e45dd8bba 0x177c05f838d1b86 0x154436345dd8bba 0x22de0ce80488bc7)) (q (w 0x23e6024851d0271 0x23e41da83bf1671 0x236454d82cf01ba 0x7f41c688dd11d2) (w 0x16ac46180490606 0x177443a85df017e 0x62c6fb8810817f 0x22220fec0490306))) (q (q (w 0xac451543bf9c16 0xc1c0ec8837040e 0x81e0248075002e 0x2a722eec2c11591) (w 0x12400b8303116e 0x5e1df80bf0672 0x36a205fc4a50869 0x6746cd43bf8a3a)) (q (w 0x2b407f8d328bbf 0x8bc28e89430f32 0x16ac461804908b6 0x5fc0a180170ad2) (w 0x15a41b88e1702f6 0x34e440840ad802e 0x20407f8cc103fa 0x2e9c4a1850b0f32)))) (q (q (q (w 0x16ac46180490a3a 0x37520fec0170ad2 0x34e2117c04901fe 0x2b40fe445b8316) (w 0x334a056c88910be 0x5e00b80ad0ad2 0x81c11740ad81aa 0x12418385e101ba)) (q (w 0x21d400b85ab1186 0x3ac5234017815a 0x18c08a81268093 0x35602781f2815b) (w 0x1cf2093c40b008e 0x23ac27f81fd809a 0x7d2103c0ef097a 0x122c281422f805a))) (q (q (w 0x178620385028b57 0x101c0f98043154d 0x2af46c54799839a 0xf641f68a1b0f46) (w 0x88c3b986469023 0xfb461d47738bb6 0x123451f48378f4a 0x21d62bb84ff10bf)) (q (w 0x31c24d80a1083d 0x14a421c4889886e 0x230e6d784fe916f 0x1cac281806301a9) (w 0xe7c2cd40d5913e 0x1dce2ec877291b3 0x23762a686a70d8d 0x164c242854914f5))))) (q (q (q (q (w 0x12f42ca84ff08ce 0x784306899e91f3 0x28ae3468b6293cf 0x742553c8cf111a) (w 0x2b260f881f504b2 0x29c259cc2f905d9 0x16342b78125113e 0x7c25b1c4bd09be)) (q (w 0x18c2818bf9809e 0xe4c5de4c3b822a 0x1ba45c186ee977b 0x16dc007888f14e2) (w 0xb40f881c90396 0x44c2018719004a 0x11ac27f83db022a 0x221c25e84df09c2))) (q (q (w 0x44c38c4b8391d6 0x13fc640c3db022a 0x7242e54cbf88d6 0x32fc012802d03e2) (w 0x1004442868d0b3a 0x2e0a669c4bd09fe 0x137c2708cd30572 0x1ba25c1c8eb097a)) (q (w 0x2f32669c6db0d46 0x3a690ccbf0312 0x1aa43624d338572 0x13846908b829a73) (w 0x2e0e47584bd09be 0x136c38c84650b21 0x7cc10981d08b23 0x84e5648c630362)))) (q (q (q (w 0x44523877311f1 0xb145c180e7023a 0xf6c47581150226 0x2cfa5c1c4bd09fe) (w 0xb40f881c905f2 0x137c2708cbf004a 0xb72690c4bd11d6 0x2e126e1c1a905f2)) (q (w 0x370c0fa827b0326 0x348406e811f06ba 0x1c625c1c8eb1706 0x370e0898d2187b2) (w 0x2f32699cd33111d 0x137c2358dc30b1a 0x12f42708b83015a 0x37542c681249bab))) (q (q (w 0x37565c184bd09be 0x1dcc6fbca471bf1 0x39c07084bd0022 0x2e0c2a782c5022a) (w 0x4546e14e0b9baa 0x383e5da888e9b87 0x370c70bc4650b2d 0x39c25e8e0b09b6)) (q (w 0x136a6e1cdd5023a 0x22a2705ca711c2e 0x15c467b88ad1072 0x30ea6e1cb831b86) (w 0x1d8406a872b18c6 0x440d88c3a81ab 0x29c410c87730eba 0x3545c185030916))))))) (q (q (q (q (q (q (w 0x39c0708dc31a22 0x4625e82c51baa 0x7d210cc0171091 0x1aa41a4823d0472) (w 0x8644468c4b0d96 0x136c2368569058a 0x48e09185968433 0x101c61d8c63024d)) (q (w 0x1e0c3c3871b0eba 0x48c10c80d50f5e 0x221c447844d08ca 0x344406a85030916) (w 0x375407380e11b86 0x12f400884db058a 0x48e5c1856b0ae2 0x6242cb846507d9))) (q (q (w 0x344406a87a50246 0x375407380e11b86 0x12f400884db058a 0xd7433c8bae8023) (w 0x7ca10cc0dd0247 0x421a4c1f118c6 0x1c62008cdd50432 0x9438c421988d6)) (q (w 0x1dce0c4812a8ebb 0x23ac08981150eba 0x137c270846b10a6 0x4aa3c3c011097a) (w 0x2d8c2c68b83804a 0x2d8e25e84e109be 0x4442e88530f0e 0x8cc0a281768f0f)))) (q (q (q (w 0x1ff466c826700aa 0x2ebc1c58b8505da 0x5c1ae867905f2 0x443c388510326) (w 0x15bc7058df88f0f 0x47444f8a4711f2 0x217442984bd022a 0x443c380e101ce)) (q (w 0x3446705844c9877 0x15ac09480470e56 0x217442988510312 0x122c3c380e101ce) (w 0x30ec47584bd0a06 0xd745d740118022 0x19e43c380dd0022 0x1e1e496887a8023))) (q (q (w 0x221a360c6c105a5 0x17542ed8c3b992e 0x138465f88ea9b87 0x10da65fc4bd09be) (w 0xd845a14dd580fa 0x31bc2264c0f981e 0x15de2ba85770d4a 0xf42705c3f907c1)) (q (w 0x9ec1c583650e26 0x60c0c481f510ce 0x32fc0338bcd005a 0x137c270855110f2) (w 0x119438c4cbf897a 0x100c53885909c2f 0x1c9c3b2875f0426 0x47408f889f0e3a))))) (q (q (q (q (w 0x44c4398cbf01ce 0x13fc1ed88eb022a 0x1edc46d4591897a 0x235c5ef880f06ca) (w 0x9646ce4765910e 0x7c40fa82b30472 0x32040168a8b05a6 0x4ac0c481870eca)) (q (w 0x13842a785510eba 0xf6c2c880e909be 0x23ac27f8113022a 0x6242cb4591897a) (w 0x61c3db88008ecb 0x21e436585970672 0x11b43b288670892 0x113453884db08ca))) (q (q (w 0x2d8c07380e101aa 0x12f4434887310f6 0x15ac2b8856f0ad2 0x24b206ac0110b22) (w 0x191c22482b1063e 0x176c2ec88d711b6 0x3a426f8b630aa2 0x15a42b880d505be)) (q (w 0x46c00884bd0b22 0x14c46be40d58d22 0x1c9c55e86ed0dde 0x16461328aa08a63) (w 0x21943748a9b091a 0x18fc1598339123e 0x62454582d310a2 0x3204338812b005a)))) (q (q (q (w 0x218c08981150eba 0x15242a888eb09fe 0x13842a3846b16c6 0x214c42e80e909be) (w 0x12f400880d5109e 0x185c1d08aa88023 0xbf44d047b78d0a 0xbf44d54aa18202)) (q (w 0x1d2e3a581169357 0x2c9a554c729022d 0x19e408082fd0572 0x2c9e00b8867111e) (w 0x84a640c1b103dd 0x1e6c3d287630ec2 0x1e8c1f6421387da 0x40409147638ebe))) (q (q (w 0x14c639585308247 0x37744c086290865 0x20c41b586750a8e 0x2a844464cbf8aa2) (w 0x16541d48d8a9afb 0x9f44ae8485091a 0x72c4ae43a997c2 0xa0c1d44ddd8806)) (q (w 0x1d4400181168753 0x12343a8ca711436 0x3bc65f86a30dd2 0x134200846b07d2) (w 0x13e42948e2b8a92 0x20ca718c4d70d22 0x20744188e311072 0x23ac25e84ff0aa2)))))) (q (q (q (q (q (w 0x11ac07787509c63 0x1cdc3d247518a92 0x8ba109c3ed0426 0x62c109822f804a) (w 0x1d4447284850b2a 0x11ac2a4804d0752 0x3bc47584bd09fe 0x84c6be88668427)) (q (w 0x2f92109ce310aa2 0x168a1d4c5511542 0x2394438859d1216 0xea43a888790ce2) (w 0xfa40088e310426 0x23ac25e84ff009a 0x123470842138aa2 0x20c449188328753))) (q (q (w 0xe341784737903a 0xe2c3fc49238606 0x3bc50d88e51052 0xe141764d7d802e) (w 0x35f401281f10392 0xbe45e887fd0352 0x2f4600b881d1062 0x60c1b88713079d)) (q (w 0x123455385951b16 0xe8c50d88e5090a 0x3842553c0ef09fe 0xdc4377848d0b6e) (w 0x7d40f8827b1c42 0xc3c5538025005a 0x1340778bd106ba 0x17dc3fc4aa789fe)))) (q (q (q (w 0x12344388cd30716 0x19c427f8a1b11ca 0x1c4c4df4d7d802e 0x9401681f504f6) (w 0x21e41b283031afa 0x26fe0778bd1154e 0x21e443d86b119f1 0x84c4df87370246)) (q (w 0x151c25e88eb0022 0x48e2a8854908d6 0x20ac4398aa111ad 0x137c27085510246) (w 0x334a091c011097a 0x78c2e54213891a 0x1a8c60082f08e6f 0xe1417849bf8ca6))) (q (q (w 0xa40fa4aa7802e 0xbf44184bd18042 0x2aa65548c189803 0x26ae47182b91355) (w 0x33e62ed85d90c8d 0x26026becaa11065 0x26066be86b10e0a 0x26064c089ab1061)) (q (w 0x12f427f804d128d 0x1dc24d5c0ef11d6 0x288c46b4d8b84fe 0xac0fe4e218baa) (w 0x12f447584db09fe 0x48c00881fd81de 0x6ac1a082d29c63 0x7d41d28a9a9c6f))))) (q (q (q (q (w 0x9401682d105a6 0x38b60758e2c9c73 0x38e42984e3b81de 0x14c62708e3708d6) (w 0x38e60d5823905a5 0x251a71ec6ab0899 0x39060268e3f81de 0x1cf602680ef0e79)) (q (w 0x390e02680eb128d 0x391607180eb1355 0x2b242db8a3f0695 0x1dc439287670f06) (w 0x7d415982591c72 0x9416882d303e2 0x23ac27f804d035a 0x2b222dbc4bd09c2))) (q (q (w 0x1d343bf876911ca 0x1d9c56447498e92 0x1d360f887711bba 0x2da42a78749022d) (w 0x84015802909b6 0x1345ef80ef040e 0x23ac06684bd09fe 0x286a3a4c0110246)) (q (w 0xc8c376476791ca 0x2f7c70846ad8d5a 0x371a3c1c54f0a92 0x1ab43c1848d1022) (w 0x26ac15a82cf0ece 0x13407781ad0356 0x152427088eb09fe 0x12f426f85510a9e)))) (q (q (q (w 0x16dc4d5478397be 0x1e0c16882b50a62 0x1345ef80ef09be 0x38b447584bd09fe) (w 0x12f427f804d01de 0x14c6008874911d6 0x2df22dbc4850b29 0x1e0e30487498b3a)) (q (w 0x13407781ad128d 0x9455481f49023 0x204416882b31c82 0x1a244914811809a) (w 0x137c10c84e09247 0x26ae34482f68433 0x2692554c0171949 0x153453d49a5802e))) (q (q (w 0xa146c54a7b8aaa 0x2b262f485a6850b 0xa1412c8d4703e1 0xa160778a470ee2) (w 0xeca349c33f0d25 0x3347214ca5858e 0x7ba6c5c0ef1a8f 0xa1607789f1050a)) (q (w 0x8e432385b503dd 0xa141a3834b0f76 0x16d60778a470f0a 0x38fa3ddcd8b09fd) (w 0x12f410c4d8b819a 0x27e131809e9b8f 0x136c131c46d0d95 0x311e5238a7b188e)))))))) (q (q (q (q (q (q (q (w 0x235a6eec63f0d85 0x1ee2716c8db1b2a 0x1e8419d83a70346 0xfb416785950f36) (w 0xad44728485091a 0x13440887510006 0x152447584bd09fe 0x151c71684d90a9e)) (q (w 0x1c643ae8a488347 0x191c3b381488f37 0x1e2c1a5832719f2 0xb443d287a30356) (w 0xc15a83ed059e 0x221c1c689aa864f 0x72412c874d11b6 0xb440f882b10566))) (q (q (w 0x1d743cd81ad1c72 0x13640d183270e32 0x12f427f804d01de 0x68e2a7854911d6) (w 0x1382193c4bd0f75 0x68e25e81a31c8a 0x3ac38c84650b1d 0x68c26f84db019a)) (q (w 0x12f427f804d01de 0x68e008853111d6 0x142428465106d 0x136c5c9858f01d6) (w 0x1340d1855109be 0x3bc25e88eb09fe 0x365443c41a38022 0x7c40e4898110f6)))) (q (q (q (w 0x4410380210052 0x48c2a885470a62 0x68c71841238346 0x67450841238246) (w 0xb720d1c0171066 0x151c6ca4207861e 0x14c61598c188697 0x7923a6c7051769)) (q (w 0x184430489ab00aa 0x1a2437d86fd0cbe 0x1e6c29882d08ecf 0x286c0018001035a) (w 0x365446b85318f62 0x151c29980ef0ade 0x12f427084df08d6 0x236c2b785308f17))) (q (q (w 0x1384299846b0f16 0x14c607784bd09be 0x2d0c4f6832b12bd 0x2b242d182490caa) (w 0x1ac458585e90ce2 0x15a4299c705002e 0x1284380478b87d2 0x1e2c26d479b82fe)) (q (w 0x5fa3c5c4bd0696 0x1fa23b3c39f0ece 0x205405280a1002a 0x118c23285970316) (w 0x5c46b84d91436 0x233c31287488f43 0x1d262008407086e 0x9ec1448b9f1029))))) (q (q (q (q (w 0x140c025804303e6 0x1fa41fc80810e92 0x136c53880050082 0x1d9c0a381430f42) (w 0xe7c0c7817b02fe 0x235c418856f0ad6 0x15a407784bd0f16 0x44091853101d6)) (q (w 0x140c3cc89468e93 0x10dc444840104f6 0x234440b80870972 0x168c2cb859d0316) (w 0xfa426c8a1b08ca 0x236c41980ef097a 0x1e2e27c856b0ade 0x16744688bc90bc1))) (q (q (w 0x1fbc1fc85a30b32 0x93c00281430082 0x1e2c26d854714e2 0x19c42f4856f031e) (w 0x1d2441988db11c6 0x14c406e80eb01c6 0x15a400880ef097a 0x2fe2298c0170246)) (q (w 0x10c0f845e1808e 0x12e2f085030096 0x14c629885710245 0x223a2f0c1970ecd) (w 0x15a45da41a38346 0x22342f088308e93 0x15a45f181a30e92 0x17862f48d028347)))) (q (q (q (w 0x4429885710345 0xd46b141a38246 0x1e2e0e585be8a63 0x1364364846d0e31) (w 0xb2402582c70c7e 0x3bc07180eb097a 0x29ec4a385aa8f33 0x3ac25e804b148e)) (q (w 0x136c5c680ef01c6 0x1afc16482c70f32 0x179a163cdd3097a 0x16ae36582c988da) (w 0x1e663f183431b5a 0x1e86342859d182d 0x1ee6344838d0df5 0xb2c19f85b512a5))) (q (q (w 0x11044a38c470a06 0x15dc3cc83ed087e 0x3ac07780050f4a 0x12f41638cf901c6) (w 0x1b2a163cdd309b2 0xfb43d187e10bce 0xb2c0d584d901d6 0xb2c13184bd0096)) (q (w 0x12f426c82c70096 0x4409181a31ba6 0x1b2c2368a1a84c7 0x68c1318d82858f) (w 0x212446d41a3897a 0x10fe55e8c0484c7 0x286a131c01704c5 0x168a2bbc02b01de)))))) (q (q (q (q (q (w 0x1d3443d45b58cb6 0x35f23ccc5710ad2 0x2f943cc85711072 0x68c09180110ae2) (w 0x1e962fb81c68f33 0x8ca1c3c017070d 0x5c1c24233802e 0x1fe600b87f8870b)) (q (w 0x2902408c017141d 0x5c5054837802e 0xd5600b83549093 0xd421a7c017069d) (w 0x5c5804351802e 0x211e00b884692bf 0x2cd24c0c0171325 0x5c4fb4993802e))) (q (q (w 0x27de00b8b4493db 0x5244dc0171135 0x5c14a4015802e 0x6600b8018852b) (w 0x2f7200dc0170035 0x5c61f4a0b802e 0x284600b8b30941f 0x30da520c017170d)) (q (w 0x5c4bb4a49802e 0x2c0600b8c5e92ef 0x329a598c0171955 0x5c5164b35802e) (w 0x2d1600b8c0c945b 0x25325c3c0171b25 0x5c4fd494d802e 0x2e7e00b8c3293f7)))) (q (q (q (w 0x3122127c017049d 0x5c5574bc9802e 0x2f7600b8dfc955f 0x37825f2c0171bfd) (w 0x5c5364bf9802e 0x2dce00b8b7294db 0x21c200bc017143d 0x287e433887b177a)) (q (w 0x2ef60f386bf0f31 0x20ca602cb9311ad 0x2c9c40f4c0d826a 0xac433c8a08964f) (w 0x33e444386c9061e 0x17542ed882b10e6 0x21ec38687668d93 0x9ec0f7476790ce))) (q (q (w 0x282616e83cb0352 0xbe450481c91671 0x79c3b38b270716 0x165c36581830672) (w 0x1b242bb846508da 0x35425e85511b06 0x15bc06e85690346 0x79c091856b0ae2)) (q (w 0x1b266e981e70f32 0x1e623b3c0150fed 0x49a364c1e70d92 0x1db43d381278396) (w 0x1ac28187310e5e 0x12c0f781f51b16 0x140c09381f28097 0x3b400380cd00d6))))) (q (q (q (q (w 0x1e9c39287350e86 0x12c0d887570ebe 0x1b2c0c583450756 0x15dc232846d0b2e) (w 0x15ac2b781a301aa 0x2f045de8c050246 0xac36481e70aa2 0x12e6e984bd1b06)) (q (w 0x1e62035c60916f9 0x2e3a025c1e70096 0x183458140d58e4a 0x1fa2076c1e10532) (w 0x643f941238036 0x206a093c0150036 0x2dc20d1c04b0022 0x338440f45778326))) (q (q (w 0x338441946c990ce 0xaa44b7472f90f6 0x19e458847318e1a 0x355c0d147438376) (w 0x18441a847999202 0x1c3415486fd178a 0x15a40d187a78726 0x1e663cc84bd0e5e)) (q (w 0x1d9e00d80190ecd 0x6dc4b7c5ed0b49 0x2e0431185a29413 0x192432a861106a2) (w 0x1c341c98c0f0dfa 0x136c0ce83e90ad2 0x1e6402584bd10ca 0xaa418b89708c47)))) (q (q (q (w 0x1e64311870d0dfb 0x6dc2f685a692e3 0x11b46d6895c9607 0x1b2c12b863f0d52) (w 0x2f2419c83510d8e 0xfa43a1887b1606 0x12f42b7856b1b06 0x37418b811b01de)) (q (w 0x1e6431188e30552 0xb92311c90112e2 0x169c33185e518ea 0x37426d83e90b52) (w 0x12c42881bb111a 0x188c25e86c90cf2 0xe7c00b47999202 0x46c499885112e3))) (q (q (w 0x12f46c183e91606 0x2c46446804b10a2 0x1a2459cc9a51685 0x34d4661817e96e3) (w 0x1a24420839f125a 0x188c588888e9083 0x25341e546238f32 0x188c2b484488f33)) (q (w 0x1cbc6ab84de9623 0x2df625e81a31622 0x2e3e00a801b0fa9 0xe2c60681ff1c19) (w 0x2ef60cb83170236 0x2f245e2c1b70421 0xd945de4c0d862e 0x2404025886501ba))))))) (q (q (q (q (q (q (w 0xe0e1c1894c977b 0x2bf260bc3d5079e 0x305c1a98993129a 0x2df45888bbc86a7) (w 0xdac6844afd8c46 0x12c42880dd1623 0x240417d84bd0d92 0x12f4364804b10a2)) (q (w 0x27da311c62315fa 0xe8467e4b7d98f6 0x196417089ed177b 0x19d43588c1f16fa) (w 0x30de0c788409867 0x223c025885101ba 0x15a402589331202 0x188e311811b15fa))) (q (q (w 0x1dd24a5c6491295 0x11944dd4afd99da 0x20741a182c69377 0x15bc4dd87651062) (w 0x136c0158ba30ad6 0x3743a18901097a 0x240425e84db07d2 0x2f0457e42c78346)) (q (w 0x26ee17d81a28e87 0x15ac2b784651435 0x12f426d802b1746 0x20842d34afd9202) (w 0x208636385e50c7e 0x20c440e83430d96 0xb1c4dd8afd0eca 0xb1e25e84db07d2)))) (q (q (q (w 0x24401f4afd965a 0x2bf657e8622987f 0x37e41668dad1a51 0x1b2c363846d0c7e) (w 0x311e431884f0686 0x1d0c1d9825b075d 0x15a461b47438686 0x24040158c4701ba)) (q (w 0x12c25e84db1746 0x31261a186ca986f 0x188c1638afd186d 0x30de162898c95fb) (w 0x2bf461b8307188d 0xac5d1804b058e 0x188c48084bd09b6 0x1cac0238502858f))) (q (q (w 0x38457ec89f0252 0xb3261bc4bd0312 0xbf44dd4c5f8c7e 0x30dc232844c9377) (w 0x136c0158ba30eca 0x21923b2c901097a 0x37402582c7176e 0x62c40b4ca79202)) (q (w 0x238c43d87431a6a 0x1d9406e82c71066 0x329c623856f0ad6 0x136c5d189010056) (w 0x1d0e0258623097a 0x15ac3b282c71065 0x31223b2c6230ade 0x238c43d87b108da))))) (q (q (q (q (w 0x1d9418382c70e86 0x2e8c0158ca7188e 0x15bc2b5890109b6 0xb1e311804b097a) (w 0x188e17286630b51 0x48e00a80190245 0x1d0e19d83410ee9 0x188a3b2cc5f0d8d)) (q (w 0x37433a81bb06d6 0x12f426d83e909be 0x30ca311c1a3058e 0x2cb44324c338e0a) (w 0x74c1cd8e0c988f 0x37417089ed188e 0xae433a804b1202 0x188e16386231376))) (q (q (w 0x2572623c5690e99 0x311c1634ca78682 0x311e0c78b5a858f 0x137c06e8cab860e) (w 0x188c16388650e5e 0x30da163c04b097a 0x6ec6f9462381ce 0x330e33a836b186f)) (q (w 0x2c3a67cc9bb1281 0x1f52587c2330742 0x26946474d098102 0x1a2415c836714fa) (w 0x26941aa896a94fb 0x28c060439d873a 0x25ae3118b628183 0x15a42a8874d10f1)))) (q (q (q (w 0x1cc267cccf9058e 0xa7c1194d298602 0x355e1058d358526 0x20c26b1c551058d) (w 0x15a40748d838e9a 0x2d8c6c14d8b99f2 0x33e46c582df0ad2 0x21044314cf99ac6)) (q (w 0x210608d88631aaa 0x59c04981450465 0x1fa26c1c84902da 0x21044bd82c101fe) (w 0x35540c7839f125a 0x358c3a6811b10c6 0x21062b48cf90096 0xd7461bc679186d))) (q (q (w 0xe6c1ca823299f3 0x25126c9c7fd1b17 0x28743f74de18116 0xae41af8b4b08c2) (w 0x238c43d83010cea 0x3a45b14a1d911e 0x22b40258865143a 0x287642088331ac6)) (q (w 0x22b42b7896b14e1 0x20cc50e8841058e 0x5143cc496b9082 0xe2c0cb817b06ca) (w 0x1e6644783070ad2 0xdc41d8827b1a31 0x3fc07987ef12f6 0x1e64183858d1956)))))) (q (q (q (q (q (w 0x21946b188e312d6 0xb1e16388410096 0xac026882d128d 0x136c5d184ff0b26) (w 0x12f44758901019a 0x1c1c1b289668f33 0x219c43c882d871a 0x1e642a881a31282)) (q (w 0x26ec18088669083 0x21060d18841128f 0x188c44f8b8309c1 0x330c4184623897a) (w 0x29c24b3c1a3103a 0x25ae3118595090a 0x13fc1ed89670312 0x1e642a8884111d6))) (q (q (w 0x1cc23ccc2c7097a 0x248407481831266 0x21060d1804b1ba6 0xe341e6829b002d) (w 0x20b64168830802f 0x1b244208ce11266 0xb140d1804b097a 0x20b6416881e8d93)) (q (w 0x27bc3d78daf0b29 0x60c0958025113e 0x210625e84ff022a 0x2a2c442802d13dd) (w 0x24d449582b103b6 0xb7c27088410e62 0x20b407488eb022a 0x15442a481a3097a)))) (q (q (q (w 0xb1c3cc86c90a9e 0x165402e80be8d93 0x61c40140bf8256 0x10e402e80890256) (w 0x13fc1f484010602 0x1b2449980e909c2 0x68c163804b097a 0x135c34884f90a52)) (q (w 0x38ec48046c98f32 0x23ac25e84ff009a 0x26641f484328e63 0x12942428a71000a) (w 0x1a4427c85290b2a 0x13fc20082df09ae 0x22421c482d897a 0x1fec71d899907d2))) (q (q (w 0x68c398882d0316 0x135c34884f90a52 0x12f427f804d0802 0xb1c3cc86c911d6) (w 0x6244b58ce08e63 0x23ac16f84ff0e62 0xb1c25e87990d92 0x100404584368d93)) (q (w 0x2d6a398c4a507d2 0x240406e85930306 0x20b62ae8b768f33 0x3162420c02d0431) (w 0x9ac4f64967831e 0x12cc6db86d50c72 0x18d24b5c6750bde 0xac70b46358c22))))) (q (q (q (q (w 0x24042c784db019a 0x12f427f804d01de 0x2a844274a1d91d6 0x2d8e0d98df29697) (w 0x2f12129c2530db5 0x46c6aa8971053e 0x154402588630116 0x1b2408d82c7143a)) (q (w 0x46c1a58a1c9747 0xd2e5d186c9058e 0x93a364c2490db1 0x42c3fa424f8286) (w 0x1a9c29a4ba381f2 0x138442082d08a6b 0x31660748e3a978b 0xb045144cab809a))) (q (q (w 0x182414f86309ac7 0x210642082d29b6f 0x2f4a5c7c019171d 0x12c43289750376) (w 0x64c0ff843892eb 0xfa420081ff996e 0xd9427084ff0716 0x21ec2a880e911c6)) (q (w 0x135c29489750e5e 0x20cc34884bd09f2 0x12c1a58865058e 0x1e62397c34b111e) (w 0x65c44749758aa2 0x25ec1de8d1897a7 0x3fc0798c170fde 0x2d6c4ba88e306ca)))) (q (q (q (w 0x219418b82c717a6 0x1cbc1a5888f0096 0x164c3118a70877b 0x234420186238312) (w 0x21ec4dd82b91452 0x12f427f804b10ca 0xb1c45683bd11d6 0x62405f472f8696)) (q (w 0x1a4427c84d70a52 0x13841f484ff0802 0x1cbc25e883301d2 0xb1c1a58833077a) (w 0x12c6238864877b 0xc4c080834b077a 0xd2c0258865077a 0xef408d83268e5f))) (q (q (w 0xd2c397887b11d6 0x100c3a84327858e 0x12f426f84e1009a 0x28a433188928e5f) (w 0xc9c08d872e92eb 0xef4183897511a2 0x23ac25e84ff0802 0xd2c0258865058e)) (q (w 0x7f62a881fc858f 0x7f443186751931 0x20403b87d5057a 0x442b88197026a) (w 0x374025884f0346 0x20403b8cba864f 0x4040ce813511e6 0x68c6e988630cea))))))))) (q (q (q (q (q (q (q (q (w 0x12c42783270096 0x12c0d188511222 0x12142264327858e 0x16545b58467113e) (w 0xf6c2b8811d01ce 0x7f62b881fc8697 0xe141dec7130799 0xb7415d81b3129a)) (q (w 0x20c433a835f05c2 0x207440f893b03fa 0xc9c02580dd0696 0xb1c4ff857111d6) (w 0x268444641fd897a 0x1e43ee42bb861a 0x223451080f90872 0x14a415d83e919f2))) (q (q (w 0x100426b869109f2 0x7f42708dd313fe 0xc9c4a382c7097a 0xd941c581fe8577) (w 0xc9c15d886710f2 0x135c34884f90a52 0xfa46e989ff0802 0xb1c25e81fd09c2)) (q (w 0x7fe0e9823283fb 0x52215dc1d31b99 0x1ba419486470b66 0xf642c841498d4a) (w 0x12f427f86e9091a 0xf6424687b10292 0x153427084ff0dd2 0x1a9447489010aaa)))) (q (q (q (w 0xf521afc2c7097a 0xb1a1c1cd2f0706 0x259c19345918ae2 0x674433472f83fa) (w 0x12c4888b5a9277 0x1cbc19381fd1276 0x242e4858630928f 0x24441b287130705)) (q (w 0x7f449d88670096 0x3741af8879064e 0x7f63978591128e 0x28742a88b4b10c5) (w 0x16440d1804b0022 0x384073872a864f 0xe0e5db832686bf 0x3832397c3d91435))) (q (q (w 0x23e2488c1d31b16 0x3345ad81830e96 0x12f427f804d07b6 0xc4c08d859111d6) (w 0x12143a8474b864e 0x13845ad81830b2a 0x13fc026874b1202 0x46c2c888eb097a)) (q (w 0xc4e08083270626 0x1384193c0dd0705 0x1dcc7154383897a 0x26ec4df474b804a) (w 0x13fc20082b9197e 0x1a4427c8529097a 0x1d2c6e3477389ae 0x240429487730226))))) (q (q (q (q (w 0xc4c1c183e9064e 0xf6c34884f909ae 0x23ac25e84ff009a 0xc4e16381fd0b22) (w 0x21c45ac899114e1 0x21a408d898d12ea 0x134200804b109e 0x23ac27080cd09fe)) (q (w 0x164425e82c709b6 0xd2c40e43278626 0x13fc18984e1064e 0xb1c2c888eb097a) (w 0x213c26c8798864f 0x1d4448043838096 0x25d443884030706 0x134200811b131a))) (q (q (w 0x213c25e84ff11d6 0x164419383130096 0x188c0c485b6864f 0x20741c1c4bd09fe) (w 0x7f42c888eb064e 0x2cd20fec31310d2 0x29441194313832e 0x2e841d643279b16)) (q (w 0x8fc01681ae8b6f 0x188e1a186c505a6 0xe6c6c5884904a5 0x196c326866305ee) (w 0x9de1cd827684a7 0x38c0758a4714f5 0xdda3a5c4e109b6 0x1d6c3c781490c46)))) (q (q (q (w 0x153453d877f0f62 0x9943528c6f09b2 0x13451f848d0e96 0x52625e82df09fe) (w 0x1ab407180eb0f91 0x5244e684df1b4e 0x13fc51f804d04ca 0x1a9447482df11d6)) (q (w 0x7f4163804b097a 0x3a46a341498b22 0xb7c47584e109fe 0x188e2c881fd097a) (w 0x34542f486710b69 0x2cd40c185948e97 0x2af457b86ee8ee7 0x1e641a0871e8f33))) (q (q (w 0x100c23583d90f62 0xe9c2ca4799809a 0x1ba4377863f059e 0x1e647088485091a) (w 0x13641ec8be10a92 0x13408d87c988d6 0x24061ca898091f3 0x24ee4bd8bff1a32)) (q (w 0x2ddc07f80f308ba 0x60c25684b316b6 0xfa43988595086e 0x251e183808b0802) (w 0xe44a6c0f30fd1 0x16540c18b5b166a 0x84468c8437094a 0x251c04583070552)))))) (q (q (q (q (q (w 0x13fc47c840107d2 0x7f416384bd11d6 0x23e631181490b22 0x165437783a70e3d) (w 0x1e647088485091a 0xf645f085490706 0x12f427f804d08d6 0xaa41de438391d6)) (q (w 0xc041c589a31326 0x233c2428772877b 0x200a38fce11110a 0x2fc45b81870112) (w 0x1a4427c84d7103e 0x12f427f840107d2 0x17862f08830817f 0xacc54d8e3506ed))) (q (q (w 0x27bc0168a8b0c86 0x100c53887970bc2 0xf642a389750e3e 0x10042a480bf009a) (w 0xe0c47584bd09fe 0x13e429482c70292 0x11ac47c84d70d22 0x7f42c8862309b2)) (q (w 0x14a426c80bf0602 0xe0c26b869109f2 0x164447c81fd0c46 0x1343e440bf858e) (w 0x16443dd88ea8293 0x2fc25e84df19c2 0x38ec26f40bf83fa 0xb3c11e81ae8707)))) (q (q (q (w 0x2144498831287b3 0x154431188630292 0x13fc0d18011058e 0x7f425e859111d6) (w 0x7f41c1804b017e 0x12f427f804d0022 0x462c880bf11d6 0x232a05fcb0107a1)) (q (w 0x175c0e481db0b76 0x3c46d41498bb2 0x52415885710347 0x176c323804b10ba) (w 0x7f600885d9097a 0x5240fe86e90345 0x176c25e86470562 0x4442e85d90bae))) (q (q (w 0x362c64740118096 0x19bc1708a8906aa 0x2352025c2b90d06 0x5264708689073a) (w 0xfa421b404b8096 0x7f60088af88347 0x21ec0fe87091bbd 0x44025801110ee)) (q (w 0x2072025c0dd0ae2 0x24840c18189159a 0x379c43b42c781ba 0xd2c27f43138022) (w 0x20741a5c4bd11d6 0xb1c4aa83130707 0x444fa88770096 0x1a0c0fe8d2c858f))))) (q (q (q (q (w 0x21e2189c01110ee 0x19ac6ef87031242 0x21ec189881d0312 0x12c16389f510ee) (w 0x674566404b8022 0xc4e12080d4858f 0x25546ef439d84ca 0xe0a2c8c8790e22)) (q (w 0x219c06e8571058e 0x522163c9f510ee 0x29f4447414981ba 0x52433782e106ba) (w 0x377a0a4c0dd0572 0x21ec38583838cd6 0xb1c0a4887710ce 0x2d8a025c0110096))) (q (q (w 0x5261cd8d8b06aa 0xae417982ed0c92 0x3e408588a703b2 0x36c2163c011176e) (w 0x188e0c485e18aa2 0xd540e9814905dd 0x30dc33786830572 0xe144d14149858e)) (q (w 0x1c0c7028878858f 0x188e311881c8e17 0x188a38fc5271b51 0x4443b86831a5a) (w 0x349c43c46238292 0x4443b81fd0c46 0x1c2c6ef41fd8292 0x12f40fe887b0cd6)))) (q (q (q (w 0x440a488770096 0x12f4702859083fb 0x52443b81fd10ce 0x2a5a025c0110096) (w 0xbec43b4149836e 0x12e008804b0612 0x208a0fec60d0b91 0x83a2c8c233072e)) (q (w 0x188e14981d583aa 0x2e22385c57f10d5 0x17dc119407180e2 0x1fc03a87e88ee7) (w 0x4041aa82dc8f33 0x1f260c489208f77 0x5f2038c29d00e1 0x61c40b48238286))) (q (q (w 0x2356307886a916f 0x1c02022c0450e4d 0x764453461b8c36 0x17ac1f885a691f3) (w 0x1c2e2c3870a9263 0x212469a86111215 0x16da485c6bf06b2 0x29d464b45b786ea)) (q (w 0x100427f49478686 0x24ec45349678872 0x6dc21789b49277 0xfe42d349759606) (w 0xb45a749a1837a 0x26ee6c58bdc936b 0xa7c0db808b0421 0x20bc4b8c30712e2))))))) (q (q (q (q (q (q (w 0x4446f87171c36 0xf8a4f7c3a30096 0x25d44dd49f595ea 0x27bc3358c150612) (w 0x27be0c7897e92eb 0xf2a50ec5271bc1 0xce41504a2186a2 0xdf612f837c94f7)) (q (w 0x67425e8ad516b5 0xc6c41788df0aa2 0x444ba888b03ce 0x154402584bd19c2) (w 0x179a53ec01111be 0x287440f445f88be 0x33840f380110636 0x154453e804b097a))) (q (q (w 0x29f438a8975111a 0xe661cc8a5092eb 0xd0c50ec1f711c1 0x230e461858e94a3) (w 0x222c417897114a1 0x25c6025801111be 0xbda528c5e5192d 0x386c4b84a7d8736)) (q (w 0x4446f804b1116 0x79c18d883692e3 0x25d400882a90746 0x12cc31c431b92e2) (w 0xc6c0748e0492e3 0x4446f804b097a 0xc6c4ba83828637 0x25d60a381648637)))) (q (q (q (w 0x76c4498429041d 0x101c2018db89127 0x25fc079893a8807 0x68a49dc18f16b6) (w 0x151c2ae84db1886 0x2a6e008893a8347 0xc50dc54f1435 0x2b365e284e109be)) (q (w 0x2a6e0088a9b105d 0x6ba56ac0a5018d 0x2bd616782d10682 0x2a6a000c0011435) (w 0x286e008882f060e 0xc6c2b8870511c1 0x44c3ae4a9b8022 0x11ac452812b022a))) (q (q (w 0x3a40c484e109be 0x2d2e4758af9897a 0x2a6c5a583bd1115 0x4418d804b1436) (w 0x212469a8d7e877b 0x34d46b94a9b86b2 0x2a6e2f48a9b1032 0x198c15f81fd0465)) (q (w 0x2d2e3468d8b05ee 0xdba420c841169d 0x286c008836f95f2 0x64c1a9404b8096) (w 0xc0400b4a1b8602 0x12c50d888a95f3 0x12e18d8011077a 0xef6025870f0635))))) (q (q (q (q (w 0x283a50dc0891111 0x377a507c1d71092 0xef418d804b0cd2 0xc6e4b982ce8097) (w 0x36ec2f8858713ed 0x31ec42486d70daa 0x159441643bd8d62 0x25ce0c98c16905b)) (q (w 0x2aaa4fbcc3d0281 0x2d663418aab8cd2 0x207c18586831bc9 0xe1a5acc66916b2) (w 0x12745a843c98792 0x207a5a8c6b10df2 0x2d8e5ac87110616 0x1c4440f86690b85))) (q (q (w 0x296a2e1cb6316b2 0x61c1bd4a5b830e 0x1c463888aaa86f7 0x3a4555c4bd16fd) (w 0x267a5acc2c5121e 0x2c1c1194b638c16 0x2f4e0f08b4a9713 0x19a46ef8b590b85)) (q (w 0x2246fa45c38e1e 0x170c58a886696b3 0x149c40d45c38e22 0x2f7612481c68e23) (w 0x18da2e1c6830b85 0x1b3c0b64c178c16 0xd62d485a3006a 0xd2623c0811c45)))) (q (q (q (w 0xd633883f901fe 0x267a647c0770269 0x1e942d44c9984ce 0x16a23d2c6710b46) (w 0x1eba65bc3f9038a 0x12f426f88c3000a 0xfc46b98aae800b 0x16942d186b31602)) (q (w 0x32ee40c8b009187 0x230a65fc6711a85 0x19c458588190cb6 0x185c65a48c38bd2) (w 0x17221e4c3c91326 0xf8c6804cb58c2e 0x33e60798b5a99c3 0x38ec26f875109c1))) (q (q (w 0x151c32d89f28ea3 0x19c42f489591616 0x51435a8aa29a33 0xbdc0f08b889547) (w 0x2a642d14b898d1a 0x151c36789f29533 0x34be2fa893e9a5b 0x350e16f82b50431)) (q (w 0xfac2a483a90dd1 0x86426f863f13fe 0x12f416f8999178a 0xfae1b288c28433) (w 0x1c664cc8b830e31 0x26641f48b7f0e95 0x16c410c4b7f897a 0x44c5e2863f0dd2)))))) (q (q (q (q (q (w 0x23ac27f8bdf022a 0x3a416f8011097a 0xfae38983ea8433 0x18c4359860b16ed) (w 0x924121816f1616 0x16742d28e1f0b46 0x173c44286710bd2 0x12b4416416f83ce)) (q (w 0x17a44ac8d350c72 0x440b788511032 0x2f161f585c31116 0x2dfa5b1c40f16c5) (w 0x74c1074b7f81d2 0x351e49988490526 0x214440f808b178a 0x170c445801102de))) (q (q (w 0xfac4338b7f07d6 0x2dfe2f88db682df 0x1a141198a6d1969 0x281e1f88a06978b) (w 0x18ba60bc4ad182d 0x8cc5bb860d095a 0x17a458588190d66 0x18c42108c989033)) (q (w 0x20644f6860d0c5e 0x167451385a307e2 0x17a433a85cf110a 0x2eec2168d569033) (w 0xd5c14986310c72 0x169432d8b0b13da 0x206442881bb1592 0xfac44580110bd2)))) (q (q (q (w 0x5be0b786750b86 0x8cc53686190b91 0x194c35986b516ee 0x1341d48cd286af) (w 0x27fc47585470a9e 0xfa41b684db16d2 0x22142ce85a31c3e 0x21f425e81e70b9e)) (q (w 0x170c4458011110e 0x15c41f585e90ce2 0xea635f816f17c6 0xa4c319842117f1) (w 0x1b6c42483590c1a 0xfc41ab822b0a8e 0x16740a485a307d2 0xfac42885e90ce2))) (q (q (w 0x136c398858e86af 0x27fc2d88cd30a8e 0xfac4458011097a 0x5bc5f185710b86) (w 0x21442f486710d7e 0xfac1d48357110a 0x86440f808b1a8e 0x15c443385c31116)) (q (w 0x214435f816f17c6 0x2cda10cc3eb0752 0x37144ff86530d46 0x2f8c2b884bd06d6) (w 0x17a42d186bf02de 0x442e788850b3a 0x19d42e183eb1116 0x330c10c416f8432))))) (q (q (q (q (w 0x5be1f5816f10a2 0x2de210cc55d0dad 0x2e221abc6090c16 0x1dcc36c43599b16) (w 0x1b5c32d86b5183a 0x10b614c8aee8753 0x1b6c5cf865b1839 0x26c43545c38d1a)) (q (w 0x30c40b3816d028e 0x1cc63058d048c33 0x8ca40cc2670c61 0x12b43b34215842a) (w 0xdb43088aa894db 0x184c3174aef9092 0x20661388818966f 0x10ac5c4c2430c71))) (q (q (w 0x1692215ce1f0b4a 0x19545858e1f0492 0x1c3c2f486710ca6 0x10ae2158a4c9777) (w 0x2122555caab121d 0x196c3178b0b0c26 0x3a46dd842b095a 0x243c2f4830b1556)) (q (w 0x1c3c5dd869719ba 0x31ec424430b8ce2 0x17a433886b1127e 0x2f8e5778b0a9557) (w 0x2c2c5778db110f5 0x2074215865b0312 0x2eec34b830b129e 0x5bc387890f0a8e)))) (q (q (q (w 0x1692185c5e90ce2 0x196c6218e1f1712 0x19c436c86d50aba 0x90c2d2494f8bd2) (w 0x2cdc4354b899c3e 0x34542b2855d1886 0xdb44248e1f0cb6 0xc2c2f48671129e)) (q (w 0x1acc2ae86da929f 0x8cc6c58336966f 0xa6415281570cc6 0x21c06380c31712) (w 0x62c4178813014a 0x164c283886b0306 0x310c2a386cd0aca 0x141e33885e9166e))) (q (q (w 0x141c36d865b1531 0xbc2283c5e90ce2 0x1b361d1811b063e 0x252431981471885) (w 0x2a66133826f04e2 0x362c366882f05ee 0x212470f86550cc6 0x19c425e850706da)) (q (w 0x1c1447085710bd2 0x1dc02d450782de 0x50c0bf83e105d6 0x23b424c84a1093a) (w 0xd430c8da51aea 0x63c70f85a30b4a 0x19c42f48b371886 0x16e1338632806b)))))))) (q (q (q (q (q (q (w 0xbdc58382330c26 0x1640d146199b16 0x20bc25e81e500ee 0x1b3662a88e08347) (w 0x17a46ba8dc50b4d 0x68c17b83710d9a 0x15944358619044e 0x196c331859d0db6)) (q (w 0x2cdc62180350caa 0x15c42f48671097a 0x141c074882f01ba 0xd643b870511c2) (w 0x362c32a8a9904a5 0x1b441b688491c3e 0x3a4417818f006a 0x17a4338850701ba))) (q (q (w 0xd6185894f10ee 0x1bb4374837315ed 0x1ad460e82328347 0x362c0bf42538cb6) (w 0x141e25780c28617 0x186632d86a313ed 0x1fe2366c1131081 0x129c2ca46d19b16)) (q (w 0x1a40c2812a9083 0x1dce35a8772830b 0x1b6c2fb8d8b0429 0x137c00084e0842b) (w 0x17d441d4001959a 0x253e0d582cc9077 0x1a5a4fbc57f171d 0x18c0944a998d06)))) (q (q (q (w 0xdb42fb81a4959b 0x2eee159895c834b 0x212436b87730db1 0x29f60f08a7c8ee7) (w 0x1b262fb86c9152d 0x1202006c6170019 0xfc42b284b5012a 0x3fc54746178bea)) (q (w 0xfe44e08136951f 0xe9c2c949c18102 0x29f63468a7c952f 0xcdc06c854309a9) (w 0x211219bc2bf1426 0x40c55c44d58cd2 0x211628c8ad68a87 0x2ffa4bdc30712f5))) (q (q (w 0xc7438f4ab9860e 0x2b5e33c8cb68e3f 0x20ea5fcc68d1839 0xf745a6483b8ce2) (w 0x2d363448be487bb 0x26a25f2c68b18c1 0xf6c4a949a98d1e 0x1d761ed875c92a7)) (q (w 0xd4a2c8c3550b21 0x1c1457743538602 0x2ffe338877295df 0x100a60ec3db1c21) (w 0x1c14555440387b6 0x26fe32f89be9557 0x2be2607c393181d 0x1c144854af98e0e))))) (q (q (q (q (w 0xef638283bc9217 0x10aa618c30719f1 0x19c410a442b8cd6 0x29665ef8a58842b) (w 0x1c23aec0470eb9 0x3cc12740718322 0x303e3868c0e849f 0x852485c36b1215)) (q (w 0x19fc66e42159092 0xfa4200843298c3 0x2c5658a80349933 0x32d62f48d451615) (w 0x18da65bc3f1155d 0x8ca661c4ad0c26 0x85432d86b50292 0x34166938b1499f3))) (q (q (w 0x33e26a3c411086d 0x34141b74d57844e 0xdbe682882f02de 0x35ce329865f05ed) (w 0xdbe682836f10ed 0xd41838d051275 0x196c36d436f86de 0x1b6a6d2c5471277)) (q (w 0x16d62a383e90b6a 0x12f426e8c9913fd 0x35cc138805a89bb 0x1ad45138d8b0466) (w 0x13742a386db0cb6 0x34141b58b371886 0x14a42f4836f0cea 0x341447084d709f2)))) (q (q (q (w 0x1374550836e89bb 0x362c58c832689bb 0x169416d8c329633 0x19542f48b0b196a) (w 0x307c33a870b16fa 0x137438286b112d6 0x5ea26ecd0506de 0x6b4168496b828e)) (q (w 0x2cd61818b34983f 0xdfa619c051086d 0xebc13e82830d5a 0x20ba64cc18913d6) (w 0x15c446984dd0696 0x32d45508034996b 0x10da58acb1511c2 0x348265ac12900ba))) (q (q (w 0x20e401a4d0588ca 0xe8430d4035962a 0x1ec09b461b8b0e 0x141e0528506962b) (w 0x34fa5acc4b916b1 0xbec01a4d3f8e1e 0x137406e8b1106de 0x2aba01ac36f006a)) (q (w 0x1cc450382d5166e 0x17a42ce8ccf0b46 0x21942e788d10d1a 0xe8c18f86750022) (w 0xdbe01a869102de 0x7042d187b50b85 0x2ea425e85e90b3a 0x137a26ec67506d6)))))) (q (q (q (q (q (w 0x16d625e89990b6a 0x170e40d85cf1051 0x16d42b88bdf0696 0x441b584dd0bd2) (w 0xe8c18f80350cea 0x137601a869102de 0x37416b85e90b69 0x19d441c836f09ba)) (q (w 0x1a440b783a3063e 0x2f7c1a542d7806a 0x173c468436f8ae2 0xe9c53a44dd90ca) (w 0x165437486ef18b2 0x27fc0268485091a 0x1ed625e85710a02 0x142a785491839))) (q (q (w 0x1625e8501009a 0x12f42b889ff0f6a 0x281c59b8b7894eb 0x167470f82490e62) (w 0x2abe33885e9199e 0x27fc669848d14b1 0x1a8c0b784bd0ae2 0x63c0b64a598db6)) (q (w 0x266406e84db0a8e 0xbf470f82490496 0xfa466782d7097a 0x17a4338859d0b46) (w 0x1acc3988b789623 0x1c145f14da98ca6 0x232c53a4be38d62 0x5bc08d80ef10e2)))) (q (q (q (w 0x18fc62c800094eb 0x1342d882730dd2 0x15c44ff87b511d6 0x21744c68011097a) (w 0x2f8c26e8a750b9e 0x46c077816f05fa 0xd40088b1105ae 0xb5e3388d2c8003)) (q (w 0x19c45c488a3155d 0x326a451c59d0bd2 0xfa451389ed04a6 0x1a342f486710b46) (w 0x228a53ac59d17f2 0x326a451caaf0e0a 0x387c45182490ca6 0x168c1f48ccf097a))) (q (q (w 0x228e2f486710b3a 0x206468a865303f9 0x346426d89ed0a8e 0x19c42ce85a307d2) (w 0x281c6d448198bd2 0x2064382836b1936 0x16742d183e91146 0x20662f48671097a)) (q (w 0x163c066804d1a09 0x14cc2b4850109fe 0x137c26d802b07d2 0x206426e8d950a8e) (w 0x206601a8011097a 0x16bc11a824914b1 0xfa426d8547199e 0x17a4338859d0b46))))) (q (q (q (q (w 0x84a451c819097a 0x14040268c1d06d6 0x27fc5b4854f17be 0x136c2a385af0ae2) (w 0x20642d183e9097a 0x19c42ce88a31c3e 0x1443842138bd2 0xf6c008848d0b62)) (q (w 0x195433182f0800b 0xfa41248c9a9147 0x228c2d185a51c3e 0xdc42f48671137e) (w 0x27fc00080050dde 0x2064109857117be 0x16d2002c035097a 0x195440880dd05b6))) (q (q (w 0x19c40008ac90b46 0x326a109c0050bd2 0x84c52cc3e906d6 0x20642b88001137e) (w 0x2692002c005097a 0x84e382859b16fe 0x1bba40cc1db1695 0x198c2fe82f706e2)) (q (w 0x27fc20085cb133e 0x2062557c5710d1a 0x2066002859d0292 0x3654419891119f1) (w 0x266426d80e90a8e 0x12f40a485a307d2 0x244600285e90ce2 0x49419c80430d99)))) (q (q (q (w 0x3a40c485b50256 0x5bc16f8671097a 0x1b3618388a28b6b 0x3712555caab1065) (w 0x362c1cd8b031092 0x196c2da8aab0d9a 0x17a425e89110caa 0x242c49f46cd800a)) (q (w 0x19c4366887b0e0a 0x1d42366c0050bd2 0x1ed45ef8501009a 0x12f42b885b513fe) (w 0x16c427f45b582de 0x1b342f485b48ea3 0x44c23387188b6b 0x27fc026818906de))) (q (q (w 0x1c6625e85710a02 0x25ec0c78c310fed 0x1bbc1b88719103a 0x21a425e89ff0b62) (w 0x5bc36685710022 0xd440c88711342 0xd600285e90b6a 0x153c095875d13fd)) (w 0x266409285930226 0x5be2b884bd0312 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139512421825306709),(2,139099495915605),(4,572007736049934361),(5,14563614787),(6,17114652847),(7,17114218662),(8,66527433515093),(10,119860593524869),(11,9445881489759759958185),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(26,139100301221973),(27,69827377856572),(29,896324638145159302),(34,14942159958721828036612),(36,119989023840511190087385094),(37,761166618121920597),(45,1071986467646333095),(53,140203236540614),(56,95119098388615),(79,1216014784571498502),(86,391835709247488007),(87,382843355748802585),(91,69826370871355),(92,15973802199),(95,9445602264933595562144),(96,6494042131851214160008),(103,155035032051733),(104,229701174859841555),(106,32038895677780574549164076),(118,15503581329),(119,548888),(123,14295441555),(131,120960574496901),(145,1135026966690889852),(147,1035947774888738918),(159,35738154827801),(160,136905171460322),(164,139103388934313),(181,1004423675800354956),(183,4685864854623413805076),(185,67405289081771745413832844),(194,292756517445337105),(208,27381252195),(209,2576168108166656024956687278940204),(210,140204713124013),(211,15503909033),(215,1315075283132653572),(216,1315079681447600132),(231,1324083581899038726),(232,1324114368627269638),(234,6789194548878142144647),(235,1108012515215138985),(238,1040455773166313607),(251,69827377668156),(254,1108012517094187174),(255,102266125492391),(259,7121289988698641997972),(265,140204712976553),(266,139104999932078),(268,9445872513900344991932),(269,572004986868326432),(270,174830805057599),(272,14966988832),(274,1806001728584532012),(277,50583374045252),(279,468412297619251205),(280,106115020226720),(281,12483674284),(291,990895282853150867),(295,999920074293977235),(297,1139548710944694444),(304,1098981675319500948),(305,1139532763663155307),(313,69826371084375),(315,131406539120800),(322,144297005627654915935194551739055584886788),(330,106115355779217),(336,7121289990348714803263),(347,1769946542883889170),(349,12349464745),(355,869295894897721513),(356,200118431686700),(363,9482765988852079960146),(366,846777897163456660),(367,5704802357),(371,135252682408117),(374,12752191654),(378,382835107532316694),(389,122057334718606),(390,106115020169364),(392,69825163092048),(393,32947139582506186584784942),(394,1121531561642467481),(397,633901773896676292338353848340),(402,17114652887),(403,122057469034656),(406,9298023808193998979227),(409,9076897086833086128283),(411,5071206585475893846513996392792251),(420,88255421988844984502124548),(421,38387305905894302154956821),(423,106115557138606),(424,12953559214),(425,1153060605781156000),(426,12685058222),(427,1076487319165960318),(428,1126026913053556908),(429,140202632290485),(431,15089819494548301324294),(439,572004987136319509),(445,22541666254865),(446,38085074315869460290175015),(447,37480611392548597437677612),(449,17181909161),(450,12953575596),(451,140200686117036),(459,140204578291884),(460,140202632241312),(462,274855635860936928313903366196),(468,77380587615857228469993660),(478,9408979023553902084120),(479,968375086297120921),(482,16711868600),(484,1148557008704118973),(491,80273342496835),(492,88253540411941717050294276),(494,32039670540121858879045636),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(501,2072769),(502,178125984538628),(513,262474421489161483201370275844),(514,2576175538225075431371720677081132),(516,1468220762757849094),(517,1468229558850871302),(527,1035945575865442438),(530,7969961814928219381895),(533,77380439996858745975373992),(534,936844940499099784),(543,122106193749526506361020460),(548,140204712902849),(550,15053020595190753755202),(552,112709740839044),(554,3910998008641085620268),(555,113809252466820),(557,35738288988177),(558,120406322233476),(559,4021867631414518071340),(560,12953395335),(563,6308864032),(568,210472778815035258179799793668),(574,113260906021007),(611,14499546213186808733714),(618,1148557009912176828),(622,9371981909726180876393),(631,990910679573102740),(635,9445881522748330311893),(637,828759099801927813),(643,932333093527847048),(644,1148538315999994054),(645,122060287959238),(648,122060287959247),(664,98967322140813),(665,140204712902852),(666,4612109407376003186714),(673,84122639843412),(699,10805051408),(700,311992929939422362203222278210),(712,140199880671404),(717,140204712976574),(723,15839297700),(725,13429792686196140769324),(726,131401304367238),(731,572024227247915055),(737,8486258962214796730392),(742,130857387614374),(745,16980304085),(750,14094074003),(751,972894630453903513),(752,572025877991956512),(753,68727664713788),(755,200118431744044),(765,7674606730971398152334),(770,1648378493358686254),(771,14765711573),(779,16980222097),(780,1130540411170840670),(781,1148555360443424943),(782,1144045712428351662),(785,828758550046113927),(794,9445881513400602067119),(841,68723436593188),(844,69827176489039),(847,1108007568553951385),(848,1148553160883421371),(854,69825297096763),(855,140204713132220),(862,1144052860663316666),(864,4612176961917619044372),(868,1153060607996166317),(872,15503655084),(876,1153060608667254972),(878,382838957232504857),(888,1157563659545428159),(890,990910129817165977),(891,1153061709118496990),(894,1153061705292783769),(895,1144045712428294318),(901,1148554259388268664),(904,1121515615501484056),(909,1751936540138848260),(910,1769950938648330244),(911,136900540367001),(912,7674638263316085088398),(913,562997787881807897),(914,1751958533056086060),(915,1823994134176776196),(916,3318039),(917,1842008532686258180),(918,945855437886095507),(919,3911115110478942609412),(920,135255434215631),(921,3252489),(922,3318025),(923,1108012517094375559),(924,3350797),(925,3350799),(926,2619671858843062804484),(927,3252501),(928,25389877416323669033009156),(929,14905446628856040955950),(930,3350805),(931,562996686692458516),(932,140754603188319),(933,140754468700356),(934,17114833118),(935,139104663568468),(936,4095650118955552137298),(937,3318043),(938,3318049),(940,3219749),(941,3252517),(942,342312608973602825),(944,3350821),(945,161083554308100),(946,563000534983155748),(947,981897982156111924),(948,3285287),(949,3350823),(950,1769972931565568044),(951,1787960941393371154),(952,1783483730447679532),(953,1153060609204125870),(954,1819512527466643500),(955,1842030525603495980),(956,32038895664264827462058000),(958,14352044320389790793794),(959,14499618272979467206722),(960,12876304794493026664514),(961,17114652870),(963,828761299429081140),(964,127008022667411),(965,4058752127206894723113),(966,16980222145),(971,3350847),(972,9297920205609078169724),(973,77078245480477032680243360),(974,3219781),(975,3252549),(976,17114652838),(977,3318085),(978,9335070422577039343748),(979,140202632290473),(981,3252551),(982,3318087),(984,14942340130748496445506),(985,990910129817288885),(987,1153061709319823535),(988,1153061709118423233),(989,828761848916770969),(990,32039854998555396720312336),(993,3318097),(994,3219821),(995,1144045712428376238),(996,563001636172603417),(997,3318109),(998,9445877009802451091630),(999,136901815607460),(1000,140203236540585),(1001,80273342496875),(1002,756685010740740136),(1003,954843394345042004),(1006,864771401797632064),(1010,274854729019115366590001463342),(1012,1134987379439861884),(1015,1143994578694602878),(1016,963850593599782998),(1017,1035908187637710950),(1018,684627416702812184),(1019,810728206269186100),(1020,127006345199788),(1022,12349513901),(1026,981901280825409620),(1027,752161617823416390),(1032,1108019661101244564),(1040,7231686686777123766325),(1041,999903581619511438),(1046,1139532215585603648),(1050,139104932823224),(1051,140750441873584),(1052,17114833077),(1053,140754468946125),(1054,2150098844208105591415719610859524),(1055,14430150863),(1056,51682348367889),(1057,972895730301075622),(1058,122060220833945),(1059,140750441848992),(1060,16980091054),(1061,140203236368577),(1062,140202162692231),(1066,2150098844208105591415721020260358),(1071,572025878461669447),(1077,1117012568181407864),(1082,572025877991931983),(1087,127008761233574),(1092,569517103277352646072343863432),(1097,8523413694878959665321),(1099,77380587633871627382128813),(1101,140200082030764),(1103,15089828501747556081668),(1104,7859069664260307075112),(1105,15235268792),(1107,1116972980930379896),(1109,950360687787524228),(1111,140203236155558),(1115,1143993478645293081),(1121,140754468479164),(1126,68726724976693),(1130,9408956501705730130040),(1132,17114833127),(1134,68725584339004),(1138,56630687973455),(1139,1139548160517644476),(1140,69827377741886),(1141,51682885672982),(1142,779213455983067284),(1143,68725181653069),(1144,69825297276990),(1145,1098984424098644121),(1146,1148536666665402575),(1147,14966030368),(1148,9150346260715983110264),(1149,130857387319462),(1150,51682885394454),(1151,563000534983155732),(1152,12819243173),(1153,1148539965267435730),(1154,9002984002601855647877),(1155,118211795656837),(1156,1148557009576755388),(1158,130306355986516),(1159,1139547609687818408),(1161,977380083239649332),(1162,74357940935341591244529842),(1163,977386680309416000),(1164,119307280253012),(1165,119305065365528),(1166,977380085454241844),(1167,9408979022452780179644),(1168,68725785665568),(1169,140200686010521),(1170,140754200355032),(1171,139104932790487),(1172,968365188880334983),(1173,17114267814),(1174,17114267826),(1175,139104597328068),(1176,1679524),(1177,101709120864280),(1178,864792295471300672),(1179,127008090284242),(1180,572017632124526614),(1181,9335151509363719110844),(1182,139102651064525),(1184,17114267829),(1185,122060287959175),(1186,118759605084296),(1187,563009331411722260),(1188,104463940657294),(1189,1112492474403037332),(1190,9297848145815211638908),(1191,270245118056177705),(1192,990910679573176468),(1193,3763487110841554223108),(1194,136905640345652),(1195,1121515065813467188),(1196,140754468700348),(1197,139104663273524),(1198,262470492037476332793191841836),(1199,1153027620096901280),(1200,140203773083820),(1201,1148555359436914878),(1202,9002970478057333629075),(1203,7969876220142590550098),(1204,118210855846020),(1205,122060489080992),(1206,135252279705663),(1207,134155586609316),(1208,140753327726768),(1209,1153027620096901289),(1210,990912325283381388),(1211,77078356160953568625934520),(1212,17114800312),(1213,104464947290247),(1214,1116968032187777040),(1215,828755250907390085),(1216,105015844151461),(1217,140202229817554),(1218,118757524668552),(1219,84122639433780),(1220,1139529467276443796),(1221,74357940935342691024781490),(1222,101715093651496),(1223,127008023134361),(1224,1841985443277717510),(1225,139101174472878),(1226,101715094102056),(1227,140754468577468),(1228,47834460618772),(1229,118761685926023),(1230,69824827490336),(1231,130857387475110),(1232,15839076485),(1233,104465954103465),(1234,17114325164),(1235,8523571262),(1236,999917878961963174),(1237,140200484683942),(1238,1153027620231151792),(1239,46733808001044),(1240,16711663797),(1241,1126021967399051411),(1242,3136216737647807332357),(1243,1153060606787821737),(1244,1153027619828400288),(1245,16711516329),(1246,869295894495019144),(1247,138001058357342),(1248,9003029040244041392261),(1249,118761551667348),(1250,118761551708308),(1251,972865490711117969),(1252,139102651064468),(1253,7969876195949173481492),(1254,69827377725500),(1255,134155586904269),(1256,136901613223960),(1257,130855642464337),(1258,16711876792),(1259,972878685320454277),(1260,1144036915261587611),(1261,9371909869178868465806),(1262,15168348324),(1263,74357940935341590908985522),(1264,45633759518740),(1265,382851601616109593),(1266,21103746043025664075431042373938323519),(1267,15503769775),(1268,68724644380689),(1269,35738289045529),(1270,139100905971886),(1271,101166412406917),(1272,2150190453584585897409895756611588),(1273,9003074081733309276242),(1274,9076694401757962453124),(1275,9408843893572164190248),(1276,968388282382753937),(1277,140199880695953),(1278,130300517498940),(1279,69824827506758),(1280,9003029029246576050236),(1281,1126021967399051474),(1282,16980336855),(1283,139104597328077),(1284,134155586609321),(1285,139101174464657),(1286,15089914069593136472110),(1287,633901773749102415626188144809),(1288,1148553160883183793),(1289,9224471042172615540923),(1290,135252883734706),(1291,9445804942310728138925),(1292,7674624745369370738828),(1293,569517103277352646072947966097),(1294,9372062950879570599996),(1295,76472749255711231345950772),(1296,7121298997547969659040),(1297,69827377856604),(1298,122601385640006),(1299,139103388999853),(1300,127005942497449),(1301,15503728821),(1302,140750441873568),(1303,140753461969069),(1304,140754200477880),(1305,140754200223957),(1306,35738289143833),(1307,562985691710398489),(1308,1153058410315284693),(1309,9150242661430939549736),(1310,562985691106377760),(1311,69827377872990),(1312,8043699247229109936261),(1313,140204444541154),(1314,67626139820052),(1315,1787965337157812228),(1316,1148553159809441964),(1317,414377898519330836),(1318,136905037201604),(1319,1153027620231151761),(1320,1067421839351357493),(1321,15839297573),(1322,103912238432348),(1323,69824827531334),(1324,9335178509517918478418),(1325,22541666271249),(1326,1144051206965936180),(1327,563017029805252677),(1328,1062957276078612647),(1329,32947139699609123953328172),(1330,17114652841),(1331,81919790981188),(1332,1098981675520925860),(1333,9408965512754617868478),(1334,981899631423553588),(1335,105011884277870),(1336,15053020596840490975298),(1337,414377898519330841),(1338,1139537711465144402),(1339,475423382946137693177195593753),(1340,563009333223923732),(1341,7121271971551084273725),(1342,15503605935),(1343,68725651431484),(1344,563000536661000252),(1345,141303955308668),(1346,140202498285778),(1347,382843355278901268),(1348,9002839869819446468756),(1349,382835108740366361),(1350,8707709976289488437393),(1351,8117414157133347430533),(1352,17181909173),(1353,9335178535359059820717),(1354,136905707995317),(1355,423388946870296637),(1356,140754200461528),(1357,140754468593833),(1358,869298094524989600),(1359,1148553160883396798),(1360,16980025497),(1361,139100973138107),(1362,1121513967375269952),(1363,1107991623554711724),(1364,1153061709319880876),(1366,120960776315013),(1367,1040422781911228498),(1368,16711852216),(1369,3837386660635610390535),(1370,124259109470341),(1371,869299194305118384),(1372,92919739654279),(1373,14430150804),(1374,14905541226988472623148),(1375,238708374114467845),(1376,1098999269854716114),(1377,999903580881313934),(1378,1144031964371345448),(1379,9224480056518695886995),(1380,16980148388),(1381,1745043),(1382,184665178586136583),(1383,990912327162527892),(1384,136903694426260),(1385,999887088206897294),(1386,7674777876553801015432),(1387,15168086149),(1388,292766963879641105),(1389,68725181644832),(1390,16711876761),(1391,16711868569),(1392,50582904119313),(1393,101167217918085),(1394,1153051260938985617),(1395,136905708208309),(1396,972891881875906693),(1397,972891881876004997),(1398,140753461944496),(1399,17114833085),(1400,1108004270018969747),(1401,118761685827731),(1402,88253983147315782721110020),(1403,314470321470415540720478142508),(1404,1148557006153941161),(1405,1153060606787821713),(1406,1012661249297580966309670305796),(1407,123314344738325600836091970),(1408,12953534641),(1409,13154754729),(1410,127005942497455),(1411,1126004373065261234),(1412,1108012517093662791),(1413,140754468946108),(1414,1108012517093875847),(1415,9408839378975272992903),(1417,14295916708),(1418,7969714099905478402181),(1419,1130537662727880868),(1420,122057334718609),(1421,936845490254913671),(1422,1108016912322150575),(1423,135252078354585),(1424,127006345199797),(1425,1040450275138142343),(1426,12348547111),(1427,864760401983078424),(1428,8117414159882596286597),(1429,9335151509363249086587),(1430,17114243225),(1431,1071978770998018193),(1432,140203236270257),(1433,16376414413),(1434,139101174235289),(1435,1139544861982810300),(1436,1153061708849987756),(1437,9445881518900173586611),(1438,135255904018630),(1439,12953518246),(1440,69827377872958),(1441,9445881518899099844780),(1442,981902929958592644),(1443,9445872513898734125235),(1444,103908211294240),(1445,15503556774),(1446,1148555359906676908),(1447,382843355748802580),(1448,9445881522749001294014),(1449,752191854459879465),(1450,7822234720708013883476),(1451,1130538760897487046),(1452,96218610139281),(1453,828755250907390100),(1454,968371786755506323),(1455,14429888659),(1456,3173137230899041058820),(1457,15503843494),(1458,14429986997),(1459,8818579613909079687364),(1460,6107603012),(1461,69825095966752),(1462,140204712845502),(1463,1148557008100319422),(1464,140754602934444),(1465,9408979023550479843517),(1466,1117015317564457080),(1467,981897982156210240),(1468,1144034165945630846),(1469,936845490254913669),(1470,9445881521099733975212),(1472,1148524020469465248),(1473,310765968152494085),(1474,869298094323663008),(1475,77380587633871626241040558),(1476,9003074081739215610024),(1477,135252883783861),(1478,16912310332),(1479,981897982156013608),(1480,37782916774043436552929324),(1481,8389484636),(1482,47833453633555),(1483,120960709206197),(1484,118761685901510),(1485,68725651243067),(1486,9150521906049252991096),(1487,9335151509363248971948),(1488,69827176046639),(1489,815235105438089240),(1490,69825296998447),(1491,122060287959187),(1492,1098981675319459988),(1493,1153061705292939440),(1494,743151115872550920),(1495,1098984424568430740),(1496,135254830145749),(1497,1148557009711120606),(1498,140754603188446),(1499,12148088980),(1500,170161456337575601869779096912309474443270),(1501,2150158270771006118239079124811820),(1502,140754602934447),(1503,68725651152941),(1504,68725651284027),(1505,9408965511654300860594),(1506,9408879933363091505321),(1507,1004420927289540672),(1508,7121289990348714901657),(1509,84023517487858735846146057),(1510,382828510462550021),(1511,1135029716073300092),(1512,468400752277233669),(1513,15503581356),(1514,184724061036560),(1515,9445881489759759958192),(1516,168797668150216573936684183442075429158916),(1517,140754602811568),(1518,851279296895164548),(1519,8523702366),(1520,69825297129531),(1521,2089213),(1522,1040453574143295654),(1523,8191282214715092369552),(1524,140203236540631),(1525,9003002018100078477460),(1526,69827176292384),(1527,572025876515348512),(1528,108312969494662),(1529,414377896640176147),(1530,423386199231766547),(1531,15503909077),(1532,15503999151),(1533,9408708776786176376977),(1534,9003002017000365523125),(1535,140754468700334),(1536,1135008823070654488),(1537,1144020420103487504),(1538,16912310364),(1539,959376134184804486),(1540,932341890627543180),(1541,127008023109777),(1542,7121289985950198472840),(1543,140204243140801),(1544,1837529677708247086),(1545,1139515171947372722),(1546,136905573990569),(1547,140752992198832),(1548,14905446628855839596585),(1549,571992890025566240),(1550,32040297760945562395926534),(1551,238718270792957957),(1552,981902380337037398),(1553,4649056922773817245740),(1554,9408947493957323702462),(1555,122060287959250),(1556,73752592523266994566897812),(1557,752191854459822088),(1558,21103644601263457654040081686669410348),(1559,50583642480708),(1561,936857587298918535),(1562,9150557956290641444984),(1563,12617949353),(1564,14295769269),(1565,7084112741335347060789),(1566,131400163344478),(1567,7231862348606625349765),(1568,1040450275608494216),(1569,136354073288824),(1570,113809185407112),(1571,101165808427141),(1572,563009333223759925),(1573,563017029335531597),(1574,14942434715137905098818),(1575,14610393321811133169730),(1576,1108010317802823878),(1577,1004420928631717972),(1578,131400163115070),(1579,1004420928095387712),(1580,382835106928304134),(1581,14831829024),(1582,50582702522385),(1583,67623992074276),(1584,139104932913336),(1585,1315079681783144452),(1586,972891882479747205),(1587,118761014304901),(1588,562985690770808864),(1589,1108004270019068111),(1590,108862792409223),(1591,563017029469773901),(1592,118761216065669),(1593,73752444949314404689027219),(1594,103912238317660),(1595,9445881521099733713071),(1596,936844940499099788),(1597,1153061709118619823),(1598,140204444647640),(1599,887308094182588581),(1600,722988416932649641539545645060),(1601,1468220762757849127),(1602,490934145456111620),(1603,32946623168259260972310589),(1604,792726454291169289),(1605,468430992672694351),(1606,292766964148019217),(1607,828750302635262087),(1608,130304812490844),(1609,42374132388109497791028127430919815206),(1610,981897982155816976),(1611,563017030878896181),(1612,2576173060833507418591070551089177),(1614,8191282198221545406598),(1615,1035950524204638342),(1616,6198795139782940852264),(1617,127008090284179),(1618,2398315448403260342293),(1619,17614096554156082120668584884350394414),(1620,756689958543065128),(1621,382845004546236437),(1622,13154680941),(1623,140751448678576),(1624,1148557009912447198),(1625,131404995559591),(1626,7674737355143680040982),(1627,119860593467557),(1628,950343643813716100),(1629,1153060605781311665),(1630,50780529785106249844572200),(1631,16980394148),(1632,7969889740290744451206),(1633,140751381332143),(1634,7674638263316085088392),(1635,16577495204),(1636,9003002020299101733012),(1637,846777897163530388),(1638,134155586674861),(1639,134156258173092),(1640,1148554810687914168),(1641,626471413061253009550160543838),(1642,136905037242564),(1643,563017029805154349),(1644,815243901531111464),(1645,136903963353236),(1646,139104933036216),(1647,140204712829121),(1648,1040424432454123652),(1649,382838957635182617),(1650,1121531563521794232),(1651,1148557009912316094),(1652,1035925232349929606),(1653,68725584355360),(1654,563000535318634528),(1655,9445872513900345000109),(1656,9224480056519031406770),(1657,1126036811544150194),(1658,1022438075987951764),(1659,8389304387),(1660,139102986289321),(1661,35735805804564),(1662,1153061707239112879),(1663,140753326710833),(1664,15503769769),(1665,139104060408001),(1667,140203236540623),(1668,6198795139782940868648),(1669,8523538499),(1670,959354691829006472),(1671,130857387704535),(1672,1010191111911886876312072634400),(1673,1841997539046645766),(1674,140754468946140),(1675,572025878327337013),(1677,950367285595668612),(1678,1153060608667254977),(1679,140754468700353),(1680,342311506039324676),(1681,118760410325128),(1682,140754602811582),(1683,16980582569),(1684,140200685936800),(1685,15839436964),(1687,9445881522748867059900),(1688,136904097587413),(1689,864790645398552640),(1690,12483698857),(1691,9002984002601856114836),(1692,68726724984891),(1693,1116976830227726456),(1694,17114800344),(1695,1139547611298848984),(1696,68725181546556),(1697,25692699171557777468342276),(1698,9003074081739819655349),(1699,936862535100989575),(1700,1153052360450580625),(1701,14295908505),(1702,118761148940424),(1703,981897982155882520),(1704,10805297244),(1705,118761685901447),(1706,1135008822265348120),(1707,139102986281129),(1708,1153051260939149481),(1709,9003002018649833898131),(1710,9445804952206936891567),(1711,972878685320454279),(1712,134155922342052),(1713,127005942423699),(1714,1153061706366836926),(1715,118761551691974),(1716,562985691106394148),(1717,14831714336),(1718,923334691372802184),(1719,17614096561584327188230061121174118446),(1720,15973802153),(1721,16845881510),(1722,130855843766437),(1723,134156258173124),(1724,134156258173141),(1725,14965932064),(1726,1144053405720756248),(1727,1153051260871901359),(1728,1108007568822436055),(1729,9335043388883304874129),(1730,135254628827351),(1731,118761014722696),(1732,117110136324243),(1733,1564844),(1734,124257968742564),(1735,118210252128422),(1736,118210252030003),(1737,12819300533),(1738,17114833116),(1739,140204511707358),(1740,972895729361166471),(1741,972894629849727129),(1742,37480611406061045989883948),(1743,2039961),(1744,9335178535360133562461),(1745,101167217803412),(1746,9335151509363718848605),(1747,563017029805056045),(1749,828750302635262097),(1750,563000534513369133),(1751,1468229559052197894),(1752,69825163092000),(1753,50033618231328),(1754,69826371051582),(1757,1139532215585275928),(1758,1071986467445186736),(1759,69827377872983),(1760,9076667380160198467753),(1761,105561505751093),(1764,77078097870495646521802942),(1765,51682415419409),(1767,101165338624136),(1768,15503909030),(1769,68725315903508),(1770,936857587298738309),(1771,13429792702689284948012),(1772,140754468602032),(1773,4464607518428148080678),(1774,68726725247027),(1776,118759605215385),(1777,120960574963860),(1780,81917643235364),(1781,103913848479780),(1782,549493036447842323),(1783,9261364524271848161428),(1784,116011430297753),(1787,262472003526792244403747471364),(1788,14610298740171107565634),(1789,12839492372788973043793),(1792,1022421581635739802),(1793,120960574963733),(1794,68725181661204),(1795,1107989974287269927),(1796,69827377684542),(1797,13221642374),(1799,9445872498503691780160),(1801,9445881521099197178046),(1802,828755250437578897),(1804,15838257189),(1805,562996687028002841),(1806,1319612968828518444),(1807,9003074081739215569064),(1808,138546988802140),(1810,972883633122779284),(1811,554003234286264358),(1812,68726725238869),(1815,9076770979996205637767),(1817,32038674249289998237212676),(1818,468430992672546863),(1819,292763115857453076),(1822,123315119627687931564097602)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32fc564865b14b1 0xd400284bd0376 0x6c00a83e6800b 0x3467c40358032) (w 0x35c424c8dbb1066 0x17c41ac45b59a02 0x1a440946cd8daa 0x1ba45f689e48e33)) (q (w 0xad416847b591e2 0x242e55e83b09033 0x13fa488c1130249 0x1eb43d88daf0a5e) (w 0x24fe35986d28a5f 0x34fc38785e90855 0xe466d49e58b3a 0x28e452687a50d9e))) (q (q (w 0x2792367c3f513ba 0x24ba51cc0050e9e 0x22e42ce874f07ea 0x26223a7ca39000a) (w 0x31b251cc0fb099a 0x2d4252cc1e3082e 0x15c450f4aab871a 0x11245624a1f8ad2)) (q (w 0x15c47074b118ad2 0x11244194b7f8ad2 0x26e2618c5690ae2 0xf2448f49b9833e) (w 0x264c3068636923f 0x2ca2636ca0b055a 0xfd44ee87a50072 0x13ba3d2c59d0ac6)))) (q (q (q (w 0xd943d24b298072 0x33e646c88bc9937 0x157c1ab8a2f0da1 0x165c2528cf90ab2) (w 0x341600285470012 0x15c45f08c191215 0x224445a8cf90e4e 0x7a4169490b800a)) (q (w 0x1a341d44d198766 0x34b62b889be8753 0x19cc68c83390751 0x19c0898d051216) (w 0x2b409581251c6e 0x12e457d86d09a0b 0x2bee682837b1002 0x242c9874910c9))) (q (q (w 0x1ac444b84f68e93 0x34b467744f78ce6 0x1d242a384f710ca 0x2bec42b86730da2) (w 0x1a4400283a3063e 0x2dfc2c947498e9e 0x11246368816912f 0x165c2b48571094a)) (q (w 0x225e44b837b0b26 0x1b26368859d0d91 0x31b257dc691063e 0xe2c2cd88170972) (w 0xab4486863896ff 0x30f2677c6bf1012 0xf0416786370c7e 0x33bc33983a90672))))) (q (q (q (q (w 0x34b41b18b46987b 0xe2c61e87f905e2 0x2d1e2b8868d000a 0x12945a38c6d1001) (w 0xdec5bf85710b2a 0x1d2444b854715f6 0x2f4c4c948978e9e 0x164c2a383a906c6)) (q (w 0x215c42886731622 0x1d2400284f9112e 0xc7c2b186c88e93 0x62434880051102) (w 0xf4455182948d93 0xa561c5880906ca 0xd943b9829707a1 0x1464d8294912f))) (q (q (w 0x1d240c381830d92 0x2467c46c98e9e 0x151c2b180051102 0x220471b890a8e93) (w 0x4ac03380ad10da 0x2a8e00281250226 0x89c10ac65f0429 0x1a343fc82f115f7)) (q (w 0x3062588c691063e 0x27ac3938b478676 0x1e1c46d88ad075e 0xdc432f8d2d126a) (w 0x21245494935873e 0x9246674a938da2 0x197c5bfc5f70db6 0x2f4e339868d05e2)))) (q (q (q (w 0x1b445e9893516fd 0x4ac03380ad0e92 0x49455186730226 0x1d263a78691063e) (w 0x2a8e002856310ad 0x2a4a57dcafb0da1 0x24b44328bd39a5a 0x1442b867315f6)) (q (w 0x1d2455186d1044e 0x1d263a78691063e 0x1d2210dc21b0b29 0x223a3a4c6c90e26) (w 0x2c44113839f17a6 0x19cc2b1831f0da2 0x62434880051102 0x2bee15882f69547))) (q (q (w 0x1b243a487131545 0x122461646c98e9e 0xec44d386ef04fa 0x151c5bf87f906e2) (w 0x34b42c9859508ce 0x20ac07788330ae2 0x38dc00288250ce6 0x316c27b46ef903e)) (q (w 0x166c37b89a50ad2 0x1c1400288250d62 0xbca27bc81b0dde 0x4343fa81e3042a) (w 0x158c1b68acb02da 0x1b443fd82270126 0x1a3427b81830316 0xc7c40f8005104a)))))) (q (q (q (q (q (w 0x2bea10ac691103a 0x264c167838503c2 0x13de346833906c6 0xbdc2fb81e10465) (w 0x1a8c35a86ed06e2 0x1a3436b86d90cbe 0x247c41987130ddf 0x209433985930a8e)) (q (w 0x1410a84f71862 0x1e944124749903a 0x60c40e84f7000a 0x1b243a782150e92) (w 0x1b2613e8c1a842b 0x1d26048810d02d9 0x27723a7c0a502fd 0x124c06347a58b3a))) (q (q (w 0x1e9248fc0a502fe 0x9a41194aa38352 0x1b54126820884d3 0xbb432f83bb070a) (w 0xd4c0ed83011452 0x2fb41ba8ca686a7 0x18f426188f1059e 0x2abc5f084670c8a)) (q (w 0xc6c2c943bb8ae2 0x2ed400785690562 0x6241dd88bd0d62 0x224445a886d1102) (w 0x158c1d4431b800a 0x322218dc1db0636 0x6241d9812b04f6 0xea60ed82d30352)))) (q (q (q (w 0x12944db82531a29 0x15c400485950a8e 0x1a341d4887b0312 0x278455743a98426) (w 0xce41d48867111e 0x84e0ed82130636 0x22d467c81890775 0x2d2a18dc0051122)) (q (w 0xc6c2b181db1aae 0x130c3da431b83b6 0x15c42338aaf0c7a 0x21cc434887b0312) (w 0x76c2d787050636 0xafc0a48bc48637 0x6f455a43a98cc6 0xea61d4800e8777))) (q (q (w 0x84e10a831b0425 0xdc42fe88fb05ed 0x2abc31e88f10dd2 0x223a18dc68d0ae2) (w 0x84c0ed831b0752 0xd4a109c671042a 0xc0451484f70ca2 0xf2457c43538e26)) (q (w 0xd4c18d887a8753 0x85410983a903b6 0xd4e1b88b068427 0xc6a1d4c28113d5) (w 0xacc16743c983b6 0x8541e485b489ef 0x3ec3fb42138426 0x91e07d8246842b))))) (q (q (q (q (w 0xeca2dac0fb114d 0x1ed61a082d3046e 0x33d2478c08915a9 0x1dcc5fc86611852) (w 0x158c3468673141e 0x6400d83e091f7 0x1dca1fdc3ff07f6 0x109c68049b783c2)) (q (w 0x212430f86da941f 0x197433081fd0b92 0x11e0238952955f 0x47c2828939091a) (w 0x47e2b880df01ca 0x7842b1867317a5 0x8d4485448d8636 0x47c09481150da2))) (q (q (w 0x123444088570312 0x16bc00283c9063e 0x47e10980df01ca 0x158c36b865d1bc5) (w 0x84c06e867306ca 0x1afc486448d823e 0x61c14a490b800a 0x340c2a385930306)) (q (w 0x1424685711216 0x47e08f8713023e 0x2f4a14ac1151599 0x32641b882ed03c2) (w 0x158c1e4831f109e 0x21b435f88670ae2 0x47c002895b10e6 0xd942b186ee891b)))) (q (q (q (w 0x12341d18713143e 0x1408f886d12b6 0x13341f1411f8b5e 0x10f4278841707ee) (w 0xf92246c5210876 0xcc33084cd161a 0x148424684f109de 0x212436640338cfe)) (q (w 0xc6c30c81e105d2 0x47c3878c610cd2 0x864402411f8ae2 0x108439b83e48433) (w 0xcc1fb8661099a 0xce33f84ef09e2 0xecc1d783731831 0x1086577899685d3))) (q (q (w 0x1404281856f008d 0x212430f8b36808f 0x2d8c0eb899f16f2 0x262427a842307de) (w 0x19cc0ed88fb155e 0x75e2b188d90d1a 0x13d46c1842313cd 0x205c25d81911312)) (q (w 0x16bc0948a5b008e 0x11e46c85630ce6 0x2a4c32f893505e1 0x11c08a86d1044e) (w 0x394447831f0312 0x158c346867301be 0x84c06e81d710ca 0x225a023c11f11b2))))))) (q (q (q (q (q (q (w 0x11c389838b0326 0x1467c86730ac6 0x14840194047823e 0x37402386690ac6) (w 0x161c65840338426 0x135410c41d78c2a 0x19a43db81d71092 0xcc45e87030d62)) (q (w 0xce023811f000a 0x161c023c55f0ecd 0x1bdc63d8b870afe 0x1a1435887050b36) (w 0x21b44ad811f10f6 0x11a019c033000a 0x130c28040478ab2 0x360a0ebc575023f))) (q (q (w 0x18429742198322 0xecc0f684a70e86 0x164c233859506ea 0x1fec0c5845b0512) (w 0x26dc389881f0432 0x20ac07785af0ac6 0x206c55185710ce6 0x72400288250792)) (q (w 0x84c06e831b03c2 0xcc4198033103a 0x209433983bc8427 0x84c34280050066) (w 0x84e1838d628067 0x621dec0a10185 0x3042239c473092a 0xe143fc448d8eee)))) (q (q (q (w 0x13560cb8b34892b 0x333a27ac28917a1 0x794176452f8ce2 0x18563448aaa8abf) (w 0x5fa30cc64109fd 0x28c48f817713b2 0x1bbe2b18d948d9b 0xd8e1b1838716e5)) (q (w 0x345237bc64513fd 0xe4c69247038d66 0x1fe6256843a8f6f 0x52469a8d7f0465) (w 0x225e2f4865b0d6a 0x2564487865b1a89 0x20d62f48d15106a 0x1a6e34183050d35))) (q (q (w 0x269247dc30117ad 0x133465c490b945e 0x148c08384f1026e 0x24e60c78103126b) (w 0x10f24a9c2990465 0x1e4a4adc523010e 0xbf44084225844a 0x1f524cbc1091313)) (q (w 0x26de0c88b7b1636 0x4d22abc7810aad 0x19c44f478180de 0x279e0338abe93b3) (w 0x86a50fcbdf11b5 0x994302421b8ae2 0x13460e4a2f8dd2 0x256a280c4ff0a02))))) (q (q (q (q (w 0x40c277495b87ea 0x12bc5c744ef8a46 0x13f465a4a93896a 0xa6436644fd8802) (w 0x43c1b681c69547 0x196c67a88e7021a 0x158c1fa8ac90b46 0x232a555c6730bd2)) (q (w 0x3562557c8db0b36 0x33fc1d94acd8e26 0xa601481ae95f3 0x2bee07280df0e55) (w 0x223c43d810f0619 0x2c461fa8436861b 0x2afc3934b358112 0x2dce05087ee96c7))) (q (q (w 0x22225bfc449110d 0x165a5c3c19107ea 0x2c2c2a3833915f2 0x1c1435885e91b2a) (w 0x9cc2d889fe95f3 0x119c2ab4bb58986 0x541f245578b26 0x228c0fc82f6978b)) (q (w 0x1b6a5e9c6630caa 0x196c3398cf51bd6 0x168c6c58bd297af 0x19cc1fa8b031592) (w 0x2f5a555caab0bd2 0x132c5424c118352 0x244606f89109837 0x307625684b30029)))) (q (q (q (w 0x30a608a84070a09 0x5f2262c4c517e9 0xbda5fac4970936 0x43c6f14c2d83c6) (w 0x1c3c389888a9863 0x316e0ef88a6987b 0x862595c3391655 0x285c11940ed81da)) (q (w 0x1adc35c8bf90b8e 0x18245988e130cb6 0x22d250bc38d0e1a 0x30142a385510c0e) (w 0x2e5c45a4b3191ae 0x325c2a3855110e6 0x175455788d7180a 0xe7c44388c10bb6))) (q (q (w 0x232c3478a1711b6 0xf12557c8c111b6 0xe344bb4b9785fe 0x2be24bbc8db110e) (w 0x19c44bb8c618312 0x230446d868f1662 0x5400d87d292ef 0x339c5a8857b0032)) (q (w 0x1a3c41d81a5134a 0x386c46b86b10e12 0x69451988b4834b 0xc1443988870e12) (w 0x2cc446041a585fe 0x39415b86469077 0x3341af871d098e 0x88c2ed8a5b06f6)))))) (q (q (q (q (q (w 0x88e44e85d90896 0x15a42248263063d 0x79c11184ab0b2a 0x1eac3b587c1039e) (w 0x13c20487a90f5e 0x87c22385b90b76 0x20ec2ec85d70886 0x2abc46088db034a)) (q (w 0x221a0e7c82b12ee 0x173c42e830115f2 0x694469883b039e 0x25dc55788c111b6) (w 0x16145bf41a59056 0x20ac41d81a50312 0x1d320d2c8c111b6 0x325c46b81cf8b0a))) (q (q (w 0xbf41818873110e 0x201a111c5db0baa 0x175c28589a90802 0x88c28e85850bb2) (w 0x230446d8aaf034a 0x88e61d8872834b 0x176c2ea82fd0606 0x1bd42ef822284c7)) (q (w 0x151c2a888b50a32 0x98c2ed85d51c42 0x15a434f422391ae 0x287c34782f10cca) (w 0x175c2ed8a6f0dbe 0x191c65284de84c7 0x203c25d818b0512 0x5420c8c0b0a26)))) (q (q (q (w 0x3fc0b685470aca 0xc9c0f287d3012e 0x176c13780551092 0x211445a868f0bb2) (w 0x2b6204bc18f140a 0x199434f42b78316 0x5fc0a180971b1e 0x15a41b8818f02f6)) (q (w 0x21cc4438bdf0dd6 0xbf41818995060e 0x175c2ed822304c6 0x175c6ed40978d1e) (w 0x182c59e42238bb2 0xc9e20988ca84c7 0x175c2ed896d0dd5 0x2d14287435f8d1e))) (q (q (w 0x241c49e85150ab2 0x110e264868f0c0e 0x104c53a84bb0a25 0x22d40e482231196) (w 0x2174598844305ee 0x287c17d83710ad2 0x175c2ed835f0dd6 0xae436f88c10d1e)) (q (w 0x111e5cb88c08887 0x110e223844311a5 0x7242898223064d 0x1a3c1af82ed0cca) (w 0x175c2ed86eb06e2 0x88e36f8a1f0ad2 0x5fc05189931415 0x2cc4111831f0332))))) (q (q (q (q (w 0x1a4442e837b101e 0x175c2ed86eb06e2 0x1a3c5d888b501d2 0x21cc36f8a1f0ad2) (w 0x314465f42239056 0x7e446585c10802 0x17642eb81c903b6 0x13045b043278d1e)) (q (w 0xac416886470046 0x235c02183271b1e 0x62464b81250256 0x17642ea8301110e) (w 0x176c3758371113a 0x2ec445a80e90bae 0x1b7c50f85690d1e 0x110c111882b10e6))) (q (q (w 0xc9e46081a5012e 0x144c46584010b81 0xbb433281c903b6 0x1764111832706be) (w 0x176c37583710d1e 0x110c50f85690bae 0x23040d280970dbe 0xc9e1828a148447)) (q (w 0x1a721afc9e109bd 0xc9e18283270ca2 0x146c3478189110e 0x203c03e8d22888f) (w 0x1c3c46b8a3d0512 0x221c1fc866b0d2e 0xf14184830510ba 0x111e223851b0d1e)))) (q (q (q (w 0x1f4c5d3856917bd 0x111e28d8415088e 0x2f7c225c5690a15 0x88c469851b088e) (w 0x25c415844310e6 0x35d204bc8c1034a 0x89c22784b30c3a 0x6a42cc85a4834b)) (q (w 0x1862111c1ef0b76 0x3052221cc8b090e 0x1a9464b44478cd6 0x194c32c8b06898f) (w 0x170618089a28a33 0x21ba2ecc05905ed 0x143a2edc86d000a 0x1440246198d1e))) (q (q (w 0x194c5ab46f59842 0x1dae2ad8c1a8e3b 0x8609480210249 0x1ea66768bc10ee1) (w 0x3223e0c3f509f9 0xbc2403c4b9054a 0x1a3c6c58d8f03f6 0x20ee043880083f7)) (q (w 0x1663c180590f41 0x98e345840f04c5 0x1132422c347129d 0x2423388878a96) (w 0xe043528bed0ae2 0x6243bb876d0f1e 0x10c01283dc8703 0x49409584e309be)))))))) (q (q (q (q (q (q (q (w 0x227614087bc87bb 0x241e26882c101b5 0x151c2a887b30fad 0x253e00888828f67) (w 0xb1419c898705c1 0x25de15f8b0092db 0x20424cac569147d 0x169a4d4c12b01ba)) (q (w 0xb3c0d4863f14a2 0x33824f0c34305a6 0x76c1068ab900fe 0x176a03fc213060e) (w 0x17a429742139556 0x1abe35886ae8a5f 0x1a1c24d84a11b91 0x38c0244a1582fe))) (q (q (w 0x28ce26084de8093 0x126c0bc4a5181c6 0x28c2537c50b193a 0x18ec34c4a758e2a) (w 0x2ae62b084ee955f 0x2b662dd8c830b71 0x1a3c598c38b05ed 0x3840738726967b)) (q (w 0x2dfe049816296af 0x2e5e33d854717f9 0x13b25e1c2b91785 0x19ec6644bfd8a42) (w 0x306e25a8436982b 0x1fc261dc0fb0fdd 0xef2628c0f5020a 0x6241864c6d80e6)))) (q (q (q (w 0x31ee32b869c861b 0xb6c1fa866d09e6 0x320e470852105aa 0x89c121824d0f99) (w 0x19b44a5869c8f9b 0x22f4470887b021e 0x21ec6418a5d0a42 0x1a6a4a5c8bd11c2)) (q (w 0x1a6e44787150cda 0x238c52ec3430ec9 0x151c0d4869b0ac6 0xf4594469b91c2) (w 0x2b041fa8d1a9653 0x1a6c560cb290cda 0x29d234dc8e1058a 0x1a6a53ac683060a))) (q (q (w 0x2de234dc8e10a42 0x15842764b298ab6 0x1a6c0db89ba9907 0x1a6e47088bd1296) (w 0x252e55382bf0465 0x1454264899b1875 0x26ee45e8abb0072 0x2a9e2b0855b0029)) (q (w 0xeca61dc67b18e5 0x1fba639c2410476 0x21fa4b2c96503b2 0x64c54e4c898b3a) (w 0xd4264cc3010552 0xc0464c8249058e 0x19dc67a8a00858f 0x31fc2a3863f01ba))))) (q (q (q (q (w 0x9243b282cd05a6 0x2aac471887b0672 0x30c45b4c998352 0x5fc2b484930b26) (w 0x2de40a282330156 0x5b429e85470ac2 0x71c018803902c6 0x164a061c531070a)) (q (w 0x27a455f889f15fe 0x205c0348a5b030e 0x15845bc84831812 0x23b40b6853d0a8e) (w 0x238c0c988ad11b6 0x219245bc2431556 0x124c2c448ed86f6 0x5fc0bb80c50a82))) (q (q (w 0x23b440b838b0142 0x37401c80fb0fde 0x64c0618243116e 0xb1c43285311932) (w 0x205a061c8c910f6 0x2e141a780690d9a 0x7bc0f8827b00ba 0x2c8417684dd0392)) (q (w 0x30c17c81a90716 0x70424a42c790ca 0x205a24ac2f909ba 0x4ac2a0c0690332) (w 0x15040f845898306 0x2ebc1da82ed0392 0xb1c24a858901ba 0xbe433d81a910ca)))) (q (q (q (w 0xd3c4b242c78186 0x6e41c289a305da 0x19ec17c82c70366 0x26ec34d88bd0186) (w 0x6ce2668c3a8187 0x12e420b8073086d 0xb1e12f8c228373 0x236c0f789eb0652)) (q (w 0x35e426e42f98352 0x28d21dac1e70cee 0x1f6c392833d0652 0x2aac47188db0bce) (w 0xca6061888f117a 0x44c26284fd0a05 0xeac3b783f50972 0x2f0436387710686))) (q (q (w 0x9f440b832908de 0x238c46d82f90512 0x223c4dd88c91556 0xed4322863f0186) (w 0xca645e869b0bca 0x223c194818918e5 0x96c61143298186 0x62463983b3075e)) (q (w 0x6ec43d83430566 0x238c46d832910ca 0x30c44788bd1556 0x1dbc08980d08653) (w 0x34613e83ab0ee2 0x1cc42f58c1516f1 0x16741da83f5092b 0x34417c84dd0d1a)))))) (q (q (q (q (q (w 0x19ec087826110ca 0xce41a2833d10f6 0x37743628c970a8e 0x238c46d863f0652) (w 0x26ec46488bd1556 0x34634d80c3111e 0x1a342ce85a10929 0xbe643284dd076a)) (q (w 0x236c0f782c713d5 0x2ca2163c8650352 0x1a342ce87310bd6 0xb1c26e83b505f2) (w 0xcf4087826110ca 0x21ec33d8339068a 0x238c0d480d11ad2 0x1a6c061888f1556))) (q (q (w 0x30c447813f117a 0x164c24384aa84c3 0x2dcc06342c78b2e 0x1cc0c88acb16f6) (w 0x2b2c25c8b7b0fde 0x205c0c888bd04f6 0x223c13088650512 0x35a443d81bb0186)) (q (w 0x2aac47181a901a2 0x30e061888f117a 0x1fba068c7c50bcd 0x98601880f700ee) (w 0x3432127c18f049d 0x20cc130818f0206 0x5b2061c8bd0186 0x1092130c165065a)))) (q (q (q (w 0x19ac6b042f98606 0xc5628f83148653 0x13c2196c57d07f5 0x146c49343b58ab6) (w 0x8e411b82d2884b 0x15444778596892b 0x13762f989708957 0x21ba27ec0770fed)) (q (w 0x52281c4130066 0x28142a0cb45081a 0x124c23a87668b13 0x3fc09b45a18a6e) (w 0x1b362ae87668d37 0x21e426b84250bb5 0x19842b18bfc8edf 0x255443c83f50d9e))) (q (q (w 0x255c341876f10da 0x1b3e348876f1226 0x2543b7c4b718f1 0x6443098767116f) (w 0x255611c83ae91db 0x31f24abc585181d 0x25dc1e649658a36 0xcb62c1832c92e3)) (q (w 0x64c4af829706a1 0x1c54516495f906e 0xc1443b87158326 0x2c2427f430590ee) (w 0x21ec2b889bb947e 0x21e425e868d142e 0x173c438859d000a 0x32ba55fc3050022))))) (q (q (q (q (w 0x6a44984aff8966 0x255e34389569613 0x2ca655f886f10f6 0x2d1614b89931975) (w 0x163a5b9c14502c5 0x1f843be8c4d094e 0x35da3f0c5e70fb6 0x61c0954b798bd6)) (q (w 0x2ebe13d8632970b 0x142a604c68f0a25 0x35ac0c3881d0a3a 0x168425284af1002) (w 0x11d436684910426 0x12be0c9817a8923 0x1b362a384a50b2d 0x1b340c384b91001))) (q (q (w 0x147461346cd903a 0x23ac015873c984f 0x12e4537473d89fe 0x21bc0c7851d1286) (w 0x16842a384a50622 0x11d42b386cd0a7a 0x1a1c34f453d8922 0x159c29c86cd0b42)) (q (w 0x14f443d849108ea 0x2afc37e884e8923 0x200457088670e1a 0x124443784a50972) (w 0x151c366853d10f6 0x1a24524449190da 0x29b42ad84908a73 0x9c095449188ea)))) (q (q (q (w 0x3602013c0650166 0x35da059c6810a3e 0x32b4365453d8bda 0x168650282128acf) (w 0x1a7e38989931185 0x1b3636d861f0dad 0x193c3308d0f0cba 0x12b438187668daf)) (q (w 0x17a457f86390922 0x12b42d087668dfb 0x81449447038966 0x22ac65f87f703f2) (w 0x2684604866109a2 0x173c42782130bd2 0x127413184a110e2 0x18cc2d085410ece))) (q (q (w 0x21dc10985e90e06 0xbda24ec6bf0d9e 0x167430e827104ea 0x113c50386550cc6) (w 0x1c143818633093a 0x12762f486710dfa 0x16862be85830ecd 0x2e242e7859d10e1)) (q (w 0x1fe43b346fd909e 0xafc0fd47038a82 0x1bf40fdc29f1a6a 0x84c33885e9093a) (w 0x127635f86cf10ee 0x33020fdc1fb0425 0xdc422d88011076 0x10542de81c91b1e))))))) (q (q (q (q (q (q (w 0x147424e850f0802 0x2d1237ec84f0426 0x20fc02347f98e26 0x21c2023c2130c0e) (w 0x19842cc859d0dfa 0x7ec5c486550cc6 0x1fe443385e90ce2 0x1b9c70382228dfb)) (q (w 0x2be42c9837110f6 0x17a4338818913d6 0xc7c427827b0a8e 0x167443886630caa) (w 0x219c2f486711712 0x1bf440e849d0ff2 0x4fa111c6bf0d9e 0x196c11186db0672))) (q (q (w 0x9ec2f486711712 0x1fe443386fd103a 0x19c45a486da8447 0x7ec11146fd8bd2) (w 0x19042cc82d683f7 0x13c68987ae8447 0x88c2dc85bb15b2 0x164c31c84870dce)) (q (w 0x13e42a384910b2e 0x21b40fd85e9093a 0x69c43881e7008e 0x5240ff404f8426) (w 0x1b6c32d86b51ae6 0xdc42f48671009e 0x5265a985a4809f 0x1120d3c65b1ae6)))) (q (q (q (w 0x7d40f7877517a2 0x6a411a84c109c6 0x169470f82d707d2 0x19c443988690b46) (w 0xc7a022c547109e 0x11433088a3184e 0x2c2c2a385930ad2 0x13c42781a70dfa)) (q (w 0x21ec1b8832306ea 0xecc57c83b10672 0xe8c2f486710426 0x1b3c023886d093a) (w 0x185c2c440458d7e 0x200440e84b913f2 0x13e109818b0312 0x18cc37f818f04ed))) (q (q (w 0x165c2c984a50ad2 0x12cc1f88ae8834f 0x281412785410fee 0x84c20a851d0ad2) (w 0x35bc5578c8a83ff 0x7fc5f08595174a 0x21c40d385470a9e 0x84c43988690826)) (q (w 0x127457c887b16d6 0x21b40fd804f008a 0x20ea0d3c5e9008e 0x12946b7843b094e) (w 0x2f842338595174a 0x21a428e81a70896 0x2dac022821310e6 0x21b40278af910f6))))) (q (q (q (q (w 0x28143b341a7808e 0x120c25388010c2e 0x119c2ca8ba51ade 0x84c439886917c2) (w 0x2be443d8b6b008a 0x7fe023886d009e 0x1cba111c4bb1811 0x137c232802b8056)) (q (w 0x21cc2c5822309b6 0x1cba13bc5730ad2 0x86216bc4d91706 0x112e1098a0511da) (w 0xa1c140843f12b9 0x12e42258632887f 0x138406e843f1002 0x84c43988690446))) (q (q (w 0x18cc2598a6c887f 0x281416b843f0bfa 0x35ac2cb854f189a 0x84c439886904ee) (w 0x9de2b9856916d6 0x18cc2cc85fd15b1 0x28142a084b3140e 0x21a42a78c4f0f56)) (q (w 0x19c410984f910e6 0x9dc28188710ae6 0x2be443d881d03fe 0x7ec0278045093a) (w 0x69c2f4804710da 0x19042cc89f285af 0x129431985fd0b72 0x140c43882d70b2e)))) (q (q (q (w 0x20740ff82770802 0x11457c887b034e 0x17a4338849d009e 0x116023886d03f6) (w 0x330c3b38491127d 0x1c4c34f8aff0c72 0x17a40fd804510ce 0xac26f40458ce2)) (q (w 0x64c433404789b6 0x69e3328512809f 0x32e20fdc5851811 0x26424041ff8102) (w 0x1a1c5d9409987e6 0xe5415f82f684ef 0x1a3c14c82a50466 0xb5e25c8d488533))) (q (q (w 0x9de307858104ed 0xef21f9ca2f0dd9 0x64458c406f80de 0x1b0c1ce8a3e887f) (w 0x1a9447489cd0646 0xaa40ea8350873b 0x77203ac075062e 0x6241ce41d58b3a)) (q (w 0x1a3c16082f283bb 0x133407d8de28897 0x1e42088b10893b 0x12f42b58046894f) (w 0x85c3568dd6808f 0xfbc64145038d4a 0x143c28586490b42 0x16062648515082a)))))) (q (q (q (q (q (w 0x162604080f70fed 0x8522dcc9871309 0x2aec2c08215821a 0x52e0a58b5c8b03) (w 0xdda0eec1dd0b25 0x994356895d068a 0x1e5435286ed147e 0x156c501469f8f62)) (q (w 0x13b401d85448dfb 0x1ebe2ad89748077 0xd423fcc2390761 0x2540b588ab98f2) (w 0x168a0b5c199042a 0xffc5f548c397a6 0x19b45fe43ff8cee 0x24a6022887891db))) (q (q (w 0x110a49fc9611699 0x9141344443890a 0x12d463642458656 0x322461585a684d3) (w 0x137c2358d20896b 0x2aac448496189c2 0x105c39b49759152 0x134c4c549858d1a)) (q (w 0x19e42ce8ccc930f 0x264e26989de9317 0x1cc45fc81230466 0x19e415c85eb0d1a) (w 0x16744c28ad70fd2 0x2ccc00d49a19316 0x19e42ce887f0932 0xbac170487f89a6)))) (q (q (q (w 0x6a175c2b90656 0x16a42d2847b0e62 0xcdc59082d50657 0x197433c859d0d1a) (w 0x134e26984d1099a 0x134c175887f0b91 0x19e42ce868d01ae 0x2c8416c832a81af)) (q (w 0xccc35d83310e5a 0x167434680d70cce 0xb9206bc6790572 0x7042d2825101f2) (w 0xae42ce81e10466 0x25ba175c0d70cf2 0x29f4179823305b2 0xbac06b86790572))) (q (q (w 0xb92175c68d0b3a 0x19e40e085a504a2 0xcac53e82328657 0xae42ce80d705d6) (w 0xbae2ce898481af 0xbac3eb80010fe1 0x1fba000c2fb01ae 0x172c0f187f11b7e)) (q (w 0x16743468ad713ea 0x2572175c0d70572 0x15b42b983450956 0x24841b983750d8e) (w 0x22540c48b410aa2 0x209c46088b11106 0xbf451586a51b7e 0x261456b87ee8657))))) (q (q (q (q (w 0xbac06b859d0656 0x8cc129833685d7 0xae43468b0513da 0x16745138d8b0cf2) (w 0x94c56b800084a7 0xd2c0b740018b3a 0x5be2b888d71802 0x22340b7898b0da1)) (q (w 0x447188bb118e 0xf8a000ca2b05d6 0x17242e381e315ae 0x5be06b859d0d1a) (w 0x17f400042538c12 0x3332000c25302de 0x2ad41f0416f8cf2 0x78c1f181c50b52))) (q (q (w 0x19e42ce85c90b8e 0x78e346800101ae 0x168c2f48dbf1341 0xfd43d280c30fe2) (w 0x17f4304898515ae 0x167400084d703c6 0x1cda000c0d70cf2 0x520f1c68d083a)) (q (w 0x94e1f083fd0c16 0x17a43f487b31445 0x7142f2845106ae 0x245412985a90b46) (w 0x171c0f0898b0466 0x19e415c868d0b96 0x167400081e301ae 0xfa000c0010826)))) (q (q (q (w 0xda417242538216 0x30b2175c6790382 0x14413432b8d1a 0x1442c4333904a) (w 0xfec2d1433790ae 0x21dc008886e86af 0x19dc1ab436990da 0x22e400288c486af)) (q (w 0x1076298848087f7 0x134e25f854d0a69 0xbdc17682b9063d 0x19dc4618d2a8a6b) (w 0x14b43f245c987ea 0x1bb4375825d091e 0x11bc35f8b8d075a 0xd0c4e686a5192e))) (q (q (w 0x4dc5658d088e5b 0x1cde4508523031e 0x1dc29183f50871 0x206c42b8737082e) (w 0x1ece15f89808e6f 0x22c51482ed041e 0x265a03fc07f060e 0x148c6cd487f8cf6)) (q (w 0x230e1a185b89143 0x14f633b83f50a79 0x148c1a185891185 0x71c0c789c08b13) (w 0x1e941fa85a3049a 0x79c29186770b3a 0x1fa43fc68d10fe 0x135c43f873703b6))))))))) (q (q (q (q (q (q (q (q (w 0x11a44ae407f8236 0xecc1d786cb04b6 0xc4a39bcced1782 0x19dc67843138646) (w 0x230e1808dc090ff 0x24564748265147d 0x1eda30ac7070c29 0x1a0418a47b78e1a)) (q (w 0x2ce2be80b2862b 0x52a10ac10f0429 0xe242e0414b8586 0xe260cd8a8e8587) (w 0x359a2e0c671140d 0x132c37e496f8a42 0x20d633588348dfb 0x28524c0c689142d))) (q (q (w 0x1484560498b8b0e 0x12be1c584ae932f 0x1232189c5d50625 0x19a44f2448d8bae) (w 0x206606f88189343 0x87e6b7821f1139 0x1a7a3d4cb930f51 0x2e4c39b469f97be)) (q (w 0x227607d89508e6f 0x254641880e910f1 0xfa426c88211891 0x107449844d98686) (w 0x2e4c015441d8bd6 0x2de2015c4db09be 0x287c280482187e2 0x38a46438c2e8a03)))) (q (q (q (w 0x12f4220854d11ba 0xce42f280368883 0x1d463a88a3e8a9b 0x23764198bdb1a9d) (w 0x3232478c2ab11e1 0x31bc01549c1868a 0x11342ba83f293bf 0x18624f2ce3d0fda)) (q (w 0x1b1a30cc3e307ca 0x1202296c6a70a5a 0x9a2240c09b0be6 0x3ec6ad4269812a) (w 0x1455588b28d4f 0x122c42f49f3917e 0x12242438a3e8917 0x27d6504823290bf))) (q (q (w 0x27d24d1c8a31346 0x239a4fac663057e 0xafc4d14a039092 0x2aac42b49a385e2) (w 0x9942df4a0790c6 0x20840914a0984be 0x25aa50ac64b0d6e 0x1a6a50bc57f031e)) (q (w 0x364c173469b8102 0x28a617f8810943f 0x25e2515c1871029 0x24c40349798612) (w 0x15c446b834a900f 0x291c6fc8966945f 0x45402e80250a9e 0x49409584df0226))))) (q (q (q (q (w 0x22a446b899907d2 0x135c08d8529097a 0x15245ec496789f2 0x23ac2c9804d090a) (w 0x235c27f84670b2a 0x121607384bd1152 0x15ac68884bd15f9 0x39c07084850ade)) (q (w 0x12f445488d712ce 0x259e32889a2890b 0x2ef4576857f0245 0xab43db83510c22) (w 0x61c40a8393149e 0x1c342428189111a 0x268e2428189111a 0x295c20084b90865))) (q (q (w 0x46c294899907d2 0x61c40a84f909ae 0x268c4718a2f090a 0x86c1d38854890b) (w 0x153c6da850106ea 0x137c71b85fd0a92 0x10040268c590b8e 0x443c8a5711d6)) (q (w 0x1a341e488630b3a 0x12f445488d70b5e 0x2d6a4ccc8e30ae2 0x63c4f7897b129a) (w 0x295c2d88db506e2 0x442e78863060e 0x233c242883111be 0x28b24a6c8e31332)))) (q (q (q (w 0x25344468303033a 0x36d24a6c4851062 0x171c2fe86270542 0x295c200819d06a2) (w 0x20c4181868d17f2 0x253438b88e3090a 0x218c2e788cf0b3a 0x3032150c8df0022)) (q (w 0x3cc3cc87e900ea 0xc5c0ce897f16b6 0x253438b82a10552 0x1fa203ac4851062) (w 0x3552150c10501ea 0x259c4964485890a 0x121403a8689073e 0x15a450a8d96890b))) (q (q (w 0x1e0c683840109fe 0x173c46786090b3a 0x4403a848510c6 0x258203ac4bd11be) (w 0xbd414a8bcd0226 0x21e44a88189097a 0x1e662f6842a890b 0x306a242c4851061)) (q (w 0x29d403a494d87e2 0xbfc50f4961911a 0x259e03a86830d9e 0x25ee35b857f0df5) (w 0x25fe6598c3303c9 0x25844b382c50909 0x121603a8d9f10c6 0x1d24b0c06303e5)))))) (q (q (q (q (q (w 0x63c41884850e3e 0x1f642e8471f9062 0x164c2a7821b0f62 0x25e447185711b66) (w 0x22a446b804b0312 0x12140f380750d22 0x29d4446404b8e3e 0x71a025c0750096)) (q (w 0x14f43d2807d0002 0x121643185cf119e 0xfd4603855b1829 0x1c7e2ad8de28ba3) (w 0x132c2e881c70072 0x10dc20785d18246 0x14f441081b9090a 0x233c33b87a507ea))) (q (q (w 0x6e643184b90b9e 0x1216267857d1811 0x98c209894d0246 0x2a2c2f68a528fb3) (w 0x18fc351835106b2 0x15a40c486e9111a 0x2544289842f0256 0x134457982c110f2)) (q (w 0x1cc03e87e901ae 0x17f430687d900ba 0x104c05c868b11c6 0x22ec03a88c717d2) (w 0x167434888310372 0x35e43185cf119e 0x22ea0dcc41313f1 0x6e4463804b12b6)))) (q (q (q (w 0x173c46784b901ae 0x132c43f40d790c6 0x8cc09182bf0d76 0x16743468bf90e62) (w 0x6e633b88210a7a 0x173c467804b1176 0x1474046442f90c6 0x24c421b84330062)) (q (w 0xdea046c3f10966 0x133c4c7883112a2 0x2614000808d0246 0x104c13181b91176) (w 0x35c40a842f118e 0x218c2e788cf0b3a 0x10dc02e84b4811b 0x48c1f884b30bd6))) (q (q (w 0x22ec03a88c7090a 0x218c34681b90e62 0x1d62ce808d0d22 0x1e9429e88210ba1) (w 0x231c02588bb0cee 0x1d4209840f082e 0x3004084813880eb 0x236291818f0236)) (q (w 0x357a06bc1950f01 0x22ec02588c70a3a 0x42608d8c01011a 0x300434786791021) (w 0x231c08d81090542 0x63c04688bb0096 0x4262c0886c811b 0x62426d846515b5))))) (q (q (q (q (w 0x21bc2ed804b097a 0xa5423842a190da 0x136c150818910d2 0x21b425e84df01ce) (w 0x276409542a190de 0x1f045ca442f824a 0x21b4092802101e2 0x6242cb8593094a)) (q (w 0x19444fa44718e8a 0x1fdc0ec800f096b 0x11c444f801f1596 0x21b4439877704ae) (w 0x21a45e08ced109e 0x64447844718312 0x118c4f487671002 0x1744238844c8ba3))) (q (q (w 0x121c2b584a50ed6 0x21a443985930b2e 0x21bc427886d0312 0x22bc17b41098212) (w 0x3a238c68903b6 0x19dc3fb89f503b2 0x21c4614872b003e 0x95c1b88acb08e2)) (q (w 0x21cc10f895d13d6 0x34e2238c4c510d2 0x11c419e85d194c6 0x213c2c587bd1382) (w 0x21cc2a988690a96 0xafc038893e88e3 0x9c0078d731002 0x27c00f87f703b2)))) (q (q (q (w 0x1cec4348115113e 0x24746f04027873e 0x9c40e8071860e 0x15bc226858d0ad2) (w 0x154c43488730a96 0x21bc02288791596 0x1dda013c86d0b02 0x2d41d282810ba2)) (q (w 0x27c03689c1011e 0x49401080f1000e 0x1ccc2c680270252 0x1ce439d8df90e7e) (w 0x21a42a5856f089a 0x1c440e88730aa6 0x213c2b487a710ce 0x21e4436858110de))) (q (q (w 0x12e45c34007808a 0x257414088010112 0xebc13d8345067a 0x21a443980070762) (w 0x15bc2c685530a96 0x160443787a710ce 0x21e4427856910da 0x258a003c5af008a)) (q (w 0xe7c43887d10cb6 0x1e4278569000e 0x21a443984710899 0x11443c85530a96) (w 0x1722010c58110de 0x8424187670bd6 0x1c41cf881d0b2a 0x86436884f0ed6))))))) (q (q (q (q (q (q (w 0x9e427808b0b71 0x1dc41d8589056d 0x21e4436891d0b72 0x65c4504071808a) (w 0x9a04fc303011f 0x21b404f886700e2 0x152c1ce4027923a 0x15c448a40718ae2)) (q (w 0x135c2a882a0813f 0x3c60c48ada816b 0x25ec14f84dd0ecd 0x19f43848d251686) (w 0xa8615289528253 0x20721cec55111ed 0xc1443383a58f92 0x160443685690d22))) (q (q (w 0x21c66044718d9e 0x27441e24589882a 0x142a238c4710236 0x12cc63245c98b12) (w 0x7fc20a85410fee 0x14342858d8109a2 0x2e9c1fc87f68ba3 0x11c4285841508e2)) (q (w 0x12cc57589308bb7 0x16a4330850c8d77 0x1cce33584710d02 0x1ccc0188d810e05) (w 0x2e9c4a187f70d76 0x11c62ed84710d02 0x176e47689971625 0x198468d803113b9)))) (q (q (q (w 0x1aec10a84f28d77 0x12444b7843d00a6 0x21b433681e70bb6 0x1a441828867016a) (w 0x21b2029c6cf08e2 0x1b3c05a805307ea 0x11c4348830510ce 0x14c223884e80a7)) (q (w 0x8562a8822a80a7 0x14e4ea805313a1 0x298a115c5ed15c9 0x179c714447199ae) (w 0xe92248c7e3089a 0x1b3c18288670a4e 0xe9602986911226 0xe942b4839f0251))) (q (q (w 0x2d442785e110f6 0x21bc293881d0312 0x219c02989130a36 0x14e3678691060a) (w 0x152c34f8c73006d 0x23a42c984670702 0x6245f7809f17da 0xfca05ac5710d4a)) (q (w 0x1ec43f585710d4a 0x16bc434887317da 0x21e42a9854b0d4a 0x15c42c9811b0066) (w 0x288c18986c68253 0x7b442743058d4a 0x11843b4812103a2 0x8f43c985050082))))) (q (q (q (q (w 0xddc24587f70472 0xc8c34f874901aa 0x219c43488730672 0x35656588e90306) (w 0x8fc11d81d103d9 0x1e3c3c9876d0ed2 0x19dc66741d186ee 0x8e642781ed0352)) (q (w 0xc6a068c0d10ef5 0x34414682390392 0x45409081d1042e 0xdc2f2848b0a0a) (w 0x154c2a8886d01aa 0x23a418285470a96 0x15c40c38801013e 0x21a405a81290b5e))) (q (q (w 0x46c019887910e6 0x154c3f283c9109e 0x27c47483050a96 0x21cc2b880b51b7e) (w 0xcc43c85af10d2 0x2862068c87b0236 0x19c443c40d58126 0xdc41988b410cce)) (q (w 0x8cc26882c105ee 0x4860de81b70fee 0x2d041b884b51b1d 0x17f4090852f10f2) (w 0x16746b881d503fa 0x344437868d03b6 0x70c667412190f6 0x13442f587f71c3e)))) (q (q (q (w 0x121460487670c9e 0x15a42ce81e304c6 0x17140228879147e 0x34443785fd1ba2) (w 0x21bc05c812110f6 0x12f44dd40d181a2 0x1e24090c86f0ae2 0x167434d89850fee)) (q (w 0x34440e868d031e 0x4a6494887b10da 0x1a342ce851d0241 0x21ec43680d1103a) (w 0x1fc02288790252 0x1c0203fc0d1103a 0x34632e84bb144a 0x48611983971425))) (q (q (w 0x342ce853d0cee 0x11c3518c6e8253 0x13fc2b4856f0e02 0x4a443684bd0aa2) (w 0x18243c1840101a2 0x21bc03f868d10e6 0x1fa068c21310f2 0x17143804129864a)) (q (w 0x4a406841d18a26 0x4a636f8b2881a3 0x3420eac143120d 0x172203fc07f073e) (w 0x1a3c2e840d18a3a 0x7f602984d706d2 0x7f211cc4b505e1 0x14c26b83690a3a)))))) (q (q (q (q (q (w 0xa3607f8b1483fb 0xa343fb858915e1 0x1544494428d831e 0xa62182c18b0b26) (w 0xa6603f82ab19d2 0x5d409980850abd 0xa3414c80c50192 0x12dc04a8c7900de)) (q (w 0x16840c783051002 0xda434781fd0ad2 0x4ce02984d700fe 0x8444448e1517e1) (w 0x17ec15583bf0142 0x5d604581950972 0xefc17881710ba1 0x1784437868f0a3a))) (q (q (w 0x20040c584b50f0e 0x263443c82bb02ea 0x4cc2e78045109e 0x1fc438805310ee) (w 0x33b45318a228267 0x15445b586990956 0x21a443986a50312 0x21e44388133103a)) (q (w 0x2da20b8c07f008a 0x5d62bc8e29190a 0x121c1ee804701ce 0x3c42a884ab19da) (w 0x21e40b881891242 0x20744348873008a 0x194436d40478266 0x16e434d84fc8267)))) (q (q (q (w 0x2b2c0c7886d0a46 0x21cc43480b5103a 0x1604109887910de 0x9a05ac04710da) (w 0x2ec20b8c81d008e 0xd5a0fec6890b0a 0x365c37d861f0c1e 0xc7c3c388a30cbe)) (q (w 0x1a243b5810903ce 0xe8c02288790236 0x21b443d839f00a6 0x380c2174109808e) (w 0x7f4437818910d2 0x21b405a887b02e2 0x11340038213808e 0x4242a385530b16))) (q (q (w 0x11443c886910e6 0x7f4437856b0ade 0x21b405a887b02e2 0x110c2264007808e) (w 0x152c01085cf0426 0x119c2c985950a8e 0x6244348873000e 0x21dc438804510f2)) (q (w 0x5c40fe886f00a6 0x21b405a887b00fe 0x79c20e4007808e 0x164c2a3887b0042) (w 0x21b41f78595094a 0x161c2bf8767008e 0x5c40c480070ad2 0x165a003c0b510f6))))) (q (q (q (q (w 0x9742df40218e6e 0xeec3fb410984b2 0x1c266866103b2 0x21ea0b8c04710da) (w 0x1c33280b5001e 0xc7c3c3417182e2 0x19941d18027016a 0x14c0b88047000e)) (q (w 0x163c23486c2800f 0x12e459a40478aa6 0x13e003804e816b 0x2c6a05fc713017d) (w 0x378a0b8c2ad0972 0xdec06e83f51a36 0x118442781711002 0x1c433801f0fee))) (q (q (w 0x20744368acb0a8e 0x11443c8551004e 0x5ae134816a83fb 0x1d9c1bd84b31002) (w 0x303c694876b109e 0x18f434c887b0d12 0x1d0422684ff0906 0x13140fe872b0806)) (q (w 0x21c443488731852 0x13c003886700fe 0x21b42a585530a8e 0x21e42a88027103a) (w 0x1a2460741fd808a 0x15a42b8887b0427 0x7f6003886703fa 0xa8c3518a551701)))) (q (q (q (w 0x1a243868a490f72 0x219c2b4857110f6 0x11443c804f000e 0x84c433428d83fa) (w 0x1c434f4213800e 0x217c35280470d8e 0x21e4003886910e6 0x5aa038c58f008a)) (q (w 0x20740c388010ac2 0x173c0948369004e 0x84c4bd884f0ece 0x1a2438687b71a52) (w 0x163c252807110f6 0x13e40fe828d0b26 0x14c43b807f10e2 0x13c00388670716))) (q (q (w 0x14e2c28212804f 0x288c36386010625 0x21ec3528a3f11d2 0x154403f887100a6) (w 0x9c437858110da 0x14e0228879000e 0x1fda038cdf1184d 0xab425c80a116f6)) (q (w 0x1fe0c388010286 0x1b1c12087e10f79 0x15b42b986a51446 0x5ae56d88ef0aa2) (w 0x21ec6948129109d 0x1c440e807f02d6 0x14c2b4817b02fe 0x9c437858110da)))))))) (q (q (q (q (q (q (w 0x219c1c5886910e6 0x11443c804f000e 0x9e1618238800f 0x2842022c08309f5) (w 0x25dc178404f96ce 0x22fa029c30307a6 0x11ac52f40718b36 0x4a622187bc80ff)) (q (w 0xe3c1c2834f1995 0x193c32b898882d7 0x84e2ad8ace83fb 0x1a005c00b1149) (w 0x1eb420442398002 0x231c02588ba851b 0x146e9804a8533 0x2412161c0e90577))) (q (q (w 0x3a43a34305821a 0xb2616484e28627 0x18c431c82750f8d 0x26cc4b44275876e) (w 0x2e6a198c6b70af6 0x11b4642434f867e 0xe060208d2086d3 0xe3e343857b1b01)) (q (w 0x32121d2c4110865 0x292c27181ad00fe 0x191431e8dad0d86 0x30221dbce050aa2) (w 0x127c0bb43bb8b06 0x3346fb43bf82f6 0x27a41bd82950b26 0x37b2204c18714b6)))) (q (q (q (w 0x25c4178449f856a 0x13ce2f28e18896b 0xbb227dc847000d 0xd6c00344fd80a2) (w 0x157e18089bc86b7 0x138c03f84bf14c5 0x29e4363824109be 0x2d9400345818d4a)) (q (w 0x1b4415183ca8b43 0x1a2dcc3030716 0x180c51f45c99872 0x8fc16945d18ae6) (w 0x176e1a38037047f 0x374a1dbc0e9076d 0x14645c5436f86de 0x64c11845199602))) (q (q (w 0x1c1c5835d0a32 0x140e28183768463 0x2732046c08d1061 0x378a28cc8e914f6) (w 0x150428945fb8a8e 0x10162a984048c07 0x1b3e2658de909e1 0xba237dc33b19c5)) (q (w 0xa62174c6c90e86 0x24940dc87038a36 0xf8428d8ca28e67 0x16740dc89850532) (w 0x293433585a5007a 0x16740a087330c3e 0xe0c31388928373 0x35a21c1c59d0612))))) (q (q (q (q (w 0x6a400080070562 0xbc41b88a368c4f 0x1a542d286270e67 0x504335867f0c3e) (w 0x189e00080070b3a 0x50400083830855 0x264c00d442b8b3a 0x17b42f582331c16)) (q (w 0x2fe4335867f0856 0x26142ce81410c16 0x30a215c6270b3a 0x335419485e5098e) (w 0x386c2ce8a430856 0x8ca194c001000e 0x189c19482bf0f32 0x16740a0838317f2))) (q (q (w 0x36fc41943298002 0x131e6cf88248857 0x5042fe8d9f0855 0x209a215c59d1486) (w 0x6e4194842b0a36 0x1b3c1ab43299b3e 0x29742a38551104a 0x6a400080070686)) (q (w 0x22c21abc59d0b4a 0x14fc35e442b87ea 0xb042688cf30a1a 0x36fc21581e317e2) (w 0x8a41ab8e1b0186 0x187c52685a51c3e 0xca42238add124a 0x19fc521860b0372)))) (q (q (q (w 0x17f400080070cd6 0x2a020dcc59d0282 0x349c4d0422989b2 0x111a0dcc0010372) (w 0x133c28743298706 0xd5e33f851b0826 0x2ddc1ab8dbf1105 0xca44d08821111a)) (q (w 0x290c53a860b111e 0x5042fe80010cd6 0x25aa000c1b90b3a 0xd5417041418afe) (w 0xd540b641b981ba 0x15742b288048653 0x182c20c899e86af 0x10ae0858b548707))) (q (q (w 0x111e15e80fd05c9 0x136603e80730fdd 0x13b208fc56b023d 0x14fe33684c90a2e) (w 0x15441a1822911fd 0x182e3b58d4e8453 0x1ba1dac4cb0769 0x2c34591406f832a)) (q (w 0x28c1d0817c8c4f 0x16441aa8b7e82fb 0xe8607c814302fa 0x5f40b180930b21) (w 0x105c586843882c7 0x22040028882882f 0x1a5600c8bc48cff 0x1c0a367c51b10b1)))))) (q (q (q (q (q (w 0x386c45847038a42 0x1cee268850c8e73 0x200c16b8b590c39 0x13c230ec183030e) (w 0x1acc2ac86730076 0x15662338af68077 0x2b121aec35d000d 0x164c42b85691a62)) (q (w 0xcbc35e473f8626 0x1d0624b896e865f 0x34c23a2c5471a39 0x337c19b4747865a) (w 0x1d9e2c288648e93 0x1a3b4c1031385 0x30c40034781972e 0x1f540a183be8f0f))) (q (q (w 0x270c34d8077171e 0x1e4e0818523026e 0xcda3ccc4bd13bd 0x17d43a247a79556) (w 0x1e9c383857b171e 0x1072224c6150892 0x1dac5c784b307de 0x154442b8c390f6e)) (q (w 0x11262a3844910c6 0x328230ac58713ed 0x248c09a8c470582 0x206c4998707833a) (w 0xaec06e82310e46 0x1d2443188590746 0x40c383472392ae 0x215c1d1881b1266)))) (q (q (q (w 0x161c3cd47078e46 0x1d262c3874e8e8b 0x1ffc52780951155 0x164c2c78187094a) (w 0x303c3db8569171e 0x1c1c3b581930e1a 0xe34224872310ae 0x37ba224c8650d12)) (q (w 0xd9450547078c96 0x12ac25488630ffe 0xf7407482308e47 0x1c8e42e85970e46) (w 0x15443a7c3eb10c5 0x206c42b84830e46 0x2b4c0a582328f37 0x26dc66187210297))) (q (q (w 0x61c3ff82ad014a 0x64c40d879b095a 0x184c0a5479b907e 0x29459789b70e42) (w 0x12b40c387ff055a 0x218c2a88723081a 0x20fc42b879b0e26 0x52e40d84830326)) (q (w 0x140a1a5c34b0575 0x1dfc3be878f0fb6 0x27c2c984670a96 0x208c4db472191d2) (w 0x61c3ff82ad014a 0x23a41b887210306 0x2164562834b140e 0x2174429881b0296))))) (q (q (q (w 0x120c22486df0746 0x65c3c9414b895a 0x215c50388e906e2 0x1b7c562814b08b2) (w 0x110401547238892 0x1e6e2a886a518de 0x1e9e00284bd10c6 0x120c22488590e46)) (q (w 0x1c8c28e85108e47 0x14462c1814b8296 0xefc1568143136d 0xdc40c181870ffe) (w 0xd2c50388e90e42 0x120c1d1885d10a6 0x21640a58569095a 0x1e4a1a5c4490a22))) (q (q (w 0x215c50388e906e2 0x206c3d381970892 0x15a428888590696 0x120c22c84490296) (w 0x103428e8b988297 0x14465028b8e8697 0x1c8622488e90e9d 0x3812288c78d0a21)) (q (w 0x1d4c25f84d3019e 0x1ab4120877512ba 0x154451185e3008e 0x1c84371851110c6) (w 0x17fc0a5885d10a6 0x67c4490c02 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,16979255381),(3,1474612),(4,572007736049934361),(5,16644776003),(6,17114652847),(7,17114218662),(8,66527433515093),(10,119860593524869),(11,9445881489759759958185),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(16,309512818435961455522699771936),(19,1107991623957414057),(20,1315075283132653589),(21,37782326469237425478156364),(25,1139537711398584407),(26,124809201172684),(27,69827377856572),(29,626464763342037829934531534982),(34,101166882300037),(35,68727664787533),(36,14647097636781151133702),(37,138546787311701),(39,5172623584951708950367502140448945),(41,9445840957363247644825),(44,17114652807),(45,1071986467646333095),(53,140203236540614),(55,936832844864520327),(56,9408979005958091751510),(58,1135034110965678201),(63,68727664648261),(70,138550612819992),(71,117110941876377),(75,876630),(76,1062970472298815621),(79,69827377684527),(86,391835709247488007),(87,382843355748802585),(89,136903896260761),(90,117111277297809),(91,69826370871355),(92,15973802199),(95,9334921800491338252448),(96,6494042131851214160008),(97,139649050722388),(103,532372553762115889020508217384),(104,122060220342417),(106,936843840987472014),(107,828746454008995975),(118,1139537714082906257),(119,548888),(120,562996688034734105),(123,14295441555),(131,120960574496901),(132,468430990793383983),(143,6107619350),(144,77078024051996352979517612),(145,1135026966690889852),(147,1035947774888738918),(148,2150192940648409084903259525103632),(153,9335178530961013309619),(159,35738154827801),(160,140202430939296),(164,73753182877600502551805993),(165,113812406861864),(177,631416522355323563336361214097),(181,869299743792472212),(183,15168086189),(184,106113610686599),(185,67405289081771745413832844),(186,171523084265757777485637630851182215135236),(190,9408839372927153684625),(194,292756517445337105),(208,27381252195),(209,2576168108166656024956687278940204),(210,1144040762948034725),(211,1108007568553853107),(215,1315075283132653572),(216,1315079681447600132),(217,972894630655205523),(220,9002839869819446476821),(231,17114833111),(232,5172633493308279950223075567976615),(234,14429618323),(235,69825095983126),(238,38388006936216147407044633),(241,127008761372807),(251,69827377668156),(253,140202162667718),(254,116010624688276),(255,116008745582729),(259,7121289988698641997972),(265,986405429000274068),(266,68725315903556),(268,1139531663681945745),(269,69824827482144),(270,174830805057599),(271,2150158271677774314969489882955825),(272,14966988832),(273,122060220710995),(274,1436706559140151340),(276,68725181521973),(277,140751448416401),(279,468412297619251205),(280,1581108),(281,12483674284),(284,1892404),(287,490925348289355796),(290,12819341489),(291,990909028627644563),(295,122060555886739),(297,7231938918596048126085),(304,623988277804270929959900577932),(305,15503909071),(308,112710680453255),(313,69826371084375),(314,77380624464301680483623097),(315,140204712845519),(322,144297005627654915935194551739055584886788),(326,1824005133320118278),(330,391835709717291015),(332,138552828133500),(336,12483698833),(347,35738154770449),(349,5839167508),(353,47834460495897),(355,1513260057431900176),(356,13429720628603176452116),(363,140753461649553),(366,846777897163456660),(367,5704802357),(371,135252682408117),(372,122106193731489567057715232),(373,1139510223473844372),(374,12752191654),(378,382835107532316694),(380,7969961819876021706887),(386,1098997070630109317),(389,122057334718606),(390,76774648619681962610925593),(392,69825163092048),(393,562996686692458521),(394,136903627546777),(397,127004734120023),(402,17114652887),(403,136905708208321),(404,8117382639633007018124),(405,127006345150599),(406,122609976647877),(407,1144052860663316669),(408,9408830389920846110852),(409,1139528367697231896),(411,1139528367697362984),(420,88255421988844984502124548),(421,14430101657),(423,68725651234869),(424,12953559214),(425,1126003273486450751),(426,12685058222),(427,1139532215988371540),(428,1126026913053556908),(429,140202632290356),(430,12953559092),(431,414377898989232148),(433,1148557009710751933),(436,59928014585860),(439,572025877991956505),(445,22541666254865),(446,38085074315869460290175015),(447,37480611392548597437677612),(448,608027735767531524),(449,127008023109798),(450,12953575596),(451,140200686117036),(452,990895282383364229),(455,140202431152343),(459,140204578291884),(460,140202632241312),(462,122603935801376),(464,9408839376225688510609),(466,972891882614456455),(468,292768063793864721),(474,1098998720098902164),(475,562996686222598169),(477,118211594543302),(478,7674566190327542120583),(479,113812205469850),(482,16711868600),(484,127004935446615),(491,80273342496835),(492,88253540411941717050294276),(494,262471096758649569834780794900),(496,108311694327940),(497,109411205955716),(498,116008275722372),(499,124804368744580),(501,2072769),(502,178125984538628),(505,13503588686185123004494),(509,1139547059529613432),(511,990910129816895621),(513,262474421489161483201370275844),(514,314474553005990653242947092524),(516,2535563671553291185477098577993732),(517,1468229558850871302),(523,9076838540038333038727),(526,8117504253867792433320),(527,1035945575865442438),(528,140754603188429),(530,16980582615),(533,954862636805177428),(534,936844940499099784),(535,123615875086324776118198292),(543,14899576977),(544,68725584355413),(545,468430991934496847),(547,9002970478057132163219),(548,106114147401768),(549,118209849376915),(550,15053020595190753755202),(552,112709740839044),(554,3910998008641085620268),(555,113809252466820),(557,35738288988177),(558,120406322233476),(559,4021867631414518071340),(560,12953395335),(563,6308864032),(568,20771662158013924510952670897751212097),(569,1076480171736342663),(574,113260906021007),(576,990906280989720749),(578,14698602694),(581,69827377619015),(582,4095636594410358423596),(584,1010196854899825853960200667180),(586,29140346839060),(590,14765695123),(591,549493036447866899),(595,959381083732123783),(597,68725181620256),(599,14899749018),(602,9445840957363247874232),(610,51682885181459),(611,136903425425432),(618,16980123801),(620,1143994579432841342),(622,140751247114413),(631,120960574849177),(633,7315431461),(634,3837215523848763613189),(635,32989308690452),(637,140750441676852),(638,104465953792135),(640,628904371033766610350828535884),(641,7383584463982200418334689706106926),(643,932333093527847048),(644,1148538315999994054),(645,122060287959238),(648,9335020888479568822312),(652,477900472245833618766617624668),(662,68725852823612),(663,16980435108),(664,98967322140813),(665,140204712902852),(666,74962477478986867266601112),(668,140202632290476),(670,15503892653),(671,1121517267924459716),(672,119861197504711),(673,84122639843412),(678,130304812507261),(683,307041169745387351856694968352),(684,2576140873485791746585141403025440),(687,106114214838408),(691,882795695307456572),(699,10805051408),(700,311992929939422362203222278210),(704,314474552821473668512709361684),(708,972895730367930513),(712,140199880671404),(717,140204712976574),(720,14429986868),(723,15839297700),(725,13429792686196140769324),(726,131401304367238),(730,9150544409203177455736),(731,572024227247915055),(732,1040437629412442265),(736,16980394189),(737,8486258962214796730392),(740,14295769140),(742,130857387614374),(744,69827377618991),(745,16980304085),(748,1107994922492248199),(749,572025875709927444),(750,14094074003),(751,972894630453903513),(752,572025877991956512),(753,68727664713788),(755,200118431744044),(765,117112082432093),(769,9076798003243573199052),(770,1648378493358686254),(771,14765711573),(773,9408798857575890354200),(778,1148540514217558056),(779,16980222097),(780,972895726811005060),(781,1148555360443424943),(782,5192925801595620152893732448116761),(785,828758550046113927),(787,9076838540038333137031),(794,9445881513400602067119),(831,1139528367697559616),(841,68723436593188),(842,981900731069595794),(844,69827176489039),(845,118757994471557),(847,314474552378742799696000467005),(848,1148553160883421371),(851,1098999269854716051),(854,69825297096763),(855,17114833084),(861,7859263342685864657033),(862,1144052860663316666),(864,4612176961917619044372),(868,571992889958408224),(870,9335178535360335151292),(871,1121515615501860904),(872,15503655084),(875,9335092953771664892092),(876,1153060608667254972),(878,382838957232504857),(887,17114833109),(888,1157563659545428159),(890,9335034403677772824780),(891,69824827408435),(893,382841706414252057),(894,137453853434069),(895,1144045712428294318),(897,138555176984700),(899,1130524467044843668),(901,1148554259388268664),(904,1121515615501484056),(906,16711688376),(908,9150233644879728287753),(909,1751936540138848260),(910,138003206561990),(911,120410819149972),(914,1751958533056086060),(915,1823994134176776196),(916,3318039),(917,1842008532686258180),(918,38388006918186353922916405),(919,3911115110478942609412),(920,135255434215631),(921,74355727109828276870619161),(922,3318025),(923,2535529008627506978150144409042976),(924,64685353331867150480482329),(925,1108007568621101203),(926,232759024658543935502294384661),(927,42208039602148023756853321237228945433),(928,1121518917057642703),(929,14905446628856040955950),(930,9408965512752537256096),(931,136903627808965),(932,1148531717184946321),(933,140754468700356),(934,17114833118),(936,38388006931717495716503634),(938,3318049),(940,3219749),(941,3252517),(942,342312608973602825),(944,3350821),(945,161083554308100),(946,563000534983155748),(947,1004420925678927912),(948,118761551667353),(949,17114554581),(950,1769972931565568044),(951,923334141616988300),(952,1783483730447679532),(953,1153060609204125870),(954,1819512527466643500),(955,1842030525603495980),(956,32038895664264827462058000),(958,14352044320389790793794),(959,14499618272979467206722),(960,959382182504931380),(961,17114652870),(963,120960574963764),(964,127008022667411),(965,4058752127206894723113),(966,16980222145),(971,3350847),(972,37783433282891796420665422),(973,4686035992510108155982),(974,3219781),(975,3252549),(976,17114652838),(977,3318085),(978,15503892644),(980,14610384306913283522592),(981,3252551),(983,986405427121127564),(985,105015374389413),(986,292763115857379348),(987,17114456257),(989,828761848916770969),(990,32039854998555396720312336),(993,3318097),(994,3219821),(996,563001636172603417),(997,3318109),(998,1153061158020030629),(999,136901815607460),(1001,80273342496875),(1002,756685010740740136),(1003,954843394345042004),(1006,864771401797632064),(1010,274854729019115366590001463342),(1012,1134987379439861884),(1015,1143994578694602878),(1016,963850593599782998),(1017,1035908187637710950),(1018,684627416702812184),(1020,292768064733552672),(1022,12349513901),(1027,95118494408840),(1032,1108019661101244564),(1036,29139474259987),(1040,16376455373),(1046,1139532215585603648),(1050,1153060609539670184),(1051,140750441873584),(1052,17114833077),(1054,2150098844208105591415719610859524),(1056,51682348367889),(1057,972895730301075622),(1058,562979093835259945),(1060,16980091054),(1061,140203236368577),(1062,140202162692231),(1066,2150098844208105591415721020260358),(1071,69827377635407),(1077,1117012568181407864),(1082,572025877991931983),(1091,123315045764143296235012162),(1092,569517103277352646072343863432),(1099,1153060609673781417),(1101,140200082030764),(1102,990910679573176467),(1103,15089828501747556081668),(1105,15235268792),(1107,1116972980930379896),(1115,112711687209105),(1121,1107991623152033961),(1126,68726724976693),(1130,9408956501705730130040),(1132,17114833127),(1134,77379296154583495754104856),(1138,56630687973455),(1139,1139548160517644476),(1140,69827377741886),(1141,51682885672982),(1143,68725181653069),(1144,936862533289246865),(1145,1098984424098644121),(1146,1148536666665402575),(1148,9150346260715983110264),(1149,9445881489759759892649),(1150,51682885394454),(1151,563000534983155732),(1152,12819243173),(1153,1148539965267435730),(1156,1148557009576755388),(1157,1153061708313002175),(1158,130306355986516),(1159,1139547609687818408),(1160,391842306787057683),(1162,69827377741871),(1163,977386680309416000),(1164,119307280253012),(1165,119305065365528),(1167,7637807827212716613768),(1168,68725785665568),(1169,140200686010521),(1171,139104932790487),(1173,17114267814),(1174,17114267826),(1175,139104597328068),(1176,1679524),(1177,101709120864280),(1178,9003002016997009727636),(1179,127008090284242),(1180,134155184283801),(1181,9335151509363719110844),(1182,139102651064525),(1183,1148555358832640172),(1184,17114267829),(1185,122060287959175),(1186,118759605084296),(1187,563009331411722260),(1188,104463940657294),(1189,1107991623554678956),(1191,7896071221203576725568),(1192,9297969744653746610197),(1194,292768063928246304),(1195,17114521793),(1196,140754468700348),(1198,262470492037476332793191841836),(1199,17181450424),(1200,3837138962656239230983),(1201,1148555359436914878),(1202,140204444647639),(1204,118210855846020),(1206,73751264213560904129347645),(1209,1153027620096901289),(1210,8322187331),(1213,1153061708849963198),(1214,1116968032187777040),(1215,72241804161104485893341351),(1216,17114652865),(1217,140202229817554),(1218,15503999111),(1219,74357940935342691024519315),(1221,1148536116372553888),(1224,1841985443277717510),(1226,122604070346862),(1229,118761685926023),(1230,69824827490336),(1234,17114325164),(1235,8523571262),(1236,74357940746169503891791880),(1237,140200484683942),(1238,1153027620231151792),(1239,46733808001044),(1240,16711663797),(1242,3136216737647807332357),(1243,7674638260566366494760),(1244,1153027619828400273),(1247,138001058357342),(1249,118761551667348),(1250,118761551708308),(1251,972865490711117969),(1252,139102651064468),(1253,7969876195949173481492),(1254,69827377725500),(1255,134155586904269),(1257,130855642464337),(1259,972878685320454277),(1261,9371909869178868465806),(1262,15168348324),(1264,882774250803863572),(1265,382851601616109593),(1266,1010197459362812227416389943362),(1267,238713322386694149),(1268,68724644380689),(1269,35738289045529),(1270,139100905971886),(1272,2150190453584585897409895756611588),(1273,139103657705574),(1276,968388282382753937),(1277,140199880695953),(1278,130300517498940),(1279,69824827506758),(1280,9003029029246576050236),(1281,1139548160517644462),(1282,16980336855),(1283,92367298920488),(1284,468430990793498671),(1286,15089914069593136472110),(1287,127008157343913),(1291,140202430939289),(1293,569517103277352646072947966097),(1294,9372062950879570599996),(1296,7121298997547969659040),(1297,69827377856604),(1299,139103388999853),(1300,1121531563521515668),(1301,1134986279256334361),(1304,140754200477880),(1305,50583239294995),(1306,35738289143833),(1307,562985691710398489),(1308,139102718173331),(1309,9150242661430939549736),(1310,562985691106377760),(1311,69827377872990),(1312,8043699247229109936261),(1314,67626139820052),(1315,1787965337157812228),(1316,1148553159809441964),(1318,136905037201604),(1319,1153027620231151761),(1320,50583239565331),(1323,69824827531334),(1324,15503335559),(1325,22541666271249),(1326,563000535318700068),(1328,1062957276078612647),(1329,32947139699609123953328172),(1330,17114652841),(1331,81919790981188),(1332,1098981675520925860),(1333,9408965512754617868478),(1336,15053020596840490975298),(1337,414377898519330841),(1338,2040001),(1339,475423382946137693177195593753),(1340,563009333223923732),(1342,15503605935),(1343,68725651431484),(1344,563000536661000252),(1345,141303955308668),(1346,140202498285778),(1347,382843355278901268),(1348,9002839869819446468756),(1349,382835108740366361),(1350,8707709976289488437393),(1352,17181909173),(1353,981899629007347752),(1354,136905707995317),(1355,423388946870296637),(1356,140754200461528),(1357,140754468593833),(1358,869298094524989600),(1359,1148553160883396798),(1360,16980025497),(1361,76774685607772647488364680),(1362,1121513967375269952),(1363,121510330744965),(1364,1153061709319880876),(1365,2072789),(1366,120960776315013),(1368,16711852216),(1369,3837386660635610390535),(1371,869299194305118384),(1372,117111747281049),(1374,14905541226988472623148),(1377,999903580881313934),(1378,1144031964371345448),(1379,9224480056518695886995),(1380,16980148388),(1381,1745043),(1382,1139540462057037993),(1384,136903694426260),(1385,999887088206897294),(1386,7674777876553801015432),(1387,15168086149),(1389,68725181644832),(1391,16711868569),(1393,101167217918085),(1395,136905708208309),(1399,17114833085),(1400,1108004270018969747),(1401,118761685827731),(1402,88253983147315782721110020),(1403,314470321470415540720478142508),(1405,15089733919008555704326),(1407,17181548720),(1408,12953534641),(1409,13154754729),(1411,1126004373065261234),(1412,1679397),(1413,140754468946108),(1415,9408839378975272992903),(1419,1130537662727880868),(1422,1108016912322150575),(1423,135252078354585),(1426,12348547111),(1427,864760401983078424),(1429,9335151509363248554045),(1430,17114243225),(1432,135252883685542),(1433,16376414413),(1435,1139544861982810300),(1436,1153061708849987756),(1437,9445881518900173586611),(1438,118210453455014),(1439,12953518246),(1440,69827377872958),(1443,122105418783588687511167017),(1445,15503556774),(1446,1148555359906676908),(1447,382843355748802580),(1448,9445881522749001294014),(1449,752191854459879465),(1451,14942245541958624911366),(1455,14429888659),(1456,3173137230899041058820),(1457,1002751381052680664796064972806),(1460,6107603012),(1461,69825095966752),(1462,140204712845502),(1463,1148557008100319422),(1464,140754602934444),(1465,846779545021481100),(1466,1117015317564457080),(1467,981897982156210240),(1468,134155922415812),(1469,936845490254913669),(1470,9445881521099733975212),(1474,13745237663752),(1479,981897982156013608),(1480,37782916774043436552929324),(1484,118761685901510),(1486,9150521906049252991096),(1487,9335151509363248971948),(1488,69827176046639),(1489,815235105438089240),(1491,122060287959187),(1492,1098981675319459988),(1493,1153061705292939440),(1494,743151115872550920),(1495,130857723101233),(1498,572014883949469783),(1499,12148088980),(1500,170161456337575601869779096912309474443270),(1501,2150158270771006118239079124811820),(1503,68725651152941),(1504,68725651284027),(1505,9408965511654300860597),(1507,1004420927289540672),(1508,7121289990348714901657),(1509,84023517487858735846146057),(1510,382828510462550021),(1511,1135029716073300092),(1512,468400752277233669),(1513,124807321821349),(1514,184724061036560),(1515,626468994877572400713564594212),(1517,140754602811568),(1518,851279296895164548),(1520,69825297129531),(1521,2089213),(1522,1040453574143295654),(1523,8191282214715092369552),(1526,69827176292384),(1527,572025876515348512),(1528,108312969494662),(1529,414377896640176147),(1530,932354537024651418),(1531,15503909077),(1532,15503999151),(1533,9408708776786176376977),(1535,140754468700334),(1537,1144020420103487504),(1538,16912310364),(1540,122060220809414),(1541,127008023109777),(1543,140204243140801),(1544,626468994877572400713565511733),(1545,1139515171947372722),(1546,8117553797861740028052),(1547,140752992198832),(1548,14905446628855839596585),(1550,14631444613),(1551,238718270792957957),(1552,981902380337037398),(1553,4649056922773817245740),(1554,9408947493957323702462),(1555,122060220809369),(1556,463922444504342535),(1559,50583642480708),(1562,9150557956290641444984),(1563,12617949353),(1566,141304223694912),(1567,7231862348606625349765),(1568,1040450275608494216),(1569,136354073288824),(1570,113809185407112),(1571,101165808427141),(1572,563009333223759925),(1573,563017029335531597),(1574,14942434715137905098818),(1575,14610393321811133169730),(1576,7896021699202881994838),(1577,1004420928631717972),(1578,131400163115070),(1579,1004420928095387712),(1581,9150373282313747333240),(1582,50582702522385),(1583,67623992074276),(1584,140204711616537),(1585,1315079681783144452),(1586,972891882479747205),(1587,118761014304901),(1588,562985690770808864),(1589,1108004270019068111),(1591,563017029469773901),(1592,118761216065669),(1593,59927746158624),(1594,103912238317660),(1595,9445881521099733713071),(1596,936844940499099788),(1597,1121530462131085496),(1599,887308094182588581),(1600,722988416932649641539545645060),(1606,292766964148019217),(1607,828750302635262087),(1608,130304812490844),(1609,42374132388109497791028127430919815206),(1610,981897982155816976),(1611,563017030878896181),(1615,1035950524204638342),(1620,756689958543065128),(1621,382845004546236437),(1623,140751448678576),(1627,119860593467557),(1630,50780529785106249844572200),(1631,16980394148),(1634,7674638263316085088392),(1635,16577495204),(1640,1148554810687914168),(1641,626471413061253009550160543838),(1644,815243901531111464),(1645,136903963353236),(1646,139104933036216),(1649,382838957635182617),(1650,1121531563521794232),(1652,1035925232349929606),(1653,68725584355360),(1654,563000535318634528),(1658,1022438075987951764),(1659,8389304387),(1661,35735805804564),(1662,1153061707239112879),(1667,140203236540623),(1669,8523538499),(1674,140754468946140),(1675,572025878327337013),(1677,950367285595668612),(1679,140754468700353),(1682,140754602811582),(1684,140200685936800),(1685,15839436964),(1687,9445881522748867059900),(1688,136904097587413),(1689,864790645398552640),(1691,9002984002601856114836),(1693,1116976830227726456),(1694,17114800344),(1696,68725181546556),(1697,25692699171557777468342276),(1699,936862535100989575),(1701,14295908505),(1702,118761148940424),(1703,981897982155882520),(1704,10805297244),(1705,118761685901447),(1710,9445804952206936891567),(1712,134155922342052),(1714,1153061706366836926),(1716,562985691106394148),(1718,923334691372802184),(1721,16845881510),(1722,130855843766437),(1723,134156258173124),(1725,14965932064),(1726,1144053405720756248),(1730,135254628827351),(1731,118761014722696),(1732,117110136324243),(1733,1564844),(1734,124257968742564),(1735,118210252128422),(1736,118210252030003),(1738,17114833116),(1739,140204511707358),(1740,972895729361166471),(1742,37480611406061045989883948),(1743,2039961),(1744,9335178535360133562461),(1745,101167217803412),(1746,9335151509363718848605),(1747,563017029805056045),(1749,828750302635262097),(1750,563000534513369133),(1752,69825163092000),(1757,1139532215585275928),(1758,1071986467445186736),(1759,69827377872983),(1761,105561505751093),(1765,51682415419409),(1767,101165338624136),(1768,15503909030),(1770,936857587298738309),(1772,140754468602032),(1774,68726725247027),(1777,120960574963860),(1788,14610298740171107565634),(1789,12839492372788973043793),(1792,1022421581635739802),(1794,68725181661204),(1796,69827377684542),(1801,9445881521099197178046),(1804,15838257189),(1805,562996687028002841),(1806,1319612968828518444),(1807,9003074081739215569064),(1810,972883633122779284),(1811,554003234286264358),(1815,9076770979996205637767),(1817,32038674249289998237212676),(1818,468430992672546863),(1819,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134e42e885314c5 0x178c120856d0bfe 0x11242a88a230dc2 0x2e3c0a384ae8bff) (w 0x52c2b485ff08c6 0x144443140cf819e 0x2e2067c14b019e 0x33e067885b0bfa)) (q (w 0x17fe120807f14c5 0x17fe2ff80e909c5 0x1a6c4a18ca902f5 0x8c42ff881b0a3a) (w 0x15a42b9856d06e2 0x288c51f85e31682 0x144443185510d4a 0x217442980cf0326))) (q (q (w 0x1e6a067c4490296 0x295c25e88630916 0x135c0678859066e 0x1ab44ae40cf8892) (w 0x2164562809f008e 0x90436f885d10a6 0x112435286c30d8e 0x134e12084d28a23)) (q (w 0x118c5c7855b0c0d 0x215c0a5851109a6 0x1a9436186c7019e 0x2ae440d44d38892) (w 0x1db43df8bd5030e 0x163c356826507de 0x269c5c78a3f0b26 0x52c42e852b0ada)))) (q (q (q (w 0x1b1c12080cf10ae 0x99622486a50d86 0x134c42f85730b1d 0x26da132c44904ca) (w 0x206c0c387ff055a 0x215c25983ef09de 0x5c43ff44d3819e 0x43440d87d5030e)) (q (w 0x134c5c782130206 0x33c42b814b048e 0x23c40d42478326 0xf0c25c87ff030e) (w 0xa5c2f286310c66 0x91c19c83510d8a 0x15cc5f68a3f0bfa 0x112435280cf10ae))) (q (q (w 0x1f52047c2650a8e 0x194403b814701b6 0x24d409b8b8f0c9e 0x41c277810307de) (w 0x194406d41078a46 0x27206dc0fb0d4e 0x64c10987af06c2 0x266c42c421388a6)) (q (w 0x4ac0928065113e 0x1ffc0c3821301ba 0x51c06d87d502e2 0x152c047844d0996) (w 0x206c42e855310a6 0x9942a38193020e 0x36e0a580cf10ae 0x10d402b841513b5))))) (q (q (q (q (w 0x3741c2812b00ba 0x270c24084d30faa 0x2e3c25983ef113a 0x206c22486df01b6) (w 0x9942a38193020e 0x15e0a580cf10ae 0x2b14474809f0a05 0x112436f83a310b2)) (q (w 0x1454556805681b7 0x1df43c787db01b6 0x152c2a9808f0efe 0x217442982650a8e) (w 0x33c50380cf10ae 0x215c008885880af 0x36e55383fe811f 0x1cda083c0e907b9))) (q (q (w 0x23943de414b8a5a 0x1104428818b11de 0x12f442e885300ae 0x206a109c00510c6) (w 0x15c29188510312 0x9960878006848f 0x1be21b0c8510686 0x260a1f7c6111aba)) (q (w 0xffe28d89650c9e 0xb4a269c5851671 0x214443183431612 0x132469b80dd14ea) (w 0x215a281c5170cda 0x21441a1850303ee 0x218c1ff886514ea 0x1c3408ae683ef)))) (q (q (q (w 0xcf457b86ea8a07 0x154435289cd068a 0x14441b88a948a23 0x215c2a885930ada) (w 0x206c0c485030a2e 0x21940fb8007062a 0x216c431885307fe 0x118c53a88510002)) (q (w 0x14844e141f78d02 0x28a21ffc265062b 0x2a4c4db45038d06 0x214c52380650ffe) (w 0x2540c883bc8a23 0x165425280b10ffe 0x214c13d85111bf2 0x104229846310ba))) (q (q (w 0x6241d9805d0226 0x4ac53a88510686 0x43407d87d5024a 0x21440c4831501ba) (w 0x14943b440b194ea 0xffc42c80b11036 0x2b42058c1f710c6 0x140a18ac11b0e22)) (q (w 0xc5440d8a770cde 0x218c1dec55114ea 0x21621ffc0b110ae 0x40400344538576) (w 0x1c1a188fe8a07 0x37422941018202 0x7dc058885707fe 0x218c2a881008163)))))) (q (q (q (q (q (w 0x40606e8a7510a2 0x406080810310ad 0x7de635857d171d 0x160c285841b19b1) (w 0x386c0038d85171e 0x40440d80b110c6 0xffe3408a7510a2 0x132434081f71a61)) (q (w 0x7de1ff88570162 0x215a1ffc9b1000d 0x106e06e84530ed6 0x53e0c0814f02fd) (w 0x3ec3ea80a9073e 0x106c5c78587021a 0x2a606e845310ae 0xdcc3da84051b7d))) (q (q (w 0x21941328a371b62 0x216422988570152 0x374000885b10a6 0x2a653a88510312) (w 0x2a427c86cf03ed 0x2c443181011036 0x2e3c2a08b988153 0x146c34081019b0a)) (q (w 0x160c5c741f78162 0xaf615e80068837 0x14dc5c784930e81 0x31ec27844938162) (w 0x148400382ff0cda 0x227c07287b48a23 0x152c2a9895d089a 0x1cfc51b837306ea)))) (q (q (q (w 0x2174429858710ca 0x21440c484830686 0x2ab43ea452594ea 0x154c226872b0082) (w 0x4942c980df01ca 0x214c0c4852519d6 0x29d4428856910ba 0x2eec16745258906)) (q (w 0xebc1d9825b0f6a 0x1b3e33689388bff 0x206a370c54b0b25 0x13c426685250d9e) (w 0x132c5c788590cda 0x124c288852109e2 0x2a405888630cda 0xef442b449383ee))) (q (q (w 0xef605488630926 0x215c2a380a919b5 0x4da249c8630aa2 0x60c043881b0a4e) (w 0x62440d818b0ffe 0x13c60548a7510a2 0x2c7456286b70e01 0xae40dc85930736)) (q (w 0x114c53b866f05fe 0x6e6341881b14ea 0x6e442b866d0769 0x6e442b4453862a) (w 0x2e3c18a84530a42 0x12b44858d248373 0x164a18ac60f0e12 0x13c40dc8315158a))))) (q (q (q (q (w 0x2a40fb83bd0926 0x3492054c8630162 0x43c19440b18e12 0x6e63258b16821f) (w 0x22d20fbc39f12f5 0x1a18ac8d71556 0x8dc62f430f861e 0xd0463983b3192e)) (q (w 0xd9e1b380068653 0x1a0dfc1bf000d 0xb8c00343bd91e6 0xb9e173800685c7) (w 0x1a170c2e1000d 0xb9400342ff85fe 0xb7616e800685cb 0x1a229c679000d))) (q (q (w 0x3e4003410b8216 0x3d607a800681f3 0x1a07ec0fd000d 0x4440034105820a) (w 0xb6616c80068223 0x1a249c66f000d 0x19ec00344f18cea 0xbee17d80068a23)) (q (w 0x1a17ec2fd000d 0x6ec00342b98572 0x7060e080068377 0xc7a0e2c1c5000d) (w 0xb140e3431f858a 0xb5616a8006838f 0x1a16dc2db000d 0x29a4003436b86d6)))) (q (q (q (w 0x19be3e780068a4b 0x1a33ac811000d 0x2a44003435586aa 0x19ee59680068cf3) (w 0x1a367ca89000d 0x2d7c00346e393da 0x1c865d480068e23 0x1a391c941000d)) (q (w 0x2b8c00347378ffa 0x1d0641c80068e7f 0x1a3a7c2c5121d 0xb1468d47539b12) (w 0x1df65db80068ed3 0x1a3bfcda3000d 0xb1463f479393f6 0x1e9e58f80068f37))) (q (q (w 0x1a3d6cd7d000d 0x34cc00347af9542 0x1ee65d180068f63 0x1a2c8c591000d) (w 0x1eec00347bf986e 0x1f061628e1e8f77 0x1a3e3ca27000d 0x26a400347cf95ae)) (q (w 0x1f664b680068fa3 0x1a019c2c50065 0xb141304207840e 0x1f865e1800684c3) (w 0x1a3f5c2c517b9 0xb1429841b38366 0x1fde60a80068a63 0x10723fec2c512a1))))))) (q (q (q (q (q (q (w 0x94c003441d858a 0x5be0b7800684a7 0x1aea175c2eb000d 0x2b9c00342c5858a) (w 0x23604680068d77 0x1a400cc51000d 0x5ac00341fd83fa 0x111e223800682d7)) (q (w 0x1a215c42b000d 0x58c00343a18742 0x1e087800682c7 0x8c087c9e309c1) (w 0x26d41694025804a 0xf0431a480581d6 0x196c52643c186a2 0x2a9231acb0b0bd2))) (q (q (w 0x39460f48118746 0x58c0be8354903b 0x5f655685b482c7 0x16d6264851511e9) (w 0x303a411c2fd05cd 0x298a41cc8bd18a6 0x1b1434c85530a96 0xda41dc6a50d8e)) (q (w 0x6ac1a381ef0476 0x12e002804a907f 0xb8e324865905c5 0x4de03b851d026d) (w 0x114607f80f308a1 0x211e154870d11f5 0x213e0c983391539 0x231a42fc24d038d)))) (q (q (q (w 0x179a433c3430ac6 0x1b1c64b85e788de 0x2fb44ae48698686 0x21be0dd85a690db) (w 0x21c638682970799 0x2312439cc1d0879 0x11e413048779b3e 0x17ac04a82a50b4e)) (q (w 0x1dc6e742619ada 0xb840e282bd0fe2 0xce4229850305ba 0x6ec281877e85bb) (w 0x4d4050880090f3 0x65425c8087018e 0xecc13d82891016 0x21ee43c885905ba))) (q (q (w 0x36aa06bc50301ad 0x35c400487f8306 0x202a06bc87b10fe 0x216416e80d7056e) (w 0x323c3f840d790f2 0xd7415e8207038a 0x220c2298503077a 0x35c441819701ae)) (q (w 0x85c2f388cc81af 0xe4c344805285bb 0x12d2029c70d032e 0x14c44143bd8606) (w 0xe4c1a889ac896b 0x12946e545e78e1a 0xb5e16b86371016 0x12dc6b2857f1841))))) (q (q (q (q (w 0x1ae41a88b069003 0xe342f38b01057e 0x3742fd88b08bcf 0x61c1bd89210b26) (w 0x1ae641388591016 0x26e419c89fd0781 0xe343868a4f1002 0x33f42b482970d72)) (q (w 0x184437c86a30cba 0x1a241c6870d0bce 0x89c3088aa9118e 0x220c25a870d0bce) (w 0x184459d88c2852f 0x1a2414b884706a2 0xa5e441870d071a 0x10f21e0c8671105))) (q (q (w 0xfd407b81ff0a46 0x179e31f86c4896b 0x132c23a84ad0d29 0xfd427784b501ee) (w 0xb144e240f79a96 0xb161fa8083005e 0x113e2278821083d 0x2ccc03c8d4d0031)) (q (w 0x1984265876907ca 0x19dc2768aad0d4e 0x12b425344b587ea 0x133434a876907ca) (w 0x12b41d244a787ea 0x61c4e543a58032 0x1fd421984b9003a 0x271406e80fb07c6)))) (q (q (q (w 0xe942a380f7094e 0xfd425a85610ab6 0x10cc16288728867 0xb161fa84b50ab6) (w 0x1a541d287cf08ad 0x270c4e283b50cc2 0xb140d9867704ca 0xc4440b41b387ea)) (q (w 0x61c4058c950ed6 0x1dac1888832858b 0xb1616288271a9e 0x132c1d2c2650e3d) (w 0x165a1dac0f71a9e 0xb1628a80f7058a 0x3254219c2650fed 0xed61fa83b5030e))) (q (q (w 0x27c2ed869f10a9 0x205c06e86a50d32 0x132c2a9876b1bc6 0x325440a8c290a56) (w 0x61c407880b101a 0xed4290800b0b1a 0x20ea25ac5150a8e 0x1a9434c85db0d3e)) (q (w 0x378c06e876b1066 0x20a42a9854b0996 0x12d4418882b1a9e 0x91c2c6800b076a) (w 0xb142a3852101ee 0x129425c84b3095a 0x1dac41942478366 0x209c6a785950ae2)))))) (q (q (q (q (q (w 0x202c2b88816896b 0x16543b58ac506f6 0x151c2658de301ba 0x12e41628247096a) (w 0x145425284b3095a 0x168a123c0f70366 0x307401a89dd10be 0x12cc1fa8677048e)) (q (w 0xf943c04247895a 0x12cc60e80190036 0x151c1238433095a 0x12940d983f5058a) (w 0x2aac25684b30972 0xe40e38264848f 0xb162cb85471bc6 0x378c1da8039038d))) (q (q (w 0x195c1628a230a8e 0x17a431080750b8e 0x35dc29e80c30bca 0x91c2ce87a50f06) (w 0x12941fa867709ae 0x109c25684b30972 0x283c0d940758366 0x25cc441424780ea)) (q (w 0x187440f42c58ae2 0xb142ca818307aa 0x18b436f84ad094a 0xce43528c970c52) (w 0x1a7a162c5e5006e 0x220a16bc2d710ea 0x191416b85710602 0x374162893305a2)))) (q (q (q (w 0x151c2a9854b1bc6 0x3dc5118037192e 0x2c28a824703ce 0x6ec0d481b30a42) (w 0x18b42f286a500ea 0x1012162c6290c42 0x61c06e880d0bb6 0x36fc2a3859519ea)) (q (w 0x1bf216bc3110ae2 0xb5c40581871af6 0x176a16bc65b0d26 0x101467a83b581ba) (w 0x20a41888dbf0ab6 0xd434982d7104e 0x3dc33b82c50b46 0x12cc25c84a50a2a))) (q (q (w 0x2c12383f5095a 0x6ec0d481b30a42 0x1dac5bb42c580ea 0x3742fd42d78602) (w 0xd0c4f083d58eca 0x12b425982d7084f 0x1d40dd81a907ea 0xb5e26b82c50186)) (q (w 0xb4a213c3f5084d 0x2a145bb43d587aa 0x5e38680168867 0x5c5bb855b0865) (w 0x12cc21383d50672 0x1d40dd81a9095a 0xb5c26b82c50186 0xb164d286f8802f))))) (q (q (q (q (w 0x288c2cb830d1065 0xb5e07b87870a8e 0x24ca186c5690df9 0x27842ca83010c3a) (w 0x156c6f180dd061a 0x18a410882c505ae 0xd42f2862d0c42 0x331c4ee85a70cb6)) (q (w 0x12b425984a5002e 0x1d458181e70862 0x5e0d9824707ea 0x2aac123ca2b1061) (w 0x21bc60885a285af 0xfd433b85e91592 0x15c43b588e2861b 0x151c18688c70246))) (q (q (w 0x12cc25285970b2a 0x5c16b8075095a 0x3dc0d985150972 0x13342658694802f) (w 0x12cc256801700eb 0xc3603c8d46802f 0xd4c119443188ae 0xaa43868afe86a7)) (q (w 0xf1e1e382ee896b 0x13b64bd861f14d5 0x13be21b805105ed 0x128c35080ab0465) (w 0x169a055c60f0b0e 0x1c02251c5ed0382 0x18544d28b7d0c3e 0x1954612458d90ca)))) (q (q (q (w 0x129e26584a68bf7 0x109c1a181a90acd 0x20c4272854707ea 0x132e07b81b31556) (w 0x156c38684b511b9 0x185615480f70dbe 0x15c42c981830a31 0x24cc15486151066)) (q (w 0x2aac41884cb103e 0x6cc28a80f7104e 0x213a28cc1e70a8e 0xaa435286c70602) (w 0x60c50d82468c2b 0x231c2b883c90b26 0x9a1e4c2a90c2a 0x30c1c28301198e))) (q (q (w 0x145407b84d70792 0xfd458180170366 0x1b2c19c8baa804f 0x48a1e4c70d0552) (w 0x2f6c2f283c90ab6 0x9c38684b50c72 0x9e1548547002e 0x5c01385e91599)) (q (w 0xa4c37f8436804f 0x1c5c31c862f0406 0x298410082ee8407 0x183c2b080348793) (w 0x26942ad83c90c66 0x169c32a86630406 0x5c33b85a31aee 0x9c2b183f51606)))))))) (q (q (q (q (q (q (q (w 0x1fa2101c1b30a42 0x1b0c091830d1596 0xf262a386a30a76 0x156c091842716ed) (w 0x167c33b8ac70862 0x6f427281a90792 0x9c10185e50bd6 0xfd40d980170ac6)) (q (w 0x231c004888c8793 0x1a240618a23096b 0x151c28a84d70792 0x9c2b185190366) (w 0x2fd2013c2030bca 0xfc21b815702ba 0xc3456583e70106 0x5742ad803482bb))) (q (q (w 0x9c4ee84eb1b16 0xfd458182030bd6 0x2d32013c0170366 0x156c01a860f0b0e) (w 0x2b52101c65b02bb 0x205c6018acb09b2 0x156c20480350aee 0x2194464888f103a)) (q (w 0x288c6ee8c490406 0xf9a101c547180a 0x5c42ad8acb1482 0x22340c18247055a) (w 0x151c2b880090b26 0xc340ae88e2861b 0x14540058203118e 0x353a0aec65b0a42)))) (q (q (q (w 0x1c342ad86f90c1e 0x288c40f88330726 0x17b40ae84cb1062 0x27742d3865b0bca) (w 0xfd466389311592 0x3dc0138547002e 0xe141e3415d8366 0x19543318ce90e2e)) (q (w 0x80e2d186330c5e 0x15c462282d70b25 0x80c2f28a23118e 0x14c433b840f0932) (w 0x71c01884370026 0x9c28a801707ea 0x30c2a3852101ee 0x2a9c0d984d702ba))) (q (q (w 0x80e013815d038e 0x1c0418f865f05e1 0x5424c84970a72 0x80c4d286890ab6) (w 0x4c0188437089e 0x14541fa8677038e 0x6cc29080f7002e 0xbc2101c02702ba)) (q (w 0xb5e38686f3063e 0x198c16b8b310e2d 0x25fc2d186390caa 0x14f42f682431aea) (w 0xfd433b8203044e 0x6cc29080f7002e 0x9e2b1802702ba 0x9ac2fe83530dd5))))) (q (q (q (q (w 0x168c31c862f0cb6 0x288c36385e50672 0x20c20aec5470d4a 0x5762a3815d096a) (w 0x238c2d38c910e41 0x128c2a3815d0186 0x17f45d7415d8e2e 0xae4555815c8407)) (q (w 0x3dc33b84d70462 0x13ac00b85210a2a 0x5761fa80270366 0x2b2c05585d90fd1) (w 0x1a8c29d86c30246 0x151c33b87e10f9e 0x269415c81b309ca 0x9c34483f50946))) (q (q (w 0x179400b815d0dde 0x57c0b1426b8bd6 0x20540c485930ad2 0x56436582b71062) (w 0x167c2c687210672 0x1a2436f826b0cb6 0x1bbc275877d0946 0x6cc2a3802702ba)) (q (w 0x179433b83f501ee 0x167c172415f8bd6 0x2234365826b0672 0x8c415c85e502be) (w 0x9c0ae86ef09d6 0x57e33b81b30a8e 0x15842ad861b0069 0x57c2d1865b0b22)))) (q (q (q (w 0x1a241fa84a30cee 0x10ca013c15d004e 0x2b0a0aec41108c2 0x107c1f18c9f0936) (w 0x5761cf8a6502ba 0x327c24d857715a5 0x176401a837b07c6 0x196c33184ed0b1a)) (q (w 0x71c3d289dd0b4e 0x14541fa89e102ba 0x6cc27380dd004e 0x5761cf86890dbe) (w 0xd41568199123d 0x228c2768815063e 0x27742d3837b0cb6 0x3dc1fa81c710c6))) (q (q (w 0xe7c34481b30a42 0x10c4091415f8dde 0xfd40af8acb0ed6 0x3740ae80170dde) (w 0x620aec1b30852 0x1dac40f87f50f6e 0x57441889e11596 0x1bbc06e80f707ea)) (q (w 0x71c01a89dc82bb 0x10cc29c8d290afe 0x9c09589e10306 0xfd421b805d09ce) (w 0x1a240ae80ab0c16 0x3dc0d980dd002e 0x15140a6893e806b 0x48a0a6c6b70afe)))))) (q (q (q (q (q (w 0x1bbc01a815d0156 0x6cc273814d002e 0x107201ac689004e 0xd4599893117a6) (w 0x9c00b83f50cee 0x183c2fd4035873e 0x10dc00a80ab993e 0xbc3d2893113ba)) (q (w 0x53401a80130072 0x9c00b851507ea 0xbe1cf81b309ce 0x90c6ba82d70c71) (w 0x17b42d185a70cc6 0x3dc1fa86771606 0x1a2400b81b30a42 0x1764277402f805e))) (q (q (w 0x2ae055841e806b 0x720a6c70d18ed 0xb420aec7f5170a 0x1740ae415f8dee) (w 0x3ec1f18437016a 0x71c06e801701ee 0x19dc1fa85a30bda 0x220a05ac9dd0072)) (q (w 0x57c46384270abe 0x76403c84370802 0x17a42f681c7016a 0x168c0d480390186) (w 0xfd433b84d713ba 0xbc27380dd002e 0xd205ac1b30a2a 0x109c3f888830716)))) (q (q (q (w 0x139c00b88c701f6 0x2f5c01c86630caa 0xfd40d481b30a2a 0x57605a859f004e) (w 0xdc46ba8bd3038d 0x15c437486ed0bfa 0x5c168863f02ba 0xe40d480b501ba)) (q (w 0xbe26b802f0186 0xf9c0aecd8b0069 0x434331865501f6 0x2d401785a70bda) (w 0x1dda017c01707ea 0xd1c22684050f16 0xdc2e7854b0aa6 0x22fc42c88cd1446))) (q (q (w 0x2c4ff88c1118e 0x327c24c8b4d0186 0x4c01884370802 0x17a42f684830e62) (w 0x1d425381bd0bca 0x2ccc32b865d0976 0x33d46f189dd0b46 0xfd433b84d7005e)) (q (w 0x5c0d985210a2a 0x5741f2400b804e 0x378c3e78657099a 0x128c013801719ea) (w 0x99400582b907ea 0x128c0ae400b8016 0x277433183f5198e 0x33d40ac8752802f))))) (q (q (q (q (w 0x9e453844701fa 0x9c0888c7505c9 0x169c2f286630cee 0x148400580170f02) (w 0x277433083f50366 0x246c0c3899c802f 0x18a440982c511c2 0x5c25284b90c42)) (q (w 0x331c4ee85a70cb6 0x148400588c509ae 0xfd425181b30a2a 0x310c03a83a4802f) (w 0x148400584b3095a 0x316c4d540278366 0x23846c58acb0b22 0x245c0c485930ae2))) (q (q (w 0x135c48d85470b92 0xae428a8521118a 0x13340ae88a6805f 0xae41328de30cae) (w 0x7142908027005e 0x6cc00584a3002e 0xb6c36d401787ea 0x19842b186771bc6)) (q (w 0x17a456485a30cb6 0xfd433b801711be 0x5e0d985210016 0x2352013c5e51891) (w 0x1c3452486f90a6e 0x2b2c5ce402f870e 0x12940c38813055a 0x23842b8858f0b26)))) (q (q (q (w 0x17b4013888b005e 0x24c44ee85a70cb6 0x135c48d83f5198e 0x237c2a38515118a) (w 0x6cc290800b0ac6 0x29040e34027802e 0x61c40988f1055a 0x36c44358c430306)) (q (w 0x61c0628812805f 0x92c2c984a10306 0x21ac01782431aea 0x15c42ad85611886) (w 0x21aa017c54711c2 0xbc2ad85610f6e 0x145446284d71236 0x6cc290800b002e))) (q (q (w 0x297448b402f804e 0x237c01381a9005e 0x2c26b85470ac6 0x9e00b81b30a42) (w 0x378c67a8b3300e9 0xbe01383f50cee 0x2e7203ac0fb1739 0x1d603a8de3099a)) (q (w 0xf5431f86611401 0x5c1fa8677059a 0x135c48b80170686 0x168a05ac1b30016) (w 0x2d446f85e917ae 0x148400583f50cee 0x6a401380170366 0x3f6389874a8187))))))) (q (q (q (q (q (q (w 0xc041e6815b07a5 0x2bfc2538de3070a 0xfd45818017004e 0x44606182a9037a) (w 0x56615486231441 0x5a47008b330139 0x276c21b409d828a 0x8cc05382790c4a)) (q (w 0x5640fc83c3013a 0x38241b8819302e2 0x238424e88a71476 0x6f415481110e1a) (w 0x145446281e71606 0x9c06180fd11be 0x1484005867707ea 0x51c0b4409d8366))) (q (q (w 0x29e01a8c430326 0xe3407ec3b904e9 0x12744538ab7014e 0x195412187eb0a62) (w 0xe2c2f685a30cc6 0x9c04e81c70a7a 0x5c061867707ea 0x2760d985210016)) (q (w 0x327c52489ff11c1 0x12b439884370802 0x33d401786570976 0xe40e180311bc6) (w 0xfd4061809d0026 0x1454290800b118a 0x4aa009c0270366 0xbe01a84b90e32)))) (q (q (q (w 0x204c25c82ad00e9 0x2c26b891b030e 0xd601381b30a42 0x4344538385005d) (w 0xbe43080dd01f6 0xba01cc3870df1 0x331c26b891b006a 0x33d42d385ed0cc6)) (q (w 0x9c1fa801313ba 0xbe00581b30a42 0xbc01ac947122d 0x2b2446f801709ae) (w 0x17940d985210016 0x277467a80dd0b4e 0xbe01383f50026 0x237c00b84d70069))) (q (q (w 0x6cc290800b1592 0x33d406e85a70bca 0x9c1fa801313ba 0x11424e88f8802f) (w 0x14841c2830105de 0x198c663800b0366 0x169c2f6802713ba 0xbc15483f50026)) (q (w 0xa5457d4013802e 0x8ec09f4017885e 0xdc23788530346 0x281a013c6a50d8e) (w 0x4c047402f8096 0xba01ac4f90b62 0x6a405a40459b7e 0xd0c1b085110e42))))) (q (q (q (q (w 0x130c42b80270672 0x1b9c01a84ff097a 0x382401783a3008a 0x1e5c1bb4027805e) (w 0x6fc172402f93ca 0x704172403586ce 0x8ec5f7886c808b 0x16dc1d985530a96)) (q (w 0xd0c4e68c970312 0x15f420d40758d4a 0x2763878834811f 0x13da053c6830d75) (w 0x2a5c37640b58676 0x215c35285e30aa2 0x2dac2ac40c38026 0xce41a083a719a6))) (q (q (w 0x2174244821e81f7 0x8dc719411190a6 0x444374863f059a 0x2dac2ca84670766) (w 0x4c42b8be110ba 0x10fc45b808e8223 0x2164431836d1092 0x23e00988570096)) (q (w 0x8640f2812f1c5d 0x77c6548948825f 0x26fc6b9812f0146 0x23c36d83890cba) (w 0x2014088818b0ffe 0xdd434787af01f6 0x63c5f0886306e2 0x215c2d7804b10b2)))) (q (q (q (w 0x1ffa07dc8530026 0xce41d7818b011e 0x3ec37686a30db6 0x17a4431881b031e) (w 0x30e06188630ce2 0xcdc01380a910c1 0x218a013c01310b2 0x30c00988570f92)) (q (w 0x8d402d8b9e8153 0x17a433885fd15ee 0x12942338b6b17c2 0x215c29a81890b2a) (w 0x1a3c1b888530026 0x30c08d83a3004e 0xdaa013c0a9013a 0x334c31f83390dba))) (q (q (w 0x25544f5405b8dd2 0x119c02d8af7004e 0x19c4429818916d6 0x30c0548be10bd2) (w 0x2142013c01310ae 0x215c013805b819e 0x32f406440278026 0x2c3c3ea40a980de)) (q (w 0xa8405480910126 0x2a62c2824f0732 0x1ffc054821310b1 0x60c0c4818b1036) (w 0x15442c78593094a 0x21444328d9510c6 0x4c42b80270892 0xdac07485fe804f)))))) (q (q (q (q (q (w 0x42c0b640a98672 0x1f2442b40c38122 0x1cf470240cf8026 0x12f40678229042a) (w 0x4c42b88590096 0x2cdc5c740fb90a2 0x2ffc42482630c3e 0x3ec6e880b904e2)) (q (w 0x16742e0867100ae 0x31c2088c02710b6 0x11cc313412f983a 0x2bcc09787d5082e) (w 0x104c05c868b0b3a 0x33c0888862825f 0x2144097851d1036 0x9c42d805701f6))) (q (q (w 0x15c07d8413090a 0x29ca013c02710b6 0x43a067c0e90d82 0x168c2d283e90352) (w 0x1fe41d740fb81d2 0x2e8412c8e26821f 0x206c06887fe8223 0x288a068c1890316)) (q (w 0x1a942a884ab08e2 0xec410186ea825f 0x1acc599860282b3 0x56e338865b0cba) (w 0x12a43ff8191011d 0x1b6c19c83b3043e 0x19c41b9868f02b6 0x34409788630bd2)))) (q (q (q (w 0x9c2b4856d0ae6 0x4c42b805710a2 0x562047c85d10a6 0x129404783af1656) (w 0x4bc43185e90ce2 0x15a42b6857301a2 0x215c02b8851004e 0x23e42e88530026)) (q (w 0x309a0acc65302b5 0xdac40d87c10cc2 0x56436d80a906da 0x17a404785970a9e) (w 0x34409788630ce2 0x15c428856d0ae6 0x4c42b885310ba 0x169202bc0270ad2))) (q (q (w 0x273c2a0408f97e2 0x16a40188439087a 0xfe426786610c9e 0x2a44a183e48153) (w 0x240c013856909a2 0x15c43280270ad2 0x4be6ca88628153 0x215c432815981e2)) (q (w 0x15c22488510026 0x56e054851d1036 0x218c2558ced02e9 0x15a4429885d0a66) (w 0x215c224885110ca 0x56c243858b0026 0x62427c801f07f2 0x206c02b844910a2))))) (q (q (q (q (w 0x56e01380a90a3a 0x38407383810fa9 0x15e41ee8711185e 0x215c429885d020e) (w 0x4ba083c4f90026 0x21942c5810711de 0x21440c4801310ae 0x147440d80570892)) (q (w 0x15e2083c0270152 0x41c2cb85490a9e 0x13e4013885310ba 0x15c22488510312) (w 0x4c42b851d1036 0x562083c15b0152 0x4c42b8865090e 0x206c02b844910a2))) (q (q (w 0x41c01380a90a3a 0x21c25c888880af 0x8b440d87ff0542 0x164407881830316) (w 0xac25188ef0956 0x8a42a884bd0b5e 0x215c025821507d2 0x216a015c8590026)) (q (w 0x2144114802b0472 0x2b142b7856b0892 0x216402580270ae2 0x9e009885700ae) (w 0x15e34784d10a25 0x36b2054c7371b15 0x39c39741078c7e 0x4be26d84df08ca)))) (q (q (q (w 0x71401f816105c9 0x177422982b90faa 0x4c42b80dd01d2 0x11941ee403f804e) (w 0x10a401f415989c6 0x30242868423082a 0x4bc25d81590d1e 0x164c42c85690ae6)) (q (w 0x2174004859716d6 0x215c0c480270a8e 0xbf433a403f8026 0x27341a184530a06) (w 0x1a3c080856510c6 0x40601385470a3a 0xd1451188ef08bd 0x27c1888be1139a))) (q (q (w 0x40442c8ac50096 0x151c009885710ba 0xfc40d86df004e 0x52a080c767007f) (w 0x2e3a097c4870686 0x218c2ae856504ee 0x165c2c98853025e 0x40406880270a8e)) (q (w 0xb92097c03f10ca 0x7041f4814b94ce 0x95c1aa85910946 0x33b45e084910eee) (w 0xae43a088630956 0x165c243812f08a6 0x217408080d10b26 0x2194013854710a6))))))))) (q (q (q (q (q (q (q (q (w 0x9e0098857007e 0x216c47284410055 0x12c25e82290472 0x4c42b802710b2) (w 0x215c02d803f10ca 0x1e6402540278026 0xfe18b80268057 0x16e4f3872705d1)) (q (w 0x178a068c10d01b5 0x442e187bf0672 0x1a9411c800b104a 0xcca06dc8331062) (w 0x36e27c80db1556 0x4060ef839b1b1d 0x3bc2d7872d0471 0x1fc5338720825f))) (q (q (w 0x1804229845f0382 0xd0c19e83451b16 0x178c5118b410672 0x20ac09788290aa2) (w 0x1a941c5881f06e2 0x4bc0058824825f 0x4be3df80268017 0x2e005839f1065)) (q (w 0x23220adc55114f1 0x25220aec8bd000a 0x57e0c783bf08fa 0x58640480051015) (w 0x1c3c2d2865b0da9 0x1f343cd41638bd2 0x435781630c6a 0x79c19c870f0cd2)))) (q (q (q (w 0x5d6559805a82c7 0x3a445885630e9d 0x1a4443b81e7104e 0x6cc0b182d28367) (w 0x13a41af88b0837b 0x17a404e85a70a8e 0x58c0d981bd0352 0x79c38786691532)) (q (w 0x9a04ec70f0cf2 0x32dc52641638376 0x196c3598897197e 0x33720d9c5e90e1e) (w 0x293465786550402 0x1c3c23c84751592 0x157461041bb8bd2 0x6cc68a81bb1536))) (q (q (w 0x27604e80270e1e 0x1b608c800300d9 0x10d206bc2fd01ad 0x84401341b3983a) (w 0x4140e282068377 0xaf422982e0837b 0x11dc21a40f581ea 0x198c170420188f6)) (q (w 0x85402542038c9a 0x1e4c66285908423 0x18ac2d14213885a 0x5ac1f08bc9079e) (w 0x65c64784530382 0x3d4103830f0406 0x22e207ac1bd061e 0xd7407a416b8026))))) (q (q (q (q (w 0x6f626388b881eb 0x3d2101c5cf0021 0x83401340f58a06 0x83630685cc840f) (w 0x132449e803b0a81 0xa0c3bb403b882a 0x28341d783b306e6 0x123c24642158d92)) (q (w 0x8de1cf83fe843f 0x5fc11380a103c9 0x8ee1cf8585087e 0x28c13384b70189) (w 0x444128561000e 0x353c04a823b104e 0xae417b81410e92 0x20bc2e1839f0d12))) (q (q (w 0x1fec11b872305f6 0x6240c1818b0cf6 0x1b3a11bc239018b 0x1446c582f30c92) (w 0x1eea028c2b909fa 0x4d401882e30f4e 0x41617e8183020a 0x7211dc2fd1b55)) (q (w 0x7f411d80510bba 0x60c0c58503026a 0x209a00ec10505fa 0x2a4173405181b6) (w 0x4160c487fa81b7 0x14206dc68f01b5 0x7411b80db0312 0x20bc05483fe81b7)))) (q (q (q (w 0x2a600e80db0312 0x11e412a80bd04a5 0x353c0b681bf08fe 0xd9c04987b90fea) (w 0x10fc02a80a5028e 0x363c388817f02f6 0xe9c47440bd8572 0x1a942a386c701b7)) (q (w 0x209406d85e282db 0x4043fa40db8d4a 0x5b406d800701a2 0x15f42c18d4f012a) (w 0x62c08280bd0ad2 0x20cc0c182b90016 0xbfc41780510e22 0x1e11b801d0152))) (q (q (w 0x353c06182690fe9 0xdac38885831b76 0xa9412a400b940a 0xdac10c82d90be2) (w 0xbaa05ec093044e 0x36ec052817902a6 0x414005843f017a 0x1440c182b90316)) (q (w 0x20bc11b8007011a 0x62405482ff003a 0x2e2b18356800f 0x23c00ec671125d) (w 0x1461f386710bd2 0x1fa2047c52d0dc1 0xc6466e405180a2 0x12c4ba40a9804e)))))) (q (q (q (q (q (w 0x30e0258314817b 0x7da068c2650855 0x62c08240db8d12 0x54e32c81a6820b) (w 0x9a20b6c19902e1 0x178402541718322 0x69e1c8887082f3 0x12a0a6c3910299)) (q (w 0x31bc02541bf9242 0x65e0cb85b883ef 0x117a0fec68709a5 0x19c46b042198baa) (w 0x8ee1a187d8846f 0x1f92125c4410095 0x1754531424f8bae 0x95628e858884a7))) (q (q (w 0x742088c25d0221 0x1a942db41d18d0a 0x9a61b7804a84cb 0x9a012c0e70049) (w 0xa6c013426b863a 0x9e614e802684eb 0x9a14dc29f004d 0xa3c01341b5836a)) (q (w 0xa761538026851f 0x9a14fc2a9004d 0xc0401342a78612 0xaae15580268553) (w 0x9a149c293004d 0x21401342918522 0x2260448026810b 0x9a045c08b004d)))) (q (q (q (w 0xc1c013407980f2 0xb1617d8026857b 0x9a0e9c1d3004d 0x6dc01341db83b6) (w 0x20e0418026836f 0x9a0fcc1f9004d 0x7640134205840a 0x826104802683b3)) (q (w 0x9a107c20f004d 0x79c0f240278416 0x71e0f381c683cb 0xc7a105c1e7055d) (w 0x265460441e783ce 0x1a2c2e387ef0bfa 0xf8c02883e70f06 0xb2c2c042af87ca))) (q (q (w 0x1a643fa81dd14e6 0x15a428e85510bc6 0x1f4c3478c090a1e 0x1a941f283e307ae) (w 0x1f5c15787f300a2 0x7ec3f742af8026 0xabe1f283e3055e 0xb5e22981630b51)) (q (w 0x71a16dc0130fad 0x19ac52685a9049a 0xb8614f820e849b 0x1a0428f826b0d39) (w 0x8a43ee42e38cd6 0xbee0ed85ca85cf 0x1baa180c08b0871 0x2202183c6011c6a))))) (q (q (q (q (w 0xe14510430981ee 0x74c173830d833a 0x22c0dd820f036e 0xf9c1f0805105ae) (w 0xabc3f8430f8fae 0x229c0fc8ab08623 0xfc14f830e862b 0x173c01fc2290fba)) (q (w 0x14415787f10022 0x1fc2187c0f70fae 0xc5e15781630406 0x7ee00881fb0fe1) (w 0x3dc3eb830f062d 0xf9c1f1806b0fe6 0xf8c1f281fa861f 0x7ec2e782d683f7))) (q (q (w 0xf8c03587f307c2 0x188401c41fb87ce 0x1f7432585ed0c52 0x16a42d38cc7086e) (w 0x1442e7808b0452 0xf8c03587f307c2 0xe60fd830f07ce 0xe4035c0110621)) (q (w 0xe407b87d68073 0x7ee1c683bc8073 0xc3e3448b3b05dd 0xc5e1f383e105ad) (w 0xc663c18a230fdd 0x173c2d187f30bca 0xabc3f880110aa2 0x1441f1831708a6)))) (q (q (q (w 0x4c3eb83e707c2 0x1f5c1738050862f 0x1fba173c3170026 0xce40cb40398072) (w 0x1fcc1738039139a 0x4c3eb85510b9e 0x4c3eb806b00a2 0x1ae34682fa8073)) (q (w 0x4c3eb803f00a1 0xc0201cc039062e 0x229c29383e107c6 0x149c453403f8072) (w 0xf9c12642e78072 0xe445383e1007e 0xb9c01c88a7014e 0xf2c0e983508073))) (q (q (w 0xfe154838b05da 0x3342053c5db08a9 0xa5402d424d8cfa 0x306416e87a885cf) (w 0x215406f8727148e 0x5c14a89e70fc6 0xa9c51840178686 0xb0c3fa42dd8d06)) (q (w 0x1f5c15787f10072 0xbfc51842fb8026 0x9340bc87ee8603 0x62417d849305fe) (w 0xe43fa8a750fba 0x1a0c17d83008073 0x19bc0f28314849b 0x1af419782ef045a))))))) (q (q (q (q (q (q (w 0xf9422e86670de2 0x1a0c17f824d0e12 0xf9c01c87d70572 0x124c00080510d7e) (w 0xe618882fb114e 0x165c243852d0041 0xf8c18c40218b26 0x168c2e785e50fe6)) (q (w 0xf9c1f0845305ae 0xe42a8801105f6 0xe602882af0fe2 0x76c013422d85b6) (w 0x81422582ae849b 0xaa417040318062 0xb5e3228d42840b 0x138416dc46b07d9))) (q (q (w 0xa7614e803e85c3 0x2f9a180c2b515e9 0xc46007839f1316 0xc561cf8d7312c5) (w 0x197c17881e70471 0xe7c000868d03a2 0x258a18bc31503b6 0xc5e1cf83170cba)) (q (w 0xa942f984b70c65 0x106409881230622 0x143460482f10b8a 0x197432f86b7072e) (w 0xc540f0831712c6 0xd2091c68d073e 0xd632f864b0216 0x4c65ab8a330e4d)))) (q (q (q (w 0xc5628984230a19 0x16941f8865516ea 0x192418a43178b4e 0x169c1f8831716ea) (w 0x8c3da883c862f 0xbd4169812b0086 0xdac445825701d2 0x234c19c83651092)) (q (w 0x223421288828047 0xa4c119431994ea 0x30f44ac431d8536 0xcbe2a88c48863f) (w 0x34ec20a81d91085 0xaf4045851d0276 0xcce38284208277 0x209219bc0a103c9))) (q (q (w 0x27ca1a9c8311556 0xb3a1abc4f90066 0xcfc15986930052 0x8b2014c7590eda) (w 0x275c17c835d81e6 0xbe6181819d1c4a 0x4f409c8d9906b9 0xd765538aac8273)) (q (w 0xd74284855b0661 0x150457843318b6a 0xd86343822d071e 0x18ca188c5850621) (w 0x6940e3431d863a 0xdbe1f88d86834b 0x7921bbc2a70d39 0xb0422582f104da))))) (q (q (q (q (w 0xbcc3d9820e84db 0x74c11942f385da 0x269415f82ed0703 0x58c3bf43879136) (w 0xe3e42282188713 0x81a1c8c33f09ed 0x76403c82f385e6 0xbbc1228208874b)) (q (w 0x1a0c290837685df 0x15c461443a78cda 0x762ce801c8773 0xd8a1dec0610ef1) (w 0xa8c4a543638d0e 0x69e1c683cd034e 0x1b4c371847507dd 0x13c435885ef1a5e))) (q (q (w 0x9dc4168d948547 0x69a1b1c6af06c6 0x6d401341a78552 0x6d660e8c64804f) (w 0xf0e26b89570531 0xc3e30881d3061d 0x49201ec03d038d 0xf1e45d88310ffa)) (q (w 0x17e40e183fd0371 0x6400a822c8373 0x28c19b40158036 0x151c42486da8033) (w 0x17dc0db85a48037 0x253c44041c38ce2 0xd0c2a88020866f 0x6bc3ad87de8043)))) (q (q (q (w 0x262c0a080148793 0xbbc0e983548283 0xaf409e42ef825e 0x56c27984e2827b) (w 0xd562a880e914e6 0xde2177c16305dd 0xf244344225844a 0xf26052801486f3)) (q (w 0x69e0d3830f06a1 0x1474045818f0279 0xfc41fc8360827b 0xc3e28e81b70b4e) (w 0x2dc21b0c3631119 0x5436c857b0be2 0x2bbc38282771b76 0xf3611488310666))) (q (q (w 0x13842a7876315e9 0x2d8415a84c11466 0xbd409580250086 0xf341e9c18901d2) (w 0xd821e6c2df09f2 0x4f41e6881f06aa 0x1aa41bc869286c3 0x17b418743799846)) (q (w 0x1a1c15e8387074a 0xe4410c8946861f 0xe1c0728378870f 0xa43bd828b13d2) (w 0xca409f83af04b6 0xa645d83430312 0x1b7c1878825039e 0xa2e1b08881116a)))))) (q (q (q (q (q (w 0x311c07981d90071 0xaf41cf813505da 0xa62187c18f0116 0xd8619c83430d5e) (w 0x8a41bccbe30531 0xd5440f43878516 0xe1c33f8299061e 0x1d2400a428b8516)) (q (w 0x30fa0cac195142e 0x7642a1430f87f2 0xe7c0c7813505da 0xd56145808b057a) (w 0xd544128c610051 0xa2c44088b50dbe 0xfa4331814a8053 0x52e22985a70b4a))) (q (q (w 0xae4177428b8bca 0x159a177c689058a 0xbba1aaca8107d2 0x15ec00a40298052) (w 0xa2e19c828a85df 0x69a1c3c4dd0029 0x1c34344838d0552 0x15fc00a40298052)) (q (w 0xf360ed8dd0834f 0x3221eac0e902b5 0x9e60c8809304f2 0xf5e0d486451ad1) (w 0xf761d88b47075d 0xb461688e1909c5 0xabc02b8429174d 0x7921f0c07d00e6)))) (q (q (q (w 0x176438089ab04e2 0x1aa42f142718cca 0x19940e843e3867e 0x746496865f1256) (w 0x1121f2c59d0b81 0x2a32022c45306ce 0xd9e1b581c10bee 0xc3e0e2807d061d)) (q (w 0x1a1c61382710a15 0xf9e1f684e084e3 0xb8452843f58982 0xe00180e30982) (w 0x6b4075822f150d 0x1c6038829881c7 0x1c43a08325119d 0x1540f240718b9e))) (q (q (w 0x1994380800f0c22 0xff661386870cba 0x20c40c7817f0246 0x48e36f8b6d179e) (w 0x63c3a280db0029 0x1a2435887050666 0x48e0918299104e 0x1a1c17888a31b19)) (q (w 0x13840d4836107d2 0x10c5b084c11032 0xbd409582df03ce 0x3a40c4813f179a) (w 0xdc434881230236 0x102601483a30096 0xa41d1804b0245 0x1d6c3c2834c881f))))) (q (q (q (q (w 0x7240f7823d0362 0x2f3419182b9001e 0x1c40148189027e 0xdc40148409081e) (w 0xf0c44640718096 0xd36025829706c6 0x6ac1b4407180e2 0x29fc26d8765065e)) (q (w 0xd0c2a888ff01d6 0xaba1b1c0710052 0x16400683970372 0x16141fe41b992c6) (w 0x173c41188288787 0x97c3b08c8087fb 0x12ac2438c230922 0x2f3456d8921068a))) (q (q (w 0x33dc04b813f0312 0x11212fc5511782 0x7942c88055029e 0x308c2c2800f04ae) (w 0xecc11c8345067a 0x13e404b82b9000e 0xd8c01483710dbe 0x19ec413440980e2)) (q (w 0xa436f801104be 0x8441f484a284bf 0x232c61182570b22 0xa42e786df117e) (w 0xd1419e825f0472 0x1c420480070766 0x38d4112425f86c6 0x1b1c3b2863b0356)))) (q (q (q (w 0x19041658e0486c7 0x8944f88e3503de 0x38c1f18363068e 0x20a2112c55114a2) (w 0x3542029c88500a6 0x1c341ad84fb0ad2 0x8c4192888486b7 0x50c0dc43638b9e)) (q (w 0x2f1c0c7814102f6 0x14c4c086df103e 0x3a41a382c88373 0x8940dc831307aa) (w 0x25c2a8837105be 0x8743c787c509f2 0x1c401486df04be 0xc944ab88848373))) (q (q (w 0xa40dc82258b9e 0x19c0d841b984be 0x7bc0f98c93047a 0x8e43d888850392) (w 0x1b7c1ad8b27178e 0xd8c204c6870052 0x8743c787590372 0x97c1b880290dbe)) (q (w 0x22120dcc0710aa2 0x7b21b1c2310472 0x211403082cb06fa 0x11b431f818d0d96) (w 0x1241f681f70956 0xaec1088c0501d6 0x154435f82df0586 0x1e443ce875506c6)))))))) (q (q (q (q (q (q (w 0x173c10e878f0f2a 0x1b7c0dc82970022 0x1c612f80710052 0x2dbc13b82a305dd) (w 0x8620c6c6870e0a 0x16ac6a041b988da 0xb240ad41f78aa2 0x2f44271415b8aa2)) (q (w 0x27ac091421d845e 0x1a117c0290746 0xeb4117c22f0686 0x97e00880710762) (w 0x190403f875d0b79 0xb2c26f84e30c7a 0x27c40f781f31926 0x154452880e307c6))) (q (q (w 0x7244b0813081c7 0x2c9c20487b10ebe 0xa436f80e3043a 0x21f400880970d0e) (w 0x17940a440e38aa2 0x154401486c30f42 0x258c2fd864b0d46 0xd3407188850c12)) (q (w 0x38e2c2895704be 0x38a0a4c07b1ad9 0xe7c11740e3873e 0x38c14b83b1075a) (w 0x232071c01100e2 0xd141a089eb0d5e 0x38c03883ad0672 0x15441a38764843b)))) (q (q (q (w 0x8be01481ab069a 0x7240f7823d1925 0x8e45e388850f62 0x1a1c01486df06b6) (w 0xa5c1a6822f0aa2 0xe7c071821d0022 0x1b1c12086c281c7 0xff41148122843b)) (q (w 0x13e41d1807113d6 0xc9401480e30d0e 0x3141d8422f873e 0x173c45f804b0452) (w 0x1c41b083ac8483 0x1c411782410472 0xa2038c02901c6 0xb0c0294225844a))) (q (q (w 0xa42e788850462 0xaa117c225052e 0x15a42b789630d46 0x15443c1840109fe) (w 0x92c1cf84bd0096 0xae1178225052e 0x3502038c0e300e2 0xd0c1f1832f0372)) (q (w 0x308c37d812281c7 0x9f41d180970dbe 0x62409141b98506 0x9544fc41238746) (w 0xf1c5e5812a844b 0x12e411288310ffa 0xf7439487a30006 0x6e40e788150246))))) (q (q (q (q (w 0x1c41448011012e 0xf0c0bf40038052 0x38a091c5850336 0xa071c28304fa) (w 0xa403880e3073e 0x2dec05080388007 0x1c440c8843f01aa 0x20545e780398972)) (q (w 0xa2413d86df031a 0xe7c014800300e2 0xeac25582c68007 0x1c943e187db03ee) (w 0x38e2a88bc10eea 0x38a01cc5850071 0x636144827d0506 0x25c00180710052))) (q (q (w 0x1840f840038022 0xb2c024805313e2 0x56c0fb80e901d6 0x1dc439287790fb6) (w 0x1c45df8a5105be 0x1262a88029069e 0xc4c3638e2700a5 0x1d740f840538aa2)) (q (w 0x381462584db0596 0x16ec71381090c82 0x97412c855114a2 0x20345fd888480c3) (w 0x9fc029833900c2 0x9ec024825904ba 0xa4008809700e2 0x1a45d64049873e)))) (q (q (q (w 0xe42f288030296 0x2efc13d80291722 0x1a1c411881f00e2 0xe413f880280a7) (w 0x724649833900a6 0xd6c4428bc71b1e 0x9ec01486df0572 0xd342a880490d0e)) (q (w 0xe1cf80710006 0x9f414180e306f1 0x25c00182970512 0xe03880290022) (w 0x233a01cc7051bb1 0x203425c803901c6 0x232c144827d0506 0xa400185cf045e))) (q (q (w 0xc94001c07104f6 0xe446c82988073 0x25c0c640398006 0x2de400a40498022) (w 0x52029c64b0d6e 0x15a42bd858f13a6 0x542f68dbc80c3 0x258c35b839700a6)) (q (w 0x15441318061001a 0x1c413d80030c12 0xe40248297073e 0x36008802900e2) (w 0xe400182290471 0x2022001c00d0056 0x208c1a182b70246 0xc01488bb0d0e)))))) (q (q (q (q (w 0x25a2006c74d073e 0x644160815316f6 0x9ec40484b9125a 0xd0c0f38a3d056e) (w 0x1d3445d83a30d22 0xc41281890052 0x3340e68b608057 0x1a452d81f317a2)) (q (w 0x31a201cc289030a 0x70449840498506 0x202421f81910282 0x13e400188910072) (w 0xc412802b0052 0xc459800d073e 0x3600186df18a6 0x50c064807b05f5))) (q (q (w 0x26c25b82a10142 0xe640bf843f02f6 0x5a015c191032a 0x62409f804904fa) (w 0x20240158039904a 0x224445a8343056e 0x343a688bb1162 0x5ba029c0030052)) (q (w 0x95c71a85910b32 0x2dec039822c80c3 0x64425c83a10426 0xecc404807184f6) (w 0x184611833d056e 0xdc402980c50092 0x22ec45988b50dbe 0x18600180290e9a)))) (q (q (q (w 0xec2029c39f00a5 0x202402980c500e2 0xc014806108b6 0x2d4419981a680a7) (w 0xc45d87050d12 0x23c0944061873e 0x522038c3430b2a 0xb0415f82fb0542)) (q (w 0x209403781e5001e 0x25463c80710312 0x540c88463096e 0xadc2bf85871012) (w 0x22cc44888b50686 0x22c402980610ad2 0x1be00680030052 0x10bc39584f50f79))) (w 0x110c2268295098a 0xe3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,140201960611925),(2,16979255381),(3,4362502177),(4,572007736049934361),(5,139103053660244),(6,77077507471096992519487553),(7,17114218662),(8,66527433515093),(9,213),(10,14631420108),(11,1393940869088431678397517173148394534832701465),(12,1035919733248090153),(13,9335178535360133447773),(14,16980435140),(16,4612068860683960623136),(17,626472620252628264658957238297),(18,382835107062423557),(19,6494033127949890265128),(20,17114497064),(21,9408839381173021057077),(23,172881056735802094290874000286575810265134),(24,7932847639952155000872),(25,1139537709519003701),(26,138000320208948),(27,69827377856572),(28,288584705016439400460550069943851110801449),(29,9335052419175995318471),(30,887303695665373225),(31,106114684551208),(34,97868145918004),(35,68727664787533),(36,562985690569449504),(37,8322211925),(39,5172623584951708950367502140448945),(40,80273342496892),(41,77077507502622189911081025),(43,122060220711059),(44,17114652807),(45,21103644531931258745191346493158735878),(48,1148540514754068601),(53,127008761233448),(54,688374454119786135678038908934),(55,77077507457536164717142069),(56,9683608126279510851512181961550554606707650330649),(58,38388006936200752432324633),(60,9195020328),(63,68727664648261),(65,9195003944),(66,84122371432488),(68,9731907624),(69,10268778536),(70,138546787024920),(75,876630),(76,1062970472298815621),(78,139104932773974),(79,69827377684527),(83,2576175536712479175697799565393940),(84,1139547611432755240),(85,77077507525141292794757254),(86,391835709247488007),(87,382843355748802585),(88,140204444344510),(89,136903896260761),(90,35738087759892),(91,69826370871355),(92,15973802199),(94,8322211907),(95,9334921800491338252448),(96,6494042131851214160008),(97,8322375767),(98,1148544353179172897),(103,4612176957519572533273),(104,81922609545268),(106,936843840987472014),(107,117658012532788),(109,17181958363),(118,1139537714082906257),(119,548888),(120,562996688034734105),(122,12953264180),(123,1745049),(124,10000425012),(125,9003074081732839251993),(126,9372008965413302427833),(128,118209446797447),(130,83572547919905),(131,563017579560869933),(133,10000310324),(135,35738289020960),(136,572014334193311791),(143,6107619350),(144,77078024051996352979517612),(147,1035947774888738918),(151,12616892456),(152,122407133819733020384477188),(153,9335178530961013309619),(155,968361891083747463),(156,7969961814928219381892),(157,1117010915356508200),(158,14429659176),(159,35738154827801),(165,8707709969686982205492),(166,1148555360443310255),(167,122058542588046),(172,262471096758663081733174534164),(174,1144053407936053374),(175,855775748757332112),(176,1139528367697166352),(177,11073388584),(181,16643981396),(182,12953198727),(184,13758505095),(185,67405289081771745413832844),(186,1416241617112322244216841236728353577943375890),(188,69824827531296),(190,74961518356394068535197816),(194,292756517445337105),(198,4612163446721495834665),(202,1148530067917447313),(203,127006546559129),(208,27381252195),(209,2576168108166656024956687278940204),(210,76775275971131501166633001),(215,1315075283132653572),(216,1315079681447600132),(217,8043753302521682133125),(218,981903479780999301),(219,11611185192),(221,828759099466383400),(222,116556286296088),(223,51682885672992),(224,11611185204),(225,139103388934184),(226,11074052148),(227,774709854475821097),(231,17114833111),(232,9408879931166014554296),(233,11745419304),(234,14429618323),(235,69825095983126),(236,11208286248),(237,15503515688),(238,38388006936216147407044633),(241,127008761372807),(242,1035923583015108649),(243,9150449853403419287593),(252,101716034101288),(253,9445881518897153671321),(254,140754602877100),(255,116008745582729),(256,1067471872701546632),(257,544992185599828009),(258,106114013265960),(259,828753601908244520),(260,828759099600830504),(261,7084346957107567919145),(262,127008022847654),(263,828759099600601128),(264,5839167556),(266,123617351006007853526097952),(268,490934144717930540),(269,69824827482144),(270,68727664771117),(271,4095636603756207259692),(272,14966988832),(273,122060220710995),(276,68725181521973),(277,140751448416401),(278,9798992004),(280,1581108),(281,12483674284),(283,139103724667044),(284,1892404),(285,604170356326697856801511579709),(287,490925348289355796),(290,12819341489),(291,1134990678645768225),(293,6107619413),(294,1040428281952796712),(295,33551455035463848864268334),(297,4021795574921199894572),(304,5111674833570818546963107055468597),(305,15503909071),(306,572025876515356719),(308,69824827531289),(309,136901614051368),(310,74357424376948685458685993),(312,5172633488472244603349632990519337),(313,69826371084375),(314,106114751766568),(316,936843839980765224),(322,144297005627654915935194551739055584886788),(325,6051022999119355945012),(326,1824005133320118278),(327,106114751782952),(328,97318524297256),(329,11879702568),(330,391835709717291015),(331,140202094542912),(332,138552828133500),(333,11879686184),(334,106113610686504),(335,12953460776),(336,12483698833),(339,16711622696),(340,12953526312),(341,11879456808),(343,118207298977924),(347,35738154770449),(348,1466420),(349,5839167508),(350,12416393256),(353,47834460495897),(354,12415565864),(360,8707277580689427808276),(362,103916265316404),(363,3136185211349763145732),(364,101715899752500),(365,178127125389316),(366,17181909032),(367,5704802357),(368,11953909041263882174468),(369,136903627317288),(370,9002857882567748780084),(371,21103644583925043069408127609045458962),(372,122106193731489567057715232),(373,1139508573870653492),(374,12752191654),(377,1107986674544082984),(378,382835107532316694),(380,118761685786777),(382,12416393268),(383,16711622708),(384,88253983147310283820785668),(386,1098997070630109317),(387,4686022491058282971183),(388,105563384610880),(389,122057334718606),(390,7121271971552024690841),(391,81373592330292),(392,1148536114426151056),(393,562996686692458521),(394,1108007568553951429),(395,9150648028283591229560),(396,136897519861824),(397,127004734120023),(398,1071986467646423080),(399,1139531664621240384),(402,17114652887),(403,136905708208321),(404,562985691106353184),(405,127006345150599),(406,122609976647877),(408,1148538315999994069),(411,7896161332229927927872),(420,88255421988844984502124548),(421,14430101657),(423,68725651234869),(424,12953559214),(425,83571205898264),(426,738659064540209212),(427,1139494275454263349),(428,1126026913053556908),(430,118761551675525),(431,414377898989232148),(435,1139507474359001140),(436,59928014585860),(437,16980090932),(439,14497194120),(443,1121531563521802280),(445,22541666254865),(447,37480611392548597437677612),(448,102266125475880),(449,127008023109798),(450,12953575596),(451,1153041365200142509),(452,101165002293288),(455,309517955854095904492445089833),(456,68723436593172),(462,122603935801376),(466,135252279353384),(467,16711852072),(468,292768063793864721),(474,671106171855609901),(475,562996686222598169),(476,572013783363559431),(477,118211594543302),(478,2150093891843337966134717159907335),(479,113812205469850),(480,66801047699544089108652085),(482,16711868600),(484,119860458823823),(486,15503908904),(489,25995041365480370971410457),(490,563009332753899545),(491,743162663563436085),(492,88253540411941717050294276),(496,122060220276873),(497,68725181472821),(498,16980435149),(499,11953873010817193115652),(501,2072769),(503,77380661420849021664755887),(505,13503588686185123004494),(506,11953873007514900127748),(509,1139547059529613432),(511,16711663668),(513,262474421489161483201370275844),(514,314474553005990653242947092524),(517,1468229558850871302),(527,1035945575865442438),(530,16980582615),(534,936844940499099784),(543,14899576977),(550,15053020595190753755202),(552,112710210723974),(553,2007092),(554,3910998008641085620268),(555,113809252466820),(557,35738288988177),(563,6308864032),(576,990906280989720749),(581,69827377619015),(584,1010196854899825853960200667180),(586,29140346839060),(591,549493036447866899),(597,68725181620256),(599,14899749018),(610,51682885181459),(611,136903425425432),(618,16980123801),(622,140751247114413),(638,104465953792135),(640,628904371033766610350828535884),(641,10268876852),(643,932333093527847048),(645,122060287959238),(658,1098981675520786484),(663,16980435108),(671,1121517267924459716),(672,119861197504711),(673,84122639843412),(678,130304812507261),(683,307041169745387351856694968352),(699,10805051408),(700,311992929939422362203222278210),(704,314474552821473668512709361684),(712,140199410892852),(717,140204712976574),(720,14429986868),(726,131401304367238),(730,140202162692303),(736,16980394189),(742,130857387614374),(744,69827377618991),(745,16980304085),(749,572025875709927444),(750,14094074003),(751,972894630453903513),(753,68727664713788),(755,68726724984883),(765,1148548762098712766),(769,9076798003243573199052),(770,1648378493358686254),(771,14765711573),(779,16980222097),(780,972895726811005060),(826,1108019661100974132),(829,17114013748),(831,1139528367697559616),(841,68723436593188),(844,69827176489039),(845,118757994471557),(854,69825297096763),(868,571992889958408224),(870,9335178535360335151292),(872,15503655084),(875,9335092953771664892092),(880,68725785714720),(890,9335034403677772824780),(893,382841706414252057),(895,1144045712428294318),(897,138555176984700),(899,1130524467044843668),(901,1148554259388268664),(904,14429610036),(906,16711688376),(909,1751936540138848260),(910,138003206561990),(914,1751958533056086060),(915,1823994134176776196),(916,3318039),(917,1842008532686258180),(919,3911115110478942609412),(920,135255434215631),(921,74355727109828276870619161),(922,3318025),(923,12349448244),(924,64685353331867150480482329),(925,1108007568621101203),(927,101167016222772),(929,14905446628856040955950),(931,136903627808965),(936,38388006931717495716503634),(941,3252517),(942,342312608973602825),(944,3350821),(949,17114554581),(951,923334141616988300),(952,1783483730447679532),(953,1153060609204125870),(954,1819512527466643500),(955,1842030525603495980),(961,17114652870),(964,127008022667411),(966,16980222145),(975,3252549),(976,17114652838),(977,3318085),(979,135251675521076),(981,3252551),(982,1144053402029162520),(983,16979796020),(986,292763115857379348),(987,17114456257),(995,139103388934196),(997,3318109),(999,15167692852),(1000,74357940746098585391800328),(1015,1143994578694602878),(1022,9297843628468399939605),(1026,46733271146501),(1027,95118494408840),(1032,1121513967912951894),(1036,29139474259987),(1038,238718270792998917),(1040,16376455373),(1051,140750441873584),(1052,9076766474746169638996),(1055,38388006927186405009727526),(1056,51682348367889),(1058,562979093835259945),(1060,16980091054),(1061,140203236368577),(1062,140202162692231),(1066,2150098844208105591415721020260358),(1077,1117012568181407864),(1082,572025877991931983),(1083,117658012811350),(1091,123315045764143296235012162),(1105,15235268792),(1126,68726724976693),(1132,17114833127),(1139,1139548160517644476),(1140,69827377741886),(1141,51682885672982),(1146,1148536666665402575),(1150,51682885394454),(1152,12819243173),(1156,1148557009576755388),(1158,130306355986516),(1160,391842306787057683),(1162,69827377741871),(1164,119307280253012),(1168,68725785665568),(1169,140200686010521),(1171,139104932790487),(1176,1679524),(1179,127008090284242),(1181,9335151509363719110844),(1182,139102651064525),(1185,122060287959175),(1186,118759605084296),(1189,1107991623554678956),(1195,17114521793),(1198,262470492037476332793191841836),(1199,17181450424),(1204,118210855846020),(1214,1116968032187777040),(1217,140202229817554),(1218,15503999111),(1219,74357940935342691024519315),(1224,1841985443277717510),(1229,118761685926023),(1237,140200484683942),(1239,46733808001044),(1249,118761551667348),(1251,972865490711117969),(1252,139102651064468),(1254,69827377725500),(1255,134155586904269),(1267,238713322386694149),(1269,35738289045529),(1272,2150190453584585897409895756611588),(1273,139103657705574),(1279,69824827506758),(1281,1139548160517644462),(1282,16980336855),(1284,468430990793498671),(1286,15089914069593136472110),(1294,9372062950879570599996),(1296,7121298997547969659040),(1297,69827377856604),(1306,35738289143833),(1307,562985691710398489),(1308,139102718173331),(1310,562985691106377760),(1311,69827377872990),(1314,67626139820052),(1315,1787965337157812228),(1318,136905037201604),(1320,50583239565331),(1323,69824827531334),(1324,15503335559),(1336,15053020596840490975298),(1337,414377898519330841),(1338,2040001),(1342,15503605935),(1345,141303955308668),(1346,140202498285778),(1349,382835108740366361),(1350,8707709976289488437393),(1359,1148553160883396798),(1361,76774685607772647488364680),(1365,2072789),(1369,3837386660635610390535),(1374,14905541226988472623148),(1380,16980148388),(1381,1745043),(1391,16711868569),(1405,15089733919008555704326),(1407,17181548720),(1408,12953534641),(1412,1679397),(1426,12348547111),(1433,16376414413),(1435,1139544861982810300),(1438,118210453455014),(1439,12953518246),(1440,69827377872958),(1445,15503556774),(1447,382843355748802580),(1449,752191854459879465),(1451,14942245541958624911366),(1456,3173137230899041058820),(1457,1002751381052680664796064972806),(1460,6107603012),(1461,69825095966752),(1465,846779545021481100),(1466,1117015317564457080),(1469,936845490254913669),(1487,9335151509363248971948),(1488,69827176046639),(1498,572014883949469783),(1500,170161456337575601869779096912309474443270),(1504,68725651284027),(1510,382828510462550021),(1520,69825297129531),(1522,1040453574143295654),(1526,69827176292384),(1527,572025876515348512),(1528,108312969494662),(1529,414377896640176147),(1531,15503909077),(1532,15503999151),(1541,127008023109777),(1545,1139515171947372722),(1547,140752992198832),(1548,14905446628855839596585),(1553,4649056922773817245740),(1562,9150557956290641444984),(1566,141304223694912),(1568,1040450275608494216),(1569,136354073288824),(1571,101165808427141),(1573,563017029335531597),(1574,14942434715137905098818),(1575,14610393321811133169730),(1578,131400163115070),(1579,1004420928095387712),(1582,50582702522385),(1585,1315079681783144452),(1587,118761014304901),(1589,1108004270019068111),(1592,118761216065669),(1606,292766964148019217),(1607,828750302635262087),(1611,563017030878896181),(1621,382845004546236437),(1631,16980394148),(1641,626471413061253009550160543838),(1646,139104933036216),(1649,382838957635182617),(1650,1121531563521794232),(1659,8389304387),(1661,35735805804564),(1667,140203236540623),(1669,8523538499),(1674,140754468946140),(1675,572025878327337013),(1679,140754468700353),(1685,15839436964),(1688,136904097587413),(1694,17114800344),(1705,118761685901447),(1718,923334691372802184),(1730,135254628827351),(1733,1564844),(1735,118210252128422),(1736,118210252030003),(1739,140204511707358),(1742,37480611406061045989883948),(1743,2039961),(1744,9335178535360133562461),(1746,9335151509363718848605),(1747,563017029805056045),(1752,69825163092000),(1757,1139532215585275928),(1759,69827377872983),(1761,105561505751093),(1770,936857587298738309),(1789,12839492372788973043793),(1794,68725181661204),(1796,69827377684542),(1801,9445881521099197178046),(1805,562996687028002841),(1806,1319612968828518444),(1811,554003234286264358),(1819,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613086 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152c038867b1049 0x3142c9859508ce 0x14c2b4806100de 0x22c44598891116a) (w 0x36014800d0006 0xdc40e8802b03cd 0x20241d18691075e 0x236445d8343056e)) (q (w 0x14e0018029001a 0x624412839f0055 0xadc404805300c3 0x3446c88bb0686) (w 0x22c411c80030052 0x2092029c003001a 0x9f400b83710056 0x22d41948a3d075e))) (q (q (w 0xadc40480531122 0x3446c88bb0686 0x202403080030052 0x236445d8343056e) (w 0x14e0018029001a 0x8b401a8bf90241 0x192c32e80d10bba 0xe7c6cb832b0bf6)) (q (w 0x3430480530572 0x5cc0b240358006 0x6541c8809501ba 0x5c412819b1846) (w 0x12941b8827b04fa 0x16541d783b30a8e 0x22d436f83290b26 0xadc40485691122)))) (q (q (q (w 0x5e00180290686 0x14e3d08b531261 0x14c13d80871ad9 0x624412839f032a) (w 0x161445880170306 0x22ec1a182b71012 0xd4014800d11b2 0x3600682390006)) (q (w 0x15a413083d709fd 0x66c1cf802b032a 0x100402c8543010e 0xadc40483a30f06) (w 0x8e446c88bb0686 0x173c45983251162 0xe40018029001a 0x8e446c88bb0686))) (q (q (w 0xc944588891116a 0xa400685cf1166 0x2640e3400d8006 0x220436f8838802f) (w 0xae3448003001a 0x8cc0d482510b49 0x194415f82cd029a 0x248c45182b10cbe)) (q (w 0xce407a8303071a 0xc344800d1102 0x34440870d03f6 0x13a01ac0030d12) (w 0x12cc3868aff07e2 0x54001800d1102 0xd429487b701b6 0x1c3434886890056))))) (q (q (q (q (w 0xae001800d1102 0x1adc3db884b0029 0x220438683931c26 0xc0158609001a) (w 0x3624180148007 0x2332015c0130005 0x1fba01ac21704a6 0x31a01cc0f301fe)) (q (w 0x13e0c88d6d0792 0x12c400a40538556 0x1661558d6d009e 0x18613a828f1295) (w 0x6ea037c6ad19c5 0xc41044071836e 0xaa414f820503c6 0x5140af40318b3a))) (q (q (w 0x5543b7801480f7 0x28c21f81770b06 0x644424836d0736 0x160c185408f940a) (w 0x64425880a501aa 0x1a3c13687ee812b 0x28610a8a708137 0xefa051c5650029)) (q (w 0x1e3405f8015028a 0x2960c98365140a 0x20fc15881c91679 0xafc1c040bf908a) (w 0x31617882ed046a 0x1a3c33482a719c9 0x31c09d882e818f 0xb4c016872e8193)))) (q (q (q (w 0x64402c40cd969e 0x214502805881a3 0x1660c1818b1026 0x20ba042c65f0265) (w 0x204a02cc18900b2 0x33206ac97d009e 0x153c2a48a71141a 0x3a445288d3019b)) (q (w 0x764065822c81c7 0x10c6c787290232 0x4ac17a8085157a 0x17bc04c80230f6a) (w 0x310c071848310d6 0x13e41b88375140a 0x73c47088a511a6 0x109402c80c901d2))) (q (q (w 0x315431940238a8e 0x21ac2f783b104f6 0x120c02c8a051886 0x3340e788e10ae6) (w 0x3a401188a511a6 0x35202cc4250192 0x27ac621827b0502 0x8c02c80c9140a)) (q (w 0x14c4094023884a 0x52029cc4312fa 0x18c432d8613139e 0x17a468a8a050c72) (w 0x24ec2e040598526 0x8c0b540998bea 0xec61a4023818e 0xee28a893d16ea)))))) (q (q (q (q (q (w 0xcc40be89c310d5 0x132428a884d11ea 0x237c2a8816a818f 0x14fa065c0230193) (w 0xcb429f40cd8e8e 0x38e15383c481ab 0x3161b880c51579 0xa9c1bb86510e65)) (q (w 0x2512084c51b0d02 0x424412826b0116 0x151c2a8851b019a 0xafc17841098196) (w 0xe1a090cd8b0466 0x23d40fe8a850536 0x2a0c47186970c9e 0x48e2a3851b0d02))) (q (q (w 0x12cc2f986ff0639 0x541cd83951b16 0x143c6358d8505e2 0xa9c1bb864f0ca2) (w 0x1b7c28d86810002 0x8c06581090246 0x32e2be80148047 0x17ac00bc481002d)) (q (w 0x5425983f11262 0xa2451e41098b06 0x8b42a08c671012 0x4244a1873b0a16) (w 0x62428d86071b0a 0x8c2a8816b0d02 0x3340de41098a8e 0x151c2a8816b0212)))) (q (q (q (w 0x16742f480fa8213 0x208459b80148247 0x5c49841298bd2 0x120c050401787e2) (w 0x151c2f4801710d6 0x23845028c430312 0x22e446988a5039e 0x8c08488df0026)) (q (w 0x4dc34d822c8143 0x542f780168267 0x151c502834b1886 0x20bc08488df0046) (w 0x185c00640178142 0x32fc01e8a4c801b 0xf62f48d150cb6 0x2863878773044e))) (q (q (w 0x10942a380cd1175 0xf2066c109002e 0x19a4050403d8e1e 0x520a0c5470143) (w 0x205402e809506de 0x1c0c6c2837b0256 0x20c40c487fd0d02 0x5c0668adf0282)) (q (w 0x48200bc0230212 0x228c17681c303a6 0x3362a380d48047 0x5c06683271101) (w 0x154444640cd8d02 0x249c066832701ab 0x273a066c681002e 0x17bc36986390cb6))))) (q (q (q (q (w 0x89c01e829318ae 0x42633485470ee6 0x30f408480a10151 0x28634080170a8e) (w 0x29d4054c0d51101 0x33428b80a10213 0xf402c40a1802e 0x19a42a38773044e)) (q (w 0x34c40848017187a 0x30201ec0170142 0xa7412340598522 0x151c18f40a18306) (w 0x5c01e888b06ca 0xfa00bc03d0192 0xaa434780610326 0x9e0418026807b))) (q (q (w 0xfe19f83470ee1 0x16d419885610029 0x6ca030c515018e 0x20c1fb8459081a) (w 0xec46f40c186ba 0x238444580171a2e 0x2fcc5b0403b80c2 0xbd4095805f00ca)) (q (w 0x5c27c8a0500a6 0x237c0748189114a 0x222c01d88b91c36 0x8b201dc03d105e) (w 0x2b2c4cd8c6b06ba 0x14e28a84c90d1e 0x29202fcd850029 0x20741b440618716)))) (q (q (q (w 0x137c27186c30c8a 0x20bc00b80a581d2 0x238403088df0d4a 0xc4c1a3888b12ae) (w 0x22e401d806111be 0xee445882f0026 0x1860748a450149 0x12ec54581a9062d)) (q (w 0x3a400b84df0c8a 0xec70d88df0bd2 0xee41780131172 0xe7c4c1865d04e1) (w 0x692052c51d0b0a 0x2061b789310102 0x24dc62181ff1881 0x1e24345851d1b0a))) (q (q (w 0x3261c283ce818f 0x21aa066c13b0075 0x14741a58d850102 0x426066868f0076) (w 0x42406680a50075 0x21245b98232814b 0x2fe41a8405980b2 0x292066c59d032e)) (q (w 0x32201dc03b018e 0x29641b819304ea 0x7ca063cd8b0045 0x115a064c1cb0222) (w 0x38c01d41099aa6 0x22cc70d88ce81c7 0xc4c1a380608277 0x4c44084f90632))))))) (q (q (q (q (q (q (w 0xec53a801701c6 0x150402e81b480c3 0x1cec285812b055e 0x164c2b48d851286) (w 0x146c34088bb0ffa 0x22f2071c4250312 0x4c0718e1b1a2e 0x18601d801700c2)) (q (w 0x10944188d171065 0x5c0308a75103e 0xec28d8d3d0076 0x2cc0408014802f) (w 0x4171851f0696 0xec00b851f1a7a 0x6600c817e802f 0x5c46f801307f5))) (q (q (w 0x23a448a84548077 0x2060c98a2080c3 0x231441782c302d5 0x76c5a540b3802e) (w 0xebc6468abc81c7 0x29414783508283 0x24642ef40a5906e 0x5160598a1d1172)) (q (w 0x2ca0a4c70d12bd 0x5240a2414d8606 0xee445803b029a 0xf2c156807b1601) (w 0x1ee0ce838b05da 0x222c01d83390606 0xe6c551403b8166 0x36c3128a9e8167)))) (q (q (q (w 0x22e4114804a828b 0xec00b88c50026 0x52643b88268077 0xea04ec09d118d) (w 0x152c1a7414d874e 0x20c03c822c82a7 0x20e08e850480f3 0x5c44188110e29)) (q (w 0x4c458411d8076 0x1ce408e4155802e 0x5c04e815509ae 0x4c440409d8076) (w 0xea08ec03b14ea 0x35426f415594ea 0x27407484bd000a 0xea002c11d02aa))) (q (q (w 0x4c45e40d585ba 0x5c1d38298823b 0x55601d80d50e1e 0x4ee00083a70275) (w 0x39406f84030a09 0x36c42a986e119f6 0x7c116415b8ae2 0x31417887270582)) (q (w 0x56c0898115074a 0xdc40a688b51122 0xa9c3418e1b146e 0x1c3c09d8155013a) (w 0x7e01d800501aa 0x22413c842d0241 0x7c0c181050972 0xa9c34180050236))))) (q (q (q (q (w 0xe9c45e401f8076 0x1c2400f8a831c36 0x7e01d800501aa 0x2152062c3730431) (w 0x22d402d40d584ca 0x6fc14a89111122 0x15c400281890026 0x71a089c09d003e)) (q (w 0xfc4152841f1baa 0x5457f81711262 0x5c1cf80b101b6 0xec384801f0002) (w 0x44c08e40018972 0x196c1f7820a8227 0x24c459985eb0486 0x7c335800115fe))) (q (q (w 0x12cc00283a30d06 0x36c1cf80b1002a 0x6089803b0e12 0x1404e8e1b0095) (w 0xec26380018002 0x8a440f40058026 0x14025803b14ea 0x600b80010292)) (q (w 0x60008d9f0075 0x233a002c0131049 0xb7c448401793e6 0xee2f382ce803f) (w 0xc204ec02b11a1 0xa6c071403183b6 0x2d8440c81a9049a 0x36e33881228163)))) (q (q (q (w 0xc6a089c02b11c5 0x313c1f9411d83b6 0xf444241238fce 0x3120a4c8bf0277) (w 0x87c47440c588de 0x176c1c884551682 0x5562eb8dbe829b 0xd20adc02b111d)) (q (w 0x27aa01ac34f0a96 0x236a0b2c11106ea 0xac456416b8056 0xd1c11f803a82df) (w 0x5ce24a8d9c8077 0x5ee09280430255 0x1b6092812b00da 0x1b408c80650601))) (q (q (w 0x233c1f5888480cb 0x5f61f5888280db 0x347a0c1c06d17ee 0xa7c3898c170016) (w 0x60e03681831102 0xc646380311119 0x3420c1c06d0306 0x36c01841958112)) (q (w 0x2102018c06d0306 0x36e3a1895d189a 0x153c06d83750751 0x203415a8a51059e) (w 0x17401280d116c2 0x4ac0928b6b02f6 0x281445980e90df6 0x62400b88cf00a6)))))) (q (q (q (q (q (w 0xdb400586cc81a3 0xe0c2e6865b0c9a 0x104c0ed806b01c6 0x10dc11085128307) (w 0x151c19c83e90dae 0x34c52882cf09c2 0x1740128b61056a 0x3a4095812502f6)) (q (w 0x32a0c1c4130306 0xe0c5f2829b09ba 0x60c38b81db01c6 0x4348868f0826) (w 0x8b432d89848197 0xa6c2f880271406 0x2b2c5a581db044e 0x94058402783b6))) (q (q (w 0x4ac092817b00ba 0x231c01388b101d2 0xe8c0c480d10196 0x157405140278dbe) (w 0x9c01840a38d9a 0x193442480a2804f 0xe0c10685cd0cb6 0x27420981db00d6)) (q (w 0xf0448440a38002 0x19cc1b88a350672 0x28c46480030b36 0x44c000809d0746) (w 0x25c0008031004e 0xb7c5fb8890804f 0x52018c899112a 0x14540608a390212)))) (q (q (q (w 0x2202051ca05127a 0x28140ca40b187d6 0x9e01880268183 0x16741f28d070029) (w 0x32e46480030ed6 0x13e4068c0130531 0x22ca013c02706ae 0x38e06e80e91392)) (q (w 0x125409d8341027d 0x363a084c8cf01c6 0x1ac331813b9b16 0x424209823503b6) (w 0x43402c406b804e 0x644565822d0122 0xfa40d4823680b3 0x22c40748b4f05a6))) (q (q (w 0x202c0448a5900b2 0x5f41a08235191a 0x1ac00b80270066 0xb82013c06b01a2) (w 0x1ae098805981a6 0x1ca43d180430232 0x279c092812b1166 0x1b40c485d305d2)) (q (w 0x25c013889901c6 0xf84283406d89f2 0x24c1f2801518ae 0x200c50285770da2) (w 0x79c44080e906f6 0x2fdc000869107d6 0x164c1f38dfa8113 0x1aac372859508ce))))) (q (q (q (q (w 0x7a40d089eb0c8e 0x16c15a881901a6 0x279c092812b0086 0xba43e587a3042a) (w 0x98c094405b8312 0x1b441b680918ce2 0x1a441d181e70127 0x403680270112)) (q (w 0xac1f5888e80db 0x272071c0010113 0xe8c0f380010126 0x9c348806d01c6) (w 0x2c24539406d8002 0x2ec1a881690a8e 0x5dc53e8015009e 0x15c0a182c10afa))) (q (q (w 0xe2c52c8c0b045a 0x2dec5fb88bb0826 0x20540cf82ad0972 0x2fdc45d80e906f6) (w 0x1b401388cf111a 0x2fdc45d80e900b6 0x22a446b88cf0226 0x1b6013800100da)) (q (w 0x1b400b803302f9 0xdb42f888e68127 0x8b41fb86d10e0e 0x22c402085631596) (w 0x37407480df0e4e 0x62402d82e913ce 0x79c44a88c1002e 0x9c34880930746)))) (q (q (q (w 0x403680170066 0x401980ca804f 0x9e0368017004e 0x9e013806d01a1) (w 0x15c40c484c505cd 0xb4419c8da08067 0x3ec32d80e9059e 0xce4402405b8ce2)) (q (w 0x151c2a4872f0db6 0x1a6427084df08d6 0x196c02d863f0c8a 0x3a433885e901f6) (w 0x24e502804e80db 0x2ee0c380c11005 0xb4407d83391b49 0xb5c33885e9059e))) (q (q (w 0xbd409580250086 0x2c407483eb0176 0x2c2021c17d0ba6 0x10e021804b1556) (w 0x13e404b806d0161 0x25a036c0271556 0x1b404440b18186 0xfac19b406d8002)) (q (w 0x10c2e78aab00da 0x192021c0270002 0x1dc439a87290eb6 0x494095817b0eea) (w 0x1960c480b50f6a 0xeea036c7430281 0x24c433080150a82 0x160c00a4089997e)))))))) (q (q (q (q (q (q (q (w 0x19942d18b33062a 0x31c0fc813b0cc6 0x1a3c5028089036e 0x7c1e9890d0ce2) (w 0x2d602184f90ba6 0x19645880e900c9 0x58402e8b6300d9 0x27fc20081950876)) (q (w 0x155c252852b0986 0xee410d84c50b2a 0x594032804b0ae2 0x176009801f0312) (w 0x19600f83d31161 0x15c410d8bb50aad 0x14a402e80650096 0x6243488013003e))) (q (q (w 0x405a80270086 0xc0ae405d8162 0x174036caab00cb 0x5d202ec001016a) (w 0x2d600085cf1032 0x2d40d48a050111 0x10c01380b10312 0x174c00f40bb80ba)) (q (w 0x3a44d740bb8176 0x17a445883e900b6 0x2d40d480131592 0xce05881890066) (w 0x2ec01980bd1129 0xce02e8043004e 0x1454182899b0135 0x1cba02dc6730992)))) (q (q (q (w 0x13842a78549001a 0x205c0698a51140a 0xbd40c2817b16c2 0x5ac02d88bd01d2) (w 0x279c2d784f90056 0x403680010312 0x1740f3803302de 0x434880430746)) (q (w 0xf64545400d804e 0x1aa019c0e905ae 0x1d5c3af871b0f46 0x5ec01280e90066) (w 0x9607481250256 0x3240fa82b302e5 0x19c0d6881d100a 0xce00080e90b9e))) (q (q (w 0xd7c05787a305b5 0x10e0748d9d0eea 0x173c55982d71515 0x83a02dc00101d2) (w 0x2b2c040807903a6 0x22ea02ec2a90716 0x8b2033c00d0026 0x284012406b96f6)) (q (w 0x344548067111a 0x9a400688a907a6 0x51c027402580ce 0xa642b483e1095e) (w 0x13e25c82ad09ae 0x18040e58e270dd1 0x16c0d5804280db 0xcc027806f00da))))) (q (q (q (q (w 0x205446b85cf111a 0xce00080e906f6 0x1e8c09880590e4d 0xbd45e682e902f6) (w 0x3a401280330312 0x235c454802700ce 0xac0004025801a 0x36006802511c6)) (q (w 0x664156816d00d5 0x220c15480a4804b 0xa7c02e402797ee 0x5245fb88830067) (w 0x220401e88b08087 0x138c0168368809f 0x13c2a883d5019e 0xb600685db0086))) (q (q (w 0x1a4401380330e2d 0x3a40a4804f0002 0x1b7c00686bf005a 0xb61c880a6804f) (w 0x15c424580830435 0x93c0a9802e8067 0x23a4023802d0066 0x5542b8809f1b7e)) (q (w 0x3435280271a16 0x1d46858030804f 0x3401383a31b86 0xf3401588c8804f) (w 0xbe0008027013a 0x4c018c0031179 0x9c01782c30087 0x12e401240278002)))) (q (q (q (w 0xbe2f28d2a804b 0xd61a785530069 0x94a02cc0e9009d 0xf5427184bf00fe) (w 0x176c0278e050aa2 0x34352869900b2 0x13e0138013003e 0xf4052870d1191)) (q (w 0x4027815b0552 0x7c0298894809f 0x14e1d18dc300ea 0x1a4c46681a9005d) (w 0x14c61180010062 0x370c09f832904b6 0xd0c0c48e1b146e 0xbe006804f0746))) (q (q (w 0x113401f854b1399 0xb40728afb148e 0x1d426288e9008e 0x1a640aa809f0ae2) (w 0xfe35283b91a16 0x10a027c553110d 0x10e00082c3007e 0x32029c1071b4d)) (q (w 0x9e013802f0086 0x75c27f81150815 0xbe22285750986 0x50c257856900c1) (w 0xe441bd8809004a 0x7c03a88810076 0x11542b980348087 0x25c35286eb147e)))))) (q (q (q (q (q (w 0x27341658ab280b3 0x3943ba84050e4e 0xd400085cf01be 0x17f405c88b30d32) (w 0x1d445886a500b2 0x59a01ac01f012e 0xd441198359066a 0x173c6c788b303c2)) (q (w 0x14c05f82b10a8e 0x64c0008235108a 0x942d640598716 0x28fc2b4817f00ae) (w 0x167405c89850bfa 0x961c581930826 0x190c03182cb1771 0x72c18380c903de))) (q (q (w 0x9445985cf00da 0x16401a85d11742 0x220402180dd01be 0x1d435283b71162) (w 0x4c0008097003e 0x35200fc00d004e 0x2b401d80358686 0x27c01f814c8077)) (q (w 0xba01dc1550076 0x11c091824f0f56 0x36fc2b8803f0066 0x55401d86a5013e) (w 0x9c006801f1a16 0xc1db88bc803f 0x9c00680010026 0x178c002400d803e)))) (q (q (q (w 0x401588330d4a 0xf440f401f801a 0x34413801f0686 0x7e46c882cc803f) (w 0x1d5c0448023035e 0x1a3c1b883730e4a 0xecc1438281075e 0x6543fd8105100a)) (q (w 0x20ac0518a05104a 0x20c4000802b1066 0x8e0068827003e 0x305c1c285f101f9) (w 0x64c052801507a2 0xac3c68365140a 0x1c4c14f8001104e 0x7c4188023103e))) (q (q (w 0x160c6dd4023801a 0x19940428b330c06 0x31c0fc8d8f0cc6 0x17a404481b71b16) (w 0x34502868f0ce2 0x7c41880230672 0x5200fc00d104e 0x8e3388dbb0132)) (q (w 0x20ca013c11d003d 0x4013802f8056 0x12f43a84027801a 0x1402580110067) (w 0x3401388290ae2 0x340178001003e 0x12c1a940058002 0x2546dd80ec803f))))) (q (q (q (q (w 0xadc16987fb01ba 0xef2013c005001a 0x27c40f781f10222 0x160416580eb050a) (w 0x20ac07785cf0d32 0x1a942f183e30452 0x142a88a5100a6 0x4c412802b1066)) (q (w 0x20a2017c001001a 0x8a440f802f004a 0xac4198013104a 0x96000800d104e) (w 0x6a40488339004d 0x8a013ca050112 0x8e502808f012a 0xa2422d8b2503dd))) (q (q (w 0x20a42e780230ff6 0x281404481a9004e 0x1a441f5881f03ce 0x20c40008827000a) (w 0x1402012c00d004a 0x1a942e788751896 0x92c00884bd0ae2 0x4c00188251066)) (q (w 0x140068025003e 0x3607b80058002 0xaf40ed868d05e5 0x23aa00fc0050116) (w 0x295c2b882bb1956 0x14741a5805e804b 0x74c038830c804f 0x223c102829f005f)))) (q (q (q (w 0x22f4025808b0452 0x1415e800d0052 0x9601288b28077 0x44408033066d) (w 0xed409a40338ae2 0x154c2a5818f0346 0x22c0198343139a 0x46c0778571004a)) (q (w 0x1415e800d003e 0x83a00fc03b0d4a 0x9617682071202 0x7640c785430269) (w 0x1415e808b004a 0x81200fc01f0096 0xaf414f808b005e 0x178a00fc01f000a))) (q (q (w 0x232435288b10686 0x7c0068029005f 0x273419c807a8067 0xee2a880051192) (w 0x1415e80331106 0x7c00688b10052 0x1440ec8024803f 0x22c623813501e6)) (q (w 0x1400f82bd031e 0x7c09e8004803f 0x961a080da803f 0x1a6c09b81d50c31) (w 0x1b6a014c005031e 0x2e45d88490016 0x13841f484b30869 0x199425d81010016))))))) (q (q (q (q (q (q (w 0x1c7410080350c9e 0x25a402080771336 0x3bc07980ff08a2 0xd2c27c80970236) (w 0x38dc002868f004e 0x34014801f01ba 0x137c00d888c8017 0x199425d81011c0a)) (q (w 0x266c38e82010c9e 0x3fc228896900ee 0x14347802701e6 0x2c440802901ba) (w 0x3684089400b801a 0xecc01085930672 0x15a440b82890316 0x1c7410081710c9e))) (q (q (w 0x54096899b1286 0x354c09c88bd12d2 0x63c08180f301fe 0x7c08d80ef0072) (w 0x146c280010056 0x2c0ad80290d1e 0x2e002851d0002 0x2c002851d05f1)) (q (w 0x1344c8804e8017 0xad447e89ff10ea 0x11c1b9838f0c8a 0x38242b889cd006e) (w 0x46c077809f0d4a 0x561a1801f000a 0x6e005800d1161 0xcec012854f18b9)))) (q (q (q (w 0x62c15b8b6b0d92 0x1400f811b01de 0xefc0ab85068043 0x201c37a8d8b173e) (w 0x21c0598849166e 0x4001800b0c2e 0x140c785e90ce2 0x23040108161004b)) (q (w 0x400584d700ca 0x1426a83370043 0x231c00d84d70002 0xadc00f401b8016) (w 0x271a013c01b0686 0x202c0cd81030a46 0x9e002800b004e 0x40138003005d))) (q (q (w 0x22c2013c01b0016 0xa5c181800d0076 0x2c00d80271106 0x127c08b401b800a) (w 0x27fc30284070b66 0x130c139811f0d56 0x8542ab87290fda 0x62c364821b05d2)) (q (w 0x7c2b8802502c2 0x3bc45a8003117a 0x22ec00580050236 0x400d8011001a) (w 0xc00a88bc804b 0x6c008800d116a 0xcda00ac0250002 0x2c45d800509aa))))) (q (q (q (q (w 0x4008800d002a 0x153431940258036 0x22f415684b90796 0xc0c00d80110006) (w 0x2c0068015066e 0x9e01280050002 0x311c0a18c8f0459 0xb459f815f01ba)) (q (w 0xdc42fe819d004e 0x22f404f8e091b7e 0xcdc18188b50006 0x94002800b002a) (w 0x400d8011001a 0x19fc01088b08023 0x56005800d07d6 0xb0435989870db5))) (q (q (w 0x71c5f886f50492 0x74297873107f2 0xf94338804b121a 0x2614346800d0532) (w 0x173c00580170b3a 0x540088001003e 0x56006800b0532 0x22c411480cd1105)) (q (w 0x442e78005117e 0x4006801f002a 0x2f841c7400b8016 0x19140668309192e) (w 0x17f42e3840113fe 0x36fc2ce868d008e 0x22cc3528571013e 0x442e78005117a)))) (q (q (q (w 0x34001801f002a 0x223a00bc00b0002 0xda451188d1019a 0xaec108805301d6) (w 0x2c00b82290aa2 0x7c00885cf000a 0x54000800d0006 0x1623482528003)) (q (w 0x2e00080d7104d 0x824103824509f9 0x3600081d9058a 0x415c81df1355) (w 0x114c6d0814a8023 0x196c1b580158002 0x5e00085e9197e 0x41aa828b1445))) (q (q (w 0x63c38881328037 0x76000851d0a06 0x164c2cb856d0009 0x198418b400597da) (w 0x2a3200fc5e9197e 0x418740218bda 0x1cc03e822c804b 0xa60008710804f)) (q (w 0xb62015c00105c9 0x4229402d8002 0xce00082b8805f 0x70201ac0010361) (w 0x40e240398002 0xf600082d48077 0x149201fc00106d5 0x41ff40438002)))))) (q (q (q (q (q (w 0x12e0008674808f 0x1682026c0010cf5 0x41bf40518002 0x15e000873680a7) (w 0x318a02cc0010e7d 0x43d3405b8002 0x17e00087ac80bb 0xd22030c0010f5d)) (q (w 0x42c840658002 0x1ae00087c680cf 0x1f42036c0010f9d 0x40ee406f8002) (w 0x1ce00082ea80e3 0x23203ac0010471 0x411840778002 0x1ee00080f880f3))) (q (q (w 0xbfa03ec00105f9 0x4281407f8002 0x20e000810a8103 0x3d2042c00102c5) (w 0x400340878002 0x22e00082c4800f 0xe22046c001025d 0x41b3408f8002)) (q (w 0x600080448123 0x1d8439581cd00c9 0x14a022c0e701c2 0x21c1844099847a) (w 0x22e204dc013104a 0xc46440318062 0xc419409f918a 0x1ec11640a1905e)))) (q (q (q (w 0x22c047803300b2 0x360468085001a 0x212402180390241 0xbc021c07d00ba) (w 0x2cdc04440598d1e 0xa3460c405d805e 0x389c05b85bf0d32 0x202425c86330bfa)) (q (w 0x7240f7827b0512 0x6a401c8ab30276 0x173c27c80970066 0x1d400988b3001a) (w 0x1ec01f805c80f7 0x73c45e8059104a 0x4c45d890d0026 0x22e403f8cdc80bb))) (q (q (w 0x4c45d868f00ba 0x1ee03f83c480bb 0x1ddc02780051445 0x1a9444886990092) (w 0x4c4598bef0d92 0x16006800700ea 0x17401884f9012e 0x1fea027c07b0026)) (q (w 0x3422d80238046 0x34144802280bb 0x21604c81ee8047 0x363c0e480230766) (w 0x16402e837106e6 0x1b2427c80970066 0x342e78077000e 0x8c02188288047))))) (q (q (q (q (w 0x1d4347802f00ee 0x1bac0e48e268047 0x18dc11585fd0276 0x116c13d88150972) (w 0x342e7803313d6 0x389c34c8a708087 0x18dc03185fd0262 0x20543ad84b900ca)) (q (w 0xa2460c87770ee2 0x25c006827b0506 0x166454804f09f2 0x7bc11e8e1d0069) (w 0x363c0e480590766 0xcc021837106e6 0x2f3436484f9012e 0x342e78007009e))) (q (q (w 0x8c36f83a30e2e 0x8b406c85dc8087 0x15a4080826f0302 0x4ec1908be10466) (w 0xb40298d8b0066 0xec6c582f1005b 0xebc08780170072 0x13e404b868f0066)) (q (w 0x34003804f0d92 0x1c9c2a783f480b3 0x1763d18b570262 0x1de1ed83df0b79) (w 0x1743ad806300c9 0x341418c190ee2 0x19602784f9012e 0x18c11e805d1579)))) (q (q (q (w 0x1941d981f303de 0x363c0e480770113 0x25c019837106e6 0x13c5e686c909f2) (w 0x16400685cf000e 0x192021c0430046 0x18cc0e485fd016e 0x203401c84b90276)) (q (w 0x27ac22d801704f6 0x13c5e686c90066 0x1d444c8007001a 0x72404440598bd2) (w 0x1641b883731b1e 0x1b2427c80970066 0x1c006804f179a 0x1ba02cc0751132))) (q (q (w 0x7ac01c803b005a 0x27ac1d780170506 0x13e404b868f005e 0x34003804f0d92) (w 0x94014822c802f 0x4ac02e80dd0082 0xa240f58c19101a 0x345e684f9012e)) (q (w 0x1d444c8007009e 0x13e404b8052804b 0x185c093402d86e6 0x2814034880d012a) (w 0xecc016823d03da 0xdcc6c781c9004a 0xcc02c801706e2 0x233c00680070d92))))))))) (q (q (q (q (q (q (w 0x5e011804300ea 0x8b40808c130465 0xf4011c0330052 0xe401d8d8b05e2) (w 0x237c3478033003e 0xc02f4017802e 0x9c049401f8026 0xa2440b84b90052)) (q (w 0x34009800304f6 0xd402e875e804b 0x7cc0f78063047a 0xecc1b88d8f0392) (w 0x5bc019802513d6 0x1d45e6809d0b9e 0x7c003800d009e 0x238200fc0170226))) (q (q (w 0x5c00f88df039e 0x1f4040804a802f 0x13042aa83e6803f 0x2acc5ab87270262) (w 0x12ac6268920804b 0x2fbc364877519ee 0x13e404b80070092 0x2822013c00d009e)) (q (w 0x2da461180450eba 0x15e44f5849101c2 0x6345e0848702b2 0x154425580f11242) (w 0x2742e7816f012e 0x13c013804909f2 0x284003800d00ea 0x5c0138013003a)))) (q (q (q (w 0x7e017801e804f 0x204c21f80390041 0x9c006827b0512 0x27342b483390762) (w 0x5c2a880070b26 0x64400c4021809e 0x204c2c98569005b 0x363c00680070512)) (q (w 0x1544019802106e2 0x9c03a804f002e 0x6e0d4801a807b 0x7b4034802d1025) (w 0x3400e882f0036 0x15446c781c9007a 0xdc403a804f002e 0xe7401980270042))) (q (q (w 0x5e00b804f000e 0xe7c00785850031 0xcc14488130322 0x5c470800d00ea) (w 0x7441789eb004e 0x53c0004019804e 0xcc0f2806700aa 0xaa000c00d00ea)) (q (w 0x53c0c0803b02a2 0x4080826f045a 0x3c01783110052 0x161401685850066) (w 0xcc00c8371001e 0x5c470800d00ea 0x20c015400f804e 0x15c6c540178076))))) (q (q (q (q (w 0x1ec0074019808e 0x234410188e0801f 0x4c018800d00ea 0x4c45a80048037) (w 0x17402d8ab2800b 0x2dc3b887750eb6 0x202c25c86330bfa 0x173c13d82830512)) (q (w 0x225404b8bcd0d92 0x340058075117e 0x4c458809f118a 0x202a00ec00f000e) (w 0x164c0348569087e 0x1ac0d4854703ea 0x194c32a80150db6 0x741d98339005e))) (q (q (w 0x173c00988b10bd2 0x340058075117e 0x5600788c5000e 0xcc17b81c90109) (w 0xc8c04f80970d92 0x1d445f85cf0766 0x17a400e83b106e2 0x3400380130532)) (q (w 0xa6400a800f118a 0x9200ac013001e 0x1dd43ad879f006a 0x540248bef0ee2) (w 0x27c2e786c9179a 0x4c4588007118a 0x1d445f8895012e 0x56006800f0016)))) (q (q (q (w 0x5400cc07f0031 0x9f414180c4802b 0xecc01b83af139a 0x1f403082990476) (w 0x4c01788250062 0x3c003800d0066 0x20a4101882e803b 0x5e2010c00d00ea)) (q (w 0x13400d4025800e 0x5400e8021004a 0x7d40348160803b 0x18cc0d4827b0542) (w 0x196c35a85fd197e 0x4c01786db19a6 0x151c252803f001a 0x1c2b880090b2a))) (q (q (w 0x4c45985cf001e 0xa64486800d00ea 0x4c00788b90062 0xc4002801d002a) (w 0x1600a80250026 0x1e019802f002d 0xe7c34481451885 0x17ac38581808013)) (q (w 0x9bc11686330286 0xc308801104ce 0xe7c01989ab0026 0xe4498870a802f) (w 0x4c00180670002 0x61cf80331356 0x5c03680ab18e1 0xe7c03a80010022)))))) (q (q (q (w 0x14a400980030012 0x6c007801d0236 0x6400a8013000a 0xcda002c09b0003) (w 0x26442888b0b9e 0x4c27c8021010e 0x14000800d00ea 0x14400f881e800b)) (q (w 0x4002800b0d1e 0x220402888b0800b 0x8a005c0010026 0x242007c03f1b16) (w 0x3741bd8803054a 0xfc003800f00e6 0x14000800d0066 0x25a41118c4a801f))) (q (q (w 0x15a42b68253000e 0x288c10e86990672 0x2a435289cd00e2 0x4c014800f111a) (w 0x21f4002800b012e 0x403a88851106 0x144462400580f2 0x2322003c0011116)) (q (w 0xc002888f00a2 0xe0008013000e 0x3403a80130011 0x1e400184f90002) (w 0x32 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h15 h28 h44 h48 h58 h59 h64 h75 h78 h79 h81 h91 h100 h112 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u120 (R u114 (R u100 Z2685 100) 114) 120)
  have u56 := (R u120 Z2859 120)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3901,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1026,Z1765,Z2824⟩,⟨⟨(R u100 Z182 100),Z4068,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1190,Z1957,(R u121 Z3028 121)⟩,⟨(R u78 Z497 78),(R u91 Z1425 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R Z1579 u15 15) u27 27),Z2425,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3926,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1053 21),(R u100 Z1845 100),(R u120 Z2888 120)⟩,⟨⟨(R u79 Z331 79),Z4093,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1222,(R u101 Z2000 101),(R Z3104 u116 116)⟩,⟨Z570,Z1447,(R u100 Z2263 100),Z3321⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1599 79),(R u114 Z2586 114),Z3637⟩⟩,⟨⟨⟨Z88,Z3997,Z88,Z88⟩,(R u21 Z1085 21),(R u37 Z1875 37),(R u57 Z2926 57)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2074 57),Z3178⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1511,(R u101 Z2317 101),Z3417⟩,⟨(R u114 Z927 114),Z1643,(R (R Z2620 u59 59) u179 179),Z3691⟩⟩,⟨⟨⟨Z147,Z4031,Z147,Z147⟩,(R u21 Z1142 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨Z463,Z4166,Z463,Z463⟩,Z1337,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3225⟩,⟨(R u78 Z717 78),(R u78 Z1540 78),(R u78 Z2373 78),Z3496⟩,⟨(R u91 Z980 91),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3907,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1037 u116 116),(R Z1787 u36 36),(R u120 Z2837 120)⟩,⟨⟨(R u100 Z186 100),Z4074,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1199,(R u37 Z1961 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z501,(R u91 Z1429 91),Z2217,(R u120 Z3295 120)⟩,⟨(R u48 Z796 48),(R u91 Z1584 91),(R Z2429 u112 112),Z3603⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3933,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u100 Z1853 100),(R u120 Z2899 120)⟩,⟨⟨(R u79 Z344 79),Z4099,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1226 120),(R u48 Z2026 48),(R u57 Z3112 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1458 21),(R Z2272 u112 112),Z3326⟩,⟨Z883,Z1614,(R (R u114 Z2591 114) u116 116),Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4011,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1107 85),(R u37 Z1882 37),(R u121 Z2930 121)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,Z1296,(R u121 Z2093 121),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u78 Z651 78),(R Z1521 u14 14),(R u48 Z2330 48),Z3424⟩,⟨Z936,Z1651,(R Z2642 u116 116),Z3746⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,(R u85 Z1157 85),(R u37 Z1908 37),(R u121 Z2973 121)⟩,⟨Z475,(R u91 Z1369 91),Z2154,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z721 78),Z1544,Z2382,Z3503⟩,⟨Z1001,Z1712,(R u120 (R u114 Z2790 114) 120),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3913,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1041 u116 116),(R u100 Z1798 100),(R u120 Z2841 120)⟩,⟨⟨(R u78 Z284 78),Z4081,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1214,(R u101 Z1985 101),Z3052⟩,⟨Z505,Z1433,(R Z2221 u75 75),Z3303⟩,⟨(R u79 (R u78 Z805 78) 79),Z1588,(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3609⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u100 Z1862 100),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z372,Z4114,Z372,Z372⟩,Z1235,(R u120 Z2047 120),(R u121 Z3132 121)⟩,⟨Z610,(R u85 Z1488 85),(R u37 Z2284 37),Z3352⟩,⟨(R Z908 u50 50),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2600,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4019,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u101 Z1890 101),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z414 1),Z4153,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2106 121),Z3200⟩,⟨(R u78 Z700 78),(R u78 Z1529 78),(R u48 Z2341 48),Z3430⟩,⟨(R Z962 u27 27),Z1656,(R (R (R Z2673 u36 36) u50 50) u56 56),Z3756⟩⟩,⟨⟨⟨Z173,Z4043,Z173,Z173⟩,(R u85 Z1168 85),(R u37 Z1914 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R Z484 u14 14),(R u91 (R Z1390 u75 75) 91),Z2166,Z3241⟩,⟨(R u79 Z760 79),Z1553,(R u48 Z2388 48),Z3521⟩,⟨(R (R Z1013 u28 28) u148 148),(R u114 (R u100 Z1750 100) 114),(R u120 Z2794 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1048 21),Z1808,Z2851⟩,⟨⟨(R u78 Z291 78),Z4089,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u120 Z1218 120),(R u101 Z1996 101),(R Z3100 u116 116)⟩,⟨(R (R Z538 u15 15) u27 27),Z1438,Z2253,Z3317⟩,⟨(R u79 Z811 79),(R u79 Z1595 79),Z2488,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3987,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R (R u100 Z1868 100) u116 116),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R Z379 u136 136),Z4121,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u121 (R u91 Z1265 91) 121),(R u120 (R u100 Z2056 100) 120),(R u121 Z3144 121)⟩,⟨(R Z614 u75 75),Z1500,(R u101 Z2307 101),Z3380⟩,⟨Z923,Z1639,(R (R Z2615 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1328,Z2135,Z3208⟩,⟨(R u78 Z707 78),(R u78 Z1536 78),Z2361,Z3489⟩,⟨(R u91 Z970 91),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3799⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4048,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1180,(R u101 Z1936 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u78 Z491 78),(R u91 Z1421 91),Z2170,Z3259⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z1575 u27 27),(R Z2408 u15 15),Z3545⟩,⟨Z1017,(R u114 (R u100 Z1754 100) 114),(R u114 Z2798 114),Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3903,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1027,Z1782,Z2826⟩,⟨⟨(R u100 Z183 100),Z4069,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1193,Z1958,(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u78 Z498 78),(R u91 Z1426 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3291⟩,⟨Z777,(R u91 Z1580 91),(R u79 Z2426 79),Z3598⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1057 21),(R u100 Z1846 100),(R u120 Z2889 120)⟩,⟨⟨(R u79 Z334 79),Z4094,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1223 120),Z2009,Z3105⟩,⟨Z576,(R u21 Z1449 21),(R u100 Z2264 100),Z3322⟩,⟨(R u21 (R u1 Z842 1) 21),Z1606,(R (R u114 Z2588 114) u116 116),Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4003,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),(R u37 Z1876 37),(R u57 Z2927 57)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R u121 Z1280 121),(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1513,(R u101 Z2320 101),Z3418⟩,⟨(R u114 Z928 114),Z1645,Z2636,Z3694⟩⟩,⟨⟨⟨Z149,Z4032,Z149,Z149⟩,(R u21 Z1143 21),Z1905,(R u121 Z2943 121)⟩,⟨⟨Z469,Z4167,Z469,Z469⟩,Z1338,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3226⟩,⟨(R u78 Z718 78),Z1541,(R u78 Z2374 78),Z3498⟩,⟨(R u91 Z982 91),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3908,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1038 u116 116),(R Z1788 u36 36),(R u120 Z2838 120)⟩,⟨⟨(R u100 Z187 100),Z4076,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1205 u56 56),(R u37 Z1969 37),(R u121 Z3039 121)⟩,⟨(R u78 Z502 78),(R u91 Z1430 91),(R Z2218 u75 75),Z3297⟩,⟨(R u48 Z797 48),(R u91 (R u79 Z1585 79) 91),(R u48 Z2437 48),Z3604⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3934,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u100 Z1855 100),(R u120 Z2900 120)⟩,⟨⟨(R u79 Z346 79),Z4100,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1227 120),(R (R Z2034 u36 36) u56 56),(R u57 Z3117 57)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1475 85),Z2276,Z3327⟩,⟨Z894,Z1620,(R u114 Z2592 114),Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),(R u37 Z1885 37),(R u121 Z2931 121)⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,Z1305,(R u121 Z2096 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z656 79),(R Z1524 u14 14),(R u48 Z2332 48),Z3425⟩,⟨Z943,Z1653,(R Z2644 u116 116),Z3747⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4037,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1159 85),(R u37 Z1910 37),(R u121 (R u114 Z2974 114) 121)⟩,⟨Z479,(R u91 Z1372 91),Z2156,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z722 78),(R u78 Z1545 78),(R u48 Z2383 48),Z3506⟩,⟨Z1008,Z1730,(R u120 (R u114 Z2791 114) 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u100 Z1799 100),(R u120 Z2842 120)⟩,⟨⟨(R u78 Z287 78),Z4082,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u120 Z1215 120),(R u101 Z1986 101),Z3091⟩,⟨Z516,Z1434,(R Z2222 u75 75),(R u120 Z3305 120)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u79 Z1589 79),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R u100 Z1865 100) u116 116),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z375 u136 136),Z4117,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 Z1242 57),(R u120 (R u100 Z2049 100) 120),(R u121 Z3137 121)⟩,⟨Z611,(R u85 Z1490 85),(R u37 Z2287 37),Z3353⟩,⟨Z920,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2606,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z3205⟩,⟨(R u78 Z704 78),Z1530,(R u48 Z2343 48),Z3447⟩,⟨(R u91 Z967 91),Z1657,Z2700,Z3765⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4044,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1169 85),(R u101 Z1932 101),(R u121 Z2978 121)⟩,⟨(R u78 Z486 78),(R u91 (R Z1391 u75 75) 91),Z2167,Z3246⟩,⟨(R u79 Z765 79),Z1557,(R u48 Z2390 48),Z3522⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1751 100),(R u120 Z2795 120),Z3867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1049 21),Z1809,Z2852⟩,⟨⟨(R u78 Z293 78),Z4090,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1219,(R u101 Z1997 101),Z3101⟩,⟨Z565,Z1439,(R u100 Z2257 100),Z3318⟩,⟨(R u78 Z814 78),(R u91 (R u79 Z1596 79) 91),(R Z2511 u50 50),Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R (R u100 Z1869 100) u116 116),(R u57 Z2923 57)⟩,⟨⟨Z380,Z4122,Z380,Z380⟩,(R u121 Z1268 121),Z2064,(R u121 Z3150 121)⟩,⟨(R Z615 u75 75),Z1501,(R u101 Z2310 101),Z3390⟩,⟨(R u114 Z924 114),Z1640,(R (R Z2616 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4027,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1131 21),(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨⟨(R Z455 u75 75),Z4160,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1331,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3209⟩,⟨(R u78 Z709 78),Z1537,(R u78 Z2362 78),Z3491⟩,⟨(R u91 Z971 91),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,Z1182,(R u101 Z1937 101),(R u121 Z2982 121)⟩,⟨(R u78 Z492 78),(R u91 Z1422 91),Z2181,Z3260⟩,⟨(R u79 (R Z773 u75 75) 79),(R (R Z1576 u15 15) u27 27),Z2420,Z3546⟩,⟨Z1020,(R u114 Z1755 114),Z2799,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3904,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1029,Z1784,(R Z2829 u56 56)⟩,⟨⟨Z184,Z4072,Z184,Z184⟩,Z1194,(R u37 Z1959 37),(R u121 Z3036 121)⟩,⟨Z499,(R u91 Z1427 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3292 120)⟩,⟨Z794,(R u79 Z1582 79),(R u79 Z2427 79),Z3601⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1848 100),(R u120 Z2893 120)⟩,⟨⟨(R u79 Z335 79),Z4097,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1224 120),Z2011,(R u57 Z3106 57)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1452 21),Z2265,Z3323⟩,⟨(R u21 (R u1 Z847 1) 21),Z1608,(R (R u114 Z2589 114) u116 116),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),(R u37 Z1879 37),(R u57 Z2928 57)⟩,⟨⟨Z403,Z4130,Z403,Z403⟩,Z1288,(R u57 Z2080 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1515,Z2325,Z3420⟩,⟨(R u114 Z929 114),Z1647,Z2639,Z3699⟩⟩,⟨⟨⟨Z152,Z4033,Z152,Z152⟩,(R u21 Z1144 21),(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨Z473,Z1339,Z2144,Z3227⟩,⟨(R u78 Z719 78),(R u78 Z1542 78),(R u78 Z2375 78),Z3500⟩,⟨(R Z985 u81 81),(R u101 (R u65 Z1703 65) 101),Z2753,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3911,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1039 u116 116),(R u100 Z1796 100),(R u120 Z2839 120)⟩,⟨⟨Z188,Z4077,Z188,Z188⟩,(R Z1206 u56 56),(R u37 Z1970 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u78 Z503 78),Z1431,(R Z2219 u75 75),(R u120 Z3299 120)⟩,⟨(R (R Z798 u14 14) u15 15),(R u91 Z1586 91),(R u48 Z2439 48),Z3606⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3935,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R u100 Z1857 100),(R u120 Z2901 120)⟩,⟨⟨(R Z349 u69 69),Z4101,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1228 120),(R u120 (R u100 Z2043 100) 120),(R u57 Z3118 57)⟩,⟨Z605,(R u85 Z1481 85),(R u37 Z2278 37),Z3328⟩,⟨Z897,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R u114 Z2593 114) u116 116),Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4015,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z408 1),Z4149,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2100 121),Z3187⟩,⟨(R u79 Z660 79),(R Z1525 u14 14),Z2335,Z3427⟩,⟨Z946,Z1654,(R Z2645 u116 116),Z3749⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4039,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1166 85),(R u37 Z1911 37),(R u121 Z2975 121)⟩,⟨(R Z480 u14 14),(R u91 (R Z1388 u75 75) 91),Z2164,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z723 78),(R u78 Z1546 78),(R u48 Z2385 48),Z3517⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z1735 u36 36) u50 50),(R u120 (R u114 Z2792 114) 120),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3916,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1045 21),(R u100 Z1800 100),Z2849⟩,⟨⟨(R u78 Z288 78),Z4083,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1216,(R u101 Z1987 101),Z3097⟩,⟨Z521,Z1436,(R u100 Z2251 100),(R u120 Z3308 120)⟩,⟨(R u79 Z808 79),(R u91 (R u79 Z1591 79) 91),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3611⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3981,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u100 Z1866 100),(R u120 Z2909 120)⟩,⟨⟨(R Z377 u136 136),Z4118,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u57 Z1245 57),(R u100 Z2050 100),(R u121 Z3138 121)⟩,⟨(R Z612 u75 75),(R u85 Z1493 85),(R Z2299 u173 173),Z3357⟩,⟨Z921,Z1635,Z2610,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),Z4157,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1325,Z2112,Z3206⟩,⟨(R u78 Z705 78),(R u78 Z1532 78),Z2346,Z3473⟩,⟨Z968,Z1658,(R u37 (R u21 Z2710 21) 37),Z3773⟩⟩,⟨⟨⟨Z175,Z4045,Z175,Z175⟩,(R u85 Z1170 85),(R u101 Z1933 101),(R u121 Z2979 121)⟩,⟨Z488,(R u91 (R Z1392 u75 75) 91),Z2168,Z3247⟩,⟨(R u79 Z770 79),Z1562,Z2394,Z3524⟩,⟨(R (R Z1015 u28 28) u148 148),(R u114 (R u100 Z1752 100) 114),(R u114 Z2796 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3923,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1050 21),Z1811,Z2858⟩,⟨⟨(R Z296 u69 69),Z4091,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R u101 Z1998 101),(R Z3102 u116 116)⟩,⟨Z566,Z1440,(R u100 Z2258 100),Z3319⟩,⟨(R u78 Z815 78),(R u91 Z1597 91),(R u121 (R u114 Z2516 114) 121),Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R (R u100 Z1870 100) u116 116),(R u57 Z2924 57)⟩,⟨⟨Z385,Z4123,Z385,Z385⟩,(R u121 Z1271 121),(R u57 Z2067 57),Z3155⟩,⟨(R Z616 u75 75),Z1504,(R u101 Z2311 101),Z3412⟩,⟨(R u114 Z925 114),Z1641,(R (R Z2618 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,(R u21 Z1133 21),(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,Z1335,(R (R Z2139 u44 44) u170 170),Z3210⟩,⟨(R u78 Z712 78),(R u78 Z1538 78),(R u78 Z2365 78),Z3493⟩,⟨Z972,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3811⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4065,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1187,(R u101 Z1938 101),(R u121 Z3026 121)⟩,⟨Z495,(R u91 Z1423 91),Z2188,Z3261⟩,⟨(R u79 Z774 79),(R Z1577 u15 15),(R u79 Z2421 79),Z3555⟩,⟨Z1021,(R u114 Z1757 114),Z2806,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3905,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1036,Z1785,(R Z2830 u56 56)⟩,⟨⟨(R u100 Z185 100),Z4073,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1196,(R u37 Z1960 37),(R u121 Z3037 121)⟩,⟨Z500,(R u91 Z1428 91),Z2201,Z3294⟩,⟨(R u48 Z795 48),Z1583,(R u79 Z2428 79),Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3930,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1060 85),(R u100 Z1849 100),(R u120 Z2894 120)⟩,⟨⟨(R u79 Z343 79),Z4098,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1225,(R u48 Z2020 48),(R u57 Z3111 57)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1456 21),(R u100 Z2269 100),Z3325⟩,⟨(R u21 (R u1 Z849 1) 21),Z1609,(R (R u114 Z2590 114) u116 116),Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4006,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u37 Z1880 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,Z1294,Z2086,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1518,Z2329,Z3422⟩,⟨(R Z930 u81 81),Z1650,(R Z2641 u116 116),Z3742⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,(R u85 Z1156 85),(R u37 Z1907 37),(R u121 Z2945 121)⟩,⟨Z474,Z1340,Z2147,Z3231⟩,⟨(R u78 Z720 78),(R u78 Z1543 78),(R Z2376 u112 112),Z3501⟩,⟨Z989,(R u101 (R u65 Z1704 65) 101),(R (R Z2776 u50 50) u56 56),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3912,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1040 u116 116),(R u100 Z1797 100),(R u120 Z2840 120)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4078,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1213,(R u37 Z1972 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u78 Z504 78),Z1432,(R Z2220 u75 75),(R u120 Z3301 120)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u79 Z1587 79),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3608⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u100 Z1859 100),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,Z1229,(R u100 Z2044 100),Z3129⟩,⟨Z607,(R u85 Z1482 85),(R u37 Z2281 37),Z3351⟩,⟨(R Z906 u50 50),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1110 85),(R u101 Z1889 101),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z411 1),Z4152,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z3198⟩,⟨(R u78 Z698 78),Z1527,(R u48 Z2340 48),Z3428⟩,⟨(R Z957 u27 27),Z1655,Z2656,Z3752⟩⟩,⟨⟨⟨Z172,Z4040,Z172,Z172⟩,(R u85 Z1167 85),(R u37 Z1913 37),(R u121 Z2976 121)⟩,⟨(R Z481 u14 14),(R u91 Z1389 91),Z2165,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z754 79),Z1548,(R u48 Z2387 48),Z3519⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1749 100),(R u120 Z2793 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u100 Z1801 100),Z2850⟩,⟨⟨(R u78 Z290 78),Z4084,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u120 Z1217 120),(R u101 Z1995 101),(R Z3099 u116 116)⟩,⟨(R (R Z533 u15 15) u27 27),Z1437,Z2252,(R Z3313 u112 112)⟩,⟨(R u79 Z809 79),(R u91 Z1592 91),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R (R u100 Z1867 100) u116 116),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z378 u136 136),Z4119,(R Z378 u136 136),(R Z378 u136 136)⟩,(R Z1256 u27 27),(R u120 Z2053 120),(R u121 Z3143 121)⟩,⟨(R Z613 u75 75),Z1496,(R u101 Z2304 101),Z3359⟩,⟨(R u114 Z922 114),Z1637,Z2613,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4023,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1326,Z2117,Z3207⟩,⟨(R u78 Z706 78),Z1533,(R Z2354 u14 14),Z3488⟩,⟨Z969,Z1659,(R u37 (R u21 Z2716 21) 37),Z3774⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4047,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1171 85),(R u101 Z1934 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z489,(R u91 (R Z1393 u75 75) 91),Z2169,Z3258⟩,⟨(R u79 (R Z771 u75 75) 79),(R (R Z1574 u15 15) u27 27),Z2399,Z3525⟩,⟨Z1016,(R u100 Z1753 100),(R u114 Z2797 114),Z3870⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,(R u21 Z1052 21),Z1817,(R u120 Z2887 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4092,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1221 120),(R u101 Z1999 101),(R Z3103 u116 116)⟩,⟨Z567,Z1446,Z2259,Z3320⟩,⟨(R u78 Z817 78),(R u91 (R u79 Z1598 79) 91),(R u114 Z2574 114),Z3635⟩⟩,⟨⟨⟨Z87,Z3995,Z87,Z87⟩,(R u21 Z1083 21),(R u37 Z1873 37),(R u57 Z2925 57)⟩,⟨⟨Z396,Z4126,Z396,Z396⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2070 57),Z3158⟩,⟨Z617,Z1507,(R u101 Z2316 101),Z3415⟩,⟨Z926,Z1642,(R (R Z2619 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨Z146,Z4029,Z146,Z146⟩,(R u21 Z1140 21),(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨⟨Z462,Z4165,Z462,Z462⟩,Z1336,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3211⟩,⟨(R u78 Z713 78),Z1539,Z2372,Z3495⟩,⟨(R u91 Z979 91),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3813⟩⟩,⟨⟨⟨Z181,Z4066,Z181,Z181⟩,Z1188,(R u101 Z1939 101),(R u121 Z3027 121)⟩,⟨(R u78 Z496 78),(R u91 Z1424 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R Z1578 u15 15) u27 27),(R u79 Z2424 79),Z3557⟩,⟨Z1023,(R u114 Z1758 114),Z2823,Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
