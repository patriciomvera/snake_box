import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2743082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772057652) (lf 57349) (lf 57349)) (lf 26391030824968) (lf 1062963875027648652) (lf 1085498367919587504)) (node (node (lf 11342585993) (lf 136354877866086) (lf 11342585993) (lf 11342585993)) (lf 8781505959783715618958) (lf 423386199232135190) (lf 69827243663455)) (node (lf 188423) (lf 8254906427) (lf 53332622934096) (lf 3309885)) (node (lf 6509830173) (lf 1728707) (lf 1925227) (lf 131951059927056))) (node (node (node (lf 873787397950718084) (lf 17046683702) (lf 873787397950718084) (lf 873787397950718084)) (lf 876603) (lf 16040845519) (lf 2056419)) (node (node (lf 113811198713999) (lf 139654889193596) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833321) (lf 16846151899) (lf 3227907)) (node (lf 17593662603272) (lf 16980091067) (lf 8634112179769926238370) (lf 3342663)) (node (lf 29140078370853) (lf 12027664488512300269574) (lf 68726792429613) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 16644595832) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 132505178595473) (lf 16712122600)) (node (lf 1812111379) (lf 837768498751226002) (lf 1826911) (lf 3260687)) (node (lf 51129237069845) (lf 4228341815) (lf 61029808365607) (lf 3277149)) (node (lf 125906229502117) (lf 1044949476048404616) (lf 1957999) (lf 15302156388))) (node (node (node (lf 11208417415) (lf 15033262176) (lf 11208417415) (lf 11208417415)) (lf 3288719375) (lf 1728659) (lf 17114816699)) (node (lf 3557007381) (lf 846776247694688404) (lf 8523604047) (lf 3195179)) (node (lf 6375612431) (lf 12685090993) (lf 15638257893) (lf 3252619)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 132507191861423) (lf 125355600674856)))) (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 6789194545579406164104) (lf 7449747535) (lf 1085497268139327664)) (node (node (lf 42333143932933) (lf 16108052592) (lf 42333143932933) (lf 42333143932933)) (lf 62125695688721) (lf 1108007568553951382) (lf 69827176546366)) (node (lf 5838659591) (lf 1548349) (lf 53332488618016) (lf 3277119)) (node (lf 15100813469) (lf 1459221259480481796) (lf 1007723) (lf 10469269532))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 1409392645) (lf 1409392645)) (lf 1532077) (lf 53331750412305) (lf 1859763)) (node (lf 26940249612297) (lf 16174686377) (lf 1126021967331868826) (lf 3293443)) (node (lf 2147647496) (lf 12685058221) (lf 59380406698052) (lf 3260747)) (node (lf 55528088969221) (lf 13893165191) (lf 132507057823949) (lf 139648446742556))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 132506252353741) (lf 16712007864)) (node (lf 10134659219) (lf 33538661720085) (lf 53332690001999) (lf 3277077)) (node (lf 51131384569877) (lf 69823216672815) (lf 60480052543526) (lf 3309923)) (node (lf 8412526040113556504708) (lf 647245) (lf 69826572574799) (lf 16107462768))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 14161584277) (lf 68726792364093)) (node (lf 99516339626131) (lf 34088551858198) (lf 140202833862871) (lf 3326251)) (node (lf 279240770828025870) (lf 104466222612656) (lf 16712016103) (lf 10939924496)) (node (lf 127004935774343) (lf 7315529805) (lf 8855513644349823500462) (lf 131952670539816)))) (node (node (node (node (lf 1106053) (lf 15033172022) (lf 1106053) (lf 1106053)) (lf 8560118009301034123400) (lf 5302181903) (lf 811091)) (node (node (lf 112710479126669) (lf 16913358972) (lf 112710479126669) (lf 112710479126669)) (lf 11215841098488869093392) (lf 1794139) (lf 1148555360443678910)) (node (lf 47832446984199) (lf 33538661785629) (lf 15101313184) (lf 3227973)) (node (lf 319523) (lf 1613957) (lf 2056427) (lf 10469425180))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 62128917192721) (lf 16712130791)) (node (lf 2951695233922430500872) (lf 3691421747) (lf 68725987057741) (lf 3211529)) (node (lf 120407060603027) (lf 16980091053) (lf 130307766132933) (lf 3211601)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 132507057627309) (lf 1335350))) (node (node (node (lf 4764917767) (lf 14362173526) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 16174948497) (lf 8389615675)) (node (lf 10403111059) (lf 32988905898004) (lf 6510338127) (lf 3227941)) (node (lf 103914654638229) (lf 17114325179) (lf 9076870068535266394310) (lf 3244397)) (node (lf 30239321546759) (lf 876635) (lf 110620845065368920025317422) (lf 17046683683))) (node (node (node (lf 2751537157) (lf 15772450916) (lf 2751537157) (lf 2751537157)) (lf 4058562945784431820814) (lf 14094467220) (lf 563017030879117372)) (node (lf 10537312389) (lf 16711622837) (lf 1008928926708973774) (lf 3260721)) (node (lf 423372451980951566) (lf 103366442483872) (lf 132506789388457) (lf 9664225296)) (node (lf 1384489) (lf 6241755149) (lf 62129856946225) (lf 12080037940)))) (node (node (node (node (lf 1335431) (lf 1925174) (lf 1335431) (lf 1335431)) (lf 876589) (lf 14966989007) (lf 2056439)) (node (node (lf 918828892453707908) (lf 138554572243056) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849705) (lf 6241869851) (lf 9408965512754617893054)) (node (lf 2214780949) (lf 11658617006051033448476) (lf 1859683) (lf 3162439)) (node (lf 1368227) (lf 1630279) (lf 62129722662957) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 1925315) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 16174948559) (lf 16577781975)) (node (lf 7674638256168252850312) (lf 3691405331) (lf 12839366271999406604316) (lf 3260685)) (node (lf 981886983818403986) (lf 139100905971869) (lf 1044961022799544484) (lf 3162451)) (node (lf 99517145063557) (lf 14027366537) (lf 9298240007368016167084) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 5839151123) (lf 17114833147)) (node (lf 1946329107) (lf 101716973625493) (lf 8523604059) (lf 3227943)) (node (lf 846764701413179532) (lf 12819341473) (lf 9076870068535266164902) (lf 3244399)) (node (lf 56628540203047) (lf 1925325) (lf 132507192058063) (lf 11274838056))) (node (node (node (lf 9731907719) (lf 139653278580836) (lf 9731907719) (lf 9731907719)) (lf 11745419407) (lf 51682885648454) (lf 16980590780)) (node (lf 1237015) (lf 4228358203) (lf 53332690051153) (lf 3227955)) (node (lf 270353) (lf 680003) (lf 136905372803241) (lf 125353990062096)) (node (lf 26940786647049) (lf 14027432077) (lf 62129789829168) (lf 123157382692916))))) (node (node (node (node (node (lf 155653) (lf 131953475846196) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 1695823) (lf 8892402629997261095088)) (node (node (lf 756683911430455428) (lf 138553901154406) (lf 756683911430455428) (lf 756683911430455428)) (lf 1450033) (lf 135804653068439) (lf 69827243663423)) (node (lf 450583) (lf 12819341499) (lf 436900847076114464) (lf 3326269)) (node (lf 6509830161) (lf 1859779) (lf 893035) (lf 136349106503696))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 2056403)) (node (lf 113261375783055) (lf 11879686289) (lf 14967070875) (lf 3252619)) (node (lf 2147663892) (lf 103916399665309) (lf 1876069) (lf 3162443)) (node (lf 55528357437477) (lf 12027736546106338197510) (lf 110016824881924623630434348) (lf 131951865233436))) (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 15101206733) (lf 136905708339384)) (node (lf 5570207763) (lf 1482805) (lf 53332690034775) (lf 3326223)) (node (lf 33537319477269) (lf 69823216705591) (lf 56631493189671) (lf 3342685)) (node (lf 125906229436549) (lf 127556637982856) (lf 69826572574823) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 15772418144) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 14698602707) (lf 2072701)) (node (lf 3556941829) (lf 846777897163456660) (lf 123710025195735) (lf 3244331)) (node (lf 6375858209) (lf 12685090977) (lf 136905372803303) (lf 3187075)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 140203773452495) (lf 126455112319016)))) (node (node (node (node (lf 548871) (lf 548918) (lf 548871) (lf 548871)) (lf 8560118009301034123428) (lf 5436465167) (lf 1007715)) (node (node (lf 9887797121271134789636) (lf 16643981419) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26941055115281) (lf 1108003719927611542) (lf 69827176415294)) (node (lf 5838921751) (lf 33539064504349) (lf 123710025113761) (lf 3350935)) (node (lf 15100813457) (lf 1679557) (lf 1941739) (lf 10940022812))) (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 62128917192781) (lf 1728691)) (node (lf 44533509398537) (lf 132503030800529) (lf 68725987057755) (lf 3326211)) (node (lf 1269787) (lf 12685058205) (lf 59380406698020) (lf 3293515)) (node (lf 55528894341157) (lf 15503909063) (lf 132507057823917) (lf 11275624488))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 123709085556881) (lf 2056315)) (node (lf 10403094675) (lf 32988906012708) (lf 69825498701911) (lf 3277083)) (node (lf 3394471143134332141588) (lf 8523341879) (lf 495452590436827174) (lf 3342691)) (node (lf 1368103) (lf 745549) (lf 69826572574767) (lf 16644333688))) (node (node (node (lf 1140924423) (lf 139653010145376) (lf 1140924423) (lf 1140924423)) (lf 4228243471) (lf 1720516) (lf 68727664902236)) (node (lf 10537312403) (lf 30239925518358) (lf 140202833862863) (lf 3178801)) (node (lf 423355958903881742) (lf 104466222612640) (lf 15638257833) (lf 92368640737296)) (node (lf 127005338427527) (lf 6241755205) (lf 9372026984762365821102) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 15301640246) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 7449862223) (lf 811059)) (node (node (lf 112711552966797) (lf 17046683755) (lf 112711552966797) (lf 112711552966797)) (lf 11216124826914795126824) (lf 6376104027) (lf 1148555360443547838)) (node (lf 10134634630) (lf 68723570810925) (lf 123709957996704) (lf 3260741)) (node (lf 417827) (lf 15369543813) (lf 1941613) (lf 10469531676))) (node (node (node (lf 11074084997) (lf 876611) (lf 11074084997) (lf 11074084997)) (lf 1532067) (lf 12396644407632502292496) (lf 16712130775)) (node (lf 2951695242168969052168) (lf 3959857203) (lf 53332555702301) (lf 3293449)) (node (lf 102265051635858) (lf 16980091037) (lf 128108474179749) (lf 3244369)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 139104127590605) (lf 548899))) (node (node (node (lf 4765048839) (lf 15772336214) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 132506252353681) (lf 8523833435)) (node (lf 12013723795) (lf 101716973740181) (lf 8523620447) (lf 3309861)) (node (lf 720662262378037388) (lf 17114325167) (lf 9076870068535266394278) (lf 3342701)) (node (lf 56628540153895) (lf 12175328519692063703106) (lf 110621361578709332567638062) (lf 17046986878))) (node (node (node (lf 2751602697) (lf 131956697071716) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 1605780) (lf 68726725247036)) (node (lf 12147990677) (lf 16711622825) (lf 1144037465621479630) (lf 3309873)) (node (lf 1318945) (lf 1597507) (lf 16712016101) (lf 13087408144)) (node (lf 26940786663461) (lf 3984911095072614285324) (lf 62129856716849) (lf 12080144436)))) (node (node (node (node (lf 1597575) (lf 16107044918) (lf 1597575) (lf 1597575)) (lf 385059) (lf 16040730831) (lf 2023651)) (node (node (lf 5301739535) (lf 139654083887216) (lf 5301739535) (lf 5301739535)) (lf 11879702673) (lf 6376087635) (lf 3162371)) (node (lf 2214780937) (lf 11658900734477227884572) (lf 6913040483) (lf 3211591)) (node (lf 1466531) (lf 56630687948871) (lf 68727060930637) (lf 125354795368476))) (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 14027448465) (lf 1144050661371723990)) (node (lf 7674638256168252833928) (lf 92484965266054652776169490) (lf 12839492374438441861148) (lf 3162383)) (node (lf 119859250946194) (lf 139100905906333) (lf 1062975421309026468) (lf 3277139)) (node (lf 125906229469349) (lf 15637979273) (lf 8855504637150434525356) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 139652339056726) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 12470404365078690807826) (lf 16980599003)) (node (lf 3556941843) (lf 846777897163571364) (lf 69825364418639) (lf 3260711)) (node (lf 4228128795) (lf 12819308721) (lf 9076870067985174806694) (lf 3285391)) (node (lf 56628540137479) (lf 1794255) (lf 132507192058031) (lf 13087604776))) (node (node (node (lf 11342520455) (lf 15435915366) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 51682885648406) (lf 139105000063164)) (node (lf 188435) (lf 4094124083) (lf 53332690051105) (lf 3178813)) (node (lf 794657) (lf 811075) (lf 16175145129) (lf 126453501706256)) (node (lf 26391030841380) (lf 15906480325) (lf 62129789599792) (lf 125356405981236))))) (node (node (node (node (node (lf 286725) (lf 136351522422836) (lf 286725) (lf 286725)) (lf 128105521160359) (lf 5436465223) (lf 1085498367919390896)) (node (node (lf 1155085) (lf 139653412798566) (lf 1155085) (lf 1155085)) (lf 26941189333009) (lf 1108007568553951430) (lf 69826438225983)) (node (lf 712727) (lf 12685107355) (lf 53332622934048) (lf 3211583)) (node (lf 10805813393) (lf 1613893) (lf 909419) (lf 138548129792016))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 1712209) (lf 2056371)) (node (lf 1187857) (lf 16174686381) (lf 14698569883) (lf 3260675)) (node (lf 1476558856) (lf 139100906021045) (lf 59930162520101) (lf 3195211)) (node (lf 29139809902597) (lf 14430101703) (lf 110016824868412175078228012) (lf 136349911810076))) (node (node (node (lf 1006706695) (lf 16913031292) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 16174948557) (lf 16712122552)) (node (lf 5570224147) (lf 33538661834789) (lf 69825498701915) (lf 3178773)) (node (lf 51129505521685) (lf 8523341883) (lf 61029808136231) (lf 3318163)) (node (lf 6641602578041397330052) (lf 127557309087880) (lf 62129856897103) (lf 1335403))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 14430134419) (lf 68727732019293)) (node (lf 29139004465157) (lf 34638307581975) (lf 140202833862875) (lf 3260715)) (node (lf 4228079639) (lf 12685025441) (lf 16175145191) (lf 3219847)) (node (lf 96218610196615) (lf 5436448837) (lf 140203773452463) (lf 11275165736)))) (node (node (node (node (lf 548883) (lf 1597494) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 6375989319) (lf 1007699)) (node (node (lf 86321394720901) (lf 16644923512) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672361) (lf 1108007568553853078) (lf 69826371108926)) (node (lf 47832446984211) (lf 68723570860085) (lf 15101313232) (lf 3178821)) (node (lf 123156108116112) (lf 15369609413) (lf 1958123) (lf 92369446043676))) (node (node (node (lf 4630683653) (lf 15302418532) (lf 4630683653) (lf 4630683653)) (lf 1433763) (lf 53331750395921) (lf 1126035161941164210)) (node (lf 44533509529617) (lf 16174686353) (lf 53332555816989) (lf 3350935)) (node (lf 6107144219) (lf 16980091061) (lf 55531914428452) (lf 3342667)) (node (lf 55528894275589) (lf 14430036103) (lf 139104396091597) (lf 12080930868))) (node (node (node (lf 1543626759) (lf 125358687682646) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 16175079633) (lf 8523849851)) (node (lf 12013707411) (lf 32988906012692) (lf 6510338135) (lf 3293467)) (node (lf 88521223397525) (lf 8523341871) (lf 56631426072614) (lf 3178861)) (node (lf 30239724216359) (lf 876621) (lf 69826438291535) (lf 16912449571))) (node (node (node (lf 2751537159) (lf 126459138850916) (lf 2751537159) (lf 2751537159)) (lf 7449600047) (lf 1720468) (lf 68727664902204)) (node (lf 12147925139) (lf 34088551759894) (lf 140202699612375) (lf 3211569)) (node (lf 423372451980984342) (lf 104466222547104) (lf 136905372803301) (lf 98965710602256)) (node (lf 783718705347707014) (lf 7315497029) (lf 1974385) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 15435874358) (lf 1597573) (lf 1597573)) (lf 385069) (lf 7449731087) (lf 679987)) (node (node (lf 918820095555379332) (lf 17047576702) (lf 918820095555379332) (lf 918820095555379332)) (lf 11216124826914795126800) (lf 6241869907) (lf 1148555359906676926)) (node (lf 14362534034) (lf 68723570810909) (lf 123709957996704) (lf 3293509)) (node (lf 811043) (lf 15369609413) (lf 68727060930661) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 1925187) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 12396716465226540220432) (lf 17114783975)) (node (lf 6493974569610265067656) (lf 3557187603) (lf 68725987057693) (lf 3326217)) (node (lf 119857237680274) (lf 103915996946589) (lf 1062977070778040516) (lf 3293521)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 139104127590573) (lf 1335363))) (node (node (node (lf 2582715319200744800263) (lf 131955757547606) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 15906349229) (lf 1728595) (lf 8523833403)) (node (lf 14161240211) (lf 99517816152213) (lf 69825364451415) (lf 3326245)) (node (lf 846764701413228692) (lf 139650796044462) (lf 8781695141208057757862) (lf 3162479)) (node (lf 56627600613383) (lf 1695949) (lf 110621361574202983892762670) (lf 98967321215016))) (node (node (node (lf 9740061023700435124228) (lf 136354743648356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 1761367) (lf 16980590828)) (node (lf 12147925125) (lf 136351858458792) (lf 1144036915530088654) (lf 3326257)) (node (lf 270365) (lf 565315) (lf 15638241449) (lf 117657408552976)) (node (lf 22542605918217) (lf 14027432133) (lf 62129722499121) (lf 13087703092)))) (node (node (node (node (lf 1335443) (lf 16643981366) (lf 1335443) (lf 1335443)) (lf 483375) (lf 14966972615) (lf 2023635)) (node (node (lf 9961593105863934074886) (lf 138555109113976) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16174686383) (lf 6107586587) (lf 3187075)) (node (lf 2214764553) (lf 12685107381) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 1859747) (lf 56630687883271) (lf 68727060930605) (lf 126454307012636))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 132506252353743) (lf 2039929)) (node (lf 1204243) (lf 12550840499) (lf 12839492372788972978204) (lf 3211535)) (node (lf 1286173) (lf 9298010295745849426076) (lf 1062977070777794724) (lf 3342675)) (node (lf 125905424130181) (lf 127557309087940) (lf 9298240007368015970476) (lf 15033720928))) (node (node (node (lf 10134610055) (lf 125359358771296) (lf 10134610055) (lf 10134610055)) (lf 3288719399) (lf 1761491) (lf 16980598971)) (node (lf 29139004465171) (lf 846777897163571348) (lf 6376054863) (lf 3309863)) (node (lf 6375612443) (lf 12819308705) (lf 132506789404901) (lf 3309935)) (node (lf 88858040197222780681601030) (lf 1925327) (lf 140203907735759) (lf 117659019165736))) (node (node (node (lf 9731907717) (lf 15772467302) (lf 9731907717) (lf 9731907717)) (lf 12819226767) (lf 47834259308566) (lf 16980476092)) (node (lf 3691175955) (lf 8254890043) (lf 53332689952801) (lf 3244349)) (node (lf 6509830161) (lf 1614019) (lf 16712016041) (lf 9664552976)) (node (lf 22542538801160) (lf 13758931085) (lf 62129655382064) (lf 126455917625396))))) (node (node (node (node (node (lf 548869) (lf 138550545711156) (lf 548869) (lf 548869)) (lf 128104984289445) (lf 6376005711) (lf 1085498367650955440)) (node (node (lf 42333143965709) (lf 16107044971) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688745) (lf 999917328870719638) (lf 69827176546398)) (node (lf 3691175943) (lf 9224227824150620029082) (lf 53332622835744) (lf 3244351)) (node (lf 123705863938193) (lf 1459208065340948484) (lf 876643) (lf 139647641436176))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 1417379) (lf 62128917192783) (lf 1859795)) (node (lf 44531361898505) (lf 11879653521) (lf 16846119067) (lf 3285391)) (node (lf 2147663880) (lf 139100906021021) (lf 59930162274341) (lf 3244363)) (node (lf 55528894308389) (lf 15503843527) (lf 139104396091621) (lf 138548935098396))) (node (node (node (lf 1543577607) (lf 17046683715) (lf 1543577607) (lf 1543577607)) (lf 3984766962290204639244) (lf 14027432081) (lf 136905708339384)) (node (lf 3025491222364862709779) (lf 29140480991253) (lf 6510338139) (lf 3227925)) (node (lf 51131384602653) (lf 4228309039) (lf 60480052543558) (lf 3195235)) (node (lf 8412490009117514285188) (lf 127557309071496) (lf 62129856897071) (lf 1925283))) (node (node (node (lf 7305658333200028598407) (lf 136354475212896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 14698569875) (lf 68727731888189)) (node (lf 10182836931262867980292) (lf 34088551858214) (lf 123710025162959) (lf 3309867)) (node (lf 6375858199) (lf 855787295642878112) (lf 132506789404841) (lf 85771570872336)) (node (lf 127005338443943) (lf 6241787981) (lf 140203773255855) (lf 15771959336)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362001462) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 7449731143) (lf 1007667)) (node (node (lf 95118293082253) (lf 16912449643) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 9076798001593970114710) (lf 1148555360443678942)) (node (lf 5838921751) (lf 68723570860061) (lf 123709957996704) (lf 3195205)) (node (lf 303139) (lf 1876165) (lf 1925347) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 62127843418129) (lf 17114800375)) (node (lf 2951623176328392572936) (lf 1466419) (lf 68725718605853) (lf 3178761)) (node (lf 10404369013426366930962) (lf 12684992669) (lf 59380406452260) (lf 3178833)) (node (lf 88253503491431971867082756) (lf 15503777927) (lf 139104396091565) (lf 442403))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 15101206673) (lf 8389615707)) (node (lf 14161191059) (lf 29140413874196) (lf 69825498701903) (lf 3178789)) (node (lf 86322065875085) (lf 11732696719070832541742) (lf 60480052314150) (lf 3195245)) (node (lf 56628003282983) (lf 876623) (lf 69826438291503) (lf 16912769148))) (node (node (node (lf 1140924421) (lf 15301697636) (lf 1140924421) (lf 1140924421)) (lf 7449468943) (lf 14094467220) (lf 68727664771132)) (node (lf 99516339626117) (lf 12416622761) (lf 140202699579599) (lf 3244337)) (node (lf 423372451980984334) (lf 104465954111648) (lf 16175145189) (lf 9664118800)) (node (lf 1035923583015338118) (lf 7315628109) (lf 62129856946257) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 876598) (lf 1204359) (lf 1204359)) (lf 483373) (lf 4058707078566841466894) (lf 67076786634802)) (node (node (lf 918828891648401540) (lf 136355548954736) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702697) (lf 8255152219) (lf 1148553160883421374)) (node (lf 14362534022) (lf 68723570745373) (lf 15101198496) (lf 3342661)) (node (lf 1351843) (lf 15369543813) (lf 62129722662989) (lf 117658213859356))) (node (node (node (lf 10000375941) (lf 1597547) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430754) (lf 15101206735) (lf 17114783959)) (node (lf 7674638247921714299016) (lf 3959873587) (lf 68725718491165) (lf 3244301)) (node (lf 119859250954395) (lf 139100905971885) (lf 1062977070778040484) (lf 3342673)) (node (lf 125905692598437) (lf 15637995717) (lf 9298240007368016167116) (lf 1597603))) (node (node (node (lf 10134560903) (lf 136353804124246) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 6107619411) (lf 8255135803)) (node (lf 1220629) (lf 103916265447573) (lf 6376087639) (lf 3211559)) (node (lf 846763051944411276) (lf 12819341489) (lf 9076843046387410583718) (lf 3211631)) (node (lf 30239724199943) (lf 1794253) (lf 140203907735783) (lf 11274731560))) (node (node (node (lf 92918464454791) (lf 138553766936676) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 52232641470535) (lf 139105000063164)) (node (lf 810733704834072708) (lf 1531963) (lf 1843297) (lf 3162419)) (node (lf 6509830173) (lf 581699) (lf 16712081641) (lf 123154966773776)) (node (lf 26940786663433) (lf 15906513101) (lf 62129789829200) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 16912449590) (lf 1597587) (lf 1597587)) (lf 876591) (lf 16040714439) (lf 2023603)) (node (node (lf 113809185431687) (lf 139654620758136) (lf 113809185431687) (lf 113809185431687)) (lf 11879686313) (lf 4501428942933745877018) (lf 3195139)) (node (lf 17593662603272) (lf 12685107357) (lf 15504023779) (lf 3293511)) (node (lf 1351717) (lf 12027736550504854511682) (lf 68726792429645) (lf 10469859356))) (node (node (node (lf 13221666949) (lf 16643981379) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 123709085573265) (lf 136905775456441)) (node (lf 1543675923) (lf 12148170899) (lf 12839492374438441746460) (lf 3244303)) (node (lf 18143888236565) (lf 1564735) (lf 1892455) (lf 3178845)) (node (lf 99517413499013) (lf 114362498449544) (lf 9298226494919463764140) (lf 15301640227))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 1794259) (lf 17114816731)) (node (lf 1946329093) (lf 828761849185206420) (lf 8523604055) (lf 3162411)) (node (lf 4228128783) (lf 12819243169) (lf 136904835916005) (lf 3342703)) (node (lf 88859811120685952419553314) (lf 1925339) (lf 140203907735727) (lf 123156577386536))) (node (node (node (lf 11342520453) (lf 131956831289446) (lf 11342520453) (lf 11342520453)) (lf 16040583343) (lf 51682885550102) (lf 2089087)) (node (lf 5838659603) (lf 4228341811) (lf 53332555735073) (lf 3277117)) (node (lf 2214830097) (lf 1630403) (lf 9150666052579048063144) (lf 15771762704)) (node (lf 26391030841352) (lf 15906480269) (lf 1085498367919587536) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228e1cd84c908f1 0x229607781b905c5 0xd2c453c64d0d15 0xd441a982369153) (w 0x22b6306868a9157 0x11fa04bc3fd012d 0x13bc24248af899a 0x134c45448b18c6e)) (q (w 0xff61fe81569167 0x2da45ac5c30d11 0x27e1f08099013e 0x22de30e86230d1d) (w 0x22e60a680cb0265 0x54c0ac83050275 0x22ee30782e882a7 0x185423d48bd8d16))) (q (q (w 0x2306311846c917f 0xac417448c38cea 0x19d2463c10f118b 0x193433748c98cb2) (w 0x2336087847c9197 0x121e243861d0919 0x11ba246c4e7074a 0xb32467c0f50722)) (q (w 0x41445748d181c2 0x1b6e3ad86da915f 0x19e2469c51b0a8d 0x15dc44d48d58cb2) (w 0x235e32286490c5e 0x143246cc7650e49 0xcb446a48db889a 0x237e2be864891bb)))) (q (q (q (w 0x1a1a470c3ab0915 0x239623c88e38c1a 0x19da473c38b08d5 0x21c411b48e98cb2) (w 0x23ae0cb81b50376 0x1b02476c3ad090d 0x13a447646a78d4e 0x23be2bb86488d83)) (q (w 0xb9a478c29f046d 0x11ca135c26b04ce 0xaa41b848f38716 0x23de15882ce91eb) (w 0x216a47cc5930cf5 0x191447dc62f0c66 0x23fe2d3867c91fb 0xf4c37387450e55))) (q (q (w 0x18cc32249018446 0x241615f82dc9207 0x3b4010490781da 0x104420a88e49213) (w 0x23961548368882b 0x19e2485c3ad0041 0x1ab4374490d865a 0x117423646e98446)) (q (w 0x6d44558368921f 0x184c2964911865a 0x245619c86789227 0x8248bc65d046d) (w 0x19f2420c7cb1082 0xeb424549198b5a 0xe2c07584729237 0x242e1bf890a923b))))) (q (q (q (q (w 0x247e0cb8199041d 0x23b2490c5930cf9 0x194c345492389c6 0x249e32d84a8924b) (w 0x1912373c6e70445 0x170c34649298c5e 0x24b61fd85fe9257 0x119e23381310951)) (q (w 0x842497c8ad08f5 0xb32498c57b0552 0x24d618a89338562 0x242249bc1a705a1) (w 0x1174244490981ea 0x24ee0d382ca9273 0xb4249ec38f0a71 0x183c337493f81ae))) (q (q (w 0x250e19f82e69283 0x1d5a4a2c4cb08f1 0x174446cc3d311b2 0x252615882e6928f) (w 0x1a824a5c6590d1d 0x3c371894d8ec2 0x14e412985bc929f 0xcdc11b49518a6a)) (q (w 0x25560d381fa92a7 0x1c9a192c32512a5 0x25361e9800f129a 0x14aa4a9c2b10595) (w 0xcec11b49578c16 0x69c2964327864e 0x256626985068677 0x2412355c6ad0d55)))) (q (q (q (w 0xd2c34540e981d2 0x2416184836c8d5b 0x256e40985951035 0x2576303824d0bfd) (w 0x16fa4afc6310c81 0x8da2ffc5ff12ba 0x42c23f495d8cc2 0x258e15882ea92c3)) (q (w 0x55a4b2c4cb12c1 0x10c4283496781ae 0x1a8c350800e92d3 0x181c1fb85be8d43) (w 0x109430346a38c02 0x25b6039812692d7 0x19aa4b7c0f90245 0x79c11b497187da))) (q (q (w 0x253e4a7822292e7 0xb9a371c6e30445 0x182c29449758c26 0x1c9e39383d292ef) (w 0x8da4bcc31d046d 0xb72191c3350646 0x40c1764335849e 0x25f6307868a92f7)) (q (w 0x1a6e34e869b001d 0x141234ec34b12f5 0x16444ae497f8302 0x2606039877492bb) (w 0x48a4c1c107024d 0x261e07c898581ae 0x4a24c4c6590d21 0x35c236498b81c6)))))) (q (q (q (q (q (w 0x263e2f98506931b 0x264623e861505d5 0xe5c29c49938216 0x265e1cc88ae932b) (w 0x266607083150599 0x36c091499b8562 0x267e1cb8472933b 0xb344d0c0d708e1)) (q (w 0x1f7426587ee9347 0x269e230846c934b 0x19b24d4c5950cd5 0x25e24d5c59d0626) (w 0x172c34349798652 0x14e41fd8536935b 0x26c61c28472935f 0x11ba4d9c033078d))) (q (q (w 0x184c29549b588ba 0x18024dcc2cf136f 0x151a4ddc60707ee 0x25e24dec47d0c22) (w 0x26fe1b7836b0536 0xdac1b882a31155 0x270e0bc876e9383 0x8da4e2c5c30d0d)) (q (w 0x139c24249c78bca 0x118c27184849393 0xcb444889789397 0xc7c1978236939b) (w 0x273e28d8548863f 0x1cc4387c7650e1d 0x274e2b9864693a3 0x8a415e81c705b5)))) (q (q (q (w 0x275e0cf82e293ab 0x27662e685cf1201 0x24224edc6110a99 0x74c2a7490986fe) (w 0x277e26f88a893bb 0x145a4f0c29d06dd 0x15dc44449e38886 0x279e326868693cb)) (q (w 0x22824f4c5950cd9 0x189416e49eb89be 0x276e4ed847c93db 0x19da4f7c3850a59) (w 0x137c45349f18b4e 0x27d606b82e293e7 0x279a4fbc05b0aad 0x18a416d49f98b86))) (q (q (w 0x27f631a855693f7 0x156a4ffc62905bd 0xfdc28b4a018c72 0x15bc22686069407) (w 0x1aae355800e940b 0x121a503c6350aa5 0x19343354a0989c6 0xc2419f836a9417)) (q (w 0x226c1478786941b 0x28461d783c4941f 0x17e219ac33505bd 0xc244eb4a138b86) (w 0x285601c815893af 0x1a4250bc51b0a99 0x5c08a4a1992ba 0xc8411b4115822e))))) (q (q (q (q (w 0x8bc19e41178662 0x19343444321844a 0x1a4c2ef895c867b 0xcfc3494a1b8d2e) (w 0x2876307864b05d2 0x287e19482a506e1 0x1a5634a86190d2d 0x1a5e01c8251038d)) (q (w 0x1a5a01dc03b012d 0x66c1604097832e 0xed61bf83b48583 0x14822f4c58d0bd1) (w 0x6640f645218706 0x7be0cc81ee83db 0x16da2f5c58d0bd5 0x162c2dd45b78b16))) (q (q (w 0x16f62c585bc8b77 0x16fa2dcc58b0b71 0x65c0e345bf8b16 0x7160cb81c4838f) (w 0x19020e4c1970391 0x160c2d246978c66 0x168e2c185a28b4b 0x78a0eec19103b9)) (q (w 0x6440ef41e38322 0x7860c881e083bf 0xe2215dc1930575 0xde422d438986ea) (w 0xe861bb83a088b7 0xe8a1cfc377073d 0x63c0d743a386ee 0x174e2c285d2835f)))) (q (q (q (w 0x17521c3c375070d 0x16142e845d58b0a 0x14762c3851c8ba3 0x6ca0d8c18f0361) (w 0x8cc4ea41b3831e 0x105626d841493ab 0x2762510c4b512fd 0x65c48849d98b0a)) (q (w 0x27e00d809e9223 0x3a354c6a9001d 0x1a94007469f8d3e 0x1a9636f8222801f) (w 0x88a36fc6e10445 0x1be415d42238dca 0xaee37b82ba8dc3 0xf4a372c72307a5))) (q (q (w 0x1ca41e946f78e4a 0x1c8e39583d28df3 0x116a1e9c72d07a5 0x1cf422d47258e76) (w 0x116e39c845a8e53 0x1472395c74b0a39 0x1d2428e472d8e8e 0x1aee3b186ba8a3b)) (q (w 0x1d5238cc7630e31 0x1d8c35247398ec6 0xaee3b182ba8d4b 0x116a372c7630dc9) (w 0x1d943a7445b8ec6 0x1a7e3b2869e8e77 0x1bda36fc7650dbd 0x1d9439646f78eca))))))) (q (q (q (q (q (q (w 0x1b1e3b086c68e5b 0x1b62368c7610da1 0x1d8438846d98ec2 0x1c763b0871c8e23) (w 0x1c4a370c7610dc1 0x1d6c35c47138eb6 0x1bc63ad86f08d73 0x88a007c75b001d)) (q (w 0x1d6c37c42238eb6 0x1ace3a286b28df3 0x1c52366c7450d99 0x1d1438f47158e8a) (w 0x1cd63a287348e3f 0x1c8a354c7450d51 0x1c2c36147238e8a 0x1b5638586d48d87))) (q (q (w 0x1c0a35ac70b0d69 0x1c2c37a47038e16 0x1c2e41c80208deb 0x821c0c3810041) (w 0x20dc010437d86fa 0xdce1b980208e7b 0x821bfc37f0041 0x1f6c01043838706)) (q (w 0x1d1e41680208e8b 0x823a4c8450041 0x20f4010474b9092 0x1d5641280208e9f) (w 0x823adc80d0041 0x20a401047619062 0x1d963fa80208ec7 0x823b9c7730041)))) (q (q (q (w 0x7c1f040218f2a 0x1e563db83e0803f 0xf8200ac01507c1 0x1f1c3ca401b8036) (w 0x1c2e3e3870a87c3 0x1cf2290c19d0a41 0x1ed41b9473d8f8a 0xe0e0ce838286e7)) (q (w 0x1472395c1950e55 0x654396451d832a 0x1d163d587448e5b 0x1d223a3c7c10e8d) (w 0x1f4c3a547498f9e 0x1d3e3e4874e8e97 0x1d6a3aac7bb0ea9 0x1f0c3b0475b8f62))) (q (q (w 0x1d8e3de87628ec3 0x1dca3b2c7ad0ec9 0x1e2c01047698ed2 0x1dce17789108043) (w 0x26e204fc011013d 0x541c04795834e 0x22dc2ee87b78036 0x69c29747db88c2)) (q (w 0x69c48982ca8feb 0x1f6c27587b6901b 0x118422f858b0b5a 0xe023dbc46d1186) (w 0x11b423984610722 0xad4159894e8fb7 0xb4416681a5104b 0x15bc1c783c69053))))) (q (q (q (q (w 0x7c420482d889a 0x20c644680150036 0x6a41bc9b70595 0x19e241cc4e509d6) (w 0x21162dd883d84aa 0x11b423983fb0c46 0xd2c46348499186 0x11342bd83c49223)) (q (w 0x8fc1f689009227 0x26de295852d0b06 0x26e62b385d70c01 0x288e40185c30ff9) (w 0x1432422c8450ce9 0x211221ec4eb087a 0x802512c46b07f6 0x11c2513c28f00e6))) (q (q (w 0x183c49d4a29870a 0xabc1744a2b93d2 0x28be07c848a945b 0x2d613a827d0169) (w 0x275415e803d05b5 0x6a4386838693ab 0x28c629585290dca 0x28ce295860b0cd5)) (q (w 0x16ea51ac42b0a11 0x186433c4a3784a6 0x19e412689169473 0x7544a749178cfa) (w 0x19643494a3b839e 0x28b60818a2c947b 0x275615e89d505b9 0x28fe151829b046d)))) (q (q (q (w 0x1522520c0fd0d41 0x290e28d85c303a6 0x1b9a522c3ab0ab5 0xb941a181fb0346) (w 0x13144924a478692 0x109c21583d2924b 0x133c2cb83d29493 0x249452485070bfa)) (q (w 0x3f435586a9148e 0x4a4091807100da 0x292e3298686948f 0xb842dd86250cf5) (w 0x56404b808f0122 0x293e2cb85f6949b 0xbb2528c6230915 0x29560928a5383ee))) (q (q (w 0x17cc52484c51495 0x1a2432a86e89497 0x295e49285f31492 0x273a52cc0df0251) (w 0x23e42fe4a5b83a6 0x297e263850494bb 0xb940ff4a61895a 0x3f44a64a63824e)) (q (w 0xd2c08188bc94cb 0x14ac28c8a4494cf 0x253a522c1cb03e6 0x17c45224a69856e) (w 0x141a522c6390b82 0x17e2535c5fb0d0a 0x7ea536c5830b0a 0x1e42537c191031e)))))) (q (q (q (q (q (w 0x1aaa538c76f030a 0xba2539c07100da 0x1ba435582b701fa 0x6a40d181d1039a) (w 0xba253ac20103fe 0x29e607e8a778572 0x29ce53c8a7314e9 0x25ba53ac41307a5)) (q (w 0x1314282496f82e6 0x29f631b8a3c94f7 0x211c294859311d1 0x29fe1ba837b1056) (w 0xba2540c4ed1061 0x67c1704a838c2a 0x197433c4a8581ae 0x293412b803a950f))) (q (q (w 0x3cc33d815908e2 0x56404b82e08077 0x3cc5264a8981e6 0xea526c7750f2e) (w 0x1b2201dca890c4a 0x39c0838a89801e 0x49c1008a790056 0x11b2545ca630252)) (q (w 0x2a3e22e8a8d81e6 0x292453dc4ad14f5 0x1c452380d90d56 0x26340914a4780da) (w 0x1174549c1031523 0x5b40a08504952b 0x50608184d30246 0x14ba54bc103024d)))) (q (q (q (w 0x1c342cc81a3070e 0x364354869b0dce 0x40c1a083470246 0x1c4036834b10f2) (w 0x292254cc42b14c6 0x50443c8a7314c2 0xe1429741419532 0x1ba42cc81a308d6)) (q (w 0x29ec524834d068a 0x1174409882114c3 0x14ac0d483869533 0x192c33c4a9b8a52) (w 0x2a6441084d30d16 0x17b422e803b0f22 0xee0bd8a9503e2 0x208254cc3ab0909))) (q (q (w 0x2a6a54ec50709a6 0x1a3434585ef0c16 0x134c3938a610e22 0x204c4108a7114f6) (w 0x10c4213842b0076 0x29b45378a95153a 0xee46a817b08ba 0x298607e80d90245)) (q (w 0x48a54ec1d30a99 0xeac4174a2f945e 0x186426085c3090a 0x297652e85070bf6) (w 0x2a7e1a584d30d19 0x29fc22e8a5d0bde 0xdec41585291016 0x3d41b945ef86ea))))) (q (q (q (q (w 0x3e448d4a5d81da 0x5ec2f7803a9237 0xf4c5318a728077 0x10ac5268a7b148e) (w 0x17b40f88431084e 0x21344118a6d14de 0x124c53983d28bdf 0x17ec53583ef0826)) (q (w 0x29bc28485070bfa 0x5043cb4a4794da 0x10c42f78775030a 0x29bc0bd885b148e) (w 0x2354426882314da 0x17be1d483be8283 0xee01d8141101d 0x1aa20a0c3a51161))) (q (q (w 0x170c2a34a4781b2 0xcb401d4a4d8a36 0x298e30782e68077 0x1d2a535c1d105d5) (w 0x29ce44a80150036 0x1a2a53fc43b0175 0x4040934aa1868a 0x16142fb4aa380da)) (q (w 0x14ac3df4aa58b06 0x2902553c18f032a 0xd1452b4a41820e 0x17d45258aa70dd2) (w 0x205c146828712b2 0xc0437449599016 0x17cc5258a570d0e 0x3e44764a4b8a0e)))) (q (q (q (w 0x3b407a812306fa 0x1f4c236846b01ae 0x117428384c111aa 0x148415f862c91db) (w 0x221443e81130cb2 0x121424483ab075a 0x294c0934a5788ba 0xeac06b8a2e94a7)) (q (w 0x21e452d888508da 0x2212517c45d11aa 0x18dc31c887914b6 0x23b647685f3145e) (w 0x130423689870911 0x292a4c3c45d0a0e 0x263c54f4a2f89a6 0x20824acc95909a6))) (q (q (w 0x2564476895911aa 0x256608182e891db 0x214451788d510b5 0x5ec47687b91046) (w 0xcb401d828d050e 0x23b62ca85288077 0xdd41bd882b1086 0x1624336888e931f)) (q (w 0x19344f44a2f8b06 0x2aa637d83189497 0x2922555c2fd0d4a 0x142432782fd0dd2) (w 0x141a556c6730cd6 0x29241e985fb0826 0x193c5184aaf94da 0x146c0f14a318c16)))))))) (q (q (q (q (q (q (q (w 0xeac46988829563 0x290c4414ab38732 0x18dc31c88a1103e 0x122c07c8a90956b) (w 0x2ad44c385f31566 0x261e22e887702f6 0x19cc33585891555 0x35c0818a549523)) (q (w 0x19aa52ac45d08da 0x2ab65568aab8b12 0x1e7a559ca8f0f21 0x12d45594ab7951e) (w 0x16545538aad1573 0x263c143828d130e 0x29143ce4abb82f6 0xbe428d82e7151e))) (q (q (w 0x1b9c4f48a9b056e 0x1b943918a310e1a 0x141c2fb85850826 0x2ab425a84ab0962) (w 0xa1c1468595154e 0x27a417c8a54948b 0xa1c5248a310dd2 0x2adc2138595051a)) (q (w 0x12ac25a8abb148a 0x2a9c0bd8aad0962 0xa34143898f0b2a 0x17d42844a45930e) (w 0x3cc3cd4a55955a 0x295455bc4b508da 0x261c52287bf02f6 0xec4c78287051a)))) (q (q (q (w 0x246c3a447bf88ba 0x35c07680f50246 0x21dc55a817b08da 0x1c41c3491b88ba) (w 0x229a4c3c2010a5e 0x29162ea86e905f2 0x68c522821d0631 0x1d5c54d851b130e)) (q (w 0x1b9437b87030e1a 0x12d427f84f9155e 0x28c44f4866b0956 0x17f42fc84270856) (w 0x1c0e5368a6f0b2a 0x29e2518c2b70c2d 0x1b437486ab0682 0x131c5458aaf00e2))) (q (q (w 0x29b453782c31026 0x2916284842b0a0a 0x2a2e37484c7155d 0x40c0e6834705d9) (w 0x19ba522ca451026 0x2a2a557c30f0ca2 0x10ac2828a6d14de 0x2a2e55785090b3a)) (q (w 0x1b40d986a90da5 0x7340fd81ff00e2 0x2912530ca6f14c2 0x29bc0bd8aad1516) (w 0x1a62545c2c30e06 0x21e44558aad8c6e 0x19ac2e0864b0c9a 0x1f0411c859d0bf2))))) (q (q (q (q (w 0x29845454ab590e2 0x13044098ab5148a 0x246c381817b0a0a 0xb0c01d898f0f7e) (w 0x1efc48d8703156e 0xec4c782c308ba 0x29540c08a908f7f 0x2916315846c9237)) (q (w 0x6140ac809705c2 0x12d43cb80f30656 0xa1c14687751236 0x1ee40f882c3051e) (w 0x2164381884d0b2a 0xb0c4c787bf109a 0x73c2a4403b8076 0x98c34447038b8e))) (q (q (w 0x98c34647bf84be 0x1704302491b84be 0x86410f829494ab 0x2536080894c94c3) (w 0x7f2545c0d70251 0x2a460368127009e 0xa542d1873b0dd9 0x168a55ac23f07d2)) (q (w 0xfa455bc6e50e9a 0x7f255dc583047e 0x160c55b4abd80e2 0x298c3df4ab7847e) (w 0x1a1a531c25f04ba 0x182c28d8abf8ba2 0x85c11d89b71583 0x1bdc3768757052a)))) (q (q (q (w 0xa5435286ea936f 0x2b16016852e9587 0x10d4563c6e50e5d 0x2b2e443883b1593) (w 0x1c3c37b837b1535 0x2982387c4350e62 0x10d438787370dea 0x2a6631c8a9894c3)) (q (w 0x29822d1c23f0b45 0x1cc439d85a3098e 0x295a39dc407086a 0x4a406b82e10c3e) (w 0x14bc28d819f03f2 0x1cec1f283e90a52 0x1cee19684c109a6 0xb41c386ab0e2d))) (q (q (w 0x35c4874a5786ea 0x1cec039812914c3 0x252a39dc5090a0a 0x205441086390bae) (w 0x7dc1754acd9036 0xb40944acf824e 0x5ec01d873a95a3 0x2b4e2c3852a8e77)) (q (w 0x1b8617f86e10dc5 0x153256ac5d10d11 0x2b3c44181f70c26 0x3e41cc83ab024e) (w 0x207c22e8939090a 0x1cec26988a10c6e 0x1cee0bd85050982 0x2b5e12f825d05d9)))))) (q (q (q (q (q (w 0x7f2555c5831555 0x19ca56cc191031e 0x10d256dc5a1047a 0x194439a866b0b3e) (w 0x2aac14a8ac30de6 0x1cd6284840715b6 0x20bc2c985d70c09 0x20ec423854b0a52)) (q (w 0x152e1bb837506f6 0x101c55584c71591 0x2b7628484250a96 0x167c1f289770cd5) (w 0x98c12e8adc95bf 0x142456f82830e6a 0x1c54379473582f6 0x86c2968295070e))) (q (q (w 0x1cd4002818f032a 0x5ec2848adf15b6 0x1cd64e88434800b 0x39a4e8c5250c2d) (w 0x2ac42964a899512 0x253436e81a903fa 0x295c4058ad90e46 0x2fc26381030202)) (q (w 0xa14094812715b2 0x134c56f800500e6 0xec0bd8509080e 0x1412002c73b1556) (w 0x16002873b82f6 0x1532558cacd103d 0x9744e74acd80a2 0x146c2954adb84c6)))) (q (q (q (w 0x1034209854695bb 0x2b460388ad095c3 0x4a409380bf0d55 0x1e9a571c1f90352) (w 0x2b32572c32d0656 0x2ad42954acd809e 0x2b3c56b81f90c26 0xf941c34ae7824e)) (q (w 0x168e1f485a295d3 0x1d4438b8ae90a5e 0x2a9a3a8c6a10d56 0x181a10dc21b156a) (w 0x146c2944aeb8bae 0x2bbe097816e95db 0x2af2562c1a91589 0x1d343a9869b15c6))) (q (q (w 0x5c4205809c957b 0x1bbc14a8217069e 0xd3a35fc7070d7e 0x1bac3848295042e) (w 0x102c04e86bb0d4e 0x1a84060816d02d6 0x49c09180710d7e 0x2374410416d9546)) (q (w 0xfbc2974217903e 0x36425e440b87d6 0x1c9c37c86a10e82 0x1254061845a8d4f) (w 0x41c07e869e8d77 0x6a414a81270dda 0x1afe0c7823b03f2 0x161c5688a65159d))))) (q (q (q (q (w 0x2a9c295852f0c26 0x1c1e548840b156e 0x1a1c3ac84090ba1 0x3f43058ad10d42) (w 0x2b74295852f1522 0x2ad410d86bf15ce 0x2b0454d46bf94c6 0x2af438b875f0b46)) (q (w 0x298e1f381f315c6 0x7f438382e51249 0x12b4538470794c6 0xcfc204836d136e) (w 0x19e4325868b0d0e 0x1afc40f8817065a 0xf9c48d82830436 0x189433c421b8a0e))) (q (q (w 0x26de19686bf85c2 0x1cc09480d7103e 0x1d46562875094c7 0x1d3449283450d49) (w 0x1d442c185a31576 0xa2c531819f1522 0x4a405f8ad90852 0x1c1a145c073024e)) (q (w 0x2b6405f828b020e 0x1cc21481270252 0x134c48d85070436 0x86e0bd80050076) (w 0x210c294832d1241 0x86e10d837506f6 0xa2e2c485850d0d 0x224a2d1c4ad01cd)))) (q (q (q (w 0x2a22383c88f11ba 0x1b242d183d30966 0x3f408386ab001e 0x1a522d1c1270252) (w 0x2a5c10b474d8bae 0x48a48dc1f90ea3 0x295c2964a6394c2 0x2b3c09186130572)) (q (w 0x40c532c40b1522 0x5ec48d821714e3 0x1f4248dc0050436 0x86c48d87cd11ba) (w 0x1f361d585508437 0x2b323e8c5d70aca 0x11441e0491b8a36 0x2a8e2c986749537))) (q (q (w 0x116c35d80c50249 0xbe433685250c2e 0xa2c3758ac305fe 0x60c27d8295114e) (w 0x8ec32687bf0956 0x13e42148abe818b 0x1bc40458295015e 0x1b1436487390d72)) (q (w 0x2a24073804d1236 0x3140938129017e 0x12c411d81f90352 0x31632687bf096a) (w 0x1b7c2678345114d 0x146c0f186d70dee 0x2b142968583047e 0x4a405f8a8915a2))))))) (q (q (q (q (q (q (w 0x19343df81fd024e 0x168429742ff9522 0x1bac3868295070e 0x141c20486868d77) (w 0x160c5694739899e 0x168411e866c954f 0x74c1728ad4956b 0x1cc0fe812705fe)) (q (w 0x1bdc3758757052a 0x2a9c0bd87390dca 0x12ac25882c3018a 0x193455a87bf096a) (w 0xbfe5478792818b 0x14b422e80f31451 0x63e0c781950f12 0x2bc21488170dc9))) (q (q (w 0x199633289d0832b 0x19943abc9770cd9 0x87415d8319070e 0x1bf40458195052a) (w 0x116c38986b90de2 0x1b243638107009a 0x2fc0738a890d8a 0xb0c0bd81270252)) (q (w 0xbfc0c784ab0962 0x6a40fc823b096a 0xaee05f8a88832b 0x2bba22dc04106f9) (w 0x134410e825f04c2 0x1a6c36583d30d76 0x63c07d800f0d56 0x1b6437746b9954e)))) (q (q (q (w 0x146c11f81e3052a 0x7f4296852f04ba 0xa5635c807115a2 0x1bdc214809b015d) (w 0x14b428d81e30dae 0x2fc544802915a2 0x1cc14281fd0252 0x2a9c0c782c3052a)) (q (w 0x13440b685068053 0x1c455386bb0dca 0x5a204dc12700e6 0x30404d825f04c2) (w 0x49c09180711512 0xb0c0bd8a910052 0x63c5384029831e 0x255c55a409b896a))) (q (q (w 0x5ec04d40c18b42 0x63c06281950052 0x12c425584b505fe 0x1601d80050436) (w 0x1d1a014ca8f0f35 0x233c23683ad01da 0x204a04dc45d0916 0x35c17040c5952a)) (q (w 0x2a44542812882db 0x1b44c1418f80da 0x140bd80c4832b 0x31601581fc800b) (w 0x5400f801b0e8d 0x6a403882008437 0xa160fa82ea84c3 0x49c094804f0575))))) (q (q (q (q (w 0x27a14aca6f03fe 0x19e43ad85af0cb6 0x3d407688e70cfa 0xab4228845d065a) (w 0x206c3b7881f121e 0x3d43a442bb9032 0x1a403982ba85ff 0x1ce440586a68577)) (q (w 0x192c0c7812904c2 0x85c19686790c4a 0xaec3d78817103e 0x2acc09e84ad0966) (w 0x1f3c4e6418f9572 0xec0c74217865a 0x1304453418f800a 0x1ae608181228577))) (q (q (w 0x63e0bd8a95031d 0x14ba22dc19708b5 0x23c45546bb833e 0xab43b746c586da) (w 0xab444d46c99036 0xf9439a46ef8f0e 0x29542a546f195d2 0x1dc429682ad03ea)) (q (w 0x1cc42c986f706f6 0x1bc421a870f1596 0x25322a5c42500e6 0x49c07d81031016) (w 0x2b7c26984c70a96 0x101c1308a6f1556 0x14a2387c5090a0a 0x1a22389c5830b0e)))) (q (q (q (w 0x40c17547358caa 0x146c0fa8ab10ee3 0xfa4294852f0c26 0x1cc37887130a96) (w 0x1c3c26984c70ea2 0x141420384c104c2 0x63c002803b0a12 0x63e2ee894a800b)) (q (w 0xcdc378c5af11d1 0x160bd80048e1f 0x26e53180f90135 0x26a3a8c01f06fd) (w 0x134c28247898c6e 0x21e401484b5129b 0x1d7c2e840298f12 0x19e430c809a8f13))) (q (q (w 0x5ec0148877065a 0x10941e24005800a 0x26e45586908053 0x40c09381f914c9) (w 0x1b140ac41f98f72 0x1cc3ba82ad030a 0x203c0fc8261052a 0x12d43cb832b01e6)) (q (w 0x214c16188dd10b2 0x152a0fcc8230f76 0x131c081812700e2 0x101c33f8851101e) (w 0x7e42848adf0a0a 0x1d520fcc84d10aa 0x214c00f80150036 0x7e446e8858852b)))))) (q (q (q (q (q (w 0x216c459880e83f3 0x152e002803b03f2 0x168e0948ac50b45 0x25c04c8037136d) (w 0x28405c80b7030a 0x1a403987750872 0x1ce414e880f0b46 0x197432d8295046e)) (q (w 0x164c2d685af0c96 0x7c4161867d0cf2 0x208c3dc87bb10a6 0x2534196884d10a2) (w 0x7e442d854b10b2 0x5ec002803b10aa 0xde2cf866a800b 0xefa01dc6210d31))) (q (q (w 0x20c422280a18716 0x121424584ed00ae 0xeb422e86370282 0x7e632e867a816f) (w 0x28622a5c8ab1435 0x168e152829d1156 0x14b2362c62308d5 0x175c4dd47b98a36)) (q (w 0x25362eb85a30aca 0x2724c1c45d1531 0xeac1e246c38d86 0x6c22d49cd8aca) (w 0x286e25a85049433 0x295626784c50e45 0x299626784c50e4d 0x29be44a801f14e5)))) (q (q (q (w 0x1422538c4c10a0d 0xa7411b4a73885a 0x1a3c44a4a85854a 0x65c16d4a918b22) (w 0x16345484a958336 0x1c3e38788aa9523 0x8254cc32b0f15 0xdc2558c0f301ea)) (q (w 0xcac54a4ab3855a 0xeb43a84ab58f16 0x22a443b4751874a 0x7c00d874e956f) (w 0xf942944ab99112 0x2af622e88ce9577 0x2ac255fc64f0cd5 0x9ec0f64ab181da))) (q (q (w 0x1482560c5570aa2 0xd41de45218b1e 0x3b42374ac5878a 0x2b4621885fc959f) (w 0xdfa569c1d303f5 0x11741d683b7159e 0x9fc2f44ad5957a 0x2b6653e894b0bd3)) (q (w 0x170c32684d30d0d 0x2b9e178864495c7 0x177c3484aef8c66 0x2bce2d688c895e3) (w 0x191257ac62f0c81 0x121257bc32d1472 0xbaa56ac45d15aa 0xb820c8c1910326))))) (q (q (q (q (w 0x2b84283419381e6 0x2be602983a095c3 0x290457dc1db05d5 0x2bf637386e30d52) (w 0x2bfe20484050a8d 0xdec2944ae195c2 0x13442834b0186ea 0x2c1627684849607)) (q (w 0x1f42583c243035d 0x34409d47d18c6e 0x2c2e26685049613 0x1452586c38f038d) (w 0x16542fc4b0f886e 0x2c4e2d386749623 0x168a58ac5950ead 0x19c22d1c6350bae))) (q (q (w 0x1644fb4b178b3e 0x2c662d4860893ef 0x142258dc5930a51 0x22ac1b54b1d8862) (w 0x14cc0e34b1f943e 0xe4458645338082 0xb7c19a81c6961b 0x2c8e22f84709643)) (q (w 0x141a592c5951415 0x147c29b4b27899a 0x2cae58684729653 0x2cb607a80ed0e89) (w 0x2cbe2c984250c09 0x11ea598c33311a9 0x17243434b338216 0x105620a8416966b)))) (q (q (q (w 0x191a20bc51b11d9 0x11742354b378ad2 0x2cee3178a3c9673 0xb7a59ec38f08d5) (w 0x11343044b3f9656 0x12ac26185049683 0x29e40ec8a689687 0x1432534c2ed05d2)) (q (w 0x2d1e2738b45886e 0x2d261bc83771199 0x11b247ac2ef11e9 0x14225a5c46b007e) (w 0x3840914b4d8302 0x208a5a8c181169f 0xac430b4b539692 0x1a525aac37b06f2))) (q (q (w 0x5f44b44b578bbe 0x32c01f80f692d3 0x2d66252846d08d6 0x11ca5adc103169d) (w 0x2d7e0788b5d8722 0x4c41b980f108d9 0x2872098cb59094a 0x4c25acc6370206)) (q (w 0x2d6442341318586 0x29742364b598c9a 0x4c609887f3094a 0x2c025b0c8cd1045) (w 0x14b44154b638b2a 0x18d42eb868e96cb 0xde41bb894496cf 0xde417e8a3096d3))))))))) (q (q (q (q (q (q (q (q (w 0x139c58742fd86f6 0x2c3e31c87cc9463 0x2dae1bc837708f9 0x1a525b6c2030aa5) (w 0x2dc62ee8b6f89d6 0x2dce00f801506e5 0x2dd6182832b0271 0xcea5bbc1a70f71)) (q (w 0x71219dc37b06ea 0xccc33e4b7984a6 0x238631c88e096f7 0x2df61bd83771539) (w 0xb8a5bfc3330cf1 0x4e25c0c1bb05de 0x189415e82bf122a 0x2e0e196813105c2))) (q (q (w 0x67c1bd83750a59 0xe3c2374b859056 0xeac2b08ac0970f 0x2df4417851f0c72) (w 0x2e043ec8b491046 0x202c1968b83170a 0x354586846e9703 0x70c0e081bb06e6)) (q (w 0xdec1ba819f16ca 0xeac2268ac496cb 0x144178565104e 0x23345be883b1046) (w 0xb8c17787d9131e 0xde41bb837316ea 0xbbc2bd820a958b 0x1f640e58b838552)))) (q (q (q (w 0x263c5be8a171076 0x20ba5c2c82b06ee 0x3445a98b8511c2 0xb82068cac501aa) (w 0x2e1c315846516ea 0x4c45c08b6501a2 0x29744058b531016 0xc5433b884281a3)) (q (w 0x192c07089330612 0x164c1bc82b10c2e 0x20ac1ba837b0a52 0x13a439d882681ab) (w 0x19944238b590982 0x208c33d88430c9a 0x14b42c9864b1692 0x185c41583750a52))) (q (q (w 0x26a232c37906f6 0x20ec42385df0c6e 0xc7c421898f0c9a 0x1e4c2328333065e) (w 0x208c30b864b01aa 0xde441a87b51692 0x1fcc40582b106f6 0xcc433b409b81a2)) (q (w 0x11962da865901ab 0x4de09b83050cf1 0xdec1bc864b0c2d 0x4de15881370ccb) (w 0x2b1606580f106e5 0x208c22e813708da 0x11745c341379692 0x2d244118ac516cb))))) (q (q (q (q (w 0x2b144cc8792958b 0xac404d81371086 0x202c09880d10fe6 0x34615888d08137) (w 0x14f2098c51f1279 0x197409d4137871e 0x122420e848a8a7b 0x2dd63198488958b)) (q (w 0x25625c0c57715e9 0x15a44af4b858562 0x20bc5be87d89713 0x18c42b186409717) (w 0x2e361d588228ac7 0x12125c7c34b1709 0x18c2444b9188ba 0x128c09d4063890a))) (q (q (w 0x2e4e1fd85ba8277 0x2e56319845d00c5 0x11e25cbc0610915 0x14325ccc37906ee) (w 0x19025cdc4250982 0x230c239861d0a62 0x2e7626f89f89187 0x17a634785e90d25)) (q (w 0x14d25cfc4c10901 0xaac3034ba1871e 0x2e8e22e88e68557 0x4e632e84a70271) (w 0xf1a5d2c4a30269 0x12942364ba78872 0x2ea64878822894b 0x5ec0918b4901ae)))) (q (q (q (w 0xabc3164bab8206 0x2eae5d5880a975b 0x129e25380170a79 0x14f633c83050265) (w 0x129e19984a70cf1 0x129c00b81390a79 0x186431180628273 0x4e609c809a894f)) (q (w 0x20e229eca030cf9 0x280e28b85110886 0x20ac5b188db1075 0x45422e8ba5167a) (w 0x209c09c8843002e 0x2d4a09cc09b1756 0x5c09c81351246 0x202c04d8bab104e))) (q (q (w 0x4e654787f2826b 0x208c3608847171e 0x2e3c42346c19692 0x2a3c50187f31247) (w 0x1b0408a8189106a 0x202c5d58827026a 0xaa4304409b8136 0x118402d8380826b)) (q (w 0x2cf449e8033077a 0x1ed4226882d071e 0x20b622685168d83 0x2a4a501c38f08e5) (w 0x1b04313882d02e6 0x15c45c546c19016 0x1b0640586c10aba 0xa6435282f7046d)))))) (q (q (q (q (q (w 0x6bc30186cf0542 0x164c12185c104d2 0x14b429485470a9a 0x20bc5be87d90af6) (w 0xddc5a48823139a 0x20cc3d988350f6a 0xb0c1bd8375000e 0x29744d342f7889a)) (q (w 0xd403d87b386e6 0x202c360882b05ee 0x273622e88e0806b 0x49c46680f91046) (w 0xd43ec8b7d105e 0xde41bb82f700d2 0x145c0b986c11056 0x2e3201ac80b089a))) (q (q (w 0x20bc2b283bd119a 0xde41bb87d916fa 0x1fc3d942f7889a 0xbdc2bd83c700f6) (w 0xd6405844d006a 0x7e217bc01b16e5 0x20d417b41f98b4e 0x1b0612b85bc85ef)) (q (w 0x2d823d9c461170d 0x2a4e1bc83771672 0x210a5a9c80b071e 0x20ac41d8b631092) (w 0x249e271892696c3 0x260c4238a4d105d 0x249c00d84e70282 0x2d245b188231086)))) (q (q (q (w 0x2974549838b08d2 0x26c41a837716c2 0x20ec5a9882b1016 0x13a44914035806a) (w 0x130423c84699046 0x202c1bc83770a22 0x248e0c480350fe6 0x249e272865f0951)) (q (w 0x2a4e20c841b0d29 0xbdc5b0c45f08d9 0x22ac1668a9301ae 0x235412a83f70612) (w 0x2d8e41a87b51192 0xac45b189991085 0x19e418488d096c7 0x2d8c423864d1086))) (q (q (w 0x23465aa864b0562 0x23442868b4908d1 0xd43f989230f26 0x199433d40359016) (w 0x11a615889330612 0x11ac332c6230ce9 0x248e1fa83f711a3 0x151a5b1c46300c5)) (q (w 0x2dce2e1837b06ee 0x2e625becb69104d 0x10e43034b8b899a 0x19f458d882a971b) (w 0x2c6e1bd837511fe 0x2e963f980d10f25 0x2c6c184832d0666 0x141a58dc80b1086))))) (q (q (q (q (w 0x192c0bd866d165e 0x177c2a586910982 0x1ed4112829d06a6 0x2cbe4238637106a) (w 0x2cbc4bc831f1749 0x208c41a87b50612 0x2c6c01a88271692 0x13045ac4b2f9016)) (q (w 0x12d40c0866f0a0a 0xd44138b491046 0xff44da4b599016 0x40c17b812301ae) (w 0x26c27684ef02f6 0x211c01a88271016 0x28745aa81388137 0x2d643c9809b0206))) (q (q (w 0x2d2441188470c6e 0x4e6597880b1636 0x39c18c86c70df9 0x40c0918a1d16aa) (w 0x26c2a5823902f6 0x1c41a87b50f26 0x208c4238637001a 0x4e417e8b2f1692)) (q (w 0x364058035104e 0x19ac2c98ad50c11 0x14242128103143a 0x1414260854b054a) (w 0x2d244118637106a 0x202c58d8035104e 0x4e418a87f30f6a 0x211c0068181096a)))) (q (q (q (w 0x22cc58d8035104e 0x202c01a88271636 0x26e1c78b38801b 0x1d4243843114e1) (w 0x48c09486b301f2 0x6bc1d681810da6 0x2a3c0028a5d0f26 0x1c06b84690fe6)) (q (w 0x2c042cc85930016 0x14b44c78b491046 0xdec4058035104e 0x20ac006883b06ea) (w 0x2d245d4400796a6 0x1222003c0071016 0x2de429a400d88c6 0x39e31380358a72))) (q (q (w 0x2c4a09cc44d078d 0x9a42e942f78cb2 0xff6274868e85fb 0xbaa0c7c4eb031d) (w 0xaf416d4469917e 0x23c237ec1bb0d8f 0xa641084793852e 0x18d42a8429983ce)) (q (w 0xfbc24983d29017 0x175c31a855891e3 0xd0c1a4890094bb 0x2b5602081c494e3) (w 0x93e29b8535049e 0x2c0621b84430035 0x42c58dc8bf05d1 0x9541818236965f))))))) (q (q (q (q (q (q (w 0x2ae25a9c6790cea 0xb0255cc889002a 0x2d3a169c0cd05a6 0x20941664b5582ea) (w 0x18dc2318b04904b 0x2d66189866e960b 0x19ca5bcc3330ced 0x2e9618982cb0486)) (q (w 0x141a5d4c4050745 0x27bc2384bab8306 0x238e471847a93df 0xb7a5d7c0730251) (w 0x13044c14bb18c56 0x1ebc08181909767 0x1ebe31a89888323 0x147c3e64bb58bae))) (q (q (w 0x2ede37c87248f9b 0x2ee62e084c10d29 0x2eee32684cb1389 0x2ef632684cb0d0d) (w 0x1a8a5dfc2f111dd 0xc7437e4bc18bae 0x5fc094431d85de 0x25e445589e08dfb)) (q (w 0x2e1a4f0cb1f143e 0x5ec5854a1f88aa 0x2c7e2ee8b8c9617 0x11a25c6c3f70a69) (w 0xc244904bc38216 0xffc12b85ba9243 0x2f1e3118470978b 0xb2a5e4c0d71361)))) (q (q (q (w 0x177c08b4bcb8612 0x106620c8516979b 0x141a5e7c3e70979 0x18344a24bd182f6) (w 0x141a39cc739080a 0x1a5a4a2c4c1084a 0xccc48c4bd38aee 0x1c6638c870c97ab)) (q (w 0x1caa28ec37b0a39 0xdec396472b86f6 0x1b061ff86c086f7 0xa62396c45d16e9) (w 0x160c47842998ace 0x253631a894c91e3 0x2b6201bc3e7006d 0x8ec0604ad98c6e))) (q (q (w 0x2cfe19a8b3e8183 0x15562aa861b0ab1 0x2b7a2acc3d91299 0x1ec420494d87ce) (w 0x69c47b4adf8fd6 0x64406f8a4696eb 0x286600f8a18948f 0x245607988c11229)) (q (w 0x2f5e33e8bc502b1 0xbe405f8acd129d 0x7ec16782cb04be 0x74c158894905d6) (w 0x8f4165494f8322 0x74c158894f03f6 0x253c01182ce929f 0x74c0fe80070562))))) (q (q (q (q (w 0xe1a5ecc1a70a36 0x2f763938bdb8e22 0x7f25efc1ad059d 0xbaa5f0c1d500da) (w 0xfec33e4be383a6 0x2f9e0e9846897cb 0x11f25f4c44f0a2d 0x2bf25f5c45901fe)) (q (w 0xbac17481d905f2 0xbec1734bed8322 0x25d42a44bef85f2 0x49212fc26304be) (w 0x21c410d49758216 0x16bc19b867c8437 0x49c05f8a56866f 0x11ea5f8c1910252))) (q (q (w 0x62428b4bf381fe 0x11b25fbc44d17eb 0x118c2474bf99212 0xae41754bfb8c6e) (w 0x133442d4bfd821a 0x12d43394bff89a6 0x300e308847a9803 0x2b72602c5e50aa9)) (q (w 0xd2c4974c078b2a 0x27a2497c10f09be 0x14ba4abc59512ae 0x286c42c4c098b2a) (w 0x5f43b34a1b8f2e 0x16344e34c0b82ee 0x1da24e3c6350ab6 0x1dfc00d8015003e)))) (q (q (q (w 0x106620c8510981b 0x97612e82690bf5 0x1c9259ac60d1669 0xeac4e54c0f8936) (w 0x43c1764c118c72 0x13543434c138696 0x137c4714c158ca6 0x135c23d4c17820a)) (q (w 0x22ec3444c19820a 0x307639083a29837 0x64426a84db1201 0x141c1f38504983f) (w 0x27660c889d89843 0x28ea414c1911051 0x64434d4a3b8322 0x3e0c8800e8d37))) (q (q (w 0x1aaa34fc1910d3d 0x64435046ab8322 0x1aa60c886a88d43 0x1ba2373c1910dcd) (w 0x64437146e98322 0x1a960c886a48dc7 0x88a36fc1910dbd 0x64448042238322)) (q (w 0x1b860c886e09203 0x295a561c1911585 0x6443534a578322 0x2a260c88a888d4f) (w 0x2bf2520c1911481 0x6445344afd8322 0x29c60c88a7094d3 0x1f720c8c1911049)))))) (q (q (q (q (q (w 0x18c440a48258d2e 0x1aa436e81e09847 0x309e37c8740984b 0x4c44274bcf979e) (w 0x15843e64131909a 0x30a635486e68f9b 0x180a3acc6a10eb1 0x1aba124c2530492)) (q (w 0x1b4a357c0750d36 0x94615c1b10d52 0x1b8c36c81dc985b 0x18bc318888483bb) (w 0x5400d87628db3 0xf4a617c863003e 0x184c2a44c318d56 0x69c1674c3385d6))) (q (q (w 0x2f365e68988986b 0x30de10880330415 0x12e24b9c19912e5 0x30aa61cc6e50e7e) (w 0x30ae16582cd0056 0x172434384070bed 0x30f6164852e9877 0x30fe26484c30e4d)) (q (w 0xe442398031077d 0x22d632688b49883 0x11ea621c10b05d1 0x19da622c4df020a) (w 0x156a623c58b0b22 0x15845d04c498396 0x2062625c58f0b16 0x2732626c33f118e)))) (q (q (q (w 0xac41748c4f81f2 0xcfc62682951032 0x31361ef83d907ba 0x2ba413486a50e19) (w 0x14bc2fe85f9004e 0xc4c18689550402 0x31460d385951456 0x154a629c357188d)) (q (w 0x310c40c4c558aba 0x2db2621c2db055e 0x2db62c7858d040e 0x315e2a980650aa1) (w 0x11bc22d8b6d0a66 0xb7430f862b057e 0x163c2c6822b05c6 0x163c2c68c568a67))) (q (q (w 0xcfc0e582e698af 0xecc621885298b3 0x310c62c855a9887 0x163430f82af05aa) (w 0x71a16ac33f0b1e 0x8ac5b68c570ac2 0x1dfc15381c696db 0x42c091817f1896)) (q (w 0xb6c5b6863910a6 0x1c2c06b822b05aa 0x3cc3d080ed01ea 0x20041ad83570a66) (w 0xe8a16ac819189a 0xb9a299c7270e3a 0x13c4548470b83a6 0x1c2a278c3df07ba))))) (q (q (q (q (w 0x74c4bd470b8562 0x1f9c10382da92f7 0x25644bd8801055e 0xd5c1ad833f170a) (w 0x81e40c82d510fa 0x67c475859d0a55 0x1a4037820f14d2 0x30344448179024e)) (q (w 0x72c0ed82a70552 0xbb440086130fce 0x40c5c2895912f6 0x160411a82311032) (w 0xf7c1ad833f106a 0xb5443e83d907ba 0x81e6298891040e 0xb562c7858b1741))) (q (q (w 0x214a1abc1d303fd 0x5e4093435b918e 0x2db62b7853494d3 0x67c5d0c38f0a75) (w 0x30362c7858b03f6 0x10ca621c5c3182d 0x15cc16a4ac7958e 0x163c2c58ba0989b)) (q (w 0x2b4e569881898a7 0x31662c585910ce9 0xa0c629819f15a5 0x2402569c7e710e2) (w 0x74c4b14c538b3a 0x192262ec10b18b7 0x74c5e14c5f8ae6 0x1304429881918c3)))) (q (q (q (w 0x1f9c34886950c6e 0x318e2c8858d040e 0x295a632c34b05d9 0x253c40c4c6781b6) (w 0x1440081a704c2 0x148c41a85810506 0x253e56987e70a36 0x15fc1e283991499)) (q (w 0x1dfc156844f1112 0x1f9c29f806900e6 0x318c44a8ad30a46 0x31a61ab8818949b) (w 0x218c634863d1499 0x253e3f38283129e 0x2004526c1d312a9 0x2b4c14182f11032))) (q (q (w 0x240c14a4ad38fce 0x2b4c1ec83dd07be 0x311a1ecc94f111a 0xf761188891042e) (w 0xbb21efc07303fd 0x74c609488d8d0a 0xf646318895129f 0x17e21ecc7e71032)) (q (w 0x2b4e234847f0a8a 0x1a94609c341118d 0x18dc38688531032 0x6ac2e3869115d2) (w 0x14a42fc85fd035a 0x146c2c085950a56 0x1e82631c5910b1a 0xac4634c2cd01c2)))))))) (q (q (q (q (q (q (q (w 0x19dc40c83090666 0x16442c58c631122 0xf6415488890506 0x42c5694c63840e) (w 0x18dc26088531032 0xf742ca86910d2a 0x22241418c631002 0x163410383d90552)) (q (w 0x15d416a4ad38b22 0xf64631c87105ab 0x31644484ad395a6 0x284c2ca8c6298d7) (w 0xaa44448ad3112a 0xf66635828307b2 0x1a42569c18b0a2d 0x24bc40c4c638c6a))) (q (q (w 0x31be1cc855498db 0x2002638c1cb0d39 0x1aac60e4c73800a 0x31d64978852983b) (w 0x21f463188950756 0x16442c6820707b2 0x31c42ad4c779032 0x31d42c7858d0c72)) (q (w 0xf6443e8c63112a 0x20642c8858d040e 0x264c40c420798ee 0x154c2a881cb0732) (w 0x16342c78b0f10a6 0x2c3e625887087b3 0x8ac29b8ad50a69 0x185a56ac58f0b16)))) (q (q (q (w 0x43423d4c4b88b2 0x31d603081ec98e3 0xfe01f80cb06fd 0x2a0e0858a831199) (w 0x1a6263bc45d1695 0x31e62c6859109d2 0x14aa63dc02b035d 0xff263ec241048a)) (q (w 0xff62c685910c6e 0x28ee15982b51475 0x276e1ce811113b5 0x31fe0d786d10dc5) (w 0x2e5a640c61f05b5 0x1ba43af4b9780ca 0x32162e389009907 0x18c42a98c5703d9))) (q (q (w 0x21c4070893698af 0x200456a87e70f42 0xc241ee82f30666 0x2b7249bc891188e) (w 0x163462b4c87834e 0x321a62bc58f0462 0x2b544388c898b2a 0x20043f38c5710fa)) (q (w 0x222449b82f105e6 0x162c2c682070c02 0x2b56326866c926f 0x17f249bc9370c91) (w 0x24ec3f34c579492 0x313443882b111be 0xcb418488011032 0x279449b4c4d988e))))) (q (q (q (q (w 0x322e0f9854893cb 0x225440c89df10a5 0x2244322862f0c66 0x134c4e24c4d989a) (w 0x16642cb8900991b 0x11bc1db848a8b33 0x18b416082d301a6 0x163c11a84f108ba)) (q (w 0x24dc626863f05e2 0x2f243fa40d38b22 0xb4e0d38595059e 0x206406983fd06b5) (w 0x1a4419f82f11002 0x24dc626863f112a 0x311a069c58d0b22 0x69c40c82b11796))) (q (q (w 0xbc440082f30fce 0xb4c448435b989a 0xbcc3f389e506b6 0xbc440088190562) (w 0xd2c38542d3989a 0xb4c438855f10fa 0xbcc40087e71032 0x34c49b8c4d05e2)) (q (w 0x16342b2860081a7 0x31a2169c2070b16 0x18021adc3090666 0x81c2c5858d0af6) (w 0x69c0858c72876f 0x1cc0c181fd024e 0x15bc22888710efe 0x163410386010c0a)))) (q (q (q (w 0xedc3f381d30b16 0xb4e169887d1032 0x1814169844d10c5 0xb4e103858b0b1a) (w 0x38c1dbc0db15f9 0xb4e169888889e3 0x1b8a2afc19f0a75 0xf40e2463f9482)) (q (w 0x24de18482cc9113 0x27962968b070a51 0x2c1e26785cd0d0d 0x7560ea839d142d) (w 0x31425e5caed10e1 0x311e16987e70b02 0x316444888a91031 0x31342498c38989b))) (q (q (w 0x20d42c085fd129a 0x19ac4f481471876 0x3164448864d0b2a 0xb41c34c6985a6) (w 0x69c3fa87950816 0x1a9438a86fb0632 0x160445382f90dce 0x165433589e9028e)) (q (w 0xa1c62c88910c9a 0xb4c3f38c69051a 0x20d42c08c388e2b 0x184c173881898e7) (w 0xfac20588ed03e6 0x30ec2fb868518e6 0x19ac24989e9028e 0x3164448864d0b2a)))))) (q (q (q (q (q (w 0xbe419e414785a6 0x51c4a685f31202 0xa1c14687150926 0x27a441a858118d2) (w 0x19342ca866b1876 0x1f9c1698c591122 0x22d20a3c87d161e 0x19340a389c502c6)) (q (w 0x51e1698c591122 0x214c173c6390f99 0x10ca2f9c58d09b6 0x17242fd471580e6) (w 0x165458747cd880e 0x311c18c4c6985a6 0x240435284af0df6 0x11ca623c8350b02))) (q (q (w 0x20043d0838501e6 0x68c18983170a5e 0xf9c58787e7188e 0x19ac33685fd05f2) (w 0x21f42e585c918d2 0x193445389c50d0e 0x311e1698c591122 0x170c634cc6910f9)) (q (w 0x3840d94c7385a6 0x1c5409482010056 0x1bdc61c86d50e62 0x20d42c0849311e2) (w 0x1c5626c89008367 0x3032398c8350b02 0x232c17c873104ca 0x31cc19e85fb0366)))) (q (q (q (w 0x16542ce859b10e2 0x311c3e68c591122 0x6ce16987e7028e 0x30e418783171201) (w 0x17f424985cb07ce 0x6cc335866d0bf2 0x20d42c08c470f9a 0xb4c62c88910c9a)) (q (w 0x124c1a289008367 0xa1c41a85811196 0x1a1c19e859b051a 0x224432681b30be2) (w 0x1cc616987e718b2 0x160439882f90e29 0x166c1468287106a 0x17c419e864d0d0e))) (q (q (w 0xb4c62c88910366 0x7dc54547158fce 0x21f422e854f170e 0x136c20685f310a6) (w 0x17c443886870e2a 0x3164448864d0b2a 0x1f9c0a381b305a6 0x17c616182f4828f)) (q (w 0x1bec33584af0632 0x193433682f90d4a 0x16040698c591122 0xc643fa8b0e81a7) (w 0x34c39184b707d6 0xd9c37386a50df6 0x271419f82f910fa 0x81c41a8581114e))))) (q (q (q (q (w 0x1dfc0c5828d050e 0xc243358c3b051e 0x3164448864d0cda 0x143a069c7e705a6) (w 0x51c06984c1089e 0x6cc147877f0316 0x34e43182d30fce 0x51e37181d10d41)) (q (w 0x16440c08b790f41 0x68437441b38b16 0xacc52482d1135a 0xd6c53d80e10c1e) (w 0x85c19988010f42 0x1644283867b0612 0x20d42c585810462 0x134c44881b305a6))) (q (q (w 0x31a218cc7e701a6 0x134c32682d3138a 0xdb40c2877e86b7 0xbe44808241144e) (w 0x160445389ad067e 0x12ac61d8207106a 0x1e8433683090962 0xb4c1ad866b096a)) (q (w 0x260c43e458b8c9a 0x13e442985f70b86 0x19ac2c584c10996 0x34c18c864d06b6) (w 0x31e2069c7e705a6 0x318c43e43198c6e 0x2cbc234833f03a6 0x214c40c810b06b7)))) (q (q (q (w 0x1f9c2c6859107fa 0xd6a2c5c0d3112a 0xd6e085858d0b22 0x17ce17681d310f9) (w 0x214c1adc35b1031 0x162e2c588628df7 0x163438ac33f0d29 0x162c26080d3112a)) (q (w 0x193c249866a8e63 0x18d408585f28927 0xff434788531032 0x22542c685910e62) (w 0x1f9c2c584c101a6 0x18dc37d43fd90c6 0x34c44a858d1312 0x29222c5c33f0fce))) (q (q (w 0x17ce28285070956 0x1f9c069835b1129 0x2004628887086b7 0x12d43d08a8f0136) (w 0xd6c429817b0a0a 0x1f9c2c0858b1122 0x20622c5c2d307fa 0xf761ee8801170a)) (q (w 0x1bee07f81090d55 0x1cc62c58b2f1031 0x164422e8bad12b1 0x20643bfc6370b1e) (w 0x162c39887cd90a6 0x2a422c5c0d3112a 0x130426688530c6e 0xff406988950b16))))))) (q (q (q (q (q (q (w 0xc0417c866c8b17 0x12ac21385f51202 0x5ec28285071842 0x214c31b89891122) (w 0x16042c6833f06b6 0xff40698895106a 0x1f9c2c5828d050e 0xc3433645f585a6)) (q (w 0xd6c3e647318ca2 0xd6e06988950bea 0x20640bd810314a5 0x214c31b8699067e) (w 0x162c1ad84c1099a 0x1f9c069889507fa 0x2402069c58d0b22 0x15ac2aa435b847a))) (q (q (w 0xb4c2c689c510fa 0xff630681cb01a6 0x17e411e802f17d9 0x16544f488ed0a56) (w 0x21f416a854510e2 0x11641fe8895138e 0x72c1cc860d0c22 0x11a423f847b117e)) (q (w 0x1f1c11588190216 0x20d42c78581046a 0x8ae1698c6b01a6 0xcfc18c8c4d1129) (w 0xb56115885310c6 0xba21ecc56b07b1 0x117449c80f9175a 0x18dc1fec58f0b22)))) (q (q (q (w 0x218c453889509d2 0x2064115885318d6 0x8c35342d585aa 0x48c0938457084e) (w 0x14c28285071842 0x11a40d9847f08f6 0xb5416988350b02 0x1a420d9c10b1122)) (q (w 0x162e2c685910c6e 0x214c2c5834b1129 0xf7419f88190366 0x2ba45e5887c8367) (w 0x1c442ce83d90136 0x109c39389010046 0x308409181270956 0x40c1a085050a0e))) (q (q (w 0x225431b817b068e 0x34c41a8581189a 0x206416982d50366 0x225216ac22b10a6) (w 0x214c16a88a70efe 0x6ce0d988190456 0x8ae1f383ef0bed 0x264216ac1750f41)) (q (w 0x42c1ecc04b0092 0x162e26681b287bb 0xb522c7c6df0dad 0x5cc17783710656) (w 0x48a103c0d3040e 0x17d606b82d5820a 0x22ec18489e911d5 0x187c19f82dd05be))))) (q (q (q (q (w 0x31b444a8a910d2a 0x2064085812301ae 0x1634400820705de 0x130406982350462) (w 0xb4c63588530366 0x19ac1f385f681a7 0x26ac53842078b36 0x136c26a8685040e)) (q (w 0x6cc41a85810c9a 0x8c646382d318d6 0xcfc11886951129 0x13042c68819118e) (w 0x34e06988530366 0x22d41fe863910f9 0x6cc26088190696 0x8c606982d318d6))) (q (q (w 0xc6419f83fd1031 0x130411888950c6e 0x34e06988630366 0x34a11ac58f03c1) (w 0x18dc34740d38b16 0x8c444a80d310a6 0x6cc260858d0b22 0x6ce2d0890081a7)) (q (w 0xbb2118c0f1133d 0x182c2a442d38396 0x29ca18cc5c3138a 0x76c4ed43fd8962) (w 0x99413685488b03 0x163621283be8b17 0x163e03681090249 0xe8c025805303fd)))) (q (q (q (w 0x164612086e683ff 0x1bec355839d08f9 0x125e24b86168e23 0x11e43bfc40f13cd) (w 0x2ea423c47a189b6 0x1f3603681248f8f 0x19b23f3c05303f9 0x17dc44348018ca2)) (q (w 0xc6c11186fe9033 0x1bfe22683bc8447 0xcb41b848358aca 0x158428f89fc90a7) (w 0x21c629f857e90c7 0x73e1cd81cf1201 0x218e439886310fd 0x19f435f85930d75))) (q (q (w 0x31601180c48d77 0x1afe2c485870c2d 0x21ba43ec56514b9 0x103c2fb47138e26) (w 0x19545504891880a 0x22ee2ed855a912b 0x23ae32a82f90d15 0x185a478c4050a0d)) (q (w 0xccc3c8451d8a3a 0xa3414386e2933f 0x276e1808616938f 0x19aa383c7070ffd) (w 0xbdc40149fd8c1e 0x294e40487fb100e 0x1f9a538c65b14dd 0x11c0fe47e78096)))))) (q (q (q (q (q (w 0x29ce3f3847d009e 0x2a2e0d0831105a1 0x18d428f85d718a9 0x1a042e1851c9523) (w 0x1a0631085348a3b 0x29da550c55d0a69 0x2a44401410d821a 0x29de3fd88090ffa)) (q (w 0x157a548c1d30745 0x147c550455f8b26 0x22ae06988aa9543 0x27a11bc0d3046d) (w 0x34c3b9409f81a6 0x1a8e06986a28ee7 0xc8a193c0d3064d 0x34c4a8432381a6))) (q (q (w 0x25e6069897892a3 0x17fa18fc0d3063d 0x34c08b45ff81a6 0xc960698324822f) (w 0x524dfc0d3137d 0x34c4e0401581a6 0x245e06989169383 0x6a51fc0d3147d)) (q (w 0x34c00f401b81a6 0x20e60698838803f 0x2a122a5c0d30a95 0x34c4f04a8581a6) (w 0x1c3e069870e93c3 0x1d422d1c0d30b45 0x34c5a9475181a6 0x1e4e069879295d3)))) (q (q (q (w 0x2862580c0d31601 0x34c5e04a1981a6 0x25ce0698972961f 0x223a069c0d31799) (w 0x543b24b539556 0x28cc4eb867296f3 0x2aa63528aa893af 0x1d6a5d6c33317ad)) (q (w 0x1d225e0c015003e 0x2c0400a8bcb803e 0x1d825e6c443086e 0x2fb600a801f0036) (w 0x22aa4ebc59513ad 0xdbc1b88c0d8652 0x25e4455836a988f 0x311e6238297053e))) (q (q (w 0x313600f801b16f1 0xb743b982bd0f25 0x31461968a9505c6 0x1d12387c70f11c9) (w 0x1c3a472c015003e 0x245a387c32d152a 0x214e1968853052e 0x2f2e00a801b1795)) (q (w 0x31560cd819705bd 0x2d0262cc5c10d29 0x1ac0934b418af6 0x31a60828b5498c7) (w 0x414635c1750245 0x107420f868e98db 0x6c0104c73876a 0xf0263cc015003e))))) (q (q (q (q (w 0x193c24f4c8f87ee 0x11342bd86069923 0x239600d88e49927 0x17ea5e0c01b1781) (w 0x9940f04c958b8e 0xcb44f6890c992f 0x15d43c9821293db 0x214a64cc1bb063a)) (q (w 0x172c3444853952a 0x327612182ca9937 0x1a0264fc5cb0bf1 0x1a0658985710b4e) (w 0x21aa650c2b10d7d 0x9145544ca397fe 0x42c0914ca584da 0x32a60c28366994f))) (q (q (w 0x30fa4bbc9771351 0x13d42864cab8d42 0x327e3df8c9e995b 0x1a22657c23b0bf1) (w 0x6d411b4cb18c1e 0x32ce16e82e3057a 0xe6c23f43238646 0x7642a44cb58992)) (q (w 0x314a65cc5c7196f 0xccc3c74c538b36 0x17f420485f89977 0x32fe0248c24997b) (w 0x33062f186351295 0x330e27284eb1061 0xc7c19785df0d45 0xb1e163852c998b)))) (q (q (q (w 0x7ba663c5c10aa9 0x72c175427384e6 0x332e14185fa9993 0x140258ec1831639) (w 0x111430447c78f8e 0x65c0cc820a999b 0xe741cd8c30999f 0x334e0ed8c2899a3)) (q (w 0x1a2a663c399198d 0xcfc4824cd58c16 0xbe41208222920b 0x3366040821299af) (w 0x336e33e85930fe9 0x22aa66ec5731025 0x337e349846588ca 0x45c45585e50d21))) (q (q (w 0xcc4199879d0f16 0x108451e4ce18cb2 0x271a51ec6590d22 0x60c4b64ce38d42) (w 0x339e0c18bae99cb 0x20a2674c4510c11 0xbc43f84a8b9516 0xb44490879499d7)) (q (w 0x33be2b9864099db 0x22aa678c5d90aa9 0x175c5da86010b5e 0x70c29c4cf38b46) (w 0x1842ab43938726 0x286421c860899eb 0x14d432d8a85071a 0x1e4c1084cf78a6e)))))))))) (q (q (q (q (q (w 0x188467b491f923e 0x33de2d389f103f2 0x154a3d7c5e50f5d 0x15946794cf98bca) (w 0x33ee1d3855499e7 0x45c19888ab0f5d 0x33de2b78cf68f5f 0x33c20fcc1f91509)) (q (w 0x25cc67c4cf1874e 0x29ba4b9c635046e 0x8da537c5d70bb2 0x93c4f84cf98b5e) (w 0x15b42d386190c36 0x331e0e58cc6849f 0x19d2594c55d1651 0x1b40934cfd8b66))) (q (q (w 0x32162e28c8499ff 0x2fea680c1a10595 0x15946784bfb89da 0x340e1f58a5699e3) (w 0x1c3a628c2ef18a1 0x115c60c470f85de 0x30761bb8c1c9833 0x311a64cc2ef1931)) (q (w 0xbbc4294c4785de 0xc8e62a832290a7 0x14ca62aca951965 0x160c629453386ee) (w 0x16662c1859898a7 0x3212659c37719a1 0x76412f4c858b0a 0x73e1bb81ce84bf)))) (q (q (q (w 0xce40798a4505b9 0x95447785ba99a3 0xfec32485310cf2 0x186433a861d08d6) (w 0xcb44294d058c8a 0x33161998cc490a7 0x33e2321c5770c85 0x33e633c867d0cba)) (q (w 0x17843034327864e 0x196c5e04d078872 0x21e248cc6791232 0xcfc3854bc18ae6) (w 0x17242e18c1c9a13 0x343612285f89a17 0x1642687c1d10a65 0x7c5bc45918d52))) (q (q (w 0x20e627584e51072 0xc961928a87046d 0x6743e985d7140d 0x188433c4a078332) (w 0x2de62728ab8950f 0x21d25d4cba90a0d 0x69c6764d11986a 0x344e15a82ce99db)) (q (w 0x1e5268ac0ff0245 0x1240f14d178b26 0x346632d884483c7 0x269a68dc03d08e5) (w 0x1ebc46a49a781d6 0xe5c68d89949a3b 0xdb414d89169a3f 0x196441e88c8922f))))) (w 0x348639c8506907b 0x14043e384571491 0xbe401285908f8f 0xb23)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(3,67),(6,1108007568822427798),(7,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,127556637491281),(26,70126147164355531113824388),(27,563017030409265229),(29,9408947493957323702462),(31,7342691439533838475398),(49,1108007568553951367),(75,125355601207437),(77,1876183),(79,4422080338314117699579800034803847),(80,114362968227976),(90,7047444454062500708488),(91,9408956502805039865976),(96,68726255132717),(98,22542538678277),(104,32989040255005),(105,77078356160951919157158050),(106,139105000063149),(115,70126147096801536703266948),(116,846777897163399315),(134,47832917008403),(138,1753239),(139,139100905914530),(152,8560253110688288637014),(154,1085497268139327657),(155,129757943210148),(156,1085495068646211720),(157,122608030015634),(160,140202162667727),(163,17613609726801645310645872814238875652),(169,8043501078399339872396),(182,846776247694688277),(199,9408979023553701355727),(200,2150098844208105591415719610859524),(201,846776247694688413),(202,30239321489415),(215,10773132750418941878276),(216,10773348923201055662084),(217,20771398479259925572409339057071931438),(226,810742502202318980),(227,1026915284316102788),(228,1026919682631049348),(231,17614360255194815450199064448174727207),(234,463926292795170823),(238,262460819745340580137078677510),(239,10847144912193109426215),(240,10847144907794660253702),(241,10847144912193109417993),(246,95668787273862),(247,126455515504774),(252,9335137994713928704162),(255,12027736546106338050089),(259,563017031214809165),(267,103915996954748),(269,1026940575633997924),(273,37480611392548597035008028),(277,62129789706317),(280,15369216133),(282,262474118076930293647676858374),(283,102266259734690),(292,8892402627796626940069),(295,76473745681695617137934504),(302,62127776063527),(303,56628540219439),(304,55528558764037),(309,30239925592079),(313,126455716831366),(322,2029367050631890780169),(325,8523702366),(330,981902380337037398),(332,8892371076208741654664),(341,8892402627796626907281),(349,122604070346814),(352,102266662445202),(355,3726683693039764267029),(361,91813382119446),(362,5838733332),(371,130857387729111),(379,140204713058533),(382,13503584177088541343783),(383,9297974246605583335548),(396,572019281996005414),(398,125906632220841),(399,103915527094429),(400,1135011022027219100),(401,6789217066326523355284),(402,1139510223205400738),(403,1139543208554152093),(410,828761849185280148),(411,139104395632813),(413,55529833930793),(414,69827377872958),(427,463901001410486280),(429,2150158270771006118243477641109550),(441,80273342496835),(445,216060880781411),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(451,178125984538628),(452,178127595151364),(457,1044961022799421573),(463,1468229559387799623),(464,1468220762757849094),(465,1468229558850871302),(474,1035945575865442438),(475,144296838723706290810587421937615167987716),(489,15053020595190753755202),(492,391843405627465735),(494,47832446869511),(495,26391030841361),(496,119860593524899),(510,563003284902903825),(517,55531578957860),(522,38387453479846891496267846),(523,563012082741321796),(524,15101190304),(542,140203907621071),(557,108312969494662),(562,1148557008569884834),(563,1126021967331434643),(564,423386197419933718),(579,122060220711062),(582,123709488226454),(585,68726725271643),(587,441403896880578610),(594,14698111124),(595,138003609215111),(632,17614360195764928077464284904494039061),(654,1000293939306824141793743487026),(656,15436906723),(665,32040297760945562395926534),(670,1139534414541717664),(677,9408947495606255190178),(682,1071984270166769830),(684,1148550411634450594),(687,1031448572636012581),(689,16712081639),(704,56630687752199),(709,56631426015279),(710,108864805601361),(711,47831507435527),(712,2150098845115095104028022419824646),(716,279807395833728110513388732462),(721,1148550411634221218),(722,13429788191944442740780),(731,1135039063399366860),(732,1135039063399366828),(733,1080994217999302828),(734,1135039063399170220),(735,1135037413527748780),(744,13503521126143398363182),(745,13503584177088541343790),(746,13503584176538181550126),(756,77078245480486929828659406),(757,1144046262788145326),(759,936862535100989575),(760,136351858360373),(761,1010196855158174857030877593632),(762,9999933472),(767,76171219038349435975893196),(799,262463237744594295481530769412),(801,136905708413112),(818,16980476115),(832,1139543212245418153),(842,140203706269886),(843,16712007895),(845,1751936540138848260),(846,8523276326),(847,1769950938648330244),(848,1787965337157812228),(849,76171219038349435975631020),(850,1751958533056086060),(851,20605184100368234123130393486312914948),(852,1823994134176776196),(853,1842008532686258180),(854,69827176415287),(855,19948751844240868136501252),(857,3318025),(858,3350793),(860,3691249684),(861,9334899277542714024004),(863,7181320242),(864,138554573168781),(865,15089787958355189424134),(866,2056388),(867,846779546632364196),(868,97314295693328),(870,3318043),(872,3252517),(874,3350821),(876,136905774579814),(877,3285287),(879,1769972931565568044),(880,262462330902642123870004674578),(881,1783483730447679532),(882,14352044320389790793794),(883,1819512527466643500),(884,1842030525603495980),(887,1144011620587798544),(888,1148557009375166637),(890,3350833),(891,14499618272979467206722),(892,14794766178158820032578),(893,1842020080779714564),(894,15944260919304),(895,1085495068646228164),(897,508963389318750249),(899,69277554925620),(901,463904850171043881),(903,1148557009375109289),(904,123616465476733269268643844),(905,15301697604),(906,140203706269759),(908,2679109),(910,3252551),(911,3318087),(913,14942340130748496445506),(914,1801489334743490578),(915,14610298737421724516418),(916,1837518131762454546),(917,224307217989731),(918,136904097587350),(920,68726724976693),(922,69826370846779),(924,4685909891720273322016),(925,6510329948),(926,80273342496875),(930,756685010740740136),(931,1026900988382969956),(932,1134987379439861884),(933,1143994578694602878),(934,1148550411634589886),(935,1080944183911415920),(936,8043748802220791185540),(938,963850593599782998),(939,563009333827764284),(940,1652857348336697348),(941,80273342496822),(944,1035908187637710950),(945,1008886589873487968),(946,810728206269186100),(948,657604719426961424),(952,3691397158),(953,9408978987815210918053),(959,572025878461669447),(964,15053047628335000698926),(969,102266461036706),(970,486444288650321940),(976,572025877991931983),(983,1148557008704086178),(985,15369142419),(987,9408979020803848028308),(988,56631627382820),(991,69827176046639),(995,555394991147974567026202939902962109530118),(998,22541464928263),(1000,1148550411634622679),(1005,10872848518),(1011,39035414544391),(1018,486444289657053225),(1024,68726724984891),(1029,9408911461862038323398),(1030,454900949786730537),(1036,1080924390957080656),(1042,1121523861839069224),(1044,2150098844208105591415721020260358),(1046,16175079584),(1048,1117012568181407864),(1050,1085494518890414276),(1051,486444289120182308),(1052,9408852910117267865652),(1054,17114833069),(1056,1116972980930379896),(1058,1139548160786202828),(1060,139104328908948),(1065,139100369002656),(1073,77077876329391983673786468),(1080,9150666052578913353831),(1086,1148550411634393254),(1092,810742502202318997),(1094,4685972946511357853718),(1096,62129655373895),(1098,8523595835),(1105,463924093772251215),(1106,6936804533563372576901),(1107,69827377741886),(1108,69827377741879),(1109,140200551743650),(1110,69825297276990),(1111,6510272582),(1112,1148536116574019782),(1113,69827377766455),(1114,572025879736934462),(1115,140203706269907),(1116,102265387180181),(1117,74357830277398994273820838),(1118,572008833883758614),(1119,51682885394454),(1120,2056340),(1121,1139547610292052116),(1122,34088551882774),(1123,47832917008437),(1124,17114833132),(1125,69827377725500),(1126,47834259308599),(1127,14094344325),(1128,16980476100),(1129,60480052568134),(1130,17114833084),(1131,136901546721392),(1132,13540387581146570522690),(1133,16175079646),(1134,17114833077),(1135,16711614633),(1136,127008023134358),(1137,572017632124526614),(1138,981897982156013608),(1139,1720525),(1140,140204713017532),(1141,69825297096763),(1142,563012082607079492),(1143,16712081592),(1144,436900846203625504),(1145,1679508),(1146,1085470876437389472),(1147,30240126828564),(1148,139104999669869),(1149,136905774579798),(1150,136901546721366),(1151,139104396026044),(1152,262470492037476332793191841836),(1153,16711868600),(1154,96767761178685),(1155,103366442524819),(1156,896315842521899142),(1157,968383332164452484),(1158,16980590773),(1159,1761428),(1160,69824827285557),(1161,1085491218543353992),(1162,16980025501),(1163,9334908288591199469713),(1164,1139543210701848630),(1165,56631627014151),(1166,13758603411),(1167,8560127020898335375496),(1168,16979435581),(1169,16980254925),(1170,69825498669118),(1171,1148541614736162970),(1172,17114800312),(1173,572019281996005438),(1174,8892402627796627202245),(1175,8523538487),(1176,1085468676608802952),(1177,32989040254996),(1178,562980193548083220),(1179,103907406004244),(1180,135254830145686),(1181,454896551270432809),(1182,127558718603428),(1183,81917643235364),(1184,68725651243059),(1185,105007051849766),(1186,122609573044256),(1187,2271904730338006202848682145497134),(1188,34088551882790),(1189,1148557009711120606),(1190,68726255394893),(1191,572013783363805225),(1192,76171182117838041390874820),(1193,32989040255012),(1194,454892702644117542),(1195,563012082606768164),(1196,4161200178),(1197,1080989263283986486),(1198,1148555905367113890),(1199,16712007911),(1200,51682885550135),(1201,30240126844950),(1202,572010484829044791),(1203,846763051944345621),(1204,62128917299217),(1205,1085498367650693201),(1206,22542136033297),(1207,10805764116),(1208,563017029805252677),(1209,631419546256495266526410383522),(1210,47832446959624),(1211,4612194984565687418948),(1212,103915996954786),(1213,56629010030633),(1214,69825297104947),(1215,53332622934045),(1216,963849490866184201),(1217,15503966423),(1218,9999482902),(1219,97926976340410231442186276),(1220,1148557009711120574),(1221,29139205685253),(1222,1720341),(1223,138553766846531),(1224,391851654179504150),(1225,47833453879334),(1226,1044961022799282309),(1227,13355458647),(1228,68723033915421),(1229,68723168157725),(1230,29139205799955),(1231,139100904931356),(1232,14094467093),(1233,945863677914292274),(1234,9371909852130196578344),(1235,1286291),(1236,563017031214735452),(1237,563017031214342189),(1238,572024230469419055),(1239,1044961022799618212),(1240,1212485),(1241,1044949475913932933),(1242,14430011540),(1243,139100368961684),(1244,9408924974859943280809),(1245,1085498367650930864),(1246,495452589698629654),(1247,7010591509857741045905),(1248,9408686255487759679633),(1249,9664118817),(1250,572024230469492830),(1251,14610330271413866733609),(1252,9076811512392852299974),(1253,1108009218089869510),(1254,15503909014),(1255,60480052568102),(1256,4501496501875354517541),(1257,136905708314808),(1258,8412562077158187901096),(1259,55617266090229096805867612),(1260,314470321470415540720478142508),(1261,441397847687389234),(1262,495452588557656105),(1263,69827377684535),(1264,9408924946269285400736),(1265,15101173920),(1266,88255311515560969450618884),(1267,69827377872990),(1268,563017031214735420),(1269,1144052852139483223),(1270,139100570427540),(1271,945837292387057700),(1272,1139548160853319868),(1273,69827377684542),(1274,846777897163456533),(1275,9076843046387410083975),(1276,572025879736934494),(1277,1022420481855627428),(1278,68726725247027),(1279,1022418282630906004),(1280,8781690634858913120422),(1281,1876116),(1282,1085498367449768112),(1283,1085495069048594558),(1284,1013430327111630998),(1285,69827377856604),(1286,101165807689789),(1287,9372026932528314458153),(1288,1044962121102721159),(1289,572019282331623472),(1290,6936718953624775065733),(1291,56631627399206),(1292,981897982156251301),(1293,76170222544800060187263008),(1294,9408947485154249990166),(1295,15369142355),(1296,68725987065885),(1297,8855473082259450224692),(1298,9335178533161177743570),(1299,62125158727697),(1300,14094073925),(1301,4612194980714644938793),(1302,12012994615),(1303,16912310332),(1304,123709488226464),(1305,563009333827960868),(1306,508960090381459488),(1307,1080994217999302821),(1308,16980566204),(1309,2150190453584401461496005454520324),(1310,1148557009710866622),(1311,102266460979345),(1312,1787965339640979460),(1313,4685981958111746252841),(1314,1466516),(1315,1823994134915096582),(1316,123314603042287727034376258),(1317,572025879736918076),(1318,3800484172986658979881),(1319,508967237811044429),(1320,1130538760830238870),(1321,6641395388265725198388),(1322,122408425186410819356295234),(1323,342311506240749574),(1324,17594132267013),(1325,495452590638030889),(1326,9408924972660920205478),(1327,53332488708128),(1328,1761301),(1329,14428667926),(1330,119688342092277903713206338),(1331,8523595831),(1332,1476534280),(1333,247725470047715335),(1334,7584178224),(1335,8892407130847169839230),(1336,9372085538152712339582),(1337,391858250309730311),(1338,123314529255310332684501058),(1339,54407786769205916978675764),(1340,4161200147),(1341,572010485097168925),(1342,1148557008100319422),(1343,7637744768020833730696),(1344,77078171589914098054824056),(1345,47833453936695),(1346,132503634845858),(1347,16980402364),(1348,19949194611137382822494212),(1349,2150098844208105591414070947512326),(1350,14094344349),(1351,14429888669),(1352,98530332310453589293457414),(1353,140201759989950),(1354,103366442524835),(1355,3691249672),(1356,103915996864540),(1357,8892375587506359509128),(1358,463924642386993193),(1359,69826371133495),(1360,1085497268072390852),(1361,16980590701),(1362,7584178256),(1363,7181475876),(1364,32038784983802034472189980),(1365,8389484636),(1366,9408965508355497582782),(1367,68725651234845),(1368,99515802632220),(1369,1085470876638642321),(1370,101167217795100),(1371,9298185903690354507831),(1372,1080983771162443888),(1373,486444291670548557),(1374,14429888645),(1375,68726725247067),(1376,74357498236005667501834374),(1377,33853833920188962826453008),(1378,1108003719927685270),(1379,262472305868950137102397882384),(1380,277330608654923736974124138512),(1381,72539681652918763341316112),(1382,56631425687559),(1383,115461875736723),(1384,508966138030718993),(1385,15101198481),(1386,69827377856572),(1387,30239858483222),(1388,77078356133924276226678990),(1389,56631627227183),(1390,59380540940324),(1391,9150242661430939549736),(1392,463924644199129120),(1393,572025879736934497),(1394,103915996545052),(1395,16712122549),(1396,1139548157497426082),(1397,9408924972660920287408),(1398,59380540940356),(1399,16711868597),(1400,9408965512754818957487),(1401,140204713058509),(1402,17114800360),(1403,139104932528309),(1404,1468220762757849127),(1405,463901001544548359),(1406,17614360195764928077450771906454241284),(1407,56631426162767),(1408,123709689569415),(1409,53331683303456),(1410,140202431144134),(1411,572024229798355023),(1412,119859250946199),(1413,6510313559),(1414,108313439436965),(1415,631425591254555267487008948396),(1416,563012083211083824),(1417,139105000104165),(1418,563012082606833724),(1419,4612235513113438953532),(1420,8892375604549595537584),(1421,423386197889835030),(1422,62128917282833),(1423,1148550411701575856),(1424,68915560935102388437680260),(1425,14698446996),(1426,572025879736918108),(1427,53332153073696),(1428,1085497268072390820),(1429,94569275629716),(1430,815243901531111464),(1431,51682885484599),(1432,17114833053),(1433,51682885648439),(1434,572019281391935567),(1435,136905708331192),(1436,1761476),(1437,1148557009912316094),(1438,1876178),(1439,828761849185239188),(1440,1085497267669303465),(1441,563003285842878496),(1442,15101313231),(1443,15101255887),(1444,5839020087),(1445,1720453),(1446,53332488618013),(1447,29139205857302),(1448,53329870954518),(1449,16912310364),(1450,3557007382),(1451,1148550411030347951),(1452,563017029805056045),(1453,30240126795805),(1454,1212549),(1455,1286277),(1456,1794196),(1457,1108007568822427783),(1458,15369691284),(1459,1148555360108077278),(1460,69825498636355),(1461,5839020054),(1462,1085497267938148548),(1463,1148548761964372158),(1464,1148550411231813822),(1465,69826572509251),(1466,454893802491289620),(1467,463926291520200745),(1468,77077876451020516003250288),(1469,16980476061),(1470,123153825849411),(1471,16980590749),(1472,17114800369),(1473,1085467027341361316),(1474,4161200181),(1475,15369650324),(1476,2040039),(1477,6510272579),(1478,8560320698774741164228),(1479,8523276341),(1480,135254830145734),(1481,1080994217999245484),(1482,136904097587335),(1483,1108003719927357575),(1484,6308945987),(1485,15100272721),(1486,572025879736934487),(1487,1004350551162929174),(1488,129757741858980),(1489,1761485),(1490,563000534513369133),(1491,1085495067438252168),(1492,98531217871284160153518086),(1493,53332622835729),(1494,9335133490562666307732),(1495,22542136016913),(1496,950360688592978068),(1497,15503908959),(1498,1148557009375518910),(1499,262470492332655769768214151186),(1500,140200484135007),(1501,4686036006804967399511),(1502,572025879535558743),(1503,16712081589),(1504,1144051210187161700),(1505,51682885427238),(1506,131957302001805),(1507,16845930644),(1508,565269),(1509,1135026966690889852),(1510,1135030815786934396),(1511,2515281262251981717995589676318748),(1512,6510329936),(1513,16712081623),(1514,139104395829405),(1515,76473413554704755757129876),(1516,3911173669917072728105),(1517,218258158952452),(1518,32039854985043497856811012),(1519,454892702778163205),(1520,56627600588807),(1521,463901001544704022),(1522,139101979844796),(1523,3800452665381587591190),(1524,15100805265),(1525,5839044627),(1526,1035947774888738918),(1527,33539064520742),(1528,342311506978865158),(1529,51682885648403),(1530,15101198493),(1531,16175079581),(1532,945865335302799494),(1533,1148538315932745878),(1534,47832447107091),(1535,139652338819167),(1536,563009333559263261),(1537,54432134520854),(1538,9408884439712303276198),(1539,563012082741321764),(1540,563012082606833700),(1541,85771571437601),(1542,1148522921024987298),(1543,1801492083522560018),(1544,127008694296791),(1545,47832715681845),(1546,69826371084375),(1547,8523726935),(1548,745559),(1549,572017629976780822),(1550,3763487110841554223108),(1551,2576128491667288936085707345477676),(1552,53332622811168),(1553,136905774383158),(1554,252559716987521837668862312452),(1555,12876304794493026664514),(1556,262463237744553761983627837444),(1557,2028404386586195586886435954900998),(1558,247607956756593339174916005894),(1559,1008926177124515936),(1560,262470492037476332790507159556),(1561,495452587550883862),(1562,454892702778335252),(1563,8560118009301034123397),(1564,262472305979671133941301526556),(1565,572024230469533775),(1566,3984951620871116988437),(1567,119687567288493311217205314),(1568,13960265861),(1569,69826572509271),(1570,8523538514),(1571,1148517422124515488),(1572,9076870067985174806567),(1573,549493036447842323),(1574,981897982156111924),(1575,15503908887),(1576,1148557005348479124),(1577,309519165997544756919495245870),(1578,6936804533563708219540),(1579,1010193228196248572405989523504),(1580,140202632265839),(1581,463901001746030614),(1582,463918594066391081),(1583,16711983288),(1584,463922444504588329),(1585,17593662578695),(1586,69822679662614),(1587,342311508388257798),(1588,5838905373),(1589,1946337300),(1590,5838708756),(1591,1071984270166507591),(1592,423386199232012307),(1593,77078245480481431196590214),(1594,95668787273879),(1595,1761413),(1596,981897982155915292),(1597,10773132750418941878293),(1598,55531914371117),(1599,262460819671553603842240454660),(1600,1112492474403037348),(1601,1652879341253935148),(1602,279808000370424893023302664236),(1603,486445391383273513),(1604,4612194981816908029993),(1605,4058747620857078947877),(1606,572024230469492833),(1607,8744801638765108428936),(1608,4612109407376003186714),(1609,1085498367180931241),(1610,508963388110798895),(1611,10847144917140509089798),(1612,1031423831812882568),(1613,572024230469156911),(1614,490925348289396781),(1615,572024230469533743),(1616,58829375463477),(1617,1144037465016746079),(1618,274855635860932423614562992156),(1619,47832447057940),(1620,7010609525906457469073),(1621,2150175607069896720337864199553028),(1622,9371959419221741011150),(1623,508967238280519717),(1624,69826370846771),(1625,262474421489161483201370275844),(1626,463924093772226582),(1627,495452590436704303),(1628,508963389318815791),(1629,1139514621653581852),(1630,62129655373872),(1631,252559716987521837668862337028),(1632,1148557008704356559),(1633,9408956494009484279928),(1634,631422266376491896438263136413),(1635,1044962114592628775),(1636,91812912316438),(1637,97314363261008),(1638,1085497268139303088),(1639,1044936280432255139),(1640,139100570427549),(1641,17614360195764928077432756408097587204),(1642,69825632911422),(1643,37480611401557445557133340),(1644,8560118009301034107025),(1645,9334899233556879810601),(1646,136904834842678),(1647,77078356178969069063225506),(1648,9408979023550210687004),(1649,2292174748450383325177172637827076),(1650,53329065590801),(1651,53329065574417),(1652,1085497268139065489),(1653,136901613240372),(1654,1139466234619043860),(1655,16712122597),(1656,132506654990502),(1657,1148557009375518882),(1658,74357498236005667501695111),(1659,1139543212245352610),(1660,1139543209493774498),(1661,1071984270166843558),(1662,139105000005837),(1663,22542136033287),(1664,270245118056177705),(1665,418872699906048006),(1666,16980582584),(1667,1085495067438088367),(1668,860244157368016937),(1669,38387564236863727164506116),(1670,508967235126427693),(1671,2150187984958800258231751212867623),(1672,74961813071865716085694484),(1673,29139474219027),(1674,47830903455763),(1675,1067408640581115924),(1676,1139542662422683852),(1677,13154689157),(1678,140204712976546),(1679,127558718603397),(1680,4685909895568966672416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743082,get4 s2743082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23604680f102b1 0x348e28f85611279 0x3496121823b0bf9 0x722693c17305a9) (w 0x7261058c3704a6 0x1e4213ac275046d 0x9c2964c379662 0x16b433288e69a53)) (q (w 0x5cc5f489c28ccb 0x16424e1c1050246 0x12c16682cf04da 0x22fc4718459115a) (w 0x2084265847b08fe 0x4940c087911662 0x41440b80070246 0x16463f889c31022))) (q (q (w 0x306c2e08c6f1505 0xb4e08582d30216 0x1b7a456c4591849 0x309436b84590d7e) (w 0xf7412082f903c2 0x25d44998265004a 0xac447b88c705d6 0x238a60dc10b000e)) (q (w 0x25942348c6f998e 0x11845bf80f6998f 0xe3c59e84730c46 0x34b607587649a57) (w 0x2022697c92f0b21 0x306c3d68d2f1a3a 0x34be2c8853f03e2 0xac447b82851835)))) (q (q (q (w 0x1ebc4e042858216 0x1cc3b6892f1012 0x5cc14287d50f5a 0x34bc17a89750246) (w 0x1644085853f0c7a 0x34be0758840850b 0x11a423d83491159 0x22b60858007165e)) (q (w 0x331e265810b198d 0x227a698c17b0245 0xa143e58d1d1222 0x20122c8cb890b22) (w 0xa1614285911712 0xbac2c8c05308fd 0x115423d4d338222 0x34de3118b3c9a6b))) (q (q (w 0x33c4236845f09e9 0x69c41b4d3991b6 0x6c00f837c906f 0xe561cb839507c2) (w 0x30721cbc3e90bf1 0x34dc5eb4d3b8096 0x19e25ebc1890cf2 0x38406b899f1182)) (q (w 0x42467f48c1850a 0x103c22b8ac899ff 0x11fc672847b11c6 0x23043f84d3d8996) (w 0x2f5e1998bd69183 0x42c23485911159 0x22b649788c08b23 0x3472460c34b165d))))) (q (q (q (q (w 0x35063d48d3f8f16 0x35045988bd710d5 0xa1407088ad01ae 0x350e501884897af) (w 0x63c2d684e518f1 0x196431a88c916ce 0x21aa63cc7a90f32 0x7ac69c4d459662)) (q (w 0x7ae3e987db064e 0x139400d83e10fb5 0x23245b3818f0b5a 0x35140f586590c6a) (w 0x38406b847518f2 0x63e4568bd7050a 0x49c02584270a65 0x306445785071842))) (q (q (w 0x11d40bd8bff020a 0x22b444d88930a7e 0x38469f41eb831e 0x11f42648d3a864f) (w 0x2cc41934bd788f6 0x1a9a0f5c1eb050a 0x30840258327880a 0x306458581270a0e)) (q (w 0x2ffc082817b115e 0x31e623a8893108e 0x2ed419f88c7186d 0x384456866318f2) (w 0x7ac0c7828501c6 0x20243d68d1c831f 0x15420f5c18f115a 0x1864310855b040a)))) (q (q (q (w 0xa1622b847a840b 0x116463848ad89aa 0xd240e68948976b 0x31c64638820986f) (w 0xfd61fa841b0035 0x2032088c11114d5 0x35c5144a6b8612 0x34e6676880d18f3)) (q (w 0xb4269dc0d708e5 0x2f260d3880d1792 0x24ea3c4c6e90f11 0x164c6434d3f8562) (w 0x351e0728bde9a8b 0x352616882b514ad 0x329a6a5c45f08d5 0x31a43d14d4d81c2))) (q (q (w 0x4145a84d4f9662 0x2b7416481229aa3 0x27c4474879b0b26 0x2bf24f8c6590612) (w 0x162c1a08d538356 0x1e6c28d8b2f0596 0x48c07180db05ee 0x1e7c266817b13e2)) (q (w 0x2cc400382b11aa2 0x31a43ce42f7820a 0xbde59882f713e3 0x355615881d30ee1) (w 0xc2416680e10f21 0x356663487909aaf 0x23546ab8105117d 0x2bb26abc4cd1662)))))) (q (q (q (q (q (w 0x35762c98d5b870a 0x281a17bc2f71aad 0x19fc6798d578aca 0x358630884789abf) (w 0x1e8a6b1c181194d 0x35965988d5105ee 0x27ba63ccc790fe9 0x11aa4f7c4550c22)) (q (w 0x187452988c91aba 0x1eb43fe88ab01a6 0x357c331832d0662 0x35762e08a5a94a7) (w 0xda2529ca5311a9 0x22ea6afc2a905de 0xcdc54383250c32 0x2cba45dc32d121a))) (q (q (w 0x31843f78d5f067e 0xe6445d4a87865a 0x1f4c234847f0396 0x43c54388851012) (w 0x42c67248bb9012 0xbbc0da82da950f 0x1de03b809e9acf 0x27e112822906a9)) (q (w 0x34e19888ab01a5 0x11c21aacd510f19 0x5400d838101ee 0x16cc1ca83e1003e) (w 0x35ae634878c9ad3 0x30d26b6c5770c81 0xe526b7c79d01c2 0x1a0658986810cb6)))) (q (q (q (w 0x11ca6b8c65b1571 0x1964464884507f6 0x2bde1788af69ae7 0x3da6bacc8710bd) (w 0x163c5454d77803e 0x1fd2545c25b01c2 0x2a2c3cd4d79870a 0x21bc1848333022e)) (q (w 0x35da6bdc82b0f82 0x31a43cc4d77802a 0x14ec44484709afb 0x36060ba85f49aff) (w 0x26126c1c92f0fad 0x361e2368d8582e6 0x28a435d4d89905a 0x1aee4868623065a))) (q (q (w 0x1e42514c10b1b11 0x1aec06b8a2918da 0x28a64868623122a 0x204267cc11719f1) (w 0x35f26c5c2cd0562 0x1fe4236862316fe 0x23541848d8a9b1b 0x363e49788109b17)) (q (w 0x35c6c58d9190d6 0x1d8a6c5c7f91b1a 0x3d4617844100ee 0x196c0c685ad01da) (w 0x243447a867d13da 0x362c48a832d05de 0xaa43de8cf9044a 0x11061a98b6e80ef))))) (q (q (q (q (w 0xb0400b80cd0fb5 0x18ec32d845f0c5a 0x31a44cf89188583 0xb3415887b08b5b) (w 0x1eb43c5830901c2 0x18ee3878b3111aa 0x18ec3e9892f0f61 0xcb417782da8c77)) (q (w 0x35da3edc1970336 0x23543db84e502a2 0x3094175415195e6 0xe1429486130a36) (w 0x37c06c83dd08e2 0x42c091812701ae 0x32e415b8c288f6f 0x6a41758bfd0b02))) (q (q (w 0x6a60e9851b15ba 0x23d66b58c871af5 0x23d46348d410f39 0x235446485930cfe) (w 0x42c0d448f59662 0x1ff456e81a30fe2 0x1f543fd88031a3a 0x23d43ff87ad0fe6)) (q (w 0x6a646e88c90b26 0x74c0918bfd14ad 0x264a47ac1d50216 0x117c59e491983a6) (w 0x23244f6cd691327 0x11aa6a0c8dd1662 0x35c44224d7786fa 0x1e8c0c48bac9ae3)))) (q (q (q (w 0x21cc67680d701c2 0x29c65388844975b 0x45c3d48a8b1011 0x19e45bf890d0612) (w 0x2a2e3e988471126 0x245435d8d810f45 0x1fa44398bad1006 0x11062f38440975b)) (q (w 0x1eb43e18c5d0f61 0x237422081170f56 0x33062758cc111aa 0x362e3d18c691005) (w 0x19e26c6c333065a 0x295a69bcd8d1a6e 0x14a4499858101ba 0x36146b94d8d8a36))) (q (q (w 0x1964422810b13c6 0x35cc5988d589ae7 0x356646e8d730fe2 0x232459888dd13da) (w 0x6ec31282da93db 0x35ce19682ef121a 0x1eb43d880d10f15 0x23742208309022e)) (q (w 0x31626c9c8d51662 0x42c54189bd067e 0x365606480f698b3 0xcb46b385bb0cf9) (w 0x14326b3c8450c4a 0x42c0934d978886 0x237e17988de9b33 0x11b26cdc6190c81))))))) (q (q (q (q (q (q (w 0x14c436248c39186 0x23426cec67d0cf2 0xe02468c3951ad2 0x33f400d8d6987c2) (w 0x11ac4d382310c46 0x366a468c39511a2 0xc9267ec6791b3a 0x130423f4337866e)) (q (w 0x24ea62cc10b18b2 0x164c47483091a92 0x7545bb852b07da 0x1fe2474c51b034e) (w 0xcfc5dc493b91ba 0x43c4f7847a9773 0x7ac3f14d4981ae 0x36760f5886c9b37))) (q (q (w 0x208423a8bff1175 0x367e0c0879c9177 0x294a6d0c4b30a11 0x1fbc17bccf305ee) (w 0x368e6c187ab0bda 0x336e6108a5719b5 0x13345ba81a71a91 0x336c52b8a6a9a93)) (q (w 0x27bc23d8a73017e 0x69c6108ced01ae 0x2d9c40a49ef82f6 0x13045ff865911d2) (w 0x27be23a8d4913de 0x17b44f78a531175 0x6043c548bb9b46 0x294e0828d3c93df)))) (q (q (q (w 0x2da42f684cb0516 0x5ec26585071842 0x21e245dc8bb1b46 0xbde3e085ed05ee) (w 0x17b46108a530a0d 0x5ec265882b10de 0xbde45d82f70fc2 0x33cc49d88e910bd)) (q (w 0x364442e87df0f7a 0xe3c6bf42f785ee 0x18843118331065a 0xcc62d38b1311fe) (w 0xbda45dc1770f51 0x36343eb42f78662 0xccc68e878d0fc6 0x1f843d587ef0faa))) (q (q (w 0x16ec1f185930612 0x20dc6bd433184aa 0x24ee2c988e98612 0x34743fe88f50fe1) (w 0x146c29488090f5a 0x1eb44048d1d0ffa 0x164c198893b0ff6 0xcc612a85bb07c6)) (q (w 0x23d619981770f19 0x294e19981770f1d 0xcc619888f51276 0x24ee3ea83331ad5) (w 0x2b7410081e303f5 0x225437481a3051a 0xf4c36e828b1182 0x1e3c12d8a7b0e46))))) (q (q (q (q (w 0x1fec3d68333022e 0x1ce449d88e91006 0x16ec1f185930a0e 0x132c1458b6904aa) (w 0x5dc3cd41e38662 0x294c18488370666 0x78e2c981e311ea 0x21e43f78d391011)) (q (w 0x1fa44e28d9a84ab 0x20de0f58a228663 0x20dc1848d391af5 0x95426586870662) (w 0x232433a86230c96 0x1a9a0f1c30903c6 0x42c0ca812301be 0xbdc19681e284ab))) (q (q (w 0xcc6260897e83c7 0x1e340c087b70fad 0x9b43f181eb122a 0x192c3458687138a) (w 0x19f433c85930c46 0x1fbc3f487e10fb2 0x1ede23a88d5134a 0x2082474cc7919d9)) (q (w 0x1aec3d480d71ac6 0x188c4748809122a 0x19f433c88790b26 0x367249dc7b711aa) (w 0x192c2658873138a 0x23a441b49a58cf2 0x188c33e8593134a 0x19e432584cb0d0e)))) (q (q (q (w 0x11c41298b0c906f 0x245c60548e9936e 0x35c16a817313de 0x2454345833f11d2) (w 0x19e4311864b106e 0x24ec26587b70cfa 0x1e8a0f1c2f703c6 0x7ac6cf85c30302)) (q (w 0x18744d089328f6f 0x11c241bc9890fae 0x117c11d88e9927e 0x179c2fc88e50522) (w 0xe3c37a88370b82 0x141c25684311492 0x11943f287d90a0a 0x16cc2c9825b0f56))) (q (q (w 0x32bc61545e79192 0x16042e082cb01ba 0x1f5c34a82b11266 0x23242c985e70982) (w 0x1ebc3c687d50fc6 0x45c199832d08ca 0x1f643d587e90fde 0x200a2f3c3090a46)) (q (w 0xbdc44d832d1a9e 0x44407286aa8f5f 0x3965da82b11266 0x35c5248a1f1941) (w 0x3965a4893301ca 0x198c38382550fe1 0x308428284ad18d2 0x9565cc8507084e)))))) (q (q (q (q (q (w 0x2f3c22b8b33133d 0x1c1e5cc866314da 0xac416581f31785 0x267c65d83090e0e) (w 0x109c610850504aa 0x1e720f9c32d0a0e 0x9561998ce10c6a 0x7ca383c32d1975)) (q (w 0x78c2f387af099a 0x317412a41f385ee 0x20de47a81f28bcf 0x195c385858b0dcd) (w 0x115c24f87c70c16 0x51428080e507a2 0x1aa40d08933027e 0x2ed434f871b0d56))) (q (q (w 0x44416581a51692 0x342434a40e58562 0x17f42e082630baa 0x132427e875d0bee) (w 0x37407286a90982 0x69408889331692 0xc242f382b10596 0x267a06ec8c90b26)) (q (w 0x1c1a06ec0dd0302 0x22ea06ec0dd02ee 0x7cc0f180dd0666 0x1fba06ec8370f5e) (w 0x37446a40e591aa 0x188c2fa8470827f 0x1e1a0bbc38f0cf2 0x7ce44d8a0f15a2)))) (q (q (q (w 0x7cc48b833f18e1 0x5cc3e9867d0b26 0x202448a88ba83e7 0x39409f817703e6) (w 0x3760f182f701ba 0x3966348c19179d 0x14141458b690cc6 0x132c28387391842)) (q (w 0x7ce5118c16827f 0x4fe196813f03d6 0x238c30781190599 0xc2426587b70d0e) (w 0x2a8a131c32d0666 0x98c52944fd8c96 0xbdc06e813f065a 0x3740bb81e281bb))) (q (q (w 0x4fe362867881bb 0x1eb206ec17b01b9 0x74c6194177952a 0x284a131c5c103c7) (w 0x1fe227ec9c509fa 0xccc3cc832d18d2 0x2354435458b81ba 0x3746c780dd0b16)) (q (w 0x162e2e181e281bb 0x12f22f3c42b1b41 0x1c437d44bd984e 0x195e0388a588beb) (w 0x234a362c0711315 0x224a39cc5c50736 0x9b42e847af8516 0x14429945d18d0e))))) (q (q (q (q (w 0x30723dbc47908f6 0x49c06c806d0e22 0x195c37d847d0246 0x1f1e27b80dc8df7) (w 0x141c28284ad1491 0x22ee1a6868c906f 0x4d4300841b0d01 0x4d62d385710552)) (q (w 0x106e2c185851031 0x12f2340cb310f3d 0x308423d840508ae 0x43c4b085070a0a) (w 0x31a43408007099a 0x36c35546818cc6 0x5ec340481981c6 0x23d662887fe8d03))) (q (q (w 0x11fc20284ad0d4d 0x12b628385051842 0x30fc353c42d1b41 0x1a7c3588075095a) (w 0x12b601180d90d42 0x12b46288b310f1d 0x49c06b83dd11ea 0x1c0f886630246)) (q (w 0x1f1c340817b0216 0x308422b83268d03 0x11fc23d85070a0a 0xf740118bff0f5e) (w 0x198c0858123024e 0xc9e340800708ea 0xc9a340c71f0db9 0x7ac6b2432782f6)))) (q (q (q (w 0x116407186ae8d63 0x2e6423d8123024e 0x10c4082847f073a 0x1f1c0f885070d62) (w 0x2f3a358c3270fe2 0x31a460c88af0736 0x1ebc28385051842 0x1fc435886631732)) (q (w 0x2cc44f846b1864e 0x221469080e48dbb 0x141c2828c210dba 0x1ac443d87fd105e) (w 0x1d3a072c1eb0cc6 0x2a22358c07b00fe 0x8c02584ad08b2 0x49c091847b08fe))) (q (q (w 0x6b469444ad9732 0x133407246dd9316 0x12b608284ac81cb 0x14a247ac5751279) (w 0x9c2974917805e 0x205c256493b804a 0x39433181f10586 0x5ec26683270f8e)) (q (w 0xc9e00a838081cb 0x12b669181bb03d5 0x1f1e4368c5d1025 0x236c2608d351b11) (w 0xbde17b8105127f 0xa7432d8d0709e9 0xcde19b890d11ba 0x204a49fc10b127d)))))))) (q (q (q (q (q (q (q (w 0x33046a049619452 0x267e62187ee9313 0x267a4d0c7e90352 0x1f7c3f489a11312) (w 0x20224cfc2f701ca 0x31b43d441f383e6 0x17ea4d2c9151343 0x13f62e184fd1736)) (q (w 0x6a40f98c431349 0x212406b899f19da 0x269617b80dd175a 0x26940d48c4310f1) (w 0x6a617b80dd175a 0x26961e3805b0779 0xb343098c8b09f9 0x52a4f7c5c305a2))) (q (q (w 0x19540e7816507ce 0x2714495847908f6 0x13040b987af0632 0x17dc212850d0a2e) (w 0x13f414685c3182a 0x262454589ef0e0e 0x19d418485931a6e 0x1154311838f027e)) (q (w 0x6a450180d7167a 0x52e17b899f01ba 0x1ff448a8c6d0f39 0x1f8c42480d719da) (w 0x5960a582f710da 0x24345bf89f10ff9 0x52c0b28b3d0c46 0xcb41c5813e8297)))) (q (q (q (w 0x1dc0a541659ace 0x11042d6407781ca 0x13d20d4c7b119f2 0x33e40a8822f0582) (w 0x148431e84750c76 0xcda0a8c4210296 0x20b464981510fb6 0x11d4154857b11b6)) (q (w 0x35f203bc0770296 0x21aa0a8c0e51662 0x3940a881cf9886 0x31446c28c4682a3) (w 0x5443fc81cf0583 0x204407287bd0216 0x1dc07288650296 0x35c46218a7082a3))) (q (q (w 0x26820e7c9e30832 0x310c6c542f79ab2 0x73c0c482f70586 0x7cc42480d71ab2) (w 0x52c0a88d5902ca 0x8ec509407780ee 0x59606d8d1482a3 0x426084839d08fd)) (q (w 0x27b20e7c45917e5 0x189c47a41f39b26 0x35cc69581bd167a 0x2de203bc14b00ee) (w 0x3440d441bd89d6 0x23543fe830904aa 0x1dc42f88dd1ab2 0x244440a40d181ca))))) (q (q (q (q (w 0x35c65388148353 0x1ff442986bb02e6 0x52c06888850352 0x2212068c07710da) (w 0x35cc0f987fd0352 0x1dc42f80d1026a 0x49a068c14b01ca 0x52e082813582ea)) (q (w 0x24bc3de82c110d5 0x3740f588110216 0x34206ec0e501a2 0x28dc17040e583d6) (w 0x2f9423841a98cf6 0x19f412986230b76 0x7ce19689b7121a 0x374072893f12c1))) (q (q (w 0x211432c8a7084ab 0x35c69389e30832 0xb0649780dd1092 0xb040f980d71385) (w 0x7ce06e80e504aa 0xe0458083af0779 0x2cac59e8d4b01da 0x16d407281c301ba)) (q (w 0x15840cb8535095a 0x7cc28f8d23071e 0x2d443c640d181a2 0x1baa06ec10b1662) (w 0x130423440e58d4a 0x19ec1fd81a883e7 0x2a3423986230c56 0x1a2a0d4c0f30672)))) (q (q (q (w 0x121212ac6550686 0x69c55342c189d2 0x13a44c142f790de 0x161c2c28548866f) (w 0x58c0b381228673 0x51e0e6814682cf 0x35820e6c1450ce5 0xbaa1f3caff080e)) (q (w 0x36c07181471482 0x1940f643fb8562 0x4ca23cc5530aa2 0xc1445c42338466) (w 0x196c22f846d0952 0x12b6288865b0cf2 0xf4c07d81010d55 0x66c0ce862c89fb))) (q (q (w 0x8ce00e82328b5b 0x1eea2dac4e30959 0x1074620463b81a2 0x139c1d284848d77) (w 0x1c1e1a68c9a8dd7 0x20d23d7c07314d1 0x2ae45f6837d0ea2 0x1f6e00d801f002a)) (q (w 0x6a160c6370581 0x214e2da8d77168e 0x641f081130919 0x22e422e88529173) (w 0x186452848538b6a 0x214e5d188529173 0x123248ac01f002a 0x245249fca3112de)))))) (q (q (q (q (q (w 0x172434649158b6a 0xec44054961899e 0x8c091480b8bc6 0x29b44434023824e) (w 0x26261898d0092df 0x49c024804b0a99 0x358c558454d9236 0x1d4c2d2491b81ae)) (q (w 0x10ac52745a58dd2 0x62418f836a8ea7 0xbbc4bc8c54933f 0x270e00287dc936f) (w 0x6742ab49ed8fee 0x1eec31c83ab0332 0x13bc2768c4c8aaf 0x27c606887f693df))) (q (q (w 0x333a01ac56d0069 0x8fc0fd456d8552 0x2802507c1a315ba 0x16b2500c19d0332) (w 0x280250fc65908ba 0x18dc50f4a018756 0x65c2d3853a943f 0x15bc49e4a29833a)) (q (w 0xf8251bc19d032e 0x144427584e513c6 0x29461a588b4949f 0x1f04529c5731279) (w 0x1eb4196817694b3 0x1eb455882e082ef 0x6740cb89ae94d3 0x65c11385370b7a)))) (q (q (q (w 0xc5451549af833a 0x64e195819294d7 0x2f92072c0e50521 0x1cc45344a6d8666) (w 0xc2425a84b11202 0x640cd866d0cd6 0x29a63e287b5032e 0x260a538c3430e69)) (q (w 0x1662500ca010842 0x24ac44a82650ca6 0x146c18c85290d0e 0x26c2358747070a) (w 0x100c22e87b50982 0x7450087610b86 0x121a18cc0190026 0x1f4c1d283190226))) (q (q (w 0x4c0688755143e 0x1d9218cc019003a 0x1d6c18482171266 0x26c06b85bb0cf6) (w 0xc641f0865b121e 0x8b411385ed1746 0x210406887550cc6 0x6400e8013045b)) (q (w 0x152457c85468633 0x12d454c82e09403 0x29ce0cb819b0ce6 0xc643e7859501ae) (w 0x2a2c18482e09517 0x35c0cb819b0f5a 0x2a564d8852e9517 0xb244d8c9b10ead))))) (q (q (q (q (w 0x1f3c2ca8a8b152a 0x2afa545c0d70632 0x1c441e98a958956 0xf8c5c384551146) (w 0x1d8429d85930b7a 0x2d94691838f0f76 0x7411380e301b6 0x6740cb80190026)) (q (w 0x35c3e787c50f6a 0x19cc25a8a988e23 0x6741c7853b0b26 0x66c17083090f9e) (w 0x1c443d688a3832e 0x17b406b8a8b0f82 0x1bec3dd47118632 0x193c04d84271492))) (q (q (w 0x60433585090c1a 0x14ec5588593096a 0x15d43a2838f1146 0x6740cb85ed135e) (w 0xc643e787c50f6a 0x1bee00c801d0026 0x199e30786670599 0x17e4213828714d1)) (q (w 0x199c4d58c850bee 0x1cc43dd8b0b0956 0x164c2de83e30136 0xe3c3b087450a76) (w 0x89c2f68d2311ea 0x1f3c3da819d032e 0x1bec3b287110632 0x1f0400c801d0026)))) (q (q (q (w 0xb841848a728ccf 0x1d6a37dc1970336 0x4c00286fb1236 0x1e543d68019003a) (w 0x199c2ca85230e8a 0x4c18c87cf0e22 0x1b9a37dc019003a 0x146c0d5830d1972)) (q (w 0x1d6c3b088f71266 0x834177856b0eca 0x1d415386b30412 0x1f140cc81970ed2) (w 0x199c38883190f9e 0x7c400c801d0026 0x48a359c0690df6 0x3ec00486b30306))) (q (q (w 0x1c4407d81250e22 0x285c2b587c28e63 0xa9c024804b041a 0x60c03487690d5e) (w 0x4c00e8123024a 0x1ed40cc81970032 0x12ac53a48a383e2 0xff458e85070bee)) (q (w 0x46c35586b30862 0x228c3e287b5008e 0x1f3c2ca86fb0e62 0x46e38886670632) (w 0x46c359c17b0251 0x24ec359411b8e22 0x1c4433385950236 0x19ca08dc3190f9e))))))) (q (q (q (q (q (q (w 0x2ad416d84b50612 0x26ba18cc1970336 0xbc418c46678ae6 0x6740cb8a588633) (w 0x6740cb8a528d67 0xb0c17881768df7 0x199c2ca874682ef 0x4c00e85ed0f9e)) (q (w 0x1e2a388c11b0032 0xac416780e116f6 0x15a40f585568e63 0x35140d3873083d7) (w 0x1d8446f87450d66 0x740bb876503d6 0x1f0a0bbc0190026 0x1eaa0f5cc871712))) (q (q (w 0xc643b281eb11be 0x1f3c33387110e8e 0x4c00e85ed02ee 0x743ad811b0032) (w 0x1f3a08dc0190026 0x5de3b08c8902ee 0xbc43b2875b12be 0x6400988df0e8a)) (q (w 0x15a40bb41eb803a 0xbc43b2875b03d6 0x7400c80130e8a 0x290c3e9417791be) (w 0x15a43b089290eb6 0x237c3a281770c92 0x1d1c00c8013003a 0x1bec00c8013003a)))) (q (q (q (w 0x74009822d02ef 0x26c3e041eb8032 0x1f3c325822d93d2 0x1f4c326822c8633) (w 0x7ac3e783090c6e 0x8b418c85ac845b 0x8b60f5830908ba 0x13043e186351439)) (q (w 0xbac23d87d303a6 0xc66307860d0c9a 0x19b43e085931741 0x1d6c085831913d2) (w 0x6740cb82ef0e8a 0x1f3c11687bb0612 0x6400e801303d6 0x35c636802083d7))) (q (q (w 0x65c0cd81eb05be 0x64009822d0f76 0x360417041eb803a 0x840cb819b03d6) (w 0x7ae00c801d0026 0x7400981750041 0x66c0b643198032 0x1ae43ad416d832e)) (q (w 0x1d54116816d0632 0x6400e801303d6 0x65c0cd819282db 0x277c3e7416d82da) (w 0x21043e9875b01a2 0x4c00e801902ee 0x5dc0c48a4e82ef 0x820bbc11b0f7a))))) (q (q (q (q (w 0x5b43b2817718d2 0x5de00c801d0026 0x24e400c801d0225 0x5dc3aa863709d2) (w 0x1ef400c801d0026 0x2e3c3e9411b8236 0x4c0b687650236 0x4c3ad8019003a)) (q (w 0xefa08dc01d0032 0x35da0b6c485128a 0x5b20bbc11b0702 0x122c07c812700d2) (w 0x7ae2b989508327 0x8b6218828f0bf9 0x240218cc5950f29 0x12bc1878317193e))) (q (q (w 0x139c03145ad896e 0x1ace27180628ccf 0x227a37dc60d08f9 0x2e344a84711925e) (w 0x19b23b2c3bd0e63 0x1e2e3748c53062e 0x27a23dac45315a5 0x19345058c3b0b5a)) (q (w 0x36c34f45ad8b2a 0x4344638a888f83 0x540bb410d800e 0x2c0400f87c59572) (w 0x230c42448a38886 0x246e06b812091eb 0x142249dc631166d 0x10e412449458962)))) (q (q (q (w 0x1e1a124ca1914de 0x1cc4afc3c708a2 0x42c4c249af80d2 0x286625a8b0a93d3) (w 0x1b6446b8c071781 0x341432286491142 0x228246bc19f05e2 0x235c4044a4f980e)) (q (w 0xc5416848d7913e 0x35544424a5381c2 0x227c3f78b891042 0x29a60208d1a94b3) (w 0x23da537c18514fd 0x36c6124a73833e 0x29fe0bd8b2694eb 0x235c52c88df113d))) (q (q (w 0x296607088f691af 0x228444d895710f1 0x2a6667a8ac09517 0x272631c83b11391) (w 0x2082551c7b91109 0x3ac40487a914b2 0x122c1d9874b1212 0x11740cf87d30c72)) (q (w 0x67c551890f0082 0x10604d838510f2 0x298a1d9caa310f1 0x202407987a902ea) (w 0x10407c882114e6 0x226a020c90f01ae 0x10459c4a4f949e 0x296608287ae8083)))))) (q (q (q (q (q (w 0x7941b38d8518a9 0x3152101c2ef0406 0x1ea41b380f3052e 0xbbc0918c6d02e6) (w 0x62465181ce94e7 0x216c42387a91512 0x24c45274aa38082 0x1a455180d9184a)) (q (w 0xd9c0b981270046 0xabc12d829705d6 0x29cc06b82dd18aa 0x3440cf88470406) (w 0x2084020885b0216 0x21e416181f111ae 0x241c3a580430376 0x2682101c1b905de))) (q (q (w 0xabc16e80d701e6 0x80c19f810b05d2 0xbbc410804110b6 0x183c2058b168407) (w 0x12c35582e907a6 0x137426b80df01b2 0x2c6c63681271506 0x211c449833f02ea)) (q (w 0xc2443c810b1142 0x2b741f68a569343 0xf7414c88850766 0x48c09380d900d2) (w 0x216c43c810b033e 0x5cc1b742998082 0xc241778a8b0532 0xa5c19587a91342)))) (q (q (q (w 0x6ec10187d312f2 0x10442d80d11042 0x2b3a101c19f11ae 0x58c23f429988c2) (w 0x58e1ee8053024e 0xc3457e83b3984a 0x99406d80e30626 0x231c17588f712a6)) (q (w 0x7c410188090562 0x22840cf88471126 0x10442d810b01a2 0x51a101c8d71042) (w 0x262406d80e3061a 0xac417588f712a6 0x211c44988091343 0x42c06888a1033e))) (q (q (w 0x50c0e64a4f8fde 0x1ea44d7812712ea 0x42c06888a117ee 0xebc03c83c08287) (w 0x26be07687b2839b 0x2b5c03887590ba5 0x2ff40fd81fd1866 0x42c48c81d30736)) (q (w 0x1d6622881cc8ba7 0x1e1c0a18ce510d5 0x221455085930eb2 0x26bc3a580430ba6) (w 0x211c0e1856f071e 0x17b442d810b033e 0x339441a886a8287 0xebc2b287590f0e))))) (q (q (q (q (w 0x20d620685328eb3 0x12444d7c47b08fa 0x14bc12486110b3e 0x1d641c2838b0a5a) (w 0x224c0088043038e 0x14fc43c87ef033e 0x4444d747598aca 0x184c308859f0922)) (q (w 0xe2c296852f0492 0x14fc0cf8385161a 0xa643a541118aca 0x4e443541bf837e) (w 0x71c019895f19ca 0x15943ac8111037e 0x42c06888a11126 0x216c527814310f2))) (q (q (w 0x7542e941118fde 0x50c43c8111110a 0x293c3f7819f108e 0x25a088c5ed10b6) (w 0xcac0b981591406 0x1b9a09cc7a9012f 0x4e45238145155e 0x35c56b828d03a2)) (q (w 0x49c4ba820103fa 0x42c45088471126 0x293c3f7889b01a2 0x16743394139833e) (w 0x3cc04b4143862e 0x25e52781750f52 0x17ec2cd8c3f0865 0x1d7439985d50bf2)))) (q (q (q (w 0x10340ff871f0e3a 0x99423e81d303ee 0x4340e7845917fa 0x1c4036810b1512) (w 0xe142968878828b 0x1154308846f170e 0x30741c78870837f 0xe6420683bf078a)) (q (w 0x113c0df847b08fa 0x6fc50c886a837f 0x48c06b814501b2 0x1a40368071012e) (w 0x226c51387870272 0x1fbc52782c30222 0x224c410810b0406 0x228431e819f108e))) (q (q (w 0x235c020885b01a2 0x25e271800c8083 0x44617782a90415 0x4e623080ed08d9) (w 0x51611e823b05a1 0x18220dfc5b11999 0x520eac5a90ae2 0x31320fbc751074a)) (q (w 0x7aa0ffc44b087e 0x187430d88e7071e 0x80e4ef87f08403 0x1eb411dc83d1155) (w 0x2e8c6264249900e 0x92459d8a3d09da 0x33aa124c8070c5e 0x15a43fe892918c2))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc57a857d0faa 0x201c59d84c10492 0x10fe58587f88493 0x201c3d6823b0491) (w 0x9262328a3c8477 0x1f543fd8a430ff9 0xbcc67585730ad2 0x8ec40486450c82)) (q (w 0x112e5e988030c66 0x1bdc53286531389 0x1fda227c71b0e3a 0x2024675844b125e) (w 0x3414403423b8476 0x4407b423b8476 0x11960c28ab28897 0x15a640484c11151))) (q (q (w 0x16c627281ff0a2d 0x1db42e9c10b0f5d 0x16c40c585108bab 0x1bac62645b18316) (w 0x3044319845d11ce 0x1ff445a823a8e67 0x1d441a587f08ea3 0x18cc67747338e66)) (q (w 0x1ccc2bb88028ea3 0x200a3acc6330c82 0x1d643fb8577173a 0x19223acc23b0ffa) (w 0x1fc23acc75905e6 0x1f543f881d30d3a 0x17fa3acc7590ffa 0x29643b6475d9aba)))) (q (q (q (w 0x12e433548718316 0xd341a2878b18a6 0x19341e986f90e82 0x235e5a38c4c8e83) (w 0x23bc3fe89f91005 0x20124afc23b1276 0x2f9c3fe49af9252 0x1f54402810b1712)) (q (w 0x13344028ceb05e6 0x175251ec9af0fee 0x1f5467587f70b62 0x28f43fc89af05e6) (w 0xadc0a345b1900a 0x1f5417989028bab 0x197c4738c4c935f 0x74c17582af0c5a))) (q (q (w 0x5042b987fd0a42 0x18bc22e86971712 0x28f608188050b62 0x16c451e8ceb1205) (w 0x20142d889af100a 0xf7e14783de8b63 0x8ea4d7c1f50a59 0x20244028ceb1166)) (q (w 0x257c4024a3d8b62 0x202426985b11012 0x28024afca3d0b62 0x176c351444f889e) (w 0x229a2edc31f065e 0x23046754a3d8996 0x1fe43ac86310c8a 0x16c4404880512be))))) (q (q (q (q (w 0x1fe42b187588c63 0x20142d8880912be 0x158c39988028ac7 0x16c4404895f0ff2) (w 0x137c3184563900a 0x16c440485630fee 0x16c62228b188ac7 0x7e614e811703f1)) (q (w 0x33424484a10c59 0x16a455040cd8192 0x12860c18126853b 0x40c1a584d31179) (w 0x1cce3198b908c63 0x7aa3acc5ab1541 0x7ae5c3838f0c4e 0x1fe2460cacd15f5))) (q (q (w 0x8ec40289f10b6a 0x18dc124495f8cc6 0x290e31b8cde8493 0x2f42527cba313dd) (w 0x13a456c4a5989a6 0x20145d189f094e7 0x252a545c6630476 0x299c3f84aa18c6e)) (q (w 0xaaa559c4c11547 0x235a155c4510af6 0x27c43fc895f1516 0x235e331823b100a) (w 0x29f413f87ad15d1 0x202432c89f11542 0x293c331823b100a 0x8ec40289f11012)))) (q (q (q (w 0x134c551895f8cc6 0x1fc246bc8d712be 0x1744345495f8c62 0x19ac65289e68ba3) (w 0x193445388cb05f2 0x126c0618bb69197 0x293e31b854a8937 0x18dc52780d30de1)) (q (w 0x121c31b85688de3 0xeb446b88070916 0x1f522b4c45d0fe2 0x1fe4511891312f6) (w 0x1ff41a5895f067a 0x201c31b86391012 0x15c3f883ad11ae 0x2acc03145698ad2))) (q (q (w 0x27ba3eac45d0ad2 0x18c3ea880911ce 0x158a2b4c45d0ad2 0x3c469645638c7a) (w 0x1cb4064837e81e3 0x14ba396c733172a 0x604465452f8482 0x1cee269873a8e67)) (q (w 0x3c2399c7330a09 0x1cca078c78f0ad2 0x5c2254569896a 0x11ac01f84a88897) (w 0x1e3e46b8806807f 0x5d409181030fe1 0x243c078890f01ae 0x1f5632f85e881e3)))))) (q (q (q (q (q (w 0x1a4c574827f1295 0x1cb4487427f8cb2 0x48a396c45d1696 0x38c3e047fd9a76) (w 0xf9e20283e68f83 0x92e181824b04e9 0x262c071802511ed 0xc0e070879684eb)) (q (w 0x9b464148cb8fee 0x305445385d111d6 0xe1a46bc64d09aa 0x4043504027804e) (w 0x61c5f4491381f6 0x257e1588770830f 0x12ee25f83cb0975 0x1f2225fc0d11085))) (q (q (w 0xdf24f7c11b146e 0x1d3a4cac539132a 0x26540e1874f82ee 0x288e08d87c8932b) (w 0x325a3acc38f0eb1 0x201a340c3a30d02 0x28de3fd880311da 0xbac23e840d0d01)) (q (w 0x11f6309861105d2 0x1a8237ec0e10df9 0x25ca53ec65719fe 0x1eaa4b9c6210cc2) (w 0x23144bd87ad1706 0x46c3e48199032e 0x1f443e187ad8206 0x1f4608d87c9033a)))) (q (q (q (w 0x175c2ad83991505 0x6643d687c30c6a 0x1eb608d87c9033a 0x2a2e08d8d570f91) (w 0xcfc3e887ad0f75 0x14da3d6c8ab0f62 0x6740cb85a70ade 0x234a08dc11b0f92)) (q (w 0x4320cbca1705fa 0x329c176802300a6 0x279a086c10b1506 0x7b20cec8a704da) (w 0x1554211805f04f2 0x7b65038a2280bf 0x1da13cca291445 0x15b451140778a7e))) (q (q (w 0x14de27284ac85fb 0x16c22b6c4630d65 0x160c2d245a78ade 0x16c602986808b4b) (w 0x1f6a340c5850f11 0x36c68946b387c2 0xce01980828f13 0x17fa14ec38d0539)) (q (w 0x168c57545ff925a 0x2b5412189528f63 0x12e450547c98626 0xf4c3268c530f16) (w 0x9fa25cc6e50e7e 0xbe4174473f89d2 0x13a403142fb85f6 0x20d423d478b8c6e))))) (q (q (q (q (w 0x2dfa3e8c10b119a 0x10645f687db8cb6 0x12b421b8bec906b 0x2fd449188350a16) (w 0x1036206877e895b 0x1026204840713cd 0x30c1758a57135d 0x42c3e886150c22)) (q (w 0xa9c66c477f80da 0x10c40be8b268fa3 0x20d65da8a8882fb 0x49c1ec80230246) (w 0xf6625a84cd02f6 0x1fb203bc0770f4d 0x2834166492d81a2 0x1aaa4d7c2b105d2))) (q (q (w 0x1fb2503c3d30b02 0x18846244a0d91be 0x258c4034a2985da 0x2a8650681d315de) (w 0x258c11dcae70475 0x2832551ca0d03a6 0x22845508859129e 0x28360818aa30c5e)) (q (w 0x207c5068b891105 0x2a861c28b76941b 0xadc06189db14f1 0x279436786a50d36) (w 0x1ee4576802b0486 0x316445040c38a36 0x2a0c4de847f0d0a 0x216408583990d37)))) (q (q (q (w 0x1a6e085869a8d4b 0xd04367c5990bed 0xcfc42186950b82 0x170c1a186ce93b7) (w 0x276e42189db1142 0xbb415b85450d9d 0x124442189db05d2 0x1b3e28d88991972)) (q (w 0x1394597834b1141 0x113436789db8982 0x21dc0858425179a 0x143a367c69b0736) (w 0x42c22f89db1b0e 0x7c406149db8d9e 0xefc1e283850afe 0x48c0938b4f00d2))) (q (q (w 0x6243d34aa38a7e 0x32e428781731546 0x210c44788db1132 0x160443b851b0216) (w 0x25d2287c6cf141a 0x165c65980250056 0x2a8e28d852d0a52 0xefc0348d3b12e9)) (q (w 0x1a6c4478aa3070a 0x11ec22b8bb50d9e 0x21dc28784c10216 0x17fc2108bca8d37) (w 0x22642bd83bd0716 0x130463087ed0d36 0x143e36789db0a1e 0x2f0c17684c10e29))))))) (q (q (q (q (q (q (w 0x17fe0e98c330b82 0x162c450869b8216 0x15d42b787ed1132 0xe3c4c98bcd077a) (w 0x216408586a50a1e 0xc743c9820a8a1f 0x1e122c5c2ef0376 0x1a404081270306)) (q (w 0x1b3e2a288e28d4b 0x140c2058b8710ed 0x35c3578cb3085a 0x5ec09181270046) (w 0x11ec23f845508ae 0x210c44784cd176a 0x162a205c5810216 0x132c5f3442d8ae2))) (q (q (w 0x242459145038216 0x27322c5c38f0f9e 0x18e41d5851f1532 0x17c0e581f28e2b) (w 0x17e67884390bb2 0x42c02f89931795 0x207c38a8859053a 0x71401e8b8680bf)) (q (w 0xa745e5845f0b16 0xe9c1d78d230eb2 0x2fe4444405f80be 0xf450141f3970e) (w 0x94c0f984610e92 0xebc691838f0a6a 0x14d20f9c51f0f9e 0x1d9214ec38d191e)))) (q (q (q (w 0x147c02f81f3071e 0x1aac61f883680bf 0x22f20f9ca890d42 0xd2c4ac43a78696) (w 0x48c2fa81288b17 0x17d652489448bb3 0x17cc26484c307a6 0x1c56274850c8be7)) (q (w 0x1d662d08c7d15a9 0x2fc42ec8717004d 0x30223b2ccff14ae 0xf942fe4889870a) (w 0x251603f83c6917b 0x276e08284df1805 0x32ca54cc4b51699 0xfa43354aa38046))) (q (q (w 0x2a8a280c4b10a02 0x5ec4578105039e 0x41423f4ab3899a 0x42c1ec843e956b) (w 0x27c440387f10fe6 0x1fe42b1880508ea 0x10fc07887f6887f 0xaa42b38aea887f)) (q (w 0x13a459787f68ff3 0x2afe21f87f10982 0x82c109805903dd 0x1661508571036e) (w 0x10fa0dbc43d087d 0x1dfc53b41ef91b6 0xf8c36b8cb3192e 0x313434f81cb08ae))))) (q (q (q (q (w 0x2ed4234847f08f6 0x7bc26084e5157e 0x48c093802307ba 0x6dc21f87f30ffe) (w 0x202407887f70216 0x20b20dbc7f10bda 0x10fc0db81ef82e6 0x27c44ef8806836f)) (q (w 0x6dc3f880f10fee 0x7520dbc563100a 0x20e421f41d58892 0x7fc2728510887b) (w 0x11ea0ffc43f0316 0x1654576861108fa 0x280c1c287fb146e 0x329c1ee80d708e6))) (q (q (w 0x1db40bc87af024e 0x200c3fb810b03fe 0x20144f88807036e 0x30920dbc7f10ac6) (w 0x2ed41a383dd1966 0x8c234847f1832 0x43c1f18abf024e 0x5cc43884c1087a)) (q (w 0x1fcc3ff85170a1a 0x10fc3f881b70fee 0xf6c3ea41b79012 0x6de07881b683ff) (w 0x17dc2fd823f01c9 0x42c4468bc287b7 0x6dc101878e887b 0x7da078c0f10fee)))) (q (q (q (w 0xfe404c41b787c2 0x9f404cc0b50172 0x2e64bc83290496 0x266112829b0131) (w 0xcb40fc89d51509 0xcfc4ac41f98552 0x92e1a083b68407 0x175c28f855d08f1)) (q (w 0x26041ab429b8c6a 0x3c21abc283055a 0x25ec42743b792f2 0xa6e40787dd0536) (w 0xccc1fcc3031265 0x23fc21fc80f0612 0xe145e38b7e88f3 0xc0c5bd85930fea))) (q (q (w 0x11e44268c3501ae 0x11e640782b10fba 0x11f622685650f61 0x3c218ec31d01e1) (w 0x158e21f855d865a 0x24ca3b6c3eb12e1 0x25e418f80f11196 0xa5218fc3090f76)) (q (w 0xbfa3bfc4e509d6 0x1f3c4bc89b7120e 0x5fc3c2478f85de 0x247c0348081024e) (w 0x25e436347b18ad6 0x67c10482970f26 0x143c434840b0d4a 0x1f3c0f884750216)))))) (q (q (q (q (q (w 0x220c40f82ef01a2 0x1334434440b81a2 0x1b1e06889ea8d4b 0x79e0f481e70f1d) (w 0x26dc0798d810f4d 0x2b923c7c0d10f9e 0x8c0b983670f62 0x2ed419f8053184a)) (q (w 0x210c58d847f1786 0x42c29f82ef03e2 0x1a642b589728f63 0x1b1c31a83530bca) (w 0x96c14b87b10982 0x207c3c78225045e 0x79e06887cf03ce 0x11d45e1850f0d49))) (q (q (w 0x102c06881cb1106 0x79e068881f03ce 0x31aa112c0ed05fd 0x3cc3d3822f8206) (w 0xe405c42ff81ae 0x49c3c28069016a 0x85c19587cf0f5e 0x2b940ba810306b2)) (q (w 0x207c3f682dd05be 0x8ba01cc81f05fe 0xabc10140b581ae 0x1d2201cc81f0072) (w 0x2e631582bf119e 0x14b429583ed0ec9 0x42c266847a842f 0x17e2b0805e845f)))) (q (q (q (w 0x8be5e18477045d 0x2e611280b9167d 0x8962b686670035 0x2a3c3d380b508d9) (w 0x246205ac45d103e 0x21a4117c1d3045e 0xbac0fa821685ff 0x2c845eb82af0c22)) (q (w 0x48c03880d701b2 0x220c02f8877024e 0x210c434818105fe 0x26fa02fc10b0fda) (w 0x1f3c03987850316 0x17c01c87ed0296 0x2e400880b510b2 0x289c3c24011903e))) (q (q (w 0xd9c5428a3f1132 0x25b43c2405f8f9e 0x67c02f8173030a 0x3cc16e82e3057a) (w 0x42c0088ae50f4e 0x1fb401c80b510b2 0x3145444011903e 0xb60168bdc8073)) (q (w 0x1202fc92f10b1 0x48c06b847516ca 0x18d432f8692816b 0x3162778a808173) (w 0x175217fc347197d 0x1e843db43678572 0x7e41b8440b8996 0x15144b241f9865a))))) (q (q (q (q (w 0x21544a787e888ef 0x21fc44d8aef11be 0x2efc40d893b1252 0x21fa287c0f105e2) (w 0x13b40ff456d9712 0x1fa46aa881a8bab 0x1a960398ac28ccf 0x15b646f86670ad9)) (q (w 0x226a333caa108dd 0x15b428746c7925e 0x221462e87ee8adb 0xd23b2c82110b6) (w 0xe3c5c3893d007a 0x2e243e340358aee 0x35b430d861d006a 0x35c333403d8586))) (q (q (w 0x199e26588bf186a 0x60c3b786c919d1 0x1c56e82170b26 0x199c07f81a70a36) (w 0x1d9401e861d18ba 0x15dc5c48af51ada 0x3fe287856d11be 0x1d9407f8b8f1845)) (q (w 0x237c5c48af51ada 0x360c287856d0aee 0x15dc5c48af50eca 0x3fe287856d11be) (w 0x252414189051a7d 0x203c42781d3149a 0xd407f884d0fba 0x2e246b6861b0c3a)))) (q (q (q (w 0x143c2b688df0586 0x30dc5f786a481ff 0x34fc0fe8583047e 0x74c0d38c87149a) (w 0x15dc34b80fe83fb 0xd842ed40ff8ada 0x8fe0bd8a96842f 0x2e243208633109d)) (q (w 0x186c30e80348507 0x3fc4168810806b 0x5e408f43618ada 0x42c62d87de8bb7) (w 0x1a945c4885e8d4b 0x20b4352cbd31096 0x15b407f88df06c2 0x321c6b740ff8a1e))) (q (q (w 0x2b7440a43618562 0x21321b0c1a706c2 0x2f4c5c48361007a 0xd866b6861916fe) (w 0x20943eb8d4d0f19 0x19dc5bf859306c2 0x23bc6b683630c32 0x190a1b0c57702e6)) (q (w 0x46c1278cf706c6 0x35b208dc2c306c2 0x1e4201ac2c3006a 0x93e0d3818914a6) (w 0xf449786671029 0xf66b6861d1712 0x360a1b0c6a51021 0x7f43ce403d807a)))))))) (q (q (q (q (q (q (q (w 0x143e3cd878d0f22 0xa0a01ec1050079 0x203c3ee884d03fa 0x143c0c48361007a) (w 0x2e2457a8765062a 0x207a01ec5770d2e 0x1fb443b888303fa 0x4145f1886c8507)) (q (w 0x2e241588d3f109a 0xf601e85770d2e 0x93c1b081050ccd 0xf44098815101e) (w 0x35b457a87650c3a 0xf62bb86971712 0xf43eb89110fb9 0x2bd434b87650506))) (q (q (w 0x3fc08d80351712 0x3c201ac8df0aee 0x15b401ac035177e 0x2e8c5a38ab8807b) (w 0x2e3c44d40ff8b6a 0x76412f82708237 0x93e1a4826b0b9e 0x2ae212fc2751481)) (q (w 0x9ae2da8a310a7a 0x2192138c93f14e5 0x215408182711a62 0x34442a8a6101a2) (w 0x17546cb81f684e3 0x288c43284e90582 0x64a141c45d0c6e 0x24743a783ad02f6)))) (q (q (q (w 0x11745af86370716 0x13b4233890a8327 0x2ae4160cb050cbe 0x26643d18b5f0326) (w 0x288c22e81410506 0xa0e13882b11132 0x145c28884430379 0x266c3d1818906c3)) (q (w 0x1404559450f90ca 0x42c23d860d08ae 0xa0c42a850f099a 0x21fc08d82711132) (w 0x9c601e8897110e 0xa0e61284cd1a65 0x99460d80db01c6 0x231c158810b05d6))) (q (q (w 0x69c69188728a1f 0x42c28789a1033e 0x226429f883b110e 0x14f60d389a08a1f) (w 0x260c0c984ed1571 0x1fa42b585550bc6 0xbac0e588630a7a 0x1e8c29f883b110e)) (q (w 0xeac44c82b11332 0x64e2878855189e 0x2984287c1031a61 0xb0c0c9818f10aa) (w 0x1cfc42a419384e2 0x18d41618a23031e 0x190e0c485108adb 0x199e321899b0f45))))) (q (q (q (q (w 0xe2c2398d850a2d 0x42c33381bd0886 0x15b444c833710aa 0x46c138819310ca) (w 0x19a46bc84728237 0xbac1328cd28327 0x2d72138c2b1118a 0x4e43a7456d81ea)) (q (w 0x15b608d80f10ada 0x30a135c32d04d5 0xe1463281d903a6 0x35c5b289b510e6) (w 0x21fc081883b110e 0xdc04483f2865b 0x1aa425b876d0b3e 0x21cc3ac86e713b2))) (q (q (w 0x1fa403484d91932 0x1a240ec8541056e 0xba44bd811f1152 0x221c511869d14f2) (w 0xd2c0ba81031076 0x3c443f832d0c9a 0x18e411240898086 0x1e2c44d808911ce)) (q (w 0x226454787a308ba 0x1b1a135c0f104d6 0x15b4135885506c2 0xe2c3fe426b8236) (w 0x6f45a28ab8865b 0x2154497889b065a 0x40c0b9845d08be 0xd861d483bc837b)))) (q (q (q (w 0x35c3c58c6d10a9 0x1e8c09c846d0e9e 0x11b22a0c8cf0312 0x18e4044456d837a) (w 0x15b4076874f044a 0x24bc42a80ff1132 0x233c47385411136 0x6243d180f1037a)) (q (w 0x32aa044c11b04d6 0xf6458540ff81b2 0x226408d883b0216 0x224432885501a2) (w 0x2d920dec03d112e 0x5ec081812301ae 0x22443281bd04d7 0x226c5118c4687b3))) (q (q (w 0xf6400287e90c62 0x224432811b01e2 0x1aba1ecc1bd08ea 0x37c06c851b0a9a) (w 0x15ac093812310fe 0x2b2a2a0c1f11076 0x1dc4284860f006e 0x12d428284d1098e)) (q (w 0x8443b981cb1132 0x18c444d85410fa2 0x1e8c64c810310e6 0x288c05281850102) (w 0xf640b9808910ca 0xde08d80f105de 0x8dc3d6895d060d 0x79407989b6814b)))))) (q (q (q (q (q (w 0x3a4358874f0422 0x288c0c6832b114a 0x3c41ec808905de 0x5b2183c0370236) (w 0x96c31580c3070a 0x18dc1d6832305ba 0x1ac44d874f01ae 0xcac452812301d2)) (q (w 0x63408181270c62 0x5cc432883b110e 0x1e0407882ef03e2 0x3a40348a9681d3) (w 0x15d42b5887310fe 0x22408d8037060e 0xde1ec8173037a 0x26dc44d814d0149))) (q (q (w 0xa9c15e818d0c62 0xd9414b8793053e 0x46c0788a23006e 0xde1ec808910ca) (w 0x5cc3f481030169 0x21940de83d9006e 0xde08d80f10112 0x266418a84b51281)) (q (w 0x12c5598c1c8113 0x22bc2838c21080a 0x8c09384cd1686 0xdc40d40a582f6) (w 0x2d615a8c4a806f 0x108a074c57f078d 0x236a08dc3a509ce 0x15942ab414d89c6)))) (q (q (q (w 0x21640f3801082db 0x6f6228818c8023 0x213a0f3cc210979 0xfb4633430781a2) (w 0xd96068884c8647 0x1dd43cb80730df9 0x1ee41f6802687b3 0x139405c402795ba)) (q (w 0x1e5406b81928173 0x24020c9c1a71466 0x64c51543ed935a 0x183c33644058b2a) (w 0x1aac2f94423859a 0x139e2ec85f2898f 0xf2002c00501e1 0x103c34045418bda))) (q (q (w 0x15b606b8b748aaf 0x1f603e80790e95 0x3002142c4c30509 0x16544bb4639862a) (w 0x15541fa83c48ccf 0xd9c17643f58786 0x2dba1b3c00705d2 0x30344df46778bc6)) (q (w 0x16544d846a59382 0x1b1e4fb8a108d63 0x110c21b8b01064d 0xebc4fb83c2864f) (w 0x1bf600a8d688d93 0xfd602b806107e9 0x3c208fc10b023d 0x29a45d8473f85e2))))) (q (q (q (q (w 0x1f123b2c8cf01ea 0x270c42547738036 0x1dce00f87728f03 0x1a823c7c95710b9) (w 0x3cc078479594f2 0x1bf600d86fc81e7 0xdf23d8c5c918a5 0x11ac5a584a90196)) (q (w 0x1ede0e58a5c8197 0x1f161898c9d0cd9 0x20821fdc3fb0dc5 0x118419347c793f2) (w 0xe3c4c98b3d078e 0x204c4ad8aec8f9f 0x12c422747d1902a 0x193428d8b07164a))) (q (q (w 0x138c472444f8b86 0x1fc631b81fe8fab 0x3c23f9c32b01e1 0x31cc62047f7971e) (w 0xbc407b844b0ff7 0x33c27a81890c8a 0x23cc30e862308ba 0x110c4738d9713c6)) (q (w 0x24aa3fecb8911ca 0x13ac3f787ff8696 0x1fa45c487e30982 0x10dc28687d70a82) (w 0x20161eb8d189007 0x2e2431784e503fd 0x201420b87ec83ff 0x352c4c983850fc2)))) (q (q (q (w 0x2e243f188030ffa 0xb6a3fec5410fd2 0x1f8216dc1c10652 0x19ac2ca88038ae6) (w 0x19ae31786410fd2 0x32e43748a490a11 0x19ac305864f100f 0x1f943ec8313061a)) (q (w 0x15043f487fd0fbe 0x1f5c49482f101e2 0x201a335cb890fc6 0x182c3278651174a) (w 0x2e243f187e50fb2 0x15043f487fd0fbe 0xbc407887d70562 0x1946335866f1252))) (q (q (w 0x1f740858cb5140d 0xac06b80db121e 0x1f943ec82cb059a 0x19ae1588b890fc6) (w 0x2404403c4270bed 0xc4c1868c85196e 0x1f943ec866b0cd2 0x12c42558b890fc6)) (q (w 0x1f8c28d88028cd7 0x1f7c328866b1712 0x19042a087e90ffa 0xbc407887d70c5e) (w 0x1ff43ef817b1252 0x2e2457187e285e3 0x1ff43ef85410fd2 0x2a7a178c2f10fde))))))) (q (q (q (w 0x5043f786518b86 0x11745d1880511ca 0x15043f48b890fc6 0x1fb43eb87fd0fbe) (w 0xe5459c466b85e2 0x2e243d585d50492 0x18cc17887ed0a82 0x19443f1466b8cd6)) (q (w 0x19ac3f787d71712 0x15043fe87df0fd2 0x352c1c788048cd7 0x4fc19983549007) (w 0x150440188e50716 0x2bdc07887fd0fbe 0xbc43f6866b0fba 0x211432589c486ab))) (q (q (w 0x2e243f184cb19de 0x2112401c7ed0fd2 0x186430e8809967a 0x1f7c2a087ed1006) (w 0xbc433587dd0ffa 0x1fba1aac35507aa 0x19ac3ee835501ba 0x1fb457b87d701e2)) (w 0x3763fe87df05e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026874047126208553),(3,67),(6,1108007568822427798),(7,1805979735667294212),(8,9298122884637088776313),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,2147663877),(19,1459222910895161353),(20,127556637491281),(22,32039854985043497856811029),(25,756695456772333702),(26,16712081520),(27,1966192),(28,163423802734129352690551111686),(29,9408947493957323702462),(30,2039920),(31,619037123106298518987569537158),(32,17047003262),(44,72846267165480795585749161),(47,1135024762365378615),(49,1108007568553951367),(59,5755942663878540451868),(62,1143994579432841342),(68,68725986730013),(70,846764701413154949),(75,1108009218089869462),(76,472945991415284149890908749956),(77,1876183),(79,17047216301),(80,114362968227976),(82,4612163453320041775122),(90,549493036447866899),(91,9408956502805039865976),(92,1148544913673773246),(96,68726255132717),(97,144296839433615389063801394304991000436742),(98,9408956492909435781240),(101,75566055066686828447965318),(102,74357276821027540949966995),(104,16979533911),(105,9408979023553701060770),(106,139105000063149),(110,16711483432),(114,32038674262801896899411984),(115,70126147096801536703266948),(116,614090803521254703084246204552),(120,1474612),(121,10537312308),(127,17614238573116593933007789571059007492),(132,56631157776391),(134,391847256132943900),(136,8892375578158698905764),(138,1753239),(139,139100905914530),(141,8781663607213365256334),(143,391843406298644488),(152,8560253110688288637014),(154,1946337288),(155,129757943210148),(156,1482899),(157,122608030015634),(159,16980148412),(160,140202162667727),(161,563012082002665501),(162,29140346839060),(163,2150098843603716459575852614696964),(165,5838708744),(166,132506252435671),(168,4685981960860659458085),(169,8043501078399339872396),(177,3210017225841173512199),(178,47832312840211),(179,6375858196),(182,132506654629974),(187,80273342496881),(190,62128917241873),(195,15100780689),(199,1139537711398051893),(200,2150098844208105591415719610859524),(201,4612172462716575195177),(202,30239321489415),(203,110621361578704934185582662),(206,69827377741871),(212,1139542662422372509),(215,10773132750418941878276),(216,10773348923201055662084),(217,20771398479259925572409339057071931438),(219,981902930092851399),(222,1085490669525672092),(223,1085495067303870637),(226,810742502202318980),(227,1026915284316102788),(228,586853704731351957705168593062),(230,8560329696077518348423),(231,6308945939),(234,8892362091551488606377),(238,262460819745340580137078677510),(239,10847144912193109426215),(240,10847144907794660253702),(241,495452587550908438),(243,20605184110272963916698429520840228892),(245,9298280541413594202260),(246,127558852305022),(247,16175079457),(249,1260136399559208892119734373530681077569470468),(251,981902929958592674),(252,9335137969974447194272),(254,38387527307363277884268585),(255,1148554810285105371),(256,1135044011872878821),(257,12818243634),(258,9261337508720391168169),(259,563017031214809165),(267,5111763977345377460462385953521821),(269,1026940575633997924),(273,37480611392548597035008028),(274,9076811512392852275335),(277,62129789706317),(278,508966138030661649),(279,463924093772029993),(280,15369216133),(281,10940022939),(282,262474118076930293647676858374),(283,102266259734690),(285,136905707454516),(287,6510010376),(292,9408979014206107541666),(293,144296838723718670210980275740364159229956),(295,572013781216280623),(298,69825297080375),(302,62127776063527),(303,14647012062340917231639),(304,55528558764037),(305,1076416939481702422),(309,125908510580791),(312,17614360195764928077464281604348329988),(313,126455716831366),(314,30240126795781),(316,139103590449315),(319,1148557009710989474),(321,138851324357924845425471696868562692096004),(322,53332421566486),(325,8523702366),(330,981902380337037398),(332,13154820243),(333,631422266265748373354347937854),(334,8560320698774472671368),(341,132507124441233),(349,122604070346814),(352,9408825884118638370948),(355,3726683693039764267029),(361,8560329651539981877303),(362,5838733332),(365,1031425481885761709),(371,130857387729111),(379,125351506649129),(381,33539064520726),(382,127555698237603),(383,2068969206700267034382850647465988),(385,963856087936049173),(387,1139537163924217958),(396,4612194980714175078420),(398,125906632122420),(399,963874235783757879),(400,1135011022027219100),(401,490930296091484166),(402,1139510223205400738),(403,8302016733900568805522),(406,13757579286),(408,122602056810525),(410,828761849185280148),(411,140203236532439),(412,7181492262),(413,55529833930793),(414,69827377872958),(427,72845676635438720129359913),(429,2150158270771006118243477641109550),(432,1044949476652384391),(434,1139536064412590180),(435,32038821863774984626946052),(441,80273342496835),(445,216060880781411),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(451,178125984538628),(452,178127595151364),(457,1044961022799421573),(458,125908712800453),(459,508967236468842544),(463,1468229559387799623),(464,1468220762757849094),(465,1468229558850871302),(467,69825297047574),(473,138849662396992084963562174950457332613124),(474,1035945575865442438),(475,103915527094324),(489,15053020595190753755202),(492,7895909104260166885417),(493,279807698249605407915045617680),(494,47832446869511),(495,62125158744081),(496,119860593524899),(499,56630687965263),(502,172883715414947216320500868356935667630124),(506,8560329701575210754183),(508,7895909072372584865845),(509,2150098843603716500110998375833621),(510,563003284902903825),(514,563012082606710825),(516,69827377635407),(517,2576175536713881281387383289954380),(518,69827377619015),(522,38387453479846891496267846),(523,563012082741321796),(524,15101190304),(525,16107003984),(529,563009331076177940),(534,8892362067359816794274),(542,572018181410316326),(543,1139528366153187381),(544,140202833731759),(549,98966516703367),(551,2576175538829649066693219771400258),(557,108312969494662),(562,1085470876638617745),(563,1126021967331434643),(564,423386197419933718),(571,38387490413872933589409831),(572,9335137986466248572981),(574,1148550411634614434),(579,122060220711062),(582,123709488226454),(585,68726725271643),(587,441403896880578610),(589,262472003489930288054682533909),(592,53327790481416),(594,14698111124),(595,138003609215111),(598,1139537164662710374),(604,172884213875445636268416117091897860112430),(605,1567320846489067548),(606,307041169708493860410606764060),(607,68177841807427),(611,20771479608897131142536888386639151108),(627,2535581006945450578922960612229140),(632,17614360195764928077464284904494039061),(638,32039854985043497655132164),(640,563017030140936269),(641,4685936918815998140457),(647,6510010388),(654,1000293939306824141793743487026),(656,15436906723),(663,486444289657118765),(665,32040297760945562395926534),(667,140204712927451),(670,309517050082104427102773518358),(672,2040049),(677,9408947495606255190178),(678,463926293533294599),(682,1071984270166769830),(683,33854018585800178959499308),(684,1148550411634450594),(686,16980090932),(687,1031448572636012581),(689,139102583758934),(692,38388006936217796808704029),(694,671091873506828329),(704,56630687752199),(709,8523276338),(710,108864805601361),(711,47831507435527),(712,38387158331941710465400836),(716,279807395833728110513388732462),(721,1148550411634221218),(722,37480722248663321169739820),(723,132506520756400),(726,38388006967747942472499229),(728,3763487110844574400551),(730,139103322202327),(731,1135039063399366860),(732,1135039063399366828),(733,1080994217999302828),(734,1135039063399170220),(735,1135037413527748780),(744,110621398517234025747955790),(745,47832447131665),(746,9408947495057036632279),(748,15089828501748629897236),(749,12095970222088),(755,508960089374457885),(756,77078245480486929828659406),(757,1144046262788145326),(759,936862535100989575),(760,136351858360373),(761,1010196855158174857030407831584),(762,8275532637455768428794750962253856),(767,9408303396185937616918),(792,8523620407),(796,563009333559205917),(797,139102583545977),(799,262463237744594295481530769412),(801,15101313181),(808,572019281996030007),(811,22542136090629),(818,16980517069),(819,563012082607030340),(827,1148544913673674942),(832,33854018585804027250196524),(842,140203706269886),(843,16712007895),(845,1148474535667228713),(846,8523276326),(847,1769950938648330244),(848,1787965337157812228),(849,76171219038349435975631020),(850,9408668239439982755985),(851,436891497200328721),(852,1823994134176776196),(853,1842008532686258180),(854,69827176415287),(855,19948751844240868136501252),(856,666601471911698492),(857,68010121102126211715170406),(858,3350793),(860,3691249684),(861,122609506836613),(863,7181320242),(864,138554573168781),(865,15089787958355189424134),(866,29139809861637),(867,9076843046387410665607),(868,9076843046387410567303),(870,3318043),(871,38387195225429858958237718),(872,3252517),(874,3350821),(876,136905774579814),(877,3285287),(878,454917441991213061),(879,1769972931565568044),(880,262462330902642123870004674578),(881,1783483730447679532),(882,14352044320389790793794),(883,1819512527466643500),(884,1842030525603495980),(885,1108009217821393103),(887,1144011620587798544),(888,9408979020803647135906),(890,3350833),(891,14499618272979467206722),(892,14794766178158820032578),(893,67625804152854),(894,981900731069595794),(895,1085495068646228164),(897,508963389318750249),(899,69827176570927),(901,463904850171043881),(903,1148557009375109289),(904,1144050652847726647),(905,15301697604),(906,140202833797328),(908,2679109),(910,3252551),(911,3318087),(913,14942340130748496445506),(914,1801489334743490578),(915,14610298737421724516418),(916,1837518131762454546),(917,224307217989731),(918,136904097587362),(920,76171182117838041390915780),(921,38388006936217796809031732),(922,69826370846779),(924,508963389520404559),(925,8523620444),(926,80273342496875),(927,16711622708),(928,21104030014092484896046889293444563007),(930,756685010740740136),(931,1026900988382969956),(932,1134987379439861884),(933,1143994578694602878),(934,1148550411634589886),(935,131951194325124),(936,16711983319),(937,508967237811183693),(938,963850593599782998),(939,563009333827764284),(940,572025878931587117),(941,80273342496822),(942,41875570502412424723940900721327005737),(944,1035908187637710950),(945,1008886589873487968),(946,12349513861),(948,657604719426961424),(950,68727664648261),(952,3691397158),(953,131956026753228),(959,9408852910117939150934),(960,8412724221587978780758),(964,3557064723),(965,1148541614467727495),(967,68917036422390967108599844),(969,102266461036706),(970,14647012066189341933572),(976,572025877991931983),(982,17114325164),(983,2751643665),(984,2576175538829833561149505236582446),(985,15369142419),(986,16175079569),(987,9408924972660920205351),(988,56631627382820),(991,69827176046639),(992,1769950940997263366),(994,563017027187785773),(995,9371509001527193485366),(996,572025875844210733),(998,22541464928263),(999,1044961022732157064),(1000,8855473108647594721334),(1002,68010305569566948811145256),(1005,16980336797),(1011,39035414544391),(1016,9408920467961177399511),(1017,12684861492),(1018,486444289657053225),(1019,12080635959),(1020,1148550411634475177),(1021,631424986976103884363071012997),(1023,572019281996005431),(1024,68726724984891),(1026,139104328909019),(1027,508967238280945743),(1028,1139548160786055372),(1029,9408884439714182652111),(1030,454900949786730537),(1036,1842008535035191302),(1044,2150098844208105591415721020260358),(1046,16175079584),(1048,1117012568181407864),(1050,1906761924259398075710938697220100),(1051,1010193228122421062063626649629),(1054,17114833069),(1056,1116972980930379896),(1058,1139548160786202828),(1060,139104328908948),(1065,1139534415212462212),(1086,1148550411634393254),(1092,887277853652852772),(1096,62129655373895),(1098,8523595835),(1105,1080987620258488526),(1107,69827377741886),(1108,69827377741879),(1109,140200551743650),(1110,69825095983126),(1111,6510272582),(1112,1148536116574019782),(1113,69827377766455),(1114,572025879736934462),(1115,140203706269907),(1116,138003139313814),(1117,69826371108911),(1118,508966136688713776),(1119,51682885394454),(1120,463924641380319239),(1121,139104932896916),(1122,34088551882774),(1123,47832917008437),(1124,17114833132),(1126,47834259308599),(1127,14094344325),(1128,1139536614437535924),(1129,60480052568134),(1130,17114833084),(1131,21104030011616605038841566175724806188),(1132,13540387581146570522690),(1133,16175079646),(1134,17114833077),(1135,2039977),(1136,127008023134358),(1137,572017632124526614),(1138,981897982156013608),(1139,1720525),(1140,945863677914292260),(1141,69825297096763),(1142,563012082607079492),(1143,16712081592),(1144,436900846203625504),(1145,1679508),(1146,139104932987028),(1147,30240126828564),(1148,139104999669869),(1149,136905774579798),(1150,136901546721366),(1151,139104396026044),(1152,262470492037476332793191841836),(1153,16711868600),(1155,103366442524819),(1156,896315842521899142),(1157,968383332164452484),(1158,16980590773),(1159,1761428),(1160,69824827285557),(1161,218257487486980),(1162,1139534415212953804),(1163,486444291670188037),(1164,463918595073040425),(1165,81915763933192),(1166,13758603411),(1168,16979435581),(1169,16980254925),(1170,69825498669118),(1171,1148541614736162970),(1172,17114800312),(1174,756672915240050728),(1175,8523538487),(1176,1085468676608802952),(1177,32989040254996),(1178,562980193548083220),(1179,103907406004244),(1180,135254830145686),(1182,127558718603428),(1185,105007051849766),(1186,1044949475913965701),(1187,2271904730338006202848682145497134),(1188,34088551882790),(1189,1148557009711120606),(1190,68726255394893),(1191,572013783363805225),(1192,76171182117838041390874820),(1193,32989040255012),(1194,454892702644117542),(1196,4161200178),(1199,3691421734),(1200,572019281593229374),(1201,30240126844950),(1202,572010484829044791),(1203,846763051944345621),(1204,62128917299217),(1205,1085498367650693201),(1207,16107003952),(1210,47832446959624),(1213,56629010030633),(1214,69825297104947),(1215,53332622934045),(1217,15503966423),(1218,9999482902),(1219,97926976340410231442186276),(1220,562979093835259945),(1221,29139205685253),(1222,1720341),(1223,138553766846531),(1224,391851654179504150),(1225,1876187),(1226,594281345004146879235148103814),(1227,13355458647),(1229,68723168157725),(1230,29139205799955),(1231,8301890618265246646429),(1233,945863677914292274),(1234,127557309071495),(1235,1286291),(1236,563017031214735452),(1237,563017031214342189),(1239,6789122425305620987924),(1241,1044949475913932933),(1242,14430011540),(1243,815247201408401556),(1244,9408924974859943280809),(1245,1085498367650930864),(1246,495452589698629654),(1247,7010591509857741045905),(1250,572024230469492830),(1251,14610330271413866733609),(1252,1040455223410835663),(1253,1108009218089869510),(1254,15503909014),(1255,60480052568102),(1256,4501496501875354517541),(1257,136905708314808),(1259,55617266090229096805867612),(1260,314470321470415540720478142508),(1261,8523636823),(1262,495452588557656105),(1263,69827377684535),(1264,9408924946269285400736),(1265,15101173920),(1266,88255311515560969450618884),(1267,69827377872990),(1268,81919455191072),(1270,8412679160297299820596),(1271,1876131),(1273,69827377684542),(1274,846777897163456533),(1276,572025879736934494),(1277,1022420481855627428),(1278,68726725247027),(1279,1022418282630906004),(1280,12027772588649064611918),(1281,1876116),(1282,1085498367449768112),(1284,1013430327111630998),(1285,69827377856604),(1286,16913473660),(1287,463926289976598566),(1289,572019282331623472),(1290,6936718953624775065733),(1291,56631627399206),(1292,68725987008541),(1293,76170222544800060187263008),(1294,9408947485154249990166),(1295,140204712845475),(1296,68725987065885),(1297,1966243),(1298,9335178533161177743570),(1299,62125158727697),(1300,621520257440857817149086294038),(1301,4612194980714644938793),(1302,12012994615),(1303,16912310332),(1304,123709488226464),(1305,563009333827960868),(1306,508960090381459488),(1308,16980566204),(1309,2150190453584401461496005454520324),(1310,572025878663061566),(1313,77078356178959722744570018),(1314,1466516),(1315,1823994134915096582),(1316,123314603042287727034376258),(1317,572025879736918076),(1319,9408924967162288111778),(1320,572025879736934455),(1321,68723033800733),(1322,122408425186410819356295234),(1323,342311506240749574),(1324,8523620432),(1325,495452590638030889),(1327,53332488708128),(1328,1761301),(1329,14428667926),(1330,119688342092277903713206338),(1331,8523595831),(1333,4612194980714175078429),(1334,139101979844765),(1335,7637744766371566289032),(1336,69826370822199),(1338,2068969203677620443952951140073476),(1340,4161200147),(1341,572010485097168925),(1342,119989097627480888594112530),(1343,6510272592),(1345,47833453936695),(1347,436896996302069777),(1349,15503483006),(1350,14094344349),(1351,14429888669),(1352,98530332310453589293457414),(1353,140201759989950),(1354,68726725288027),(1356,68725986951197),(1357,8892375587506359509128),(1358,463924642386993193),(1359,69826371133495),(1360,887265758219247657),(1361,2150190460839210870385626239385618),(1362,7584178256),(1363,7181475876),(1364,32038784983802034472189980),(1365,8389484636),(1366,9408965508355497582782),(1367,68725651234845),(1368,99515802632220),(1369,3911173667720398561356),(1370,6308945990),(1371,9298185903690354507831),(1373,486444291670548557),(1374,14429888645),(1378,1108003719927685270),(1379,262472305868950137102397882384),(1380,277330608654923736974124138512),(1386,69827377856572),(1389,56631627227183),(1390,59380540940324),(1391,9150242661430939549736),(1392,463924644199129120),(1397,9408924972660920287408),(1398,59380540940356),(1400,9408965512754818957487),(1401,140204713058509),(1402,17114800360),(1403,16980582581),(1406,17614360195764928077450771906454241284),(1407,56631426162767),(1408,123709689569415),(1409,53331683303456),(1410,140202431144134),(1411,572024229798355023),(1412,119859250946199),(1415,631425591254555267487008948396),(1416,563012083211083824),(1418,563012082606833724),(1421,423386197889835030),(1422,62128917282833),(1423,1148550411701575856),(1428,1085497268072390820),(1430,815243901531111464),(1432,17114833053),(1434,572019281391935567),(1436,1761476),(1438,1876178),(1440,1085497267669303465),(1441,563003285842878496),(1442,15101313231),(1443,15101255887),(1444,5839020087),(1445,1720453),(1447,29139205857302),(1448,53329870954518),(1449,16912310364),(1450,3557007382),(1451,1148550411030347951),(1452,563017029805056045),(1453,30240126795805),(1455,1286277),(1456,1794196),(1457,1108007568822427783),(1458,15369691284),(1459,1148555360108077278),(1461,5839020054),(1462,1085497267938148548),(1464,1148550411231813822),(1465,69826572509251),(1466,454893802491289620),(1467,463926291520200745),(1469,16980476061),(1470,123153825849411),(1471,16980590749),(1472,17114800369),(1474,4161200181),(1475,15369650324),(1476,2040039),(1477,6510272579),(1479,8523276341),(1480,135254830145734),(1481,1080994217999245484),(1483,1108003719927357575),(1486,572025879736934487),(1487,1004350551162929174),(1489,1761485),(1490,563000534513369133),(1491,1085495067438252168),(1492,98531217871284160153518086),(1493,53332622835729),(1495,22542136016913),(1497,15503908959),(1498,51682885427219),(1500,140195182403647),(1501,4686036006804967399511),(1502,572025879535558743),(1505,51682885427238),(1506,131957302001805),(1507,16845930644),(1508,55529364168745),(1512,6510329936),(1514,139104395829405),(1516,3911173669917072728105),(1517,218258158952452),(1518,32039854985043497856811012),(1519,454892702778163205),(1520,56627600588807),(1525,5839044627),(1530,15101198493),(1531,16175079581),(1532,945865335302799494),(1533,1148538315932745878),(1534,47832447107091),(1538,9408884439712303276198),(1540,563012082606833700),(1541,85771571437601),(1543,1801492083522560018),(1544,127008694296791),(1545,47832715681845),(1546,69826371084375),(1547,8523726935),(1548,745559),(1549,3763527634444456624148),(1551,2576128491667288936085707345477676),(1552,53332622811168),(1556,262463237744553761983627837444),(1558,247607956756593339174916005894),(1559,1008926177124515936),(1560,262470492037476332790507159556),(1561,495452587550883862),(1563,571987392802971689),(1564,262472305979671133941301526556),(1565,572024230469533775),(1566,3984951620871116988437),(1567,119687567288493311217205314),(1568,13960265861),(1569,69826572509271),(1570,8523538514),(1571,1148517422124515488),(1577,309519165997544756919495245870),(1579,1010193228196248572405989523504),(1580,1148474535667351607),(1581,463901001746030614),(1582,463918594066391081),(1583,16711983288),(1584,463922444504588329),(1585,17593662578695),(1588,5838905373),(1591,574473998380395573308752715798),(1594,95668787273879),(1595,1761413),(1597,10773132750418941878293),(1599,262460819671553603842240454660),(1600,1112492474403037348),(1603,486445391383273513),(1604,4612194981816908029993),(1606,572024230469492833),(1608,4612109407376003186714),(1609,1085498367180931241),(1610,508963388110798895),(1612,1031423831812882568),(1613,572024230469156911),(1615,572024230469533743),(1619,47832447057940),(1620,7010609525906457469073),(1622,9371959419221741011150),(1624,69826370846771),(1625,262474421489161483201370275844),(1626,463924093772226582),(1627,495452590436704303),(1628,508963389318815791),(1630,62129655373872),(1633,9408956494009484279928),(1634,631422266376491896438263136413),(1635,8560329651540653170743),(1636,91812912316438),(1637,97314363261008),(1640,139100570427549),(1642,69825632911422),(1643,37480611401557445557133340),(1646,136904834842678),(1649,2292174748450383325177172637827076),(1650,53329065590801),(1651,53329065574417),(1654,1139466234619043860),(1655,16712122597),(1660,139104395575458),(1661,1071984270166843558),(1662,139104932896956),(1663,47831507533831),(1665,418872699906048006),(1666,16980582584),(1669,38387564236863727164506116),(1670,508967235126427693),(1671,2150187984958800258231751212867623),(1672,74961813071865716085694484),(1674,47830903455763),(1675,1067408640581115924),(1678,140204712976546),(1679,127558718603397),(1681,15504023716),(1682,62127776047141),(1687,9150292207624044707960),(1688,6509740052),(1695,454896551404675113),(1697,16980508820),(1699,454892702778236933),(1701,1794244),(1704,53332152852509),(1705,1182079708640136682584413127151059828226539524),(1706,56628540252201),(1709,108309143937125),(1711,1085471976418877609),(1713,436896996301971476),(1718,16712122609),(1722,69521499255630490960830505),(1726,1008892084881121333),(1728,9999933469),(1735,123153825923159),(1738,810733704968315012),(1739,15101313229),(1740,47832447057928),(1743,1035913683048079393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13bc458841f1295 0xe545c942f18c6e 0x20f423580d309da 0xbc433c88c904fe) (w 0x3443ee863708ba 0x3743f587ab0cb2 0x1fb425a833081a7 0xcc604487ec85e3)) (q (w 0xcc40788b2d08d9 0x117431b806301a6 0xbc63f780d305e2 0x1fb41788a190fb9) (w 0x2aa2178c7ef01a6 0xba4462866d056e 0xe645fd80f9143a 0x1f844e788d303b2))) (q (q (w 0x8e43f285930b56 0x1a4c19f87ab149e 0x1a3c2e08b670fc6 0x30a2198c6370cbe) (w 0x30cc15b854d04ce 0x256453c81690046 0x1f6428d817b0206 0x28b417042678fca)) (q (w 0x1f840e08259029e 0xa94197823904ce 0x1eac52780f10256 0x1a4c19f84630952) (w 0x1a3c2e08b670fc6 0x1fb419886370cbe 0xcfc5c2878d1662 0x4ae31b865f0d26)))) (q (q (q (w 0x35c0ab8b091271 0x18dc081817b0246 0x293c19780930452 0x502049c7e90f56) (w 0x24c47285dd116e 0x24e3f4878d0256 0x23940bd81030659 0x24e04984ef09da)) (q (w 0xe2c04d85b90801 0x61404880bb0546 0x1094218876b0123 0x1e3459880930bda) (w 0x242095c7ef05e2 0x260c07440918bda 0x141c260838b0136 0x17b4048876b0306))) (q (q (w 0x18c3a2409181ba 0x130422e8b5f123a 0x111c3b581830a0e 0x24c31b812b0122) (w 0x1fbc178878d1662 0x244034823e8123 0x1eac0fb8b908123 0x24e31b88e509de)) (q (w 0x24e42338b630225 0x13b432f878d0c6e 0x1fbc17880910126 0x43c5da80a48123) (w 0x2cc43f687e5099a 0xbc43c680910fba 0x41405240918fde 0x2443eb4093839e))))) (q (q (q (q (w 0x29622188e48123 0x3a60488bf50fbd 0x1fbc27284eb0149 0xbd2095c0910fbe) (w 0x53e1b6836f0656 0x4ac04886430fbd 0x145c3ef40e981d2 0x291c373412b8122)) (q (w 0xbb415b825d0092 0x40c4ac86b9024e 0x22ac11c87d702ea 0x1eac3f287d9067e) (w 0x144427280a48093 0x2443ef80491526 0x4ac21280e90f1a 0x12454940a58fde))) (q (q (w 0x1fbc21280e90f1a 0x1a541a881328093 0x17dc07885c10272 0x1f5c3f085951336) (w 0x197c22f84a91326 0x1fb4024844311ca 0x3a43c687ef01a6 0x1f7c052850b084a)) (q (w 0x1b2401940498122 0xe3c691851f078e 0x20c01884728067 0x4ae1e383bd075e) (w 0x20c363851911d9 0x1f8409583850722 0x62c02486350066 0x1fb404887df014a)))) (q (q (q (w 0x1d12041c7ef01a6 0x20c1e283af0272 0xe443ab831501e2 0x1f842ca812b070a) (w 0x1fb4074878d0066 0x2940c5804901a6 0x1fbc31a80910fbe 0x1b4c0d78a328067)) (q (w 0x1ac435483170292 0x35c06c80df00d6 0x41463482d5024e 0x1f842ca83370fba) (w 0x1e343ec80330ac2 0x1fb43b5817301d2 0x1f7c052818b01a6 0x6ba019c7ef0122))) (q (q (w 0x1f843588027062e 0x1aa438b86d31406 0x35c06c806b0d56 0x31a416a814b0046) (w 0x1dac0b987d9020a 0x20c38a87dc8107 0x3a43c680330fc6 0x2443ef80a50316)) (q (w 0x1fbc06987ed0092 0x12627488da8067 0x1ae412989f501e1 0xd641ae8605118e) (w 0x177419f88ab06be 0x20e0b9844d16e2 0x13944728d8111e5 0x1243ee808311b6)))))) (q (q (q (q (q (w 0x1f5c41681890f1a 0x2443ef80330fd2 0x1f72019c7ab0fde 0x1263eb8033125e) (w 0x19946cb82bb0fd9 0x20e3eb80330696 0x12404187d511b5 0x1f5a024c049168e)) (q (w 0x1243ef80838c62 0x20c01940498066 0x23b459e87e08107 0x12e422a86110eda) (w 0x172c2e4889508f6 0x305c26f81051832 0x1243f487e50fb2 0x24601980830c9a))) (q (q (w 0x1d1401981390fed 0x266c3c640a58fae 0x29455e8b5f01e2 0x22d43f140a58fae) (w 0x282069c7e90066 0x273458088e500ae 0xd2c0698c111392 0x1f7c0248033075a)) (q (w 0x29422e87d70106 0xcc04887dc8067 0x136c1a484b88067 0x279c19e8a71040e) (w 0x2392024c64d182a 0x1f745d18b470b6a 0x1fb406e87eb125a 0x20c3ef40338066)))) (q (q (q (w 0x244c5aa40338066 0x20e266809280af 0x3c2048ca8f01e1 0x3444474093857e) (w 0x2961218a128143 0x3c2069c1b501e1 0xb7407840e985be 0x52e19480f08257)) (q (w 0x3c20abc2e101e1 0xb0c07b41b585c6 0x3be07780f081ef 0x3c2076c0ed01e1) (w 0x3d407841c185ae 0x8fe16c80f081eb 0x3c212ec2ef01e1 0xaf407841b98372))) (q (q (w 0x6ee0dd80f084cf 0x7120e1c1c301e1 0xcd407841c58586 0xa964df80f08547) (w 0x3c215dc9fb01e1 0xb0c19042bd93fe 0xb5646780f0857f 0x3c216bc8dd01e1)) (q (w 0x278407842d99562 0xb7e48680f085bb 0x3c2073c2c301cd 0x2fe407842e1957a) (w 0xbbe48480f085c7 0x3c2178cc8101e1 0x326407842f593ae 0xca662380f08643))))) (q (q (q (q (w 0x3c2195c70f01e1 0xe4c078432f99a2 0xcd657b80f08663 0x3c20c7c2c3031d) (w 0x357c0784325864a 0x72616181c8866f 0x3c21a8c2c311a1 0xb0c6ca4355936e)) (q (w 0x6a60d480f086b3 0x3c209cc13901e1 0xa6407841118222 0xe4e48380f08533) (w 0x112a1cac99501e1 0x7e407842c38586 0x4600880f083f3 0x3c21e2c42d01e1))) (q (q (w 0x1d9407844018d4a 0x110e3c080f0885b 0x3c2223ca8d01e1 0x1ae440740f185b6) (w 0x112e0cf815685b7 0x2802231c1070f99 0xd52233c51b0b86 0x35c649893104f6)) (q (w 0x49c0918b5500d2 0x1e5c08182a90f76 0x203c42a81730312 0xfbc0d9884c89d3) (w 0xf1427084d9056e 0x2b5445489590cde 0x9dc42d864d171e 0x216418f825b06a6)))) (q (q (q (w 0xdc419f83090ac6 0x1eec42884e906de 0x2154154880f1046 0x97419f8b848367) (w 0x9721e2c80f0366 0x1f7440781b3170a 0xd046a9884e87df 0x11240ea87f9109a)) (q (w 0x208c4288b570efe 0x75612d82b10552 0x213c2b38b29042d 0x2b541a1859315fa) (w 0xfbc0ea885b0f92 0xc0c06d831f04b6 0x24cc42c819f0056 0xdb4184856312a6))) (q (q (w 0x208c3dd8851078a 0x97415888550552 0x75640787dd0366 0x5cc0c4830305b5) (w 0x6cc12e81d5042f 0xd1c1fd41b38fba 0x40c4ac8341135e 0x85c23c88591312)) (q (w 0x214431e82b10be2 0x7c440788551046 0x30dc31f41d58366 0x1cfa10bc2b105d6) (w 0x1f7440781d312be 0xf165c4884f05e6 0xb321f7cb8f11f5 0xfee18483330606))))))) (q (q (q (q (q (q (w 0x6844a48343042d 0x35544274217834a 0x317c42644799712 0xfbc1e2864489d3) (w 0xbe43df835a87df 0x2b5461d85f90926 0x193410389e7067a 0x1364270874086b7)) (q (w 0x142e47a8a0c8927 0x142e2858d431139 0x22ac40e88c70545 0x1454349833f06ba) (w 0x188c30e8b6510ae 0x288c3d983270c56 0x7ac5c38cc31326 0x7ae479850b0cc6))) (q (q (w 0xa8e4798b611061 0x2b721aecadd1101 0x1a4c44086250896 0x67c513444b8cee) (w 0x112c455835f04b2 0x266c1aa83b70fd6 0x1e0c22088750b2a 0xe4404a881d0316)) (q (w 0x10dc28a818b0f4a 0x23cc66186430546 0xef41aa857e812b 0x207420f85e31336) (w 0x288c04a8bc70d1e 0x1e9444b86630b6e 0xa8c21b84410c86 0x220204ac8f31986)))) (q (q (q (w 0x187431a846f1ab6 0x225c43a8595012a 0x2d1204ac1eb0a16 0x23cc0ff877309d6) (w 0x1984133862c83d7 0x2560f5809483ff 0x2e1a0f5c4371145 0x16c17783950c4e)) (q (w 0x16e14c83bd078e 0x34ba12cc2bd0a71 0x11740a042a396be 0xd5606c8d14857b) (w 0xef4161803106fd 0x1f3c5018461064e 0xc64c98b3d071e 0x1dca1afc3911289))) (q (q (w 0x22121c8c6b30bda 0x534462834b0fe2 0x272c00682e301f2 0x138c3e1845d044a) (w 0x16620a6cc11102a 0x25f464d852909c2 0xba43078613056e 0x236c1a5886d10fe)) (q (w 0x32c1d6848701f2 0x11ac2368885070a 0x1f0c0a686190c6e 0x124460884e3102a) (w 0x32e003809b08ba 0x170419e88531105 0x1d8402e811b0696 0x310440a846d0192))))) (q (q (q (q (w 0x10dc4e483a5110a 0x46e22e82bd091a 0x239c08d80cb0721 0x32408940cb88ba) (w 0xfc00f411b9272 0x3dc2468487003a 0x117430c8b4b06b2 0x130446d403f9746)) (q (w 0x1bdc38d8466829b 0x136457685830b2e 0x105c45042e989c2 0x21da1cac2e90723) (w 0xdc1ca887914a2 0xe56003847510a6 0x208440982e91035 0x5343a7878b072a))) (q (q (w 0xb842358139070a 0x1c04d845d08ea 0xfc08d414d8196 0x46e260814d0586) (w 0x44c04b81b70915 0x12a204bc6eb044a 0x123411983e109c6 0x25c30c811306fa)) (q (w 0x1234504801a829b 0x1ffc1c841b7875a 0x89455b8878844b 0x8943e8881e844b) (w 0x19ec1c280370a7e 0x4cc11483051726 0x12a45a387728267 0x6dc24188db0266)))) (q (q (q (w 0x18dc5a5846b029a 0x26c22e80970c32 0x46e08d8ba30196 0x7c271803f0019) (w 0x5c09c80c9091a 0x207a006c11b1746 0x2bb420b859316f6 0x2bb200bc8131036)) (q (w 0x21e444d839111f2 0x5c4998b8f0612 0x11ac1c2861901ae 0x34048863708ba) (w 0x120c46d809b0196 0x1d3a00bcba3036e 0x2d7c00b803f97ee 0x3ac04b800d01d6))) (q (q (w 0x11b45d1845d001a 0xaa45a0400d88ba 0x11a4637847e802f 0x42c1698685012f) (w 0x1265de80488193 0x199c557802f18fd 0x1a3a065c5951466 0x3ae31b865f09da)) (q (w 0x4643508c210e4d 0x187c074411981c6 0xe342d48b6c8237 0x53615780e88267) (w 0x25220dbcb3110b1 0x18fa112c26904da 0x1eb2114c30b0622 0xedc088836901a6)))))) (q (q (q (q (q (w 0x1ee2088c2a904ba 0x146c29588f70646 0x2c40bf808a8467 0xf2457f84110166) (w 0x1adc39082931402 0x1aa435086ab0de6 0x1ec3ba8755017a 0x834034807f0102)) (q (w 0x8cc0cf81ab035a 0x7640ed857b0222 0x146c4e788d30396 0x7c440788230f76) (w 0x213c2ef85c10552 0x2e1a045c8550bae 0x169c06b829508be 0xdb40b981030246))) (q (q (w 0xac442a8203063e 0x16411b40b1901e 0x2134058825d063a 0x17742eb85df0116) (w 0x16642a82a90f76 0xcdc26087f31435 0x5cc19587ad0d2a 0xb6a045c7bb0652)) (q (w 0x34c0a581b501ae 0x7c40d9884b0116 0x1eec194817304ba 0x10945d5408b90aa) (w 0x15ec15586070eea 0x13042128bd08163 0x1a5426080b08167 0x212c04582b10406)))) (q (q (q (w 0x7c415480590366 0xc7a02cc80f10aa 0xda40c283fb057e 0x203c31e85f106de) (w 0x13dc2b784428117 0x36c25581188163 0x339c672842910b2 0x2144045877507f6)) (q (w 0x17c41b487dd1046 0x141405882b10c7a 0x65434a84c10a0e 0x27b2045c80f0fba) (w 0x1eb410185ab0562 0x6040a787968163 0x18f4058808b02e6 0x22e303880f0c0a))) (q (q (w 0x2ec3cb80690269 0x1ebc3ba818b029e 0x1a543bf810307fe 0x203c30287dd0c7a) (w 0x14aa045c08b1096 0x40c1b3884d122e 0x80c11c85ab0c26 0x2144045833f0f5a)) (q (w 0x18142c987dd101e 0x212c224877e8117 0x110a058c6950166 0x1dd42298b850536) (w 0xcfc1a981030f5e 0x2c63ee880f0162 0x1eec2d18357109d 0x22a059c7dd101e))))) (q (q (q (q (w 0x30ca045c0b30162 0x175c42781d30206 0x1643ee808b0b82 0x215a02cc855101e) (w 0xd642a8059006a 0x75402cc6311095 0x203c3ee847910ae 0x2c61438c948117)) (q (w 0x3da059c43b0bdd 0x11cc31384611a3e 0x2f62b7838f08d6 0x4cc03d8ba70035) (w 0x189c22f80e70702 0x27bc2358231134e 0x2f605e856f071e 0x39e00d843906c1))) (q (q (w 0xa644f7838108d5 0x2692088c38f017a 0xb52073c0e7088a 0x442099c3310c4e) (w 0x2f4099838f01ce 0x203a05ec9930ade 0x1dda073c1050206 0x1bf2088c1791816)) (q (w 0x18b2099c46108be 0x1b3c2c8414f8126 0x132c0858bc312ca 0x186c01d41b381c6) (w 0xd601a885a8077 0x215a0eac8170105 0x27144404203899a 0x7ac0b985168463)))) (q (q (q (w 0xa4e05e88671326 0xa4a03cc0790165 0x1a448d80b382f6 0x11cc04d8857020a) (w 0x26c42b4293871e 0xb84076874e8533 0x2e1a14dc0bd16ca 0x227a155c46101da)) (q (w 0xa744a882d7198e 0xcc41558841075e 0x20741c7851f0ac2 0x2202155c0bd0526) (w 0x1fac40e82ab045e 0xa6414989ef0642 0x29f406c85d88557 0x365c0858b9e857f))) (q (q (w 0xbbc1d48133103a 0x280c1df84550732 0x219c4c981eb167a 0x27bc04d88570556) (w 0xaae14980bd071e 0xf541da8bf50585 0xb6e5c7881c85ab 0xb54099841d0a19)) (q (w 0x341558b3d1406 0x7ac1e38561077e 0xa4c05e88671326 0x33fc40c42d5871e) (w 0x306455942e98bb2 0x25444cb829c85df 0xa4c1c7851f0ac2 0xb5404d8857017a)))))))) (q (q (q (q (q (q (q (w 0x42401184c68527 0x1334445883f0213 0x225c44e80b3020a 0xb5404d8857017a) (w 0x2cc0b282931102 0x59604d88570556 0x48a149c4cd1841 0x41415580b301c6)) (q (w 0x132c47140b38532 0x132c2e188e28533 0x32cc2158a7e853b 0xa1426688af039e) (w 0x225c16a80b31116 0x5940c78881017a 0x414155809b10ae 0xb3a059c09b10ae))) (q (q (w 0x225216ac1f51476 0x184c163430589a6 0x14e02981dc858f 0x2522188c0570e4d) (w 0x23120ebc34903ae 0x2e92027c949009e 0x914297431d8c1e 0xcd462d8884863f)) (q (w 0x227c5c488df01ba 0x3442d810b01a2 0x23541b1851681bb 0x24a42f6853703d6) (w 0x1fec1c04321807a 0x239c161861d08c2 0x1104418892311e6 0xb5c68e81170a6e)))) (q (q (q (w 0x19643e588d51662 0xc241fc42c38642 0x34446a8b3105ae 0x37600680dd0586) (w 0x37442b84df0d59 0x186411d864b001a 0xe9a11dc2df0cc6 0xa545a284c101ce)) (q (w 0x3406e823b01a2 0x4fc1c582df0cb6 0xaa4649423b8aba 0xd945768306852b) (w 0x27c1b482050462 0x19fc33e85930b76 0x107426088df01ba 0x1e4c3258037001a))) (q (q (w 0x11ac1c28a230cba 0x108414a88450c46 0x35c49b83d5168a 0xa5411d82b11092) (w 0xc2102cb450842 0xa5451182050aea 0x2d1420c84210312 0x264c1a840318476)) (q (w 0x20140f58cac840b 0x45c13d81c88463 0x3dc33c801d06c6 0x4cc1af865b08da) (w 0x5c154829509ea 0x2fdc41686650af6 0x81411888db089a 0x3406e867f0062))))) (q (q (q (q (w 0x316c44040318476 0x22c07380d1031e 0x3406e85ed007a 0x22e01880330476) (w 0x63c1a5870b10d9 0x212406b8ced109a 0x8ec00680dd0116 0x3da018c0310066)) (q (w 0xc9c5a28b7f0d76 0x280c102862308c2 0xc44f78b3d1326 0x16cc3b940318476) (w 0x173426d84148117 0x192c64640dd8812 0x213c46a867910b6 0x45e2a088551712))) (q (q (w 0x45c2ae83ef101d 0xc440741179096 0x235208bc1170393 0x84c0194205887e) (w 0x8c63f981b48427 0xca11dc55d0255 0x222423841bb8376 0xa5626e847a84f7)) (q (w 0xca161ca250ce9 0x24c4019420f841e 0x202c3108b668643 0xfdc617832389de) (w 0x168c4dc87f90ace 0xc9e2eb80eb0f7a 0x18842478c750ab5 0x1d345b388b706a6)))) (q (q (q (w 0x18d42eb84ef0762 0xca42ac8c2e8653 0x1ef42eb832701d6 0xe645148b66864f) (w 0x175c58d8a830982 0x212c087833f0c6a 0x30ba087c811064e 0x168c4dd8aeb1526)) (q (w 0x43c348865f0f7a 0x43e2b285d70c6a 0x154c1cc81cb1321 0x1eda193c10b0aa2) (w 0xcfc54182ed0732 0x175c08583270076 0xbe439a403b8c6a 0xca6455836c85f3))) (q (q (w 0x1e5a06ac5af01a9 0x1db4576432b81a2 0x3443543318b3e 0xcde068880e866b) (w 0xd4627684ef0ee5 0xafe61f82bf07a5 0x19cc28283e90992 0xcc284866f0c9e)) (q (w 0x121a9c4b50302 0x7bc093435796ee 0x1ed43b441ef8216 0xcc3a781ef00e6) (w 0xc43ad41ef8eaa 0xd864f7837c86bf 0x16fc00b81ef0eb5 0x89c3a7835f06c2)))))) (q (q (q (q (q (w 0x5e1c5800d06fa 0x5b61be816d0e9d 0xaa410683b90c11 0x1d3c2bd819908b6) (w 0x2bb4019859306fa 0xe140b6876106ae 0x5b63a380170ec6 0x2a2c20587a111ad)) (q (w 0x1f0c122859f0c22 0x2ddc40687f50a5a 0x358c16c41ef834e 0xd4c010422781ae) (w 0x89c0ab83090fe6 0x3443a481ef0eb6 0x1cf40bb803d1082 0x66c22d838506e6))) (q (q (w 0x5c3b1874706fa 0x1da20cdc1f102da 0x1a4040810b0942 0xaa42bd820d0eb6) (w 0xdf40cc845b0e9e 0x1d8c0b6819b0066 0xbcc17e4017802e 0x5e1b0801682db)) (q (w 0x5b20ccc25d0065 0x18c43ad416d8af2 0x1d240cdc35f0ec6 0x1407b89b483df) (w 0x5c13c80d10c76 0x4f4019835f0ec6 0x83401e87ca841b 0x843e5816d02ee)))) (q (q (q (w 0x1f4c50f8b310c76 0x5b63a4874f03de 0x1d6a0f7c1770079 0x2bc411b81ff16b6) (w 0x210406887550c6e 0x84455818103de 0xe0c32c8b3101aa 0x1d8c3a7816d0702)) (q (w 0x1d2a06ac74906be 0x3563a480d50336 0x7aa0b6c57b0065 0x18dc2ea419b889a) (w 0x7be05e820083d7 0x332100c6591485 0xde424d40cd819e 0x8362c28946819f))) (q (q (w 0xb2113c37517b9 0x9f404c402d86ea 0x9162e587b08133 0xa4a12ec0890ad1) (w 0xe6c06e427982f6 0x9f628d854c81bb 0xca0c9c1931791 0xa840194293853e)) (q (w 0x34e0698032853f 0xca14bc2970065 0xaa401942a1854e 0xaa62be8032854f) (w 0xca16cc5710065 0x159c01942fd8aea 0xd5e2b5803286a7 0xca179c2f30065))))) (q (q (q (q (w 0x1ec01940818102 0x6e60dc803280f7 0xca0f2c1e50065 0x1fc01941e983d2) (w 0x82e105803280ff 0xca104c2090065 0x7c40e340338422 0x7160f881c4838f)) (q (w 0x26720f8c1f10be1 0x12ac52f421181fa 0x14e412981c486bf 0x20454d41c58a6a) (w 0x89465b425382da 0x19b430789a286c3 0x23a40cf853b0b26 0x7b41bf855086cb))) (q (q (w 0x1d2c1c1874f0bae 0x2ce20f6c74f06a6 0x31a43aa436d802e 0x8601f802106da) (w 0x1d5406a873d0105 0x86010876306da 0xfe3a5863503d9 0x1d6c1b6892f0ea9)) (q (w 0x89c4f2403f807e 0xdd64ba875a83db 0x1d540108c7b004a 0xb41ba437d86da) (w 0x7b41be87b9004e 0x1c8c37286d30e1a 0x1d64010873d06e6 0x37432683310a36)))) (q (q (q (w 0x1d5406a803f0ec2 0x42c370402786da 0x173c23d88a7039e 0x115c60a84d50c2e) (w 0x1cf43268759004e 0xfc3b0851b0042 0x9e1b6875501aa 0x7b61b68c190ea9)) (q (w 0x1d8c0c183311545 0xe6412987690dfe 0x183c30a82b9119a 0x1d3c0b680170e7a) (w 0x35401f876103da 0xdd61b687550216 0x329c1fe802d0185 0x1bfc3b487630306))) (q (q (w 0xdcc1cc839b04a6 0x5b401080170e7a 0x7642c081ed0e9e 0x1d84085837505d6) (w 0xdb43aa80d5007e 0xcc446c8196802f 0x26f437d847f0826 0x1cf41b9810b002e)) (q (w 0x1d8401381ed02ee 0xdb43aa80d5007e 0x2ee417640178eb6 0x42c0e98a5b18c2) (w 0x18d42b28326804f 0x1d3c01387610bae 0xdb43aa80170706 0x1d3c2b282d2804f))))))) (q (q (q (q (q (q (w 0x9c3a5894f0ec2 0xfe00b836d0eaa 0x1d543a785650191 0x2aa2061c76106da) (w 0x282c56a84b7063e 0x326326859f0eda 0x3040d1870d130d 0x32460f86e50b42)) (q (w 0x30c60a89e709b6 0x253c01f83490686 0x5c3ad80270e96 0x354010873d06e6) (w 0x2f43a3836d0eaa 0x66400840178e9e 0x49401282ce8043 0x6641b4402581c6))) (q (q (w 0xfe0798230804f 0x42c466854312c5 0xac0d840c38c22 0xd2c40b84928193) (w 0x170c45a89f9040e 0x14409240d58c9a 0x2d7c16040518096 0x217458a886482ef)) (q (w 0x7b61798902832f 0x8c62ca8b891ae9 0x170430989431559 0x94e0e989dd153a) (w 0xb061d781e90aa9 0xb4e49980d70d61 0xd62193c09b10b9 0x32c44ac43699696)))) (q (q (q (w 0xbcc323436d8696 0xaa432343738552 0xdf6677885c86eb 0x83a1bfc6270389) (w 0x84a139c21304e6 0x9a44aa429f853e 0x11aa1c0c2871622 0xdfe2b9838f06fe)) (q (w 0xe0e2d081ab0a55 0x183429582c90ce1 0x67c104438d8c22 0x13b404588c88723) (w 0xb0a045c2490402 0x22e045845d0cb2 0x1002078c19901e1 0x2e43b942018316))) (q (q (w 0x266c3ce40b98cee 0x5400b42499106 0x139400ac01f0036 0x6e4f1851109d6) (w 0x49a00fc495092d 0x109c58142c382fe 0xe960e58208872b 0x97e003825f0245)) (q (w 0x9ca14fc0d3053d 0x32a2032c20f00ca 0x204109420f8542 0xa5c4cf42738542) (w 0x30e21b7c18906de 0x143a115c01f0456 0x92e15889590496 0x179a1d3cc2105dd))))) (q (q (q (q (w 0x28140de43a98302 0xedc2ef86a30c0e 0x52c3f9855d05ba 0x3ac19180148297) (w 0x175c1a989bb0bae 0x36c17f41bd854e 0x40c3b88023024e 0xac40bd850f170a)) (q (w 0x188c1cc825285bb 0x3e431b8489090e 0x32f4219425398b6 0x3bc50a815685ff) (w 0xd041a386e281df 0x24c09d432386ce 0x17d4393413b84ce 0x1b406d86a10d56))) (q (q (w 0xe5436281270246 0x12c451a406d86be 0xd7c27e806c86a7 0x5ec1a986c5072a) (w 0xae405f82ea80db 0x22e511808a817f 0x17a407c8985178d 0x1dcc1c586371272)) (q (w 0x1dca0f5c2bd03d6 0x6400b42b99746 0x1e42009c01d0026 0x8aa00cc8110112) (w 0x6ec3c7401d8a8a 0xe4c0748309033e 0x7aa044c0ed0126 0x24743b941eb82f6)))) (q (q (q (w 0x4c15e81770226 0xc5416983268227 0x7ac40888690f32 0x18c49c808b0226) (w 0x44e01b845d0c6e 0x14840a741eb801a 0xae414d890b0cbe 0x18c24281eb05c2)) (q (w 0x4c22e8637057a 0x220c4698876829f 0x30e45d2890083d7 0x53e4c1814e8573) (w 0x5dc485891d03ed 0x62169c01316be 0x170419f81eb118a 0xb4c32f80eb0d26))) (q (q (w 0x121407c81f70732 0x5b405e8939037e 0x117431b82a70a96 0x3ae009814f0de2) (w 0x3ae07581bd029d 0x18dc03182e30909 0x3ac031c01308ba 0x94c12440eb801a)) (q (w 0x260c08940198032 0x207c12988828227 0x3ac08986f10032 0x260c24282d30026) (w 0x4d200cc45d0c6e 0x6403140eb8206 0x40408c4019801a 0x5ec094812701b6)))))) (q (q (q (q (q (w 0x13b45d1801480c7 0x1a3200cc01909de 0x88a089c349044a 0x22ec480411985f2) (w 0x335c167413593b2 0x2bcc062414f859a 0x316009863704fe 0x26c00a85210199)) (q (w 0xd6407b8ac51746 0x23cc41840cd88ba 0x2dc0a081770546 0x208205bc01308ba) (w 0x33207bc87916ea 0x2e2422e890f1696 0x12b442f40cd8c66 0x6fe1b4846c837b))) (q (q (w 0x21b20f5c2f30c91 0x14c401e89c519da 0x2dfc17986970c96 0x130406b864516f6) (w 0x1cb459c890f019a 0x33600986331712 0x7de64389211a7d 0x2052112c9f9103d)) (q (w 0x7f440d4249971e 0x8920fec87f10e6 0x2052112c5c3153e 0x7f4112886d16ea) (w 0x1cb42608b890136 0x334009890f01ae 0x27e443241fd8a82 0x2e240fe885f141a)))) (q (q (q (w 0x150439684c1019a 0x33631983730026 0xd420fec2890bf5 0x150404d80f70716) (w 0x1cb459c890f01ae 0x33606681ed0026 0x8963d280e10a1d 0x2ce15880b31a21)) (q (w 0x22a129c0cd05b5 0x94c44f80c5818a 0x2064091427f819a 0x5dc19688308513) (w 0x2074081817b057a 0x12d43d28253113e 0x334433827f113a 0xa241e940cd8026))) (q (q (w 0x207213fc10304a7 0x3406642898062 0x11740df88e0819b 0x1944045889e837f) (w 0x219c40e8881112e 0x266c40e41bf837e 0x6fe3d281bf113a 0x247456f858d0a11)) (q (w 0x5dc5af88310716 0x1174066814105a6 0x219c0df817b0026 0x33640e8b8f113e) (w 0x50643382251039 0x5de18683130dc5 0x3345c780b7113d 0x2ca05bc81d0282))))) (q (q (q (q (w 0x1174236881d01ae 0x4c11b40b3816e 0x33600983b6816f 0x15620a0c0130549) (w 0x4c2d141bf8026 0x8de0098cc4844b 0x33e2151c0130649 0x4c0fc42a58026)) (q (w 0xaf6009847c83f3 0x242a02dc01300b5 0x4c19442d38026 0xb8e009836e85c3) (w 0x8020a5c0130295 0x1cc2ed40138026 0x6244cd87a48403 0x2ce00680b285f3))) (q (q (w 0x2ca192c5e5016d 0x2e3c44241ed83da 0x7b40598d551712 0x41e08383a0864f) (w 0x2ce2194cb891029 0xca404d88131542 0xd46006885e865b 0x7b405983270659)) (q (w 0x207c6aa8882864f 0x3554409432d9712 0x2dd21accb8910da 0xd646448815131a) (w 0xdc5c4845d065a 0x7b419387510116 0x22e05985410166 0x132c25584b107d9)))) (q (q (q (w 0xb6c44f40b38c9a 0xb6e3f383a283db 0xc9e2e484db13cd 0x89a196c10b0539) (w 0x22c1014359805e 0x22c63488568407 0x14cc025812686cf 0x12c20788068097)) (q (w 0x2d0c23f817b0216 0x1654101817b04f2 0x225c445816510ea 0x215c40e810b113a) (w 0xbe400d404b8116 0x7b440e804b10ce 0x215c440818f113a 0x3544433404b8116))) (q (q (w 0x227459882890f4a 0x94a0b2c08b10ae 0x12ac08584c909f6 0x9fa101c5810962) (w 0x2d0c085817b196a 0x222c41f817b04f2 0x22c42b858102ca 0x2540b989e884a7)) (q (w 0x12c12988670036 0x12e0f6808b10ae 0x42609180db0211 0xb2025c04b1039) (w 0x60c631402d8962 0x215c0b2871083db 0x167c1c641658116 0x1334177847b0962))))))))) (q (q (q (q (q (q (q (q (w 0x5940bd81050246 0x12c44580bd10ea 0x59604588571102 0x94e2668a210f49) (w 0x48a0b2c1651039 0x197c5b384a312ce 0x8dc418860104ae 0x6fc2eb8b1f161e)) (q (w 0x354444f87a5017a 0x5ec082881d171e 0x63c02582a702da 0x6fe045885702ca) (w 0x11943c180731b31 0x1e9405e8225046e 0x7c45c78d51113e 0x15940df817b103a))) (q (q (w 0x22c42b81650096 0xd9c5fb87a482cb 0x12e0b288670096 0x17f42e580a901c9) (w 0x2a60d585270bee 0x1e0a072c293016d 0xc9434c416582fa 0x6fe14987ac82fb)) (q (w 0x4b626b812d1921 0x2272112c5e319f5 0x2e3c40842378512 0x9e66be884a84af) (w 0x45c42c899b101d 0x202213fc04b0116 0x190430c861d11ce 0x9fe6a8827e8513)))) (q (q (q (w 0x1e720f5c2a903d5 0xbbe0858b8918b6 0x2bd43d481b30245 0x1e4408582ef0552) (w 0x9fc04587970096 0xa8466480328367 0xbbc15482f30102 0x1d9c3c882b10216)) (q (w 0x9fc3cb81b30306 0x22c13c804b0116 0x9e61798d048367 0xd8c66e8d170cf9) (w 0x204a13fcd050062 0x9fc28b42a199da 0x15cc15488050336 0x283447a828901ae))) (q (q (w 0x12a13fc1b30096 0x322427442ef83d6 0x2e24045884f078a 0x7bc67742f98096) (w 0xc94535886c864b 0x19021b1c6631712 0x322466e881303de 0x198c07083631266)) (q (w 0xdc02582ef062a 0xc43c841ef84fe 0x24a448887a884ff 0x1e6a18ac79105e6) (w 0x1e7418a8c89064a 0x1e5c13f87a71712 0x6cc3d1804b0116 0x45c42c41b383de))))) (q (q (q (q (w 0x2e241448882822f 0x352c03c801483df 0x20542b6886c80f3 0x220c0f7857311ea) (w 0x1dba0f7c04b1712 0x2172116c22d0a06 0x29bc116881103ee 0x2f1400a824d01ee)) (q (w 0x29b41dd8b9301ae 0x23d4144837f0b26 0x2cc45af867d027e 0x12c0d983330fb6) (w 0x45c17781ef141a 0x3de01b808b0096 0x141208bcb5f06fd 0x45c150413f83ce))) (q (q (w 0x35c0d982790062 0x12c07b8a0d11ea 0xe3c227884c81ef 0x11aa0f3c8511046) (w 0x23ec0f381ef8c3a 0x212c42783c506ea 0x12c07b8b890116 0x8b65c4824883ef)) (q (w 0x3dc1168bbb04ad 0xdca116c1f70096 0x80c58e42498db2 0x224c02082730f0e) (w 0xaa41798af51042 0x1ec00b4203800e 0x60c084407f80fe 0x10408582730f0e)))) (q (q (q (w 0xbcc57a88211126 0x92410180070552 0x7dc02580f7045a 0xbcc31783748213) (w 0x12c116810910d6 0x7bc4e94109806e 0x101442641ef878a 0x213c07b81e703de)) (q (w 0xf14494885b1712 0x21b20f3c08b0096 0x7be5c48405022e 0x322466e8af51041) (w 0x7bc26581f798ba 0x12c0d980f703ce 0x7dc4fc81ee8407 0x4240f381ef0406))) (q (q (w 0x79e02581b301ee 0x21ac317823106f9 0x217a0fbc4df03df 0x7bc0fb8b8913f2) (w 0x3dc04581e71096 0x22e01b81090096 0x69c0c38a270ef5 0x317408b8b8910da)) (q (w 0x22c17780f705f2 0x1f1a084c04b0366 0x624321801b0982 0x22c07b81090652) (w 0x22e01b804b0366 0x3de51982c90ce5 0x132c14c847708d1 0x45e6828a0c8213)))))) (q (q (q (q (q (w 0x22a0d9c0bd10f1 0x542025c04b0a82 0xac06d8afd0486 0x1c1588953059a) (w 0x22e11e8d0c8057 0x5462e484cf0d0d 0x79e14886f50e41 0x1e9a0f7c3071105)) (q (w 0x72442c41f78656 0x51405282d08393 0x151c0298548814b 0x46416686130566) (w 0x1c8c380831a80a7 0x29604580a4828b 0x20a2101c0311041 0x170c052422d8232))) (q (q (w 0x8c606888a0814b 0x2082072c29701c9 0x213a11ec80f0032 0x2162121c8850032) (w 0x2962124c8a10032 0xa9400a85e112d6 0x216a00ac7db17aa 0x9b41064205840a)) (q (w 0x279c45384ab0812 0x134c39d8a590a02 0x2ef4430420d8c9a 0x64435424d8b0a) (w 0x20c42f42799096 0xa26087827f90f6 0xcf2150c2b109e1 0x224a152c5cf069a)))) (q (q (q (w 0x211a154c8510032 0x21a2177c8230032 0xcdc40f42f381a2 0xc1e607861685f3) (w 0x906499824111ed 0x3264a980c91265 0x205440782e71025 0x7c4bf822285cf)) (q (w 0x170417382b10192 0xa442fe85f91492 0x1b9c2d28a5512d2 0x1b7c37686e90e56) (w 0x296200fc6e30da2 0x7e182801f0856 0xbfe2d282ff0bf9 0x1a0c18ac39707b5))) (q (q (w 0xbfc1e587290c2e 0x414882351292 0x97c0d8817f0006 0x32411180e111ee) (w 0x1ba439587370562 0x1b8c36886df0dda 0x262c48981268003 0x17e414880ad0156)) (q (w 0x1bb437185a50bee 0x62451840038dbe 0x20444078791122a 0x6f43ce40ab903e) (w 0xf8c05540ad9106 0xb9c2e080030193 0xc520d8c01f0002 0x4a4489806f0522))))) (q (q (q (q (w 0x1704001817516aa 0x40d880e105ce 0x7c36f86e30dda 0x1b6c1bd83068003) (w 0x252402781e10dae 0xacc12a834314f2 0xd1439a40038caa 0x400182e70b82)) (q (w 0x172c26988ba8003 0x4a200fc0010007 0x2d5407d8101185a 0x2ac07082cf02ea) (w 0x2e3c17385eb07aa 0x96c00f87070c1e 0x633f85ed0002 0x2d446a382291265))) (q (q (w 0x315a00fc2b101c2 0xc2c166404f8b32 0x295441b40fb8566 0xea407d86e90dce) (w 0x48a0d8c0e10302 0x6440bd81bd8202 0x6c411182d1035a 0x78600083050323)) (q (w 0x7b41f8804d015d 0xa440c18b1d00d6 0x1ba44808a49009e 0x5aa026c6df0dda) (w 0x4040938499008a 0x134262817b0e76 0xc14026c6e70d52 0x17240f080e301b6)))) (q (q (q (w 0xacc0c8404f8002 0x14942fc40af859a 0x1bcc30b8b1d0522 0x131452a80cf097a) (w 0xacc32a82cb0d0e 0x36c0718753009a 0x1360d88119015e 0x5444b4830107b5)) (q (w 0x134267842712c2 0x4a2026c001009e 0x11e0708b4f008e 0x2f7a027c9d1059d) (w 0x5d402b86dd0c26 0x2be07080fb0dc6 0x6b4159822305a1 0x2a409240cf97be))) (q (q (w 0x14a448983e50246 0x136437189010b32 0xb34168861312fa 0x2a606785c90446) (w 0x40609180c909f9 0x17f40048725009d 0x494219829100ea 0x5e437986b50e5e)) (q (w 0xf4c37286f909fa 0x40406480cf0e46 0x195434584d9019e 0x172405780a90566) (w 0x166445e85288013 0x12ec24f404f9202 0x56c0bc8291009e 0x1a843a186ed037a))))))) (q (q (q (q (q (q (w 0xad437486df0dc6 0x53c30986150566 0x33c00486850d06 0x49a004c5c9015e) (w 0x1d64898169008a 0xa440b08cd5009d 0x1d408e817900aa 0x1b8c057812f1226)) (q (w 0x38c37386a90d9a 0x13e36f86ed01b6 0x13c32984d90d15 0x12744e882ca809f) (w 0xa44219816b0bfa 0x116093806b008a 0x11408e815f00a9 0xf8c4808387058e))) (q (q (w 0x13c34286830156 0x1bb41cf81df1226 0x1c8439b86a90dae 0x1b7c37182230e2e) (w 0x36c07186e90dce 0x2e3c2e480af0012 0x212a004c04d0002 0x2ecc44a40458392)) (q (w 0x405780ad0012 0x1a1a004c04d008a 0xb34307868902ce 0x2453080af0232) (w 0x26000804d008a 0x75c5ef879514c9 0x13615881130692 0x17da027c43103f9)))) (q (q (q (w 0x51202ac5971576 0xb345ef84e10622 0x260c056406b8002 0x130402a806b01c2) (w 0x183c30586530d1a 0xc383834d008a 0x4004821d0b96 0x2616e823c8003)) (q (w 0x21aa02ac90f10b5 0x92402280190406 0x4a413a86ae80d7 0x26004806a80eb) (w 0x6442640018002 0x1a9c03a40a990f2 0x7c0238211009a 0x21b43ce8d9f01c2))) (q (q (w 0xa9c0b680bd002a 0x5601b8883102a 0x273407c817b14c5 0x545c7880f003f) (w 0x3440840018002 0x40228015971e 0x6444d40018012 0x2ecc343400990aa)) (q (w 0x161443d88510552 0x2052000c0010b12 0x1c000404d8062 0x11d449782f88003) (w 0x258c13283b280eb 0x42c46380e301b6 0x12c00084bf1836 0x12c000847505f2))))) (q (q (q (q (w 0x298412088148003 0x35c5c780548157 0x400c84750482 0x48c0bd8810815b) (w 0x26344e680f9001a 0x405580af88ba 0x2e3c12440ab815a 0x6dc42d40ad88ea)) (q (w 0x41208303171e 0x12c05581ef031e 0x2ac0f7818f101e 0xecc4b140c98096) (w 0x42c46380e301b6 0x216442182151836 0x405580c905f2 0x1c9428e40018096))) (q (q (w 0x1aa4007892504aa 0xb9401b8223045a 0x23fc42f818101fa 0xc240268129024a) (w 0x85c23182cd03ea 0x23dc43681a5186e 0x21ec1218a6116ea 0x13600382b108ea)) (q (w 0x2e3c23a801f00d5 0x15200fc001009a 0x6845c788f701ae 0x6423a8001003e) (w 0x6c2026c815003f 0x2bc02640ab8006 0x2b440f401f803e 0x63c407401f803e)))) (q (q (q (w 0x2e3c00f804b03de 0x1340c78204809b 0x136025801f03de 0x7c026805f05f1) (w 0x348c43b405f8096 0x2b64a98d3f033e 0x614056830906d5 0x2d4419f878503ee)) (q (w 0x42c4638a8703e2 0x21640f780010c7a 0xbe4026804b003e 0x1e9a000c04b003e) (w 0xbcc00d818918d2 0x12c00f88590002 0x6026805f1142 0xac04581b10231))) (q (q (w 0xac412785c314e2 0x1b8c2e3804e803f 0x97c07e82750d5e 0x11c07d82410252) (w 0x1c0708b510302 0x15406b850e8057 0x7e0038019003e 0x25bc500843103cd)) (q (w 0x87c2c285870836 0x17b400f83cf0432 0x6ac1b0824a803f 0x9d413e851b0466) (w 0x1c5c7817b0366 0xe1c38c8a00808f 0x21bc56e8aed035a 0xf3c1e685850b0e)))))) (q (q (q (q (q (w 0xdc05e80470b06 0x2aa00fc019003e 0x14a023c0e1014a 0x11b406b80a50006) (w 0x205c22e85c3008e 0x1c9a001c001003e 0x29ec39d80570966 0x60457086dd0302)) (q (w 0x2f4409851b102e 0xa452c4047806e 0x269c5af807f05a6 0xdc0b680470f22) (w 0x1c000801f0006 0xe000801f047a 0xd40db802b0f2d 0x203c428863110b6))) (q (q (w 0x12c06880030002 0x11ac55088128007 0x40018d550136 0x3446aa880f08ba) (w 0xe001804b0002 0x11200fc0a110a1 0x12c00a802b81a2 0x12c015847500d6)) (q (w 0x11e00c8334802b 0x207a001c0030029 0x13600180158c62 0x13e447817b074d) (w 0x21a40068c6910b1 0x2fdc621803680a7 0x3442c80530f4e 0xc026800110d2)))) (q (q (q (w 0x13e266804e809b 0x4001804d0492 0x624634807680a7 0x14c434804b0036) (w 0xc02682491142 0xd7c48040018002 0x1c1c40b89ab06a6 0x8340bd8305072a)) (q (w 0x43268007171e 0x12e12680828007 0x1363d480190f2d 0xc11e800705b9) (w 0x258c13282828007 0x231c08580e301b6 0x7541588c1b1692 0x1aaa001c0030002))) (q (q (w 0x34943058a491182 0x14e00382b10f8a 0xda02ac2fd026d 0x14c0548057817a) (w 0x36c18989530356 0x9d409181d90542 0x1dc44ac834106be 0x1c158817b0206)) (q (w 0x285a029c8b30552 0xddc005882b03ba 0xa9c301400b826a 0x2c1898ad50b26) (w 0xdc2e0816d017a 0x12c44fc89e7084a 0x134c52c830506be 0x205c0bd873b054a))))) (q (q (q (q (w 0xc3268b0700a6 0x4029823d0002 0x13dc025400b8006 0x295c5c3871280a7) (w 0x329c0e7845501ae 0x5ec26683cd0d7e 0x42c4b181db0106 0x22fc012405f8562)) (q (w 0x22e18e8b5880ef 0x29c382834f02e1 0x73c28386af0f82 0x49c0118123073a) (w 0x2e2c2668221043e 0x20c082817b115e 0xc005805300be 0x3440740038002))) (q (q (w 0xc5c788110017 0x2e5c7800a80a7 0x6243cb83031269 0x9e4023885b0036) (w 0x14c11e80030002 0x23b45c3881280a7 0x1443b685d101ae 0x1d7c3548901073a)) (q (w 0x1f1437486e7081a 0xd341458ab500ee 0xde43088459068a 0x137c497861508aa) (w 0x4143268c4513e6 0x62400d40519832 0x29641087910143 0x11cc35883851879)))) (q (q (q (w 0x2042053c59501ae 0x29c43c40ab814a 0x292053c0d71406 0x2b6028881118d2) (w 0x306a057c10502c5 0x9c2064cb4914ea 0xe6c3cf822b0116 0x6c62c81890a8a)) (q (w 0x30c15880251692 0x1aba045c0db014e 0x25d40b38179039e 0x224400e40a7994e) (w 0x26ac2ce8ba50df6 0x36c045886104e2 0x2bc06480c3014e 0x304c3b88025068e))) (q (q (w 0x2b41588b49118e 0x760288c69020a 0x1e7c3cd83830541 0x30c5a480bd17ee) (w 0x2f41c1885c8117 0x30c04588610542 0xd1c05780c9014e 0x231c6098771004a)) (q (w 0xdc05582b11692 0x4146348051003a 0xe001800100a6 0x7619d8b770419) (w 0x96564807300c5 0xdc05e801d1056 0x1b14255822709a6 0x102439d84b102f6)))))))) (q (q (q (q (q (q (w 0x1c036401d94b2 0x2e3c40b8257003a 0x12ac2048024803b 0x134c52c806d0962) (w 0x7400140258e76 0x712005c0010016 0x348c28f85611366 0x20ec0cd8b73105e)) (q (w 0x20ac05e838f1326 0xb2456a401d8676 0x163c2e8824505b6 0x1c7c354875f073a) (w 0x262437386e9081a 0xd141a6828b156a 0x305c03b88bf08b2 0x31144f984df1832))) (q (q (w 0x4326801d020a 0x217200ec00b0006 0x2f4340876d16ee 0xd344c4840d0572) (w 0xdc45f847f068a 0x31a40128c19182e 0x193408289f309be 0x1b46c74025849a)) (q (w 0x745be824d004a 0x2e00180010016 0x6c0c4818b07b1 0x2c001800d10b6) (w 0x2b244898ce4803b 0x141428484d10e4e 0x2f240c986690b3e 0x2f405486c506be)))) (q (q (q (w 0x5ec00482ef0552 0x38c1f58bda8013 0xc64604817701ee 0x28ac0d383810b2a) (w 0xbbc154806c804b 0x262430789aa80a3 0x9e4028800880a7 0x2c0018001003a)) (q (w 0x41429e80a48013 0xcec0d38aa714a6 0x1e6c0c38778803b 0x41463487af00ae) (w 0x240018001003a 0x157c211401d8016 0x2843cd405185a2 0x62c00d406390f2))) (q (q (w 0x1de3d4876700db 0x48c26081730a25 0x280c22a80d708f6 0x18c4c9819b167a) (w 0x4202810518d2 0x7400580090006 0x21745ec8810803b 0xdc43580bd0512)) (q (w 0x7400580010106 0x10d2031c0030012 0x5ec28382e90e6e 0xf344198861099a) (w 0x4143d78063079e 0x18e00e80090006 0xf5c23080d702a5 0x25441b280510d82))))) (q (q (q (q (w 0x198c2b0851f0a6a 0x81c2194051871e 0x2c42e3860b07ce 0x3174408408b8e06) (w 0x21742f6805110be 0x1ebc3bb8185004a 0x20c6348799020a 0x147c04681c480a3)) (q (w 0x7ea046c38f0ac2 0x5da052c78919c6 0x1aac35087370116 0x73c0ae80c68117) (w 0x294162808b08b2 0x48c092807105aa 0x1ebc04180530b1e 0x14e186810516d6))) (q (q (w 0x36c1648be10115 0x23442f805301c6 0x1ddc0c280510612 0x1ebc5b5879910ba) (w 0x940828c690106 0x18c004801d0002 0xd3c0b740258006 0x21ec097809d00be)) (q (w 0x23436587090d7a 0x1b140c2800f0d3e 0x13fc3cf877d19fe 0x2d427c83090862) (w 0x28bc55282f70c72 0x161c41988611556 0xf3c110821f07a2 0x198c01285830b12)))) (q (q (q (w 0x2c004801d0002 0x562000c00300c6 0x1cc402d4003811e 0x428f838f0ac2) (w 0x2e04d88588013 0x207c4a7800903dd 0x2c23a8021017a 0x1a6c40f400f8002)) (q (w 0x445084750042 0x7342308016803b 0x1cc45138785170e 0x15840cf823f0386) (w 0x740f7851f1a46 0x2264008838f001e 0x2c23a8021017a 0x1ec1e1400b8002))) (q (q (w 0xe3c14d82fd075a 0x66415d400f8002 0x6ec17e893d0aba 0x2eba00ec0010016) (w 0x3cc03c87770222 0x2e8c1c7829b01ae 0x96000800d16ca 0x1dba028c01d04d6)) (q (w 0x35c03c802519ce 0x2d945d1838f0536 0x7600e80510002 0x9600e863105f1) (w 0x34401282d710b5 0x114000801d0016 0xaac00580d1003a 0x76506800b8002)))))) (q (q (q (q (q (w 0x230c68281c119f9 0x2e00e800b0002 0xbf44c9819b00b5 0x4b200ec001071e) (w 0x2152012c457095e 0xd6a028c0bd001e 0x154007859310a2 0x6ec003800b0b86)) (q (w 0xbf409840538002 0x6ec2918053001e 0x3a2007c00100a2 0x5ec35c80d70332) (w 0xbf449e86290002 0x40dd800f04f2 0x24c07680e8801f 0x40cc803e80a3))) (q (q (w 0xbac06b814c80a7 0x82c03481cb12ea 0x6ec16c82a70426 0x16e00081990216) (w 0x28f44b285b11785 0x42c19384cb053a 0x35c0c18ca680bf 0xbf413982590ece)) (q (w 0x6ec0298199071e 0xf740f940638002 0x37c0938b5301b2 0x60425a83a91ac6) (w 0x408580070cc6 0x3c005806300e3 0x1941e0400f80ae 0x2242de807f07ee)))) (q (q (q (w 0x24f4314819901e2 0xe3c17e80551a46 0x17b40dd800b0cc6 0x3e02b800f0002) (w 0x3c05e800d10a9 0x15402d801c80ab 0xe943b84055801e 0x3a406682af052e)) (q (w 0x1ae403480d7036a 0x40cc817501d6 0x1542f6801c80b7 0x4028400f801e) (w 0x2fac14a8a9080a3 0x1c74350845917fa 0xd4202ac10b000e 0x41a031c00701aa))) (q (q (w 0x184c36f82eb0e36 0x153c2a4859d081a 0x170c1a1834906b6 0x214442781d3116a) (w 0x18c40314065800e 0x18e005805700ca 0xe5401180bf1861 0x1c0818d3106be)) (q (w 0x74c154819506a6 0x1b413c40658016 0x26c42d877500ca 0x1ea2032c1d307be) (w 0x11c5b2818101e6 0x9e203cc0010032 0x1e442d801b02f6 0x18c121806502e6))))) (q (w 0x198c004406380ae 0x18c00580570bda 0x14046874063801e 0x2594265824d087a) (w 0x193408584f70532 0xcb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,6936754982421794029713),(2,1026874047126208553),(3,67),(4,138554573119717),(5,1876092),(6,1843415),(7,15368380456),(8,9298122884633263546420),(9,1148541612386820148),(10,138546988941409),(11,9798992004),(12,2089175),(13,17114603680),(14,131956765106216),(15,117656066662507),(16,9298122851647712821288),(17,2147663877),(18,68725584355357),(19,855787295104991272),(20,127556637491281),(21,1139528361791397984),(22,309517049934652090946167545877),(24,16980385847),(25,8560118009300832550952),(26,117656200806486),(27,1966192),(28,163423802734129352690551111686),(29,77077913376038259933241399),(30,2039920),(31,101166076895284),(32,17047003262),(34,117656066457686),(35,14429438048),(36,314474553079809161883411824695),(37,1008876143908757591),(38,85770363387932),(39,1134975282731294807),(40,12349374611),(41,11007139880),(42,14647106637932286492676),(43,1876080),(44,1008923972798693431),(45,90163644792861),(47,38388006967742993730560040),(49,15368634423),(50,2576175535504770962805169756495913),(53,69277554835542),(54,17114603665),(56,4612194978517433638941),(58,69827310854231),(59,1013395686521274384),(61,9195020328),(62,1143994579432841342),(63,9799016488),(64,9731907624),(65,68726591070295),(72,14429691956),(74,1148549861475516536),(75,70126220505419381507285014),(76,57732664967686053453430916),(77,1876183),(79,17047216301),(80,17114603677),(84,125352782102614),(89,172884213875445636570758292993493569060908),(91,12483674284),(92,9408920468511134417086),(94,1974501),(96,68726255132717),(98,1148557009845149816),(101,20771479608898340252760901056452689949),(102,12685000756),(104,16979533911),(105,95118829191208),(110,572025879065714767),(114,12483698728),(115,1753111),(117,3691225096),(118,10000425012),(119,6936777500419930759220),(121,10537312308),(122,10000310324),(127,17614238573116593933007789571059007492),(132,4685936918815998140438),(134,391847256132943900),(135,1148550411634606176),(138,1753239),(139,16711614588),(141,1112490274037334068),(143,391843406298644488),(149,846777896961998900),(153,14161658060),(156,1204276),(157,122607560253492),(159,2515281263461055152095204502405148),(160,855785095008755764),(161,563012082002665501),(163,2150098843603716459575852614696964),(165,77077913376015167639650356),(171,846774597487591476),(178,9150233644884560715863),(179,6375858196),(182,16175145000),(190,631424986976108392359537361068),(202,30239321489415),(203,72543961901050404488642620),(204,12415565864),(206,69827377741871),(212,1139542662422175796),(215,10773132750418941878276),(218,846777896022474804),(220,90718635196456),(223,140200551784488),(224,103916265185332),(227,1026915284114505769),(228,123709420437590),(234,68725987008566),(241,495452587550908438),(242,96218475716648),(244,127004801294376),(245,2039848),(249,1260136399559208892119734373530681077569470468),(251,963856090486743068),(252,1139543209225224244),(255,9408947487359112798260),(256,22541464928273),(260,6789194543930004275240),(263,7010609525905182302248),(269,1026940575633997924),(274,1148545463832141990),(275,3911115110478942609412),(279,463924093772029993),(280,1143983582907146327),(283,136354542354552),(285,1139511872741081140),(286,8456421430),(297,9150287690829337993303),(298,69825297080375),(302,4686036002956274024477),(304,55528558764037),(305,1076416939481702422),(307,12550823988),(316,123153758814294),(317,7748299112429923377188),(319,1035951067986968663),(322,53332421566486),(329,11879686184),(331,11879702568),(332,572017632325853206),(335,72846340749789057327202344),(337,139099899265076),(338,69827377815599),(339,16174686248),(340,8456593494),(350,140203907670241),(351,144295842390978568464424461939687890878493),(352,1071984270166253608),(353,15944395137032),(361,118210855846020),(363,17114832948),(367,16980590644),(368,1148521270885056672),(369,1013414382112317480),(376,1112492474402897972),(377,1008874494372872279),(378,55616048501530842670792756),(380,117656066662454),(381,33539064520726),(399,55529901105197),(400,1085468676407230504),(401,119687567099314086233686020),(406,4685981958111478079543),(407,139100570230836),(408,563017030543646797),(412,7181492262),(426,47830903529491),(427,15638257704),(428,3911115110478942609445),(429,38388006967750141965844546),(430,9150620954452179066916),(438,8523726903),(442,136905707946024),(452,178127595151364),(456,6789194543928124440613),(457,103366442246196),(458,62128917176352),(465,1468229558850871302),(468,62128917159965),(489,15053020595190753755202),(494,47832446869511),(495,62125158744081),(506,8560329701575210754183),(523,563012082741321796),(534,12349120564),(547,14094147636),(594,14698111124),(595,138003609215111),(604,172884213875445636268416117091897860112430),(627,2535581006945450578922960612229140),(640,563017030140936269),(641,4685936918815998140457),(647,6510010388),(656,15436906723),(683,33854018585800178959499308),(686,16980090932),(704,56630687752199),(709,8523276338),(726,38388006967747942472499229),(745,47832447131665),(761,1010196855158174857030407831584),(767,9408303396185937616918),(792,8523620407),(811,22542136090629),(819,563012082607030340),(832,33854018585804027250196524),(846,8523276326),(853,1842008532686258180),(856,666601471911698492),(865,15089787958355189424134),(874,3350821),(883,1819512527466643500),(887,1144011620587798544),(911,3318087),(921,38388006936217796809031732),(924,508963389520404559),(927,16711622708),(940,572025878931587117),(942,41875570502412424723940900721327005737),(950,68727664648261),(982,17114325164),(983,2751643665),(1017,12684861492),(1024,68726724984891),(1050,1906761924259398075710938697220100),(1051,1010193228122421062063626649629),(1086,1148550411634393254),(1096,62129655373895),(1098,8523595835),(1107,69827377741886),(1108,69827377741879),(1110,69825095983126),(1111,6510272582),(1116,138003139313814),(1136,127008023134358),(1139,1720525),(1141,69825297096763),(1143,16712081592),(1144,436900846203625504),(1145,1679508),(1150,136901546721366),(1152,262470492037476332793191841836),(1164,463918595073040425),(1171,1148541614736162970),(1172,17114800312),(1175,8523538487),(1190,68726255394893),(1191,572013783363805225),(1200,572019281593229374),(1202,572010484829044791),(1204,62128917299217),(1213,56629010030633),(1217,15503966423),(1223,138553766846531),(1236,563017031214735452),(1251,14610330271413866733609),(1261,8523636823),(1263,69827377684535),(1267,69827377872990),(1278,68726725247027),(1285,69827377856604),(1286,16913473660),(1287,463926289976598566),(1292,68725987008541),(1296,68725987065885),(1299,62125158727697),(1305,563009333827960868),(1308,16980566204),(1310,572025878663061566),(1314,1466516),(1317,572025879736918076),(1331,8523595831),(1342,119989097627480888594112530),(1347,436896996302069777),(1354,68726725288027),(1356,68725986951197),(1364,32038784983802034472189980),(1370,6308945990),(1379,262472305868950137102397882384),(1386,69827377856572),(1389,56631627227183),(1390,59380540940324),(1398,59380540940356),(1407,56631426162767),(1410,140202431144134),(1415,631425591254555267487008948396),(1432,17114833053),(1434,572019281391935567),(1445,1720453),(1472,17114800369),(1476,2040039),(1483,1108003719927357575),(1486,572025879736934487),(1492,98531217871284160153518086),(1505,51682885427238),(1531,16175079581),(1534,47832447107091),(1538,9408884439712303276198),(1540,563012082606833700),(1547,8523726935),(1548,745559),(1565,572024230469533775),(1569,69826572509271),(1570,8523538514),(1577,309519165997544756919495245870),(1595,1761413),(1615,572024230469533743),(1625,262474421489161483201370275844),(1628,508963389318815791),(1630,62129655373872),(1637,97314363261008),(1663,47831507533831),(1665,418872699906048006),(1666,16980582584),(1669,38387564236863727164506116),(1688,6509740052),(1713,436896996301971476),(1718,16712122609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x20d203cc92f00c5 0x133469881950046 0x4085800702f6 0x18c038800f0113) (w 0xe2045c0570016 0x2ff417681670002 0x1c0e985811786 0x28442f40398216)) (q (w 0xe400488850f3a 0x2362f6800b0cc6 0x314c65984b713f9 0xe6c0ba8c190cae) (w 0x2ff417585c7056e 0x74c48c81e30672 0x1dea049c10b000e 0x276442885f00da))) (q (q (w 0x42c33187af0012 0x2c04680930bda 0x15c03c80630116 0x4009400f801e) (w 0x3c04d880e8027 0x33fc07f84e680af 0x60451083a90cae 0x15c0ea800a80c7)) (q (w 0x7203cc00f1022 0x206a00ec079017a 0x2f400488151886 0x1dba004c00b0cc6) (w 0x6c082818b0f5e 0x1e400780091042 0x20a004c057003a 0x4223400b8f3e)))) (q (q (q (w 0x76000812a801f 0x55a02bc0010e7d 0x40da40798002 0x23600080f28117) (w 0x702049c00101d9 0x407a409b8002 0x29600081ae8143 0x1572053c00104cd)) (q (w 0x406640ab8002 0x2be0008140815b 0x12058c00105ad 0x404840058002) (w 0x2d600082de8123 0xbd205ec00105e1 0x455440bf8002 0x31e00082a28187))) (q (q (w 0x4e2064c0010351 0x41c940cd8002 0x3560008732819f 0x7e206dc00103e5) (w 0x400840df8002 0x386000832e8023 0x1fca071c0010859 0x406540e98002)) (q (w 0x3b600081fe8197 0x662078c0010235 0x411d40f38002 0x3de00081b881eb) (w 0x82069c00101a5 0x401340218002 0xfe000803e804f 0xa7a07dc0010295))))) (q (q (q (q (w 0x407740fd8002 0x6000813a81df 0x227200ec0e90039 0xa1c37340ff941a) (w 0x6fc1b84101851a 0x41e074818905c6 0x24e04980a1002d 0x33c16988b90169)) (q (w 0x44663b80f30156 0xa02089c0f30641 0x13cc05b8421052e 0x2d432d865d094e) (w 0xa4c06982088233 0x17408c411b81e6 0x5c08880610236 0x2ac067807f18ee))) (q (q (w 0xa9c013405d81e6 0x3dc04541198156 0x44a08dc01701ef 0x1b0a08ec07b03ca) (w 0x25844b4883704de 0x5ec26981710d1a 0xdc31888170f22 0x3e4030833f0226)) (q (w 0x5c088805d0086 0x1c33f8c7700fe 0x3cc05580cf01c2 0x28407b4015802a) (w 0x2443c84043802e 0x134c12e405d8c62 0x17602e8631102e 0x52030c0cf0235)))) (q (q (q (w 0x35c07a401580ba 0x5d42c58123055e 0x3cc07087990206 0x23400e405d9022) (w 0x21940348112803b 0x743cc85ad01d6 0x162c34e82af0396 0x2174430882701e6)) (q (w 0x33c02140918012 0x17404888688087 0x1400ac0151022 0x260c42f405d8012) (w 0xd2c533897b0982 0x174408801500ba 0x17046658032802b 0x1ec1ab82c103d2))) (q (q (w 0x203c00a805880bb 0x47405b4015802a 0x7403080d3014e 0x3cc046805301d2) (w 0xcc13b80c680b3 0x19fc0b68081013e 0x18608c82a701e6 0x632040c0090009)) (q (w 0x18607980df00c2 0x184048c0211139 0x16600a847500b2 0x2202030c94f1105) (w 0x42c03080d10212 0x1842b2809680c3 0x2072030c4cb0216 0x164030809785f2)))))) (q (q (q (q (q (w 0x16600a8475006e 0x52008c0111139 0x12c02c4061925e 0x204a025c03d002a) (w 0x276c3ac40598012 0x2a5447585011202 0x279c13685851496 0x132c4c78c3b114e)) (q (w 0x242ca864d0cc6 0x39432e80b4813f 0x3cc1ab807b0066 0x10c196888103d2) (w 0x25c06880f30156 0x12c00a84750122 0x2ac51c83748067 0x3cc19688830123))) (q (q (w 0x24440f40a19712 0x5401980a101e6 0x40413040338096 0x7441d18d0b0e3e) (w 0x259423d8255166a 0x140c26582991786 0x2460c083550216 0x5423a8061012d)) (q (w 0x324048879c8143 0x140c436888310f6 0x2845c480330bda 0xce00480150096) (w 0x15c0198d05103d 0x12c02f80338142 0x1724032405f802a 0x21bc06a80490956)))) (q (q (q (w 0x2428180070996 0x18443ac80b28093 0x11ec5058c3b0b0a 0x165432684cb13ce) (w 0x17c51e83430092 0x12c019810b000e 0x27c02c4049802a 0xcc02580150092)) (q (w 0x6540118054802b 0x18440840338216 0x1260068015802a 0x204c4978009109a) (w 0xcc4480404b8012 0x184c15b87590d02 0x161427084d904d2 0xdb4454869d0b16))) (q (q (w 0x114326804b000e 0x203c024801509ee 0xac00840558092 0x152015c47509ee) (w 0x22544804059925e 0x16440b84df054a 0x146c19880dd0eb2 0x12c45680070c9a)) (q (w 0x161460b405f80aa 0x22540ce855680c3 0x15426f8c17156a 0x194308875880cb) (w 0x16440e4065988a 0x24603a805480b3 0x3bc03c8251038d 0x41402f806480f3))))) (q (q (q (q (w 0x56202ac0550096 0x17e004808d00f2 0x15602c80550121 0x166236809b0cf1) (w 0x152032c8e70eb9 0xac11b4055807a 0x5402481c88057 0x10c1ab82c080f3)) (q (w 0x18ac007409181e6 0x1e5c0c4809100be 0x17042e185ad109e 0x5456a835b0612) (w 0x21342ca88511046 0x2403c80550092 0xc7a024c075001f 0x16b425c80c30eda))) (q (q (w 0x327c61d801509ee 0x15402485950c9a 0x1e6030800e80eb 0x42c45682fb00e9) (w 0x12402a859515aa 0x24440a4075801e 0xd6c2e085c300ea 0x165456a830900f2)) (q (w 0x1c02480550096 0x3c4ef88128097 0x1d203cc0090092 0x3c03c800700c2) (w 0x624522805e80c3 0x16b43c88075811a 0x292c1848061102e 0x54003804b00f2)))) (q (q (q (w 0x3a024c04900aa 0xc407f404b93be 0x1d200ac049002a 0x12c00a403181d2) (w 0x20545ce8116802b 0x5440e8b8900ae 0x3e024800f00aa 0x11b200ac0d901b5)) (q (w 0xe6443e40498126 0x13045e1847f0396 0x204201dc10b0076 0x23bc44d404b8106) (w 0x16c3d44055801e 0x3c410804100a6 0x1ce41ac8adc80b7 0x1eb2030c595082e))) (q (q (w 0x10c013807b01fa 0xa9c079816d01f6 0x42013c03700b6 0x3cc02d80190162) (w 0xe540168c088023 0x67c05f817b0a1e 0xaa40798053011a 0x3c0548595152a)) (q (w 0x109c1ac402d8012 0x12d454c86671466 0x2a54016804d0752 0x8f415480110b2a) (w 0x2400780270152 0x2443780828023 0x18ac0cf827a805b 0x3cc00e8053011a))))))) (q (q (q (q (q (q (w 0x2e038800a803b 0x28cc36a802f0149 0x12d42f986670286 0x2c40b87910302) (w 0x840168595003a 0x16c00c801101a2 0xe42005c027000e 0x2b74072807b172e)) (q (w 0x148444080ed0092 0x165431b845d01e6 0x21d402d80c5113a 0xfd404940118012) (w 0x23841d58b0508da 0x16c008845d06ae 0xb6058889c8023 0x83c0b2404380b6))) (q (q (w 0x3a402980d30f5a 0x10c12980f300b6 0x9c005801110ae 0x460a180ca8017) (w 0x2b74184819f0115 0x1ac2021c5950d62 0x12606b80bf0292 0x41c010801d10b9)) (q (w 0x3cc02d80191662 0x5240cb401d8012 0x35c06c80bf1a06 0x17b4093812307ba) (w 0x9e4179885d0216 0x1e640ba800f0012 0x9c00e80f31022 0xac02240218016)))) (q (q (q (w 0x2bfc2e285f68057 0x4425784b7044e 0x2bb456e8cb9005e 0x172017c5950a36) (w 0x5c03f83af0052 0x5e1ab80e3019a 0xaa4026802f109e 0x3cc00c80a9047a)) (q (w 0xfca014c009001e 0x166c25b8087085e 0x4cc2528926805f 0xbc1e984030436) (w 0x23cc35587170712 0xf7406b80d9004a 0x5fc093812300de 0x204c3cd87790216))) (q (q (w 0xbe004800710de 0x18465c84b70021 0x224424040458a36 0x11ac113845509ba) (w 0x112029c385096e 0x30140514045804a 0x7a41d7822500ce 0x19e32789a880bb)) (q (w 0x23cc02180b90f39 0x434091833f01ae 0x4c2f6876702f2 0x12409140438216) (w 0x42c021801b02e6 0x3cc0098029005e 0x4456d85fc8087 0x105c0308053085e))))) (q (q (q (q (w 0x2052008c0250b2a 0x4840378011002e 0x1dbc0bf81050092 0xbc02188170f22) (w 0x84009802b0052 0x9c00580f3003a 0x2002008c05b0032 0x12bc0334017861e)) (q (w 0x20744458044803b 0x41c3d2800d10ae 0x219c11b805b01e6 0x9c00888750016) (w 0xd5c02e40218012 0x84440402580f6 0x25408a8093004a 0x4c01385ed001a))) (q (q (w 0x16c079800b10ce 0x2282005c1eb0022 0x1444980d10106 0x46004800b001e) (w 0x3c008803d113d 0x30404282468023 0x2ec2d081a3062e 0x1bbc03483230316)) (q (w 0x3ac32b80330f0e 0x2fdc3d481750f5e 0x113443c88930462 0x216c410810b1136) (w 0x24007800b001a 0x187402c80648027 0x35b42bb88850c32 0x4c44f8b8900aa)))) (q (q (q (w 0x226c22688791042 0x24005801110d6 0x23c409f4011801e 0x223c0bd84cd115e) (w 0x86117827e8027 0x2400580050aca 0x9401d8020804b 0x1c08582850026)) (q (w 0x2c09e800501a2 0x20c04b40218012 0x1431e8021102e 0x86004800b0032) (w 0x13340278ba9115d 0x1aac390800b19fe 0x195c6b18cff01b2 0x2c00287a70302))) (q (q (w 0x98c3ce40278012 0x1144156803b0c0e 0x2a1c0858767004a 0x1c00280d1004e) (w 0x9c50c80090016 0x8400280d1000e 0x96004800b0022 0x253420384c3057d)) (q (w 0x1e440c08a991442 0x9440b8813012e 0x18f400380050042 0x2400580110032) (w 0x43c2ff885e8043 0x84408884b0216 0xdc00580110032 0x86040800a8033)))))) (q (q (q (q (q (w 0x614156800305c1 0x3a40468a870f06 0x2c3a001cb810016 0x68c1ae80090aca) (w 0x21d433182390b42 0x222c19180090016 0x2c3c182ad0216 0x48c06c8a7d005a)) (q (w 0x6040858a870046 0x445c080030f4a 0x207401080070016 0x6401b80111702) (w 0x219c5c088648007 0xe00880190006 0xc8a00cc073023d 0x1de43be81d3141e))) (q (q (w 0x13dc15e818b013a 0x3c004800b0036 0x840c5876e8043 0x1cc03b80d914fa) (w 0x39c09181270046 0x6c0b98bf7000e 0xd4007800b001a 0xc0068011006e)) (q (w 0x240544003801e 0x1413c4011801e 0x160058009001e 0x42c14280070025) (w 0x52009c475012e 0x358c32b83a919fe 0x34417980130302 0x25c0038003003e)))) (q (q (q (w 0x4e005800508ea 0x3c009802d113d 0x224c041886a8027 0x217200ac00f000a) (w 0x24002886f0106 0x86044800a803f 0x2b1a011c5d30015 0x165465e85fd129a)) (q (w 0x43d6817c804b 0x17c0478625014e 0x1ddc0c2815502b2 0x3a442f86350046) (w 0x843cc8039011a 0x2c0098015000a 0x2c03982c28003 0xcc4e38024802b))) (q (q (w 0x165400b8175003a 0x76005810b002a 0x7c000807110c2 0x140098003000e) (w 0x440b804a8003 0x2a000c0050026 0x1b43c2400580c6 0xc408581f7002a)) (q (w 0x11d40688231012e 0x2c00084f700d6 0x3640a34013801e 0x8041ef82610346) (w 0x62c3ba828f144e 0x11c42d801b0206 0xaa400884f70006 0x2c0008031009a))))) (q (q (q (q (w 0x16540268017001e 0xc008823d0062 0x2c00980070002 0x62c0174011801e) (w 0xc43c80310036 0x2c00880130002 0x1ea2004c00f0012 0x5e007800b0062)) (q (w 0xc43c8802300ed 0x2c00780110002 0x224c00e8820803f 0x7c003800109ee) (w 0x4c00180090022 0x1df400e4021801e 0x62c08280150ede 0x8400384f70036))) (q (q (w 0xc0008009003e 0x802003c0110026 0x62c06b8783020a 0x3442b801b012a) (w 0xc2f68001113e 0x6007800b000e 0x3c000805711f9 0x15c68288a0800f)) (q (w 0xc002800f0002 0x1c43588471126 0x15c020803f0f52 0x24a2001c00f0002) (w 0x1e1a002c00100ae 0x3c406b88210032 0x5d402080570c8a 0xc00b80070002)))) (q (w 0x1e007800b000a 0x62c03e8099015d 0x2f45a580ad000e 0xfc02886450c3a) (w 0x15c00280410006 0xf0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h52 h58 h59 h64 h79 h91 h96 h100 h106 h108 h110 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4045,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1957 u110 110),(R Z2907 u128 128)⟩,⟨⟨(R u100 Z186 100),Z4151,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1180,(R (R Z2196 u59 59) u171 171),Z3225⟩,⟨(R u15 (R u12 Z517 12) 15),(R u21 Z1462 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3603⟩,⟨(R u12 Z790 12),(R u101 (R u65 Z1703 65) 101),Z2700,Z3914⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4064 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1057 21),(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨Z336,Z4167,Z336,Z336⟩,Z1221,(R u101 Z2316 101),Z3321⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u96 Z1530 96),Z2537,Z3651⟩,⟨Z894,(R Z1787 u36 36),Z2771,Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4098,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),Z2047,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨(R u1 Z411 1),(R Z1282 u91 91),Z2382,Z3386⟩,⟨Z678,(R u15 Z1565 15),Z2607,Z3746⟩,⟨Z927,(R u100 Z1867 100),Z2806,Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1132 21),(R u121 (R u106 Z2100 106) 121),(R u121 Z3144 121)⟩,⟨(R u12 Z471 12),(R Z1339 u122 122),(R u15 Z2402 15),Z3519⟩,⟨(R u15 Z733 15),(R u96 Z1643 96),(R u100 Z2676 100),Z3854⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),Z2842,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1036,(R u37 Z1961 37),(R Z2911 u128 128)⟩,⟨⟨Z265,Z4155,Z265,Z265⟩,Z1192,(R Z2219 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z521 12),Z1500,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u96 Z819 96),(R (R Z1736 u36 36) u42 42),(R u37 (R u21 Z2720 21) 37),Z3941⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4086,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1062 85),Z2020,(R u121 Z2943 121)⟩,⟨Z370,(R u96 Z1226 96),(R Z2325 u110 110),Z3325⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u96 Z1537 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3666⟩,⟨Z899,(R u100 Z1798 100),Z2791,Z3960⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),Z2051,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨(R u65 Z434 65),Z1305,Z2387,Z3417⟩,⟨Z690,Z1571,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3773⟩,⟨Z934,(R u37 Z1873 37),Z2814,Z4010⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,(R u21 Z1142 21),(R u106 Z2152 106),Z3178⟩,⟨Z491,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2414,Z3525⟩,⟨(R (R u15 Z745 15) u143 143),(R (R u96 Z1654 96) u128 128),(R u100 Z2681 100),Z3899⟩,⟨Z972,(R u37 Z1908 37),Z2855,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4056 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1040,(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨⟨Z288,Z4159,Z288,Z288⟩,(R Z1203 u32 32),Z2276,(R Z3259 u128 128)⟩,⟨Z532,Z1517,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 (R u100 Z1753 100) 106),(R u101 (R u85 Z2746 85) 101),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),Z2031,(R u121 Z3027 121)⟩,⟨(R Z376 u136 136),(R u57 Z1239 57),Z2343,Z3352⟩,⟨Z651,(R u96 Z1541 96),Z2579,Z3690⟩,⟨Z906,Z1808,Z2795,(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u100 Z2056 100),(R u57 Z3112 57)⟩,⟨(R u65 Z443 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u15 Z2391 15),Z3491⟩,⟨Z709,(R u96 Z1583 96),Z2641,Z3813⟩,⟨Z944,(R u37 Z1885 37),Z2829,Z4015⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4143,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z1154 u151 151),(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u106 Z503 106),(R u96 Z1433 96),(R Z2430 u79 79),Z3548⟩,⟨(R (R u15 Z749 15) u143 143),(R (R u96 Z1658 96) u128 128),Z2686,Z3904⟩,⟨Z989,(R u37 Z1914 37),Z2863,(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4060 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1048 21),(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨⟨(R Z298 u69 69),Z4163,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1215,(R u37 Z2285 37),Z3263⟩,⟨(R u12 Z566 12),(R Z1521 u32 32),Z2488,Z3642⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,Z2766,Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u100 Z2043 100),(R u121 Z3039 121)⟩,⟨Z404,(R u57 Z1251 57),(R Z2351 u42 42),Z3376⟩,⟨(R Z669 u69 69),Z1545,(R Z2591 u122 122),Z3697⟩,⟨Z923,(R u100 Z1857 100),Z2801,Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨(R u12 Z460 12),Z1328,(R u15 Z2398 15),Z3501⟩,⟨(R Z723 u110 110),(R u96 Z1635 96),Z2645,Z3821⟩,⟨Z954,(R u101 Z1892 101),Z2838,Z4020⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4147,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1167 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z512,(R u21 Z1449 21),Z2437,Z3557⟩,⟨(R u15 (R u12 Z782 12) 15),(R u37 (R u1 Z1677 1) 37),Z2691,Z3910⟩,⟨Z1001,(R u101 Z1935 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4046,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,Z1958,Z2908⟩,⟨⟨(R Z188 u76 76),Z4152,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1182,Z2215,Z3226⟩,⟨(R u15 (R u12 Z518 12) 15),(R u85 Z1475 85),(R (R Z2457 u44 44) u176 176),Z3604⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3915⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R u121 Z2940 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R u96 Z1222 96),(R u101 Z2317 101),Z3322⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1532,Z2541,Z3661⟩,⟨Z896,(R Z1788 u36 36),Z2777,Z3957⟩⟩,⟨⟨⟨Z88,Z4099,Z88,Z88⟩,(R u21 Z1083 21),(R u100 Z2048 100),(R (R Z3100 u122 122) u128 128)⟩,⟨(R u1 Z415 1),Z1288,Z2383,Z3390⟩,⟨Z683,Z1566,Z2610,Z3749⟩,⟨Z929,(R (R u100 Z1868 100) u108 108),Z2811,Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u121 Z2102 121),Z3158⟩,⟨(R u12 Z473 12),(R Z1340 u122 122),Z2409,Z3521⟩,⟨(R u15 Z734 15),(R u96 Z1644 96),Z2678,Z3866⟩,⟨Z962,Z1905,Z2849,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4051 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1037,(R u37 Z1962 37),(R u57 Z2923 57)⟩,⟨⟨(R Z272 u5 5),Z4156,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1194,(R Z2220 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z522 12),Z1506,Z2470,Z3613⟩,⟨(R u96 Z823 96),(R u106 (R u100 Z1749 100) 106),(R u101 (R u85 Z2736 85) 101),Z3942⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4087,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),Z2025,(R u121 Z2944 121)⟩,⟨Z372,Z1227,Z2332,Z3327⟩,⟨Z618,(R u96 Z1538 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3668⟩,⟨Z901,(R u100 Z1799 100),Z2792,Z3982⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),Z2052,Z3105⟩,⟨(R u65 Z437 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2388,Z3446⟩,⟨(R Z694 u142 142),(R u15 Z1572 15),(R (R Z2617 u52 52) u179 179),Z3774⟩,⟨Z936,(R u37 Z1875 37),Z2815,Z4012⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4140,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1143 21),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z492 106),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2416,Z3545⟩,⟨(R (R u15 Z746 15) u143 143),(R (R u96 Z1655 96) u128 128),(R u100 Z2683 100),Z3900⟩,⟨Z981,(R u37 Z1910 37),Z2856,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4057 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨⟨Z293,Z4160,Z293,Z293⟩,(R Z1204 u32 32),(R u37 Z2278 37),(R Z3260 u128 128)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1518,(R (R Z2485 u110 110) u128 128),Z3637⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1754 100),Z2753,Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4091,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1069 85),(R Z2033 u36 36),(R u121 Z3028 121)⟩,⟨(R Z378 u136 136),(R u57 Z1242 57),Z2344,Z3357⟩,⟨(R (R Z665 u69 69) u79 79),(R u96 Z1542 96),Z2583,Z3691⟩,⟨Z908,Z1811,Z2796,Z3989⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),Z2057,(R u57 Z3117 57)⟩,⟨(R u65 Z446 65),Z1317,(R u15 Z2392 15),Z3495⟩,⟨(R Z719 u110 110),(R u96 Z1588 96),Z2642,Z3817⟩,⟨Z945,(R u37 (R Z1888 u5 5) 37),Z2830,Z4016⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4144,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1156 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z504 106),(R u96 Z1438 96),(R Z2432 u79 79),Z3550⟩,⟨Z777,Z1659,(R u100 Z2687 100),Z3905⟩,⟨Z990,(R Z1931 u166 166),Z2869,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4061 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1049 21),(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨⟨(R u15 Z309 15),Z4164,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u96 Z1216 96),(R u37 Z2287 37),Z3317⟩,⟨(R u12 Z570 12),(R Z1524 u32 32),(R u57 Z2490 57),Z3644⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,Z2767,Z3953⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R u100 Z2044 100),(R Z3050 u91 91)⟩,⟨Z405,Z1256,(R Z2352 u42 42),Z3382⟩,⟨(R (R Z670 u69 69) u79 79),Z1546,(R Z2592 u122 122),Z3703⟩,⟨Z924,(R u100 Z1860 100),Z2802,Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R Z2086 u42 42),(R u121 Z3137 121)⟩,⟨(R u12 Z462 12),(R Z1336 u122 122),Z2399,Z3503⟩,⟨(R u15 Z727 15),(R u96 Z1637 96),Z2646,Z3823⟩,⟨Z956,(R u101 Z1895 101),Z2839,Z4021⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4148,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1168 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u21 Z1452 21),Z2439,Z3598⟩,⟨(R u15 (R u12 Z784 12) 15),(R u37 (R u1 Z1678 1) 37),(R u100 Z2692 100),Z3911⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4047,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1024,(R u37 Z1959 37),(R Z2909 u128 128)⟩,⟨⟨Z247,Z4153,Z247,Z247⟩,Z1188,(R Z2217 u108 108),Z3231⟩,⟨(R u15 (R u12 Z519 12) 15),(R u85 Z1481 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u96 Z817 96),Z1712,(R u37 (R u21 Z2716 21) 37),Z3916⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),Z2011,(R u121 Z2941 121)⟩,⟨Z353,(R u96 Z1223 96),(R u101 Z2320 101),Z3323⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1533,Z2548,Z3663⟩,⟨Z897,(R u100 Z1796 100),Z2778,Z3958⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4100,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1085 21),(R u100 Z2049 100),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨(R u1 Z421 1),Z1293,Z2385,Z3412⟩,⟨Z684,(R u15 Z1569 15),Z2613,Z3756⟩,⟨Z930,(R (R u100 Z1869 100) u108 108),Z2812,Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R u121 Z2106 121),Z3166⟩,⟨Z476,Z1358,Z2411,Z3522⟩,⟨(R u15 Z736 15),(R u96 Z1646 96),(R u100 Z2679 100),Z3868⟩,⟨Z968,(R u37 Z1906 37),Z2850,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4052 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1038,(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z284,Z4157,Z284,Z284⟩,Z1195,(R Z2221 u108 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1507,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3632⟩,⟨(R (R Z825 u76 76) u79 79),(R u100 Z1750 100),(R u101 (R u85 Z2742 85) 101),Z3943⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1065 85),Z2026,(R (R u121 Z2945 121) u122 122)⟩,⟨Z373,(R u96 Z1228 96),Z2333,Z3328⟩,⟨(R u15 Z622 15),(R u96 Z1539 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3670⟩,⟨Z903,(R u100 Z1800 100),Z2793,Z3984⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4125,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1106 85),(R u100 Z2054 100),(R u57 Z3106 57)⟩,⟨(R u65 Z440 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u15 Z2389 15),Z3447⟩,⟨Z698,(R u15 Z1573 15),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3810⟩,⟨Z941,(R u37 Z1876 37),Z2823,Z4013⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4141,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1144 21),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z495 106),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2420,Z3546⟩,⟨(R (R u15 Z747 15) u143 143),(R (R u96 Z1656 96) u128 128),Z2684,Z3901⟩,⟨(R Z983 u91 91),(R u37 Z1911 37),Z2859,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4058 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨⟨(R Z295 u69 69),Z4161,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1206 u32 32),(R u37 Z2281 37),(R Z3261 u128 128)⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z1519,(R (R Z2486 u108 108) u128 128),Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1755 106),Z2764,Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),(R Z2034 u36 36),(R u121 Z3036 121)⟩,⟨Z400,(R u57 Z1245 57),Z2345,Z3359⟩,⟨(R (R Z666 u69 69) u79 79),Z1543,(R Z2588 u122 122),Z3694⟩,⟨Z920,Z1817,Z2797,Z3991⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4129,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1111 85),Z2064,(R u57 Z3118 57)⟩,⟨(R u65 Z450 65),Z1322,Z2394,Z3496⟩,⟨(R Z720 u110 110),(R (R Z1605 u79 79) u91 91),Z2643,Z3818⟩,⟨Z946,(R u101 Z1889 101),Z2832,Z4017⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4145,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1157 85),Z2170,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨(R u106 Z505 106),(R (R Z1444 u76 76) u91 91),(R Z2434 u79 79),Z3551⟩,⟨(R u15 (R u12 Z778 12) 15),(R u37 (R u1 Z1666 1) 37),(R u100 Z2689 100),Z3908⟩,⟨Z992,(R u101 Z1932 101),Z2875,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4062 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1050 21),(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨⟨(R Z323 u5 5),Z4165,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1217 96),(R u37 Z2294 37),Z3318⟩,⟨(R u12 Z576 12),(R u96 Z1527 96),Z2511,Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,Z2768,Z3954⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),Z2045,Z3052⟩,⟨Z406,(R u121 Z1268 121),(R Z2354 u42 42),Z3384⟩,⟨Z671,Z1551,(R Z2593 u122 122),Z3706⟩,⟨Z925,(R (R u100 Z1865 100) u108 108),Z2803,Z4000⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4133,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1130 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z3138 121)⟩,⟨Z465,(R Z1337 u122 122),(R u15 Z2400 15),Z3505⟩,⟨(R u15 Z728 15),(R u96 Z1638 96),Z2674,Z3824⟩,⟨Z957,(R u101 Z1896 101),Z2840,Z4024⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4149,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1169 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u12 Z515 12),(R u21 Z1456 21),Z2444,Z3601⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1692 65) 101),(R u100 Z2693 100),Z3912⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4048,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1028,(R u37 Z1960 37),(R Z2910 u128 128)⟩,⟨⟨Z262,Z4154,Z262,Z262⟩,Z1189,(R Z2218 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z520 12),Z1496,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3609⟩,⟨Z818,(R (R Z1734 u36 36) u42 42),(R u37 (R u21 Z2719 21) 37),Z3917⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1061 85),Z2019,(R u121 Z2942 121)⟩,⟨Z360,(R u96 Z1225 96),(R u101 Z2322 101),Z3324⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1536,Z2560,Z3665⟩,⟨Z898,(R u100 Z1797 100),Z2790,Z3959⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4101,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1102 u150 150),(R u100 Z2050 100),(R (R Z3102 u108 108) u122 122)⟩,⟨(R Z429 u137 137),Z1296,(R u15 Z2386 15),Z3415⟩,⟨Z687,(R u15 Z1570 15),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3767⟩,⟨Z932,(R (R u100 Z1870 100) u108 108),Z2813,Z4008⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,(R u21 Z1141 21),(R u121 Z2109 121),Z3168⟩,⟨(R Z484 u42 42),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2413,Z3524⟩,⟨(R u15 Z743 15),(R u96 Z1653 96),Z2680,Z3896⟩,⟨Z969,(R u37 Z1907 37),Z2852,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4055 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨Z287,Z4158,Z287,Z287⟩,Z1201,Z2222,(R Z3258 u128 128)⟩,⟨(R u15 Z531 15),Z1510,(R (R Z2483 u108 108) u110 110),Z3633⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 (R u100 Z1752 100) 106),(R u101 (R u85 Z2745 85) 101),Z3944⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),Z2027,(R u121 Z3026 121)⟩,⟨(R Z375 u136 136),Z1235,Z2339,Z3351⟩,⟨(R Z643 u5 5),(R u96 Z1540 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3689⟩,⟨Z904,(R u100 Z1801 100),Z2794,(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨(R u65 Z441 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2390,Z3488⟩,⟨Z702,(R Z1575 u32 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3811⟩,⟨Z943,(R u37 Z1880 37),Z2824,Z4014⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4142,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1145 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z502,(R u96 Z1431 96),Z2425,Z3547⟩,⟨(R (R u15 Z748 15) u143 143),(R (R u96 Z1657 96) u128 128),(R u100 Z2685 100),(R Z3902 u91 91)⟩,⟨(R Z988 u91 91),(R u37 Z1913 37),Z2862,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4059 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z296 u69 69),Z4162,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1213 96),(R u37 Z2284 37),(R Z3262 u128 128)⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1520,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1758 106),Z2765,Z3951⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4093,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2042 100),(R u121 Z3037 121)⟩,⟨Z402,(R u57 Z1248 57),Z2349,Z3375⟩,⟨(R (R Z668 u69 69) u79 79),Z1544,(R Z2589 u122 122),Z3696⟩,⟨Z922,(R u100 Z1847 100),Z2800,Z3992⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨Z459,Z1326,(R u15 Z2395 15),Z3500⟩,⟨(R Z722 u110 110),(R u96 Z1634 96),Z2644,Z3820⟩,⟨Z953,(R u101 Z1891 101),Z2837,(R Z4018 u91 91)⟩⟩,⟨⟨⟨Z173,Z4146,Z173,Z173⟩,(R u85 Z1166 85),Z2181,(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z506 u76 76),Z1447,Z2435,Z3553⟩,⟨(R u15 Z781 15),(R u37 (R u1 Z1672 1) 37),(R u100 Z2690 100),Z3909⟩,⟨Z995,(R u101 Z1934 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4063 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1052 21),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨⟨Z333,Z4166,Z333,Z333⟩,(R u96 Z1219 96),(R Z2299 u173 173),Z3319⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u96 Z1529 96),(R u121 Z2516 121),Z3649⟩,⟨Z883,(R Z1786 u36 36),Z2770,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4097,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),Z2046,Z3087⟩,⟨(R u1 Z408 1),(R u121 Z1271 121),(R Z2355 u42 42),Z3385⟩,⟨Z672,Z1553,Z2594,Z3742⟩,⟨Z926,(R (R u100 Z1866 100) u108 108),Z2804,Z4001⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z3143 121)⟩,⟨(R u12 Z470 12),(R Z1338 u122 122),(R u15 Z2401 15),Z3517⟩,⟨(R u15 Z732 15),(R u96 Z1640 96),Z2675,Z3825⟩,⟨Z958,(R u101 Z1901 101),Z2841,Z4025⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4150,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1170 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u12 Z516 12),(R u21 Z1458 21),Z2450,Z3602⟩,⟨(R u12 Z788 12),(R u101 (R u65 Z1698 65) 101),Z2695,Z3913⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R Z2906 u128 128),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
