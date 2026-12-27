import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2712355 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416622121) (lf 68725987057755) (lf 3506487)) (node (lf 7674638256168252850316) (lf 7010591510958326464662) (lf 1117024664621449384) (lf 3539313)) (node (lf 8117288054694580748428) (lf 864796144299327662) (lf 1007667) (lf 16107880560)) (node (lf 127005338427527) (lf 5436448781) (lf 3252619) (lf 127005338427527))) (node (node (lf 9592613182896179609605) (lf 132503030849705) (lf 1843297) (lf 3293509)) (node (lf 10182836931262867980292) (lf 136901614280873) (lf 68726792429613) (lf 3408255)) (node (lf 106113677893777) (lf 565315) (lf 16712130743) (lf 106113677893777)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 3522833) (lf 8560118009301034123428))) (node (node (lf 11208302727) (lf 3959857203) (lf 1062977070778040484) (lf 3277139)) (node (lf 12282159251) (lf 35738222026781) (lf 62129856897103) (lf 16644276252)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 16980598971) (lf 55528894275589)) (node (lf 4094042157) (lf 132505178595473) (lf 3178789) (lf 4094042157))) (node (node (lf 112710479126669) (lf 1387141674136010772) (lf 9076870068535266164902) (lf 3539301)) (node (lf 1270064576834265106) (lf 1564735) (lf 62129856716849) (lf 16644489270)) (node (lf 30239724216359) (lf 22012362822) (lf 8523735103) (lf 30239724216359)) (node (lf 3154436111) (lf 1810581) (lf 3326251) (lf 3154436111)))) (node (node (node (lf 1106053) (lf 35737416605737) (lf 68725987057693) (lf 3440955)) (node (lf 1812127763) (lf 9076653869361651826838) (lf 1007723) (lf 3449251)) (node (lf 990879889489035404) (lf 175926223028272) (lf 2023651) (lf 131956428636256)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 3326211) (lf 8486322024707295297670))) (node (node (lf 13221568645) (lf 106114751766697) (lf 6913040483) (lf 3375433)) (node (lf 99516071190661) (lf 9150418326558640242840) (lf 139104396091621) (lf 3539327)) (node (lf 811043) (lf 1614019) (lf 17249018103) (lf 811043)) (node (lf 8560118009301034107016) (lf 16040714383) (lf 3293463) (lf 8560118009301034107016))) (node (node (lf 11208417415) (lf 12282405043) (lf 1892455) (lf 3318163)) (node (lf 14429642887) (lf 68723570860061) (lf 69826438291535) (lf 1753251)) (node (lf 99517413531813) (lf 6912794631) (lf 68726792364093) (lf 99517413531813)) (node (lf 7315365933) (lf 1080987069898670224) (lf 3309863) (lf 7315365933))) (node (node (lf 1216014783430647814) (lf 828761849185206420) (lf 128108608659625) (lf 3178861)) (node (lf 120407060603027) (lf 69823350956087) (lf 1657386792661942320) (lf 16644571200)) (node (lf 56627600613383) (lf 1679555) (lf 141304224751809) (lf 56627600613383)) (node (lf 91277957943850287122137102) (lf 14430036119) (lf 3309873) (lf 91277957943850287122137102)))) (node (node (node (lf 1335431) (lf 62126769446957) (lf 139103053766813) (lf 3375425)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 2056427) (lf 3391869)) (node (lf 87971266216078) (lf 141300197744801) (lf 2056403) (lf 16107044971)) (node (lf 162730472685604) (lf 13758931085) (lf 3457285) (lf 162730472685604))) (node (node (lf 13221798021) (lf 132504104607917) (lf 59930162274341) (lf 3490121)) (node (lf 12147925125) (lf 4094124083) (lf 139104396091565) (lf 16644177936)) (node (lf 1859747) (lf 1613893) (lf 16712016057) (lf 1859747)) (node (lf 1433773) (lf 62128917192783) (lf 3473689) (lf 1433773))) (node (node (lf 92918464454791) (lf 12282388627) (lf 1612345298024710182) (lf 3473761)) (node (lf 153933305790484) (lf 35738221912093) (lf 132507192058031) (lf 1925283)) (node (lf 125906229469349) (lf 127007486173319) (lf 14020088513050138345532) (lf 125906229469349)) (node (lf 15906218149) (lf 1794259) (lf 3457321) (lf 15906218149))) (node (node (lf 11745222791) (lf 34638307581975) (lf 136905372803301) (lf 3309935)) (node (lf 33537050976269) (lf 11732696719070832541742) (lf 141303419363505) (lf 15033983072)) (node (lf 88859811120685952352403462) (lf 1925327) (lf 1157563659344281824) (lf 88859811120685952352403462)) (node (lf 16040468655) (lf 1761433) (lf 3424565) (lf 16040468655)))) (node (node (node (lf 873787397950718084) (lf 62126769446929) (lf 9298167940976811278492) (lf 3506497)) (node (lf 15944596496389) (lf 136901614297257) (lf 62129722662957) (lf 3506557)) (node (lf 104463940632718) (lf 1153027620231119024) (lf 1728691) (lf 16913465468)) (node (lf 128104447402149) (lf 663631) (lf 3383707) (lf 128104447402149))) (node (node (lf 2617434119) (lf 132503030800529) (lf 1603340847750348836) (lf 3244363)) (node (lf 30238247673863) (lf 12550824091) (lf 9298240007368015970476) (lf 16644243480)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 8389615707) (lf 29139809902597)) (node (lf 1532067) (lf 7584096337) (lf 3293467) (lf 1532067))) (node (node (lf 1155085) (lf 33538661720085) (lf 131407143297191) (lf 3391845)) (node (lf 18790686742) (lf 68723570810925) (lf 1080995317913600174) (lf 16644374568)) (node (lf 6641602578041397330052) (lf 5436399685) (lf 140754468946156) (lf 6641602578041397330052)) (node (lf 3288719399) (lf 14698569875) (lf 3195179) (lf 3288719399))) (node (node (lf 1225023082331250702) (lf 1396149973036613654) (lf 1117024664621465828) (lf 3441009)) (node (lf 10478164998020038557708) (lf 12953575607) (lf 9445818464107209818288) (lf 15302574180)) (node (lf 100616656707719) (lf 1679437) (lf 3162371) (lf 100616656707719)) (node (lf 16040583343) (lf 761947) (lf 3359031) (lf 16040583343))))) (node (node (node (node (lf 155653) (lf 62125695688745) (lf 53332555816989) (lf 3522871)) (node (lf 7674638256168252850312) (lf 9076653869361651925158) (lf 893035) (lf 3359091)) (node (lf 990879889489084564) (lf 1581121) (lf 811059) (lf 2031830)) (node (lf 127005875298439) (lf 6241755205) (lf 3260675) (lf 127005875298439))) (node (node (lf 9463472261) (lf 106114751783057) (lf 6510321745) (lf 3211591)) (node (lf 99516339626131) (lf 136902151184553) (lf 110016382146554406048989228) (lf 3441023)) (node (lf 8265006124671490523280) (lf 581699) (lf 16577781975) (lf 8265006124671490523280)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 3277077) (lf 8560081976655523119240))) (node (node (lf 13355786375) (lf 3557187603) (lf 1044961022799544484) (lf 3178845)) (node (lf 14429642899) (lf 68723839311931) (lf 62129856897071) (lf 10470015004)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 16846119099) (lf 88253503491431971867082756)) (node (lf 7315267629) (lf 132505178579089) (lf 3309861) (lf 7315267629))) (node (node (lf 95118293049477) (lf 101716973625493) (lf 9076870067985174806694) (lf 3359079)) (node (lf 10537361555) (lf 35738356244535) (lf 62129722499121) (lf 14362869824)) (node (lf 56628003282983) (lf 22012362820) (lf 1720444884832075838) (lf 56628003282983)) (node (lf 7449468967) (lf 1613973) (lf 3506479) (lf 7449468967)))) (node (node (node (lf 1335429) (lf 26941055115281) (lf 12839492372788972978204) (lf 3277117)) (node (lf 10134659219) (lf 9076653868811560468630) (lf 1941739) (lf 3187075)) (node (lf 12819112087) (lf 175926223011888) (lf 2023635) (lf 16644833376)) (node (lf 1384489) (lf 15906513101) (lf 3350935) (lf 1384489))) (node (node (lf 11074117765) (lf 97318390276241) (lf 15504023779) (lf 3408201)) (node (lf 12147957909) (lf 9150449853405433495704) (lf 132507057823949) (lf 105562780467216)) (node (lf 1351843) (lf 1630403) (lf 16712130745) (lf 1351843)) (node (lf 385069) (lf 1071971074416623758) (lf 3375385) (lf 385069))) (node (node (lf 13355901063) (lf 12550840499) (lf 61029808136231) (lf 3375457)) (node (lf 14429905047) (lf 35738221977645) (lf 69826438291503) (lf 15033720928)) (node (lf 95119098552453) (lf 12027736546106338197510) (lf 1711436586065690716) (lf 95119098552453)) (node (lf 11879686309) (lf 1080987069898653840) (lf 3375401) (lf 11879686309))) (node (node (lf 9731956871) (lf 99517749035156) (lf 136905372803303) (lf 3309933)) (node (lf 14698111123) (lf 69823350956079) (lf 1657386792527724592) (lf 12885934144)) (node (lf 56628540203047) (lf 1925325) (lf 141304224686273) (lf 56628540203047)) (node (lf 11879702695) (lf 1108003719927611542) (lf 3326257) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 35737416572945) (lf 16980353229) (lf 3408193)) (node (lf 1220629) (lf 136901614297269) (lf 1941613) (lf 3416479)) (node (lf 104464343318678) (lf 141300197695665) (lf 2056371) (lf 2031723)) (node (lf 162730942472230) (lf 15906611405) (lf 3482023) (lf 162730942472230))) (node (node (lf 7231862348606289805445) (lf 132503030833297) (lf 1603340847750594628) (lf 3539273)) (node (lf 6641530511650192507012) (lf 94905178124558541550665754) (lf 139104127590605) (lf 105563317338136)) (node (lf 1351717) (lf 6778626117) (lf 1153058410315186360) (lf 1351717)) (node (lf 1532077) (lf 6510223437) (lf 3490073) (lf 1532077))) (node (node (lf 92918464454789) (lf 12550824083) (lf 1612349146650951718) (lf 3490145)) (node (lf 153933305790484) (lf 68723839311917) (lf 132507191861423) (lf 2031651)) (node (lf 125905424130181) (lf 127008023044231) (lf 1711436585126035516) (lf 125905424130181)) (node (lf 15906218125) (lf 1728659) (lf 3506473) (lf 15906218125))) (node (node (lf 13892706439) (lf 1396149973036711974) (lf 132506789388457) (lf 3342703)) (node (lf 51131384569877) (lf 106115691405495) (lf 9445818464107210014928) (lf 2031683)) (node (lf 100617059377319) (lf 1794243) (lf 1157563659344150720) (lf 100617059377319)) (node (lf 12819226791) (lf 2040033) (lf 3473717) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 91882494582086001678942224) (lf 8523620443) (lf 3522881)) (node (lf 29139004497941) (lf 136901614297241) (lf 68727060930637) (lf 3539325)) (node (lf 10805813393) (lf 1153027620231119008) (lf 1126035161941164210) (lf 2031742)) (node (lf 101716705222823) (lf 647239) (lf 3178765) (lf 101716705222823))) (node (node (lf 4764917767) (lf 132504104607889) (lf 130307766132901) (lf 3260747)) (node (lf 1252030384766599174) (lf 16845856923) (lf 9298226494919463764140) (lf 10201579544)) (node (lf 55528894308389) (lf 15369609413) (lf 8389615675) (lf 55528894308389)) (node (lf 1053944579064430754) (lf 6510223377) (lf 3326235) (lf 1053944579064430754))) (node (node (lf 9887797121270329483268) (lf 1387141674136125476) (lf 9076870068535266394310) (lf 3424613)) (node (lf 18790686740) (lf 68723570810909) (lf 1076488969238724782) (lf 14362771508)) (node (lf 8412490009117514285188) (lf 180325276237892) (lf 140754468946140) (lf 8412490009117514285188)) (node (lf 4228259887) (lf 1810643) (lf 3244331) (lf 4228259887))) (node (node (lf 1225023082331250700) (lf 101717107957927) (lf 1080992019110461608) (lf 3457393)) (node (lf 88521223397525) (lf 12953575599) (lf 9445818464106941382832) (lf 15436791910)) (node (lf 127005875314855) (lf 5436448837) (lf 3187075) (lf 127005875314855)) (node (lf 16040452239) (lf 16846119067) (lf 3408183) (lf 16040452239))))) (node (node (node (node (lf 548869) (lf 35737416622097) (lf 68725987057741) (lf 3359035)) (node (lf 7674638256168252833928) (lf 9076653869361651925142) (lf 909419) (lf 3391859)) (node (lf 990879889489084556) (lf 1441187619047702576) (lf 1666398938913718322) (lf 16913186940)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 3293443) (lf 6715398561535624495238))) (node (node (lf 10000343173) (lf 132504104607919) (lf 193520556802128) (lf 3227975)) (node (lf 10537312403) (lf 136902151184537) (lf 110016824881924623630434348) (lf 3473791)) (node (lf 303139) (lf 680003) (lf 16577781943) (lf 303139)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 3293461) (lf 8560118005452542083208))) (node (node (lf 11208351879) (lf 3959873587) (lf 1062975421309026468) (lf 3277149)) (node (lf 118209782145171) (lf 33539064504349) (lf 69826572574799) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 6912860231) (lf 1135045110511911098) (lf 88255274378863047984037892)) (node (lf 4094009381) (lf 1080987069898670284) (lf 3211559) (lf 4094009381))) (node (node (lf 918828891648401540) (lf 101167217918116) (lf 132506789404901) (lf 3424615)) (node (lf 12550643867) (lf 69823350956091) (lf 1657386792662171728) (lf 123158187999296)) (node (lf 30239321546759) (lf 12175328519692063703106) (lf 141304224751857) (lf 30239321546759)) (node (lf 4228243471) (lf 14832672917) (lf 3178801) (lf 4228243471)))) (node (node (node (lf 1597573) (lf 62125695672361) (lf 16980353243) (lf 3277119)) (node (lf 10403111059) (lf 106115288719541) (lf 1958123) (lf 3219847)) (node (lf 12819062935) (lf 141300197744825) (lf 2023603) (lf 16644866148)) (node (lf 26940786663461) (lf 14832738501) (lf 3416479) (lf 26940786663461))) (node (node (lf 13221601413) (lf 132503030833321) (lf 8634112179769926238370) (lf 3424585)) (node (lf 10537312389) (lf 1531963) (lf 132507057823917) (lf 14362476560)) (node (lf 1368227) (lf 1728707) (lf 17249018089) (lf 1368227)) (node (lf 483375) (lf 1712209) (lf 3408153) (lf 483375))) (node (node (lf 13356032135) (lf 12148170899) (lf 1612349146651181126) (lf 3408225)) (node (lf 118209782145159) (lf 35738221977629) (lf 110620845065368920025317422) (lf 15301640227)) (node (lf 125905692598437) (lf 127008023109831) (lf 1711436586065690684) (lf 125905692598437)) (node (lf 15906250925) (lf 1522266157645053970) (lf 3408169) (lf 15906250925))) (node (node (lf 11745239183) (lf 101167217803412) (lf 132506789404841) (lf 3342701)) (node (lf 981886983818403986) (lf 69823216705591) (lf 141303419363565) (lf 1753155)) (node (lf 56628540137479) (lf 1695939) (lf 141303956250817) (lf 56628540137479)) (node (lf 12819243183) (lf 1843415) (lf 3375413) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 62126769446953) (lf 14832738461) (lf 3440961)) (node (lf 15944596496403) (lf 106115288719529) (lf 68727060930661) (lf 3441021)) (node (lf 104464343318670) (lf 141300197695649) (lf 1859795) (lf 2031851)) (node (lf 162730942472228) (lf 15906480269) (lf 3514795) (lf 162730942472228))) (node (node (lf 1105927) (lf 106114751733905) (lf 1603340847750594596) (lf 3162443)) (node (lf 1237015) (lf 12819325083) (lf 139104127590573) (lf 14362542104)) (node (lf 29140078370853) (lf 5167947781) (lf 2056315) (lf 29140078370853)) (node (lf 1532079) (lf 7583965261) (lf 3522841) (lf 1532079))) (node (node (lf 684626317392527492) (lf 6863008549520194945170) (lf 128108608413863) (lf 3514795)) (node (lf 153933305790484) (lf 68723839311901) (lf 131407143362735) (lf 2031779)) (node (lf 125906229502117) (lf 963883583311200390) (lf 141304224653533) (lf 125906229502117)) (node (lf 1062946280693858444) (lf 14698602707) (lf 3522857) (lf 1062946280693858444))) (node (node (lf 13892968591) (lf 1396149973036711958) (lf 136904835899561) (lf 3375473)) (node (lf 10478164980977407000588) (lf 12953575611) (lf 9445818464107210014896) (lf 2031811)) (node (lf 96218610196615) (lf 1925339) (lf 1157563658807279808) (lf 96218610196615)) (node (lf 11745419407) (lf 2039961) (lf 3506485) (lf 11745419407)))) (node (node (node (lf 2483200005) (lf 91882494649641645491191824) (lf 8523620431) (lf 3547567)) (node (lf 29138736029701) (lf 106115288703145) (lf 68727060930605) (lf 3359103)) (node (lf 12953329821) (lf 1153027620231053472) (lf 16712130791) (lf 16912466044)) (node (lf 101716168335497) (lf 909391) (lf 3211535) (lf 101716168335497))) (node (node (lf 4765048839) (lf 1466419) (lf 130307497435301) (lf 3293515)) (node (lf 100615582834835) (lf 1126004372998078618) (lf 1957999) (lf 105563585773596)) (node (lf 55528088969221) (lf 13758931077) (lf 8523833403) (lf 55528088969221)) (node (lf 1417261) (lf 7583965201) (lf 3391773) (lf 1417261))) (node (node (lf 86321394720901) (lf 1387141674136125460) (lf 9076870068535266394278) (lf 3457381)) (node (lf 1269787) (lf 68723570745373) (lf 1974385) (lf 16644472884)) (node (lf 8412526040113556504708) (lf 180325276237892) (lf 139105000063196) (lf 8412526040113556504708)) (node (lf 7449485359) (lf 1728709) (lf 3260715) (lf 7449485359))) (node (node (lf 6493974569610265067656) (lf 105015777091735) (lf 1117020816129425576) (lf 3482023)) (node (lf 121506572230797) (lf 12819325111) (lf 9445818463007429755056) (lf 1753195)) (node (lf 127004935774343) (lf 6241787981) (lf 3195139) (lf 127004935774343)) (node (lf 8781505959783715618958) (lf 1126020867820241050) (lf 3424567) (lf 8781505959783715618958))))) (node (node (node (node (lf 9518817198302440767492) (lf 62126769446959) (lf 53332555702301) (lf 3391803)) (node (lf 1543675923) (lf 9076626847213796245654) (lf 876643) (lf 3252619)) (node (lf 990878240020267148) (lf 175926223028284) (lf 2056439) (lf 1753214)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 3318163) (lf 8486285992611741450374))) (node (node (lf 11074084997) (lf 132503030849681) (lf 1859683) (lf 3342663)) (node (lf 12147925139) (lf 7084382990303170461848) (lf 110016824868412175078228012) (lf 3506559)) (node (lf 319523) (lf 811075) (lf 16577650871) (lf 319523)) (node (lf 8560118009301034123400) (lf 13893165199) (lf 3277079) (lf 8560118009301034123400))) (node (node (lf 13355835527) (lf 3691405331) (lf 1062977070777794724) (lf 3211615)) (node (lf 12282159239) (lf 68723570860085) (lf 69826572574767) (lf 1753123)) (node (lf 88255274414894044026257412) (lf 5302181895) (lf 2072701) (lf 88255274414894044026257412)) (node (lf 7315234853) (lf 1008921229322190992) (lf 3227943) (lf 7315234853))) (node (node (lf 918828892453707908) (lf 101167217918100) (lf 136904835916005) (lf 3506535)) (node (lf 14698127515) (lf 35738356211759) (lf 1657386792662171696) (lf 131954281152576)) (node (lf 56628540153895) (lf 1695949) (lf 141304224751841) (lf 56628540153895)) (node (lf 7449600047) (lf 120960373522580) (lf 3211569) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 35737416605713) (lf 14832853149) (lf 3350935)) (node (lf 12013756563) (lf 101717107974313) (lf 1925347) (lf 3375485)) (node (lf 12819062927) (lf 141300197744817) (lf 2056419) (lf 16644882534)) (node (lf 1333091880732508196) (lf 15906480325) (lf 3449251) (lf 1333091880732508196))) (node (node (lf 11074183301) (lf 106114751766673) (lf 1876069) (lf 3457353)) (node (lf 12147990677) (lf 4228358203) (lf 139104396091597) (lf 131951059927056)) (node (lf 1466531) (lf 1859779) (lf 17249018041) (lf 1466531)) (node (lf 10994736881380318609442) (lf 6510223439) (lf 3424537) (lf 10994736881380318609442))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 1612349146651181094) (lf 3440993)) (node (lf 1253401) (lf 68723839311925) (lf 132507192058063) (lf 15436374118)) (node (lf 99517145063557) (lf 118211393151111) (lf 1711436586065559612) (lf 99517145063557)) (node (lf 11611185293) (lf 1761491) (lf 3424553) (lf 11611185293))) (node (node (lf 13892722831) (lf 1499191) (lf 136904835915945) (lf 3285391)) (node (lf 1286173) (lf 69823216672815) (lf 132507192107185) (lf 1753283)) (node (lf 88859811084653856798556166) (lf 1794255) (lf 141303956119745) (lf 88859811084653856798556166)) (node (lf 11879702671) (lf 2040023) (lf 3391797) (lf 11879702671)))) (node (node (node (lf 1597587) (lf 62125695639569) (lf 16980353181) (lf 3473729)) (node (lf 29138736029715) (lf 136902151184567) (lf 62129722662989) (lf 3473789)) (node (lf 104464343285902) (lf 869299194036617376) (lf 1859763) (lf 16644964464)) (node (lf 101716168335525) (lf 1695823) (lf 3547567) (lf 101716168335525))) (node (node (lf 4764852231) (lf 132504104607913) (lf 1603336999258325028) (lf 3195211)) (node (lf 30238247673875) (lf 16845889723) (lf 8855504637150434525356) (lf 126454038577176)) (node (lf 55528357437477) (lf 6778560517) (lf 8523849851) (lf 55528357437477)) (node (lf 1925295) (lf 62128917192781) (lf 3244315) (lf 1925295))) (node (node (lf 756688309476966532) (lf 1482805) (lf 127008828350631) (lf 3539297)) (node (lf 153933305790484) (lf 33538661785629) (lf 1080995317913796782) (lf 14362673192)) (node (lf 125906229436549) (lf 1035941177349128326) (lf 1153060609606910172) (lf 125906229436549)) (node (lf 1433647) (lf 14430134419) (lf 3162411) (lf 1433647))) (node (node (lf 10035389090457605750796) (lf 1396146124410372118) (lf 136905372803241) (lf 3408241)) (node (lf 10478164998020038606868) (lf 106115691372719) (lf 8892402629997261095088) (lf 15034138720)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 1157561459784024256) (lf 127005338443943)) (node (lf 16040452263) (lf 1794139) (lf 3522869) (lf 16040452263)))) (node (node (node (lf 4630683653) (lf 106114751783081) (lf 192422991315022) (lf 3227973)) (node (lf 29139004465157) (lf 136902151184565) (lf 68726792429645) (lf 3383707)) (node (lf 12953329809) (lf 1153027619828400288) (lf 16712130775) (lf 12953329809)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 3490065) (lf 6789194545579406164104))) (node (node (lf 10134560903) (lf 3691421747) (lf 1062977070778040516) (lf 3342667)) (node (lf 12282175639) (lf 35738222026805) (lf 69826572574823) (lf 14362574876)) (node (lf 55528894341157) (lf 15369543813) (lf 16980599003) (lf 55528894341157)) (node (lf 3288703013) (lf 62128917192721) (lf 3522845) (lf 3288703013))) (node (node (lf 95118293082253) (lf 1387137825643986964) (lf 9076843046387410583718) (lf 3506533)) (node (lf 1270064574820999186) (lf 95509714830349899919622172) (lf 62129856946225) (lf 14362787894)) (node (lf 1368103) (lf 22012280900) (lf 140754468831452) (lf 1368103)) (node (lf 4228243495) (lf 1810629) (lf 3309867) (lf 4228243495))) (node (node (lf 7674638247921714299016) (lf 101717107859607) (lf 1117024664621465768) (lf 3506545)) (node (lf 720662262378037388) (lf 12819292335) (lf 1007715) (lf 1925334)) (node (lf 127005875364007) (lf 7315529805) (lf 3227907) (lf 127005875364007)) (node (lf 1450033) (lf 1810525) (lf 3473719) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb342ae84170d81 0xa0428682888e3f 0x16bc344864e8503 0x1c8612482848513) (w 0x19dc32cc6930cb1 0x1961c880648e47 0x16ac392c69f0bf1 0x8fc06a82750e4f)) (q (w 0x1cae34986908e53 0x1cbe2a5872d8c9a 0x1cc61c8838d020d 0x6bc177816104e5) (w 0x16042e085db028a 0x1c2bc857f0af6 0x143428b845c8e67 0x1cde25f85628e6b))) (q (q (w 0x1a7239cc23f04e9 0x1cac33b473b8d3e 0x1cfe272854b0e7b 0x3b23a0c09b04b9) (w 0x155a3a1c251049e 0xbec0dd47458a0e 0x10a422642f585ea 0x16f634985bc8e8f)) (q (w 0x1baa3a4c6930c25 0x18da375c71d0ad2 0xd942ce871d8d1a 0x16002800100d2) (w 0x1a0e2cc86830a09 0x1c6a2f8c6890be1 0x195432946eb8dd6 0x17ba3a5c6190ca7)))) (q (q (q (w 0x149c142474d8e92 0x16342f7825e8e9f 0x1d4e34f86108ea3 0x99a3aac7250c21) (w 0x8a40dd47578a1a 0x7940f082728eb3 0x1d6e2fc827283c3 0x1d761ff84930ab9)) (q (w 0x19d228fc51f0e0d 0x12a42af475f8d3e 0x161e2c385a88ec3 0xc222d4c5130ab1) (w 0x1a4c33b47638eaa 0x177c324863c8ecb 0x99a3b3c1af06ca 0x1dae0538769849a))) (q (q (w 0x17823b6c0a70031 0xa122f0c1af0b16 0x140c21b476f84a2 0x1dce2a081ba8ee3) (w 0x17ba3bac2e10611 0x1bd400c47778d26 0x149423046f58daa 0x924133446182f6)) (q (w 0x1a723bdc0af0ef3 0xa8429947538ea6 0x4ac09681a48efb 0x1e06249855e8eff) (w 0xff23c1c69f0cc5 0x177c0d747858a7e 0x1a763af869c8bbf 0x1d7e11481490351))))) (q (q (q (q (w 0xa1a3c3c7530e6d 0x1d5418347898a4e 0x16642fc82768eab 0x1e362f886948f17) (w 0x102416d854f04ba 0x1e342a7478f8136 0x1db6058876c8f23 0x1b8a3c9c4090a9d)) (q (w 0xb6c16687050ad2 0x1e5e3a6825c8f2b 0x9ca25dc4bb09ed 0x1d54139479985d2) (w 0x1d24348475585d2 0x17323cdc3070e93 0x18523cec5ef0d26 0xc2c3cfc5cf0d12))) (q (q (w 0x1e8e2a1851a8f43 0x1e4412d47a587a2 0x18b23d3c2db0812 0x1eae32787a98d12) (w 0x1a242fe47ad86c2 0x1a1c2bf45fd8d46 0x1ec600385db0f5f 0x10fc22181d10971)) (q (w 0x7340e881a88f67 0xf8c13647b58972 0x1ee60a887b78886 0x19e43ddc6890b9d) (w 0x1efe1f786b48f7b 0xd9400387af0c71 0x1094396854e8f5f 0x1f0e19f87b28f83)))) (q (q (q (w 0x10d23e2c23f04b5 0x10441fe47c789fe 0xba418447c981ce 0x1f3611f82728f97) (w 0xc023e7c13b086d 0x1f4608b8111056a 0x16223e9c7250c51 0x93404845898b16)) (q (w 0x1f56127851a8b17 0x63a3b4c0a30ed1 0x93c0dd47d78276 0x1f6e17487cc8fb3) (w 0x10923eec5370a9d 0xc1a3efc54b0e5a 0x1e6c2a747e18e96 0x1d363a683068fc7))) (q (q (w 0xee421247e584ba 0x13ec0e684f28fcf 0x1fae08d80828fd3 0x1fb60f5819b0309) (w 0xc2c3f7c7490a99 0xa4c37186db059e 0x66c2498185052e 0x4b427d84f303fe)) (q (w 0x8fc167875489e7 0xa8c36d86e30fe3 0x4b436f81850542 0x1e840c947f382be) (w 0x1b8c36d8215059e 0x5ec14b82930dae 0x57c27987010fe6 0x4ec36d44f38a6e)))))) (q (q (q (q (q (w 0x1b8c220829f0df2 0x64c0c882150266 0xd8431885950ba6 0x1b5c38084b90772) (w 0x6c40f5817709f6 0xd541b3839f09e6 0xd0c19587070dfe 0x115c22c804d02be)) (q (w 0x18ca279c4550a8e 0x1e8630183610b2e 0x18c23f9c49d0a99 0x1fde2e987f58caa) (w 0x8541dc819306c2 0x1fee26f854c8ff3 0x17e42cc85ab01b1 0x8fc3ffc2770ffb))) (q (q (w 0x16d62cb85b49003 0xfbc279480381b6 0x201608e831e89e7 0x14ca403c0b501b1) (w 0x13ce22a851d09e6 0x20262c0857f000d 0x36a3adc5990eb5 0xfec048480b8b5a)) (q (w 0x44e0728112901b 0x352407c3d50f45 0xe142a54811816a 0x5fc3ec82849027) (w 0x9241324815825a 0x93c15b851a902f 0x5fc09681bb102a 0x17562cb85d49033)))) (q (q (q (w 0x62301c5970c05 0x5dc0dd481b849a 0x207e1708562903b 0x20860ff84df062e) (w 0x412411c3b906c1 0x165c2fb482581ca 0x17de3d881ae8b2f 0x6ba3d5c7ab0849)) (q (w 0x140c13945db8bb6 0x209e27f84328f63 0x206a31cc63906c9 0x206e1368267029e) (w 0x194433dc67d0cf5 0x20ae21284eb1053 0x20b61dc87ab1045 0x6ec0c285410fa9))) (q (q (w 0x13ec3f481eb0336 0x39c1fe47d5825a 0x17bc34985ac87fb 0x20be32c85cc8fd3) (w 0x15a418c02f04cd 0xa8c2994833804e 0x1d8c3cc48358ad2 0x19f4317476385d2)) (q (w 0x95241cc5b1106f 0x20e406d408f811e 0x20f614988169077 0x208a41fc6150611) (w 0xa2421248419076 0xa4c390484381b6 0x211e25a8440908b 0x1a424c1390e65))))) (q (q (q (q (w 0x21222bcc57b0af2 0x19f42e8457b8276 0x362424c5b10ba3 0x15fc003884b8172) (w 0x47c18b457f8b02 0x213634485ae8b03 0xc2406a884f8c2a 0x1fb609687ec90a3)) (q (w 0x214e37182970dbd 0xd5242ac3ef0dc5 0x1fe438048578656 0xd3427d88598dae) (w 0x215a42dc343073e 0x57c42d885d87de 0x215422a8459009a 0x156a42fc1eb02ee))) (q (q (w 0x97a1edc51b07b6 0xf6a430c0db0fd2 0xd521edc7d50a22 0x1f5619584fb073e) (w 0xb3435687eb0d7d 0x1c1c3b187550432 0x1b6c1d3839f047e 0xfbc37188570dbe)) (q (w 0xa840bd804d02be 0x1474299819d0336 0x1f54380419d88aa 0x66c0ce83ef0fab) (w 0x14742998459009a 0xf6c380419b88aa 0x215c37f839f0ff2 0x9ec1f786e30dae)))) (q (q (q (w 0xd0c42f819b030a 0x1164026815f025a 0x115428e853308ae 0xbb4106857a8337) (w 0x64c0c880b70172 0x17e42e9827704e6 0x18a431885990b2a 0x1b6c383823f1046)) (q (w 0x1b1c37e86d70dbe 0xfbc3ea819d8dda 0xa7c14b87ed0686 0x1474299819b106a) (w 0x116422a804d02be 0x201c3e8419b8f7e 0x1afc35685ab0236 0x17e43ca82190b32))) (q (q (w 0x1f343aa876302ee 0xe9c174823f033a 0xd5436d86df0e02 0x57c1a1832b0dc6) (w 0x15942b483ef009a 0xf6e42c86e2833b 0xd0c0ce817b07de 0x6762b2856902be)) (q (w 0x1efa2bdc3ef0dbd 0x1c1a0cec19b033a 0x6760ce859587de 0x4b42ccc2a11035) (w 0x21741a683da8f2b 0x1e54026815f0686 0x15a42b2819d0eda 0x134096832b0336))))))) (q (q (q (q (q (q (w 0x1343b685988337 0x1b5a0cec32b025a 0xcfc221459987de 0x14bc42d88548f2b) (w 0xd5422c845502be 0x12ea3e8c04d0656 0x93400c857502ae 0x1f44299826704da)) (q (w 0x1db422c84550a3a 0x10840cd819d025a 0xe7c1b381eb0362 0x6dc19583ef06aa) (w 0x47420c41b7809a 0x93400c803107ce 0xc5c133826d0a32 0xd9c1b781b7053e))) (q (q (w 0x7cc0f583ef06aa 0xcac096804d0eda 0x3620dbc4210336 0xa4c3bc41f3909e) (w 0x6740db81850833 0x134096832b0eda 0x14dc17487e2833b 0x12ee20487de836f)) (q (w 0x6423e8c09d01b5 0x13442b47d58276 0x1fae05a81168fbf 0x1fb6139827705c2) (w 0x1fb23fcc0e30205 0x1f7c1d383b90f42 0x1afc2b6811d0e02 0x8fc3f8878f0dc6)))) (q (q (q (w 0x66c1f787050a6e 0x1b7c1a1815f0f7e 0x17c04047a187de 0x974280854e8fdb) (w 0x17be2c685ef0d22 0x1c1a40dc3ef0fbd 0x1e863d0881b069a 0x6ec031822f0101)) (q (w 0x45406080e50032 0x1afc35682f9022e 0x206e026812d0656 0x2b40dd80630211) (w 0x30408a801901ca 0x20d617c811680c7 0x85c24a83ff1055 0x1b5c40d86f900c6))) (q (q (w 0x4b419583b90d7e 0x5ec41a82f9009a 0xe9c1cf837102fe 0x18e026832b06aa) (w 0x35407b85bd0b59 0x18c04d840905b6 0x2d400c87c30e02 0x45441a80dd011a)) (q (w 0x115c22a812d05f2 0xd541d3837106ce 0x362031c04d0656 0x376411808d9072) (w 0x208c1dc84090f55 0x8f414243558d86 0x1afc06e878f016a 0x47438083550a6e))))) (q (q (q (q (w 0xa5c1f782f900c6 0x1efc28e83430ada 0x202031c7a10336 0x18c37140dd8466) (w 0xfbc382406387de 0x18e0cd806306ab 0x1b0e1f7819b0e09 0x124440c81b30a89)) (q (w 0x13dc1ed48198a22 0x1534185849303fe 0x16342c786910c2a 0x2d406a85ad0b5e) (w 0x14741a1852f1032 0xb3c181845702be 0x1f7c1cf836f0a6a 0x5ec03186c307de))) (q (q (w 0x11643df819b0f42 0x108c1ad43db88aa 0xd0c2d885930c5e 0x14441ff83e70662) (w 0x2d429a854f01b2 0x16342d680d88b1f 0x2d42c7858d8d22 0x14bc40c458f859e)) (q (w 0xdbc1ed80930b1e 0x66c22b851d0fbe 0x18c36187bf0f42 0x26c06d43db87de) (w 0x46c3f580d88b1f 0x84c2c786ad0d7e 0x16b43df834d074e 0x124c2a686910d26)))) (q (q (q (w 0x15d422a81ff09ee 0xe7c210819b0606 0x1b0c29b82cf08b2 0xc1c18582e10dae) (w 0x1b0c1a68707059e 0x1b5c3ea86f88b27 0x173c2a68493087e 0x185434986890d22)) (q (w 0x1c1c29b85930c26 0xd3422b845502be 0x146a2c9c6c3059e 0x1f522d7c3d304a2) (w 0x1b5c37c835f0fee 0xf6c2d78019067e 0x57c3d085930662 0xcac1a1851d025a))) (q (q (w 0xf6e1a68457009a 0x115e05280e30121 0xd340ce83db0db5 0xf6c03186da87b7) (w 0x1b6a031c34d033a 0x674031817b0f42 0x13cc3824063869a 0x18e0cd834d00c6)) (q (w 0x21720cdc8030cad 0x18e1fa804d00c6 0x172a0cec74b0849 0x13ce2fc83db8d3e) (w 0x96a2c9c0e70205 0x12542a545cf8e9a 0xaec15c851a8bf3 0x127416c854c8577)))))) (q (q (q (q (q (w 0xd9438e86468c5f 0x84c185441f883e 0x1b0e1f987088c8f 0x1102384c2930a65) (w 0x1ef40c9471d871e 0x140e28184348e97 0x212406d474d84be 0x34a3dfc1930f43)) (q (w 0x1a2435147df8126 0x119c215845e8fd7 0x20c441e48198a3a 0x31437a481b8492) (w 0x18c432a86669057 0x92c0ad82648c63 0x20e406946678366 0x13414340d386c2))) (q (q (w 0xe9426c48318096 0x13242658766906b 0x1db6195876c8993 0x19e241cc42b08b9) (w 0x1c8c27348598d12 0x196e344865a90b7 0xbd23f5c7eb0cc9 0x217618d831f0462)) (q (w 0x15321edc3db0cc5 0xd0c2314663892a 0x197633e865c90bf 0xd8c27588590c59) (w 0xc7c11782f48c5b 0xbcc0dd48598636 0x2196254855890c7 0x992433c04308bd)))) (q (q (q (w 0x145c13448698a2e 0x16262c4800690d7 0x20a036c06d022d 0x55c134486d80d6) (w 0x21c6283855890df 0x139a439c429089d 0x186a348c6910eca 0xb84141461b8c3a)) (q (w 0xa040fa81168ecb 0x11403e487585fe 0x12414148778082 0x199634486648093) (w 0x158a344c42b08b5 0x186c18448798a6e 0x21f6287844490f7 0xae01581cf02b5))) (q (q (w 0xaa032c02d00c9 0x4bc12a402b8256 0x1246248854484ab 0x135a26dc48d09b5) (w 0xcac1ab44d7891a 0x10b6197842c86af 0x6121a0c3290681 0x4b40c44185825a)) (q (w 0x61e09681868313 0x12da26cc48d09b1 0x122c25c44b78916 0x56e095815a8973) (w 0x5720acc12b02b1 0x1484422415d8256 0x23e15c808e8a8b 0x20d215cc5210e11))))) (q (q (q (q (w 0x120c253448d891a 0x129624184a4894f 0x5c2251c4830945 0x49c0b74171824e) (w 0xf3619283cc82df 0xd2a19cc3210671 0x4940a1434b8646 0x133624284cc8287)) (q (w 0x51a0a2c1250289 0xa743af4147824a 0x1d7e149881a8e13 0x1ed240ac5251029) (w 0x6e4333448b8916 0x1ed608f88588ccf 0x1cca264c4850991 0x16140034733824a))) (q (q (w 0x15f62be80068b0b 0x82003c583000d 0x175c0d740218b22 0x16462ec81ae8b07) (w 0x7a20d7c5dd035d 0x181415941e98bc6 0x176630382b28baf 0xd92159c6090565)) (q (w 0x18dc1b245dd8c6a 0x181631d83648bc7 0xd92303c63d06c9 0x19041e643658c7e) (w 0x14163428504879b 0x17622ebc69f0bad 0x1a4c28245d98d26 0x8633e80208a0b)))) (q (q (q (w 0x16ca2cfc6550b3d 0x18742df45b38caa 0x168630e85a08b7f 0x17722c1c68b0b05) (w 0x1a342be45dd8d16 0x164634685908afb 0x171a2f1c68d0bc5 0x1a1c30f45c78d0e)) (q (w 0x187634386248c13 0x6ba003c66f000d 0x19bc30241af8cde 0x169632485a48c0b) (w 0x18822dcc6490b71 0x19242c2461f8c92 0x181e32486068b0b 0x17aa2ddc60f0b75))) (q (q (w 0xdb400c45eb8c1e 0xcb6196801886db 0x62194c3290031 0xcbc00c432b8656) (w 0xda61b48018865f 0x621b9c3730031 0x1bc400c460f8dde 0x5e00b83768033)) (q (w 0xdda310c6c506ed 0x4c1bb400d801a 0xdde36886208027 0x23a216c1310859) (w 0x4c4197408f825e 0x183e364860e865f 0xa0200cc6cb0031 0x4ec3a64621902a)))))))) (q (q (q (q (q (q (q (w 0x18d609d84388c4b 0x18de09d877104b5 0x18ee12182410bed 0x18f6130825d0272) (w 0x18de3bb86590c6d 0x3400980170de9 0x140c12d463f8e2a 0x1a6c34a85970cb6)) (q (w 0x190609d84950a9a 0x5ec324c52508bd 0x19be12682688cab 0x13aa33ec14f04d1) (w 0x85c1df81950f7a 0x17cc32e84348d0b 0x4ec320825b09fe 0x105c2af4687892a))) (q (q (w 0x88c11788628d17 0x1a1a346c31f0636 0xa1a320c6410a02 0x1a1e29380cd10ee) (w 0x208a349c4bd0ac5 0xbc132469f8686 0x199e333824b0d8b 0x152a365c02b0211)) (q (w 0x1964395843509fe 0x1bbe1dc83628da3 0x12da378c7ab06c5 0x156c132839303a2) (w 0x1d36283850d0ab2 0x157c2ad81cd0ee5 0x58c0b485f68ee7 0xbc0e8815a8f57)))) (q (q (q (w 0x156c289826504ce 0x199c13348158abe 0x88c0dd46678496 0x2dc404481b845e) (w 0x12fc0b3844e906b 0xedc1b248458852 0x22406f43b18762 0x2166289855c8113)) (q (w 0x17c030826b096e 0x1392431c1090056 0x106c1d8487f892e 0x158c29e85e09103) (w 0x138620d84e10762 0x21ca441c09901b5 0x1d74275488582ce 0x9c40c9475d884a))) (q (q (w 0x2dc3d7488781b2 0x4f412285f68f5f 0x13a22fbc19104e6 0x85418548898ac2) (w 0x49c092818e9117 0x14fc1ea87c8824f 0xf5c06180908f93 0x28c071824d0123)) (q (w 0x1c5440d86b08147 0x16d444343d78daa 0x1a0444448878baa 0x2ec00385a6911b) (w 0x129a447c0390b4f 0x1622253c6070cd6 0x2dc13a48918172 0x5842f08589048a))))) (q (q (q (q (w 0x64c09e813702ca 0x91c13a4893832a 0xbe41424247816e 0x92414680cb112b) (w 0x1e0244bc6e10a4e 0x1094275889987fe 0x227614688169137 0x9aa1c9c393096d)) (q (w 0x65444fc0930266 0x22863dd884d01b6 0xf9c43181d300c9 0x105c057855d0212) (w 0x424015826a80cb 0x192431c417015e 0x168a032c8630a26 0x28405c8863800e))) (q (q (w 0x3640ca8247003a 0x16d4301888701b6 0xe4403348a38baa 0x25404c888e914b) (w 0x16d406d80d90326 0xc41a0488f8baa 0xf9c289838f04d6 0x105c057855b0abe)) (q (w 0x25406a48a7879e 0x221c18448a9816e 0x175444948ab8c36 0x120422d48ad8c06) (w 0x143c45686330d3e 0x106c3ae888906ca 0x1c4c36984dd0316 0x1c3427584970de6)))) (q (q (q (w 0x1c3c29184c5097a 0xd92240c4e9097e 0x195c443841b115a 0x13a424b84c50902) (w 0x1bcc38986d309d6 0x221c45644818e1a 0x1094203841d06ca 0x1a0433f86530836)) (q (w 0x1c4c36983b90902 0xd8a240c70d0de6 0x48431986b1077e 0x1bcc36982571146) (w 0xcc40c584dd00ca 0x1b0420b80af07ce 0x1b044538577079e 0x1374210871b0902))) (q (q (w 0x19418a85768903 0x1dee1e788a70ef6 0x223c32b86811135 0x1dec36088970aee) (w 0x1bcc36984210772 0x1204370818b09ba 0x2542c244818e06 0x10a425f844c8ef7)) (q (w 0x65421884ea9113 0x9ca218c3b906c6 0x124c272489b8a02 0x22be1468284914f) (w 0x49409484350d99 0x4a605c8834824b 0x220427082ed0bc1 0xc441f0855e89c3)))))) (q (q (q (q (q (w 0x7440668687050a 0x2c4015815b0dea 0xa341338817014e 0x2242188c5270492) (w 0x36c45480d90132 0x208c0b2834a8d0f 0x1e0c41b8273108a 0x1a1c2d585b10e4a)) (q (w 0x18742ef824505da 0x107431c860706ca 0x1c4c3698425080e 0x1a1a366c41b0de6) (w 0x13841d886a90b6a 0x106c366820d0406 0x1c4c369820d0406 0x2d41f544e18de6))) (q (q (w 0x148c34f83cf01b2 0x1e0c3d488450e1e 0x195c325864f0b6a 0x19609080648d3f) (w 0x1c34381869f09c1 0x1b040ff83110dc2 0x1ac438183cf00ca 0x120410a86e9042e)) (q (w 0x19638d818b09ba 0xd02188c2e10639 0x4241f38391005a 0x12242a54481815e) (w 0x153c29c841e8913 0x1a7e29d854e89c3 0x1c6a366c3cf0901 0x1934395854b0a6e)))) (q (q (q (w 0x1c6438684950fce 0x484366483580ca 0x20d41ff84090d82 0x85c10a86b10dd2) (w 0x1b3603287190e06 0x30e06180c90de9 0x18b2415c0cd1055 0x2bc1f383310772)) (q (w 0xffc20486c1079e 0x1c6424a86cd106a 0x196032870d0e06 0x18b60ed81dd0ac5) (w 0x36a349c5350d25 0x92415546cd8126 0x64241ac26d04d6 0x17542da80d90072))) (q (q (w 0x177433484a49103 0x18b2334c1c30906 0x22460ed81d91136 0x13e244dc01f0871) (w 0x99a349c5590d26 0x362458c249051a 0x7c06d48b38b6a 0xc8c190835e916b)) (q (w 0x22de24384348647 0x22e60ed81d904f1 0x122245dc13d0321 0x7042a944898906) (w 0x1a7e161869e917b 0x127c1bd88270a95 0x218e43180a0904f 0x114245fc1331069))))) (q (q (q (q (w 0x76443948c18076 0xe7422648c383ba 0x21c2c448c58736 0x231e09e80db01b2) (w 0x10ca460c0391181 0x4f444d48c98852 0xe0c1c384389137 0x191404a840a9197)) (q (w 0x233631c86051012 0x233e29380cb0515 0x121c45a87af1165 0x19a409284350872) (w 0x4962da88811196 0x121e13585130ab5 0x2302334c3870865 0xf3c1f347af8852))) (q (q (w 0x2ea465c3311167 0x10a40b885c90b0e 0x120c45b40bb886e 0x12840e0854c8b0f) (w 0x23461728306916f 0x218a457c249115d 0xc419448d3810e 0x22d405d819091ab)) (q (w 0x152418340038006 0xeec1b140bb84e2 0x12843e388b68a93 0x56e258815a8f8f) (w 0x22de1e7811b0901 0x16d4440889f01b5 0x227e00e81909103 0x22f246bc417116d)))) (q (q (q (w 0x4f40ca48bd8386 0x36c01c88d291b3 0x49e093819301b2 0x65246dc527115d) (w 0x120246ec0db1092 0x24c46548df8242 0x21b608f886c91c3 0x36c0ca8093117d)) (q (w 0xf3c05783e6917f 0x1b2e365883491c7 0x49a46ac12b11a9 0x175445f48e591b2) (w 0x22fe0c580cf0b6a 0x6ea473c53d0ac5 0x23a611982270cce 0xf0408880fd0101))) (q (q (w 0x3f6064806b0026 0x44603783c10101 0xf04267834d0755 0x19ac25148eb80de) (w 0x19cc26648ed8c0e 0x162420d83648ce7 0xb0c46848ef810e 0x80410485de91a3)) (q (w 0xb4c175876691e3 0x5fc22e48f38612 0x4c30748f589a2 0x23de37f8017001a) (w 0xa47cc2f70631 0x20d410088630266 0x95c06788bf1102 0x18ac32c85d50316))))))) (q (q (q (q (q (q (w 0x16d406c80db010e 0x46c35840038c66 0x1b2c00183630776 0x1bcc369818b019e) (w 0x1b8412486e90e1a 0x1b0405788e30662 0xe38183ff0812 0x282431c61b11a1)) (q (w 0x36406d88b5010e 0x16d412b80ef0de2 0x1a7c47885a50cae 0x1c4c212864d0e56) (w 0x183417845a58da6 0x186c468876685e3 0x109437886570666 0x2342306c41b083a))) (q (q (w 0x18323a4c69f0e92 0x80410487670766 0x1d2437987130da6 0x64a306c41b083a) (w 0x49a440c3090f3e 0xcdc2da85d5111e 0x49e21286f10cae 0xc2a450c8a10c29)) (q (w 0x49c1d988a111e6 0x95c20e841b0c1a 0x92437987130da6 0xc38d87490dc2) (w 0x642001c6e90e1a 0x234c09e889b0176 0x196442580d901b6 0x18ac30d85b50baa)))) (q (q (q (w 0x238c19883630c66 0xffc20484230d82 0x2ee37986d304ae 0x1614070809901ed) (w 0x153c47885390b72 0x1cac42588a90d3e 0x195c32685b50b7e 0x10942d286c105aa)) (q (w 0x3de37987130da6 0x9c42ed88bb1011 0x212c06c82e3016e 0x186c2da85d5060e) (w 0x212138c54f0d36 0x105407e802b1066 0x46c05786cb106a 0x9c416a86c10057))) (q (q (w 0xecc20f83f70a72 0x1ac407b83ad0732 0x7fc10982010412 0x1bcc38a87130da6) (w 0x33c0c580650e2e 0x1c0c37480030176 0x209c27040f78e1a 0xc2c30986590e56)) (q (w 0x22ac32b42718732 0xb9c44044e1884a 0x23a401545a582c2 0xb54360841f07ee) (w 0xecc1dd82710d62 0x3dc27083ad0732 0x1c5438986d50176 0x19438b87030de6))))) (q (q (q (q (w 0x9bc15586e90e1a 0xae067818b0006 0x213406c80b701bd 0xc1c30886150bae) (w 0xb0c29d82e3048a 0x2ec47888ac8177 0xd941b185bb0c66 0xba420e84230c0e)) (q (w 0x2ee20084050812 0x1b0405788b30662 0x1c4c36983ff0812 0x226c01040f78de6) (w 0x20241bd8381027a 0x194c123884b084a 0x1a6430185b50cb6 0x152c34d86950d2e))) (q (q (w 0x8242ed8767093e 0x127c1b240218402 0x1cac3dd854b1126 0x184430986150e4a) (w 0x107420d80210612 0x863a482e90a6e 0x1b4c001802b01ee 0x1c0c38686f30e26)) (q (w 0x186c18340038dd2 0x18cc17282c10057 0xd0c20383610ece 0xf3c45b83eb0d82) (w 0xffc37987130da6 0x84c10082090d62 0xf3c1f540f78dd2 0x22fc31983610686)))) (q (q (q (w 0x106c20e842301ee 0x9c63d6842481ef 0x1624214816908a1 0x18fc1a6870f0132) (w 0xcc44598413081a 0x36c1af8093010e 0x1e0c42687a901b2 0xb0418386110c2a)) (q (w 0x1d9c17288d70d82 0xd0c13883b306ca 0x1c4c36983cf07d6 0x824100870d0de6) (w 0x177a1fbc2130d62 0xc2c17282eb05a2 0xe4477441f8612 0x1eec06c80db0326))) (q (q (w 0x1b0420f8615109a 0x181c1af88d7066e 0xeec1d986330d62 0xfac09388bf0686) (w 0x32c07b83cf07ee 0x95c38d841d0836 0x1ba437987130da6 0x149c38680030e32)) (q (w 0x64207bc7030dc2 0x235c360412782be 0x16d436688b287ef 0x2332270c6570662) (w 0x36c46c81930072 0x185442687bb01b2 0x181c321840b083e 0x1854183441f8bba)))))) (q (q (q (q (q (w 0x1a1c16085d7909a 0x101c1b287670c1b 0x80410486b107ee 0x1bcc38986d30426) (w 0xe0c20f46438dd2 0x190c45f863306c6 0x1bcc38986d30846 0x1ba4174870d0e32)) (q (w 0x15fa20fc41b083a 0x180c2da8639048e 0x1bc432b83370666 0x18341fb457f884a) (w 0x80410486b10ece 0x1c4c1b286d30426 0x1eec44943f78de6 0xc2430886150e4a))) (q (q (w 0x15fc1d9836507ee 0x1b4c20e841b083e 0x1c3438c86f30e26 0x3dc38d86e905d2) (w 0x3d2001c0030e06 0x213c06d40f58702 0xe062a0855c81ef 0x16c41fbc83706c5)) (q (w 0x48420a8480883f 0x10d427f85508c1b 0x19640e181bf0382 0x47424045518e56) (w 0x102436083cf0c87 0x15442f0469787fe 0x193417682ef06ca 0x1bc4212857f0666)))) (q (q (q (w 0x1cec448821c8d97 0x18ac31486030aa2 0xcdc1af47498c66 0x2e41f588090686) (w 0x8723d6c0b5016e 0x16ac2a887251172 0x6422a8c0d90b5a 0x10a40b38437105e)) (q (w 0x20be1af834b104f 0x2e4404813d066e 0x17ac3a48551016e 0xecc31c83650c3a) (w 0x195a2a8c6cb0776 0x17ae212857f110e 0x128417682ef0bc1 0x1c942e8854b1126))) (q (q (w 0x16b42d585b10e56 0x103c07e46cb8a6e 0x1834240801b0dea 0x1b0446983cf0146) (w 0x212c06d80d90d0e 0xd9411d811f0d96 0x17ac1dd83b30d62 0x106c44b86970aa2)) (q (w 0x1c4c3698257083a 0x1c5c38186f30e2a 0x1c34001830300ca 0x2bc45845518e36) (w 0x9dc12287668c1b 0x20dc0c987ad0416 0x16ac2d887250ba2 0x101c31c83650d0e))))) (q (q (q (q (w 0x47c0af86c10d62 0x134c18e81fd023a 0x18fc0eb822500ea 0x150429f82f50376) (w 0x12bc25885070a22 0x1b541ff855f0ab6 0x1bcc38a87130da6 0x212c1a541fd8ad6)) (q (w 0x16d43c188850c3a 0x195c32585610c72 0x1bc4212857f0666 0x82e20d841d04e2) (w 0x7f437987130da6 0x1c6c20e841b112e 0x1c5c00185510e32 0x15fe386870300ca))) (q (q (w 0x133c34bc4130c7d 0x13f427c853f08fa 0xbd425885590abe 0xeec358811f063a) (w 0x62c0ff857f075a 0x1c642b587150daa 0x19438b80030aa2 0x1c4c36985ea88fb)) (q (w 0x106c20e870d0de6 0x12c435486928aff 0xc7417082f5115a 0x1ac41b2823b023e) (w 0x15fc1d683bb0766 0x106c44b81fd08fa 0x1c4c36986d5083a 0x1c3438186f30e2a)))) (q (q (q (w 0x154438c856b0e36 0xe03287170006 0x18fa032c1670321 0x1ff413c41fd86f2) (w 0x8ec08f831c84f3 0x116c0fb81ba88fb 0x12c4287854108be 0x1f722a8c55f0ab6)) (q (w 0x15042ac457f8f36 0x1a4e39382468bd7 0xd7a365c3ef0005 0x4c46a46d58662) (w 0x1d2600683408e4f 0x1e6e20482d50fc5 0x181a3d6c7ef060d 0x823f1c41d0836))) (q (q (w 0x231c0c840218176 0x2ee2da85d51096 0x18e22d2c2010b49 0x4a43f7c41d0836) (w 0xba413c83370666 0x175410485f68ffb 0x101c31988a30c06 0x16941d9820b06c6)) (q (w 0xba413c80b9016e 0x18cc41745f78ffa 0x187409480bb027a 0x106c2fb87ef06ca) (w 0xba413c80b9083a 0x1a4c06c40bb8ffa 0xccc3f781291012 0x23c209ec2e9066e))))))))) (q (q (q (q (q (q (q (q (w 0x18a4456873b11ce 0x13341a5835f0c66 0x1fbc1b286710c3a 0x106c20e82e90fc6) (w 0x19640c68124899b 0x101c319862b1146 0x13341d9820b06c6 0x59c2d2841d0836)) (q (w 0x49605d8165027a 0x362266c75b0b95 0x2d40c985a59092 0x924141872102be) (w 0x187624a84ea8bef 0x1eec3d4867b0861 0x6ea218c6150c2e 0xc64118c231044a))) (q (q (w 0x188e311834a8ce3 0x1a4e27588a30d01 0x1c86308872504e9 0x117c22d81f70309) (w 0x20be426883e8eb7 0x2202216c48f0859 0x1b14133448f82ce 0x20ce39d85628d8b)) (q (w 0x1e1e29b87870611 0x209a41ac0610211 0x2bc133483f8662 0x213e2da88069093) (w 0x1f74170869b0a8a 0x14dc16a84090f36 0x220442486be9103 0xc12482931103)))) (q (q (q (w 0x221e36587070dc6 0x843fe81650279 0x1bb436388870dbe 0x1b8c38386f90dfa) (w 0x1b1c09240218d96 0x1be426e86fd0dda 0x1c142b282b90dbe 0x1c1c00182570042)) (q (w 0x1b8a010c6cb0dc6 0xa4c12487071102 0x49600186cb0dbe 0x106409ec3e11029) (w 0xa4c09287050aca 0x1b2c001818b0dbe 0x4940b380ba824b 0x95c010846b0df6))) (q (q (w 0x1bf437686c70006 0x1b2c37187070df2 0x175444788e48043 0xc24174888d0b6a) (w 0x1c041dc82150862 0x1b1c12b87070042 0x1b2c37186f90dda 0x2ee035807c8043)) (q (w 0xffc20486430d7d 0x1bb436383bb0416 0x1b2c01086f90dfa 0x142c28f87b50d5a) (w 0x1bfc15c85330dbe 0x8414f86cb0d92 0xa7c18c41258006 0x148417c85f703fe))))) (q (q (q (q (w 0xc010829f0ada 0x4cc41f83e68833 0x2bc133826d0a32 0x10c61ff84090d7e) (w 0x82c1dd87b50d59 0x1b1c36486ff0e0e 0x10c42b686fd0dda 0x10c614f846b0df6)) (q (w 0x1b7a285c6670ce1 0x1be409284190862 0xc36580210ada 0x10661f088b0824b) (w 0x1564362815b04c9 0x6420adc5070a1a 0x8f4099827309e6 0xf840b3826704da))) (q (q (w 0x56c299846b0df6 0x142c17084190dbe 0x15b40928705102a 0x1b2c36486ff0316) (w 0x4960018021053e 0xee430684bb0d7d 0x1c043838537092a 0x1b2c01086f9024a)) (q (w 0x15a409e88b082b7 0xa7c0c5815b0e0a 0x4f636580030042 0x99c356851911bd) (w 0x1afc34980af042e 0xee410583ff0812 0x1bf437686c704ae 0x12540018021053e)))) (q (q (q (w 0x1b7c37c81250e02 0x13620adc6cb027a 0x56c383420b8742 0x189c1a5415b8d96) (w 0x16d434383971096 0x9c432b86bf11ee 0x112420b8413081a 0x62c23d83b90fce)) (q (w 0xffc38086ed0d8e 0x15a43a688150a66 0x4f436f815b0e0a 0x1b2c010829f024a) (w 0x10ca001c18b0006 0xd02010c333093e 0x5b413b4125871e 0x177c2ed85850252))) (q (q (w 0x56e107830a827b 0xf9a107c2cf0a99 0x14dc39f434b887a 0x12a42ab4419897e) (w 0x11ee33d84e48863 0x10ca25dc04110cd 0xefc275450b8926 0x13041a2844c8bef)) (q (w 0x13a44148424889b 0x189e23d86508983 0xf9a321c4b50ab9 0x554220466787a2) (w 0x14742994671895a 0x147423585328d0f 0x116c031845c8d27 0x1b2e23885328d8b)))))) (q (q (q (q (q (w 0x1bfe233842b087d 0x60c40c47fd8926 0x14840248544902b 0x159436540498492) (w 0x119c21586c4907f 0x119c29948678a3a 0x124c23d48818a3a 0x12a43a2883e88f7)) (q (w 0x1a7634e84e48e8b 0x10d23f5c7eb0ac5 0x1cb42a948878852 0x223e202849b0fce) (w 0x224e16988bd0615 0x190244dc42b0a35 0x93446a48a1859e 0x228e1f3826d04ce))) (q (q (w 0x1a3c18287fb0ac5 0x141434186130d42 0xc9c192823f059e 0x16a192c2e90a6e) (w 0x1d408b405b8b36 0xc9c19087ce8a0b 0xc9e0e881588643 0x1bb22cdc4170ab9)) (q (w 0x99a3fdc6f307de 0x197421b48a9853e 0x1c8418348ab8be6 0x22b606483ea8e43) (w 0x139245ac4a90881 0x97245bc4330e46 0xd3c1f548bb847e 0x166e249859a917b)))) (q (q (q (w 0x12e22f5c4a90bd5 0x14442ab48bf83a6 0x1fce16987f2918f 0x8fc466c2e904e9) (w 0x23663d4861491af 0x99a46fc21509d1 0x212295c50d0a56 0x14ca472c3c300c2)) (q (w 0x134c27a48e9853e 0x110c193843e91df 0x6960bd81a4864f 0xa2a3bac7750515) (w 0x159429948f38a4e 0x23f60bd828691f7 0x5c247fc46b11f5 0xb3c18349018b8e))) (q (q (w 0x24160f884d89207 0xa0a3acc21f0eb1 0xfe41b249078a4a 0xbbc3b34909870e) (w 0xc40ac490b85da 0x243e2b28760921b 0x6ea488c42b0ca9 0x940cf43818702)) (q (w 0x18ec12e4913805e 0x14dc16d87928c77 0x245616c854e8f27 0x352488c4691221) (w 0xfbc36345d78bae 0x19f6058867c8d8f 0x20e2363c6c70da5 0x1ef427446d382fe))))) (q (q (q (q (w 0x17f62fe85629073 0x109248bc3b909d1 0xeec21249198812 0x24761d288569237) (w 0x93c141491f88ba 0xe540e984b69243 0x12de28883e683a7 0x102a3a8c7510b99)) (q (w 0x1494369492386fa 0x13f41d084da8da7 0xe5445f43a189ea 0x1261498048872b) (w 0x226a362c51d0d89 0x15943a248bf8a3a 0x242624189088e8b 0x1f1a253c483094d))) (q (q (w 0x46c07e47c7837e 0xf2c1b383c881fb 0xf2e21487ce8793 0x1dee36380990ef5) (w 0x157c24385110695 0xd2e05784170ab6 0x492393c0170e4d 0x157c28883e70062)) (q (w 0x105c057855b090e 0x157c0e981088f9f 0x79c266818e924b 0x63e44281671186) (w 0x7c46080870b09 0x1c9412f843704ee 0x17342e587770cb2 0x4ec21487fb047e)))) (q (q (q (w 0x177c0c886c702ce 0x4ec11f818f02ce 0x63e3638885090a 0x642266c14104bd) (w 0xa64299416982d2 0x11dc47d48858a42 0x23ee1c7855e9187 0x97a493c4771109)) (q (w 0x11d40d048ab9156 0xabc15882729253 0x1ec63d8844e9257 0x157a496c1dd03b6) (w 0x1b44326492f8962 0x51a498c4950fce 0x78c2744147837e 0x70c253493383b2))) (q (q (w 0x1d9a49ac4e509d2 0x10dc21a83850932 0x14541f343858d8e 0x132636384c8886f) (w 0x1eaa28ac6c70c79 0x1b1c2bc463d8d8e 0x1e36380068af3 0x16222bec6c70af9)) (q (w 0x1b1c40445898d8e 0x161636385848f57 0x17822efc6c70bbd 0x1b1c2ed45e18d8e) (w 0x160e36385828bb7 0x6ba2c8c6c70b21 0x1b1c2d341af8d8e 0x1d9e36387668b4f))))))) (q (q (q (q (q (q (w 0x234a404c6c711e1 0x1b1c09448d38d8e 0x4f6363813c8253 0x18ea478c6c71215) (w 0xfc4381463b8d8e 0xfd435a46c78d72 0x24de363890b87de 0x5ba493c565124d)) (q (w 0x191249cc5850b92 0x248e49186458c0a 0xa1a49dc5850bbd 0x11a422e493d8e6a) (w 0x1b5a49fc42b02f6 0x1aa24a0c6f90276 0x16142e1402b8056 0x16241b24943828a))) (q (q (w 0xc2c1718808928b 0x17f43e64947860e 0x17f60b584cb05de 0x97a1c6c38d11f5) (w 0x9c0d048fb8276 0x4b440e4949834e 0x97400e8942903b 0x73418e494384b6)) (q (w 0xbc60d782f09297 0x1f624a6c28f102d 0x1484140828502e6 0xa4443747d98532) (w 0x149447e40a98152 0x253e3dd86a291fb 0x24fa42fc15f10bd 0x10c42b49518a4a)))) (q (q (q (w 0x255609d819492a7 0x255e22e804d08b5 0x1f324acc3531159 0x14dc39b495b82ce) (w 0x257e1f788f692bb 0x257a4b0c49d0ecd 0xdae1b5837106ea 0x8fc0ca879d04b5)) (q (w 0x243421f43718276 0xcfc22243758882 0x7600e81428f3b 0x50e15f82cb0bc1) (w 0x257e12082430c79 0x258e16182d30ecd 0x21ee48b887b0d01 0x1c524b2c50d04c9))) (q (q (w 0x1341ab436b86d6 0x259e12c830a8e2b 0x1f5e3eb83db10e5 0x97413a80871285) (w 0x198c0b6823f12b6 0x14dc16787db0fe6 0x1cac35485970c06 0x198e174895d0d42)) (q (w 0x1a8624c84970ecd 0x96a3f9c0f70615 0xba424749438276 0x1e7e3cf8194891f) (w 0x66c3f349698616 0x25744a781928337 0x253e10a82e902ce 0xc2c3c3861b1119))))) (q (q (q (q (w 0x11c1ab496b8772 0x25be09485da92db 0x96a4a2c0971289 0x91413949718482) (w 0x24ee3e3893a92e7 0xf4c12880c108ad 0xd8c1c1842488af 0x19a421249758766)) (q (w 0x1eaa334c3b30666 0x15324bbc5db02ca 0x1d9c4bcc53b058e 0x13a40e184e492f7) (w 0x5bc2c885c492fb 0xbac17285de8b23 0x2606016810892ff 0x113a4c1c4ff089d))) (q (q (w 0xfaa0efc1df03ce 0xe6427441e78086 0x12842a6439d873a 0x6540ec8170889f) (w 0x139438841718322 0x6440a381928e23 0xb7c0d7860a828f 0xb2c09f8260835f)) (q (w 0x113e169844e85bf 0x117a305c9010bb5 0x4b40dd49018306 0xa1414382f305ee) (w 0x17140b8498586d6 0x8fc09a87328b8b 0x111625a84448e67 0x13a399c13b0e65)))) (q (q (q (w 0x80c2ed404f80d6 0xb1c4b84987841a 0x1a60f2806892e3 0x79609a82d704c1) (w 0x10fa4c4c50f087d 0x6ea4c5c42b08ca 0xdac17a41bb86d6 0x1f0e1b587c285eb)) (q (w 0x1eca310c36b0c41 0xdac42e47b386d6 0x1ed61b587b490bb 0x1a32006c36b0019) (w 0xdac3b9468d86d6 0x206e1b5881a8ee7 0x5a009c36b0025 0xdac2a8401786d6))) (q (q (w 0x3f61b580fc8aa3 0x8c23a4c36b0e91 0xdac3ac423186d6 0xe061b583808eb3) (w 0x1f62393c36b0e4d 0xdac40e47d986d6 0x207617385de86d7 0x11cc0a684ad0881)) (q (w 0x263e02e8032931b 0x177a4c8c50104b5 0x153a4c9c2bf0596 0x4ac13449919322) (w 0x8b40dd4995825e 0x3940dd49978442 0x2666084810300be 0x6ea4a6c1511299)))))) (q (q (q (q (q (w 0x6ea17ec2ff05fa 0x130c27442f385e6 0x266e11482f485ff 0x62179c2f705e5) (w 0x158a00cc0c1018e 0x123449f42f7898e 0x96a49fc5251222 0x44c0dd41c7838e)) (q (w 0x23f4367411385fa 0x12a44c4412f825e 0x262621884730d9f 0xc721adc37d06b5) (w 0x30437a499d8462 0x247c22f499f818e 0x11724d0c46f123f 0xe5401949a3891a))) (q (q (w 0xefc2604033888e 0x269e4a981a6934b 0x12341d281bb045a 0x11bc39a865503f2) (w 0xa1c12785170502 0x11bc34349a98a42 0x26ae0a688468d0f 0x6ea4d6c4d108b9)) (q (w 0xe3c25c49af896a 0x5240dd49b18882 0x26ce133826d0496 0x158a4b0c49b12c1) (w 0x24cc49c49b583c6 0x86441780d8936f 0x26e61038308905f 0xd8220fc41f01b1)))) (q (q (q (w 0x5ec4d449bb906e 0x26fe0bd89a0937b 0x3523ecc2fd0fb1 0x1fac43949c18fd2) (w 0x270e09988868fd7 0x1ff24e2c8310655 0x10923fec4e50662 0xc3c49049c7877e)) (q (w 0x14844df430f8eb2 0x26fe07b83069243 0xa1a4e4c4751109 0x39c08040bd817a) (w 0x272e23a85328203 0x4ae095812d0341 0x26aa4d0c51d1341 0x215c23149cd8a1e))) (q (q (w 0xb8e171881c88c7 0x145c12789ad0375 0x207629282fd0516 0x26f20e2c1c5035d) (w 0x266c18d49bd8532 0x1cca4cdc11d100a 0x7b43b947338272 0x19842ea806483db)) (q (w 0x273e214813b086a 0x245a48ec91d0eb5 0xbd418e49d18cf6 0x6542e3898693a7) (w 0x1e04312417182e2 0x1dfc3ac81a68b8f 0x1dfe4d1845e8c4b 0x8c24cec2f51339))))) (q (q (q (q (w 0x2d408c42318bd6 0x1046208855a8bd7 0x24f24d1c4b10375 0x7ac27a493d8a4a) (w 0x141c43249d583ee 0x240ac49d78aca 0xdd40e5844093b3 0x150447a81ba93b7)) (q (w 0xbf408b49dd8a1e 0x216e42d888693bf 0x26ba4f0c1d70ecd 0x9043b349af8a82) (w 0x156c4d7855e93c7 0x279625a855e935f 0x1bba4f3c2071325 0x4d412d49e98fee))) (q (q (w 0x1c40fd846293d7 0xb4452407180ea 0x2a612480a8805b 0x26ca0fdc52511e9) (w 0xc4c1874463932a 0xc4e2418960861f 0x1c2350c4830d41 0x5ac496407183ea)) (q (w 0x23d609d8064914b 0x4921c2c5870709 0xf9c21e88a30012 0x99c289855d0a32) (w 0x228e057826d082e 0x23fa1a5c34b0f9d 0x20c440a47cf8a3a 0x157c2a089a291ff)))) (q (q (q (w 0x174447a492d8ab6 0x141c289828a91eb 0xbf4036811292c3 0x44e0af877480db) (w 0x16aa01bc03700d1 0x4e412f40698f16 0x26564f481948eeb 0x36239bc9830e6d)) (q (w 0x81c2f049a3909a 0x145c14249b38422 0x143c2ad49e98a12 0x24fe0fc893e93db) (w 0x171a430c13b10c1 0x202c2e3c7770cb2 0x9840a0863a93df 0x25fc18342df85be))) (q (q (w 0x27c610a88dc8c77 0x1b9236ac3430da9 0x27bc38646e587e6 0xc74111877293df) (w 0xc1c4f383088447 0x4224f3c97f0ee7 0x45a4f9c05d015a 0x7b418f49f580de)) (q (w 0x11bc44241ed8636 0xa6409789a893ef 0x1952097c17b0892 0x248623789210096) (w 0x36a34bc40d0d2d 0x27e62fa89a98b66 0x1a1a4ddc9bb0b61 0x25fa343c2a30ad2)))))))) (q (q (q (q (q (q (q (w 0x54c3ca49fb8422 0xcac32a49fd8856 0x52c0d2432f865e 0x304197827d05fa) (w 0x24fc4a841a5818e 0xb0416885de84fb 0xc1c4fd830a927f 0xb1416b85de92a3)) (q (w 0x1dc619b877093f7 0xd024ffc141099a 0x6ac4c94a018712 0x13a0d5c9e712a2) (w 0x90412e495180a2 0x1fe605287f893cf 0x12c501c047022d 0x9840df830a940b))) (q (q (w 0xa243f34a078596 0x10d421386c49413 0x283610981949417 0xddc00980170651) (w 0xf9a19dc33f0676 0x343a48017065a 0x24b23a4c3770026 0x46c4924a0f82fe)) (q (w 0x283e0968a0e9423 0xa02509c0c1065d 0xcfc1944a158096 0x17162be85c4942f) (w 0x65250cc5a50329 0x474492496792ce 0xc1c17288089437 0x9640ca4a1d8616)))) (q (q (q (w 0x186c2ea8966943f 0x231e46383e692cf 0x1f324ccc11b1331 0x2542510c2ef02c2) (w 0x17843394a238686 0x289617986208ce7 0x157c2a084b11339 0x8fc4a1499d8ab6)) (q (w 0x63e3c1818e944f 0x17fa034c06901a9 0x4744ce4a2991ea 0xa8c4e5499d882e) (w 0x26c4e088fa9457 0x26ee4dd80da9383 0x26c516c9f904c1 0x105c2ad4a2f859a))) (q (q (w 0x1d141ef843e9463 0x2341b047458952 0x262429f833a811b 0x14fc21849898862) (w 0x1bfc26783df0676 0x111a519c4a910ce 0x14243a24a3587be 0x6ea284c471107e)) (q (w 0x15044d5899711de 0x1d1623984a90a1e 0x28ba41fc8f104e9 0xddc19648ef8276) (w 0xdde49f8946865b 0xecc4a3c4070849 0x28de1008308945f 0x28da1bbc37705ce))))) (q (q (q (q (w 0x8441714a3785d6 0x251a51cc30b060e 0x19142054947876e 0xb44104830a8817) (w 0x28ee4fd825c8c8b 0x26e204fc09f13fd 0xb9e51c893f05ce 0x1ebc16f49b98c0e)) (q (w 0x120c242871085bf 0x27fe49f8a388e23 0x28e604e80970b11 0x28f61c58389087d) (w 0x36a51fc77b127d 0x85c0ca4a418ef6 0x6e40da892c9487 0x34e1de80d28373))) (q (q (w 0x1ba21dec1570f39 0x286a3cec5650ad6 0xb943b34a1b882e 0x25fc12085ce948b) (w 0x64a523c2091012 0x16cc2e886190226 0x1d9a089c2150b62 0xfbc37e4a498666)) (q (w 0x21be058886e9497 0x158a525ca4b0e25 0xbe423e4a4d8ea6 0x1a262678688949f) (w 0x28ca44ac2971129 0x5844bb4a338aca 0xfa4418885682c3 0x117422f8287099e)))) (q (q (q (w 0x58409482769063 0x25de11f8097013a 0x1fae177816b0fd5 0xa2a180c1f90601) (w 0x85c3df404d809a 0x294e1f9870294a3 0x7640ca4a5587da 0x13e252bc13b0faa)) (q (w 0x73c1ba4a59874a 0x4c1ab41cf8882 0xb4c4b44375873e 0xbe43a749698412) (w 0x27ae16c89ea8e9f 0x21ae0ab886b0f29 0x21fa52dc40106c9 0x119c22143b7876e))) (q (q (w 0x18840fc893c90ff 0xc4a310c1b102fe 0x1de252ec53b0a72 0xbf252fc0db0126) (w 0x122a530c949045a 0xa74231448b8052 0x299600186d694c7 0x299e096813108bd)) (q (w 0x247a193c471064d 0x4b6098812d0022 0x1d9a098c38306b5 0xecc3b3435b8736) (w 0x29a61cf8356923f 0x1bd2535c7e312fd 0x29b600880150016 0x4b2537c3ef0c1d)))))) (q (q (q (q (q (w 0x2c5374a7187de 0x2e5368011002a 0x1bd2008c5690719 0xbb4473438d87de) (w 0x196428184cc94db 0x17ca281c1410eee 0x229409e48f591ea 0x32c17c828a914b)) (q (w 0x32c0364a6f8a4e 0x8fc167872094e7 0xd661ac843294eb 0x1362219c44d0ecd) (w 0x113622f845b03ee 0x23da53bc4750f65 0xdcc1b4836d071a 0x25c2be43698016))) (q (q (w 0x1ddc395899086e7 0x27fe52089fe9323 0x1c6a53cc4091261 0x10142124a7b8b2a) (w 0x195c4ba4a7d8766 0xd343444a7f906e 0x72c0e883a09503 0x1d440c841cb8362)) (q (w 0xe8624a86d08323 0xe8e04283a300f9 0x15b436546d18242 0x2a0e29082970ea3) (w 0x10fa542c11d0211 0x2a262388a878956 0x173a545c12113e5 0x85443d4a8d859e)))) (q (q (q (w 0xeec0ce8646951f 0x191e21488aa833b 0x3620b6c16d0ffd 0x16943ea47ff8072) (w 0x1054207800c8b4b 0x2a4616381609157 0x2a4e16e849d0aa5 0xbc21bbc77b06ed)) (q (w 0xdec19c4a9583b6 0x191e09d8646952f 0x98243fc42b10fd 0x1f9254cc1c1037e) (w 0x177a54dc23f0136 0x194c32f4a9d8fc6 0x2a861f786da953f 0x107a088c11109b5))) (q (q (w 0x123449e4aa3816a 0x2ca310c3e90c42 0x19fc45340b38012 0x180c33287b0914f) (w 0x196c1ac87468f63 0x10a434786950f06 0x110c1c7848a86b3 0x114a245c1530882)) (q (w 0x1a8a229c8230c62 0x18c62b186a90f62 0x2172073c0e70229 0x834275465b823a) (w 0x1b7655086dc8d1f 0x262a3d8c5231501 0xfaa4c5c33b0956 0x158a540c0cb0a4e))))) (q (q (q (q (w 0x15ac1184aa185d2 0x1ec623287b08463 0x24b2539c11b14e5 0x103c1fe4aa58ad6) (w 0x2ce00780b287fb 0x402553c1290c71 0x3ac0484101881e 0x2aa619e88b28123)) (q (w 0x206a040c06b0101 0xa4459481b904a 0x209619f88b28053 0x136245ec0c91179) (w 0x11a44d54aab83f2 0x2741b949ab8856 0x1ad404d86be86e7 0x212236dc6db155b))) (q (q (w 0xf643d14aaf8a2e 0x99c13f858a87b3 0x7e4145427f8492 0x162e292817f0da6) (w 0xe94369c0c510ad 0x3c324845d0516 0x9241e9851b056e 0x9fa3d1c5250856)) (q (w 0xf4c15d87a3014e 0x9aa13fc42b0a4a 0x6ec0aa87a3814e 0x9fc00a824902fe) (w 0x11042568aaa9563 0xa2c14381bb04c6 0x54124808b0b16 0x117432483a504fe)))) (q (q (q (w 0x22e292842b1562 0x162a131c15504d5 0x22c13181bb0da6 0x2ac4324845d074a) (w 0x1494007801504fe 0x4a00ac2490856 0x146c1e8833b150e 0x215c025828b056e)) (q (w 0x19c40dd824908b2 0x1494096842b03f6 0x55c37a408b899e 0x1e54194427f8306) (w 0xae413f44598886 0x117c0c1845909da 0x4b421580150116 0x116446a843f0a4a))) (q (q (w 0x10ac045845f0306 0x22e292812d002a 0x60c195815708b1 0x54215845d08b6) (w 0xda213fc525025a 0x123222cc45902ae 0x60c324804b0b16 0x54124842b08b2)) (q (w 0x22c13f8525025a 0x5422c408b84fe 0x240200ac00b0856 0x5413fc52506a6) (w 0x222a00ac42b0116 0xbe4483408b83e6 0x27120f9c249051a 0x9240548291017a))))))) (q (q (q (q (q (q (w 0x2f6060832a8153 0x55417e828b0096 0x1c5a195c24902ae 0x116e00a846508ce) (w 0x2c22a85250655 0x44c06d432b802a 0x9ac04980b1133e 0x92435c86d90656)) (q (w 0x1494054846908ce 0x116c00a800b08aa 0x115423381f30dd2 0x3141f540a9802a) (w 0x44e29283cf0152 0xfaa0f9c15704d5 0x7ca195c525019a 0x44c1c641f38162))) (q (q (w 0x9241e7832b03e6 0xdbc26c40a98152 0x55444e41138922 0x2a438141f385e6) (w 0x111200ac01508ce 0xee426040a982aa 0xcec21f432b842a 0x11163bb8942871b)) (q (w 0x154c0ed837f0ecd 0x224c34f830b060e 0x115653e876686ff 0xb4c18281c30a99) (w 0x116e23489fc8387 0x2252248c0b110d5 0x32c3a7451b8a42 0x192623286888b17)))) (q (q (q (w 0x198a1fec3d107f9 0x2c3a24325864a 0x1a262b5899c8cc7 0x2772339c4850ce5) (w 0x46c036469f8a0e 0x1b4e090881a80db 0x15421bec37d1245 0x1494418455194ce)) (q (w 0x5b605c816c8a4b 0x56a1bfc48906fd 0x341b4415b85a6 0x1d162b688e88913) (w 0xfe629c83f90a9d 0x1d0229cc5370bf1 0xabc13a474185b6 0x21f443242b18562))) (q (q (w 0x19223a7c56b0952 0x10ac544801306a2 0x17c08243518a3a 0x23d43e2481b85ea) (w 0xba40158aa08f8b 0xeac0fc84d68057 0xd3e064834f022e 0xcfc26bc4370885)) (q (w 0x26340dd483182a6 0xd7a435c517049e 0x1f2a1afc361152e 0x28a413b48938432) (w 0x227642b844c912b 0xa740d3870906d5 0x1c260b387d686d7 0x254a292c17b0a49))))) (q (q (q (q (w 0x195431283a50c42 0xa6428b824f0e6a 0x12c08b462582f6 0x1c40fc88570faf) (w 0x1d6a038c48d074a 0x4e42c4475b90ae 0x1e2612487888b13 0x21fa474c41711c5)) (q (w 0x57c09988190daa 0x1ea43dd8193032a 0x23d617483068dab 0x12f446f86d50cf1) (w 0x1b5610a83b910ce 0x1a3a06ec05f01b9 0x27342ae4901893a 0x62602081889247))) (q (q (w 0xaf24a1c3a712d9 0x14dc3d342bd8a86 0x1e9e25b8a308a87 0x19c2409c3831025) (w 0x1762338c42b08ca 0x14f629e824505da 0x1eda2ecc3550e31 0x103c2c947b790d2)) (q (w 0x1f863f087e68b27 0x9f60bd827d120d 0x29605680a506d1 0x2252483c3ef0e01) (w 0x25c31e489582ce 0x13be27789da8c7b 0x1fba4b6c7e90b1d 0x1e3448a498d8252)))) (q (q (q (w 0x8fc44a491593d6 0xa3614686dc912b 0x267606680c506d1 0x1b724cfc0c106d1) (w 0x15b426c460d8c1a 0x10ac4d8887e939b 0x1fb24d8c15908ce 0x6c410584d90752)) (q (w 0x251604e89448417 0x12f41dc87fd0ddd 0x1ff6233842b0d8a 0x276e51b89931439) (w 0x13c4095886b0a49 0x119c0fd82991392 0x285440a412b8856 0x235417084f18306))) (q (q (w 0x1b7411e8251151a 0x23fa292c133002a 0x2934481486b8a3a 0xca4060828505c2) (w 0x29ec29b852510d6 0x14bc21f84410062 0x1b1425e851d09da 0x5436e84670856)) (q (w 0xf7440685ae8653 0xe24060872707c6 0x147422084fd11aa 0x5409584ef099e) (w 0x1496233842b0d8a 0x285c1ecc3d9002d 0x149425684ab0376 0x1b1426781fb0a3a)))))) (q (q (q (q (q (w 0x1afa255c4670856 0x1e6c24981cf020e 0x226c29a83fb0f5a 0xf8c1ef83dd0676) (w 0x2054025828b05c2 0x1474255818304fe 0x1b1409582cf099e 0x5436e84670856)) (q (w 0x1e940dd41078652 0xc9c54484ad001a 0x7ec28e81070dfe 0x10ac362812b099e) (w 0x1afa083c01508ce 0x11c2a1807d0236 0xe241e3827f0976 0x73c46a813314f6))) (q (q (w 0x12b421f844109fa 0x93c13d81bb1032 0x2204083823d04a2 0x7ec210851d0652) (w 0x1b1409584ef099e 0x5436e84670856 0xd54233851d14e2 0x4ae36a86d6820f)) (q (w 0x16ba097c921025d 0x6c4215851d0226 0x44e00a89b10366 0x44c1b4848d1029) (w 0x5409789b10362 0x41c233842b0d8a 0xfbc44e418387de 0x119c215851d06ce)))) (q (q (q (w 0x1f0c0c18009020e 0x60c08384670856 0x2444310812e820f 0x119c215829902f6) (w 0x15ec1f787010256 0x21542bd81071466 0x4ae2bd8a83020f 0x1a943d4867b0ff9)) (q (w 0x44c1b641838d46 0x12341b388150f86 0x2c233842b139a 0x44e14b88810ad2) (w 0x7e440c84f110ad 0xfbc089817f09aa 0x189413e4113852e 0x41c089829708ce))) (q (q (w 0x119c21586c50256 0xfcc37b41078af6 0x41c095c3ef0227 0x19541f4812e820f) (w 0x147414182810a2e 0x4be237817b0532 0x1bdc371887b0e01 0x147418783f303fe)) (q (w 0xb84442817b0016 0xfbc237812f097a 0x69c01f8a1282ff 0x5ec005817f1292) (w 0x123432a851711fa 0xa64237812f03f2 0x1ad436d8850807f 0x1aac04d80d282ff))))) (q (q (q (q (w 0x5fc35986e70d7a 0x8c13380ff0dba 0x6944e2802500a6 0xc3c060810d0216) (w 0x22140bd800b03fe 0x2fc05a834305c2 0x11bc14c812f07d2 0x252405e40238a3a)) (q (w 0x5ec14c800b0046 0x24f439a804b08de 0xa640bd803f08c2 0x1fe41b4402388de) (w 0x18ac377403f93e6 0x2f619b809d0a06 0x6aa011c0230af5 0xf441140bf8fc6))) (q (q (w 0x173431587d502e2 0x259c31940d38276 0xb4c2f0410b8a92 0x1c1445086f882ff) (w 0x13ac288859a834b 0xcc4340841707ce 0x26544b380930db6 0x6944a083b913e2)) (q (w 0x214c0d2c6dd042a 0xa4c14d89070046 0xa6c35a81070af6 0xfbc01186d70af6) (w 0x73e1a683ea8367 0x182a13dc0030db9 0x169450c81d9007a 0x9f609d83b9011a)))) (q (q (q (w 0x9fe08383ef0df1 0x1964105852d1415 0x289411781210d1a 0x1b8c35686bf01a6) (w 0x2c22480b51496 0x1a141f781b30af6 0xb6c163813b092a 0x9f2069c9070c82)) (q (w 0x82e32082c705b2 0x82c38887230b0d 0xee409d844901a6 0xf40b840d3920e) (w 0x97c3ea88230482 0x16c43bb85d1106e 0x35e09d80d70b5a 0x35c0498a1b0db5))) (q (q (w 0x292c37187050ad2 0x69413f80d30892 0x241c12b83ef019e 0x286a06bc1070046) (w 0x1b8c38286db0ad2 0x33c12b81718126 0x144c0ff875c8417 0x1a0417c851b0632)) (q (w 0x1c142b488030cae 0x35c05a820b0dc6 0x34c1dc81b30af6 0xfbc06781a504fe) (w 0x41c011890704ae 0x1b8c450870481a7 0x1664069890a81af 0xc49b40d38046)))))))))) (q (q (q (q (w 0xfbc06986dd0dae 0x1bda011c023020e 0xfcc01180d387de 0x6ce4fb857a8047) (w 0x276c105c9750fc5 0x1984427881c84fb 0x109c2ab8493086a 0x24b40d881fb0d3e)) (q (w 0x23bc35f8417141e 0x1be44a088530d6a 0xae436e81070dae 0x1a4c14d81b308d6) (w 0x4b4382857b0046 0x8c1f7846b0a3a 0x240c13e82f0825b 0x186432b897114ae))) (q (q (w 0x16d43bb85d1106e 0x25a42d685b10b66 0x1f543ff85c483f7 0xc2c13e8a9484ff) (w 0x194c30b89711206 0x174c2e887770fea 0x2740fd827f0b9a 0xb3c4b48a2d012e)) (q (w 0x1be4376894110a6 0x4ac08384490dae 0x1b7409686930366 0x8c235857b0572) (w 0x4b648583ef1496 0x8c096856d10a9 0x18ac191827e8367 0xa2e09d85ad0b9a)))) (q (q (w 0x1fd4329861704f9 0x7ec13f85d30ba2 0x27414586590642 0xb3c09d8a2d012e) (w 0x1be435a86d704f6 0x4ac083844907de 0xcba083ca4b0366 0x304063812f14c2)) (q (w 0x8c23586c9137a 0xfbc2bd817b0532 0x4bc1fa8106825f 0x8c096856506aa) (w 0x11ac3a240238b2a 0x5dc4d641078a3a 0x12d93da 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227352682521),(2,32039854985043496312889349),(3,1805979735667294212),(5,163),(6,119860593524869),(8,1139547608681324737),(9,119860593524871),(10,127008962437301),(11,119860593524883),(12,1008906931979452512),(14,10773132750418941878293),(16,1603350193599430733),(17,16711999542),(20,990910125454729349),(21,4686022494354267406391),(22,108313439338637),(25,5111761501465224958596606862622853),(27,1216014785108762639),(31,990879889489010822),(36,1121500773102297223),(38,74356280566225577106915463),(39,7305658333200229924999),(45,14315015698960621871108),(49,1121523314164293729),(50,1333122118241820708),(52,2029367048981818032148),(54,6752283039184582787217),(56,609139043696168096007116611744),(64,7674638256168252833927),(68,1270064574820999191),(69,4169256927622238248982),(70,43985162936342),(71,100067639189659),(72,986406527840714899),(79,13135468944695325073413),(81,118209647976595),(82,10537312390),(84,9335083949869669720237),(89,810733705035423879),(93,6493974569610130817159),(94,34156139355750087683940357),(95,6490685544094578573000795125981237),(97,136353871487108),(105,16711942240),(107,76170222706938443335114793),(110,72845455256526777952116878),(115,986392782737481870),(122,85837127758382136922685460),(123,21542150164),(126,4888607949871806898032869645623431),(128,986376289861664908),(131,1121528813870129333),(133,240180921758612668779923152913),(136,596759340739570269703627743372),(137,16711860320),(146,130307430326404),(147,162738928427044),(148,14647012062339038109700),(149,2039904),(150,5192923330552536312854939442733225),(152,180326148710470),(158,3456759802610970293228846808983953707041439748),(161,15089914069593136472110),(162,10773348923201055662084),(163,89471284000410158097547268),(172,810742502202318980),(173,1441220604597739537),(174,1026919682631049348),(176,2150098843603716459575852614696964),(180,1333122117302255623),(182,463901001544572935),(183,10847144907794660253702),(184,5050914271444790653323731928612885),(191,123617277219031559224901678),(193,14131327483777693655137),(194,819750800968704134),(195,1035923583082487942),(196,1035927981531652233),(199,1022569606016082725675769102377),(200,1955580074337119797268),(205,508960090381033492),(206,3579082717203525869585),(210,37887338761234478470709097815060324377),(213,122113314269304002955452469),(215,307041168638452088749129302044),(219,4686035995257544867895),(220,1153060609002799291),(221,102266259734690),(225,114859759342613973703311405),(226,307041168638452088749129244700),(227,11363685274753373192237),(229,9445818460808271995045),(231,9076838533990616522902),(233,131957302001805),(239,1612345298024652847),(240,1396146124410445839),(242,11363433064927097757716),(243,9076766473643772420231),(244,129359121261711106125381646),(246,77380587498735597457260704),(249,8449478085502700003490),(253,382498151756754483437246281128715907047460),(254,136354073264205),(261,122416727221059599343558722),(263,14020088513050138124341),(273,633901772789642017668414570641),(280,9335137994714264248482),(291,1396149973036507155),(298,837769598330101906),(305,1031423832416952468),(312,53332488618054),(316,279253416017076246),(317,1026874044844417049),(320,855785096552431766),(324,2892057),(326,106115288719412),(344,1396149423549374486),(345,126941712344346214680379418),(348,1153058409375260853),(349,1108009767241474203),(350,986392784549593242),(367,3992252636027388420945029496366954374639050772),(369,14905446628856175190060),(371,122113314206249757130022941),(377,869299743725289634),(378,106115691282594),(379,14093884496544566591535),(382,105015642783906),(383,13577312601638340788271),(384,1076465876877131958),(392,1153027619291398207),(393,309519165997544756919495245870),(402,38388006967746290789048373),(403,616566985794377865346520776836),(405,4169459609949857914921),(406,65894242622850078675615876),(412,1459221259950268420),(413,125908712800453),(416,125358017388676),(421,140754468380829),(423,594280740024647187356917547143),(424,75264524642111616764641415),(426,16913473660),(427,126457663250566),(428,14056914439506230026321),(429,262470491963666838500216782892),(431,1477358805372682244),(434,15053020595190753755202),(436,9798992004),(437,574474000815780173888225616008),(438,932334193106534532),(440,3726512549107098583081),(441,14499438108649850052614),(442,1035947775090065607),(443,53171269930242354252782666467992838150),(446,307041169708493862060008423452),(447,63144820480369490933441471402446692412),(448,9335115471767049961634),(450,59152937974807478921969944492704645156),(454,8707908163813708087502),(457,1080994217999442092),(458,138554573168781),(462,202317723459632),(464,15385147569556373078052),(465,7637744768020833730696),(472,123314603042287727034376258),(475,13577312605488041173069),(478,1062975421308903557),(484,131956429430928),(485,13134545706772720951337),(486,219908366032914),(491,1116998822943662096),(492,74357276762474696936931475),(493,2941225),(507,28521922628),(508,208915598630972),(510,16779010205),(517,307041169708493860410606764060),(520,1153060609606770845),(524,38388006967749042118557776),(527,43985028718614),(534,15436906723),(536,9445872513900143747292),(537,487303126926414804873430394193598350737452),(539,124809335308436),(546,15385039454025036480553),(550,74357793388417197140459718),(551,14020088513049668362285),(553,4169459613248728383526),(554,58488567378209362966962027421277470764),(555,12282208403),(556,70126147164347283568476294),(557,127008962322565),(561,828761848916811924),(573,1914160141344555088),(574,1153054008711561361),(576,8412706204990445977757),(579,9445872497403442266260),(580,981897982155833478),(581,623994323909329235072704127109),(583,4685936901221664555049),(584,1044961019980849285),(593,13429734148748914294828),(594,13429788193594314162220),(595,307042076661112988414421516332),(603,138003474841748),(604,1135039063399170220),(605,9076843046387410083975),(608,4169459609949858037808),(612,314470321470415540720478142508),(614,11363649242107861958661),(619,8560320695475333529748),(620,131957436039342),(621,131407076245678),(624,1589891629169811481),(633,2548009),(642,932349588215693462),(644,1139547611097505976),(645,1603411766250586180),(650,51177427936563469212387987541813526534),(655,16712130686),(661,136905775030420),(668,14020097521898996146268),(670,15385156547615750807578),(674,1121500773102297238),(676,180326417072145),(680,633901773749088905377800224966),(700,1751936540138848260),(702,1769950938648330244),(703,4686035995257544884284),(704,869299194036617361),(705,1751958533056086060),(706,1823994134176776196),(708,123615100264526885496700934),(709,968380035106267314),(710,25568682006),(711,153935184896025),(712,262474118076930293647676858374),(713,120407261946004),(714,2039934),(715,3547445),(716,16711483432),(719,3514641),(720,3547409),(722,3726481016212118773782),(723,2435213424755130548228),(724,140754468831411),(729,3514649),(730,3547417),(732,3318043),(733,3350811),(734,3416349),(735,3547421),(739,1032519373351505834276999733268),(743,2398355985748044693540),(744,3481897),(746,3547433),(747,2398355985746165415956),(748,2064508),(749,1783483730447679532),(750,14352044320389790793794),(751,1819512527466643500),(752,1842030525603495980),(753,14499618272979467206722),(757,104463940567063),(759,15385147558008749203476),(760,3449141),(763,13577312604388260708369),(764,14020088513050473963612),(766,4686022490505305563183),(769,3547447),(770,14794766178158820032578),(771,14942340130748496445506),(772,3252549),(774,106115154288692),(775,117657543164036),(781,3547457),(782,13577366650332836921392),(783,3318085),(785,1765467134257324038),(787,1589832798251614288),(790,1720444884831576111),(791,14020088513050473570349),(792,38387896273771049448300582),(794,13134568224770857803817),(795,15385039458423552778281),(796,14610298737421724516418),(797,122113314269300151913250860),(798,144296838723706290205792430200727596605444),(799,136354073264332),(801,1139548160047939757),(802,1441187617906696221),(803,31133566403653505653219348),(804,9076883578784258318534),(809,3514721),(812,3416421),(813,9445818439364708155549),(814,3481957),(817,77380587638373577205080233),(818,3449191),(819,120960977502356),(820,13135667103081949831245),(823,828761848245551251),(824,1085494519158710445),(825,33854018585804027250196524),(829,3481969),(830,828761849185247365),(833,1860053722890649650),(834,4169450602747180384273),(835,1139547610426122409),(836,1139543209829220509),(837,140754468831389),(839,13577312604387119833129),(840,1715933587817988144),(843,139104865722574),(846,1724940787072729168),(848,279807395833728110513388732462),(865,136905304703072),(866,9187550532977523703905),(867,2031640),(869,9445854497302611009720),(870,18791702553),(871,9335183037310225391812),(872,62569032400989367489888392),(873,66498041319243261519470732),(874,75264155698159163523211305),(877,963869286774013973),(878,1474612),(882,136902083346496),(885,141295700901952),(887,180327491051588),(888,53332488618052),(890,136349240836228),(895,1121526065091354820),(900,33249260523575288963399721),(906,126457663250599),(910,8560320698774472663204),(911,76473782579684604398510133),(912,2398355985748178911254),(914,3383607),(916,2287643992258225815572),(917,3416445),(918,3121505),(919,1589839396126687324),(920,923346236043640980),(921,421971238626495623837783361260723659489286),(923,945894393560868001294238335014),(924,1396149973036736534),(925,3383679),(926,3121521),(927,37783433377478385121067088),(928,11363757328498918924313),(929,981885336094474395),(931,1612349146651205702),(932,8412706209390170570900),(933,202863116886054),(934,77380587620358628872487093),(935,9335137994714465706148),(936,9187586566722210504888),(937,3137857),(938,4685765761687045423142),(939,135802035544212),(940,869296994543542434),(941,4990047236500344315688310736748678),(943,136901480063109),(944,1153060609002873052),(945,4685765758937930792998),(946,9076626847213796245567),(947,262470492037476332793191841836),(948,101167217746067),(949,12349513875),(950,896315842521899142),(951,9076653869361651695763),(952,1603336996103946245),(953,122113314206249757130080309),(954,11363433067675876753413),(955,3416373),(956,101167352160404),(957,14942159953224739758086),(958,9445854497302006636713),(959,74357793388417197140197542),(960,140754468700269),(961,3383655),(962,1139531666702352538),(963,38388006967746290789105712),(964,7932928714644005372054),(965,1860016886029533206),(966,3121461),(967,37783433305389451108917273),(968,1391681012522254396),(969,14020097521897922011165),(970,1044961022799282309),(971,1445688469291941908),(972,11437553318590417354790),(973,4612235510912603635741),(974,141304224686144),(975,176474837819428),(976,19931537428),(977,99517749035155),(979,9445872497404448841876),(980,3449161),(981,1787965337157812228),(982,4612235516959917588540),(983,1612345298225651719),(984,1085494519158989007),(985,76171182117838041390874820),(986,1153027619828285585),(987,1044961019980849316),(988,8560320698773063245993),(989,3449129),(990,3023145),(991,216195324652494868),(992,4612235510914415722556),(994,31133566367625808347209764),(995,14021128846212858257453),(996,139102919516317),(997,1441221704109449264),(998,1396149973036736550),(999,1139547611097522360),(1000,153935184863237),(1001,2695479),(1002,1333121018595975206),(1003,896320790189949063),(1004,9187302802008508219542),(1005,11437553318590417379366),(1006,1711437685778513980),(1007,153941627314198),(1008,4169401060404111065148),(1009,14942434715138039316546),(1010,2398355985748044693524),(1011,193521630584924),(1012,2531609),(1013,38387896273771052065546287),(1014,62870636653085369849487502),(1015,14610393321811267387458),(1016,4686035980413466746918),(1017,292766964349345812),(1018,3514697),(1019,2695465),(1020,120957017759891),(1021,67),(1023,153934245339143),(1024,247727119113854998),(1026,1153027619828400285),(1027,18791718937),(1028,14905446628855839596585),(1029,27917492244),(1031,9076816018191838306482),(1032,153941761531924),(1033,1711436586065436741),(1035,101167352160420),(1036,1121523316177813670),(1037,544751955003749634081444544657),(1038,596757225156310956348273868950),(1039,1720480069539807342),(1040,7748358369066593491134720615751729),(1041,180327491051590),(1042,1031445275376517253),(1043,3800484180133618720804),(1044,3023201),(1045,1117010917370028164),(1046,62128917282886),(1047,4169256928720676110353),(1048,8560320695473521459333),(1049,1860056473280561214),(1050,8117490718327281189009),(1051,3481929),(1052,1337631219118637104),(1053,22079021076),(1054,136901480063140),(1055,421971238626555051005072979392653101989910),(1056,508960088904638484),(1057,436899746758729748),(1058,108203546837467422882455593),(1059,9335097462319832473764),(1060,101167217918109),(1061,153935319080967),(1062,3449113),(1064,2398355979149095649300),(1065,1121513967375089718),(1066,16711680064),(1068,139104060407987),(1069,34156213174254881670037540),(1070,9445818439364708155552),(1071,9076870067985173766183),(1072,3726481021160122425364),(1073,1950128466028929083),(1074,1153060609606951141),(1075,1121527164602982497),(1076,124806919266468),(1078,7674714826158011121799),(1079,1031425481885761669),(1080,140754468921580),(1081,1612349146651205670),(1082,828762948495474838),(1083,6494006103054195196039),(1084,1720444885033402430),(1085,4169459609948045951024),(1086,1130533264211607716),(1087,1121523316177797284),(1088,1153058409308528824),(1089,153933574250501),(1090,1153058409375260841),(1091,1603340847884836900),(1092,13208440776058035019846),(1093,1441214007528095785),(1094,15938558898965504843824),(1095,563012082338471996),(1096,14094708658021262041135),(1097,11806488226453558583313),(1098,3800484172986658922518),(1099,1117010918041362486),(1100,140754467790941),(1101,9224480049372071608498),(1103,1333088032240345093),(1105,139100570427549),(1106,32704555895081563765100676978835830029307414200324),(1107,1927670940226666576),(1108,1121502422235496596),(1109,121509860581509),(1110,1108003719927611527),(1111,9076667383459068944534),(1112,106115154485396),(1113,120960709066900),(1114,9335137996365948010660),(1115,34156213174253781957345348),(1116,1396146124343336982),(1117,1387141674270367764),(1118,1108003719927685255),(1119,9224493560170953719986),(1120,1612345298024325127),(1121,9335174032860353331369),(1122,196819494387791),(1123,9445872506202152796308),(1124,1603340847884836932),(1125,120960708673605),(1126,11437553318590417354774),(1127,968378385771675814),(1128,1441221708136063035),(1129,19949194611138482535448580),(1131,11437553318590417379350),(1132,2695489),(1133,7932969250889076744342),(1134,216195324518277140),(1135,13577312605486631624745),(1136,120960708026389),(1137,990910128676315293),(1138,72845344589573134576918664),(1139,1720444884026376251),(1140,1139528916379541661),(1141,1085494518219399313),(1142,2271899778577775274351287710793772),(1143,3726535066004918345753),(1144,2576128490155799620174094440783916),(1145,7932955736241568268438),(1146,1441221704109490231),(1147,119861130412236),(1148,9445602261634725052591),(1149,11363649242107862130708),(1152,13577366650331427348521),(1153,1441220604597878837),(1154,131957436039345),(1156,1837528577592639554),(1157,2039832),(1158,887308094182588581),(1159,1139547611097506012),(1161,6789194545579406041221),(1162,37783433282871452972195881),(1163,1657386792662081584),(1164,1585335794821365789),(1165,193520556802065),(1166,4990064567963310287404147288637574),(1167,2150175605558518093897895155974188),(1169,76473265998789108605231273),(1170,633901773527669423096294776980),(1171,1139547611097129129),(1172,75264081708555524902273188),(1173,1396149423549374502),(1174,9445872508950931685538),(1175,1153060609002799277),(1176,4612194980717128286244),(1177,1657386790648406055),(1178,61147003104704680988997221355635703874),(1179,24),(1180,252559716987521837668862312452),(1181,4237626170582651432904893260144566382616428548),(1183,14905446628856040898589),(1184,1026938374059368485),(1185,15436669071),(1186,2150158270771006118239077379776518),(1187,1585329197751574557),(1188,8560118009301034123397),(1189,9445800424966601416864),(1190,125906363785385),(1191,38388006967746290789048361),(1192,7305671852795540676743),(1193,117661570228361),(1194,1333121018596032553),(1195,9076870068535266394247),(1196,1108012516356276359),(1197,11437445230550093045801),(1198,14093884498193834369086),(1199,2150190453584401461496005454520324),(1200,1130507972356915350),(1201,2535563670948496279326200072478766),(1202,135802035544228),(1203,15975173130948530479125),(1205,314474553079777631736741462064),(1206,169878103498777),(1207,2150098843603716468584700197396484),(1208,1387177408666705956),(1209,1396149973305188390),(1210,193536058990669),(1211,540419908405385789073630399235132445892629),(1212,1711436585125765173),(1213,517249969098023311461261407400700556984364),(1214,1657386792661942317),(1215,14905541226988472623148),(1216,8117454689530262225029),(1217,1612356293946564646),(1218,74356059178275094828253334),(1219,14610330271413866733609),(1220,77380587593330983257620649),(1221,8892371100950639263949),(1222,2576128492271345972481354520256516),(1223,59243416400319521383055493),(1224,15385147558008749203492),(1225,14905446628856040955950),(1226,4169401047208830509092),(1227,1085469776657326242),(1228,8117351107838344331409),(1229,9445602261633785413789),(1230,118209782145156),(1231,100615448477828),(1232,75264155684703894810968198),(1233,28253036566),(1234,4169459609949857775633),(1235,574468863360720706075104714918),(1236,28789907476),(1237,1139537714687090857),(1238,74357830281905344559308966),(1239,9445872502353861918882),(1241,15089945617330784911409),(1242,14093884496541143916583),(1243,61146779970955291758093282631647019012),(1244,53171412006152339592386521244270780445),(1245,43985162936340),(1247,292768064666279956),(1248,30527332525343723177058326),(1249,1603372184301789285),(1251,1585329197751697425),(1253,9445854497301805334697),(1255,3984960646211910934569),(1256,1914091971422199856),(1257,9445602257235940229280),(1258,9445818463007429484711),(1259,1139547611500257509),(1260,810742502202318983),(1261,122113314269300151913193513),(1263,6752283039184784113806),(1264,433311053604868139712348897324),(1265,2150158270771006118239079124811820),(1266,1153060608197492909),(1267,1387141674538803220),(1268,1022421581367271574),(1269,11363757328498919055401),(1270,140754468757724),(1271,5192923331156519553175273504710676),(1274,932349587208978577),(1276,20736843796),(1277,14905446626656480772125),(1279,435607954930828453739312737378324975919110),(1280,125358352932996),(1281,896320790190014599),(1282,109414158958727),(1283,11807303351597028188180),(1284,154488967798876),(1286,1333101226581327889),(1288,633901773527669423096093376657),(1292,216195324518277142),(1295,10920747240353603854357),(1296,11437553313092724973609),(1297,6235747176925075923015),(1299,11363649245956488470569),(1301,9445854497301805408425),(1302,270245117116489748),(1303,193520556679197),(1304,140754468946077),(1305,9335174030110903541857),(1306,1062977070777999524),(1307,1441221704109383721),(1308,15089733919008555704326),(1309,1000348642941646050462498267156),(1310,1044961022799651021),(1311,2150098845719558013830939430526982),(1312,14943123743886230626310),(1313,1333127614860394513),(1314,21103644591356310488466182758950354988),(1315,8194407948684185904626887257563172),(1316,2150185509078721655943255445323820),(1317,107),(1319,1153054008711504017),(1320,4169148829135479668753),(1321,1843414),(1322,225),(1323,1333121018596024361),(1324,77380144848943670346965168),(1325,1010196854899879905402200621122),(1326,37783470270965980770877486),(1327,1261109063015899161),(1329,869294245563146388),(1330,8412679167448890220569),(1332,126457864577158),(1333,314468810091717037657086746668),(1334,1720444884026351671),(1335,968380035039117478),(1337,7932924204995788906641),(1338,4611978786491718869014),(1339,623997044287571273169042440361),(1340,4612194980717127827485),(1342,193522435891277),(1343,237523033661517),(1344,118211594469559),(1345,1121528813735911607),(1346,990898031430893708),(1348,9187564042126802657476),(1349,990898031430869125),(1351,4169459609948045951017),(1352,170158797070203461017491916287379673071620),(1353,14020088508101261893661),(1356,1387137825576951828),(1357,19647332235249081842376729),(1358,314468810091717037656616845356),(1359,2924897),(1360,14093884496544365289527),(1361,83018497163289),(1362,9335137989766461898914),(1363,2150158270771006118240176891420676),(1364,990910129280024709),(1366,963856092365234197),(1367,124806919266461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712355,get4 s2712355 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712355 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b72097c24d0f45 0xa7c13641b384da 0x5dc10f81a084db 0x1b74057826c84fb) (w 0x3642048a0884db 0xa2e0a887b684ff 0xa5e20482d50fc1 0x188a14dc62f12f5)) (q (w 0x1cec55042f18afa 0x22dc27284ff0cea 0x150412988be861f 0xc8608f811684a7) (w 0xc8e3fd82d91521 0x24b44f680631359 0x15b4235851d0aa2 0xcbe38e887e8653))) (q (q (w 0x1572055c0ab0db9 0x1afa1c4c53f081a 0xb5401543c7882e 0x36006832c8057) (w 0xd42196c2d5036d 0x1b8a1a8c4cf0676 0xae29b86bf0056 0xfee37182d50d7d)) (q (w 0x1bda213c0130911 0x1cb429c443f94ca 0x5e00b842688c3 0x10fc38086d50dc5) (w 0x10ac19744279216 0x10ac3dc432f88ce 0x117c038845c8913 0x1b7414f828a80e3)))) (q (q (q (w 0x29c0be83688517 0x21a4531877f0162 0x4dc0ca427d84fa 0x49c0384137841a) (w 0x1ab4340811f0baa 0x106c189868509ca 0x158c53682ef083a 0x14dc09981830772)) (q (w 0xfbc2ec87b70e02 0x219c2b484bd0b2a 0xc21584671102 0x242c01187fb0a3a) (w 0x1b74083829f0256 0x12ec1b540038b32 0xda40da821f0a2e 0x2bc3b48a631152))) (q (q (w 0x41c237827d029e 0x1afa093c51d053e 0x1be4099812714f2 0xa2c13e87010e0a) (w 0xc237868707de 0x41c14f812b0a3a 0xeec35740038dba 0x1a3a083c4250fce)) (q (w 0xd2a093c1370f7a 0xaf209bc8a30a5e 0x6ec1e8824b0576 0x219c48e84d106a2) (w 0x1b24532842b0ce2 0x8c137851d07de 0x11ac09586dd1216 0x5be05c816e84fb))))) (q (q (q (q (w 0x109a145c00310a9 0xc21086dd07de 0x9f415ec5990256 0xdae057846284fb) (w 0x254c1a9876906d1 0x13544a4845f034e 0x2bc231817703e2 0x147436e82a1155e)) (q (w 0x1b72213c27d08de 0x145c13380af815e 0x4ac213845d8d8a 0x9f423786dd0542) (w 0x11740fc836a84fb 0x4ac36e846f0542 0xaf615e81f984fa 0x321b5c7311511))) (q (q (w 0xdaa006c3d90026 0x22fc1e8800d0d9a 0xaf4485851d0856 0xad415b86dd0496) (w 0xfbc21f400d84fa 0x1aa42da800d0027 0x12f426783011542 0x9bc48584210dba)) (q (w 0x9f40fc82bd0046 0x14dc095828b0006 0x219c009400d8b2a 0x242c21086dd001a) (w 0x4dc1aa812b03f2 0xac382400d8dba 0x12f43808a330b2a 0x1b8c36b88670daa)))) (q (q (q (w 0x1b74485802314ca 0xfbc00680030256 0x14dc174879a8027 0xfbc38286bf0dc6) (w 0x3401188c30b2a 0x1b74150812b0006 0x1bc2015c0130a3a 0x26e420381378666)) (q (w 0xee420d841d0ff6 0x36419b812883f3 0x194c4a3863906c6 0x185430c87a9109a) (w 0xee420e841b03f2 0x1fec37c86fd0e02 0x8c1f786e30d7e 0x34001812b1216))) (q (q (w 0xa8424485950056 0xe009846f0dba 0x1f3413b82e10bd5 0x14c4038400d847e) (w 0x47434489ed03da 0x1b5c4e086bf082e 0x1b8c0af86870ad2 0x8fc28e88d704ee)) (q (w 0x242c00180230d92 0x8fc0b888608027 0xc0c01186f90a8e 0xc12b86870dae) (w 0x2182015c90b019e 0x1b5c01586890db6 0x1b24011823f0d0e 0x33c00182570df2)))))) (q (q (q (q (q (w 0xb3454d402b9216 0xa9c096892c8257 0x147423587cf0aca 0xc12b80cf04de) (w 0x26da096c90b0046 0x185c0a0813b0cf6 0x21ea0a0c3070b9e 0x6920fcc1d903c6)) (q (w 0xafc0fc85910316 0x1c041dc81410596 0x4ac35f8417025a 0xac37182e90f32) (w 0x112400980b70172 0x1bf4364823f0ff6 0xc12b80230df2 0x4e089890b019e))) (q (q (w 0x1074205838306c5 0x4b438083b90fce 0x4ac20d86bf082e 0x151c3fd86e305d2) (w 0x8c00186fd0d92 0x105c194402b9216 0x1b5c47d86db02e2 0x44c01583030d0e)) (q (w 0x18043bb88370ca6 0x8fc00985fb0bfe 0x1be436485470046 0x242c067800304ae) (w 0x27640c240138b2a 0x2204015c819032e 0x12d42aa83a509aa 0x104c37f887f11ee)))) (q (q (q (w 0x8c13783df081a 0x95c1f986f710ce 0xaa095c0130006 0x8c13783a509aa) (w 0x1d6a015c00304ae 0x4b6215800908b6 0x5061e8853f1135 0x5041c684b311ed)) (q (w 0x3c26c81b504aa 0x4b40ac81971342 0x147444089e50056 0xc12b802304de) (w 0x269a007c4670856 0x1364482844d03ee 0xdb41e982528057 0x135440c81bb02fa))) (q (q (w 0x26ac0a9802b074a 0x15a437186d50dae 0x1b2428e800f0a5e 0x1c0443384670856) (w 0x4c1f986f71466 0xfdc2ff400f8256 0x6ec0af82bb001a 0xe941d484d51032)) (q (w 0x219c36480230a3a 0x1bdc51987010772 0x119c423800307e6 0x21fc1ee83310856) (w 0x1e12006c013001e 0x3447b8141011e 0x3c197887f07ba 0x9bc28e80130256))))) (q (q (q (q (w 0x3600182570046 0x3e3e887e90999 0x3a006c3ef0019 0x5942d2400f813a) (w 0x4ec49c40138172 0x1f942e780b7013a 0x8fc3fd82e90e42 0x10342098016811f)) (q (w 0x18d41bd84ea8257 0x8fc4fc8740825b 0x242c001809b0046 0x5061f7800d0e0a) (w 0x56608e856d10b9 0x110429784ed0915 0x8fc430417182a6 0xacc20d80de830b))) (q (q (w 0xb1c4b882ed0be2 0x19ca06fc537047e 0x288420e85630f8e 0x1cec32e869b05c2) (w 0x17cc2cb831d0e4a 0xdc451381ff0bda 0x13cc51041978a6e 0xb6419185db0faa)) (q (w 0x4ec2db80df032e 0x37c00987aa81bf 0x37e0c28097013a 0xba455087531205) (w 0x12f42ca81858a6e 0xc006870510ce 0xfbc1f986f70046 0x57c5028818832f)))) (q (q (q (w 0x1c9439c827705c2 0x147448e80d90b56 0x242c001823f04de 0x1bdc43384670856) (w 0x50435f811d07e6 0x8c1f781970dc6 0x183c1ef87f8834b 0x1c41b3817d14ee)) (q (w 0xa8c2b681710056 0x10ac006851d1456 0xfcc37b886708ce 0x1b8c0a086bf023a) (w 0x207a015c3ef032e 0x192438081170306 0x50435f811d097a 0x165429b81970dc6))) (q (q (w 0x69405a800d0e0a 0xac48e804500c6 0xfcc37b886708ce 0x8c137842b07de) (w 0x164c1a840638a3a 0x13640b8c32707c6 0xc12b818100c6 0x1b8c0a086bf023a)) (q (w 0xac48e8009032e 0xfcc37b886708ce 0x8c137842b07de 0x5c403840638a3a) (w 0xac48e800900c6 0x8c137851d023a 0x50435f800304ae 0x1bdc43384670856))))))) (q (q (q (q (q (q (w 0xfbc0cb86e307e6 0x78c05c808e8057 0x6143f882e90e42 0x1b5a031c23f059e) (w 0x4740ac82a301be 0x165403186e30ada 0xc3fd844909ba 0x1b2400687050046)) (q (w 0x1bdc0a086bf0dfa 0xac37c890b07e6 0x10143f7406387de 0x24c404b87ab00e3) (w 0x1b5c4a088610026 0x2f437e823f0ff6 0x24c2047c6f9092a 0x1c63fd825900e2))) (q (q (w 0x1eac038888f0fdd 0x125405e87fb012e 0x15343c688ba80e3 0x131c34e82f681bf) (w 0x4a4034414185de 0xb1c2ed859100d3 0x1fec03880df05b2 0x14dc0a080bd047e)) (q (w 0x1e2a038c3b9092a 0x36404685ab007a 0x23c0c580710172 0xc11f84490b2a) (w 0x1bf400687050046 0xfcc37b83b91216 0xac37c80630e02 0x71c2a6400387de)))) (q (q (q (w 0xa8436e400d85b2 0xa84053866e8047 0xf61748a748057 0x1f92031c49b11e1) (w 0x216a038c23f05d2 0x23e1088499027e 0x1f0205ec29f0db9 0x55413240df8812)) (q (w 0x60e0568aa882e3 0x1fb403e804314d1 0x1d2203ec94300be 0x22cc412833d0202) (w 0x61608d88ab00ba 0x246a0cbc3f906fd 0x151436e41a58ca6 0x46407d8116838f))) (q (q (w 0x7e612686dc81f7 0x76c50389e304b9 0x1b72126c3070616 0x18b427442538ebe) (w 0x15ac4974255898e 0xa2e04d8a0684fb 0x8bc3f6810f1035 0xed41b1410f85ea)) (q (w 0x52436e422f9026 0x99613286dc8293 0x1b72134c2690db9 0xa4c36e426784ce) (w 0x9ae13586dc8527 0x1b72053c0a70db9 0xa7436e40b18162 0x53e0a786dc853b))))) (q (q (q (q (w 0x1b72147c28f0db9 0x92436e42918522 0x92e12586dc8493 0x1b720a8c1510db9) (w 0x55c36e415582aa 0xa7e12b82a882af 0x1b720aec25702b9 0x205c36e42a18efa)) (q (w 0xaa641e86dc854f 0x1b72159c7790db9 0x225c36e42b58572 0x28e05186dc856f) (w 0x1b7215cc74d0db9 0x236c36e42bd915e 0xc0645886dc85ef 0x1b72191c8e30db9))) (q (q (w 0x121c36e43278902 0xcbe42486dc8653 0x1b72024c0490db9 0x19f436e433d9152) (w 0xd5629586dc86a3 0x24321a5c34b0db9 0x1db436e436b84ae 0xdee4b286dc86db)) (q (w 0x1b721bfc94d0db9 0x228c36e43a98eae 0xf4623186dc876b 0x1b721dec3bd0db9) (w 0x124436e43d394be 0xf763b586dc87b3 0x1b7200ac0150db9 0x116436e41f383e6)))) (q (q (q (w 0x98e13186dc87ef 0x1b72059c2570165 0x2a436e425790de 0x109e3c486dc8153) (w 0x1b72226c8e90db9 0x4bc36e44598f6e 0x116e33886dc825f 0x1b7221fc43f0db9)) (q (w 0x5c436e402b8056 0xd841a3858482e3 0x14ec52e84e30bbe 0xd821a3c54f0aa6) (w 0x98222ec19310be 0x304307445f826a 0x295c3b340c1818e 0x196c35f40c791da))) (q (q (w 0x5a231c7050e82 0x110a233c40f082a 0x24c21b81330a62 0x96e11f88bb04b6) (w 0x25ba21bc83b0ddd 0x11ae11f82771442 0x261c068c12901a1 0x4e43a787010326)) (q (w 0x59c37686fd0266 0xa8c36b830310a6 0x2f416280030df6 0x18042d985ff0ba2) (w 0x8fc47d86f904be 0x1b5c05e830310a6 0x8fc3ba446f8546 0x1b5c05e830310a6)))))) (q (q (q (q (q (w 0x1b3c43244818546 0x11bc235448788e2 0x59c37686fd058a 0x1c1c0f280030df6) (w 0x1b5c05e830310a6 0x974237c4810546 0x1afc55683df0903 0x214c05e823f019e)) (q (w 0x29b40e244898606 0x180c354825d04be 0x3bc2a3823f0dfa 0x12fc36489af03ae) (w 0x273c37c84870e02 0x1b5c05e855f0926 0x15a418188530546 0x71638380030df6))) (q (q (w 0xb8405a811d0a09 0x122e11f87cd04ee 0x122c0e280930f4d 0x1be44d784b311ee) (w 0x156c249853f139e 0x2f436484170abe 0x1b5c181885302ce 0x15a400186fb0546)) (q (w 0x122c3e986ee838b 0x1bdc4d7890f0e02 0x273c1f988f70df2 0x105c51884930a7e) (w 0x1b2455680110d16 0x214c0b380bd019e 0x1bec15186d70606 0x4619885690006)))) (q (q (q (w 0x1c041f986ef0ded 0x17fc41b8331121e 0x122a246c4170917 0x191c37c848d0912) (w 0x214c05e823f0022 0xcc415186d70606 0x17ec3bb80030df6 0x17cc2e880648913)) (q (w 0xbb439981908917 0x4437686fd0e0e 0x9dc05c80b70f9a 0x59c05e823f0912) (w 0xc37d82a30dae 0x1cca008c30310a6 0x1226383819185da 0x71435f8aad0901))) (q (q (w 0x8fc06785fb0eee 0x441818853017a 0x2ab423782608903 0x4406781c50d7e) (w 0x1c1c3e682ed0e66 0x2e437686fd016e 0x2f411f848104ee 0x1bec15186d702ce)) (q (w 0x122c18188530006 0xbb405b80b90e66 0x1c1c24087cd04ee 0x2f411f86ed0dfa) (w 0x1b5c181885302ce 0x4600186fb0546 0x1bec151848b0dad 0x122418188530006))))) (q (q (q (q (w 0x1f3413b80b70172 0x1bb437e85ed0e4a 0x214c0b380bd047e 0x1bec15186d70606) (w 0xbb438341c58006 0x27ac37e81db0bb6 0x1c140e282a30dae 0x214c05e823f0022)) (q (w 0x12b44e941db8606 0x1b241d684fd04c3 0x1d0435f811d0ada 0x8fc0088705038a) (w 0x11c41818853017a 0x984223446f8e02 0x20dc23783630662 0x4a40ed895b0bfe))) (q (q (w 0x1bb436481330272 0x1b5c00186fb0ada 0x1d0435f811d0546 0x8fc0088705038a) (w 0x11c41818853017a 0x22920edc1ff0e02 0x172c04e87250f06 0x76c4b8806504be)) (q (w 0x7144f586ed0dfa 0x2f40088705047e 0xc37d82a30dae 0x76e1818853016e) (w 0x1ab40f083bb00f1 0xfcc23e813d0dee 0x1bf44b8825f013a 0x8fc0e289eb0dda)))) (q (q (q (w 0x1c042b680110e0a 0xb842e9859f016e 0x64c2e587250f9a 0x1b5c181885302ce) (w 0x2f400186fb0546 0x172c39287cd0912 0x1bb437e81db0326 0xc37d80bd02ce)) (q (w 0x2e405b82a30dae 0x4f20edc30310a6 0x644176825f013a 0x59c11f87cd1442) (w 0x172a0c8c0b9016e 0x25043ea8971031e 0x8fc4f581670df2 0x59c400418f8dae))) (q (q (w 0x1c140e2818f03b6 0x1bec18188530022 0xa8c36b80bd0006 0xd1c1ff825a831f) (w 0x1bbc12c82030662 0x174441b80650326 0x1bf42fd85ff0e56 0x8fc4f581670dda)) (q (w 0x25c04e80030df6 0x9dc0c8870683b7 0x59c37686fd03b6 0x4438281c513d6) (w 0xc0c42980bd047e 0x1b5c00186fb031e 0x130c41c41918546 0x76e4c385db0326)))))))) (q (q (q (q (q (q (q (w 0x97c163813900d2 0x1bdc1dc81911176 0x59c37686fd07e6 0x7144f580030df6) (w 0x1c141818853047e 0x2f415186d70022 0x2743ba4069831e 0x96e03486f88323)) (q (w 0x261c2ed84c30e12 0x27ac37686fd0252 0x64400186fb031e 0x1c144b882a30dae) (w 0x2f411f81c50022 0x96a008c30310a6 0xc37d8011112a 0x1b5c1818853017a))) (q (q (w 0x1a44a040118546 0x4605e82a30022 0x11aa034c5690636 0x4e409a87cd05da) (w 0x2ab452886ac8323 0x59c067811d023e 0x1cfa0e2c0030df6 0x1d9c1d88313080a)) (q (w 0xbb420d841d0bc2 0x14dc25f86310bfa 0x15bc38286f70e0e 0x59c37686fd0ad2) (w 0x96e00186fb026a 0x17440c981ff063d 0x1bb437e81910bfe 0x71400186fb02ce)))) (q (q (q (w 0x96e383801104b6 0x15b43a889d708c5 0x1b244a0825b0e02 0x96e0c5823f0022) (w 0x23ec38285090df1 0x56435f8aad0e82 0x4406786c90e02 0xb840344261847e)) (q (w 0x7142e587250f9a 0xc37d816700ca 0x25da034c26104b6 0xee42e581db0e4a) (w 0x1bf41f986f700ca 0xc37d81670dda 0x1c144f5897104be 0x8fc12d826100d2))) (q (q (w 0x1394414810680d3 0x156c3da849307fe 0xfcc37b83b90ab2 0x15a426e80110d92) (w 0x1bec28f84bf0a0e 0x64403241078006 0x17b42f987250ba2 0x1bb437e816700d2)) (q (w 0x5720c8c0030df6 0x6844a481cb10ca 0x1f341708318838b 0x57c2c785ab0e4a) (w 0x25b43a08705038a 0x8dc283823f0006 0x1b5c23b80110ada 0x196c35f851f0322))))) (q (q (q (q (w 0x4436487010ada 0x1b5c294899a838b 0x147c00886c90322 0x96e29b878e83b7) (w 0x96c38281070389 0x147c11f81db0d7e 0x81c3b141078226 0x186c05f416b82d6)) (q (w 0x22dc3408333038b 0x10da0edc3b909ca 0x4f43b3809d066a 0x1c9439d824714da) (w 0x12fc20d841d047e 0x13940a1890884c3 0x192c33a83070fce 0x84420e82610c22))) (q (q (w 0xba425f816b10f6 0x9aa130c23f0772 0xb0c0bf42ed8496 0x101420088ec82ff) (w 0x14dc2a7854d083a 0xcd62868268863f 0xd1e04985b501a9 0x101c07080f50849)) (q (w 0x107449f87670b72 0x16f439288b9048e 0xb4416085ad0b56 0x1bb437e85d701aa) (w 0xd1c20d86570126 0x24c42882e90d7e 0xf1c38240e185d2 0x1ad207ac2cf059a)))) (q (q (q (w 0xd7a008c011054a 0x16141a481690fee 0x291c3cf42a58c3e 0x27404b82a513b6) (w 0x1cac18f42a5945a 0xe1c25142d18c26 0x83e167854f041e 0x1a643d486530415)) (q (w 0x1784336820f0d2a 0xb4451b89db11a2 0xb3c29b82a5026a 0x82e0b387f0826b) (w 0x169c3d783db02d1 0x28b406c87d1012e 0xb3c09a813b03f6 0x1bb437e80d70416))) (q (q (w 0x1d9a06bc5470606 0xc38141fb883a 0x15ac42e420b8df6 0x59c1748630841f) (w 0x1c0c067890a854b 0xc7e067893685a3 0x1c0a10cc21910f5 0x12fc46f43479216)) (q (w 0x28dc3228a4486bf 0x64438143c7860e 0x10fa0c8c6df0dae 0x1c0400886cb07e6) (w 0x10de38381910e06 0xbfa21fc0f50dc5 0x10242f742ff8406 0x12c026446385b6)))))) (q (q (q (q (q (w 0x12b40aa84468097 0x5560c089ac809b 0xbda0c0c20313f5 0x4f42c8446b933a) (w 0x11be20a8834827b 0xd82240c3ef0db1 0x120436b448991b2 0x139c0e483048903)) (q (w 0x7644c141c98422 0x77c21943058c5a 0xe6416781968867 0x13fc285855c832f) (w 0xe4c2ad43998a6a 0x26d43e643938ab2 0xbbe17787250e76 0x122e3e8858513b5))) (q (q (w 0x120402980510de9 0x6160568184891b 0x12fc3c1873b0e6d 0xdfe1bf84808923) (w 0x128e05b80b90af1 0x1594220850f0ab1 0x130e25484710957 0x85424886110f95)) (q (w 0xba400186fb0e02 0x5a41ed88c08923 0x10a4376826f0b4e 0x27437c80030df6) (w 0x62c4a08a2d012e 0xb4435a847104f6 0x169a1edc3f30dee 0xf6c36f44cd8076)))) (q (q (q (w 0x9ec0c589410f8a 0x11c437c83f30dee 0xc37d82d10d6a 0x16b44af844487b7) (w 0x169450c80d90412 0x1bf4516809d07b6 0x1be400186fb0dda 0x62c238827b1282)) (q (w 0xb4435a83f30dee 0x111631e87d487b7 0x16d42ea80db0fa2 0x157c24984350cc2) (w 0x105c1ed82bf0596 0x10a44a088ef0d7e 0x1bf423886f904f6 0x159400186fb0dda))) (q (q (w 0x1ad40c583f30dee 0x111406d43db85a2 0x10d433085b50baa 0x1bb437e868b0926) (w 0x10a42b282d10d6a 0xafc09d80030df6 0x111616686bf0596 0x130c24381cb06d5)) (q (w 0x171a1b5c5650006 0x2743e885ad087e 0x1ad41b586f9088a 0x1594181818b07b6) (w 0x274516436b85a2 0xb4451686b4888b 0x5a4245436b86d6 0x5a630d85b50baa))))) (q (q (q (q (w 0x221c1988493118d 0x1c1c0b486610796 0x105c48786f91282 0x1bf40498097155a) (w 0x1ad400186fb0dda 0xdac16885650316 0xdae25484aa82d3 0x62c0b481331282)) (q (w 0xdac13d416987b6 0xfcc37b82d10d6a 0x1921b5c3db02d2 0xddc35f43cb8f42) (w 0x16cc30b884b082e 0x1941e585d30ba2 0x243c36f836b0266 0xf6c0b4827b056a))) (q (q (w 0xc37d86ed0dfa 0x1bdc16886b50aca 0xf842ad416987e6 0xa8415ac50706aa) (w 0x5a424084770aca 0xbc01884b686ab 0x1d842ad81cb02ba 0xc0c2b28003087e)) (q (w 0xd540b4848108ee 0x1c1c17485ce8063 0x120449386df047e 0x4cc1aa803102d2) (w 0x10c433189888063 0x184c47a870682bb 0x120449386df0eee 0x3d4556825d02d2)))) (q (q (q (w 0xb4449386df047e 0x72e0b48481082e 0x72c01183350541 0x120423b856507c2) (w 0x183a0e5c03102d2 0x265c1a881a102ea 0xac0dc892d0a1a 0x159436480230542)) (q (w 0x15942ad402b88ee 0x106c1e641b98396 0x2dc30880070d06 0x1c1c1748721060e) (w 0x10a400781b90a6a 0x1bec0b686ed0df2 0x1bdc16886b50006 0x72c015823f07e6))) (q (q (w 0x120449386df0062 0x25c394400782d2 0x264c2ed85850252 0x1c1c49682e903ae) (w 0x1c00782bf0596 0x8fc0b6815d0df2 0x1bf401881cb0056 0x1bec2b286c90dda)) (q (w 0x120449386df0006 0x1e16886b502d2 0x10da015c0af01c1 0xc6428382f31186) (w 0x1ad40c785650ab6 0x89413e84dd05a2 0x1c37186c9154a 0x2de4a08a2c8063))))))) (q (q (q (q (q (q (w 0x14341f081070679 0x63c49388c30dbe 0x1c37182d10d6a 0x1f52070c03109ba) (w 0x218416b809f12be 0x2dc3bb86590ba2 0x2a0c2d685b10df2 0x1bf4556819101b6)) (q (w 0x120416886b50dda 0x27e35f80030df6 0xf8415a8301086d 0x1b8c3838565013e) (w 0xb4435a84dd000e 0xc420b80e10062 0xc608e81ec800f 0x442b486c9082e))) (q (q (w 0x208c2ce8036813f 0x1ea42f180790ac6 0x107420385a10e76 0x1a0433a86790836) (w 0x85c1df85f70982 0x1ed43564037897e 0x1c1c2498535006e 0x1bb437e855f0ab6)) (q (w 0x1c0400186fb0d92 0x1bdc0088569000e 0xde04f86bf0902 0x1ed435682171349) (w 0x12043648707097e 0xc37d80070e02 0xffc37b80110ad2 0xf4a01bca53006e)))) (q (q (q (w 0x175444580db143e 0x2a3c446861b0b6a 0x1a0203cc2150772 0x1e204fc8df038a) (w 0xc37d8707097e 0x1ad400387010902 0x1e601b86e305a2 0xdc371832b0901)) (q (w 0x1bec0038701097e 0x1ea41b140b78006 0x237c04f86790706 0x1bb437e80b70846) (w 0x12fc01b86e30902 0xc37d80070e02 0x1e603c82930e0e 0x36c22589d10b61))) (q (q (w 0x27e10a88410f7e 0x1c1a03cc0790225 0xc37d81670922 0x1c03c86df0902) (w 0x24a201bc0370dc6 0x1a840af86f902a2 0x239c18284e51306 0x1e0c39d867b0ac6)) (q (w 0x106c325865103fe 0xe5c1dc87e70982 0x1bb41f9812b0dee 0x1c3808707097e) (w 0xdc01180030df6 0x156c170807987fe 0x19ec3c084e4816f 0x1bdc1dc85630d4a))))) (q (q (q (q (w 0x1c1c25f83f300f2 0xc37d80070e02 0x2de05b853505c2 0x9241418199054d) (w 0x38601188850a42 0x41e15c815106f5 0x124c0aec69d0ac5 0x1e42ad855f0a6a)) (q (w 0x1bdc1dc8707097e 0x1c0400186fb07e6 0x15041c94079800e 0x1b8c18c82290eb2) (w 0x41c4e5807905d2 0x1b2405b80e10dbe 0xdc0118707000e 0x71c12980c080f3))) (q (q (w 0x2de17082e90dbe 0x126024899f038d 0xaa4129814905fa 0x2a72070c6c90dbe) (w 0x1aa41db81c911ce 0x1c94301867b0c22 0x8f437c82750bfe 0x6cc13381d702a2)) (q (w 0x1bb437e802b07a2 0xc37d8701097e 0x38438380b70046 0x1c01b85670dee) (w 0x15a437182d10d6a 0xedc3b3402b80f2 0x216c32c82110cee 0x239c20e86a1070a)))) (q (q (q (w 0x41e21484bf0836 0x224c4448a230d59 0xda20b4c61b0cca 0xd0c489895107ba) (w 0x22240ff86ad02be 0x19943e5889310e6 0x12fc35486a30c36 0x54422c418f8e02)) (q (w 0x29220c8c02308ea 0xee443d830f0422 0x1074280816b0d42 0x63c2b1841b11ce) (w 0x8c25f86ed0dfa 0x1c0400186fb016e 0x1a8c0ba816882d7 0x7e408383690d52))) (q (q (w 0x99c0eb8133029e 0x1be40b583d10366 0x38401580b50322 0x1bec37686fd016e) (w 0x1c1c00387010006 0x15a437180370046 0xae03c85670dee 0x195c27288990fcd)) (q (w 0xee42d885b50cf6 0x1b244cd86bf0b1e 0x12fc01b82d10d6a 0x1bec00387010e0e) (w 0x442b4802b0006 0x248a03cca530dee 0x11ec22340b7896a 0x35419f81530b62)))))) (q (q (q (q (q (w 0x1b243ec80b50182 0x38623a82d10d6a 0x24c55684171061 0x1b243ec80e10182) (w 0x1bb413086df0772 0x1e4371802b0dfa 0xc37d8707097e 0xb4435a80070e02)) (q (w 0x2da070c03708ea 0x38425a814d146a 0x35201bc03708ea 0x16d42cb878305be) (w 0x130432b864b040e 0x20ca05bc3b90fce 0x1f8c29a861112fe 0x124c24b855d017e))) (q (q (w 0x12fc047842903b6 0x105c55680b6811f 0x1be404783ff01ea 0x12fc37686fd006e) (w 0x1bec00387010e0e 0xac03c86e30006 0x1e08982d10d6a 0x11aa015c1a90901)) (q (w 0x4cc132403783e6 0x23e0a8848080f3 0x13e205bc2f305ed 0xabc47340d5895a) (w 0xb9410485e081c3 0x28dc0a183070616 0x18bc219895c81eb 0x1cac3c1873b12f2)))) (q (q (q (w 0x101420086770cea 0x1254214841909ca 0x41e25f83b90a6e 0x54624d84050831) (w 0x15720b4c34d002d 0x106c205416b90fa 0xeec33488c5084a 0x3020c7c4290b1e)) (q (w 0xd9c4c540c18196 0x66626587ea8323 0x23b20d4c00b07ed 0x46c01f41b98906) (w 0x7160ee8304807f 0xd3a093c499024d 0x125c09641c980e6 0x42e109810a825b))) (q (q (w 0x12020e5c4770901 0x8ac24041db8452 0x846116848083db 0x12020a5c14b0901) (w 0x87c24041498292 0x87e11a84808427 0x1202112c2370901 0x11cc240422988ea)) (q (w 0x8b623484808457 0x120211ac46d0901 0xa8c24042378532 0x9d614a848084a7) (w 0x120213ec29d0901 0x88424042398472 0x14e02984808443 0x1202028c0510901))))) (q (q (q (q (w 0xa3c240414f829e 0x5ce0b984808507 0x12020bac1750901 0x5f4240417782ee) (w 0x5ee0bd848082fb 0x12020a6c14d0901 0x5e4240415382a6 0x8e011848082f3)) (q (w 0x12020d0c1a10901 0x69c240419f833e 0x68e0d18480834f 0xaaa0c3c18b030d) (w 0x62c23f428f8316 0x15e0c58056852b 0xaf20c5c18b053d 0x23c22141f383e6))) (q (q (w 0x6da14ec22b0533 0xe449d41b7859e 0x1f5452b895512e2 0xbe418b40398276) (w 0x56c31d429f84ea 0x72c12985328543 0xe0c20542538ada 0x5ec11a81a28547)) (q (w 0xaa611584f6854f 0xc62155c53f0821 0x9543b342af84fa 0x14dc202841d0846) (w 0x84411081ba84ab 0xae63ce8760856b 0x1c6203dc0f100f5 0x3c61ff84170742)))) (q (q (q (w 0x59404380050f55 0x24ac158841b0fde 0x288424c84c5035e 0x1bac2758917025a) (w 0x1dc30e8719124a 0x1b04078810900b2 0x1a0447d809300f6 0x1ddc32c87250b3e)) (q (w 0x17342e585d30baa 0x137410b895506e2 0xeec11f86f30e26 0x202002c13b085e) (w 0x9426b40598da6 0xdfc3704027804e 0x1ee05781b280ef 0x2060bc80cd0501))) (q (q (w 0x21e04b824304bd 0x8b421581530f29 0x42614882b281e3 0x279a096c1730375) (w 0x16241b24165858e 0x90e189849b12e2 0x25ca148c6090671 0x826104880905c6)) (q (w 0x21e205dc0510175 0xd6a158c2eb0996 0x13242b1874703be 0xe320efc5370852) (w 0x10ac23287b10712 0xe7c52c42bd8952 0x6ec0a4802a85af 0x22ca16fc1750082))))))))) (q (q (q (q (q (q (q (q (w 0xfaa171c33b082a 0x5dc4d642f385ae 0x23c2234177846a 0x53422042f78456) (w 0x7440154305896a 0x16143b941cd839a 0x5e4066842683a3 0x26cc1b2430b8506)) (q (w 0x50e0a18364861f 0x67c0d3808f08f1 0x1fec12381d0834f 0xcae037801683a3) (w 0xe8c0ea838b0789 0x13a042c05f010a 0xd4c0be80510192 0x5f60fa8186809f))) (q (q (w 0x51a0eac24b101d 0xcd644f84a30b82 0xda2022c04502f9 0x2ea0bec05100a6) (w 0x61400b836900c2 0x23c11581a2867b 0xd3e08d833c8347 0xd5c38a8043034d)) (q (w 0x250c3eb8356834f 0xd4e056882486a3 0x2a0201cc0870071 0x29cc08d807d80fa) (w 0x79e06481e6810f 0xda21aac33b1165 0x2021adc99d0ede 0xcac041408185f2)))) (q (q (q (w 0x5a041c11b11ca 0x8e447280830782 0xd7e1dc835e8657 0xf0403780dd13bd) (w 0x376005811b0196 0x106c1d980f506c9 0x131c101891681eb 0x6f4127812c86cf)) (q (w 0x281a096c2850502 0xcaa1b5c61b0b2e 0x1864126432b8236 0xdde2d685b30eee) (w 0x15741c0850f0609 0xc16005870d0952 0x143c2698a3d002d 0x25d21c0c4fd09ea))) (q (q (w 0x232432f87f50ca6 0xc1c283871e870b 0x18cc05a861b07d6 0xdd43588549083e) (w 0x18fc26982a90782 0x12a418282210f92 0xe1c1c2870d0456 0x102c1be83790706)) (q (w 0x151c387841d0836 0xf3c379871301de 0x1c6c17483f10d72 0x1074205430587fe) (w 0xd3455183ea86eb 0xdf629187c90c7e 0xdd41bc83830766 0x151c18283858836))))) (q (q (q (q (w 0xf3c379871301de 0xc161f886b90e36 0xe26379871306e9 0x115c11c80dd069d) (w 0xe2e20d871a869f 0x1944412818f0e19 0x2b42da86590f06 0x18cc3158629106e)) (q (w 0x1ac445e854906d2 0x1f2422b834f0c7e 0xf3c37987130a8e 0x1c6c29383f10d72) (w 0x7760ee8672831f 0xecc0c7837d0e1d 0xe2c1c483790706 0x3bc2a383050dc2))) (q (q (w 0x1c6c1f886b9079e 0x21c358418f87fe 0x12fc43d821903fe 0x4c2043c00b0e1e) (w 0x2a0433c83430f52 0x1b841ba838709ca 0x3bc3878261097e 0xee41e786f30e26)) (q (w 0x3c450886b08263 0xfac05a80c3105e 0x256400b80a5069a 0xba41ba83790f92) (w 0x1c4c077854707fe 0x1c6c2bb83cf0de6 0xfc435c84210606 0x866291818f0e2e)))) (q (q (q (w 0xdd20b4c1691501 0x1c4c077854706f2 0x1b843e481690de6 0xf3c2a381310432) (w 0x63c38b83f10d72 0xfbc38d841b0e36 0x3de07b88f482d3 0xaec0dd817311e5)) (q (w 0x25fc08c81bd0e86 0xb3421689bf05c2 0x1b8406585270136 0xe5c303836f0d82) (w 0x63e00587130de6 0x8e4108812313bd 0x12a415442198016 0xd5c53483a5031e))) (q (q (w 0x63e3708a811286 0x1fc170812306a1 0x28041a08391137e 0x26c16684210606) (w 0x157211cc9430d82 0x8e425483550a7e 0x2cc45e80431166 0x250c10c818f0012)) (q (w 0x2a0406585270842 0xc0c04d80f70dc2 0x1b0438d83cf059a 0x1f8c4bf89be8167) (w 0x8d40bd881d037a 0x3dc37080cb0166 0x1c4c49b83f10136 0x1b0438d82cd0de6)))))) (q (q (q (q (q (w 0xc3c3f940b38016 0x107405f87970482 0x1bcc38989370136 0x2cc38b871b059a) (w 0x1b0420384030d82 0x2ce1f7816907fe 0xf420e809d154d 0x114205fc2cf00e2)) (q (w 0x21343d584290ffe 0x185431c81b90f06 0x6f404e80970c22 0x26fc481841d0f5a) (w 0x14dc16782e105fa 0xd41ab40f78016 0x18e424987ab05ae 0x10743d6809d012e))) (q (q (w 0x5a629b82cf137e 0x18cc30d815b03f5 0xbac459833106ba 0x1ac41dd816905ca) (w 0x3ec072811b056a 0x250c07b8119022e 0x149c06583eb0686 0x1c3c49b80bf0dc2)) (q (w 0x13741e786f30e26 0x2744c640bf8016 0xf61678071007a 0x2b40a58029054d) (w 0x2074108895906d2 0x1b840bd84570196 0x148c11a8937007a 0xf3c3798713017e)))) (q (q (q (w 0x1c6c2b980718016 0x1014210830307fe 0x1c6420486c10802 0x60c31f40bf8166) (w 0x25641fe834d06d2 0x149c1e789611502 0x3960bd80cb08ae 0x53407bc22d0881)) (q (w 0x124c24a870d0856 0x39417082fd0f5a 0x107418740e58016 0x1c3c043896b05ca) (w 0x14dc01e86e101ca 0x1bcc38989370e36 0x2fc38b83cf059e 0x102420284010d82))) (q (q (w 0x21e05983ff0e32 0x2ce11b82290a65 0x4a2043c3ef010d 0x4b44bf40bf801e) (w 0xa12072c00b05c2 0x2c17e81bb049e 0x24cc04b824281f7 0x36c275839d0076)) (q (w 0x213433d88230326 0x185c3bb87a90f76 0x22c44586130c2a 0x22e16782150772) (w 0x4663d881910c7d 0xda43ea88250e19 0x25c2d380350ffe 0x1f4406c80db0126))))) (q (q (q (q (w 0x4b637987bb109a 0x4b430a87e313b5 0x1c6c01e86e108ae 0x1b0449b86f30e26) (w 0x21c204840507de 0xe1438d414b87fe 0xf3c37987130e1e 0x56e360814b0e32)) (q (w 0x20c1d5804300ad 0x89c03a83c109a6 0x1f244cc8355104a 0x209c37040438016) (w 0x6c43868a730276 0x22cc4cc80430662 0x24c08586b10016 0xd8c31985b501b6))) (q (q (w 0x4c420587170706 0x1c6c20d8423083a 0x1bcc389808707fe 0x1b04067814b0e32) (w 0xf1a021c15b0892 0x16cc30c871b083a 0x26c379871301b6 0x10c2038403059a)) (q (w 0x10e1f78937010e 0x5f41b4802f0109 0x266408280bb01c6 0x17c0f681b10236) (w 0x1f4539402f8016 0x1f6005811b07aa 0x10c041c3ed0e15 0x12a41c0404387de)))) (q (q (q (w 0xfa41d540858862 0x7bc0f883c9022e 0x12cc18e8223002e 0x26bc08e855f05f6) (w 0x572043c00b0556 0x47418d40e3897e 0xb643b3410585f2 0x952085c8bb02ca)) (q (w 0x1cec33d8a6d12fa 0x28e408585ed0be6 0x108c11f84bf02da 0x10141b285370bfa) (w 0x117a098c41d0836 0x2a64348414b85b2 0x25120adc49d0c5e 0x21a0aec3450692))) (q (q (w 0xffc37482b907fe 0x5a60058688810f 0x294090887714dd 0x1a1454286b107ae) (w 0x4ec0b4871703a6 0x144c2a080870e1a 0xffc3458a310926 0x21e02186e90e16)) (q (w 0x2a020bec3ff0ec1 0x5f438b88230686 0xf3c06d85b1106e 0x21c360809b13de) (w 0xfbc35c870b07fe 0x2c1ff8030810f 0x9cc0c68a2c8063 0x129c47889fb09d6))))))) (q (q (q (q (q (q (w 0xee4411839b0fc6 0x79451087610e2e 0x1ddc39288370cf6 0x36c2d685ab0b62) (w 0x151c3798713085e 0x26c4f7809b047e 0xc436084070806 0xffc04386e10316)) (q (w 0x1ae402186e90e16 0x20dc4ba403187de 0x10742d8864f0816 0xffc06d812d0836) (w 0x151c22b86f30e26 0xda2043c26f01de 0x1f2422b8355117a 0xffc0438093104a))) (q (q (w 0x3820bec527079e 0x1cec21c81af09be 0x18a410186590c6e 0xcc437789950c56) (w 0x49c04380931166 0xee40be870d0276 0x151c389804307fe 0x102a043c0ef0e2e)) (q (w 0x10742d885b514fe 0x1bcc38980db0836 0xbd2070c0ef0a8e 0x1cc28381170c86) (w 0x30c1aa8369117a 0x209408e87c90ff2 0xf3c1ff80e10126 0x1ce00580430dd2)))) (q (q (q (w 0x1ac42918959007d 0x17444228a430e1e 0xf3c2f685f30f06 0xfe386813b0e2e) (w 0xe6431a81211041 0x85c32c873b0d62 0x1bbc4ca862b0c52 0x23ec04988b30662)) (q (w 0x1cc386813b007e 0x21c370818b047e 0x1ae4374870b07fe 0x10c018879d0e2e) (w 0x1f8c0c0403f87de 0x1ce04d88dd145a 0x182441b833906c5 0x36c3f781390b62))) (q (q (w 0x1c4c21783b900e6 0x1ca043c09b0de6 0x1c3409d86f30e26 0xfc3608407010e) (w 0x10c018879d0e2e 0xc61f786b90e16 0xfe109827511f1 0x84c08e82fb0639)) (q (w 0x1ce00586e9135e 0x22dc20d841d0545 0x1c3a043c4bf0852 0x1bcc389808712b2) (w 0xee454280a5079e 0x3bc02186e907fe 0x1c5c38685070926 0x28c4345854703a6))))) (q (q (q (q (w 0x1ba41ff807302d2 0x20941b440738086 0x7f42054087814a 0x1c4c20d841d117a) (w 0xcf2070c3cf0de6 0x87c01782f513ea 0x2c08e87f90f92 0xde40e4863e8243)) (q (w 0x1074070840b0a46 0xf2437987130836 0x1c2c1ff80c90242 0x1f2408e80ef0a8e) (w 0xda44c088b281c3 0x1fe407080a5814a 0x1e7437483ff023a 0x1ce021870b00e6))) (q (q (w 0x10c4115853f0109 0x2c3ce8aa5044a 0x20613a8080810b 0x15843e6816f0e71) (w 0x1f8c49a85c9097e 0x131c49a40e1883a 0x19fc1dc841d01c2 0x1bcc38989a90c02)) (q (w 0x1c5c217809b0a8e 0x190c0dd40e18e16 0xa04289824f02e6 0x9d417c80cb0b16) (w 0x38437041278016 0x1b042018407024e 0x1ba4042870b00e6 0x7a2042c3ff0086)))) (q (q (q (w 0x131c44881e11266 0x19fc300876711e2 0x4fc162841d0d4e 0x26a42fa825f04ba) (w 0x26c37987130772 0x38611f87170e1a 0x21640e680250051 0x5ec0b9847901f6)) (q (w 0x162c040828106b6 0x149c13a82f90196 0x1ba41ff80e10dc2 0x1b0420184070086) (w 0x1ae4018808500e6 0x28ea012c3ef0e16 0xe5c2d686070eee 0x14fc257863f0b1e))) (q (q (w 0x1bcc389855b0abe 0x2c55281d70136 0x101c37483ff047e 0xa6021879d0806) (w 0x1c2c014803f0dc1 0x1ae401880730d82 0xffc0128aa50f3a 0x2c02183ef0dd2)) (q (w 0x21a012c3ef0e36 0x148c4ac811d0ff2 0x4a42c64029879e 0x125400781410536) (w 0x4c438780290e1a 0x10c37483ff047e 0x108c38b85370802 0x1bcc20287ef083a)))))) (q (q (q (q (q (w 0xa620486c10e26 0xa437082750209 0x102436080430dd2 0x4743fc40298e32) (w 0x21c002870c8063 0x1ed429189590d62 0x9bc098818b0e1e 0x1c5c1e786f30e26)) (q (w 0x47435c85710052 0x1c6420486c10062 0xfbc374870b004a 0x1600583ff0086) (w 0x21c14d84950e19 0x19e408b804706ce 0xbe40658a810d2a 0xc400286e1025a))) (q (q (w 0x1ba41ff841d023a 0x101437987130086 0xf3c20486c10802 0xa438b87190a6e) (w 0x1c2c35c80250ae2 0x3c41b4400587de 0xa61e7852312b2 0x17f451c89f90215)) (q (w 0x14dc014870f02da 0x8fc38986f306ca 0x1c94006883e8053 0x16b42d587770e56) (w 0x14dc007812901b2 0xa4386800d847e 0x47414f80310dc2 0x1ba41ff841d0fde)))) (q (q (q (w 0x101437987130086 0x3e20486c10802 0x362006c00d0c71 0x47414f40298252) (w 0x1ba4112800e807f 0x3e38587190086 0xbe44ac88bd06a1 0x288437085271502)) (q (w 0x1c940b2814b0ece 0x36c2d685ab0eee 0xd4c1b480351472 0x1c4c3798365079e) (w 0xe2039c031023a 0x17542cb86590036 0x11c319862b06d2 0xd0c08b8361011a))) (q (q (w 0x2a0417c80cb0d2a 0x1c4c00686e1025a 0x1c3409d83cf0de6 0x107408e803100e6) (w 0x10c37483ff0846 0x10243608401080a 0xe62918958801b 0x280c5404043879e)) (q (w 0xf0c0308058808f 0x3a02cc00b023a 0x9438c8005001a 0x1c6c1f7870b0d72) (w 0x1172002c3ed07de 0x12006c5d1106e 0x26c0cd8005863e 0x1c2c35c86c10e2e))))) (q (q (q (q (w 0x195c2da858e801f 0x271c27086f0804b 0x29406481210d62 0x1408e83b90ff2) (w 0x18638584170e2e 0x30c02e80530da1 0x87c08e806f022e 0x76c10980fa80df)) (q (w 0x9d4293803f0196 0x3c03086b8807f 0x176c3e8802880c3 0xb1c16c85b505de) (w 0x1f9c3e086570c96 0xda2039c5370772 0x21654580318062 0x1bcc389800500e5))) (q (q (w 0x18438c86b90e2e 0x1b82030c71b0e16 0x3c030803f807e 0xeec23e86b080c3) (w 0xc0c3ce8025084a 0x21c41f540258d82 0x12c405a869705ae 0xbec17a8729154a)) (q (w 0x894002802505c2 0x1b0404d83030f3a 0x1c6a012c00b079e 0x1b04012871904b6) (w 0xbe418c4025847e 0x894181879d04ea 0x177402d80f880e7 0x10742df83b30776)))) (q (q (q (w 0x14dc34d87c10836 0x1438d82db0f26 0x6c0de86f30e26 0x93c0b983690376) (w 0xbe42c5828104a2 0x2c13a80cb0102 0x9437080730e32 0x1ae4360809b0e16)) (q (w 0x1a24030402580c2 0x22ea02dc00b004a 0x2fc39440738f22 0xeec4214081847e) (w 0x1ac04240878d62 0x1bc00b80e7081e 0x164042406b823a 0xf7c0424059882a))) (q (q (w 0x8ac256814d088e 0x20402f870d0176 0x16403582e105ea 0x8943798005010e) (w 0x212035c00b023a 0x176a037c017081e 0x1c3c2fe82d900d6 0x1c6c29b8073058e)) (q (w 0x1ae43858061004a 0x1c4c02d8719000a 0x13c02c806e80d7 0x14043804f91d6) (w 0x1c2c03080250d72 0x13c358405980d6 0xb1c16c85da809f 0x1f041d987ee80d7)))))))) (q (q (q (q (q (w 0x17f40b687ab00d6 0x1aa037c537047e 0x16d417780d90252 0x1f0421286570c96) (w 0x13c035c5370776 0x1c4c002806f0e1e 0x27404b871b0de6 0x18438586b900b2)) (q (w 0xfc012805b0e32 0x2e40e84025804a 0x27438d82e911ae 0x1f9c32b861b0c06) (w 0x1c2c37487170336 0x9435c80050e26 0x105c0178a72807f 0xb3c3ee402f8016))) (q (q (w 0x1934395802f0e32 0x1ba438587170fce 0x1b04043871b000a 0x1f9c32b85b50b1e) (w 0xbe002870b0e2e 0xee06c803b1059 0xec2c281ab0e35 0x1b84017809d012e)) (q (w 0x1f9c32b861b0b6a 0x1bcc38586e90e2e 0x9401f80050e26 0x28bc535402f8d72) (w 0x186432b828b060e 0x16b42d985b50eee 0x26c06d803b859a 0x1bcc389871b007f)))) (q (q (q (w 0x1ae401286c10dd2 0xecc0a1404f8e16 0x1f2c212841d03b2 0x195c3ed841b060e) (w 0x16cc2da87250c32 0x109202cc2e90b56 0x18643f786530766 0xba439083070252)) (q (w 0xecc4f0899880b7 0x109420e86b10836 0x2c37987131236 0x224405c813c80c3) (w 0x1cec3e588d70fb6 0x195c325861b0c06 0x16c16582bf00c2 0x36c049809d012e))) (q (q (w 0x1640db8719082e 0x8fc3798713000a 0x195c0cb84248103 0x16cc2da872b0c32) (w 0x20438d40858b5a 0xd3a040c70b0dd2 0x107448f40a58f92 0xbac172836b0836)) (q (w 0x14dc2bf869b0f82 0x29438c82cf0fba 0x1bcc3898005010e 0x364266835c8177) (w 0x195c32785b50f52 0x294358891b0776 0x105c46586e10de6 0x1ac4207834e814b))))) (q (q (q (q (w 0x106c1d983bb00e2 0x15cc16785370f82 0x27404b80a50e32 0x1ba400280bb0126) (w 0x1c6c04086e10e16 0x1ae4012802f009e 0x66c47086f0804b 0x1ae400284170772)) (q (w 0xa444c3402f8e16 0x1ea44988195045e 0xb1c12c85d50e56 0x27432b864d0c9e) (w 0x66c3f386f10f82 0x1c6429b83b90e26 0x94002871b005e 0x1ae4385800f0e2e))) (q (q (w 0x83c527818a801f 0xec3ce86e9023e 0x16b4231871b0e32 0x1c4c002808701b6) (w 0x1c2c00780250de6 0x1b0400586b90136 0x152c53e80c6805f 0x174432b814b02ca)) (q (w 0x16c42da87770e56 0x36c20d841d0b5a 0x11c1b4403b8a6e 0x37406582f9030a) (w 0x11e08e83cf08ae 0x1bcc389803b0e35 0xbc0b4871909ba 0x1ae43858025001e)))) (w 0x1dc6e9000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(2,14429167669),(3,16980582614),(5,163),(6,1052323391112170168208352215081),(7,9150666047630238482485),(8,136903560536249),(9,3726490030008644608007),(10,127008962437172),(11,14631420108),(12,1008906931979452512),(14,10773132750418941878293),(16,1603350193599430733),(17,136901613223976),(18,9150593985084169560104),(19,8560320695475333308549),(20,14647975838708622630916),(21,8560118009300698333224),(22,108313439338637),(23,9150593985084438806581),(24,990898031430779012),(25,5111761501465224958596606862622853),(27,69218936142184559628288052),(28,127008023134343),(29,74961665925809517774675988),(30,21104029996758603524979576041539805209),(31,314468810091672001110251642905),(33,15503908999),(34,126455045546025),(35,8892299023563042824337),(36,1121500773101895732),(37,9076694405056833142919),(38,8892375604548789968948),(40,79723788034088),(41,79723788017704),(43,684622468900487209),(44,5699671567436211178224428735979573),(45,172881056634402422045825187729532971589636),(48,58491062396859077106828101024567738412),(49,172884213875453066930966378404622432133164),(50,1333122118241820708),(52,762646327728140948519883448345),(53,172884213733446484912335920353713118650372),(54,6752283039184582787217),(55,1416267478904515311246736586078851604683046916),(57,37783433282875301598502932),(59,1117018605293568040),(60,101167015559205),(61,101166076895284),(62,69521315270119999340257425),(65,16644759648),(66,84931650950845872730546229),(68,1270064574820999191),(69,20771479608897131253217370973187416089),(70,43985162936342),(71,125905154768936),(72,986406527840714899),(79,34155954870277359087591444),(81,118208037281844),(83,10000425012),(84,9335083949869669654580),(85,10268876852),(87,10537312308),(88,10000310324),(89,9445854497301805326376),(91,64986884071752070709035060),(94,136902151184436),(96,12282159236),(97,136353871487108),(104,119996218070701036592594948),(105,16711942240),(106,77380144857962414540718253),(107,35559425062782306750200013380311654425),(110,8892299031259624218769),(111,4612235510913610252317),(113,38387896287284599861149758),(114,67131003715517998240429095559614685224),(120,127008962027560),(122,53171695959888906446646253748356554793),(123,8707903660214080274472),(126,4888607949871806898032869645623431),(128,986376289861664908),(131,2576175538829649066693219771236405),(132,100615582810164),(135,544756488549490770724594622609),(136,596759340739570269703627743372),(137,16711860320),(140,9150670555079096615127),(146,130307430326404),(148,14647012062339038109700),(149,16980353230),(150,8539508527895691633409678440210457),(151,11007057972),(152,172884213875445638384294623383026963750937),(154,1416267479901497170171933912579450063628345369),(155,454916894853038157),(160,38387896287284598317441071),(162,10773348923201055662084),(163,89471284000410158097547268),(164,95118829191208),(167,90718635196456),(168,38388006967746292936736845),(169,125905155432488),(170,74357830281905344559308935),(171,125905155432500),(172,9187564022332774432925),(173,762608847633171727719290216468),(174,2150190460838805019495259122638869),(176,2150098843603716459575852614696964),(178,1387177408666705940),(181,9335115476717939490980),(184,1031425481684394036),(186,96218475716648),(187,9076883578784056729640),(188,100616522227752),(191,15089999660526313381934),(194,968387180119597189),(195,1035923583015108649),(196,1035927981531652233),(204,4686022490508392587311),(205,508960090381033492),(206,3579082717203525869585),(207,6789194543930004275240),(208,8560118009300832780328),(209,72846230033291969760231464),(210,235851754471441),(211,5030631862445306830387908507500584),(212,8560320698770512724020),(217,101166076821556),(219,4686035995257544826933),(221,102266259734690),(225,114859759342613973703311405),(226,14094924830806597050415),(227,1121500773102043188),(229,136905372803112),(231,9076838533990616522902),(234,9076816018191838306356),(237,106114751766568),(238,33854018585804027250221100),(239,4259929638372809800673419578667973449609592876),(243,1108003719927111815),(249,74357387384380797488382004),(252,12013690932),(260,1000349247404609903721594560550),(261,1753190),(265,106114751782952),(272,132503030849576),(274,132504104607784),(276,136904835899432),(277,132506789388328),(278,128108608659496),(280,9335137994714264248482),(283,136901614297128),(291,1396149973036507155),(292,12282388532),(293,12550823988),(294,435612607086797223265232412330160902545428),(297,1121531563320287272),(299,1031425481684066356),(301,38388006895661207953580057),(305,1031422182813761588),(306,101167016476724),(307,101167016345652),(308,828760198978109492),(309,97867541938228),(310,1121502421094473780),(312,53332488618054),(316,279253416017076246),(317,1026874044844417049),(318,106115287646248),(319,4612194978513541079062),(320,855785096552431766),(321,101717106917416),(324,2892057),(326,106115288719412),(327,9150449853405433364521),(329,136901614297140),(330,1117024664621465641),(331,4612194978515957301277),(332,8560320698773867495464),(333,4237311749177297981555786200275051154778791982),(334,8892362092100639424552),(336,1000352270494192435406595129361),(338,38387896273771049649627177),(343,9445602264932789157928),(344,14093884498193162969135),(345,101167351889972),(347,1117010918040322100),(348,1139543212245614656),(350,1139543212379906263),(360,1753241),(363,9445818463005751959728),(367,4705979597358883408195119844065320),(369,69219046921740840957354132),(371,122113314206249757130022941),(374,102815344263220),(375,15237582629110666403887),(376,30830486412040401280090116),(377,5192905997880644498999327881298070),(378,106115691282594),(379,8892393618947298459688),(382,105015642783906),(383,13577312601638340780073),(384,106115154214964),(389,968374534258720808),(391,2292174755704676234238833057022001),(392,1153027619291398207),(393,309519165997544756919495245870),(399,153),(400,869299191754662030),(401,990910128676118580),(402,38388006967746290789048373),(403,8412706204989036666932),(404,9445872497402301284404),(405,8892312514568165326888),(406,4686035995257544826909),(407,101167016419380),(410,49183464248426962298819205536252354581),(413,125908712800453),(416,125358017388676),(419,1753112),(421,140754468184116),(426,8449599697538193670292),(428,14056914439506230026321),(431,111225861386503995550867497),(434,15053020595190753755202),(436,9798992004),(438,896305396288897076),(440,3726512549107098583081),(441,14499438108649850052614),(443,46691283510215941041864468669145718804),(445,135802035404852),(447,125906362728488),(458,138554573168781),(468,135802035273780),(472,123314603042287727034376258),(474,139100570230836),(478,1062975421308510260),(483,435582533303392589543607963695422059651101),(485,3800276999706077503508),(489,1261109063014842393),(492,1044961019980455988),(494,12349235252),(508,208915598630972),(509,963875883843559485),(517,307041169708493860410606764060),(524,38388006967749042118557776),(527,43985028718614),(546,270245117116489733),(550,1139528916379344948),(551,14020088513049668362285),(553,4169459613248728383526),(554,58488567378209362966962027421277470764),(555,12282208403),(556,1044961019980709940),(557,1085494519158644788),(560,13023973341918680359004),(561,15385147560757058314260),(563,14832746653),(567,923325895078477969),(580,21542600774),(581,435607955214782188190436114303638191620102),(582,1116972981668618280),(583,4685936901221664555049),(594,13429788193594314162220),(604,1135039063399170220),(605,9076843046387410083975),(608,4169459609949858037808),(621,131407076245678),(650,51177427936563469212387987541813526534),(668,14020097521898996146268),(670,15385156547615750807578),(676,180326417072145),(703,4686035995257544884284),(704,869299194036617361),(705,1751958533056086060),(713,120407261946004),(714,2039934),(715,3547445),(723,2435213424755130548228),(724,140754468831411),(729,3514649),(730,3547417),(733,3350811),(744,3481897),(746,3547433),(749,1783483730447679532),(750,14352044320389790793794),(751,1819512527466643500),(752,1842030525603495980),(759,15385147558008749203476),(764,14020088513050473963612),(766,4686022490505305563183),(769,3547447),(770,14794766178158820032578),(771,14942340130748496445506),(774,106115154288692),(775,117657543164036),(781,3547457),(787,1589832798251614288),(790,1720444884831576111),(791,14020088513050473570349),(792,38387896273771049448300582),(801,1139548160047939757),(809,3514721),(812,3416421),(819,120960977502356),(829,3481969),(836,1139543209829220509),(843,139104865722574),(848,279807395833728110513388732462),(865,136905304703072),(867,2031640),(882,136902083346496),(888,53332488618052),(890,136349240836228),(914,3383607),(917,3416445),(919,1589839396126687324),(925,3383679),(926,3121521),(933,202863116886054),(938,4685765761687045423142),(946,9076626847213796245567),(947,262470492037476332793191841836),(952,1603336996103946245),(957,14942159953224739758086),(961,3383655),(962,1139531666702352538),(963,38388006967746290789105712),(970,1044961022799282309),(972,11437553318590417354790),(973,4612235510912603635741),(974,141304224686144),(981,1787965337157812228),(982,4612235516959917588540),(984,1085494519158989007),(985,76171182117838041390874820),(986,1153027619828285585),(992,4612235510914415722556),(997,1441221704109449264),(1002,1333121018595975206),(1006,1711437685778513980),(1007,153941627314198),(1009,14942434715138039316546),(1011,193521630584924),(1015,14610393321811267387458),(1018,3514697),(1021,67),(1026,1153027619828400285),(1027,18791718937),(1029,27917492244),(1032,153941761531924),(1041,180327491051590),(1045,1117010917370028164),(1046,62128917282886),(1051,3481929),(1057,436899746758729748),(1061,153935319080967),(1062,3449113),(1068,139104060407987),(1073,1950128466028929083),(1078,7674714826158011121799),(1082,828762948495474838),(1084,1720444885033402430),(1089,153933574250501),(1095,563012082338471996),(1096,14094708658021262041135),(1107,1927670940226666576),(1110,1108003719927611527),(1113,120960709066900),(1114,9335137996365948010660),(1115,34156213174253781957345348),(1116,1396146124343336982),(1118,1108003719927685255),(1126,11437553318590417354774),(1127,968378385771675814),(1128,1441221708136063035),(1129,19949194611138482535448580),(1141,1085494518219399313),(1144,2576128490155799620174094440783916),(1145,7932955736241568268438),(1146,1441221704109490231),(1152,13577366650331427348521),(1157,2039832),(1162,37783433282871452972195881),(1163,1657386792662081584),(1164,1585335794821365789),(1165,193520556802065),(1178,61147003104704680988997221355635703874),(1179,24),(1183,14905446628856040898589),(1185,15436669071),(1189,9445800424966601416864),(1191,38388006967746290789048361),(1195,9076870068535266394247),(1196,1108012516356276359),(1198,14093884498193834369086),(1201,2535563670948496279326200072478766),(1203,15975173130948530479125),(1205,314474553079777631736741462064),(1210,193536058990669),(1218,74356059178275094828253334),(1222,2576128492271345972481354520256516),(1223,59243416400319521383055493),(1224,15385147558008749203492),(1233,28253036566),(1236,28789907476),(1238,74357830281905344559308966),(1245,43985162936340),(1247,292768064666279956),(1249,1603372184301789285),(1251,1585329197751697425),(1258,9445818463007429484711),(1268,1022421581367271574),(1274,932349587208978577),(1279,435607954930828453739312737378324975919110),(1286,1333101226581327889),(1303,193520556679197),(1308,15089733919008555704326),(1311,2150098845719558013830939430526982),(1312,14943123743886230626310),(1317,107),(1321,1843414),(1322,225),(1325,1010196854899879905402200621122),(1332,126457864577158),(1334,1720444884026351671),(1342,193522435891277),(1344,118211594469559),(1345,1121528813735911607),(1351,4169459609948045951017),(1353,14020088508101261893661),(1358,314468810091717037656616845356),(1359,2924897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712355 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x10941d780f50e35 0x16cc2da86190cae 0x1bcc389800501b6 0x9438586b90076) (w 0x61420780308077 0xc647581190086 0x176c3ea82ef0b95 0x10e04b809d02c2)) (q (w 0x6b4163821d06e1 0xdcc3d585e70086 0x1c3c018870d0026 0x1ac03789150d62) (w 0x1bcc3898005047e 0x14dc04b809d09ba 0x1ba438d86890e32 0xe9c1f540138016))) (q (q (w 0x164c20a8017022e 0x14212864f025a 0x32c22b8527079e 0x11c35840318dc2) (w 0x1b8417c80310776 0x1ba408e80930026 0x194c03040138e16 0x122c16582bf0c32)) (q (w 0x8fc02c805b1096 0x3d2018c6f30e26 0x18543278425083a 0xc43708457025a) (w 0x1c4c00284170e36 0x186c07a40318de6 0x1f743e0869b075e 0x5a021c2cf0a6e)))) (q (q (q (w 0x10c38d404785c6 0x1c4c00280310e32 0x27404b80130de6 0x1ae4017803b0126) (w 0xfb400780250e16 0x146402288f2800b 0x6ea007c9431502 0x2c17a40138016)) (q (w 0xbe005836c804b 0x1b2018c00b05f9 0x2c118403b8016 0x116005810e8087) (w 0x1ed2027c00b02b1 0x2c05b40598016 0x18600581f280b7 0xb7a01bc00b006d))) (q (q (w 0xc7c002400b8016 0x59c3a58916800b 0x3c08b406b897e 0x1be012831a80db) (w 0xc4a038c21700d5 0x12f40064081858e 0x246c2608651001b 0x29653685de810f)) (q (w 0x201408e81db00dd 0x2de16d80de80df 0xbfc10181630e95 0x1b6065806c8177) (w 0x2fe0b181c50325 0x1062002c3ef0009 0x12fc24a853906b2 0x1f8c1d88150818f))))) (q (q (q (q (w 0x62401540e18836 0x8cc01d40e78342 0x56c3b3403b80fa 0xa6c34d859702ca) (w 0x3d6002870280fb 0xdda07bc42b01ed 0x61c14040f9859e 0x4160ed801281f7)) (q (w 0x42e317873d1201 0x21e1dc8217010d 0xa02087c9910c55 0x76c25c411782f2) (w 0x1a090c02b0882 0x2da093c0f5000a 0x14dc38086bf0772 0x1409387070e0a))) (q (q (w 0x202a05bc0050dee 0x111204dc09b08c6 0xfcc07a41278272 0x1c38240b7816e) (w 0x4b600280f5000f 0x4c403e808100e5 0x54425f841b083a 0x1ce29b85fd0772)) (q (w 0x5141b082c7021d 0x10642e1849d0626 0x107409887e302ba 0xee40a881070836) (w 0x1cc04e85370bfa 0x4b437e86ed0e0e 0x1407a80030df6 0x111c0a980c080e7)))) (q (q (q (w 0x10643d9849313d2 0x151c1ff841507be 0xcfc013803280fb 0x183a013c0ad02a6) (w 0x1f401380c1022e 0x1be411482f908ae 0x4b42a380b7020e 0x1bec00886fd0dda)) (q (w 0xee400280f50006 0x1b8c03986df0e0e 0x9e00286f7000a 0x1b7c37c85210165) (w 0x151c19281070aea 0x1bf43768303025a 0x1407a80030df6 0x9e00280270e0e))) (q (q (w 0x9e01380050ded 0x9c019c0050e01 0x1f9c200815c804f 0x194c411897501b6) (w 0x17cc2fa88370b66 0x42c0ae851480e7 0xee405d85370836 0x1cc44787070692)) (q (w 0x1bb437e80030df6 0x1f600280f5025a 0x17842ef80e10e0d 0xee405d82c705b2) (w 0x1bb437e80030df6 0x20607a8005025a 0xbe401a887501f5 0x25c05a85a7023a)))))) (q (q (q (q (q (w 0x49c03e89bb011a 0x441dc80b70102 0x1bec03980690dbe 0x4b437686fd0006) (w 0xfe2034c00501ea 0x27c04589670d36 0x1a437182cf042a 0x1bec37e86ed025a)) (q (w 0x9c00280f50006 0xd1c01980050dee 0x9e07a83f3000a 0x96c019c04f0d7d) (w 0x148437b86df047e 0x15b4008853307e6 0x1400386e30e0e 0x13e07a80270396))) (q (q (w 0x1bf4376803f0d7d 0x10140db403f800a 0x2044072403d807a 0x100430389bf01f2) (w 0x1a620e82cf080a 0x106c1d985970499 0x17bc3e0869b0c26 0x107416780690fba)) (q (w 0x122415040698a6e 0x40419540738776 0x1ab408d805300ba 0x28e401a860f00e6) (w 0x10040ae860706ca 0x115c1678027080a 0x1a4049841d007e 0xf436f8521046e)))) (q (q (q (w 0xc37d8007009e 0x1437686fd01ea 0x181c40380e4807f 0x1f04042841b0766) (w 0xb3c20e803f0afe 0x1b7c11b85210a6e 0x1bf4003804f007a 0x44c07a80050dda)) (q (w 0x14383800501ea 0x1c04d8032807b 0x9c00286e30022 0x3d4002811301ea) (w 0x9c26e81348023 0xc37d86fd0dda 0x1407a8007007a 0xc37d80d70022))) (q (q (w 0x1407a8007007a 0x44c00287070022 0x14ca008c00501ea 0x13d2013c521046e) (w 0x8cc256805f0222 0x441a3403d8362 0x84c0824005800a 0xfe01c83688023)) (q (w 0x2612027ca2f0fc5 0x17629380c504a2 0x296a02fc031119d 0x11bc00b4069880a) (w 0x24fc1e340178b26 0x140ea4073809e 0xa7419d801300fb 0x10ac22d87b102ee))))) (q (q (q (q (w 0x11a040c0050a46 0x32c00a80dd0076 0x12ec1b4403b800a 0xa641c7812107ba) (w 0x10ac11680f701e2 0x1413e808f0a46 0x15741f2826a808f 0x140974085800a)) (q (w 0x5d402881a28117 0xfa028c0050442 0x48a01fc3cf067e 0x28c0f5802d00fe) (w 0x29a41b48057030e 0x2a04036800f0096 0x32c29383cf067e 0x14124805f0062))) (q (q (w 0xc040588036805b 0x5d40f3819e806f 0xdec32180130426 0x23c132824b0a26) (w 0xfbc38c404b800a 0x143c28b8084811b 0x12a411582f7116a 0xfbc002808f0e2e)) (q (w 0x124c31387e6810b 0x9ac19485a907fe 0x5aa04bc0050772 0xf8c1f089a9114e) (w 0x12fc1dc80970126 0x137421085770e1e 0x23c49b83ef010a 0xfa042c005011a)))) (q (q (q (w 0x10ac11682990116 0x1c6c002808f010a 0xf84025408587de 0x6cc05886f5079e) (w 0x23c09783ef04fa 0x20c0468085000a 0x28fc3aa404b87de 0x99c099823d0796)) (q (w 0x2e424782010366 0x14174816704f2 0xf2c42c8078810b 0x14042809307c2) (w 0x9bc14783b50d82 0x1ba43798713063e 0x1c3c38d84a9126e 0x14025808d057a))) (q (q (w 0x1134131802c80f3 0xaf4210831f015e 0x1b84124804b011a 0x1fa042c00500f2) (w 0x15c0c38123044e 0x22f4036800f14d2 0x104c09580671502 0xb402f803107ce)) (q (w 0x9ac13181571056 0x108402583cf063e 0x924293808d057a 0x1404280790dc2) (w 0x106c5178072801f 0x186432b841d017e 0x16d43c1873b0ba2 0x15e2d585b10b66))))))) (q (q (q (q (q (q (w 0x15c06d8093001d 0x1c6c38780850d82 0x1bcc389808d057a 0x3e49b86e90096) (w 0x101c079861b078d 0x107420d84c10d02 0x85404f84bf06be 0x3430b40678772)) (q (w 0x3617487cb151e 0x148c21580150dc2 0xd2c36080670e1e 0x108437987130aee) (w 0x1c5c1dc86e9042a 0x234007871b000a 0xfbc04189370096 0xef406183ea801f))) (q (q (w 0x4ac283850f05ae 0x1e7402182b90ab2 0x1418183cf0952 0x2d44fa80168087) (w 0xcc4038841f0d62 0x11343708315061a 0x18341da80af0696 0x1452a870b0772)) (q (w 0x1dec39d80a480cf 0x1b603283cb0b96 0x143428b88ad0351 0x24d2039c005079e) (w 0x26a420d84070cfe 0x1cc13580930336 0xd240368133025e 0x8342298343068a)))) (q (q (q (w 0x1c4c217806b02ce 0x2ec25f82950de6 0x1c3c03386c10772 0x295438580430e2e) (w 0x12c007831f0d72 0xda033c005011a 0x19c3704037800a 0xfa01bc00f006e)) (q (w 0x19e002844d0146 0x1d4358811f0229 0x94009808701da 0x2a41ff840d0256) (w 0x9ac01f824b07ce 0x295438583cf025e 0x1b6002842b0a46 0x73a039c69706a9))) (q (q (w 0x3ac01f40758a46 0x1a5c03988b30f0a 0x1b40ab80c300ea 0x1bd2036c005079e) (w 0x1b405380b10072 0x10c38b83cf00ce 0x3c0258037000a 0x3e1f7871b011a)) (q (w 0xf8c02640378e06 0x12e002837e8087 0x23c011822908b1 0xdc0078006809b) (w 0x8f4099826a801f 0x19e0fc8090806f 0x1e52036c17f00d1 0x263a039c00502ae))))) (q (q (q (q (w 0x1441b4833f00a6 0xbb408d803d0026 0x8ac04780af0146 0x29c134403d800a) (w 0x9f403d405183f2 0xac42ef4053800a 0x1cec30388d10386 0x18a4202861b0e56)) (q (w 0x1bc420d86330c56 0x36c469801f0a92 0x2e401e86b10776 0x107417487130ff6) (w 0x3c040870f0a6e 0x36400286c10d8e 0x70c22a403d8d8e 0x195c158841b11a2))) (q (q (w 0x16d4395873b0c32 0xf42d685ab0b66 0x107417487130ff6 0x3c040870f0a6e) (w 0xc1c53e8962807b 0x186432b82b10836 0x16ac2d985b50e76 0x1e6c01e4079883a)) (q (w 0x151c18182e90ae6 0xf6385800f0a6e 0x7d4061832100a9 0xac0da82fb0016) (w 0x89407381a107b2 0x9bc01e86e904fa 0x23c11586c7019e 0x1c5c38d80050102)))) (q (q (q (w 0x1aa4431830e8017 0x1e1c4ae849b0836 0x14dc389870f01c6 0xa6201ec3b9083a) (w 0xf4215822d007e 0xba414b86c10146 0x1c2c005800f0ff6 0x18a01ec71b000a)) (q (w 0x10744ae84e50836 0x2a4c38d87fb097e 0x1944395873b0cf6 0x102448c864d0c96) (w 0x14c02386c10e1e 0x13741dc803d0dd2 0x3c2a3870b0016 0xfb40028713011e))) (q (q (w 0x14028400b8e06 0x4c0aa8368807b 0xd54081807d01d2 0x1cc22d80af08ce) (w 0x148c3d8842b08ca 0x29f43f14047800a 0x174c39286530412 0x9e406d83350b96)) (q (w 0x1fec0b3848f00f2 0xf2028c00505d2 0x255c4ea86f5087a 0x199c00984d1135a) (w 0x46423383d900fa 0x1ec4291845b08ca 0x15cc028870f0856 0x1c4c0078547085e)))))) (q (q (q (q (q (w 0xa3c1f6870b015e 0x33c005826f0606 0x4e38d80050d8e 0x5c07e804513e9) (w 0x1ac41d6823b08de 0x1fd41b4854906c6 0x234c2e9801b003e 0xfb438587fb066a)) (q (w 0x2bc2c980a302ce 0x2e405a86c1023a 0x106c4784045800a 0x64c53e8273037e) (w 0x1c942e88657047a 0x16ac2d885b504d6 0x10741e580db0266 0x11400281670ff6))) (q (q (w 0xfb438580af0e26 0x192022c0050d82 0x1c942e88277006e 0x140b385ab0b62) (w 0x1b04057804501b2 0x11a01bc71b000a 0x1ba401b870f023a 0x2c007842f0026)) (q (w 0x1c6a009c6c70d82 0xee40064037929e 0x10ac291871b042a 0x3c00580370e1e) (w 0xfb438580130e2e 0x4741888630801b 0x1ac25f857103fe 0x1c6c0b385470a6e)))) (q (q (q (w 0xfb4385800b001e 0x3437480130e2e 0x4344a540378d82 0xef41ca84b901fe) (w 0x119c20a80750186 0x474051803f0646 0x2bc1e785470ae2 0x1ba41f68013001e)) (q (w 0x1c3c21586c1001a 0x1c6a006c005006e 0x1fba009c409065a 0x4a42e9865314fa) (w 0x1fec06d8883066a 0x87201bc00502ce 0x13c0df83bb0bd2 0x2fc0328193084a))) (q (q (w 0x1e0c39d85d10cae 0x1fec2d585b10b6a 0xdc06c403f82ce 0x1c6c01bc409007e) (w 0x1c4c007842f0026 0x4e00586c7001a 0x1dec2ea85c3028d 0x1bc432b8349003e)) (q (w 0xee43f3882d1086 0x1fec21781670026 0x3c20486c70016 0xda2005c005001a) (w 0x25641f5802f00ce 0x119408c80730186 0x14291842b079e 0x212c20e82f08027))))) (q (q (q (q (w 0x195c04a80990b6a 0x1c5c3f3882d0336 0x102436387fb0026 0x2c387800d001e) (w 0x1c0c041871b0e06 0x1405581088017 0xf640208368801b 0xda2009c02b0342)) (q (w 0x16c02e8257019a 0x1afc35e828d02e2 0x4a00fc0050492 0x23c01e822b044a) (w 0x343704013800a 0x1da015c6b90016 0x9aa017c0050016 0x2bc00586e10492))) (q (q (w 0x6942e9403d800a 0x1ac44598a0d07fe 0xf4099803b005a 0x92436080af04c6) (w 0x54181802f019e 0x2c37083ed0e16 0x136a016c0050056 0x12b411980d505e6)) (q (w 0x92400a818700be 0x13e201dc0050a4e 0x9ac0fb84fb0876 0xec0d8822700be) (w 0xd41a48271075a 0x24c04a85a7016a 0x36c44180d90d62 0xb542048057033a)))) (q (q (q (w 0x1c4c2a38573005a 0x1c3c01782490de6 0xc0c01583cf002a 0x1b8438183ed0e16) (w 0x1c6c002800f0016 0x1b4260402b8e2e 0xee425f896b083a 0x8541dc80bb0e36)) (q (w 0x1bcc389800f0056 0x1c2c00a870f005e 0x2c370870307da 0x95c4154015800a) (w 0x1ba41468171130a 0x9243818527002a 0x2e002800b0dc2 0x121415240159216))) (q (q (w 0x2a015c53700a2 0x134005402d87de 0xac383402f800a 0x1bec1f986f7005e) (w 0x3c217802d0dbe 0xae00a800b0006 0xfbc01180130dc5 0xca009c0050016)) (q (w 0x2f41f986f7006e 0x1bf437d86e30e0e 0x1374009802d0dbe 0x2c001800f085e) (w 0x4e002802b002a 0x1ac35681ff0b01 0x12fc31882e100e2 0x1bdc383853702ce)))))))) (q (q (q (q (q (q (w 0x1b8c38080bd07e6 0xbc01686df0df6 0xc007802b0026 0xaca009c0050016) (w 0xf4a015c005015e 0x1bec01586bf00ae 0x143768a4b0e0e 0xa4c1f7804b002a)) (q (w 0x1400580030026 0x2a0c1f786e3005b 0x9fa017c00b0026 0x1834030801f016a) (w 0xb41f787010dc6 0xbc290800f002a 0x56002800b0026 0x71c15980430061))) (q (q (w 0x95c23883f30032 0x4c00582930492 0x12200fc005002a 0x1adc35d878705c2) (w 0x1d92001c0050006 0x18640c9830902be 0xf4c2d885b30ba2 0x1b0c10a85210006)) (q (w 0x7c149824904ae 0x3c00583f5002a 0x1b9400280130096 0x182001c00b002a) (w 0x148400183f30032 0x54149824904ae 0xe002800b0026 0x9a2005c00504c9)))) (q (q (q (w 0x140d9400f800a 0x5600280ae8027 0x2c200cc005014d 0x14050401f800a) (w 0xbe0028248805b 0xada018c0050565 0x141934033800a 0xde00288d2806b)) (q (w 0xcba01dc00504f5 0x141a5403d800a 0x10600283a8807f 0x1132021c00507b9) (w 0x141364045800a 0x12600283b4808f 0x9f2011c0050045 0x140a7404b800a))) (q (q (w 0x1460028282809b 0xaba02ac0050291 0x1400e4057800a 0x16e002830a803b) (w 0x2332002c005034d 0xb0c29e85bb0112 0x1763b38365048a 0x4da02fc41d03b9)) (q (w 0x179410d87e30776 0x17842c185df00d2 0x18629b841d0332 0x2a7202fc05f10f1) (w 0x46c00b406394fa 0x81405a86b100ea 0x180c32980631172 0x1c3c02f86a90d4e))))) (q (q (q (q (w 0xc1c46881c100c2 0x5438983cf0f96 0xba4386879b0d82 0xb200ac0030a6e) (w 0x36c3cc801d0ee2 0x1742d185c103c6 0x113c53e86050bba 0x91c20d8879083a)) (q (w 0x1964395884d0ca6 0x185430c87250e76 0x1c4c00a86110c26 0x14dc174870d0f36) (w 0x6c01b40158006 0x16d41bc80db0682 0x107c319840b0172 0x152420d841d0de2))) (q (q (w 0xcc408d86b10776 0x3bc20b8045006a 0xc38c8713079e 0x3640008128802f) (w 0x224449f85db1482 0x1f2c0e086030b6a 0x617483070582 0x18044d4801d0869)) (q (w 0x1294316889109fe 0x28bc2e1866b127e 0x432b8661009e 0xba418387cb0382) (w 0x24fc4c688b88003 0x26a40278a2f0132 0x1aa435386030ca6 0x1c4c00b86c10002)))) (q (q (q (w 0xc1c3e580150e1a 0x1fba000c00305d2 0x26a451780990052 0x5c360401b8ca6) (w 0x185430c884d0036 0x1b8438980150002 0xc49b803b0ff6 0x638586e90e06)) (q (w 0x5600c801f06d1 0x3e00f804d001d 0x3c1b480190061 0xec00bc05100b6) (w 0x4017800d0d72 0x5a000c7030006 0x43854017805e 0x27fc144804e8003))) (q (q (w 0x213400d401985ce 0x268a00ec6150c32 0x13c00c864f0172 0x743e582e7040e) (w 0x1a423080628033 0x5040bf82c305a6 0x1c6429b84950f5a 0x107400c86c1007e)) (q (w 0x1c3417489370772 0x13742bb86e10e26 0x1c2c00180010ff6 0xec35c40018dd2) (w 0x400b800d0e16 0xc5a000c7030006 0x15a006c11d004a 0x4a00bc2250ad6)))))) (q (q (q (q (q (w 0x16d400d4013809a 0x15c4112800c8033 0x4a006c06f00aa 0x14a009c369003e) (w 0x4a006c04b001a 0xc5401a40138086 0xf3c024803f082e 0x16a4005401b8006)) (q (w 0x5c01280550962 0x29f2005c04b0ad6 0x29f200bc021153e 0x21b200ec49f0e5e) (w 0xeb41dd86b1091a 0xe40ef870e803f 0x7438986f30836 0xc38685370812))) (q (q (w 0xb7416487830e76 0x7c48c80df0c96 0x12c29b80430026 0x343608225079e) (w 0x3638b87190e16 0x271a00ec04b00dd 0x17e435886990ca6 0x74360840900b2)) (q (w 0x1c3400684dd0ae2 0x12c38587190a6e 0x1c0c385803b0006 0xc000831f0d72) (w 0x3400d8702801b 0x10445e401b8002 0x761e783e10256 0x24c3f785b501a1)))) (q (q (q (w 0x22cc19983370d02 0x124c09288b709ca 0x10a41dc85350aba 0xfaa00fc003097e) (w 0x141c00888bd000a 0x124c350855d055a 0x1601c80c90096 0x139434080190cfd)) (q (w 0x12fc00f8199000a 0x106c20e80390e1e 0x4c00483b9003a 0x1c3438986f3079e) (w 0x1c5c18f86b90096 0x1c2c00580030066 0x1b04000800d0e06 0x1c2c35c803b0036))) (q (q (w 0x172000c003063e 0x184430984a10e4a 0xd940bf83070f5a 0x2002c0170332) (w 0x1074002400987de 0x1bf437680ef0836 0x82c21480070a6e 0x400182e90df2)) (q (w 0x1b7c011802a800b 0x400486e3000a 0xa1c0bc8014800b 0xbc00780c10062) (w 0x186c47a86df0a42 0xfec20487dd0d36 0x2437180070d7e 0x34c0008023000a))))) (q (q (q (w 0x4a43ef40058002 0xcdc2da80410bb6 0x1bc432b82dd0592 0x1ab41dd842501be) (w 0x66435f840900b2 0x9c28686df007a 0x1c040e5856d04a6 0x1bb400283470046)) (q (w 0x1bdc29b86fd0416 0x2437c8001000e 0x270c023400b8006 0x102433b86bf0cb2) (w 0x12541dc80c709ca 0x1be437b800b097e 0x1400480070416 0x1ad2000c0030002))) (q (w 0x1bdc00082d10076 0xfb4000c0030012 0x1c6c000c00114a6 0xc00085948007) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h4 h16 h28 h36 h43 h44 h47 h52 h58 h59 h64 h79 h94 h106 h108 h122 h127 h188
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712355 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1187,Z2332,Z3578⟩,⟨Z403,Z1388,(R Z2699 u100 100),Z3832⟩,⟨Z719,(R Z1601 u127 127),(R u57 Z2925 57),(R Z4129 u43 43)⟩,⟨Z981,(R u37 Z1909 37),Z3322,Z981⟩⟩,⟨⟨(R Z61 u4 4),Z1215,Z2435,Z3639⟩,⟨(R Z484 u42 42),Z1435,Z2771,Z3882⟩,⟨Z817,(R u37 (R u1 Z1666 1) 37),(R u121 Z3029 121),Z817⟩,⟨Z1037,(R u101 Z1987 101),Z3399,Z1037⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),(R Z2589 u122 122),Z3703⟩,⟨(R u79 Z550 79),Z1503,Z2812,(R Z3958 u60 60)⟩,⟨Z903,(R Z1761 u100 100),(R u121 Z3138 121),Z903⟩,⟨(R u21 Z1078 21),Z2047,Z3488,(R u21 Z1078 21)⟩⟩,⟨⟨Z288,(R (R Z1314 u28 28) u58 58),Z2645,Z3783⟩,⟨(R (R Z644 u5 5) u15 15),Z1553,Z2869,(R Z4062 u60 60)⟩,⟨Z941,(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),(R u47 Z3231 47),Z941⟩,⟨(R u21 Z1141 21),(R u108 (R u106 Z2156 106) 108),Z3525,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1193,Z2345,Z3593⟩,⟨(R u1 Z417 1),Z1392,(R u37 (R u21 Z2720 21) 37),Z3861⟩,⟨(R Z723 u94 94),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u121 Z2936 121),Z4137⟩,⟨Z988,(R u101 Z1932 101),Z3327,Z988⟩⟩,⟨⟨(R u65 Z65 65),Z1219,(R u57 Z2490 57),Z3652⟩,⟨Z499,Z1444,Z2790,Z3886⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R u108 Z3084 108),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1041,(R u101 Z2000 101),Z3428,Z1041⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2594,Z3756⟩,⟨(R u79 Z556 79),Z1510,Z2823,(R Z3998 u43 43)⟩,⟨Z920,(R u36 Z1775 36),Z3178,Z920⟩,⟨(R u21 Z1085 21),(R Z2062 u100 100),Z3505,(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1338 u122 122),Z2677,Z3810⟩,⟨Z651,Z1560,(R (R Z2884 u52 52) u64 64),(R Z4076 u60 60)⟩,⟨Z946,(R u101 Z1890 101),Z3303,Z946⟩,⟨Z1154,(R u108 Z2205 108),Z3550,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1197,Z2365,Z3614⟩,⟨Z455,Z1423,(R u101 (R u85 Z2746 85) 101),Z3874⟩,⟨(R (R u79 Z772 79) u111 111),Z1642,(R u121 Z2940 121),Z4154⟩,⟨(R (R (R Z1013 u4 4) u28 28) u52 52),(R u101 Z1938 101),Z3334,(R (R (R Z1013 u4 4) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z71 65),Z1223,Z2560,Z3658⟩,⟨(R u106 Z505 106),(R u21 Z1452 21),Z2794,(R Z3915 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,(R u108 Z3098 108),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1060 85),Z2019,Z3436,(R u85 Z1060 85)⟩⟩,⟨⟨Z173,(R u121 Z1277 121),(R (R Z2618 u52 52) u59 59),Z3761⟩,⟨(R (R (R Z586 u4 4) u16 16) u28 28),Z1514,Z2839,Z4008⟩,⟨Z924,Z1810,(R Z3183 u58 58),Z924⟩,⟨(R u85 Z1109 85),(R u121 (R u106 Z2096 106) 121),Z3512,(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1358,Z2684,Z3824⟩,⟨Z688,(R Z1579 u15 15),Z2894,Z4086⟩,⟨Z962,(R u101 Z1896 101),(R Z3311 u127 127),Z962⟩,⟨(R u85 Z1159 85),(R u108 (R u106 Z2253 106) 108),Z3566,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1202,Z2379,Z3618⟩,⟨Z470,Z1429,Z2766,Z3878⟩,⟨(R (R u79 Z776 79) u111 111),(R Z1654 u94 94),(R u121 Z2944 121),(R Z4165 u60 60)⟩,⟨Z1019,(R u47 (R u37 Z1960 37) 47),Z3341,Z1019⟩⟩,⟨⟨(R u1 Z102 1),Z1227,(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨Z520,(R u85 Z1490 85),Z2803,(R Z3937 u60 60)⟩,⟨Z897,(R Z1737 u42 42),(R u57 Z3111 57),Z897⟩,⟨(R u85 Z1069 85),(R u36 Z2028 36),Z3447,(R u85 Z1069 85)⟩⟩,⟨⟨Z247,Z1305,Z2639,Z3776⟩,⟨(R (R (R (R Z590 u4 4) u16 16) u28 28) u44 44),Z1518,(R Z2856 u127 127),(R Z4031 u60 60)⟩,⟨Z930,(R u36 Z1819 36),(R (R Z3206 u94 94) u122 122),Z930⟩,⟨(R u21 Z1130 21),(R u121 Z2109 121),Z3519,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R (R Z1366 u28 28) u59 59),(R Z2694 u100 100),Z3828⟩,⟨(R Z697 u16 16),(R u79 Z1585 79),Z2909,(R Z4125 u43 43)⟩,⟨Z970,Z1905,Z3317,Z970⟩,⟨(R u85 Z1170 85),(R u47 (R u37 Z2278 37) 47),Z3572,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1189,Z2333,Z3579⟩,⟨Z404,Z1389,(R u37 (R u21 Z2710 21) 37),Z3833⟩,⟨(R Z720 u94 94),Z1606,(R u57 Z2927 57),(R (R Z4130 u43 43) u60 60)⟩,⟨Z982,(R u37 Z1910 37),Z3323,Z982⟩⟩,⟨⟨(R u65 Z62 65),Z1216,(R u47 Z2437 47),Z3644⟩,⟨Z491,Z1438,Z2776,Z3883⟩,⟨Z829,(R u37 (R u1 Z1672 1) 37),(R u121 Z3039 121),Z829⟩,⟨Z1038,(R u101 Z1988 101),Z3417,Z1038⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),(R Z2591 u122 122),Z3742⟩,⟨(R u79 Z551 79),Z1504,Z2813,(R Z3960 u127 127)⟩,⟨Z904,Z1765,(R u121 Z3150 121),Z904⟩,⟨(R u21 Z1080 21),Z2053,Z3495,(R u21 Z1080 21)⟩⟩,⟨⟨Z290,Z1328,Z2646,Z3784⟩,⟨(R u79 Z645 79),Z1554,Z2875,(R Z4069 u43 43)⟩,⟨Z943,(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),(R (R Z3233 u59 59) u64 64),Z943⟩,⟨(R u21 Z1142 21),(R u108 (R u106 Z2158 106) 108),Z3542,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1194,(R Z2354 u42 42),Z3602⟩,⟨(R u65 Z434 65),Z1393,(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨(R u79 Z756 79),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u121 Z2937 121),(R Z4138 u60 60)⟩,⟨Z989,(R u101 Z1934 101),Z3328,Z989⟩⟩,⟨⟨(R u65 Z67 65),Z1220,(R u121 Z2516 121),Z3653⟩,⟨(R u106 Z501 106),Z1445,Z2791,Z3903⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),(R u108 Z3088 108),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1044 21),(R Z2009 u111 111),Z3432,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),Z2613,Z3758⟩,⟨(R u79 Z557 79),Z1511,Z2824,Z4000⟩,⟨Z921,(R Z1791 u43 43),(R (R Z3179 u58 58) u64 64),Z921⟩,⟨(R u85 Z1103 85),(R Z2063 u100 100),Z3508,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1339 u94 94) u122 122),Z2678,Z3816⟩,⟨(R u79 Z657 79),Z1562,(R (R Z2885 u52 52) u64 64),(R Z4078 u127 127)⟩,⟨Z954,(R u101 Z1892 101),Z3305,Z954⟩,⟨(R u85 Z1156 85),(R Z2222 u111 111),Z3551,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1199,(R u106 Z2372 106),Z3615⟩,⟨Z459,Z1424,Z2753,Z3875⟩,⟨(R (R u79 Z773 79) u111 111),Z1650,(R u121 Z2941 121),(R Z4156 u60 60)⟩,⟨(R (R (R Z1014 u4 4) u28 28) u52 52),(R u101 Z1939 101),Z3335,(R (R (R Z1014 u4 4) u28 28) u52 52)⟩⟩,⟨⟨Z87,Z1224,(R (R Z2562 u52 52) u58 58),Z3660⟩,⟨Z506,Z1470,Z2796,Z3925⟩,⟨Z883,(R u36 Z1724 36),(R Z3100 u122 122),Z883⟩,⟨(R u85 Z1062 85),(R u36 Z2022 36),Z3437,(R u85 Z1062 85)⟩⟩,⟨⟨Z179,(R u121 Z1280 121),(R (R Z2619 u52 52) u59 59),Z3762⟩,⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z1515,Z2842,(R Z4011 u60 60)⟩,⟨Z925,Z1811,(R (R Z3184 u58 58) u64 64),Z925⟩,⟨(R u85 Z1112 85),(R u121 (R u106 Z2100 106) 121),Z3514,(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1363 u28 28) u59 59),Z2686,Z3825⟩,⟨Z690,Z1580,Z2906,(R Z4097 u60 60)⟩,⟨Z967,(R u101 Z1898 101),(R Z3313 u127 127),Z967⟩,⟨(R u85 Z1166 85),(R u108 (R u106 Z2261 106) 108),Z3568,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨Z35,Z1205,(R u47 Z2385 47),Z3619⟩,⟨Z471,Z1430,Z2767,Z3879⟩,⟨(R u79 Z805 79),(R Z1655 u94 94),(R (R u121 Z2945 121) u122 122),(R (R Z4166 u60 60) u127 127)⟩,⟨Z1020,(R u47 (R u37 Z1969 37) 47),Z3372,Z1020⟩⟩,⟨⟨(R u1 Z103 1),Z1228,Z2580,Z3666⟩,⟨(R (R Z538 u15 15) u43 43),(R u85 Z1493 85),Z2804,(R Z3939 u127 127)⟩,⟨Z898,(R u106 Z1755 106),(R u57 Z3112 57),Z898⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2029 36),Z3449,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1310 u28 28) u58 58),Z2641,Z3778⟩,⟨(R (R (R (R Z591 u4 4) u16 16) u28 28) u44 44),Z1519,(R Z2858 u127 127),(R Z4040 u43 43)⟩,⟨Z932,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z3207 u94 94) u122 122),Z932⟩,⟨(R u21 Z1131 21),(R u108 (R u106 Z2144 106) 108),Z3521,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z1369,(R Z2696 u100 100),Z3829⟩,⟨Z698,(R u79 Z1587 79),Z2910,(R Z4126 u43 43)⟩,⟨Z971,(R u37 Z1906 37),Z3318,Z971⟩,⟨(R u85 Z1171 85),(R u101 Z2322 101),Z3574,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1190,Z2343,Z3589⟩,⟨Z405,Z1390,(R u37 (R u21 Z2716 21) 37),Z3835⟩,⟨(R Z721 u94 94),(R (R Z1628 u28 28) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4131 u43 43)⟩,⟨Z983,(R u37 Z1911 37),Z3325,Z983⟩⟩,⟨⟨(R u65 Z63 65),Z1217,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3645⟩,⟨(R u106 Z492 106),Z1439,Z2777,Z3884⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R u121 Z3040 121),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1039,(R u101 Z1996 101),Z3418,Z1039⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1248 57),(R Z2592 u122 122),Z3746⟩,⟨Z554,Z1506,Z2814,Z3992⟩,⟨Z906,(R u36 Z1771 36),(R Z3155 u127 127),Z906⟩,⟨(R u21 Z1081 21),(R Z2058 u100 100),Z3500,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1336 u94 94) u122 122),Z2674,Z3787⟩,⟨(R u79 Z647 79),Z1557,(R (R Z2880 u52 52) u64 64),Z4070⟩,⟨Z944,(R u37 (R Z1888 u5 5) 37),Z3301,Z944⟩,⟨(R u21 Z1143 21),(R u106 Z2161 106),Z3545,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1195,(R u106 Z2361 106),Z3610⟩,⟨(R u65 Z443 65),Z1421,(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨(R u79 Z762 79),Z1639,(R u121 Z2938 121),(R Z4145 u60 60)⟩,⟨Z990,(R u101 Z1936 101),Z3331,Z990⟩⟩,⟨⟨(R u65 Z68 65),Z1221,Z2537,Z3654⟩,⟨(R u106 Z503 106),Z1447,Z2792,(R Z3908 u43 43)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),(R u108 Z3095 108),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1050 21),Z2011,Z3433,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),(R (R Z2615 u52 52) u59 59),Z3759⟩,⟨Z558,Z1512,Z2829,Z4001⟩,⟨Z922,Z1808,(R (R Z3180 u58 58) u64 64),Z922⟩,⟨(R u85 Z1106 85),(R (R Z2086 u42 42) u43 43),Z3509,(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1340 u94 94) u122 122),Z2680,Z3817⟩,⟨(R Z669 u69 69),Z1566,Z2887,(R Z4083 u43 43)⟩,⟨Z956,(R u101 Z1894 101),Z3308,Z956⟩,⟨(R u85 Z1157 85),(R u108 (R u106 Z2250 106) 108),Z3563,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1200,(R u106 Z2373 106),Z3616⟩,⟨Z460,Z1425,Z2764,Z3876⟩,⟨(R (R u79 Z774 79) u111 111),Z1651,(R u121 Z2942 121),(R Z4157 u60 60)⟩,⟨(R (R (R Z1015 u4 4) u28 28) u52 52),(R u101 Z1941 101),Z3337,(R (R (R Z1015 u4 4) u28 28) u52 52)⟩⟩,⟨⟨Z88,Z1225,(R (R Z2563 u52 52) u58 58),Z3661⟩,⟨Z512,(R u85 Z1487 85),Z2797,(R Z3930 u43 43)⟩,⟨Z894,(R u36 Z1725 36),Z3105,Z894⟩,⟨(R u85 Z1066 85),(R u36 Z2023 36),Z3439,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z189 u100 100),Z1282,Z2630,Z3763⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1516,Z2851,(R Z4012 u60 60)⟩,⟨Z927,(R Z1813 u100 100),Z3198,Z927⟩,⟨(R Z1128 u94 94),(R u121 Z2102 121),Z3515,(R Z1128 u94 94)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1364 u28 28) u59 59),Z2688,Z3826⟩,⟨(R Z693 u16 16),(R u79 Z1582 79),Z2907,(R Z4098 u60 60)⟩,⟨Z968,(R u101 Z1901 101),(R Z3314 u127 127),Z968⟩,⟨(R u85 Z1167 85),(R u108 (R u106 Z2265 106) 108),Z3569,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1206,(R u47 Z2390 47),Z3620⟩,⟨Z473,Z1431,Z2768,Z3880⟩,⟨(R u79 Z806 79),(R Z1656 u94 94),(R u121 Z3027 121),(R Z4167 u127 127)⟩,⟨Z1023,(R u47 (R u37 Z1972 37) 47),Z3384,Z1023⟩⟩,⟨⟨(R u1 Z104 1),Z1235,Z2586,Z3668⟩,⟨Z541,(R Z1496 u94 94),Z2806,Z3946⟩,⟨Z899,(R u106 Z1756 106),(R u57 Z3118 57),Z899⟩,⟨Z1076,(R u36 Z2030 36),Z3452,Z1076⟩⟩,⟨⟨Z284,(R (R Z1311 u28 28) u58 58),Z2642,Z3780⟩,⟨Z618,Z1520,Z2859,(R Z4047 u60 60)⟩,⟨Z934,(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R Z3209 u94 94) u122 122),Z934⟩,⟨(R u21 Z1133 21),(R u108 (R u106 Z2145 106) 108),Z3522,(R u21 Z1133 21)⟩⟩,⟨⟨Z400,Z1373,(R Z2697 u100 100),Z3830⟩,⟨Z706,(R u79 Z1591 79),Z2911,(R Z4127 u43 43)⟩,⟨Z972,(R u37 Z1907 37),Z3319,Z972⟩,⟨Z1180,(R Z2325 u111 111),Z3575,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1191,Z2344,Z3591⟩,⟨(R u1 Z408 1),Z1391,(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨(R Z722 u94 94),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u121 Z2935 121),(R (R Z4132 u43 43) u127 127)⟩,⟨Z985,(R u37 Z1913 37),Z3326,Z985⟩⟩,⟨⟨(R u65 Z64 65),Z1218,Z2488,Z3651⟩,⟨(R u106 Z495 106),Z1441,Z2778,Z3885⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R u121 Z3041 121),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1040,(R u101 Z1997 101),Z3427,Z1040⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1251 57),(R Z2593 u122 122),Z3752⟩,⟨(R u79 Z555 79),Z1507,Z2815,(R Z3997 u43 43)⟩,⟨Z908,(R u36 Z1772 36),Z3158,Z908⟩,⟨(R u21 Z1083 21),(R Z2059 u100 100),Z3501,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1337 u94 94) u122 122),Z2675,Z3791⟩,⟨(R u79 Z648 79),Z1558,(R (R Z2881 u52 52) u64 64),Z4075⟩,⟨Z945,(R u101 Z1889 101),Z3302,Z945⟩,⟨(R u21 Z1144 21),(R (R u106 Z2168 106) u122 122),Z3546,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1196,(R u106 Z2362 106),Z3613⟩,⟨(R u65 Z449 65),Z1422,(R u101 (R u85 Z2745 85) 101),Z3873⟩,⟨(R u79 Z764 79),Z1641,(R u121 Z2939 121),(R Z4151 u60 60)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1937 101),Z3333,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z69 65),Z1222,Z2541,Z3656⟩,⟨(R u106 Z504 106),(R u21 Z1449 21),Z2793,Z3914⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),(R u108 Z3097 108),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2016 36),Z3434,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z139,(R u121 Z1274 121),(R (R Z2616 u52 52) u59 59),Z3760⟩,⟨Z565,Z1513,Z2838,Z4004⟩,⟨Z923,Z1809,(R (R Z3181 u58 58) u64 64),Z923⟩,⟨(R u85 Z1108 85),(R u121 (R u106 Z2093 106) 121),Z3510,(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1341,Z2682,Z3823⟩,⟨Z671,Z1571,Z2889,(R Z4084 u43 43)⟩,⟨Z959,(R u101 Z1895 101),Z3309,Z959⟩,⟨(R u85 Z1158 85),(R u108 (R u106 Z2252 106) 108),Z3564,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1201,(R u106 Z2374 106),Z3617⟩,⟨Z462,Z1427,Z2765,Z3877⟩,⟨(R (R u79 Z775 79) u111 111),(R Z1653 u94 94),(R u121 Z2943 121),(R Z4162 u60 60)⟩,⟨Z1017,Z1958,Z3339,Z1017⟩⟩,⟨⟨(R u1 Z101 1),Z1226,(R (R Z2565 u52 52) u58 58),Z3663⟩,⟨Z515,(R u85 Z1488 85),Z2802,Z3933⟩,⟨Z896,(R u36 Z1728 36),(R u57 Z3106 57),Z896⟩,⟨(R u85 Z1068 85),Z2025,Z3445,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z191 u100 100),Z1288,Z2636,Z3764⟩,⟨(R (R (R Z589 u4 4) u28 28) u44 44),Z1517,(R Z2854 u127 127),(R Z4024 u43 43)⟩,⟨Z929,(R Z1814 u100 100),(R Z3205 u122 122),Z929⟩,⟨Z1129,(R u121 Z2106 121),Z3517,Z1129⟩⟩,⟨⟨(R Z376 u4 4),(R (R Z1365 u28 28) u59 59),Z2691,Z3827⟩,⟨(R Z694 u16 16),Z1584,Z2908,(R Z4124 u43 43)⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R Z3315 u127 127),Z969⟩,⟨(R u85 Z1168 85),Z2276,Z3570,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1213,(R u47 (R (R Z2408 u15 15) u43 43) 47),Z3635⟩,⟨Z476,Z1433,Z2770,Z3881⟩,⟨(R u79 Z811 79),(R Z1658 u94 94),(R u121 Z3028 121),(R u79 Z811 79)⟩,⟨Z1036,(R u101 Z1985 101),Z3397,Z1036⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),(R Z2588 u122 122),Z3670⟩,⟨(R u79 Z544 79),Z1501,Z2811,(R Z3951 u43 43)⟩,⟨Z901,(R u106 Z1758 106),(R u121 Z3137 121),Z901⟩,⟨(R u21 Z1077 21),Z2031,Z3458,(R u21 Z1077 21)⟩⟩,⟨⟨Z287,(R (R Z1312 u28 28) u58 58),Z2644,Z3782⟩,⟨(R (R Z640 u5 5) u15 15),Z1524,Z2863,(R Z4055 u43 43)⟩,⟨Z936,(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),(R (R Z3210 u94 94) u122 122),Z936⟩,⟨(R u21 Z1140 21),(R u108 (R u106 Z2154 106) 108),Z3524,(R u21 Z1140 21)⟩⟩,⟨⟨Z402,Z1375,(R Z2698 u100 100),Z3831⟩,⟨(R Z718 u94 94),(R u79 Z1596 79),(R u57 Z2923 57),(R Z4128 u43 43)⟩,⟨Z980,(R u37 Z1908 37),Z3321,Z980⟩,⟨Z1182,Z2329,Z3577,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
