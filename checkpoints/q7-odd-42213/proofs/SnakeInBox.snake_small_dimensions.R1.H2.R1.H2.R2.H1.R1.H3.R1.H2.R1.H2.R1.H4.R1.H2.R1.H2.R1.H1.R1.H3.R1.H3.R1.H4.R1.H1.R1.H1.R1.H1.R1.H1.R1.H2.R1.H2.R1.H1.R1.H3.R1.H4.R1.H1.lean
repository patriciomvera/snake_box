import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2732746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154966773776) (lf 57349) (lf 57349)) (lf 8412490009117514285188) (lf 1646665) (lf 128108608659657)) (node (node (lf 40134926082057) (lf 2080803) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 7449862223) (lf 15906513073)) (node (node (lf 29138736029701) (lf 125359358771296) (lf 29138736029701) (lf 29138736029701)) (lf 32988905898004) (lf 122609976631495) (lf 141304224653501)) (node (lf 3394471143134332141580) (lf 138551150198956) (lf 53332690051153) (lf 3326251))) (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 1035923583082487970) (lf 936859236700815496) (lf 15638012073)) (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 53331750395977) (lf 2056439)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 3422871575) (lf 16846135515) (lf 141304359002361)) (node (lf 999903581216882830) (lf 1597507) (lf 1153045214564843680) (lf 3227975))) (node (node (node (lf 11074183301) (lf 15033171996) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 13892706439) (lf 15033983072) (lf 13892706439) (lf 13892706439)) (lf 12819226767) (lf 14027432081) (lf 16577781975)) (node (lf 13745439023113) (lf 4228341811) (lf 12839492372788972978204) (lf 3260675)) (node (lf 123705863905425) (lf 125907840344261) (lf 128108474425541) (lf 3244381))) (node (node (node (lf 13355835527) (lf 13422362659) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034107016) (lf 14027432133) (lf 17114718415)) (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 14832787653) (lf 16980599003)) (node (lf 828750302635278472) (lf 68723570860085) (lf 15101321435) (lf 3211543)) (node (lf 29140078338053) (lf 98530627489893313900199942) (lf 495452590436827174) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 136349106503696) (lf 286727) (lf 286727)) (lf 3154452519) (lf 43985364631620) (lf 15638257833)) (node (node (lf 84122371432583) (lf 13087604776) (lf 84122371432583) (lf 84122371432583)) (lf 4094009381) (lf 14027448463) (lf 1153052362330144944)) (node (node (lf 10182836929063844724740) (lf 136354475212896) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 99517816152213) (lf 1108007568553951382) (lf 1153060609606910140)) (node (lf 10805764239) (lf 516143) (lf 53332622934096) (lf 3178813))) (node (node (node (lf 2483101701) (lf 15771828248) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 1044949476249731208) (lf 893035)) (node (node (lf 1155085) (lf 125356405981236) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 12396644407632502292496) (lf 2056419)) (node (node (lf 5838659603) (lf 16912449643) (lf 5838659603) (lf 5838659603)) (lf 3355754518) (lf 14698569883) (lf 141304358969569)) (node (lf 53328528777241) (lf 811075) (lf 15504023779) (lf 3195211))) (node (node (node (lf 1105927) (lf 1925148) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 1925327) (lf 16980484301)) (node (node (lf 2951695242168969035784) (lf 15436636262) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719401) (lf 15101206673) (lf 136905775456441)) (node (lf 13745371906056) (lf 12685107379) (lf 15101305037) (lf 3178761)) (node (lf 417827) (lf 15369609413) (lf 130307497435301) (lf 3211615))) (node (node (node (lf 7305658333200028598407) (lf 15033172003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876591) (lf 15906480325) (lf 140203773452463)) (node (node (lf 14161191059) (lf 15772221512) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 14765670548) (lf 16846119099)) (node (lf 12550627475) (lf 8389107765) (lf 140202833862863) (lf 3195173)) (node (lf 88255274378863047984037892) (lf 127007486189767) (lf 131407143526599) (lf 3277179)))) (node (node (node (node (lf 1106053) (lf 10200834072) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 114912455614661) (lf 16712016101)) (node (node (lf 110511187370119) (lf 125355600674856) (lf 110511187370119) (lf 110511187370119)) (lf 12685025453) (lf 16040845519) (lf 1153051262549885104)) (node (node (lf 12147925139) (lf 15301697636) (lf 12147925139) (lf 12147925139)) (lf 103915996881045) (lf 1794139) (lf 141304358985951)) (node (lf 14966595727) (lf 4228358177) (lf 53332488618016) (lf 3178821))) (node (node (node (lf 4630814725) (lf 286748) (lf 4630814725) (lf 4630814725)) (lf 26391030841380) (lf 647235) (lf 1941739)) (node (node (lf 112709673787525) (lf 136351522422836) (lf 112709673787525) (lf 112709673787525)) (lf 7449600047) (lf 15101206735) (lf 1859763)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280857) (lf 68725987057755) (lf 17249050849)) (node (lf 2214797329) (lf 1859779) (lf 59930162520101) (lf 3342667))) (node (node (node (lf 2617434119) (lf 11274616867) (lf 2617434119) (lf 2617434119)) (lf 128104447385737) (lf 5436448837) (lf 139104127590573)) (node (node (lf 7674638247921714299016) (lf 1925315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 5839151123) (lf 140754200477880)) (node (lf 101715094462601) (lf 12550824091) (lf 1135030266232520908) (lf 3178765)) (node (lf 1466531) (lf 1630279) (lf 1062975421309026468) (lf 3195245))) (node (node (node (lf 40133852209159) (lf 15435874339) (lf 40133852209159) (lf 40133852209159)) (lf 1532077) (lf 15906480269) (lf 16040960209)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 1761367) (lf 68726792364093)) (node (lf 51129505521691) (lf 33538661785629) (lf 14967070935) (lf 3211559)) (node (lf 125905692598437) (lf 127007083520135) (lf 9076870068535266394310) (lf 9663963152)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 128106595147913) (lf 136904835899561)) (node (node (lf 92919001325701) (lf 136350717116456) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 1712209) (lf 811091)) (node (node (lf 12147925125) (lf 17047519332) (lf 12147925125) (lf 12147925125)) (lf 846776247694688404) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 999887088542466190) (lf 4161241136) (lf 1153045214564942032) (lf 3293509))) (node (node (node (lf 11074084997) (lf 548892) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 876635) (lf 1941613)) (node (node (lf 1215997189231337478) (lf 13423370312) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 16040468655) (lf 14027432137) (lf 16712130791)) (node (lf 14429642899) (lf 136351858458776) (lf 53332555702301) (lf 3187075)) (node (lf 10625756950164750401552) (lf 55530236715013) (lf 55531914428452) (lf 3293521))) (node (node (node (lf 10134560903) (lf 548899) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 6241755205) (lf 1648378493627121710)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 11879702673) (lf 1728659) (lf 8389615707)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 1576312652513886286) (lf 3178773)) (node (lf 55528357437477) (lf 47833655336967) (lf 60480052543558) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 1925283) (lf 40134925950981) (lf 40134925950981)) (lf 1532067) (lf 6376005711) (lf 17248919785)) (node (node (lf 29138736029715) (lf 15772336214) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 51682885648454) (lf 68726725247036)) (node (lf 51131384569877) (lf 139100906021045) (lf 17114587351) (lf 3195179)) (node (lf 99517413499013) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 9664225296))))) (node (node (node (node (node (lf 286725) (lf 125353990062096) (lf 286725) (lf 286725)) (lf 8412526037914533249156) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 79790579942186610048679940) (lf 2080931) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 14027448519) (lf 17248886993)) (node (node (lf 29139004465157) (lf 126458870415456) (lf 29139004465157) (lf 29139004465157)) (lf 101716973740197) (lf 135804653068487) (lf 141304224522429)) (node (lf 10805797007) (lf 138551150149804) (lf 53332690051105) (lf 3178801))) (node (node (node (lf 873787397950718084) (lf 125354526933016) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 53331750395921) (lf 2023651)) (node (node (lf 1677910023) (lf 17047535718) (lf 1677910023) (lf 1677910023)) (lf 4228177943) (lf 14832853147) (lf 17249067261)) (node (lf 1318945) (lf 565315) (lf 1153045214430625952) (lf 3293511))) (node (node (node (lf 13221666949) (lf 15301640220) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 1925325) (lf 16980484325)) (node (node (lf 927837190414786694) (lf 15301640259) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 15101206729) (lf 1144050661371723990)) (node (lf 144128933447761928) (lf 8254906427) (lf 15101305051) (lf 3293443)) (node (lf 1335331) (lf 15369576645) (lf 125909316706469) (lf 3277149))) (node (node (node (lf 11208417415) (lf 13423108168) (lf 11208417415) (lf 11208417415)) (lf 483373) (lf 14832771277) (lf 17114718383)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14161584277) (lf 16980598971)) (node (lf 828750302635262088) (lf 68723570860061) (lf 123710025162959) (lf 3277083)) (node (lf 55528894341157) (lf 98531217785703672605851654) (lf 131407277777095) (lf 3162491)))) (node (node (node (node (lf 548871) (lf 138548129792016) (lf 548871) (lf 548871)) (lf 56628003282983) (lf 40136872591368) (lf 136904835915977)) (node (node (lf 92918464454791) (lf 109962437656616) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 14966972615) (lf 1071986469257216176)) (node (node (lf 10182836931262867980292) (lf 138553498501216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103916265447589) (lf 1108003719927611542) (lf 1153060609606779068)) (node (lf 12819112087) (lf 17114325179) (lf 53332622934048) (lf 3277117))) (node (node (node (lf 4630585349) (lf 136349643374616) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 647245) (lf 909419)) (node (node (lf 24740957921293) (lf 126455917625396) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 123709085573321) (lf 2056403)) (node (node (lf 5838659591) (lf 16913358972) (lf 5838659591) (lf 5838659591)) (lf 4161060886) (lf 16846119067) (lf 17249067233)) (node (lf 2214830097) (lf 1614019) (lf 8634112179769926238370) (lf 3244363))) (node (node (node (lf 1543577607) (lf 16643981340) (lf 1543577607) (lf 1543577607)) (lf 128104984289445) (lf 1794243) (lf 16980484269)) (node (node (lf 114908697059465) (lf 876611) (lf 114908697059465) (lf 114908697059465)) (lf 3288719377) (lf 8265082710607389065360) (lf 141303956185273)) (node (lf 17593863946248) (lf 12685107355) (lf 16980386013) (lf 3211529)) (node (lf 811043) (lf 13758931077) (lf 1062977070778040516) (lf 3318163))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 136352864600136) (lf 10403111059) (lf 10403111059)) (lf 483379) (lf 14094467220) (lf 9372081034554964132026)) (node (lf 14698111123) (lf 4094009373) (lf 15101321423) (lf 3227941)) (node (lf 88255274414894044026257412) (lf 113812943986823) (lf 127008828350631) (lf 3309947)))) (node (node (node (node (lf 1204357) (lf 10939990040) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 128106595147973) (lf 15638241481)) (node (node (lf 110512261111943) (lf 126455112319016) (lf 110512261111943) (lf 110512261111943)) (lf 11879686285) (lf 14966972559) (lf 1007715)) (node (node (lf 99516071190661) (lf 15772450916) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163571364) (lf 6376104027) (lf 141304358985919)) (node (lf 10403111055) (lf 4228259873) (lf 141302345474257) (lf 3195205))) (node (node (node (lf 2508919334607006007301) (lf 1335324) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 22542538801160) (lf 745551) (lf 1958123)) (node (node (lf 112711552868493) (lf 138550545711156) (lf 112711552868493) (lf 112711552868493)) (lf 4058562945784431820814) (lf 123709085573265) (lf 1728691)) (node (node (lf 10268893319) (lf 17047683192) (lf 10268893319) (lf 10268893319)) (lf 136901614182553) (lf 53332555816989) (lf 17249018081)) (node (lf 53328528744465) (lf 1613893) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 4764917767) (lf 11275624488) (lf 4764917767) (lf 4764917767)) (lf 101716705222793) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850316) (lf 16643981379) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215841098488869093392) (lf 12470404365078690807826) (lf 136905708339384)) (node (lf 101715631349909) (lf 16845856923) (lf 1826911) (lf 3293453)) (node (lf 1859747) (lf 47834058006599) (lf 1062977070777794724) (lf 3309933))) (node (node (node (lf 40134925950983) (lf 15436374118) (lf 40134925950983) (lf 40134925950983)) (lf 1925293) (lf 8707854109071898083468) (lf 17248936169)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 52232641470535) (lf 68727664902236)) (node (lf 33537319477269) (lf 68723570810925) (lf 17114587355) (lf 3227943)) (node (lf 99517145063557) (lf 127008023109831) (lf 9076870068535266394278) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 114912455598217) (lf 128108474212521)) (node (node (lf 110511187370117) (lf 138549740404776) (lf 110511187370117) (lf 110511187370117)) (lf 15906218149) (lf 53331750412361) (lf 811059)) (node (node (lf 810731505810817156) (lf 15435915366) (lf 810731505810817156) (lf 810731505810817156)) (lf 846777897163456660) (lf 8255168603) (lf 9445881521099197104318)) (node (lf 999903581619568790) (lf 4161241120) (lf 1013431976714698912) (lf 3342661))) (node (node (node (lf 13221568645) (lf 1597468) (lf 13221568645) (lf 13221568645)) (lf 101716168335525) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 9731956871) (lf 14362001475) (lf 9731956871) (lf 9731956871)) (lf 12819226791) (lf 114912724066449) (lf 16712130775)) (node (lf 14429642887) (lf 136351858360472) (lf 68725987057693) (lf 3195139)) (node (lf 10805780625) (lf 11953832472922519257092) (lf 486444291670442020) (lf 3342673))) (node (node (node (lf 11208302727) (lf 1597475) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 7315497029) (lf 17114718439)) (node (node (lf 1543675923) (lf 2080835) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 14698602707) (lf 8389615675)) (node (lf 720660063086346376) (lf 4094124061) (lf 1576312102422495310) (lf 3227925)) (node (lf 29139809902597) (lf 56629748359175) (lf 60480052543526) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 16644333688) (lf 22541666230281) (lf 22541666230281)) (lf 1925307) (lf 7449747535) (lf 15906709681)) (node (node (lf 29139004465171) (lf 136353804124246) (lf 29139004465171) (lf 29139004465171)) (lf 32988906012708) (lf 51682885648406) (lf 141304224768221)) (node (lf 51131384569869) (lf 139100905971885) (lf 17114587343) (lf 3244331)) (node (lf 125906229502117) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 13087408144))))) (node (node (node (node (node (lf 548869) (lf 126453501706256) (lf 548869) (lf 548869)) (lf 8412526040113556504708) (lf 44535120453641) (lf 16712016103)) (node (node (lf 79791760533807327459983364) (lf 98967321215016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288702989) (lf 14966989007) (lf 17248886961)) (node (node (lf 10182728842672787832836) (lf 15033262176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103915996995749) (lf 1108007568553951430) (lf 139104127525053)) (node (lf 12819112091) (lf 1564735) (lf 53332689952801) (lf 3211569))) (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 1035923583015338118) (lf 1044945627757707400) (lf 9150634525732254580904)) (node (node (lf 110512261243017) (lf 117659824472116) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 53331750363153) (lf 2023635)) (node (node (lf 47830433718279) (lf 16643981419) (lf 47830433718279) (lf 47830433718279)) (lf 4161159206) (lf 16846151899) (lf 141304359002337)) (node (lf 18143888220177) (lf 581699) (lf 1859683) (lf 3342663))) (node (node (node (lf 13221798021) (lf 15435874332) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 1695939) (lf 15906676941)) (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 123709085524113) (lf 2039929)) (node (lf 144128933447761928) (lf 4501284810151336230938) (lf 139103322218715) (lf 3326211)) (node (lf 303139) (lf 13490495621) (lf 130307766132933) (lf 3293533))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 876589) (lf 15906513101) (lf 16040714415)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 434227) (lf 14832672917) (lf 17114816731)) (node (lf 1269787) (lf 4094074925) (lf 140202833862871) (lf 3178785)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 131407277777063) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 17046831120) (lf 548883) (lf 548883)) (lf 2751782919) (lf 43985364631560) (lf 136904835915945)) (node (node (lf 110510650499207) (lf 117659019165736) (lf 110510650499207) (lf 110510650499207)) (lf 7315365933) (lf 16040714439) (lf 1153052362329948336)) (node (node (lf 99516071190675) (lf 17047486560) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 1108007568553853078) (lf 1139548160517701820)) (node (lf 14966595735) (lf 17114325167) (lf 436900847076114464) (lf 3309885))) (node (node (node (lf 2483200005) (lf 138548666662936) (lf 2483200005) (lf 2483200005)) (lf 26940786663433) (lf 630851) (lf 876643)) (node (node (lf 9887797121270329483268) (lf 12080472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 14027448521) (lf 2056371)) (node (node (lf 10256777027746147745798) (lf 2080875) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101716973658265) (lf 9224371956933029675162) (lf 17249050873)) (node (lf 53328528777233) (lf 1630403) (lf 1876069) (lf 3260747))) (node (node (node (lf 2617319431) (lf 16912449564) (lf 2617319431) (lf 2617319431)) (lf 101716168319113) (lf 1053962173398220994) (lf 15906480301)) (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703017) (lf 1728595) (lf 140754200477928)) (node (lf 17593863929864) (lf 12819325107) (lf 139103322218701) (lf 3227913)) (node (lf 1351843) (lf 15369543813) (lf 1062977070778040484) (lf 3342687))) (node (node (node (lf 13745036271623) (lf 15301640227) (lf 13745036271623) (lf 13745036271623)) (lf 1433773) (lf 15906611405) (lf 16040960233)) (node (node (lf 12013723795) (lf 138551887888456) (lf 12013723795) (lf 12013723795)) (lf 417811) (lf 120960373522580) (lf 2072701)) (node (lf 14698373275) (lf 8389107757) (lf 17114603743) (lf 3309861)) (node (lf 99517413531813) (lf 127008023060679) (lf 131407143297191) (lf 83572547584016)))) (node (node (node (node (lf 1335429) (lf 92369177608216) (lf 1335429) (lf 1335429)) (lf 6912532487) (lf 110514274869385) (lf 15638241449)) (node (node (lf 84122371432581) (lf 11275165736) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 16040714383) (lf 1007699)) (node (node (lf 10268876933) (lf 136354743648356) (lf 10268876933) (lf 10268876933)) (lf 846777897163571348) (lf 6241869907) (lf 9445881521099734106334)) (node (lf 14966546583) (lf 4094042145) (lf 141302345474209) (lf 3227973))) (node (node (node (lf 9463472261) (lf 11274616860) (lf 9463472261) (lf 9463472261)) (lf 26391030841352) (lf 876623) (lf 1925347)) (node (node (lf 112711552835717) (lf 17047126068) (lf 112711552835717) (lf 112711552835717)) (lf 11879702695) (lf 14027448465) (lf 1126035161941164210)) (node (node (lf 14429659287) (lf 17047715964) (lf 14429659287) (lf 14429659287)) (lf 101716906541208) (lf 68725718605853) (lf 1157564759124410592)) (node (lf 6509830169) (lf 55530505183301) (lf 59380406698052) (lf 3211601))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (lf 128105521225897) (lf 7315529805) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 16644595832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 1761491) (lf 140754200363192)) (node (lf 101715094446217) (lf 9224227824150620029082) (lf 53332690034775) (lf 3326221)) (node (lf 1351717) (lf 56630151028807) (lf 1892455) (lf 3342701))) (node (node (node (lf 22541666164741) (lf 1925155) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 1695823) (lf 16040927409)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 837768498751226002) (lf 52232641470487) (lf 68727664902204)) (node (lf 51129505521685) (lf 68723570810909) (lf 140202699579599) (lf 3309863)) (node (lf 125906229469349) (lf 118211393151111) (lf 8781695141208057757862) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 109961363914776) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 128106595131529) (lf 16712016073)) (node (node (lf 110512261111941) (lf 17047027752) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 44535523123217) (lf 679987)) (node (node (lf 1237015) (lf 15772467302) (lf 1237015) (lf 1237015)) (lf 4228276263) (lf 6376087579) (lf 9445881518900173848766)) (node (lf 999903581619568782) (lf 4161142816) (lf 1153045214564941984) (lf 3162439))) (node (node (node (lf 11074117765) (lf 13422362652) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 1695949) (lf 68726792429613)) (node (node (lf 11745239183) (lf 14362894422) (lf 11745239183) (lf 11745239183)) (lf 11745419407) (lf 15101206733) (lf 17114783975)) (node (lf 1253401) (lf 1531963) (lf 68725718491165) (lf 3227907)) (node (lf 15100813465) (lf 11953940561512599404548) (lf 59380406452260) (lf 3162451))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 7315628109) (lf 16040911055)) (node (node (lf 3422724115) (lf 2080963) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 14430134419) (lf 13946297033705294348346)) (node (lf 828750302635278484) (lf 8389107771) (lf 123710025195735) (lf 3277077)) (node (lf 55528894308389) (lf 56630687948871) (lf 56631426072614) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 16912449571) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430754) (lf 6375989319) (lf 17248919761)) (node (node (lf 15944596496389) (lf 138552827412566) (lf 15944596496389) (lf 15944596496389)) (lf 32988906012692) (lf 47834259308566) (lf 139105067180221)) (node (lf 2213753419977885646860) (lf 103916332548268) (lf 9371954918371161194702) (lf 3260715)) (node (lf 125906229436549) (lf 8486466154191170060422) (lf 15638257893) (lf 109960827043856))))) (node (node (node (node (node (lf 155655) (lf 15771762704) (lf 155655) (lf 155655)) (lf 1368103) (lf 44535120437257) (lf 15638257865)) (node (node (lf 79791760605864921497911300) (lf 11274838056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315267629) (lf 16040730831) (lf 1153052362330144976)) (node (node (lf 10182836931263069331474) (lf 15772418144) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 103915996995733) (lf 999917328870719638) (lf 1153060609606910172)) (node (lf 14966595739) (lf 516155) (lf 53332555735073) (lf 3244337))) (node (node (node (lf 1409359877) (lf 10201423896) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 1044949476249747592) (lf 1925227)) (node (node (lf 7379454313395251101828) (lf 123157382692916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 12396576851988690042896) (lf 2023603)) (node (node (lf 5838675991) (lf 16644923512) (lf 5838675991) (lf 5838675991)) (lf 4161159190) (lf 14967070875) (lf 17249067257)) (node (lf 2214830105) (lf 680003) (lf 6913040483) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 876572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222821) (lf 1794255) (lf 15906676909)) (node (node (lf 44533509398541) (lf 15435874371) (lf 44533509398541) (lf 44533509398541)) (lf 1450033) (lf 14027399313) (lf 141303956299961)) (node (lf 17593863946260) (lf 12819341499) (lf 16980353243) (lf 3350935)) (node (lf 319523) (lf 125907571875973) (lf 128108474179749) (lf 3162463))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 385059) (lf 14832738501) (lf 140203773452495)) (node (node (lf 12013707411) (lf 13422649416) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 14765670596) (lf 17114816699)) (node (lf 1270064576834265106) (lf 4094074909) (lf 15101321431) (lf 3178789)) (node (lf 88253503491431971867082756) (lf 118211393167559) (lf 128108608413863) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 10200776728) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912548903) (lf 43985364615176) (lf 128108608430249)) (node (node (lf 92919001325703) (lf 123156577386536) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 13893165199) (lf 1153052362061512880)) (node (node (lf 10268876947) (lf 126459138850916) (lf 10268876947) (lf 10268876947)) (lf 101716973625493) (lf 9076798001593970114710) (lf 1153060608667254972)) (node (lf 12819112079) (lf 139650796044462) (lf 53332622835744) (lf 3350935))) (node (node (node (lf 4630683653) (lf 17046896664) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 745549) (lf 1007723)) (node (node (lf 95117487743109) (lf 15772057652) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 114912858284177) (lf 1859795)) (node (node (lf 10268893331) (lf 2081003) (lf 10268893331) (lf 10268893331)) (lf 136901614280873) (lf 1810525) (lf 141304224751841)) (node (lf 6509830173) (lf 1728707) (lf 59930162520133) (lf 3293515))) (node (node (node (lf 4764803079) (lf 2080796) (lf 4764803079) (lf 4764803079)) (lf 128105521160357) (lf 1679437) (lf 139104127590605)) (node (node (lf 7674566190327676371080) (lf 1597547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288702993) (lf 6107619411) (lf 1153058410315186360)) (node (lf 88520954929289) (lf 12819325083) (lf 16980353229) (lf 3326217)) (node (lf 1368227) (lf 8412634141899923931268) (lf 1044961022799544484) (lf 3178861))) (node (node (node (lf 22541666164743) (lf 15302156388) (lf 22541666164743) (lf 22541666164743)) (lf 1417379) (lf 14832738445) (lf 17248936173)) (node (node (lf 12013756563) (lf 17047289928) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14765555860) (lf 68727732019293)) (node (lf 119859250946194) (lf 8389107741) (lf 140202699612375) (lf 3326245)) (node (lf 95119098552453) (lf 118210990497927) (lf 135805189808295) (lf 9663905808)))) (node (node (node (node (lf 1597573) (lf 98966247473176) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 114912455614601) (lf 136904835899593)) (node (node (lf 110510650499205) (lf 15771959336) (lf 110510650499205) (lf 110510650499205)) (lf 12684992677) (lf 8781650092566125265038) (lf 1007667)) (node (node (lf 12147957909) (lf 138553766936676) (lf 12147957909) (lf 12147957909)) (lf 828761849185206420) (lf 8255152219) (lf 9445881521099734106302)) (node (lf 855771900466610318) (lf 34088887386144) (lf 141302345375905) (lf 3260741))) (node (node (node (lf 10000343173) (lf 12080021532) (lf 10000343173) (lf 10000343173)) (lf 26391030824968) (lf 745539) (lf 2056427)) (node (node (lf 112161729912964) (lf 13422362691) (lf 112161729912964) (lf 112161729912964)) (lf 12819243183) (lf 123709085556937) (lf 17114800375)) (node (lf 118207768879239) (lf 136351858458792) (lf 68725987057741) (lf 3162371)) (node (lf 6509830161) (lf 42336097181701) (lf 59380406698020) (lf 3260753))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (lf 6789194545579406164104) (lf 5436448781) (lf 1648378493627318318)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 1794259) (lf 2056315)) (node (lf 101715631349897) (lf 1548349) (lf 53332690001999) (lf 3211535)) (node (lf 29140078370853) (lf 56630687899719) (lf 56631493189671) (lf 3162479))) (node (node (node (lf 40133852209157) (lf 1335403) (lf 40133852209157) (lf 40133852209157)) (lf 1925295) (lf 5436465223) (lf 17248936145)) (node (node (lf 15944596496403) (lf 14362173526) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 52232641372183) (lf 68727664771132)) (node (lf 51131384602653) (lf 95509714816837451367415836) (lf 14967038159) (lf 3162411)) (node (lf 125905424130181) (lf 127008023044231) (lf 9076843046387410583718) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 783718705347707014) (lf 1044949476249747652) (lf 16712016041)) (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 53331750412305) (lf 67076786634802)) (node (node (lf 1677910035) (lf 136354877866086) (lf 1677910035) (lf 1677910035)) (lf 4228276247) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 999903581619536014) (lf 4026925088) (lf 9445746397716005126304) (lf 3211591))) (node (node (node (lf 13221601413) (lf 14362001436) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 13892722831) (lf 15033172035) (lf 13892722831) (lf 13892722831)) (lf 16040452263) (lf 123709085556881) (lf 17114783959)) (node (lf 18143619768341) (lf 4228358203) (lf 12839366271999406604316) (lf 3252619)) (node (lf 15100813457) (lf 13758963909) (lf 130307766132963) (lf 3178845))) (node (node (node (lf 11208351879) (lf 1597603) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 7315496973) (lf 16040911023)) (node (node (lf 5570207763) (lf 117661166649416) (lf 5570207763) (lf 5570207763)) (lf 11879653521) (lf 14698569875) (lf 17114833147)) (node (lf 828746454143238280) (lf 33539064504349) (lf 140202833862875) (lf 3293461)) (node (lf 55528088969221) (lf 56630687883271) (lf 60480052314150) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 16912769148) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 7449731143) (lf 17248919729)) (node (node (lf 29139004497941) (lf 17047404630) (lf 29139004497941) (lf 29139004497941)) (lf 29140413874196) (lf 51682885550102) (lf 141304224653533)) (node (lf 3394345040695296950284) (lf 138551150198964) (lf 1843297) (lf 3309867)) (node (lf 6641602578041397330052) (lf 8486466157489704943750) (lf 136904835916005) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e236ec62f0db9 0xd9c425493787ae 0x24404d80229273 0x1afc2ba85049277) (w 0x24fe1eb840a927b 0x25062ee869b0651 0x3a4a1c3d709fd 0x17ca4a2c06f00ea)) (q (w 0x1c524a3c6a70d62 0xf3a4a4c6a50d56 0x139c27486430086 0x252e26b86e10e0e) (w 0xc9a4a6c07d0295 0x1584226494f8d2e 0x1a7427d49518ad6 0x1c1c35584e892a7))) (q (q (w 0x255e172832692ab 0x14224acc6df0e0d 0x257609a895b8d7e 0x141c28486c107f5) (w 0x4bc099802292bf 0x141c352850c92c3 0x258e2b183e70a0f 0x4644b2c3c509d5)) (q (w 0x25a607f82fc92cf 0x1c844ac496b86ce 0x25be0de816092db 0x13a24b8c5a70bb1) (w 0x18744774973822e 0x1b4436a86b712eb 0x2244321895892ef 0x1ea24bcc89d1136)))) (q (q (q (w 0x1b7c385497b8fce 0xcb4198889892fb 0x26060de815a92ff 0x1b324c1c38d04f9) (w 0x1f9c3bc49858e42 0x26262bc895a930f 0x263645a898b89aa 0x172a4c7c6230da9)) (q (w 0x186c2e549918c86 0x26561f6850a9327 0x139a4cbc5670a11 0xccc4584999877e) (w 0x1c224bfc97f110a 0xfbc286499b8dbe 0x9f2286c6bf0af2 0x7340f681f51226))) (q (q (w 0x267e1f78506933b 0x1a24d0c32f131d 0x1c944be49a3843a 0x269e30e86d4934b) (w 0xc524d4c117106d 0x1d8409649ab8d4e 0x1d861df84ee825b 0xbfa4d6c4c30b45)) (q (w 0x1aec47f49af85ca 0x45c44249b18d6e 0x26d608b88a29367 0x22c24dbc5790a0d) (w 0x190c38749b9822e 0x26f610383249377 0x1eba4dfc1171169 0x9ac21d877f0f96))))) (q (q (q (q (w 0x270e35d86d09383 0x271608882f10629 0x8a4e3c1110045 0x1d1c3c049c987de) (w 0x1354274478184d6 0x273634d85b89397 0x109a4aec57912b9 0x9f24e7c42508c2)) (q (w 0x235401149d1851e 0xfbc28548d590f6 0x275619786ce93a7 0x9724e4c3ad1391) (w 0x1c3a4ebc1cd039e 0x159c28349d98c72 0x2776370852c93b7 0x16624efc62113ad))) (q (q (w 0x1dfc13549e18a9a 0x278e35b86d08eff 0x16824f2c54b1349 0x27a60de89e78ada) (w 0x1a1a4f5c48d0cd5 0x119c22649ed88d2 0x168c24589ef8a3e 0x22f44b049f18b42)) (q (w 0x237a4b0c13510ce 0xca24f9c3f307d2 0x148435a89f585c6 0x13a42758467089a) (w 0x27de08e88e9040e 0xb944fcc36705f9 0x46441e88a313f7 0x27dc07a80e30046)))) (q (q (q (w 0x257e26a81cf12be 0x271a4fbc57911dd 0x27dc4af49c78232 0x19c35c83ad07f2) (w 0xb9417e495f8bd6 0x27fe07f89fa93fb 0xe0421480390631 0xefc277854f08c6)) (q (w 0x135c26c844d0046 0x148435a4a018d66 0x8c22682f11407 0x13ac27483c5077e) (w 0x9b413a89c71402 0x13ba500c32f043e 0x24ec1df842908c6 0x24ee26b84d9089a))) (q (q (w 0x11342a386530d15 0x13a41df83c30822 0x24ee1d6893b09d6 0x24ec08a810f0045) (w 0x2840ad493b875a 0x281e0d1839e940b 0x282624c806b0851 0x1422505c3cd09d5)) (q (w 0x27bc2744a0d89aa 0x1c4437549ef89d6 0x1c4613b82750a4a 0xbea507c727105d) (w 0x149c2be4a1183ba 0x15f60cf81970916 0x1bee35a86fb09d1 0x19c0e783e91275)))))) (q (q (q (q (q (w 0x1dda49dc5ed0bce 0x9ac3ac8a138fca 0xf0c2e74a15820a 0x9ac5098750942f) (w 0x1ba435a4751815a 0x284e25c84288dd3 0x1a5c37b4a19877e 0x1b4c0e78a009437)) (q (w 0x28761c283249403 0x179c35c8a0f0d99 0x10ec4bd87d8941f 0x28861d98408943f) (w 0x1b32511c36f073d 0xd9c1cf4a258e4e 0x28a60db858e944f 0x1c52515c2e50649))) (q (q (w 0x1f8439e4a2d8dbe 0x1ad2517c00f0ef6 0xdec13e4a318dd6 0xc41194a3386f2) (w 0x28de29d8590946b 0x68251cc3690de9 0xb9417d4a3b82de 0x28fe34985b6947b)) (q (w 0x16e2520c64f0b95 0xd3c1c74a4383ba 0x1d121c7c19f0332 0xbc407947458e8e) (w 0x291637086b48e8f 0x1a24241864d0899 0x1a1a523c3ad0d1e 0xe6a14ac68f052a)))) (q (q (q (w 0x179c3664a4986d2 0xa543294a4b8d72 0x6d45244a4d8d0e 0xad411f821e949f) (w 0x294e373827c94a3 0x13fa52ac0810819 0xb941944a57824e 0x296e163839e94b3)) (q (w 0x3fc0a64a5d8d1e 0x298635c86cc94bf 0x1642531c11d0295 0x1cf40074a658932) (w 0x1ec0a54a678e7e 0x29ae26d86e894d3 0x1f7a536c0810815 0x18e43454a6f8f02))) (q (q (w 0x29ce22d86f294e3 0x9f253ac2c70739 0x28bc1354a778436 0x29e62528590945f) (w 0xc923bdc77b04d5 0x1a4c2da4a7b8d36 0x29fe0d1814c94fb 0x24d23d5c7ab0875)) (q (w 0x532540c7270e5a 0xa5c18a4a8380d6 0x2a1e07782f4950b 0x1fd2544c1b50b1d) (w 0x2512545c08100fa 0x173239ec73f0e7a 0x1cdc007473f8ca2 0x49c27e47378e72))))) (q (q (q (q (w 0x251631b8a528e73 0x294e37285730e3d 0x51a546c1230295 0x1b7c38b4a8f81ea) (w 0x29460e78a509523 0x532549c3850655 0x1dc0a64a958202 0x3d429784e8952f)) (q (w 0x2a6e09383289533 0x1ae41d683e91401 0x28062f585e700ce 0x13a423385470899) (w 0xeb41fc84d509d6 0x2a7e0da858a953b 0x292a550c32f0da5 0x1ae45504aa38e5a))) (q (q (w 0x1a741944aa18bce 0x49c1e88aa589fa 0x2aa60938aa4954f 0x2272555c3d1111a) (w 0x119c22685210e3e 0x13544f784e909d6 0x225c2f683ad07e6 0x1ae410f82bb1556)) (q (w 0x19c4e38a0f040e 0x2aae55083ad039e 0xe02556c3cd0b9d 0x2abe13a826d1546) (w 0x52a558c69d09f9 0x1424040811d036a 0xfcc26a89ef12be 0x19c4e38a0f0d72)))) (q (q (q (w 0x280455583ad039e 0x114011495f84ee 0x13bc35984d90632 0x73c03389c709d2) (w 0x2a8c2a88aaf075a 0xfe4223843d0afe 0x9dc50083ad12be 0x2040a5495f80ce)) (q (w 0x2a844af821e93df 0x8ca4afc067039e 0x261c3e44a0183ba 0xe141cd498784d6) (w 0x2aae50d82fc9543 0x2abe07f836905f9 0xda4559c53b1436 0xfcc554883e956b))) (q (q (w 0x2ade507820707a2 0x139a4c4c11d1311 0x2d41e582a308da 0x2514011844d06fe) (w 0x1c7c09c86e50dce 0xcac1c285790a12 0xcd410d823b1312 0x20fc26a86d314a2)) (q (w 0x21244278ab7154e 0x81c0e786b9075a 0x2a8c2f685e700ce 0xda44b48a0f12be) (w 0xca205aca0f05ca 0x2626284823b823a 0xbf205ac0b51501 0xb945574a0f86ea))))))) (q (q (q (q (q (q (w 0x51a55bc84f1547 0x12942c74ab981fe 0x28a62528a289577 0x53255ec3cd09dd) (w 0x2045004abf8102 0x2b0e29d88369583 0x9f4562c38b0e3d 0x1c9c45a4ac7928a)) (q (w 0x1b344af80b51593 0x1be205ac6b90bce 0x254067495f86de 0x2b3604f80d49597) (w 0x1b32567c3330da5 0x2a043664ad18e5a 0x28c2569c5e70d72 0xd4435a4a3185ea))) (q (q (w 0xb441cf435386a6 0x6ec56bc80d15ab 0x47427e4ad986d2 0xf4447f857d15b7) (w 0x140438886b495bb 0x4d40cb819f150e 0x111c1fc419784ea 0x4bc266893b1462)) (q (w 0x73c0cb857d15ba 0x15fc2f58067075a 0x9d4136892f05ee 0x2b620cbc2bb057a) (w 0x87c44e81970346 0x1ae40e7833314a2 0x2b4c37680b500ce 0x65e2f386b90da6)))) (q (q (q (w 0x156c21d897b0f91 0x14063738ac4857b 0x13e22bec0a502c5 0x1c9c0cb45eb8d2a) (w 0x1c4619886d2832f 0x2d449dc3311591 0xb7c56640b5832e 0x1ae405a86d2832f)) (q (w 0x9c41c140b58bce 0x2d4366437f86fe 0x166a05ac5e70d72 0x20411a43838ace) (w 0x25ee2e689188bcf 0xbf4518c0ff109d 0x13ba543c93506d2 0x1ccc4864ac58766))) (q (q (w 0x2102566ca4b016a 0x69c4204ad381fe 0x2b7626a84ea95b3 0x292e52587271599) (w 0x2b361b781a7073d 0x2b7e17f869b0b6d 0x2b8634784650d11 0x1762571c1a301ad)) (q (w 0x352572c4fd0d32 0x1ccc3674ae7817a 0x9f2574c6b90c0a 0x158c2824aeb8cd2) (w 0x2bbe26e850a95db 0x1a42578c4d50a15 0x1ff22f2c68d0bca 0x1c62579c08100f6))))) (q (q (q (q (w 0xecc2e84af58ada 0x2be62d385da95ef 0x1ed43c9c7e70f25 0x2bf630b86d295f7) (w 0x271a57fc6990bb9 0x11410049c7875a 0x2c0e30586d29603 0x582582c20f0bbd)) (q (w 0xe418b4b0780b6 0xc5a584c11302c6 0x12dc2d14b0b822e 0x2c3e30e88e8961b) (w 0x2542588c6390e11 0x16824a8c8a1115e 0x159c2d04b138962 0x12c42b185a0962b))) (q (q (w 0x2c661e885fa962f 0x2c6e0b0803702b9 0x2c7635c85ff0da5 0x13f258fc1170629) (w 0x152c3874b2195fe 0xdc01c831a9647 0x2dc06980a6964b 0x2c9e3218708814f)) (q (w 0x17da4e8c2b713a1 0x45c2754b2980ba 0x2cb635883129657 0x2caa597c6b1062d) (w 0x11c405b4b3189aa 0x1d163a2800e88e3 0x141a599c6bd0be5 0x1b042fb4b358aba)))) (q (q (q (w 0x103a59bc5a90bfa 0xf406b4b3980fe 0x2cf61eb85de9677 0xc5a59fc2750701) (w 0x15944ad4a85950a 0x2d0e2ca81629683 0xf5c5a2c5a70bb9 0x2d2605f8496968f)) (q (w 0x2d2e2618607084d 0x17c25a6c54b09d1 0xfc45a54b4f8b52 0x1c6433189449697) (w 0xdbc4224b518e3a 0xdbc41e4b539242 0xe1438c4b5591da 0x2d5e34b86d7064e))) (q (q (w 0x192c3218b01062d 0x25cc27789550d66 0x2d42580c1170a96 0x1af432d85011306) (w 0x1c1c35485d096b3 0x9f41c5871896b7 0x1a8438e4b5d928a 0xa64100471b8e36)) (q (w 0x88238ec1cd007a 0x74417a4221839e 0x1bae31b86ea85eb 0xffa335c6330cd5) (w 0xeb41fd43ff875a 0x16ae1d885aa87f7 0xf3a1fcc3ad07f1 0x73c10f43cf8756)))))) (q (q (q (q (q (w 0x8960e78224843f 0xff2111c1cf0445 0x18c432943fd875a 0x8060e682008ca7) (w 0x80a0ffc1cd03fd 0x7341024203839a 0x27ae31989ea840b 0x1b4a5afc6bb0d99)) (q (w 0x7344e84b618d76 0x2d8e39989a693a3 0x18fa320c6290c81 0x71c10b463f8c52) (w 0x134e1d384d2842f 0xf821dec3a30779 0xe941f243e1874a 0xf8e1d283e287cb))) (q (q (w 0x19620f3c1c503cd 0xe8c1dd46598c56 0x195e31586568777 0x7aa0f4c1c503d1) (w 0x4ec28641eb838a 0x2c0e35c8b028a1b 0x291a4f8c3ab13e1 0x112c4a54a4784e6)) (q (w 0x1d0e3a1800e9297 0x3a39dc73b001d 0x1ddc135400f8e82 0x1dde3bc826a8e83) (w 0x10ea135c77d04d5 0x1ea421d47798f4e 0x1e9e3d6843a8efb 0x10ea3d4c7af0875)))) (q (q (q (w 0x1ef4269443b8f62 0x1eb63f486dc89a7 0x1b723d7c7eb0db9 0x1f943ce46dd8fc6) (w 0x1ec63f287c68f3b 0x1d023dec7e50fad 0x1f943bc47418fca 0x134e3f284d28ef3)) (q (w 0x1da236ec7e50db9 0x1f9c3e847698fce 0x1cee3f3873a8f8f 0x1df23bbc7e70eed) (w 0x1f843a6477d8fce 0x1d6e3f0875a8e9b 0x1dca3b5c7e10ed5 0x1f843ca47738fc2))) (q (q (w 0x1e863f087a08f2b 0x1eda3cbc7dd0f2d 0x1f7400747b78fba 0x9ae3ee826a801f) (w 0x1d4a3d3c7dd0f4d 0x1f2c3af47538f96 0x1e663e587988ebf 0x1ee23d1c7cb0f45)) (q (w 0x1f2c3e247b98f96 0x1d0e3e587428f8b 0x1dba3d4c7cb0f51 0x1e3c3a7476f8f1e) (w 0x1d563c787548e9f 0x8a3c7c8d10045 0xebc0114445888a 0xeae1d58022875f))))) (q (q (q (q (w 0x8a3e5c85b0045 0xe8401147d1919e 0xeb61d680228743 0x8a1d8c3b10045) (w 0x112c011443f887e 0x1f5e44480228897 0x8a3eec8c50045 0x236401147e19172)) (q (w 0x1f9646e80228fc7 0x8a3f3c8bd0045 0x206c01147e99192 0x206e46080228fd7) (w 0x8a42dc8a10045 0x20ec01147fb8ff6 0x86010844c8047 0x113241dc85f0899))) (q (q (w 0x742264017802e 0x113643c883a803b 0x16aa3c7c8790f1d 0x70c3e545ab83a6) (w 0x1f4643b87d08f97 0xec21d0c85d0741 0x214c3eb43b183a6 0x1f7643787dc8faf)) (q (w 0x1f8a3f0c8630fc1 0x220c3f247e390fe 0x1f9e43387e68fcb 0x1faa3f4c8730fd1) (w 0x21ac40d47eb9026 0x20ee42b885a9037 0x8a3fdc7f30ff5 0x11044a540239066)))) (q (q (q (w 0x217e0ee8ade90b7 0x222600e8017075d 0x228626c89490cc2 0x1abc37c86390ba1) (w 0x22e627784eb0a5e 0xbea45ec1dd0b79 0x2222460c1dd139a 0x18c432488a10ad2)) (q (w 0x13a44aa84d909ae 0xda442648898a96 0xb9c51748c586ce 0xbf40ed88c985d2) (w 0xf0c21448cf8602 0x802468c4c30c26 0x236618b8a850072 0x5c00e802111a9))) (q (q (w 0xf1c21448dd924e 0xe02493c6130986 0xc5c2e682ef0c8e 0x18540fa8b2f0636) (w 0x191425e86869297 0x157c2b4801c95bf 0x2d9614f870a965f 0x1b9c54283810629)) (q (w 0xbc418b4b678d5a 0x109a5b5c1f516d3 0x27025b6c4c30c42 0x16e4314828708b6) (w 0xf5c4554b6f8b6e 0xf645334b719146 0x2dce27d84ff09a2 0x20da5bac1f3062d)))))))) (q (q (q (q (q (q (q (w 0x16625bbc36906de 0x2dee2b48b798962 0x13bc4b984d90755 0x2dfe1d985b496fb) (w 0xc4a5c0c3b309d9 0x1a4c3794b838082 0x8445174b858b6e 0x1b7c38c4b878416)) (q (w 0x10414d82009713 0x1c2c3568313062a 0x1ac06b4b8b8e1e 0x2e3e08f8a66971b) (w 0x2be25c8c0fd0299 0xc8c11a4b93841e 0xbac5174b958296 0x2e5e119832503be))) (q (q (w 0x2e660e381c50461 0xc9a5cdc13901e5 0x2e7e08f8b9d85da 0x1afc5d0c5791711) (w 0x2e9635f8b889747 0xc9a5d3c56f11b9 0x75418c4ba98d3a 0x2eb6371870a9757)) (q (w 0x2ebe1bb826b0f15 0x2da5d8c00f0eb9 0x77c1dd4bb388d6 0xf3a5dac5b50b6e) (w 0x3dc0a34bb7808a 0x1cf43bd4bb9823e 0xe741c38389172a 0x2ee45cc839f06d6)))) (q (q (q (w 0x2ebe1468bae8e7b 0xe825dcc20f0bb9 0x1c2a5ddc1110232 0xf9c49e4bbd88da) (w 0x2f062a78998977f 0x1d0a5e1c11909d1 0x8341944bc581ee 0x5c00e87e4978f)) (q (w 0x16dc48c4bc9925e 0x72c2db886c9797 0x48c5c74bcd838a 0x71c0e48988971f) (w 0x4ec4cf498989aa 0x18bc37a8928979f 0x3d42744bd18c52 0x2f5631786f297a7))) (q (q (w 0x2f5e37b86d90579 0x274a5ecc1a91085 0x1d41dd49d38276 0xe725edc2370b7a) (w 0xbac34f4bdd8562 0x2f862bb850697bf 0xd8c5f1c6db0ded 0x2f961b786f686c7)) (q (w 0x20fa5f3c6bf0e3d 0x147c2a84be98a76 0x4e409d88d497d7 0x2fbe07a814c97db) (w 0x8ca5f8c33b0635 0x2fce037814b00a2 0x2fd63bc87cf0c81 0x2fd25fbc0750465))))) (q (q (q (q (w 0xf442064bf58c52 0x2fee0ea823297f3 0x1eca5fec7410f05 0x30062538bff8ef2) (w 0x1e4c3be83a91769 0xc92601c4a70f6a 0x16d42de869b0452 0x1b041f68504980b)) (q (w 0x30261438640980f 0xbc1dd87450f35 0x18b45da4c0b8746 0x1e4c3e38c091806) (w 0x28b2601c4a70f6a 0x8b41944c0d8e46 0xbc0a64c0f8296 0x77c03a85bd1823))) (q (q (w 0x303c08f81230e76 0x30245e68bb50d36 0x1ed421b87930f8e 0x156a5dac4a71806) (w 0x47c091873b0f92 0x2f3434d81df181e 0x114422a85b50b7a 0x11e45da842d085e)) (q (w 0x1afc5064c038802 0x16441688c029827 0x29b2601c1b50b16 0x16da60ac3a50746) (w 0x1c8c5d24c178c5a 0x1c641c28c049833 0x1b7c35f845108aa 0x30164778bb50e46)))) (q (q (q (w 0x16bc39b81c90d3d 0x2e4c1f28a6d0772 0x1e743de82c90cb2 0x2fd43e785190a36) (w 0x305423c82870c82 0x52c091814d01b6 0xee439d45af8102 0x156c31687c90b6a)) (q (w 0xd6c08547bd857a 0x3c3a1875d0efe 0x16f419183b90736 0x1dfa60dc0db0466) (w 0x2e5c3a18c1d870e 0x10e460d822903be 0x2f3416482cd0f7a 0x52c06d81230b5e))) (q (q (w 0x2042508c15029a 0xbdc60182d1180a 0x16442c584790aa6 0x1a6c2ee4439836a) (w 0x52c6078921045a 0x141408e83d107da 0xd122d7c4d5141a 0x42c1c382eb06b6)) (q (w 0x3c3a1875d0efe 0x147428d8a6d0772 0x48c28782bd07a2 0x5340a580db023a) (w 0x16bc47680810942 0x24d435f82c9059a 0x24a443e88d709aa 0x162c2a984790872)))))) (q (q (q (q (q (w 0x10e617b81b50b22 0x16be15482a70655 0xc923dec1df0465 0x18a45ea4b978552) (w 0x71c0e2823297ab 0x301614186f89807 0xd745f14c1b8c7a 0x3086303868a983f)) (q (w 0xee45368b9307c9 0x1bca611c10b0002 0x309631d845114fa 0x1b6437b836f1845) (w 0x5340a589c101b6 0x129c32c8081182a 0x1d7c3d187b90fbe 0x11e45ea877f0f02))) (q (q (w 0x308e60f8591184a 0xeec57dcafb094d 0x72c60185b90102 0xb246118003038a) (w 0x309423c8c1b05ee 0x1a7a613c1b50b22 0x2ec408545b18b62 0x10e41688c269763)) (q (w 0x309e0ea8bf08873 0x177221cc439153d 0xa9c57c4c2980a6 0x169c2db4c2b8556) (w 0x30be24085d8985b 0x2041dd4c3188fa 0x1d145d8879b029a 0x304603a8c109867)))) (q (q (q (w 0x5340a580db0e89 0x30a261ac22f03be 0x299c3c34c2980a2 0x30e622883ba986f) (w 0x16d261dc65b0d1d 0x30d45fb4c3d8b4e 0x2fde3e787d50e6e 0x10be219842f094d)) (q (w 0x16dc131845d17e9 0x11742de4b6f96de 0x3dc2a04bf588b2 0x1e9c53387c3186b) (w 0x1ab43854c3f8f56 0x144c15e4c418632 0x311622e85b49887 0x1502623c65b0e35))) (q (q (w 0xeec07b87950f82 0x302c2dc47c19816 0x51c34d82ed0102 0x2fd45f98c0f0296) (w 0x312e1f685f09893 0x1c7a626c5a71851 0x13542764c4f8af2 0x314e53683b318a3)) (q (w 0x144c621862d16dd 0x30242de4b6f97ea 0x1ed43c987c70776 0x2fd45b7858f094e) (w 0x1f1e0a580750102 0x1f4c5fb87c51869 0x10cc3e085bd1812 0x20403a822d0f8e))))) (q (q (q (q (w 0x2fd45f9814b028e 0x2dbe26384228f8f 0x2fde1c283570735 0x24b435f87231741) (w 0xe141c3877b1252 0x299c18d83570736 0x53408f812301ea 0x75411781df0296)) (q (w 0x30ca5d0c2cd0592 0x1dfc1c3839b06b6 0x30242de85b70c5a 0xb243a287430faa) (w 0x2ed261acbf5059a 0x144c1f2858f14da 0x1e743e285410866 0x3f460487cf0fa6))) (q (q (w 0x8cc0a685bd041e 0x47c61a80751822 0x2e845f98bf50f8e 0x89c17b813d0676) (w 0xb2416881b50872 0x1b7c31c87068867 0x22045e6879d8e46 0x1e742da47c790fa)) (q (w 0xe8c1d488d711b6 0x10e429787c70866 0x1e763148c168867 0x1f1e31e82830de9) (w 0x1bd22d8c6ef0b61 0x129c2c746ef94fa 0xd042d84a7d8ab6 0x1d041ae839b0dde)))) (q (q (q (w 0x14dc1dd8a7d086a 0x1ec429d88310a62 0x134c3cb87b718a6 0x2ec43ac875d00a6) (w 0x53407a80db0216 0x6d416882c90296 0xbdc140822f03be 0x14ec41c88310a62)) (q (w 0x36c5d843418a5e 0x134e02283aa886b 0x16c60a380f51395 0x8b434d83870649) (w 0x1d0c0a685b90efe 0xb243ce84351866 0xe6a3cbc11f059a 0x8cc2de83230de2))) (q (q (w 0x31243cb80751822 0x14dc17b81b517e6 0xd0429d88391062 0x103a1a0c4390866) (w 0x28fc3e34433894a 0x4443ee44398c7a 0x142c4b384e907de 0x2f4c0a3479789aa)) (q (w 0x2e8632582008f8f 0x4743cb86bf1231 0x30741cd4bb58b62 0x53407e81790e86) (w 0x210c5da88e30102 0xb342d8811f0246 0x230c43689110592 0x1bc5464bb58a5e))))))) (q (q (q (q (q (q (w 0xd045ec8bb497e7 0x2f660168232976b 0x243c0a68c11841e 0x28343a186c100ea) (w 0x230c436811d023e 0x1d43a14c1797e6 0x305c607814b05da 0x230c43689110efe)) (q (w 0xd6c4214c0f97e6 0x6d460783870736 0x162c2a982cd0592 0x743ee4c0f836a) (w 0x303a60bc0170042 0x1bca1a0c341176a 0xa1c6024bb58c7e 0x303e32d871e980b))) (q (q (w 0x30760ef8075046d 0x16d426a83b309cd 0x163a619c6290c5a 0x163a61ac513085e) (w 0x150421584530ab6 0x1ec43db87c5186a 0xddc3c4878b0f1a 0x47c11583288f1b)) (q (w 0x1e443a18bdb05da 0x30745cc87410efe 0xdb441c88470102 0x1f1629b853b0de2) (w 0x51c3da8c350f81 0x2fd45ed83230f26 0x76414682310b7a 0x1e4e5f98c1d1732)))) (q (q (q (w 0x1ecc3e6843114f9 0x1e04299873d0a72 0x30cc3c9878d0e82 0xe24040807b0f8a) (w 0x14bc17b8bf3172a 0xe7c1ce833f1732 0x4643f1478d8682 0x8dc07a8c268f27)) (q (w 0x6d43c647c1829a 0x134e0e684d28f1b 0x4743e2c5530a0d 0x29f60a3858b0f9b) (w 0x2045cacb950739 0x89c09e87c097b7 0x1f161e887c48f83 0x4740a380f517e1))) (q (q (w 0x8c40ea884f1826 0xd5c1b68777055a 0x4f41cf839d183e 0x162c2a98b99044e) (w 0x129c3da834117aa 0x16442c58479184a 0x1ec1a08a230f1a 0x1ed61a08b950102)) (q (w 0x2bee61c845115f5 0x1e742de82ad175d 0x2e5619f8b990462 0x1ec43db842f0ab5) (w 0x7641bb87890f16 0xdde19f8479172a 0x1e742dc83a90e79 0x129c3aa87ba885f))))) (q (q (q (q (w 0x129a22bc457015a 0x1d8c3db800f085a 0x5fc070851d02ce 0x2fc407a814708ae) (w 0xddc1b5842f03aa 0x1f04037807b15f6 0xe7c1ce8357067e 0x2e6411382f7027a)) (q (w 0x16442c58479183a 0x2f6c3da878d0682 0x18b42da40e18682 0x119c2a841678c52) (w 0x28b2217c4eb06ef 0x196c2fd44578cc2 0x1cf6325899a8a3b 0x6d4070475586f6))) (q (q (w 0x1d8e1d584ea81c3 0x12d432e83f3092d 0x1e5a3c4c577017e 0x25f22d8c5b1023a) (w 0x1afc2d8478b8e46 0x841d645b1836a 0x6d451188428f1b 0x1e5c60c89168f2f)) (q (w 0x16c4297858b0aa6 0xd5c3e0808111c6 0x6d41ce8385073e 0x38448c80e10682) (w 0x1ea43e9863e81c3 0x16c622a89c08683 0x1e7c10387bd0e75 0x175432d83e50bf6)))) (q (q (q (w 0x1b6437b43e587a2 0xe7c60485330f2f 0x1d141ab87d50876 0x7540ef8bf1086a) (w 0x23d42d385b50b72 0x14c23b84a107ca 0x1a94357840b081e 0xbdc27784e90766)) (q (w 0x23dc45d8865044e 0x53447f80db01ea 0x4f446f80810296 0x13b21f2c0e111e6) (w 0xe1454847b196fe 0x28cc1ab86630736 0x2fa447e878b0e46 0x2f723dac86711f2))) (q (q (w 0x1e843ed86590592 0x2e4c5a2847f07c2 0x1af447a8bf3041e 0x28b43318a3287c3) (w 0x308a3dbc78b0e46 0x162c16882c9059a 0x1eec511883e8f77 0x154c3db88fd0f77)) (q (w 0xbdc1f087b50b16 0x1004432886711f2 0xb24166877e8f6b 0x23cc3da88fe8f6f) (w 0x1eea1f2c3e501c2 0x2d223dac86505ee 0x102c00b83d10cc2 0x3d427583b3079e)))))) (q (q (q (q (q (w 0x23e446f8081029a 0x23d23ddc4990aa6 0x28b432a865b1726 0x1eec3ff47bd8e46) (w 0x1ef41f08401094a 0x153c2a387231142 0x219c47c87b511fa 0x14bc2c585530b22)) (q (w 0xf8607088f307ca 0x23fa1f2c7230ea9 0x1f9a1f0c0e107c2 0x23e40108017003a) (w 0xf840d4883e8f6b 0x36c08540e181c2 0x1eee31d86f887c3 0xe723dec081081d))) (q (q (w 0xe1c1cd47c18712 0x1aa438f48a186ba 0x12e41df842092fb 0x142c2b7805911ba) (w 0x135435f8bbf0a0a 0x13542874a2387de 0x2dfe35584e695f7 0x16e25cac3b90815)) (q (w 0x153c46e4baf8b4e 0x2f76107823297b7 0x169c5c9847f0bb9 0x13546034be9841e) (w 0x35c0c480d0980f 0x181c1f684268313 0x12b425c88dc983b 0x13ac23383ce9847)))) (q (q (q (w 0x4c0888c2789d2 0x30d622385509867 0x18145af872711dd 0x15fc3768c3507f6) (w 0x312637187089887 0xb6433d827d1466 0x2fc25a80d105ba 0x23b43968a9d16be)) (q (w 0x13ac233803f1886 0x30cc3f0811909d2 0x1354284850500ca 0x19ee47488630d76) (w 0x2d7254ec4790b15 0x1d545d28a2d0586 0x1ac33d80e08eab 0x2044fb808115e6))) (q (q (w 0x28cc32587088cf7 0x298c28449f784fa 0x38433d86bb09aa 0x2e96297858a95e7) (w 0x162a621c01d09a5 0x5c1e74c538a76 0x13a4275846718ab 0x1c5435485f298af)) (q (w 0x316630287270cb6 0x316e38a86a90be1 0x181462c865b016a 0x195457c4c598e4e) (w 0xe345a84c5d8e2a 0x2f9629d8be498bf 0x163a630c2c90f81 0x845e44c638936))))) (q (q (q (q (w 0x2fbc62b4bc9925e 0x15e449785710aee 0x1c9c5af4c6589aa 0x2bcc33d8c6498cf) (w 0x2bce2bc88da8cf7 0x1c7a632c7211335 0x128c2c84c69891a 0x18dc38a892e98d7)) (q (w 0x7440e6831298db 0x31b63198c6c98df 0x31c608e83d10a1d 0x4ec639c1190045) (w 0x19ee0da867a98eb 0x1e361f383ef0f19 0x259a63bc36f0735 0xdb41cf4c7989aa))) (q (q (w 0xf9c2bb850498f7 0x149c1df878c98fb 0x3cc2758a0d0a16 0x135417881110272) (w 0x4446394c7f98f2 0x142c09c87e498e7 0x110c2a84c818d76 0x31fc4e58a0d0a4e)) (q (w 0xbc4088813901e6 0x31e42bf87e5003e 0x320e35d84d513a6 0xeb40e88a450899) (w 0x18d437d4a458762 0x7c178811118fe 0x32046418bc1148a 0x135463c8c7d13a6)))) (q (q (q (w 0xafc10f4a458d76 0x109a63ec5f70be2 0x16aa63fc08d098e 0xec20f45ab8c6a) (w 0x1c9c5224c81884e 0x320e08884ea948b 0x291633d8a4501c1 0x1b325c1cb830629)) (q (w 0x321e35d8c858c3a 0x321a644cbbd18c9 0x19ee33d80e1148a 0x1baa522c3571621) (w 0x13741d74b118a42 0x322e09d87e4990f 0x1c5a646c28f0199 0xb644a2827d0716))) (q (q (w 0x12945444c8f85ba 0x2b8464787ff1923 0x154c2bd85730f6a 0x219c47c8c590cb6) (w 0x2932570c7270d6e 0x128415e4c598cc2 0x1b642c585910936 0x6d41b7853b0dee)) (q (w 0x23dc45d88fd107e 0x3172647c67b11be 0x153c4ac4c5d8dbe 0x15cc3da8c938c92) (w 0x83c6478c5d0af6 0x237c3938ae111ea 0x19ec07086b711e6 0x198c1c6871695c3))))))))) (q (q (q (q (q (q (q (q (w 0x32561d98bae98bb 0xe2c632866d0e2d 0x1b7c62e89f71466 0x1adc43388f9191e) (w 0x38433d8ae10e4e 0x2b8639686d08cdb 0x19b633d866d11fd 0x2892647c0bb0199)) (q (w 0x23fc0708a258d6e 0x19b4070861d0cf6 0x19b6272831881c3 0x261233dc3d1084d) (w 0x2e8418949858d6e 0x1a8435387091706 0x2e8603e84329707 0x325e204847d0b1d))) (q (q (w 0x10ec1dc876f03cd 0x1a4c36c82890b6a 0x32663798b850df2 0xb4a64bc49b192d) (w 0x1bc41cf839b0552 0xf840a54c9b8c7a 0xf861dc8407029a 0x31ea203c4790579)) (q (w 0x2d4c5eb4c1b9836 0x2ec51d4c9d918e 0x31cc08887ef0276 0x1ad418c86e70e26) (w 0x1a7c1ab836f05c6 0x144436c851917ae 0x11e426a86bf057a 0x2f542c585530b22)))) (q (q (q (w 0x84c53786588e27 0xe24615839c993f 0x30be1ea8c2e9943 0x328e1da863b0b69) (w 0x3296016876b03cd 0xb5c40387f3158d 0x1fce34582db05be 0x140416d82d704f9)) (q (w 0xb7c5384ac78d16 0x1bcc31c8ac694e3 0x154c47488630db2 0x326c1f085b4958f) (w 0x1df43d587850eb6 0x129429885370a76 0xdb403b81e6994f 0xf4437785bd0816))) (q (q (w 0x1dac2f88c9b07c2 0x1eac2d287850eb6 0x14dc29d8ca70efa 0x16d264dc4a50a62) (w 0xe8c1d487f914e2 0x129424c865b1936 0x326e23483ce94e3 0x2114654c5a7185d)) (q (w 0x32b623e84089957 0x163a657c3d50811 0x19642ec4c319862 0x14143c083d10fbe) (w 0x169c65084d51312 0x306c2a98c1f17aa 0x32765ea8c9c9313 0x3272658c7990fa5))))) (q (q (q (q (w 0xaf264ec90f184a 0x1bdc37c86d90c76 0x2f5448788c716a6 0x2a7654e859096a7) (w 0xc925fecbfd05a5 0xca2659c3890426 0x1d0c5c78cb5842a 0x176265bc77f0ef6)) (q (w 0x30c423dc47b08ee 0x1b6431d84069863 0x162c37b86f90b22 0x224441a836f0a76) (w 0x32e60708895110e 0x32ee1d183a90b69 0x12943f986391932 0x1fce6128bd50932))) (q (q (w 0x1fcc45b8ac7080d 0x2f5424c86090cb6 0x261a203c553184a 0x10dc463855b1942) (w 0x1f6432c47f390b2 0x29c63048a70958f 0xe941d18409116d 0x35401a80d29933)) (q (w 0x32fe167839e997b 0x7543af83e10b71 0x129441887130efe 0x32845eb8b5506de) (w 0x16ac64e87f30b4e 0xbdc60d8407184a 0x162c23c86bf01c2 0xf8660f8bd50b22)))) (q (q (q (w 0x16c2203c6390df1 0x164460282a90db2 0xe6c60f86f70df2 0x210c1b78a9d073e) (w 0xf84488886d1186 0x29c42d3884487c3 0x20e4423849b194e 0xfdc65545b18a76)) (q (w 0x44463a8c730a1e 0xaf464b83b309da 0x13542d8858f0aa6 0x20f442388391086) (w 0x14bc29d85370a62 0x1afc07082f707c2 0xf862bf87351972 0x154c603898916a5))) (q (q (w 0x16c635f8a9d0b16 0x74389c56f0a09 0x13a41df8c7307de 0x212426a8bbf09ce) (w 0x1fce35f852f0a76 0x14141f781390fb9 0x1afc26a8c79141a 0x16c43f9858b0aa6)) (q (w 0x15fc39a83e10fe6 0x16c614581e687c3 0x17c21f0c1b507c1 0x1bda3f9c65b0c0e) (w 0x292c2f9486d8d2a 0x292e35b85f11313 0x178e2f1848d07f5 0x314a538c3c30401)))))) (q (q (q (q (q (w 0xd405b4a9d8352 0x35a01ac0d301aa 0x4540b14b53816e 0x12ac2d04bd78136) (w 0xb040614c1b8ad6 0x1584061c19b0332 0x1ca44f142c1888e 0x3276087815c98eb)) (q (w 0x13ba653c48b07fd 0x1cc43834cab8b2a 0x33062a984f89973 0x1c1a661c54b09dd) (w 0x1acc5954cc58c86 0x3326584803b198f 0x2ca24cbc135132d 0x1c9c36a4b2980b6))) (q (q (w 0x333604883ae9997 0x142c284848b07f5 0x33460998160999f 0x2f3a669c0890376) (w 0x171c1004cd58aa6 0x1640b14cd7808a 0xf145384cd982ba 0x336e542820094e3)) (q (w 0x135c2764cdd862e 0x2bfe57f893699bf 0x338632381fb0b99 0x17ca671c6050d9d) (w 0x173205ac5f1016a 0x18443674ce58b52 0xad40664ce78e4e 0x13ba066c21f017a)))) (q (q (q (w 0x4443eb4ce994e2 0x4943a24ceb8232 0x1eac21d8b730242 0x33be26a84e699db) (w 0x335a678c6b71711 0xf0c2734cf3950a 0x33de674831699eb 0x162a67cc4c30d21)) (q (w 0xe7a67dc5310aaa 0x168267ec36d180a 0x7241924cff8986 0xe9439c4d01838e) (w 0x10c2744d03874e 0x6a42c84d0589ce 0xc5417884d29a0f 0x6d40a34d098636))) (q (q (w 0x343668188ba9a17 0x221a687c0e50741 0x181430f88c71772 0x1a7a688c3a9074a) (w 0x344e1d483a705ca 0x206268ac1af0b15 0x198c38d4d178e72 0x343e08a8d0e9a33)) (q (w 0x17644634d1b89d2 0x10c08d4d1d8cb6 0x14a427484e701ca 0x13a45dd8d0f0a46) (w 0x20e268fc5230a52 0x348617282fd06ce 0xe1c140826b0f59 0xe6c17d839f0712))))) (q (q (q (q (w 0x232c42c8367035e 0x236a691c2e5086e 0x349e3838d258e46 0x18e432185b51185) (w 0x20e2694c3a90746 0x32ec4614d2b835e 0x34be69487069a5b 0x34c6291852b0e62)) (q (w 0x261a699c4c90b3d 0x33f41cd855b0712 0x14ec1b7858b183e 0x21642188d031072) (w 0x34d669584371196 0x1d4269bc1350a11 0x60467e839f018e 0x14ec0d7836f0b22))) (q (q (w 0x10b400288cb10b2 0x1d4635e8c0e818f 0xe9432c85e1118e 0x303e46d83a90862) (w 0xe240b280c71071 0x1a942744d39870e 0x2b6a69dc6df0e3e 0x5f256dc3a7074a)) (q (w 0x9ac08480ab06d6 0x348c36e87ad0eb2 0xe9427e831f0d3e 0x144658859074e) (w 0x2ae21b83a9001a 0x5f61c3838902ca 0x2ae1c383890155 0x21641678a6f181d)))) (q (q (q (w 0xfa42f846dd9196 0x303e35e866714df 0x34e441c813d02f9 0x842a784e882fb) (w 0x56a69ec8cd01e2 0x34f41d08d3f812a 0x1fe40dd819f017e 0x235c56d838502fa)) (q (w 0x20e40d78d0f1a72 0x5f61d383a51982 0x18e465d8abd1185 0x13a438684d9075e) (w 0x230a55ec6df10ba 0x4240bf4cbb8b72 0xb443a9875f015a 0x1446588590f6e))) (q (q (w 0x5ba056c42d001a 0xcb418a82ef05e2 0xd6c44f80ad110e 0x2af4297883906ce) (w 0xe6c1ce83570506 0x2b6687813d02ca 0x5fe35e865b0e29 0x34ac0be80ad11b5)) (q (w 0xa9c50a40ad9a3e 0x1b6c0d78583180a 0x1a7c1cd839905fa 0xe9c17283691456) (w 0x3400288cb10b2 0xdbc41c400d8752 0x235c695839b0ea7 0x2b668f817d015a))))))) (q (q (q (q (q (q (w 0x25720bec4d51a35 0x285646d895d89aa 0x2b645f80ad1176 0x13f255ec6c11895) (w 0x56a602c3a7074a 0x312e68784ef0076 0xe8c1d2806b0815 0x301408e8c4a9983)) (q (w 0x2b40be88bb037a 0x29420588b69897 0x56c0ae833700d6 0x312c1d080e516fa) (w 0x21741d28c05023a 0x5f445d86c50746 0x1c6a0bec0ad037a 0x346e3308c4b8ad2))) (q (q (w 0x34e601080170741 0x23342318d3d8962 0x27a639589e89a83 0x2b40be8d4111b6) (w 0xe9420540ad9a3e 0x1b04285417d8746 0xea41d18a429a83 0x351614d81fe9a87)) (q (w 0x57a6a3c3c31171 0x199c2fd4d49814a 0x265636089949a97 0x35361d483a51771) (w 0x16e269ec4bd1a79 0x13aa6a7c3a90746 0x29c42754d518786 0x353e6a788c29aa7)))) (q (q (q (w 0x10926aac56d0e35 0x15ec38d4d5787da 0x153c3854d598cc2 0x1b5c34f4d5b8696) (w 0x25a617289689abb 0x353e0ea81f51a9d 0x22ec46d8af312b5 0x3c405688191a06)) (q (w 0x25ac41c4d5f81d6 0xcea6b0c89f05ca 0x2eec18a831903e6 0x358c4ff889e9ac7) (w 0x347c0b783510696 0x357c1d088190d8a 0x5a056c839015a 0xd2c5ae8c890af6))) (q (q (w 0x21740b7827104ea 0x1b7c39086b7119a 0xe6a1a8c8db0742 0x1b7c62e4d5f86ce) (w 0x234c68f83509acb 0x122c2854351815a 0x1aec2844d678a12 0x35ae2a588be9ad3)) (q (w 0x35b62368c6511b5 0x35b4386846909d9 0x28160dd8a049adb 0x16aa6b7c61d1449) (w 0x1b3438a85bf0cce 0x1adc3908c650d6a 0x34ac2c5855311b6 0x35ac29780ef01e2))))) (q (q (q (q (w 0x8407280f109d2 0x233407280f11ada 0x319636f88da8b7f 0x15dc010854f1395) (w 0x31942df4d2b8a12 0x6ec04f81588b7f 0x33c63908cf098cb 0x5740c3818511b6)) (q (w 0x29826b5c0eb01ca 0x182c2d54a618c16 0x153c27585c1079e 0x1b7c35a87070d9a) (w 0xa7c46d86b70e42 0x4c6b5833106fa 0xd2c07780f101ca 0x22ec35d8d2a81df))) (q (q (w 0x3be07785be8b83 0x3bc40c8d030b81 0xd4407280f101d6 0x2b44698d1f119a) (w 0xd4623384ea81df 0x16fe26a842f1395 0x13a21a8c35109d1 0x16fc686442f885e)) (q (w 0x20e4551889f1776 0x197c34545bf91ae 0x22dc53c87f88b83 0x56a695c09b012a) (w 0x1c9c38c8195030e 0xd3c0d788db1a56 0x1aac07883af02de 0x2064687842f0d4a)))) (q (q (q (w 0x217441c853b0b7e 0x1fe2078c8bf11ae 0x61e04a8d2b036e 0xb4a0cac36905f5) (w 0x353444345bf8f0a 0x347c0784d0f918e 0x3be07780ad11a6 0x1762078c2d10739)) (q (w 0x34f268fc8c70caa 0x13544cb4d2b919a 0x1ae430286cc932f 0x35ae1f688ba9a7b) (w 0x13ba6b6c5671175 0x1adc3664d718a92 0x34443664d738e52 0x3bc46d87290d6e))) (q (q (w 0x1682056c0ad11a6 0x135428240ef837e 0x141403285089aeb 0x35e61fa85069aef) (w 0x35f600e8d7b8276 0x13546bb454d8a9a 0xb7c12d4d7f8d76 0x1aec5684d8180d6)) (q (w 0x360e09d850e95a3 0x1aec6c2c7330d99 0x362632185cc9b0f 0x28926c5c0630a15) (w 0x13e2688c8db1a22 0x16626c6c3a7074a 0x340c40c4d8f8ad6 0x364e09383269b23)))))) (q (q (q (q (q (w 0x172a6cac6b71909 0xb7c3474d978786 0x366e093814a9b33 0xbf40ea80f51171) (w 0x3d417e4d9d85f6 0xa4c1a789829b3f 0x2ec067819f01aa 0x129403587f90376)) (q (w 0xe9464c840b0932 0x22dc1d188cd10ba 0x13e408e8553069f 0xe946818819180a) (w 0x2aa4c1c8db074e 0x340c1cf839d06de 0x14ec1b180c68157 0x2ac165872311ae))) (q (q (w 0x28140d187f91072 0x301408e88db02b6 0x227a055cd031032 0x31e07a81171a42) (w 0x59468188190156 0x345a055c0ad1306 0xe944c180ab0122 0x162a055c0ad074e)) (q (w 0x1354274852f19aa 0x2ac45d80ad036a 0x260e40c8d0b01ea 0x6042ad8285130d) (w 0x14ec1b7839f0b16 0x236c41c872311ae 0x216421883870712 0x10de0da84371196)))) (q (q (q (w 0x16bc14182eb17f9 0x10dc1ce839b064e 0x260c45b8c1500fa 0x59446588590296) (w 0x10de40c81b50156 0x231a2adc4d51781 0xfd428749838bba 0x1b8c295816e930f)) (q (w 0x47460988da8a57 0x10de05588bb086e 0x642a7852b1a4d 0x15e400e87350c92) (w 0x233421b85270aee 0x22ec2bf8d11015a 0x2ac45d8a150156 0x10de355870a8157))) (q (q (w 0xd3e0998091069d 0x31e09980c702b5 0x61438d86551a39 0x236c1a783a9018e) (w 0xe9c1d284f90aa6 0xd3e6ad801c818f 0x304e294852309d1 0x2b450a80c71175)) (q (w 0x340c07040c78156 0x340c67788ba942b 0x235a66ac58b0a5e 0x345e06388191a6a) (w 0xd3a68ec0190a55 0x2334293816f0aee 0x11b46be434f8032 0x233438587090a46))))) (q (q (q (q (w 0x5bc2918d2e88db 0xd3c00c846d0696 0x2b40558d171a3a 0x2ae06388191a1a) (w 0xdf429489731b21 0x1c1c1a5829f02de 0x31e2a5852b0e16 0x31a1a7c3f10849)) (q (w 0x22fc05680190e62 0x148c2a640c78156 0x193c696446d8ace 0x1c341fa8639003a) (w 0x5bc09d834b0a0e 0x11b400c85670a56 0x35da236cd31119a 0x22ea293c6a10d56))) (q (q (w 0x2ac45f80c708da 0x3d44fd40c7815a 0x6f4395859c88db 0x14ae07a8d508a53) (w 0xdbc2a6c1a70735 0x34762b38bce9a2f 0x4ec26a8b4111b5 0x34be24c8c989a43)) (q (w 0x34866818d211175 0x45c44f8b7713f9 0x348440c8d3181ea 0x34d4099815a9a6b) (w 0x348440c81bd0122 0x2ac45f80c711ae 0x301445d4d35815a 0x35f608e81371ab7)))) (q (q (q (w 0x35f46608d3102b5 0x348440c81bd1983 0x31c46b8d35116e 0x2ae05588bf015a) (w 0xb9417e83751071 0x31e1728a0e815b 0x107c26c805d075d 0xf0c67a8a170072)) (q (w 0x305445b84c311a2 0x2fbc2744a0f90ba 0x1f468188bb09aa 0x22dc0d181bf0ff2) (w 0x221c0fa8a171a07 0x283e0de8819141e 0x168c690c72b11b5 0x34ae00e8d2a9a63))) (q (q (w 0x34be69884c31a5d 0x45c69ac3c309dd 0x283e5078d2e9b23 0x368650786af12e5) (w 0x20646978cf51a05 0x283e50786af1b42 0x20643fc81c11a61 0x3264040807f0932)) (q (w 0x343a681c8b702fa 0x283c697c5fd0c2a 0x36860de8d30941f 0x43417884dd01e5) (w 0x15942cc4da38262 0x369e0de88189b4b 0x36a61d383a50e72 0x9f26d5c4c31a62)))))))) (q (q (q (q (q (q (q (w 0xb6c16b8741067a 0xabc0f3868b0ece 0x177431c828b0caa 0x18842dc85b50bb2) (w 0x30744638d4d110e 0x21741d28dab1176 0x144658859119a 0x130c17b83a90746)) (q (w 0x2eec26c84e8867b 0xec0498c1d8742 0x36ae50788c3067a 0x22ec6d6c4d51329) (w 0x20640a58739023a 0x221c6a68da1118e 0xe9419e806b1b56 0x68c50788c3074e))) (q (q (w 0x35aa19ec4c31a62 0x6f420f88190e72 0x221c6a688c70c0e 0x35ae26183a7074a) (w 0x10a4049809d1839 0x34c419e8d6b0c42 0x1f46d3433d8986 0x10c43b687b90952)) (q (w 0x79a60ec57f085a 0x12646988c1d1a06 0x16d464c840b0516 0x230c19e88b70b72) (w 0xe8c00283a5141e 0x2bd219ec2f70752 0xe1446d86d70d7e 0x68c1b7839b0dee)))) (q (q (q (w 0x36a445d88390b2a 0xcf4297854b11ae 0x307600e8d38941f 0x3122681c1ab073d) (w 0x23346954c498c86 0x22ea695c4630962 0xe9c1d284f915e6 0x34ac69085a10aa6)) (q (w 0xcf619e8a0f0a86 0x1a32507c8cd1839 0x26c4934c1d856e 0x348626c8d50924f) (w 0x356a695c06b02b5 0x35b2698c135023a 0x14b269cc55309f2 0x1c6a6adc55f0dca))) (q (q (w 0x34e26b5c485090e 0x30a69cc3a7074a 0x56c02b84890196 0x34e42cd8d310332) (w 0x3d407f8819037a 0xb94055836705fa 0x30e19e889f1072 0x32e24c84ab1931)) (q (w 0x6f4065872b0b41 0x236c07f85691032 0x235c507837505fa 0x30c2a585430a92) (w 0xcf444f82e51072 0x139c35587068187 0x3ba065c46108ca 0x136c6bb40ef8ada))))) (q (q (q (q (w 0x122608783a0867b 0x32a698c60d0da5 0xcc44e140cb88c6 0x35b64ae83349a73) (w 0x26526d0c53b1071 0x29446c4da789ba 0x36ae256868e9b53 0x235c37a828717f9)) (q (w 0x236c579807d1832 0xe141c4831f0296 0x358c1ab839b073e 0x2164171869705d6) (w 0x30540da813d1196 0x306668880c3117e 0x19bc33983cd0ba5 0xe1438c871f07c2))) (q (q (w 0x1b5c46d839b0d7e 0xe9c3768af30d3e 0x7cc27881b50752 0x31e445b8c15110e) (w 0x2bce68880c3117e 0x1afc6b2c7231ac9 0x2bcc46b8a3311b6 0x233442e8d6306ae)) (q (w 0x31e445b8c19027a 0x21645fe4d639a22 0x1c8c3aa4bfd9196 0x14bc2c5855311b6) (w 0x233442e8d291a4e 0x1a9c06188bf036a 0x1d4c57947558d5a 0x30646b1875511ae)))) (q (q (q (w 0x2e6a3a9cc79116e 0x2eec3a983a105e2 0x32ea3a9c4d50156 0x354445b475583ea) (w 0x353c4438a15182a 0x2bce26a80c3117e 0x22dc53883ef0849 0x285460a8d2f03f6)) (q (w 0x1d4c06188bf110e 0x3d40a6806b0eaa 0xea41d181d515e6 0x1d5606188bf036a) (w 0x14bc2a985270a59 0x12b42c8858f141e 0x24c4e784270932 0x22fc05583ef0c42))) (q (q (w 0x347a4e7c4d50186 0xf84348868d0c12 0x1dbc3ea86410dda 0x1fe414581e705be) (w 0x2e842dc86390932 0xe9446185b51932 0x10b41d483a3000a 0xbdc68880c3117e)) (q (w 0x1dbe45b822709e2 0x96c103821d1305 0x2e8403587f905be 0x22dc3b78d2f02fa) (w 0xea41d183a5139e 0x1d4c06188bf036a 0x154c6bb476f8eaa 0xf0c50b8cd50d46)))))) (q (q (q (q (q (w 0x285460a8d2f116e 0x6d43aa876f110e 0x1d4c26a80c3117e 0x348c41c47539a1a) (w 0x1dbe07a89fc8eab 0x1d4c6b0498386d2 0x53450485908ea7 0x28261e1841e939f)) (q (w 0x28561f384ad0c26 0x26bc69781d50ba5 0x2cc4275889f01ea 0x2bce26a87531032) (w 0x344a5cdc6650d11 0x1bb406188bf1a46 0x141c2a98d149777 0x227c6d184451afa))) (q (q (w 0x22fc055885d1776 0x2eee3a988190186 0x227c60ac1af144d 0xe843458da3058e) (w 0x2eec1fa848d0906 0x190c57983cd1a5e 0x14bc06188bf0156 0x283c3a988191072)) (q (w 0x1a1a579c54f0a8e 0x12342418d291a4a 0x35343c488c69777 0x1fe43ea874f0106) (w 0x326414584a50c82 0x10042da817d0b72 0xea41d1800b000a 0x1d4c06188bf085a)))) (q (q (q (w 0x32046d183a0800b 0x2944438d43113e 0x22dc25684270122 0x20640558bbb000a) (w 0x343a005c6ed0ea6 0x22da216c6210c0e 0x230c005842d000a 0x151c50786ed15e6)) (q (w 0xd5c52d40058a9e 0x12642c287090d1a 0x326439186df0cc2 0x13e4216863911b6) (w 0xe9469788c30b6a 0x22fc1d483a3074e 0x1984343400b8186 0x236c24c842d8e46))) (q (q (w 0xe8c1d28d290812 0x12246a84af38016 0x10a435783eb0072 0xf0c2e585d3083e) (w 0x236a244c4ad0c86 0x230c2da8639085a 0x2bcc45b84ad0912 0x20641d483a30016)) (q (w 0x6bc1cd400b8ea6 0x22ea244c385085b 0x151c50780050016 0x4c41d040058a9e) (w 0x78c64f400b826e 0x16e436d8b450bb2 0xe9c21883a50d3e 0xea41d188cb10b2))))) (q (q (q (q (w 0xe14006485985ca 0x22fc2a9871f141f 0x1af436b87530186 0x236c42c88c70cb6) (w 0x257445d48599a26 0x21645ddc4f915e7 0x1d4c40c83a7074a 0x306600288d711b6)) (q (w 0x20641d383a51775 0x4545054bbb8ea6 0x135435f85090016 0x30c50788be9417) (w 0xc8c2f04a0f8ea6 0x195432d88c7001a 0x22fc1d483a50e3e 0x362a987530186))) (q (q (w 0x22dc352852b05f9 0x1fe4252800d06ea 0x68c0dd85911072 0x301408e8a0f0336) (w 0x2eec2a98a0b1176 0x206406188bf0156 0x1b5c172852f0ea6 0x1446b8d1311b6)) (q (w 0xe82006cc191186 0x35441e688b71982 0x2ac6d184d5022e 0xea63a988191662) (w 0x1d4c40c813502b5 0xf3c04883a08a57 0xea61d4852b0076 0x13546d18b3106a2)))) (q (q (q (w 0x13e42c588bb0346 0x22fc05583a7074a 0x1d4c40c81170186 0x2ac6d183a88a57) (w 0x45c26a83511662 0x20621d4c7531032 0xe82505c7530376 0x22dc4b3800b133e)) (q (w 0x164450587f9094a 0x13546d183a90346 0x206406188bf0156 0x2e29585530ea6) (w 0x1b5c1c483230db9 0x1bdc244839b073e 0x1fe441c836306de 0x22fc60281a31416))) (q (q (w 0x13643a343a98186 0x56c02b81870742 0x301408e83a90332 0x22fc055800b1176) (w 0x1d4c40c81170186 0x227c005c52b0aa6 0x1446b852f001a 0x361fd8504800b)) (q (w 0x2a0c3cd6b0d19 0x235c06188bf1b42 0x135400284e88017 0x227c07a80ac8753) (w 0x13e2056c8d70016 0x230c1d488bb10b2 0x13bc1d383a50786 0x2c44f80ad000a))))))) (q (q (q (q (q (q (w 0x3014579400b91ae 0x1fe4505815b023a 0x5f4204806b094a 0xe8c1d2800b116e) (w 0x22fc46d87531032 0x344a005c0ad0186 0x22fc00586ed0eaa 0x28cc3c540ad8186)) (q (w 0x217408b8d3b058a 0x2c3a98819119a 0x2ae05581a1000a 0x1c3431c86511a59) (w 0xe341c58a3304fa 0xe9427c85530156 0x141d388cd10ba 0x2c36f80ad113e))) (q (q (w 0x272a005c8db15b6 0x2b444f80ab822e 0x22ec00287531032 0xf0c67740058016) (w 0x2b626d85088017 0x172a061c6af0b95 0x5f635785cf1a8a 0x34821d3c4c30851)) (q (w 0xe141cc43a9821e 0x1b7639889ba8a57 0x1b7c32187230e0d 0x1d5615786588ea7) (w 0x1b3a3fcc7210da1 0x181436948198e5a 0x21661b488c09073 0x25624cfc54b09cd)))) (q (q (q (w 0x57a505c54b0e4a 0xc5a507c03b0086 0x57a56dc1f5021a 0x159438a4af39b52) (w 0x115e2b484569777 0x1082602c29903fd 0x12c462c4c19812e 0xca262cc72b087a)) (q (w 0xfdc6434c9992a6 0x321e36085070a12 0x268e1fb80bb1345 0xca41c380db145d) (w 0xc4a64fc3251966 0x97a65dc1f505de 0xffa660c21b05ae 0x107c214848d00ba))) (q (q (w 0x343635e85f099ab 0x343e22e85130875 0x344632d86bd0bf1 0x172c14b804503fd) (w 0x2d262578b489a27 0x5c00e80210fd5 0x4443a34d159052 0x1c9457a4d1f89b2)) (q (w 0x72691c6ab0d4a 0xc9a692c4ab096e 0x34a60938d2792a6 0x1c1c14f834704f9) (w 0x232417e4d2d8e16 0x1afc26d87129193 0x34be1b986f68e27 0x7a24ccc5491331))))) (q (q (q (q (w 0x1d0c3b5812b178e 0x1be269dc77f0ef6 0x35161b982fb0516 0x4ac194805509f9) (w 0x353e1eb85dc9a9b 0x358643e8c531061 0x353e0e581c71a9d 0x314a5bac11916e9)) (q (w 0x44c3e54d63835e 0x154c27d4d7d821a 0x368e31c85b69b43 0x36a626481c101a9) (w 0x2e226d7c54b0155 0x22041c286bf0aca 0x1acc18b4db19a02 0x70e0e18b009b67))) (q (q (w 0xca2580c11d12dd 0x5726dac1c9038e 0x2c0404781bd1afa 0x70c6da8b01823a) (w 0x35f639288808387 0x843e541c38386 0x11bc28f8017003a 0x35c2d085a30926)) (q (w 0x1fc40e084c91b52 0x2e6403582c705a2 0x21446be88751806 0x21920e1c1c3065a) (w 0x71c6d88329024e 0x70c4088d7d0392 0x1f2e1c28d008387 0x21d60e481c71535)))) (q (q (q (w 0x13546a84a9b9022 0x196c35e8a909807 0x1f7c3a780849afb 0x8cc5cc865905a2) (w 0x353c2ed85dd07ba 0x7140048003038e 0x1fc2001c2670396 0x1264263858f036e)) (q (w 0x18e43218bcc8013 0x218431080090d0e 0x17746a7865509ee 0x21440e581c70bb6) (w 0x2e8c43281270006 0xe1444081c310d2 0x34040e481c70652 0x21c43e58d7c8013))) (q (q (w 0x268a004c8810012 0x1c8c00441c38116 0x154c38d40099102 0x1b3a3e5c65504cf) (w 0x8ca367c61f0e4e 0xcc436849a380d6 0x1b4c3538b0a9733 0x28de2528a369747)) (q (w 0x6dc63287f11062 0x4741968c650fe2 0x71c004887d0652 0x357438f47f18392) (w 0x72c0e4855309ea 0x260048d6089eb 0x195432d85e110e1 0x72c00484f709ea)))))) (q (q (q (q (q (w 0x22040e481c70652 0x20c2004cd01070a 0x3192004c009035e 0x21d400141cb865a) (w 0x220400486bd10e2 0x21840fa8af289eb 0xca408e87f1062e 0x2435381c70392)) (q (w 0x204427a8851065a 0x21d4408811710ea 0xcb458083288013 0x2443481c9038e) (w 0x1cac623887089eb 0x22041c280030ada 0x4f427a88511a02 0xe54d800910d2))) (q (q (w 0x474001898b10c9 0x22040e481c70652 0x260d2814c8007 0x36aa0e3ca1f0cb1) (w 0x1ae441c44f58cc2 0x1fc60938c988bc3 0x2762408c65b1495 0xf5c52b483986ae)) (q (w 0x20c61b3883090a3 0x2b12430c6ab09d9 0x20c417d486581ea 0x7240018855038a) (w 0x71616a8ae68007 0x7262a584371699 0x150216ac4850b45 0x1c9c671443788a6)))) (q (q (q (w 0x21560da839e9063 0x369a408c6051021 0x121c33548698262 0x1a42438c6890d22) (w 0x2e2243ac649097a 0x13545a6487d870a 0x276622d840e9103 0x35a2525c0f5135d)) (q (w 0x1c8c6be4a5789aa 0x1fe635b87f89537 0x2dea418c6bd1061 0x1ae405a4ac58e56) (w 0x70e09d81c2816b 0x343a580c6091981 0xcb456d4b7b8c52 0x2e8e1988ba295b7))) (q (q (w 0x2d9a42dc54710b5 0x1b7c6444b678dbe 0x311e2248c58979b 0x2df2444c72b1111) (w 0xa0421c4b7d822e 0x30d621e8c348873 0x17e262cca8519ed 0x339a2fac5f50d46)) (q (w 0xbc456d45f98d6e 0x30ce26c8c3295b7 0x30925e6c7211799 0x38c5774c2588a6) (w 0x31960ee89ae95df 0x2f12521c5a71485 0x310a5e2c00301fa 0x30a45174c438042))))) (q (q (q (q (w 0xbec154833f01b6 0x28ac194823105fe 0x28be001820f05ca 0x28bc118828305f5) (w 0xbfa517c20f05ca 0x141728a2f004e 0x7742d3820f0466 0x32265c9862b145f)) (q (w 0x33063d587950775 0x8ca671c1e505fd 0x28b2673c21100de 0x1cac6994cf78e4a) (w 0x343e10783289a03 0x2d1a699c4690e1d 0x33cc5854d4f841e 0x1b4435286a71656))) (q (q (w 0x27ba679c331022e 0x48427e4d5d836a 0x35a61eb8d6189a2 0xc1698bfd186d) (w 0xaa453d85da97fb 0x171c1e74a7b8556 0xf5c2ec4c37808a 0x2e026d3c5a71afb)) (q (w 0x36a627c8409099a 0x305a6d5c1270291 0xdec3874c179226 0x130c2cc437b8c96) (w 0x52c06d8c0a9b63 0x1f926dac003029a 0x15626dbc1370262 0x13f26dcc77d0f92)))) (q (q (q (w 0x271c2744dbb87ae 0x4a417683289b7b 0x370614081ea9b7f 0x336e08b8cdb1615) (w 0x14ec25281ad0b21 0x371629d86f89b87 0x206a6e3c6690e3d 0x2baa6e4c133025e)) (q (w 0x2bae35e85fb0c66 0x16e42da828b0c81 0xb542ce46418d32 0x372e3908a2c85ab) (w 0x373635f85650a1d 0x30ca6e7c1b1197d 0x141a5b5c11116d6 0x30626e8c05900ba))) (q (q (w 0x1e941f14c19878a 0x12fc25980168f4b 0x375635784ec9ba7 0x375e2c784530b15) (w 0x2e1a467c003119d 0xc39b4b878006 0x3e001800e8e6f 0x1d1239dc0030e75)) (q (w 0xc53347458006 0x1d0e001874294cf 0x1e023bfc0030efd 0xc3bd47818006) (w 0x1d0600187408ef7 0x3bbc0030eed 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,67),(4,130618134431408136),(5,125908847091913),(6,609136020754357694537387278470),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,80273342496796),(26,62871669684270893737582734),(83,283148828649031044570458329201318871220356),(85,120960708944025),(86,1108007568822427798),(90,9187550532977523703905),(97,1062977070777917636),(99,68723033743380),(101,140754468610253),(102,50781046356990708696547462),(112,8412530502476195242009),(119,1153061707440586897),(120,34087612186641),(150,14462634676551925514246),(179,7181475908),(190,70126147096801536703266948),(191,1153061709118496990),(195,77380661366800326631866544),(196,7674638251220450508936),(202,68723033915428),(203,7674606730971398152334),(225,1040449722765156487),(226,7674633757517434462344),(227,33551602609416438540681262),(228,1153060607928795284),(229,6678482547142590365841),(243,10773132750418941878276),(244,10773348923201055662084),(245,10773348927599370608644),(255,810742502202318980),(256,1026915284316102788),(257,1026919682362613892),(258,1026919682631049348),(267,10847144907794660253702),(271,95668787273862),(272,126455515512999),(273,1035923583082487942),(274,126455515504774),(285,10133848102),(307,1153061708312854623),(309,14794766160564486242338),(330,1153052362061512877),(350,32040039506532928642973762),(352,68010157747887788702957702),(362,1153045214430617760),(378,102266662445202),(414,1108007568822427783),(416,269902968788186869195566759980),(423,8560329692229227577479),(424,14094540948),(425,1108009767241474203),(433,68725651234845),(443,1135030266232520901),(445,1153060607593193645),(447,16912982196),(449,1013430876867526816),(455,9371945884229978734734),(464,80273342496835),(467,1044958822098567304),(468,125907571515539),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(477,1459208065542299652),(478,1459221259950268420),(487,1026932878649892996),(496,42706561145897718828163458685402267673),(497,12027736546106405347334),(498,140204712566957),(508,963883583378350214),(509,1035941177416278150),(510,1035945575462789254),(511,1035945575865442438),(515,130300517253180),(534,53330475188253),(535,1135030266031128724),(537,436889300592893960),(538,163423802475829896913564516356),(539,12839492372788973019164),(540,68726255132717),(541,15053020595190753755202),(543,923326993851793540),(546,932334193106534532),(549,986377388634980484),(550,119860593524899),(555,9445881522749001441487),(566,9999654941),(568,130303671771268),(573,56631426162767),(580,105009870503965),(617,108312969494662),(634,9445881511201511907504),(640,1148553160883421371),(643,122060220711062),(646,140202162593927),(654,9408947490108965699750),(659,138003609215111),(660,1148541614937571481),(661,12818284592),(678,34088887230489),(685,139102650998985),(702,7416419872882147139732),(725,15436906723),(727,3288719382),(728,10773389459995748507652),(735,14462468055461750177808),(736,8707908164912011411631),(752,16711999672),(753,1076488417469587590),(754,9445795942258902958247),(755,328789163828887577),(757,67626274054214),(762,1071984270166769830),(764,140204444524728),(799,1639370194458083372),(800,13429788187545255379012),(809,1135037413527748780),(811,201218077802542),(812,201218077605934),(821,1144045712428351662),(822,8154348193072454975652),(829,1044949476249239623),(871,1148554810687422633),(878,1139536614907412668),(884,9076816018191502762162),(885,1144052860663316666),(887,563009333827764284),(893,77682819070750988749389972),(904,1121531562716209305),(905,140202431144134),(909,1153061708313116862),(910,125355601207437),(923,1751936540138848260),(924,47834259308569),(925,1769950938648330244),(926,1153061709319471277),(927,9335097462319832473764),(928,1751958533056086060),(929,1823994134176776196),(930,1842008532686258180),(931,7748447747163028619411),(934,3252489),(935,3350793),(936,1148555359436914878),(937,140204712960220),(938,201218077605927),(941,3252501),(943,3318037),(944,120960038019220),(945,7748362175471305146500),(948,3219749),(949,3252517),(951,9999712309),(953,3252519),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,1842030525603495980),(964,127008023109777),(965,140204712886460),(966,579421832775745762476176982148),(967,129202415255684),(969,9297974246605583335548),(970,3252549),(971,68725651497020),(972,3318085),(974,7181475876),(976,3252551),(977,3318087),(978,15053002574194771812358),(979,14794766178158820032578),(980,14942340130748496445506),(981,14610298737421724516418),(982,1801508028924248122),(983,1819522427433730106),(984,8117513229725059555426),(986,981902380337037398),(987,14905446625006944854050),(988,3318097),(989,563005484933161020),(990,360328106927792153),(992,3221610528),(994,118207567093831),(995,990907368890114070),(997,1153061705090981983),(998,118210788319255),(1000,80273342496875),(1003,756685010740740136),(1006,1026900988382969956),(1008,900800198816596040),(1009,1134987379439861884),(1010,139647775719556),(1011,963850593599782998),(1012,1035908187637710950),(1013,684627416702812184),(1016,51682885287961),(1017,9408947490108965724358),(1020,140204713124024),(1021,657604719426961424),(1032,140204444541154),(1036,1139547611433074872),(1037,1008886589873487968),(1048,140204444541112),(1052,1153060607592603709),(1053,810728206269186100),(1064,463922444504735769),(1066,53330340872217),(1068,563005483322351657),(1069,140754468692168),(1071,486444288650321940),(1072,138003474841748),(1074,14764515349),(1076,1040449724912705683),(1078,68725651431484),(1080,77380624464302782478155950),(1082,9445872504003465158832),(1086,9445881522749001416767),(1088,139103322169492),(1092,1148557008301211796),(1104,8389091360),(1116,8449491581455825870908),(1118,486444289657053225),(1120,454900949786730537),(1122,16911933493),(1124,17613609731752801004877582749682155524),(1127,2150098844208105591415721020260358),(1128,125909182521480),(1130,1116972980930379896),(1132,68915560935102388437680265),(1134,1117012568181407864),(1171,1031448023216103557),(1179,463922444504809545),(1180,136347495407669),(1181,1157562005848268852),(1182,1148536116574019782),(1183,463918595274473480),(1184,56629546762262),(1185,463922444504735766),(1186,1148555905367113890),(1187,1071984270166614182),(1188,1153061708313116883),(1189,9298190438631499702420),(1190,328780366661992465),(1191,8254898198),(1192,1013432525396541492),(1193,51682885394454),(1194,1153060608667254932),(1195,4161183766),(1196,1153061709319864540),(1197,1148539965200285846),(1198,17114521753),(1199,68726725247005),(1200,84122774044758),(1201,1013428127551529110),(1202,115462211010693),(1203,115462211281029),(1204,32988905840665),(1205,29140413816857),(1206,1148557009912430812),(1207,1013411081497002120),(1208,60480052568134),(1209,120960373399705),(1210,139654688743496),(1211,140754199969864),(1212,9445723850024610988072),(1213,9372008966515028426852),(1214,9408947493957323702462),(1215,833250051756556328),(1216,1013394038865428616),(1217,10000244789),(1218,140204713124072),(1219,74357129229057803783684231),(1220,75264709141079201391853767),(1221,17114521750),(1222,118209580810292),(1223,1153058407294894249),(1224,1139538264443338948),(1225,8707894651363880632489),(1226,1040449725517078678),(1227,135255031472281),(1228,123709152665801),(1229,1153061709319864508),(1230,6863004042621361627236),(1231,139103322128580),(1232,1153058407294869673),(1233,75319298277412),(1234,1148557008301686972),(1235,140754200109240),(1236,84122639171612),(1237,1112492474403037332),(1238,1153045214430568608),(1239,3557064724),(1240,16712130646),(1241,756688860037414952),(1242,900804048113434676),(1243,140202162569366),(1244,1116976830227611700),(1245,1153060608197492924),(1246,11207688242),(1247,139648245604404),(1248,2150158270771006118241827568320546),(1249,140754200223928),(1250,103366442524819),(1251,896315842521899142),(1252,7933005284632488460420),(1253,14765711508),(1254,55529901023268),(1255,574464933982412659306904363028),(1256,1053947328648847525),(1257,1108003719927636103),(1258,9445854497302006636713),(1259,1044936279962443912),(1260,490936345016475656),(1261,123709488152726),(1262,9335052421375286984858),(1263,905324691513958536),(1264,9445872500154973159629),(1265,140754603155640),(1266,140204712927420),(1267,1153061707440586912),(1268,140202833739929),(1269,1144045712428294318),(1270,9445804950007913750725),(1271,328785314934104086),(1272,77379886544987041975279776),(1273,1040445326731427912),(1274,12012797974),(1275,633901773896631307477961785506),(1276,29140413816852),(1277,3557007380),(1278,4026966036),(1279,3557007385),(1280,454892702174330888),(1281,9076816019291618558130),(1282,905307647808536721),(1283,10805018672),(1284,1044961021591625926),(1285,140204713017569),(1286,135254830145686),(1287,887310291930628229),(1288,454896551270432809),(1289,1044947826982289544),(1290,125908511482057),(1291,1044961022799585444),(1292,127557107785864),(1293,68725651243059),(1294,12818202662),(1295,13540387581146570522690),(1296,108307264643142),(1297,9408956488510449180792),(1298,17114800360),(1299,29140279623709),(1300,53332622778385),(1301,4161183782),(1302,9445881522749001547998),(1303,477438192128532521),(1304,139641533702165),(1305,9335106447525834768546),(1306,310770916827136005),(1307,4612122907725564977169),(1308,68727664902197),(1309,67103426624814250410000526),(1310,4026966052),(1311,67627213692964),(1312,9335097462319832735940),(1313,463926291520200745),(1314,1153060609605869629),(1315,77380034150470326601253037),(1316,68723637919776),(1317,9999654948),(1318,633901471222454571343560704204),(1319,563003283896442905),(1320,101716705206406),(1321,1148553160883396798),(1322,360328107062009881),(1323,136904097587350),(1324,3557081110),(1325,11878760480),(1326,9445804950007912562720),(1327,238708374383042568),(1328,140754200355017),(1329,83015275585544),(1330,114905475416096),(1331,1787965337157812228),(1332,184665178586136593),(1333,9076816018191838306482),(1334,328801260268757017),(1335,74357719601440902302261449),(1336,905331838540906661),(1337,563017029805252677),(1338,11878776864),(1339,70730683680981960566825122),(1340,436899746289025041),(1341,56628137549862),(1342,64987068151839250660401172),(1343,88512363921416),(1344,17249017980),(1345,75318694191124),(1346,828761849185280148),(1347,1144052847374385177),(1348,53332622835737),(1349,756683907134595081),(1350,17593863831559),(1351,81915763957782),(1352,9445881522749001547966),(1353,12818104342),(1354,238708374114467845),(1355,328780366661976069),(1356,14093623317),(1357,140204712976574),(1358,563003286043729945),(1359,53332622934041),(1360,12818284576),(1361,68723033743385),(1362,47833453740054),(1363,109407245746201),(1364,47833453740057),(1365,563000534983155732),(1366,1044961022799282309),(1367,562979093835128857),(1368,47833453846550),(1369,4612122900580148682777),(1370,563003283292266521),(1371,139646365769753),(1372,238708374383042582),(1373,436900845800652817),(1374,8781695141208057897161),(1375,328785314934104084),(1376,3726571094801937383449),(1377,810716658913746996),(1378,140202833838287),(1379,215511728767022),(1380,141303955750964),(1381,62870046267194771252543621),(1382,68722698199065),(1383,1121531562716111001),(1384,139104932921559),(1385,1008859096646098965),(1386,32988100558865),(1387,1143993474216173600),(1388,123151745032217),(1389,1031423831812808851),(1390,14430011540),(1391,9445804950009323200717),(1392,139104933036216),(1393,7674638247921580048417),(1394,495452589698629654),(1395,7674638264415596716168),(1396,136904701649080),(1397,631419243840446821342454792354),(1398,9076811512392852299974),(1399,1108003719121903763),(1400,135254360244374),(1401,564561413225786108994502443156),(1402,9445881521099733999806),(1403,1062975421308764229),(1404,60480052568102),(1405,1108007568553853078),(1406,1121531562515046584),(1407,3800452665382795788326),(1408,1040432680737775752),(1409,136904701452472),(1410,60480052314153),(1411,6789154008234084974727),(1412,6789217068524942598277),(1413,828761849185206425),(1414,9445746396615486808224),(1415,136904970149960),(1416,1144052860663341242),(1417,1153045214564835488),(1418,1153045214095081632),(1419,1153045214095073440),(1420,9076870067985174544455),(1421,828750302635278469),(1422,136904701681848),(1423,846777897163571353),(1424,463918595072901142),(1425,1153060608667295932),(1426,846777897163235461),(1427,1153060609606852796),(1428,9076843046387410083975),(1429,115461875736729),(1430,1022420481855627428),(1431,9408893443614701092999),(1432,118210654806169),(1433,9408911461862038323366),(1434,1013430327111630998),(1435,1040457422433992870),(1436,360328106927792145),(1437,62870636617056572025143429),(1438,495452589698654246),(1439,138551150108844),(1440,1148541614467727510),(1441,77681785940469776760602760),(1442,56631627399206),(1443,463926292795432998),(1444,8781650092015966797969),(1445,1040455222470705287),(1446,139103322128532),(1447,9076870068535266418886),(1448,77380661402821425928437922),(1449,515044718053547161498277707908),(1450,138551887462461),(1451,9445881518899099295766),(1452,77380661348783180349800610),(1453,77380587570812985120686244),(1454,633902378211967181993612247202),(1455,140754200363223),(1456,136904768676024),(1457,136904298799288),(1458,9445872513899875238061),(1459,1148555906038276244),(1460,828761848245551251),(1461,900821092691943571),(1462,1013420430365892744),(1463,8560194582591139094664),(1464,8486403092793753395252),(1465,982952804159415149939935854596),(1466,828761849185247365),(1467,12080619581),(1468,1153045214564942031),(1469,15053034108739421585474),(1470,8117382633035467374724),(1471,16846127300),(1472,120960373129285),(1473,633901773785923822537653264552),(1474,563009333827960868),(1475,2150190453584585897409895756611588),(1476,9445881522749001416894),(1477,633901773084911518939671339176),(1478,7674638256168252833801),(1479,14647012050794166018052),(1480,144131132672245765),(1481,60480052568105),(1482,454903699236519941),(1483,27491079413798),(1484,1153058410314768537),(1485,9445795942808591663279),(1486,4160929811),(1487,4160954387),(1488,436889300592959505),(1489,1121523862712123545),(1490,121502545199136),(1491,77078171589914098054824056),(1492,5570543638),(1493,846776247694557221),(1494,1153060607593251003),(1495,56631627382820),(1496,163423802475829895813851561988),(1497,108313439215748),(1498,110016861820443818581393452),(1499,1026932878649893029),(1500,56631426072617),(1501,77380661420849021799112919),(1502,9445872513899875115196),(1503,1148536116574019785),(1504,139102315454665),(1505,120960373399685),(1506,14942159953224739758086),(1507,27490542338055),(1508,139652608147660),(1509,1144039656926232612),(1510,1148557009912176828),(1511,122060220735623),(1512,16912310332),(1513,14765670421),(1514,8389484636),(1515,905324690909896837),(1516,184668476852469765),(1517,9335169515515287289976),(1518,56627600588808),(1519,67076786634811),(1520,118211393142934),(1521,68725651243067),(1522,68727664812061),(1523,9408965508355497582782),(1524,56631627472937),(1525,1135030266366763212),(1526,1117010915222388856),(1527,81915763957768),(1528,74960337607122626161082516),(1529,22542136057863),(1530,55531578957860),(1531,12819341344),(1532,109406776270856),(1533,90712461066248),(1534,1176501089039917271056484411686916),(1535,12433582936723997425730),(1536,262470492148165809933201719312),(1537,125908511432852),(1538,810740302977540228),(1539,127008492937417),(1540,1639378441399271473),(1541,22972247214591635890520070),(1542,1148557009711120606),(1543,9408884439714182586569),(1544,463893303016882181),(1545,14698111124),(1546,53329871110173),(1547,1026940575633997924),(1548,936859236700397701),(1549,1153045213558153376),(1550,9445804952206936891567),(1551,8389361723),(1552,8781713155605359304880),(1553,1117012568382709880),(1554,68726255394893),(1555,1026936177184374916),(1556,56631425687559),(1557,56631627227183),(1558,59380540940324),(1559,463924644064911433),(1560,463924644199129120),(1561,125357748822163),(1562,138553499295951),(1563,1049450876786745509),(1564,1459210814321369092),(1565,9445881511203122577584),(1566,59380540940356),(1567,1382790497486574173689316830798016512346079236),(1568,77380587498732848476881044),(1569,8634058124478226407589),(1570,454917444675936324),(1571,9408974512256620175567),(1572,1153060608197230779),(1573,9445881514501254799550),(1574,56631627014151),(1575,9408965512754617835710),(1576,120960709066900),(1577,563003286043754525),(1578,70730573144651400432124101),(1579,70730573144653599589597332),(1580,66498336498684085033828500),(1581,633902378211985201893505482950),(1582,1153061709118619823),(1583,77380661402821424921804962),(1584,3154452512),(1585,436900846203641888),(1586,55528894308372),(1587,140204444549335),(1588,77078245480477032680317118),(1589,436899746557460497),(1590,140753999061214),(1591,103366442524835),(1592,9076798001593969074199),(1593,99515802632220),(1594,140204444491960),(1595,68723637747741),(1596,118210990350469),(1597,68722698330144),(1598,74357498236005667501834374),(1599,1044945627757289607),(1600,1044949476249747589),(1601,115461875736723),(1602,140754200477897),(1603,8523395679379461947524),(1604,56631627259945),(1605,1144032512986726532),(1606,52292129844532700460974216),(1607,6493974569610130817159),(1608,436900845800595473),(1609,140754603188429),(1610,108308808376356),(1611,436892599463739424),(1612,51682885287958),(1613,1067478469435760772),(1614,828750302635278483),(1615,17614360195762509819929123232352878596),(1616,56631627210784),(1617,563005485335814217),(1618,14646949005897947717653),(1619,1035950524204638342),(1620,463926293332353097),(1621,1157548812446998676),(1622,427885950367506500),(1623,463914747386470468),(1624,2990405),(1625,6912622639),(1626,56628204453895),(1627,144296838723706289299171865974100656799748),(1628,1139548160517742812),(1629,8449455565305607004329),(1630,7674638256168252850309),(1631,32988368994321),(1632,262470492037476336092465086468),(1633,139103322013844),(1634,1153060609606852828),(1635,107764287692953),(1636,6789217058628868055173),(1637,140204444549304),(1638,63778253305456582278062212),(1639,74357424376962982666748038),(1640,828750302635163783),(1641,101165338599559),(1642,72241878047169870420320452),(1643,1049447026616762533),(1644,828750302635262087),(1645,68915560935102388437721220),(1646,68915560935102388437680260),(1647,120960977502356),(1648,1044961022799421613),(1649,454892702778163205),(1650,1062977070912282788),(1651,463893304023654407),(1652,8117472710526579810452),(1653,815243901531111464),(1654,144295343829060670742321163990644801347588),(1655,14765711556),(1656,1148557009912316094),(1657,9445854490151758397593),(1658,125908847050953),(1659,9408979023553500029150),(1660,9445795942809799827632),(1661,563003285842878496),(1662,68725651120160),(1663,1153045214564786336),(1664,9408852909568585629841),(1665,32988570296337),(1666,14765670533),(1667,436899746758762521),(1668,7268863942938726662278),(1669,53327991848980),(1670,9408911461862038323398),(1671,56628204609558),(1672,1148545463832068262),(1673,584377824689863841435209760933),(1674,981897982155882520),(1675,68723637723161),(1676,1153061707239112879),(1677,1153061707440578750),(1678,123709488177287),(1679,99516138307731),(1680,125907571474579),(1681,1148557008301613246),(1682,8634089656273023344775),(1683,51682885484566),(1684,51682885484569),(1685,720660063086346249),(1686,633901773896631326170330546338),(1687,563017029805056045),(1688,1121531562649125033),(1689,9445872497405053149372),(1690,125908846977172),(1691,1108007568553951385),(1692,1153058408234393753),(1693,1182075622925584638697737373518146427347419140),(1694,17181909223),(1695,5903647236803349586053),(1696,1040449725517054102),(1697,55529833930793),(1698,563000534513369133),(1699,8449514099453962723388),(1700,7416419872881677353108),(1701,77078097838972647616594086),(1702,47834259144711),(1703,463926292795433001),(1704,125908175888532),(1705,7748537829052388778132),(1706,1153061708313141438),(1707,8560329699926145007752),(1708,140754602811582),(1709,9408852908469007302810),(1710,436889298781020182),(1711,34088417493021),(1712,47833453633555),(1713,68725987065885),(1714,140204713099439),(1715,1108003719927685270),(1716,463918595274121235),(1717,1153061706366836926),(1718,1148536114896076968),(1719,17114800329),(1720,123708817047700),(1721,140204444549345),(1722,135254830145734),(1723,1108007568553951367),(1724,999917328668999815),(1725,122060220784775),(1726,495452590436966473),(1727,136904097587335),(1728,8560050449808729710601),(1729,9076798001593970114695),(1730,136905708339425),(1731,136904768757975),(1732,1139538264443338916),(1733,9076766473646993891463),(1734,6308945987),(1735,1153045214430625999),(1736,1031445274437263513),(1737,47832916967449),(1738,140754603155657),(1739,1062977070778040521),(1740,9445804950007913455761),(1741,47830903496712),(1742,8449491560009442959410),(1743,81917643235378),(1744,122601385639958),(1745,130298906689572),(1746,9445881507354093740240),(1747,495452590638293065),(1748,66496380738436621734060102),(1749,47830433693704),(1750,127008023060630),(1751,1139534415212748953),(1752,1153045214564942025),(1753,950360688592978068),(1754,22972247214590536647245830),(1755,1144032513120985220),(1756,32040076422541273222185026),(1757,463918595878494230),(1758,8117513257767505510534),(1759,5838782483),(1760,10773348927599706152964),(1761,563003284634443793),(1762,563009333559263261),(1763,77078245480481981489201327),(1764,1008890439305035872),(1765,9408979025203304448222),(1766,9408852905719624155286),(1767,32988368936977),(1768,122060220211335),(1769,8634089656273022886021),(1770,124809335308436),(1771,53332622811168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732746,get4 s2732746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dca135c00304d5 0xc4e04b738006 0x1ede00187b69383 0x30fa605c0031815) (w 0xc5d84c3f8006 0x10d600184349763 0x32da5c7c003171d 0xc6764cb78006)) (q (w 0x327e0018c9e99db 0x34ea464c0031191 0x126434840038006 0x126c4e04d3b858e) (w 0x1d0c3ba82169bb3 0x1e9e3d387c29bb7 0x1f6a3e1c7430efd 0xb3c4e04ddd94ce))) (q (q (w 0x12944054ddf9802 0xa3c3454de191da 0x1cdc3a44de38536 0x1db26f2c0870e93) (w 0x372a6f3c1e90e86 0x1ae44914dcb8d6e 0x7440d4de98d6e 0x37ae4838021002e)) (q (w 0x1eda6f6c7450875 0x37be1cd839f070e 0x176a6f8c5471a29 0x34ca6f9c3290d36) (w 0x77417f4d3388ce 0x1b6431d89c09beb 0x37de37b86f90db6 0x14fa53bc1cf14ed)))) (q (q (q (w 0x141a29fc7790f7e 0x379a6fccc8707f6 0x379e17d82fd005a 0x37ee136827506f9) (w 0x49401482811191 0x37f60a3814d0602 0x1eaa6ffc1e305f5 0x13ba700c5570aaa)) (q (w 0x2c62701c3c5022a 0xb946c94e05840e 0x381e0ee82369b27 0x382631886370e11) (w 0x365a705c2070bf5 0x365e31a86310c02 0xfe2706c53b1091 0x17f42f94e0f80ba))) (q (q (w 0xc546848cc69c23 0x17c2663c11719b2 0x18d431985f300ce 0x384e0408daa9a13) (w 0x38563d587a107c5 0xc926c1c3f71b05 0x8d270bc2e5041e 0x75457b4e19841e)) (q (w 0x2bf635d8afc95ef 0x1aec6bf84d50019 0x38762a589589c37 0x49c70fc20f14b1) (w 0x388e087878e9c43 0x572712c20f0fe1 0x1b52713c10f0262 0x1ec11a4cf399e6))))) (q (q (q (q (w 0x38ae4b38cda9c53 0x18cc31b86bf189d 0x38be0d985909c5b 0x1c5a718c1a30295) (w 0x3844574e338d7a 0x1e963a287a49c6b 0x38de194869d0e71 0x17cc2f88207154d)) (q (w 0x18d455e88f9154f 0x365c4894abd8c66 0x18c431b87069b2f 0x8e611c85cc9c73) (w 0x87a71dc12909f5 0x18c5834e3d80c6 0x38fe1b78848960f 0x39062f98d09043d))) (q (q (w 0x24ba721ce3f0731 0x13243438e458e56 0x9cc17086330c62 0x3941d64e4784ee) (w 0xdbc49540438086 0xe741cf83851536 0x241c4978849035e 0x38ca723c2c71c8e)) (q (w 0x18cc31b892f0a56 0x39267238685058e 0xd5c7048e3f1255 0x382672386851c92) (w 0x29d2723c1af1091 0x18dc35e871f070a 0x24bc4838e470c66 0x244c4ce85cc94eb)))) (q (q (q (w 0x18d4318827b04ee 0x3926723839c933b 0xe147214e4b870a 0x1af467b871f1256) (w 0x29d416386330c6e 0x2ea439c4a75925e 0x1af44974e4d824e 0xd9c4244e4f8be6)) (q (w 0x24bc35e871e9ca3 0x394e3198637070a 0x341272ac4d5133d 0x382272bc54b09aa) (w 0x19c7278e598c12 0x29d272dc6350c66 0x396c1fc892f0af2 0x39642fa4e5b8892))) (q (q (w 0x34344974e598c66 0x18d43198e590486 0x4547114e599c12 0x20a464c811d02be) (w 0x90447c8553157a 0xfc4103823f0bde 0x396c3038a7507da 0x181c7278e091cb2)) (q (w 0x18d43198e591cb6 0x17be1b28dfe847f 0x212253ac2df100d 0x2c7a55ec829034e) (w 0xc626ffc357065a 0x51c07a8315048e 0xe446ff8829024e 0x6c453a4e0986ae)))))) (q (q (q (q (q (w 0x4cc097878e9c47 0x45c5ba824902b2 0x388c414832d1616 0xb1c704839f0346) (w 0x24bc35f88f90d4e 0xe646ff8abc9c9f 0x1a9c1638e4f073a 0x15642c18df6957b)) (q (w 0x1a7c1ee851b0f5a 0x299c26884fd09f6 0x169c4668329042a 0x1ddc3e4826b0ef6) (w 0xc8c64f451b8c4e 0x78c0f2851b0256 0xe7c17d82fd070e 0xb1c46686270732))) (q (q (w 0x8fc48e82e51966 0x394417d451b9ca2 0x146c48985cd03aa 0x23e455e88af05ca) (w 0x18d4318892f0d7e 0x393e0ea8a3c957b 0x18d43188e510b9a 0x396e1c489c09cb3)) (q (w 0x18cc31b8c4f125d 0x39441cc8c4f870a 0x1c7a72ecabd058e 0x146c47c4e5f8ada) (w 0x396672c89131cba 0xb1c72ece47073d 0x18dc38f856d120e 0xb1c2958abd0c66)))) (q (q (q (w 0x13dc195452b925e 0x388c1ce4e61968a 0xb1c6ff8e091052 0x1dec65281469bff) (w 0x49c19383870722 0xa2412e832d1052 0x22bc113862703aa 0x15b42c78906994b)) (q (w 0xe44497871f0aa6 0x38263198637070a 0xcb40ac830904b9 0x68c08e81271052) (w 0xb8c163839d064e 0x22bc47c852b1bfe 0x133c27c43099cb2 0x108c3d4855307a2))) (q (q (w 0x24bc24c847b0e3e 0xe141c38e090efe 0xecc22d828d0612 0x18dc65285b90b6e) (w 0x169c46686270c66 0x14ac6ff82e31966 0x22bc11f891d133a 0x388e47c8abd1cb2)) (q (w 0x94c59280930f1d 0xd5c6ff82f11c46 0x396445788f90a56 0x23c6d588289c47) (w 0x2c9418d878f01ea 0x2c9603582530492 0xa343bb847b158d 0xc242db83871c12))))) (q (q (q (q (w 0x23a46be8b25194a 0xb8c1788cb31c46 0x23e429583571bfe 0x26742d38abd0c4e) (w 0x8fc48e8e59115e 0xa2414685b68613 0x20a419681608a57 0x20a24cec1a3034e)) (q (w 0x21240d3899d026a 0xb1c627839d115e 0x26761848e59157a 0x69c403809f1051) (w 0x313c1ce88490356 0xb1c55e8309133a 0x313c35f892e8613 0x18dc35f8bba933b))) (q (q (w 0xd943c04abd8c66 0xba45c34b2586b2 0x6d41ce4bbb85ce 0x13243958686989f) (w 0x244a652c6310c66 0x1afc2e688f9168e 0x4b26ffc6350c62 0xbb42ee873b07ae)) (q (w 0xe1419583250d36 0x4b611f891d119a 0x23e257fc3d715fd 0x1c7c2a98aff0af2) (w 0x1e40408dff025a 0x8c411a81d500e6 0xb1c3198637041e 0x24bc11f891d112e)))) (q (q (q (w 0x26747244dff8612 0x1d240424e09858e 0xcac0da812b010b 0x4ac5904749873a) (w 0xa241cf4b2187be 0x299c042877b036a 0x1d241c383891642 0x189c70488f91b7e)) (q (w 0x247406282c7119a 0x2122042c029047e 0x21411a47499ac6 0x225c6ff82c70462) (w 0xb844978ca5120e 0x83c13b82730612 0xc2444b823f123a 0x1cc03c812c8613))) (q (q (w 0x2474163820f1c32 0x83c57f412d847e 0x1afc2a988f9194b 0x18cc31b87170e36) (w 0xe14627812c9bff 0x8fc48e82c71bfe 0x38640428230825b 0x89c170812d041e)) (q (w 0x2474163827704e6 0xb1c7254085847e 0xc4c1ab8e5c825b 0x1afc47c851b115e) (w 0x244c09687170d4e 0xb1c31986370c36 0x21444b82550496 0x2c2c457412d8612))))))) (q (q (q (q (q (q (w 0xc8c41483991ca2 0xf5c57f84ff024e 0x1a9c35f855311f2 0x18cc31b87170e36) (w 0x146e11f891d058e 0xe141ce81b714e9 0xb1c09688e90a36 0x21444b82550496)) (q (w 0x21618486850612 0x397a096c76b0ef5 0x1a14184424b870a 0xc261c28d5484ab) (w 0x390c495451b8c66 0x146c16386311c3a 0x216042890704aa 0x95635b856d0e29))) (q (q (w 0xcaa189c6a70625 0x2144974a75841e 0x37fe0408236810b 0x90602d82410445) (w 0x8946c5c0671b15 0x1afc11f808504ee 0x90c11c4e0989aa 0x2d1c48982210473)) (q (w 0x81c31a863104ee 0x90e11f891d010a 0x21431a86310471 0x382412188f88473) (w 0x212121c92f11d2 0x88613b823f0442 0x81c5a283d116d9 0x21412182770482)))) (q (q (q (w 0x8e4489823f123a 0x1e043ef42418442 0xac4704c6590487 0xe7c1ce833f0a56) (w 0xb1c3138807036e 0x2d1457c847f0b4e 0x8e44898241120e 0x81c11f891d0442)) (q (w 0x21611082df010a 0xe7a110c06707f5 0x391c2c5423985f2 0x9060ee8c2c847f) (w 0x956319863704a9 0x18c431980850d11 0xda451e42f98e4e 0xbe617c892e88ff))) (q (q (w 0x2cf2295c1d50601 0x1a646be4af9841e 0x187c44b4e23926e 0x353c47c4e4385f2) (w 0x181448e8b0f1c86 0x270c17c86111226 0x77c1dc85b8961f 0x2c3c393892e9c87)) (q (w 0x2a262a98a88961f 0x22ba12ac72904a9 0x2a246364e499c2e 0x214318868d0932) (w 0x18cc58786cb0d92 0x9544834a8985f2 0x392212ac92f1512 0x247412a88290662))))) (q (q (q (q (w 0xe1430f8605112e 0x1b2c364892f0e2e 0x18cc31b82f9161e 0xbe603083fa84ab) (w 0x23e2544ce0d0b21 0x1f455e840d07ae 0x112422188070996 0x364a221c8e90932)) (q (w 0x3e465b44cb870a 0x7542e84abd8202 0x31b608f8146961f 0x16d25fcc08117f1) (w 0xbea2d8c5b90b62 0xbac1924e0d85ce 0x392e08e84fa9c93 0x1afc47c8bd31bf9))) (q (q (w 0xe14154871f0d4a 0x18dc1b4839f0736 0x20a446686270c66 0x9541f088f897a7) (w 0x6d454443e18dda 0x10d272cc8291bfb 0x396272ec3db005e 0x18c4319868b0932)) (q (w 0x32441694e59810a 0x2f4c3be85530f0a 0x30c46fb852f0a62 0x244c2d384391946) (w 0x233431382270c2a 0xda41cf839b0552 0x2f4a72fc829036a 0x163c2c885530a5e)))) (q (q (q (w 0x38b25e9c829036a 0x1e6c1de4e2d870a 0x4942058e638e8a 0x128471688f907ae) (w 0x52c0a680db17a6 0x189404085ad152a 0xda41cd8e5f112e 0x17540da8401119a)) (q (w 0x1df25e9c2551052 0xabc32c87d919f6 0x30c41f08b471b4e 0x185448985a71946) (w 0x22bc0da88cd0c4e 0x103c29d8e5c87c3 0x204466859114aa 0x1d6c608810a9c5b))) (q (q (w 0x189c298853b0f56 0x1f545da475b919a 0xb244e087810db2 0x154c38f8385073a) (w 0x1d6c2c58cfd183e 0x189c31986370d7e 0x49c47c475b919a 0x38b4250849b0eb6)) (q (w 0x16b40a5814d01b6 0xf8444b86250102 0x10042ea8e5917a6 0x15fc39a8829036a) (w 0xe6a1f0c2550dda 0x34241fc899d1c7e 0x112431986091a1a 0x1af40da84010c6a)))))) (q (q (q (q (q (w 0x343424c8bf88eb7 0x18d431886330d16 0xc8c1cd4bd3810a 0x2040a583691402) (w 0x22bc09380e097f3 0x17f44898bf91823 0x225c040814b17a6 0x1cd41f0891d0eb6)) (q (w 0x954376857f036a 0x31343a143e19052 0x2f4e21c87c28eb7 0x17725fcc7410f9d) (w 0xb3411b4b87970e 0x2ffc2544e2d83b2 0x3916722890697ff 0x37f448343e187c2))) (q (q (w 0x1a2c24c8e598986 0x21431886330c42 0x36d45214e5d91d2 0x30440da814b189a) (w 0x304648981b50296 0x1bdc2aa83691c69 0x300436c85310b16 0x30946188c1100f6)) (q (w 0x1a2c30989130b4e 0x189c3198dfd0932 0x23a404288cd0c62 0x181c7204c11836a) (w 0x1cd4608891d0d7a 0x18d413b86330afe 0x225c47482550dda 0xf7c5a242559cba)))) (q (q (q (w 0x95472242118422 0x201a12ac82907c2 0x6d40d889070992 0x126472c88e887c3) (w 0x21431886330d1a 0xb4428d839c9823 0xf842648807125e 0x21431886330d1a)) (q (w 0x14dc23e87aa9b6b 0x241c2c8858f0a62 0x36c0178a671b6a 0x103c0a5814d00a6) (w 0x189c6088a550102 0x1a341f08499119a 0x295604286310c66 0x18842648443125d))) (q (q (w 0x295444b8609123a 0x18cc04286890d1a 0x2a2448344438c62 0x1a3424c83e10886) (w 0x214318863304aa 0x11642c842559052 0x24ba221c4a1081e 0x295612a892b0e46)) (q (w 0x9544958e1d125d 0x38e2544c63114aa 0x2a2448385910a5e 0x2954346849907c2) (w 0x20a404286310c66 0x164212ac2551256 0xf8625083b5188a 0x1c4414c73b0f09))))) (q (q (q (q (w 0x299a52ac2d300ee 0x282a544c77b041a 0x13445334c118c62 0x1b6428986f2988b) (w 0x48409287449b6b 0x1b6c1b086f49bfb 0x38d61c2871a9c3b 0x38da71cc3b50811)) (q (w 0x38de093804f009a 0x32b2720c7770ee1 0x390410b4cad88f2 0x201c0d5839a9c8b) (w 0x4ac0148a669cb3 0x39766df8231046a 0x58a72fc11704a9 0x6f412a4e658076))) (q (q (w 0x1cac26485e49ccf 0x8d411182d1100e 0x18c413b806b00b6 0x88e44b8207010a) (w 0x247457584190be5 0x28440382d11c32 0x9ec43c863304e6 0x106603582550c6a)) (q (w 0x8cc2058af71225 0x247410783d7168e 0x10644748e0f0bf6 0x18d431884490c66) (w 0x8ca20cc06b09e2 0x247410783811756 0x88c20c86a70d7a 0x397c13d827300d6)))) (q (q (q (w 0x9540ad88971822 0xfe2111ce671cbe 0x17ec2f980650c0e 0x179631a84490c66) (w 0x2474107824b0655 0x13c431986370bca 0xdbc50d424b823a 0x14bc10788490652)) (q (w 0x1a9435e84e9123a 0x88c08e8e3d0496 0x24ac72f8277112e 0x88e483892f1822) (w 0x15f404c8b6b0f1d 0x88c1968cd902c6 0x241c12a8e5f1cce 0x132428d8e588447))) (q (q (w 0xda4424872b0d1a 0x18c43198c111256 0x22bc4978907010a 0x257412a42238446) (w 0x88e497822311f2 0x201a125c28105f5 0x1264263858f036e 0x1796345851b8446)) (q (w 0x1792483ce470445 0x21431886330c42 0xbec0ee8d968bcb 0x83c6df491385ca) (w 0x75c57bc91d0006 0xbec489802d03ba 0xb94466862713fa 0x2eae0948b729227)))))))) (q (q (q (q (q (q (q (w 0x30462f88d0907f1 0x21246cbc1af0b21 0x1a3438384990a5e 0x18c431986370e46) (w 0x88c4978849810a 0x18cc28d8c209c1f 0x88a610c0850c62 0xa2c3e147498e92)) (q (w 0x386411886f90052 0x233431383930b06 0x83c1c483870446 0x38f62a98e53123a) (w 0x14dc2c884550df1 0x36fc71e8def0f52 0x394c48e820f1642 0x1d242a985570aaa))) (q (q (w 0x1d2611188cd0c4e 0x18471ec68301a9 0x2bac2f9841907f2 0x9ec43c863304e6) (w 0x13c404286350892 0x38f2139c92f0d7a 0x87c02d8d0900be 0x9dc35e8c2104e6)) (q (w 0x17e44b892f010a 0xcac474811d1409 0x17c48e820f15fe 0xe6c0d18e5f04aa) (w 0x1d241cc82d1100e 0xcc3a1405f912e 0x4a40838229045a 0x117c3af83251a9a)))) (q (q (q (w 0x270434b894f08b6 0x21b437b86f90f6e 0x155c2aa8583183e 0x95409e88cd0c4e) (w 0xb241668e0f1256 0x88c1cd81af0732 0x17ec17589bc820f 0xf4c48e89c10d7a)) (q (w 0x14c46d483d107ae 0x1624474852f0a6e 0x17c34684990a36 0xe6416682c9020e) (w 0x18c431386330e92 0x24bc04288cd0c6a 0x225c707892b1cbe 0x24ac71f88af0446))) (q (q (w 0x15544e0405f9c1e 0x9ce4248222820f 0x98412b86090449 0x4cc3c781f304f7) (w 0x9dc04f81cb025e 0x21612a832d010a 0x163c2f284a511d1 0x14dc63542778446)) (q (w 0xb3c1c389c08833 0x189c1cf839b0552 0xb2c3e0445f919a 0x117c1ae836d0f02) (w 0x155c2aa84190876 0x241c042880704ee 0x17c139892b1cbe 0x24bc11188cd0c4e))))) (q (q (q (q (w 0x2eac474405f915e 0xe243bd89130006 0x76c0ee81d7070e 0x233431382fb0732) (w 0x99a042c05f05ca 0x4ac5334267870a 0x9de6df8c9904e7 0x28ac22fc3870ef5)) (q (w 0x75c164822904ee 0x189c17d808503b6 0x394402f82e5119a 0x2bda042c05f112e) (w 0x189c1c383891ca6 0x8a45154277919a 0x7740eb82770732 0x9de17282fb03b6))) (q (q (w 0xda449587230e11 0x2142a9827706ae 0x24bc3188637112e 0x1d64082408580be) (w 0x1af460842778e6e 0x18d422486330c12 0xa040db82d28893 0x1cec1cc839b0f0a)) (q (w 0x8544a181290646 0x112448e8cb315fe 0xbec01685e511d2 0x24bc27888cd05fa) (w 0x214113805f05ca 0x112602f8e510446 0x7a228dc2151641 0x1dec29b876b1bee)))) (q (q (q (w 0x88c46686271382 0x35142c1839e8bcb 0x1c8c49585e50502 0xe141c383890e36) (w 0x88c2a982e50c66 0x4a441482d28bcb 0xa9c14081b70256 0xe641cd8a2b064e)) (q (w 0xbf417d802d0bca 0x17c172892f119a 0x15542ab8085044e 0x17c72882230892) (w 0xab415885da80bf 0x2674483839a810b 0xbea224c05f11f2 0xb941cc8a2b0452))) (q (q (w 0x2ac297823e8bcb 0x88c02f88f904aa 0x88e2248e51115e 0x3c211fc4990841) (w 0x1840cc4449836e 0x13544ad892e8c4f 0x88c2a9805f11f2 0x95402f88f9026a)) (q (w 0x13c02a823480bf 0x4ac3a2422387c6 0x18c63928b8884ab 0x1d14319c3df09f9) (w 0x145c34f46359bfa 0x18de0df880c8a2f 0x22723a4c56d1a01 0x1cac38d478f8e56)))))) (q (q (q (q (q (w 0x201e31e86f48f83 0x1bd2414c0550465 0x175c34f48498db6 0x225e36f884e90f3) (w 0x370411a48af998a 0xd9c18048cd8466 0xd940f1830091d3 0x201e1b6880691f3)) (q (w 0x181c483c4c3083d 0x247604887e29227 0x2f62495c55f1a29 0x18b434f492f804e) (w 0x181c688499d8c5e 0x75c1b28300937b 0x1a605d806895d7 0x17f432d85a91a19))) (q (q (w 0x190c30985d295ef 0x2eae1b08e0c9643 0x1dea5ecc7050ba1 0xacc3bd4c118712) (w 0xace175831f0642 0x1bca18fc3430d3d 0x1d4c45943438d2e 0x31ae45a88a91843)) (q (w 0x2d6a684c9bd1241 0x190c4dd83570a56 0x20a602788288a57 0x13f4028804b0465) (w 0xf460248299052 0x75c1b88300980b 0x37de09484fc9b83 0x1af42d4865b1c21)))) (q (q (q (w 0x383e35485ca9c1b 0x384635e866919ed 0x2e7271ec5fd0b95 0xac1194b9d8252) (w 0x38fe6df87450062 0xf8a328c65103fd 0x5d41cd4e47841e 0x16a471e4e5182f2)) (q (w 0x9f602f827c9c7b 0x29324f8c05f13e1 0x17c5ac4a4d80be 0x274602f89d096b3) (w 0x2d72519c05f1465 0x17c00b4b5d80be 0x7602f801c802f 0x2cba010c05f0041))) (q (q (w 0x17c4fb4b2f80be 0x315e02f8c5693ef 0x1e3262ac05f18a9 0x17c696478d80be) (w 0x349602f8d249a5b 0x310a6e9c05f1ba5 0x17c53b4c4380be 0x29de5ea892880bf)) (q (w 0x21ca729c28b03d5 0x73c43788831c1a 0x397e09787e29cb3 0x2f7a733ce0d1049) (w 0x5c41d4bdf8db6 0x39ae1c4877e9cd3 0x1f8a736c65b1a19 0x12ac5e44e6f8042))))) (q (q (q (q (w 0x743f44e71896e 0x3982739c0170042 0x2e4c10786551c6a 0x39d63048d109c6b) (w 0xe9a73bc3d109f9 0x39a273cc0a50c42 0x1f5a73dc021003a 0x2d7273ec0170042)) (q (w 0xe3468c4e7f98ba 0xc54741ca331d03 0x1b7c1f28e7f0d4e 0x3a1e1c6827c9d0b) (w 0x1a9c0f68d6516b9 0x1be2744c3150636 0x1a5c17d4e8b86d2 0x5c00e8e6e9d1b))) (q (q (w 0x379c14083989cdf 0xd943bf4e8f85f6 0xdbc41a4e9186b2 0x3a5674686f69d27) (w 0x3a1274bc0a516d9 0xf6427e4e998e46 0x7440e683169d37 0x371a742ce851d3b)) (q (w 0x1c6a6e3c6bd071a 0x4ac74d4e9f8caa 0x3a860de88409d37 0x33e2751c1bb0fdd) (w 0x3a0c3c54ea58c42 0x1b40a54e838e46 0xb5c16d827c80db 0x3aa63b381e89d4f)))) (q (q (q (w 0x5342c7806b047d 0x3aae2468714847f 0x28cc75386630d19 0x1c1c384846306f2) (w 0x8a756c6df0c92 0x3abe00b8021003a 0x3ab474185730af6 0x37aa758c8330e46)) (q (w 0x3ab4759c5730af6 0x3a1643587231d0a 0x3ab626186210d1d 0x85a73ec01d1cf9) (w 0x36fc5ce8eb5855a 0x3ae614582fa9d6f 0x3aee39884b10b3d 0x331430a86431c1d))) (q (q (w 0x114e22984089c1f 0x25c275ec2e51339 0x3afe20088ab16e2 0x1cfa760c27f1381) (w 0x4cc46a4ec383e2 0x197c2f94ec5825e 0x29e60db8a789d8f 0x3b2631082d704c1)) (q (w 0x3b2e16b821904bd 0xb02766c127028d 0x199434642c182d6 0x3b3e519870505ae) (w 0x1c6a768c57311b9 0x15b43e04ed38ae6 0x3b563988cc48f83 0x3b5e32186150b99))))))) (q (q (q (q (q (q (w 0x32ec596873f04f9 0x97413082b51466 0x23c099896e8e7f 0x32ee39986d4965b) (w 0x23c3f24ed98c3e 0x26404787e29db7 0x3b7e5338e009dbb 0x1cfe0fa89d70e7d)) (q (w 0x187c4ebc72d0da9 0x34c635c8d309dc3 0x2752771c1a7028d 0x9f24eac6b70e42) (w 0xc5418d82ef03da 0x3b9e10985da9dcb 0x2532032c0650c4d 0x317c5ae46278362))) (q (q (w 0x26404783b098bf 0x2b6c30a873f1dae 0x1af467b4adb83ea 0xf042e94ee98cce) (w 0x15a446e4eeb8c8a 0x16a476b4eed8abe 0x3b462bd8ed09ddf 0x198c12f82bb0e35)) (q (w 0x3a241bc8a331d4e 0xe2c7534e89865a 0x1b3e35b86ce9de3 0xffa72fc1331cbd) (w 0x3bce21284290906 0x1f9277ac6a30b9d 0x396a77bc133025e 0xad41124e5b870e)))) (q (q (q (w 0x3bee130825d1df3 0x18fa77ec6190da5 0x27c473c4bf997f2 0x23724f8c4c31d2e) (w 0x12f42d14e798962 0x3b661998ed89d2f 0x38024c7c333131d 0xf746f64eff8ee6)) (q (w 0x8543e14ded87be 0x3c0e05f80d49e03 0xbf417f836503d1 0x4b609681e89e0b) (w 0x23723b4c7690e95 0xe243e14487890e 0xe1c7354f07870e 0x19a41c68a909cd7))) (q (q (w 0xa41804f098d7a 0x3c360ea85ce9e17 0x18ca787c1cd1dad 0x129459c46338256) (w 0x1814308890e9673 0x1c5c2488b889e23 0x6cc5344f138dbe 0x233e6e088ce94d3)) (q (w 0x20e6180883910bd 0x34a42fc65d0be9 0x19743474f158532 0x172c32885ce9e2f) (w 0xf1c0fe85ce8ca3 0x3c6603185f6878f 0x3bba334c6690be5 0x1ec0044eef83ea))))) (q (q (q (q (w 0x5c00e87e09e37 0xfa442f4f1d8042 0x9f402f866890bf 0xf04520405f8d7a) (w 0x29062568f168cd3 0x2f2278bc0250e75 0x9f278fc65b0cba 0xa443444f218716)) (q (w 0xb645734f238c96 0x29be32e8a6e95cf 0x2f22792c2b50d11 0xafc7924f278c92) (w 0xba41738b869e4b 0xe2c7434b878d36 0x33962fe8ce49d0f 0x163a794c4ab1b1d))) (q (q (w 0x15ec78e4f2b893e 0x15cc73e4f2d8ae6 0x3cc61c28af49e5f 0x2afa799c06f0295) (w 0x15cc7394f35836a 0x3ce617389c09e6f 0xbea79dc34706f9 0x1cc11a4f3d83ae)) (q (w 0x2ece01f8bb280e7 0x217a775c6131dd5 0x1164605485f8c0e 0x115e39284569e7f) (w 0x1d2243ac73110e9 0x74c7874749837e 0x29be3038a6e9e1f 0xb023d2c3a50f49)))) (q (q (q (w 0xcb456d42c18032 0x3b966378ee495b7 0x37b270ac3a51c29 0x84c53d4ded874a) (w 0x3ade0038eb694f7 0x171468289a7079d 0x1a9427384690daa 0x1b44350854b0e0e)) (q (w 0x69c55f45c58e5e 0x2e247088d2c934f 0x154c69488149c23 0x2a6c0bf8331070a) (w 0x20c639086df1062 0x27da7a0c5731a29 0x21bc1c68f438716 0x15142cc4f458dbe))) (q (q (w 0x6f460d4f478ac2 0x3b5e0fa8ed69837 0x3d260d8807d0299 0x3d2e47786171231) (w 0x1c6a7a6c3851c2d 0x13d633084f51de2 0x109a778c6131321 0x15b47414f4f8122)) (q (w 0x3c247a18a9a9ea3 0x266a7a9c7230dbe 0x76c17f4bbd977a 0x290415a821e85ff) (w 0x203a42fc60710be 0x3d560d78a41836a 0x108e0a5806b0845 0x1984331844d16b9)))))) (q (q (q (q (q (w 0x3d5e39086b7145a 0x39fc5198bcd1e59 0x1c8435b86df1aca 0xaec7064bcd87ca) (w 0x847344f599536 0x15a4597c55f165e 0x3d6e5198ee49cd3 0x33927aec6a11d8d)) (q (w 0x17a689c5a91a26 0x14b27afcea7148e 0x6f44f84f6182da 0x28cc5d6827c93e3) (w 0x3d8e0d3884e975b 0x74c441865b1665 0x5c1d84b33839e 0x20e27b2c01d0042))) (q (q (w 0xd9c427483983ba 0xc040f288c89ecf 0x1cbc36648f991f2 0x3dae0d3884a9ed3) (w 0x20f27b6c367101d 0x344c36e4f6f86ce 0x39f27b8c5fd0c86 0x203a7b9c5470a9e)) (q (w 0x13ba0d6c7ed035a 0xf345568f758082 0x1b7c5b289589eef 0x3de61ac87b696cb) (w 0x3dee39887231219 0x15ac7bec0bf033d 0x16a43008a169eff 0x193c1e485d09f03)))) (q (q (q (w 0x2f6e2a38bda8c9f 0x2ff27c1c2b704f9 0x126c6764bfd80ee 0x151c2a78eae99db) (w 0x3e1e74888f89f0b 0x3e261ad836b0efd 0xd7e1af83710efd 0x79467183b91399)) (q (w 0x273623083ce86e3 0x19245e086ab1971 0x1c942b68e109783 0x313a708c6df0d7a) (w 0xb9c17e42cb8596 0x51c1c889fc989f 0x3e2e09382e5064e 0x229c708c54b1c21))) (q (q (w 0x22d442b81271a16 0x26743bb4f8b9f16 0x85c6ed877109a2 0xa471b8289067e) (w 0xca46d589fd055a 0x1417289af1b26 0xa041cf433f824e 0x27f27c6c3650602)) (q (w 0x3e2e7c588171eda 0x4ac194805509fd 0x7401083aa9f1f 0x3e461e683c9089a) (w 0x315401083af09d9 0x3156226801d002e 0x13ea7c9c1b50735 0x11442054f95899a))))) (q (q (q (q (w 0x3cce0928f329f2f 0x75c0014f99978a 0x8e411b41d783ba 0x135c22683ac8473) (w 0xfc41e283bf09b2 0x109c21484e907d2 0x73c1d74f9b8c16 0x1abc26c85f71652)) (q (w 0x13a4277803b082a 0x105635c860b1f36 0x39da52ec35714b9 0xb940eb4e778d2a) (w 0x28c47c541d7800a 0x3e2c2658a9a9f17 0x3e6e2bd8dca9f17 0x15ec7cec54f1cf5))) (q (q (w 0x5fc62e8d2d0ae6 0x1b7c42b87231536 0x3e2c45a8c5d8d7a 0x3e762a38f9c9f3f) (w 0x33a7d0c34b06f9 0x13ea7d1c03f0076 0x3e7c4174fa5899e 0x9de00282769f4f)) (q (w 0x3ea613b802d05f5 0xbea71dc4d11c75 0x204c7084fab8d3a 0x203a708cfa71f3e) (w 0x2a6c7b68385085a 0x3e7c40b8e111042 0x124c2cd4e119f4e 0xf346e98c551596)))) (q (q (q (w 0x135c27783cb007e 0x3ec3a1449389d2 0x43c08a881a9597 0x3db605d80ce9ba7) (w 0x27f47cfc3671081 0x4ac5e34fa781ea 0xebc1d5899e978f 0x7400b8021089a)) (q (w 0x168c16a885b097a 0xb56398854b135a 0x3ebe7088fad837a 0x20e446080f51701) (w 0x3ec607a84ee9703 0x77446088650601 0x3ece081874290cb 0x190c6724fb581f6))) (q (q (w 0x3ee67d7890c9f6f 0xd7a7ddc3cf133d 0xb945084fb59f6a 0x3efe1b38a109f7b) (w 0x38ae35286a71c55 0xf0c30980c31aa1 0x80418c40c38c86 0x3f0635286a712ce)) (q (w 0x302a671c10319c5 0x139a7e1c30105d2 0x3f1e2a38fc589ae 0xfe27e4c0ff1d99) (w 0x2ccc2fd86070916 0x3f2e00d81cf03a6 0x344e32185fd1a25 0x233a7e6c69909f1))))))))) (q (q (q (q (q (q (q (q (w 0x1a327e7c0ff024a 0x51a7e8c80d096a 0x3b327e7c0ff1f9e 0x38fc3ef4fd38352) (w 0x19b42e84e3f8cb2 0x3f561c58d588cdb 0x3f5e404807d11d5 0x3a045ed8fd504f9)) (q (w 0x324c1f28ed11d06 0x135c35a4fd990f6 0x3f6e0e881d3089a 0x1a321a4c3490d69) (w 0xd227eec64b0522 0x5c00e827d075e 0x15cc2d5844d0042 0x1b7c6788a9b1ab2))) (q (q (w 0x3d5a1a4c6b71aca 0x34b47ed84470af6 0x1d4c5b2870b0692 0x1adc6b28c930dbe) (w 0x305c30886508693 0xd9c35a82e31422 0x39f41d783ab0762 0x8400b801d1f0a)) (q (w 0x1adc36f8d59089a 0x3d5e1a485471926 0xbd27cdc6611f35 0x187c3664fdf8716) (w 0xebc35a8fdf1eae 0x741d886b7089a 0x3e6c01086df002e 0x3d5e64983490a8e)))) (q (q (q (w 0x3f7e36f838d1a59 0x139a7f0c3330da1 0x3f8e3838d051936 0xb941208a451421) (w 0x3f9e1998ee09fcb 0x3fa635086a51fc5 0x331470786e11f21 0xca434e8dba9c1f)) (q (w 0x3e6c6f84feb841e 0x1adc5cc8c930692 0x33ce1988cf28693 0xd266798349105d) (w 0x214442985531cfd 0xf9435b86df1fd6 0x2f32428c349024e 0x1adc642885110c6))) (q (q (w 0x27bc418889290a3 0x2892418c127036a 0x20444394e7f8c22 0x20c45e6481183a6) (w 0x214440886b7190a 0x2a4c67848318692 0x8408d4851841e 0x13b41d988bc9527)) (q (w 0x32e245ec6ab0c72 0x2844355869b1b46 0x2e060ee854b1702 0xd5c59188bd0e15) (w 0x152c41c80f51702 0x22f600b8a929073 0x3d344814a9398aa 0x13b407a852a9703))))) (q (q (q (q (w 0x2f362af817e8a57 0x20346d1c1c105a9 0x102c040807f105e 0x23bc1eb852b0766) (w 0x1d4c45a889d1246 0x33143558cf51ee2 0x3d4c4814f718a96 0xecc2da85a71fd7)) (q (w 0x3fb6435811709da 0x20840d381270f8d 0x256431c88411fda 0x1f1c3528d648f8f) (w 0x3faa3e3c86b1466 0x35627f5c86b1a9e 0x2384256868d056e 0x151c3828deb1fd6))) (q (q (w 0x21ac51986630f8e 0x15ec51647c79926 0x3fac47081171f82 0x223c48083e50cc2) (w 0x324c3c585471bd6 0xe142a98d289f83 0xcec5c18a91145a 0x37ac3308fc11042)) (q (w 0x324c3e3878b0a8e 0x3a023e3c901111e 0x68c5474b838af6 0x3f062a589ad169a) (w 0x3eb441788131ea1 0x3d4444e4feb8a96 0x22227f6c54b10a6 0x152c7a84e9d9d3a)))) (q (q (q (w 0x3fbc77188329fdf 0x4f419d8e9d01ea 0x31643598fc09d3b 0x3d40a5808111de) (w 0x3a7442781a7028e 0x152c093833b1fda 0x2edc18b4e9d827a 0x330c359864918b2)) (q (w 0x2ede2a58b4d12aa 0x248a62cc1271dc5 0x199434385fd127e 0x13b41d98f910962) (w 0x2fbc3558cf511de 0x23bc5d681a70102 0x22bc4bc8883105e 0x1d4c2d6837b0dda))) (q (q (w 0x33d44b986e10c86 0x24fe2a58cc50d56 0x1ec27f6c4cf126d 0x240c6f585a709ae) (w 0x3e9c7ef8a9b1ab2 0x256431c8c9310d6 0x3a123d8c901114e 0x1ec4742c117065a)) (q (w 0x19646d388e08f63 0x1cec34487d90c42 0x240c10a82130c96 0x5fc5158ea704fa) (w 0x35642bd83850716 0x27f408180fb1706 0x11d436f886b117e 0x229c1b3890d0cc2)))))) (q (q (q (q (q (w 0x151c4208deb1d0a 0x243464989010f62 0x208456982fc8f63 0xb9436f870b06ae) (w 0x36844a44ad3914e 0x51c07a84e9099a 0x210433181a7024e 0x21ac5b28ad3175a)) (q (w 0x3f244534ad39042 0x12140bf4da1834e 0x91c616868f1206 0x18e418c81d5049e) (w 0x3d6c4fb899b05de 0x51c07a8b831466 0x21ac09381a70dbe 0x153c6f542478cc2))) (q (q (w 0x3e9e707824f8a8e 0x3b0c7538b9b04f9 0x185432186a90dc6 0x6960d2894c9737) (w 0x152c4d28f271645 0x25543248c54929b 0xd5c3b78f2790b6 0x25362a5885b129a)) (q (w 0x356c1a58e8104f9 0x24aa7f8c4d70abe 0x36c44f8882f1926 0x356a495c54b129a) (w 0x39ec1be84d70696 0x324c4d28b6506fb 0x24ae495854b116a 0x9f433184cb0e35)))) (q (q (q (w 0x135c2af8d5b0696 0x132c6cf8c548997 0x2d941be835705ca 0xdf62a58c93134a) (w 0x152c5b28ff11349 0x4f42a58c931526 0x25367d0852c8997 0x32e4385864b0ac2)) (q (w 0x27c62a586e109ae 0x182432a8da71245 0x3a9c549c8750d1a 0x192425e8cb90dc6) (w 0x246447789f11792 0x132e495854b0996 0x324c444855f1179 0x152c08b8f268dc7))) (q (q (w 0x169c6ed83289113 0x13b41d985b50d36 0x3d407e80f71c6e 0x22f609381470296) (w 0x1b8426b8cb90c72 0x236c152854b044e 0x2a4a4f8c919109e 0x27c45e48649097a)) (q (w 0x213c444882f034e 0xb5c7f7891911de 0x27c62a5837b175a 0x198c549cf471791) (w 0x130c3108ead10ea 0xdec5d682d713e2 0x3f7c38d48758a96 0x20bc40986610ad2))))) (q (q (q (q (w 0x15a479d871a93e3 0x152c4d2866116ca 0x203407f8f489e8f 0x15ac75d81bf109e) (w 0x152c7a388ef116a 0x27c62a58fad13e2 0x330c3598b75079d 0x152c4b98117065a)) (q (w 0x18d428c8b729e8f 0x1f7c3ed877d1bfa 0xee41da86590fb2 0xf5c2da8d6912e2) (w 0x23bc41789230b4e 0x3d4448c892d11b6 0x1a3434786390c12 0x2eb415282d70cca))) (q (q (w 0xed61bd84b108ea 0x3aec0c783fd092d 0x19842b4871b0d7a 0xed400d888308ae) (w 0x152c27889f11e8e 0x152c79484b1087a 0x152c6828fba876b 0x14665cd8e0e87fb)) (q (w 0x2aa24f8c20f1551 0x3a7a5cdc20f07ae 0x3934707cae5070a 0x1a942764ebb824e) (w 0x3d1e071811a9e53 0x2ae27d0c4b70b31 0x69c52f4ab9834e 0x3eee0408d9a94bf)))) (q (q (q (w 0x1c2c27483571b3d 0xff635583fc9b3f 0x1c2c64d86ab133d 0x267e18681191646) (w 0x3c9c591c4b11b1d 0x152c4cf4d8f8a96 0x3c9e22683ae933f 0xdc2774c5691dd1)) (q (w 0xdec5d64fef8202 0x3aec2a984fe9fe3 0x30424b4ebb824e 0x229a42fc85f07d2) (w 0x3ca454847c78f8e 0x1c142da8fdf0766 0x3cec6b547058c72 0x1c144ac86871ee6))) (q (q (w 0xd5c79189fd01ea 0x3c82382c85305ee 0x3dcc548cd591706 0x1c144cd870b0c96) (w 0x222c4298da70caa 0x192e36f85a71fca 0x2bfc382c3850f95 0xf5c1078e17160a)) (q (w 0x189432588e31122 0x1962325c5d50d8a 0x24dc3ec820b185e 0x302c39d8b471b4e) (w 0xc0434e80dd005e 0x18e44cd83571422 0x290c6a18c2d08b6 0x3762d381dd0422))))))) (q (q (q (q (q (q (w 0x15ec3e5c573182d 0x28441b388449a87 0x3efc73e4d6b9126 0x15ec2b98fdf1f0a) (w 0x5fc54d865b1f96 0x324c36f8d6b0d7a 0x243c6a1817e9c2f 0x1b7c27882e51c2e)) (q (w 0x20a43a14d439926 0xb9c174802f0f6e 0x284446083010d3a 0x210a3cec1dd0f3a) (w 0x192c6a14e17835e 0x1df42aa8fec8c97 0x30c41f086590fb2 0x369c1098835035e))) (q (q (w 0x144458895168e 0x3a047a143e18b4e 0x228c79686550e36 0xf846a78b9310c6) (w 0x3cda1f0cc930dbe 0x3f547394f218af6 0x3a0c740854713ee 0x1b7c43988ab1e42)) (q (w 0x3d4c62e49f79926 0x1af40bf865b1f96 0x1b7c27883e113ee 0x3ca62b98e8287c3) (w 0x3d146ac8c170a8e 0xf844378f379152 0x1b1432587c71926 0x192e250877c87c3)))) (q (q (q (w 0x22747a2cf671421 0x1e745134fbf85ca 0x3efa7eac1af06ce 0x3fce1f0891907c2) (w 0x77c1dc80790065 0x9b416c80348067 0x21140d488249feb 0x3fe60da8d9a9fef)) (q (w 0x2eb46f782a51f11 0x14bc29987a906f6 0x163c2c58dd70936 0x3e246f74bad835e) (w 0x3ff629c85909ff7 0x31847fd4fff8942 0x3ffc800c7a918c3 0x6bc5d685570aaa))) (q (q (w 0x22744968883109e 0x3fcc4778005116a 0xf861f0890d07c2 0x13a40ad84d91999) (w 0x2fc01a4bad9c06 0x4cc09783aa9fe7 0x400e7018bad09de 0x39f2802c1a9106d)) (q (w 0x3f7c6cf8d5909ae 0x401e4298c930dbe 0x20d46ac83670911 0x350c64490071ee6) (w 0x3d0a803c2e51f7e 0x3d0e36f8d591706 0x3d0c73e8f731e51 0x214c44e88851926))))) (q (q (q (q (w 0x39ec32a8ed29e53 0x3f7c4558d591726 0x22d442b8c9318ba 0x2fa471f85b49da7) (w 0x169c108820f1726 0xe141c48a9b13ee 0x45c8014e3f800a 0x68c0d7880f1066)) (q (w 0xd5c71f839b1f26 0x3b4c4ac878b0c72 0x40261ab8ad49c7f 0x8040dd8c41101a) (w 0x220c08b8e032006 0x2fcc5e28d0a9883 0x3fec620882f024e 0x213c7f881af054a))) (q (q (w 0xdec71f892d1106 0xdee79480051da6 0x162c1c2820f1cc1 0x31740d78d591156) (w 0x310645a88371cf6 0x154c0bf8e3513ed 0x3d0c7c24e358dbe 0x162c0d78e3f9066)) (q (w 0x3fea71ac52f1c6a 0x20341c484a30f52 0xf4427b8b490656 0x83c5c98b450caa) (w 0x11d40d7892d000a 0x217a5a4c5550aa6 0x154c5a489231e3e 0x6bc256858b0b22)))) (q (q (q (w 0x310471a884f1792 0xdec29785470a9e 0x169c618437b9e52 0xe7c0428f8890bf) (w 0x1ea460082d10892 0x11542da4b49835e 0x31062d38b4908a2 0xdee1f0900706f5)) (q (w 0x2eca71ac1af1069 0x35c2a38fc716ca 0x2846ac81bb182e 0x200c2638fcf1046) (w 0xe1416382c905a2 0xf841b3839b073e 0xdec44888c31222 0xf861bd88431926))) (q (q (w 0x21bc7a187cb1d05 0x324c1f08f368f97 0x24641bd8e1710de 0x3746a1437b86f6) (w 0x240444786c50f8e 0x3761bd890d06f6 0xd6069829d0069 0x2bfc49b822b1f55)) (q (w 0x2fc16380d481a7 0x34c2c2839f0376 0x12640358081105e 0x2ce4204840b101a) (w 0x34e49188ef07ae 0xe7c24c82c70d19 0x34c4bc429d8b1e 0x14ac1d983c31f22)))))) (q (q (q (q (q (w 0x16b437682f71a26 0x331437086ab0ea6 0x13b21bdc9bb06ae 0x3f421f0cb5b0622) (w 0x19941cf82c705a2 0x22bc0d783e11f22 0x25e445a88831fe2 0x1d4c32185ad0dda)) (q (w 0xd5c66286e10d56 0x35621bdc37b1376 0x3dcc41a81af1542 0x2be478e43e1913a) (w 0x6ec417452b9ce6 0x213c40680351f9e 0x198424a892d11b6 0x1a4432a86130a56))) (q (q (w 0xb2416884990d1a 0xd5c1cf8591058e 0x21147a68d58892b 0x1252295c84f1f0a) (w 0x344c1f0852b035e 0x153c2a3864306ae 0xf861bd852f05ee 0xecc0dd8f150ba1)) (q (w 0x9f47e780d3105e 0x2fc32e86650c26 0x1264406868d0d22 0x164416382c905a2) (w 0x2f240d78367073e 0x24b444188db109e 0x31244cd86a9113a 0x151c32183e1164e)))) (q (q (q (w 0x34e1bd852f0a9e 0xe6c1638385030d 0x22d473d8661073e 0xa720c3c3570c86) (w 0x28cc331839b04ce 0xd5c3218bc9089a 0x19844418a3284cf 0x2994346429d8cca)) (q (w 0xa741f0c39f058e 0x14bc321818704ce 0x34c1ab854f0a8e 0x38fc41b418786f6) (w 0x23ba133c1af109e 0x270434384a10c26 0x162c2c885550932 0x24b41f0836b06b6))) (q (q (w 0x9f4152866511b6 0x22d4336847503f6 0x1ab4441884f1792 0x2c9c624899b0d52) (w 0x14bc3218267030e 0x34c1bd854f0a8e 0x21ac7a140d381ba 0x344c5c08d58830f)) (q (w 0x266c1278187114e 0x223c06e86430ea6 0xb6413e40dd81a6 0x34c06e890c830f) (w 0x37671d827681a7 0x3e4401083b117b1 0x153c2a3801d002e 0xdee0508428853b))))) (q (q (q (q (w 0x1c2a1f0c4cd1c95 0x31bc42b449596fe 0x19b607a8fd28a57 0x13b23e3c8970e15) (w 0x1c8c44e4803822e 0x225e2bf80d31123 0x2eb22a0c7a70a81 0x23021f0c4e907c2)) (q (w 0x1e9e0ee8a111f86 0x220c47789bf07c1 0x22be03a8dfc87c3 0x9566c68e3b04a9) (w 0x1d1412a89531f1d 0x30fa12ace3b1b1a 0x37f40a3814b00de 0x25e603a8b909187))) (q (q (w 0x2d1a4ddc0751529 0x2be66208da70eaa 0x9540bc817b0065 0x24b40d7858b1bde) (w 0x2df41f88f4e8067 0xcc4778e030c0e 0x10ec3ec8af91246 0x14bc6eb877d0f52)) (q (w 0x163c24c858b0a66 0x147ea88b5035e 0x25ca019c883125a 0xcc23b84f9099a) (w 0x163c0028fd5116a 0x1c8c0d7858b0a5e 0xce44b857f01a6 0x34c0bcc723109d)))) (q (q (q (w 0xce0198af98afe 0x6bc00285392001 0x6bc8004b5b925a 0x13f25bfc005125a) (w 0x248c08e86070cf6 0x310434c80a1140a 0x128440685b511de 0x2dfc251845508a2)) (q (w 0x26fc5ad85910932 0x15fc0698723125a 0x6bc01985550aae 0x5e444b80051faa) (w 0x10ea019c57f01a6 0x30e432041799186 0x13fc6fe879b0faa 0x5e423b849b09f2))) (q (q (w 0x24b4417853312f2 0x36346eb858b0b1e 0x204253467b835e 0x37f42c88a690296) (w 0x1de421d81790f66 0x129e05e8ff482f3 0x1c0451982d90b81 0x181c0ea866d17e2)) (q (w 0x1144491880d0b7a 0x310424c84a308aa 0x14e47ff859111de 0x25e47ea88b502f2) (w 0x20bc46d892d1106 0x1c8c33d85570aaa 0x15fc06986c50dda 0x2be40d78033112e)))))))) (q (q (q (q (q (q (q (w 0xdac166839e8067 0x34c391891882f3 0x1a2a019c0330afe 0x18d43d245c18caa) (w 0x51c0a580f700de 0x1be4bc8dfd09fa 0x82c32c46358876 0x19b63a980328417)) (q (w 0x24b43d48c611139 0x126c336c66d0cf7 0x142c5858f0a66 0x155433647019ffe) (w 0x3ffc00287010aae 0x1554391867a8cdb 0x14bc2c8858b0936 0x15fc0698fff0cda))) (q (q (w 0x14cc2c5466d800a 0x23ba380c5550cf7 0x34c33687798e46 0x23a44df466d8afe) (w 0x2c8406181d501ea 0x34c33687230786 0x34a336c0330afe 0x213a3d2c57f0e46)) (q (w 0x1de2336c7a50cda 0x2244417897919da 0x163c3808723125a 0x2d223bccd8d1bae) (w 0x16942d489231862 0x184c448892d0b96 0x10041e187230c86 0x163c6eb8d8d0ef2)))) (q (q (q (w 0x19b4019857f01a6 0x37f40a547798e02 0x3ffc04089790876 0x23bc46d882f125a) (w 0x155c38087231122 0x18d46228e008f4b 0x82a31ac9790aae 0x1d142ec85dd0fbe)) (q (w 0x108a3d9c4d109e6 0x1772211c3d109ee 0x1f7c21185d90416 0x164424c87b300de) (w 0x248c67386350a72 0x7544bc85a50b52 0x236c417892d0b96 0x190c3098b211122))) (q (q (w 0x10042ab87010e46 0x135c7b0406f8f4a 0x1e941e1806e8417 0xcc2bf80d30ef2) (w 0x213a019caf90cda 0x1c8c019806f835e 0x1f82019c57f01a6 0x18ac0e34423812a)) (q (w 0x84c34c84cf1afa 0x27f227bcaff126e 0xdc20bbc17702ea 0xb4c51343718206) (w 0x10ec3c3826504d2 0x375c71d825514ce 0x3e3c2c784a50936 0x9a62c5853305ca))))) (q (q (q (q (w 0x9a431ac10313f5 0x19b67d489fc84d3 0x213c36f870b06ae 0x89c1728f8f04d2) (w 0x38ec09e80050066 0x3fc23bcc58b0a5e 0x18247848c5d1666 0x6ec0e247a593ee)) (q (w 0x220c4068ff1013e 0x13dc3bc87a5116a 0x14019849b094a 0x14bc2c784991bae) (w 0x59c3bf47798b16 0xa041c387431bce 0xe6c79f802d0552 0xb944fe82fb073e))) (q (q (w 0xd5c1b387c682cf 0x89c1728f8f02ce 0x14bc71d80050066 0x3b2c5be41678b16) (w 0xcb405286211c06 0x3cb474147b39fe2 0x22a23e3c8a310c6 0x133434c89730b6a)) (q (w 0x109c1d983d109f2 0x1f1c05286210852 0x16d664989590c72 0x22d444187b311dd) (w 0xcc3bc81670b6a 0x162c297858f0932 0x16d61968f5a82cf 0x213c13488b5137e)))) (q (q (q (w 0x203404f81bb038a 0x140198227094a 0x1c8c441858f0932 0x79439b41c582ce) (w 0x25cc2dc87cf116a 0x4ac26686990c82 0xecc1e884ff09f2 0x2943108429084e)) (q (w 0x1c8c48c81c511de 0x375c24c852f02ce 0xcc376858f0b16 0x9da0b3ce3b000a) (w 0x27f417d802d035e 0x1b7c172870b06ae 0x65e05f8196838b 0x12940d78f850fde))) (q (q (w 0x71429785890932 0x68c71d813d0066 0x1c8c1728f8f02ce 0x13da134c16700de) (w 0xf5c6d484a10936 0x6bc13389a90f4a 0x59c002803300de 0x1c8c037426984d2)) (q (w 0x9a60b3826909ef 0x1fbc41e84ad032d 0x4f401981c51f0a 0x6dc03781c58346) (w 0x9a40b38e3b035e 0x15f2320c2e51f1e 0x1f1c3bcc837065a 0x324c0d782671352)))))) (q (q (q (q (q (w 0xf823d2c1a30066 0x13dc32087a504ce 0x59e0b381a304d2 0x10ec12a86351169) (w 0x1456d8753125a 0x375c24d852f0a66 0x59c019858f0b16 0x1d4c4274255835e)) (q (w 0x14bc0b3825504cf 0x1c8c34742698b16 0x213c25a866105be 0x18541338f850fde) (w 0x9540b38033036e 0x180c39f425584d2 0x20dc422809f065a 0x186c21442678fde))) (q (q (w 0x23ba134c3c3014a 0x126429782690ea6 0x59c019858f0b16 0x20f21f0c1af04aa) (w 0xcc2c7849904d2 0x3f1c2578eae89ef 0x1fbc1e182690976 0x13dc0db8269907a)) (q (w 0x9540b3803307c2 0x956094827282cf 0x2e2462a86a51299 0x27f41c280f51ab2) (w 0x1e2c5b283570736 0xbdc36f87231926 0x1ea4735839a84e7 0x213c1f0cfff06ce)))) (q (q (q (w 0x9cc49689190bde 0x10042aa85570aa6 0x9ce002816705ca 0x12ee3158da71235) (w 0x1fbc7c28ea3032d 0x356425d8c16832f 0x24b436f872302fe 0xe241c382811382)) (q (w 0xd9c1cd82fb070a 0x12842528197144e 0x151c2a785910932 0x1401982730a5e) (w 0x59c2aa85570aa6 0xe1c722419785ca 0x9ce4ab83290712 0x22a227bc1170b69))) (q (q (w 0x19544fb8da70f96 0xd5c1cd83850e36 0x324c36f817f0f16 0xabc56345b58e46) (w 0x369c5a386418efa 0x13dc454473f8976 0x3a044fb873f10de 0x16d429785910942)) (q (w 0x1436f872302fe 0x2c0404f880c89ef 0x369c7358923059e 0x3e2432c839f0736) (w 0x3ffc3be87a90fb2 0xcb47ad884f054a 0x22d44df89191106 0x1401984f7125a))))) (q (q (q (q (w 0x59c2aa85570aa6 0x34ec1cf4197832e 0x2c9c29783570b22 0x190c36f87530e46) (w 0xd9c12583e089ef 0x24b442782e5144e 0x14019861509ee 0x65c0b385550aae)) (q (w 0x102401583bc8497 0x13dc45a43e1881a 0x65c125861515b6 0x185427b41978066) (w 0xf843ca8e008497 0xf5c71c873e89ef 0x1e960d788448b6b 0x5fc3d285b51c2d))) (q (q (w 0x155c2a980050e46 0x59c0cb85850aaa 0x13446fb45b58dbe 0xf5c28d82770f67) (w 0x1d2c3d9873a8f8f 0x1da478247b38106 0x103401587c70106 0xb941eb851b0812)) (q (w 0x1c8c0bf87a48107 0x6dc04187698dbe 0x4f40198227035e 0x59c0cb85850aa6) (w 0x1eca041c5b50b5a 0x146c204840d0056 0x99c3d2c00507ae 0x16d404181af036e)))) (q (q (q (w 0x161409e8033044e 0x17ea041c167032e 0x1bc0cb42678d52 0x1a9443e406f8106) (w 0x1e2c1ab8d9f0736 0x20e17286df0e46 0xe241c382810f01 0x14e41cd82fb0876)) (q (w 0x65e1728a2706ce 0x7400b86a50ec5 0x35645c4844d0042 0x27f41cd80f5070a) (w 0x13d22dac7231926 0x3dbc7c288330c42 0x20c2a385b506ce 0x59c2a980330e46))) (q (q (w 0x128c2df408380de 0x385a2dacddf0eee 0x1a7c3d6826b0bde 0x3af427e83870bae) (w 0x13440948dbf173a 0x6bc2aa86ed038a 0x1da4659851b036e 0x154c041806f0e46)) (q (w 0xcc13482e502ce 0x20c0db81af00de 0x26d41968e988107 0x31aa0e2c8631146) (w 0x109c4b983d112e2 0x2e2432a86710d4a 0xd5c1cd83850e36 0x1c8c376878b12b2))))))) (q (q (q (q (w 0x3a2427a8e7a84d3 0x9ae31080a50e46 0x9ac42b832d13bd 0x164424c842909ca) (w 0x1884134852f0a8e 0x324c4fb81c5014a 0xcc36f872302fe 0x20c03781670aa6)) (q (w 0x26a43bc883c838b 0x20c0e281a3035e 0x16d2041c06f0066 0x16441c483870502) (w 0xd9c0cb839b05f6 0x65e0d782e5144e 0x4cc3f281f31d91 0xcb47ad815f025e))) (q (q (w 0x213c0cb88b5137e 0x24b44778883014a 0x1401982270106 0x1bc0b385550aae) (w 0x20e1eb8eba80df 0x59e08080f90e89 0x38042c7840509fd 0x14cc61f41979ffe)) (q (w 0x162c6eb84ff08ee 0x128c7fe41c58b1e 0x65c04381c51c02 0x3dc533873b0e96) (w 0x146c3e14197804e 0x3ec1c483870502 0xe6c17d8827104a 0x18d41b38fc913fa)))) (q (w 0xb9400281af144e 0x9a62578f02838b 0xbdc70881c5101d 0x133c21b426b80de) (w 0x10de2c7858b09f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,144296340689158281091032394228289358675972),(2,67),(4,130618134431408136),(5,125908847091913),(6,609136020754357694537387278470),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,80273342496796),(25,1139503072822435927),(26,62871669742819887916654734),(33,7342691439533838475398),(47,631419546256495266526410383522),(50,999908529421893767),(52,7305658333200229924999),(54,144128933447737351),(55,1139494826485227607),(57,328789163828887559),(65,9445881440274957803545),(66,56631426015279),(83,283148828649031044570458329201318871220356),(85,120960708944025),(86,1108007568822427798),(90,9187550532977523703905),(97,139103590490260),(99,68723033743380),(101,140754468610253),(102,50781046356990708696547462),(105,9445872499601592754263),(110,28412966620526596182818820),(112,8412530502476195242009),(119,1153061707440586897),(120,34087612186641),(131,17614238573116594006839822205619388460),(150,262473513614020486333089488900),(179,15089733919008555704326),(187,51130847731741),(188,24741763350557),(190,70126147096801536703266948),(191,1153061709118496990),(195,837766849014022289),(196,7674638251220450508936),(202,68723033915428),(203,11327819760854034797621422347156479428705696948230),(210,328778717394550801),(214,684626314707345432),(225,1040449722765156487),(226,8486186874381906911261),(227,33551602609416438540681262),(228,1153060607928795284),(229,6678482547142590365841),(235,2150150837085292667578302660231172),(243,10773132750418941878276),(244,10773348923201055662084),(245,10773348927599370608644),(255,810742502202318980),(256,1026915284316102788),(257,1026919682362613892),(258,1026919682631049348),(261,1126021967399051451),(264,463926292795170823),(267,10847144907794660253702),(271,95668787273862),(272,1035941177416278183),(273,98531217785703672605704233),(274,126455515504774),(284,1955571067137462280200),(285,10133848102),(287,497711744852354372390789259284),(288,486445391383273513),(289,1652879341253935148),(291,2854842515467558258360373428695842178977734681),(293,9408979014203019632672),(295,1139533865859792992),(298,1787976885251268612),(307,9261373541367915528358),(308,7637857366808617689224),(309,9334597490184097800216),(313,262474117892480867309090684934),(315,1033125766064871882756),(317,55617081739906142700634246),(318,102266259734690),(330,1153052362061512877),(334,9335083947121561804964),(345,980481760485000033621063688206),(350,32040039506532928642973762),(352,8302021209458690121872),(357,436883251869720593),(362,16980385952),(378,102266662445202),(380,1035941177416278159),(383,238718270792957957),(388,1153061708313141311),(393,1112492474403037348),(399,441397847687389234),(414,1108007568822427783),(415,3763527633344072458260),(416,269902968788186869195566759980),(417,68726725247027),(420,9445872513346360901656),(423,8560329692229227577479),(424,14094540948),(425,1108009767241474203),(431,14905446626656480772125),(433,68725651234845),(440,454903698095841285),(443,1135030266232520901),(445,8560226109437798195345),(446,348491518001420829171409470224337465958425),(447,16912982196),(449,1013430876867526816),(455,9371945884229978734734),(464,80273342496835),(467,1044958822098567304),(468,125907571515539),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(474,77380587534781988205830231),(477,1459208065542299652),(478,1459221259950268420),(483,8560320698774204096645),(487,1026932878649892996),(496,11953940563712092479558),(497,12027736546106405347334),(498,140204712566957),(508,963883583378350214),(509,1035941177416278150),(510,9335183030162929844424),(511,1035945575865442438),(515,130300517253180),(522,9187519001181518635156),(524,563003284902903825),(529,60451936342023283242221640),(534,53330475188253),(535,1135030266031128724),(537,436889300592893960),(538,19949194611138482535448580),(539,861643747622124461329735712790),(540,68726255132717),(541,15053020595190753755202),(543,923326993851793540),(545,436891499951816712),(546,932334193106534532),(548,53330475032593),(549,986377388634980484),(550,119860593524899),(553,418877101442646084),(555,1148557009711014095),(559,1783483730783223852),(566,9999654941),(568,130303671771268),(573,56631426162767),(575,8389042212),(579,9150661540731674001528),(580,105009870503965),(585,557139515977918217855987490949),(586,1153060607593316540),(595,936860884424458385),(605,1035886744946008137),(613,42540427879315699397985190089822847063),(617,108312969494662),(635,17614299425299583302691257629165535298),(640,1148553160883421371),(643,122060220711062),(646,140202162593927),(651,441403896880578610),(652,77380587638366979531022498),(653,6912925703),(654,9408947490108965699750),(659,138003609215111),(660,1148541614937571481),(661,103366442377268),(671,262472305979671133941301526556),(672,307041169708493860410606764060),(678,34088887230489),(685,139102650998985),(702,7416419872882147139732),(725,15436906723),(727,3288719382),(728,88255311515560969450618884),(736,1062977069368344687),(738,139104932864184),(752,16711999672),(753,1076488417469587590),(754,34088887427113),(755,328789163828887577),(757,67626274054214),(759,55528894382125),(762,1071984270166769830),(764,140204444524728),(787,40133852315665),(792,9408979023552627589310),(793,56630687973383),(795,139653077540880),(799,1639370194458083372),(800,33551602609416438540681255),(805,973052910991602402545413726274),(807,1139536614974398628),(808,626467786025566774630070681732),(809,1135037413527748780),(811,201218077802542),(812,201218077605934),(820,9335097462319832735945),(821,1144045712428351662),(822,18135842874286626975137798),(829,436900847008612381),(871,140204444156073),(878,1139536614907412668),(881,5192928284427723302345138163171480),(884,9076816018191502762162),(885,1144052860663316666),(887,563009333827764284),(893,77682819070750988749389972),(896,436899197472735261),(898,1153061699789250623),(904,1121531562716209305),(905,140202431144134),(909,1153061708313116862),(910,125355601207437),(923,1751936540138848260),(924,47834259308569),(925,1769950938648330244),(926,1153061709319471277),(927,4665209255016674736903205031583810),(928,1751958533056086060),(929,1823994134176776196),(930,1842008532686258180),(931,7748447747163028619411),(932,140202833838225),(934,3252489),(935,3350793),(936,1148555359436914878),(937,140204712960220),(938,201218077605927),(941,122407539720160235898421252),(943,3318037),(944,120960038019220),(949,3252517),(951,9999712309),(953,3252519),(955,1769972931565568044),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,1842030525603495980),(964,127008023109777),(965,140204712886460),(966,65894390187793823386845316),(967,141302345039912),(969,9297974246605583335548),(970,3252549),(971,68725651497020),(972,3318085),(974,30528586976008776435769385),(976,3252551),(977,3318087),(978,31133049948873631759269904),(979,30528181174660752589791238),(980,14942340130748496445506),(981,14610298737421724516418),(983,1819522427433730106),(984,633901773084929522890739286103),(986,981902380337037398),(987,1819512527466668073),(988,3318097),(989,563005484933161020),(990,360328106927792153),(992,140203706294462),(993,262463237744553761983627837444),(994,118207567093831),(995,31133049917323694282285060),(998,118210788319255),(1000,80273342496875),(1003,756685010740740136),(1006,1026900988382969956),(1008,900800198816596040),(1009,1134987379439861884),(1010,139647775719556),(1011,963850593599782998),(1012,1035908187637710950),(1013,684627416702812184),(1016,51682885287961),(1017,9408947490108965724358),(1020,140204713124024),(1021,657604719426961424),(1025,990907379897245849),(1027,68727664844845),(1032,140204443983974),(1036,1139547611433074872),(1037,1008886589873487968),(1044,391858250309730311),(1048,633902378470289130479564890199),(1052,9445872500146851717161),(1053,810728206269186100),(1060,68726724984891),(1064,77078356174452266839121942),(1066,53330340872217),(1068,563005483322351657),(1069,140754468692168),(1071,463926293466570784),(1072,138003474841748),(1074,990847447385677865),(1076,1040449724912705683),(1078,68725651431484),(1080,77380624464302782478155950),(1082,5192923325111779711657667925917783),(1084,4501469469831491633191),(1088,139103322169492),(1092,633901773084934046834486583449),(1104,8389091360),(1111,123615875086324775648419849),(1116,8449491581455825870908),(1118,299483377316065529268321186100610597101593),(1120,454900949786730537),(1122,16911933493),(1124,2150098844208105591415719610859524),(1126,88255274414892394825711620),(1127,2150098844208105591414070947512326),(1128,125909182521480),(1130,1116972980930379896),(1132,68915560935102388437680265),(1134,1117012568181407864),(1140,29139474292756),(1148,262473816140686350512724017158),(1155,1044958822098583748),(1161,1040455222471213252),(1166,76169742915970285777748092),(1171,1031448023216103557),(1173,633901773084934046833144307736),(1175,22542538678277),(1179,463922444504809545),(1180,136347495407669),(1181,1157562005848268852),(1182,1148536116574019782),(1183,77380587539285586088362071),(1184,56629546762262),(1185,463922444504735766),(1186,1148555905367113890),(1187,1071984270166614182),(1188,1153061708313116883),(1189,9298190438631499702420),(1191,8254898198),(1192,1013432525396541492),(1193,51682885394454),(1194,1153060608667254932),(1195,4161183766),(1197,1148539965200285846),(1198,17114521753),(1199,68726725247005),(1200,84122774044758),(1201,1013428127551529110),(1202,115462211010693),(1203,115462211281029),(1204,32988905840665),(1205,29140413816857),(1206,1148557009912430812),(1207,1013411081497002120),(1208,60480052568134),(1209,120960373399705),(1210,139654688743496),(1211,140754199969864),(1212,184665178854596613),(1213,9372008966515028426852),(1214,9408947493957323702462),(1215,833250051756556328),(1216,1013394038865428616),(1217,10000244789),(1218,140204713124072),(1219,74357129229057803783684231),(1220,75264709141079201391853767),(1221,17114521750),(1222,118209580810292),(1223,1153058407294771353),(1224,1139538264443338948),(1225,8707894651363880632489),(1226,1040449725517078678),(1227,135255031472281),(1228,123709152665801),(1229,1153061709319864508),(1230,7181320242),(1231,633901773084934043534945067157),(1232,1153058407294869673),(1233,75319298277412),(1234,1148557008301686972),(1235,328785314732777492),(1236,84122639171612),(1237,1112492474403037332),(1238,1153045214430568608),(1239,3557064724),(1240,16712130646),(1241,756688860037414952),(1243,140202162569366),(1244,1116976830227611700),(1245,238713322386694149),(1246,1148544912062988454),(1247,139648245604404),(1248,262470492037476332793191841836),(1249,140754200223928),(1250,103366442524819),(1251,896315842521899142),(1252,7933005284632488460420),(1253,14765711508),(1254,1026935627428962436),(1255,574464933982412659306904363028),(1256,105015844151461),(1257,1108003719927636103),(1258,9408979025202364457129),(1259,139104932921528),(1260,490936345016475656),(1261,123709488152726),(1262,9335052421375286984858),(1264,9445872500154973159629),(1265,140754603155640),(1266,140204712927420),(1267,1153061707440586912),(1268,140202833739929),(1269,1144045712428294318),(1270,9445804950007913750725),(1271,328785314934104086),(1272,463918595072925721),(1273,1040445326731427912),(1274,12012797974),(1275,9445881522747926691892),(1276,29140413816852),(1277,3557007380),(1278,4026966036),(1279,3557007385),(1280,454892702174330888),(1281,9076816019291618558130),(1282,905307647808536721),(1283,10805018672),(1284,1044961021591625926),(1285,140204713017569),(1286,135254830145686),(1287,887310291930628229),(1288,454896551270432809),(1289,1044947826982289544),(1290,125908511482057),(1291,1044961022799585444),(1292,127557107785864),(1293,68725651243059),(1294,12818202662),(1295,13540387581146570522690),(1296,108307264643142),(1297,9408956488510449180792),(1298,17114800360),(1299,29140279623709),(1300,53332622778385),(1301,4161183782),(1302,9445881522749001547998),(1303,477438192128532521),(1304,139641533702165),(1305,1139514621721690274),(1306,310770916827136005),(1307,4612122907725564977169),(1308,68727664902197),(1309,67103426624814250410000526),(1310,4026966052),(1311,67627213692964),(1312,83569393541148),(1313,463926291520200745),(1314,1153060609605869629),(1315,77380034150470326601253037),(1316,68723637919776),(1317,9999654948),(1318,77380550686333686760734924),(1319,563003283896442905),(1320,101716705206406),(1321,1148553160883396798),(1322,12130544221903226470881691335905116169),(1323,136904097587350),(1324,3557081110),(1325,11878760480),(1326,9445804950007913619488),(1327,29139004497928),(1328,140754200355017),(1329,83015275585544),(1330,114905475416096),(1331,1787965337157812228),(1333,9076816018191838306482),(1334,328801260268757017),(1335,1108012517094449353),(1336,905331838540906661),(1337,563017029805252677),(1338,56629009915926),(1339,16912310364),(1340,53332488560657),(1341,6912614447),(1342,64987068151839250660401172),(1343,88512363921416),(1344,17249017980),(1345,75318694191124),(1346,828761849185280148),(1347,1144052847374385177),(1348,2150098843603384418182525842767876),(1349,756683907134595081),(1350,17593863831559),(1351,81915763957782),(1352,1153061706232332450),(1353,77380624540860126376607948),(1354,238708374114467845),(1355,328780366661976069),(1356,14093623317),(1357,140204712976574),(1358,563003286043729945),(1359,53332622934041),(1360,12818284576),(1361,68723033743385),(1362,47833453740054),(1363,74357719601440902301278233),(1364,47833453740057),(1365,563000534983155732),(1366,1044961022799282309),(1367,562979093835128857),(1368,47833453846550),(1369,4612122900580148682777),(1370,563003283292266521),(1371,139646365769753),(1372,29139004497942),(1373,436900845800652817),(1374,17614360195764928003663795611616092181),(1375,328785314934104084),(1376,3726571094801937383449),(1377,810716658913746996),(1378,140202833838287),(1380,141303955750964),(1381,122406174444905658178387972),(1382,68722698199065),(1383,1121531562716111001),(1384,139104932921559),(1385,633902378470176561928283619415),(1386,32988100558865),(1387,1143993474216173600),(1388,123151745032217),(1389,1139536611954204825),(1390,14430011540),(1391,9445804950009323200717),(1392,139104933036216),(1393,7674638247921580048417),(1394,495452589698629654),(1395,936844940499099784),(1396,136904701649080),(1397,29140078370836),(1398,9076811512392852299974),(1399,1108003719121903763),(1400,135254360244374),(1401,564561413225786108994502443156),(1402,9445881521099733999806),(1403,140203236565190),(1405,1108007568553853078),(1406,1121522215726686392),(1408,1040432680737775752),(1409,136904701452472),(1410,60480052314153),(1411,828754151395762311),(1412,6789217068524942598277),(1413,828761849185206425),(1414,9445746396615486808224),(1415,1062975421309026341),(1416,1144052860663341242),(1417,1153045214564835488),(1418,1153045214095081632),(1419,1153045214095073440),(1420,9076870067985174544455),(1421,828750302635278469),(1422,136904701681848),(1423,846777897163571353),(1424,1139536613296603300),(1425,140752589652175),(1426,1842030525804879918),(1427,1153060609606852796),(1428,9076843046387410083975),(1429,115461875736729),(1430,1013411082570768519),(1431,77077323039681759478710324),(1432,118210654806169),(1433,15571148963),(1434,1013430327111630998),(1435,1040457422433992870),(1436,436889300593090577),(1437,62870636617056572025143429),(1438,495452589698654246),(1439,138551150108844),(1440,1148541614467727510),(1441,77681785940469776760602760),(1442,56631627399206),(1443,463926292795432998),(1445,1040455222470705287),(1446,139103322128532),(1447,9076870068535266418886),(1448,77380661402821425928437922),(1449,515044718053547161498277707908),(1450,138551887462461),(1451,9445881518899099295766),(1452,9445881510652762488994),(1454,77380661402821424854696098),(1455,140754200363223),(1456,136904768676024),(1457,136904298799288),(1458,1153061709319733421),(1459,1148555906038276244),(1460,828761848245551251),(1461,900821092691943571),(1462,1013420430365892744),(1463,8560194582591139094664),(1464,8486403092793753395252),(1465,119989355976491107170304004),(1466,828761849185247365),(1467,12080619581),(1468,1153045214564942031),(1469,15053034108739421585474),(1470,8117382633035467374724),(1473,140754602811567),(1474,563009333827960868),(1475,2150190454793806905467598824349700),(1476,9445881522749001416894),(1477,633901773084911518939671339176),(1478,7674638256168252833801),(1479,1787965337627713540),(1481,60480052568105),(1482,454903699236519941),(1483,27491079413798),(1484,1153058410314768537),(1485,463918595274252313),(1486,5838979091),(1487,4160954387),(1488,436889300592959505),(1489,1121523862712123545),(1490,121502545199136),(1491,77078171589914098054824056),(1492,5570543638),(1493,68723436593188),(1495,56631627382820),(1496,19949194611137382822494212),(1497,13221855373),(1498,110016861820443818581393452),(1499,633901773084934034738583502996),(1500,56631426072617),(1501,2150190453584401461496005454520324),(1502,9445881522749269713084),(1503,1148536116574019785),(1504,1139534415548489929),(1505,120960373399685),(1506,14942159953224739758086),(1507,47832111587335),(1508,139652608147660),(1509,1144039656926232612),(1510,9445881521098727366875),(1511,122060220735623),(1512,16912310332),(1513,20771337619641134942900394858547036164),(1514,8389484636),(1515,905324690909896837),(1517,1139547059999326328),(1518,56627600588808),(1519,68726054076475),(1520,118211393142934),(1521,68725651243067),(1522,68727664812061),(1523,9408965508355497582782),(1524,56631627472937),(1525,1135030266366763212),(1526,1117010915222388856),(1527,81915763957768),(1529,22542136057863),(1530,55531578957860),(1531,12819341344),(1532,32947139744644019507281964),(1533,90712461066248),(1534,99372089037835446333589911616674431311878),(1535,262472305868950137102397882384),(1536,262470492148165809933201719312),(1537,125908511432852),(1538,98967322140813),(1539,127008492937417),(1540,1639378441399271473),(1541,2804229396311583113222),(1542,1148557009711120606),(1543,9408884439714182586569),(1544,1783483730783322156),(1545,14698111124),(1546,53329871110173),(1548,936859236700397701),(1549,1153045213558153369),(1550,9445804952206936891567),(1551,8389361723),(1552,9408870922864898834484),(1553,1117012568382709880),(1554,68726255394893),(1555,1026936177184374916),(1556,56631425687559),(1557,56631627227183),(1558,59380540940324),(1559,463924644064911433),(1560,463924644199129120),(1561,125357748822163),(1562,138553499295951),(1563,1049450876786745509),(1565,9445881511203122577584),(1566,59380540940356),(1569,981897982156251301),(1571,9408974512256620175567),(1573,9445881514501254799550),(1574,56631627014151),(1575,32989308690452),(1576,120960709066900),(1577,563003286043754525),(1579,8412697197792869286036),(1580,47830702170132),(1581,633902378211985201893505482950),(1583,9445881518899099697314),(1584,1819512526325678109),(1585,436900846203641888),(1586,55528894308372),(1587,140204444549335),(1588,77078245480477032680317118),(1590,17593863929875),(1592,9076798001593969074199),(1593,99515802632220),(1594,140204444491960),(1595,68723637747741),(1596,118210990350469),(1597,68722698330144),(1598,74357498236005667501834374),(1599,1044945627757289607),(1600,1044949476249747589),(1601,115461875736723),(1602,140754200477897),(1603,8523395679379461947524),(1604,56631627259945),(1605,1144032512986726532),(1606,52292129844532700460974216),(1607,6493974569610130817159),(1608,436900845800595473),(1609,140754603188429),(1610,108308808376356),(1611,436892599463739424),(1612,51682885287958),(1613,1067478469435760772),(1614,828750302635278483),(1615,2150190453584290749503065928286212),(1616,56631627210784),(1617,563005485335814217),(1618,463922444504735785),(1619,1035950524204638342),(1620,463926293332353097),(1621,1157548812446998676),(1622,52232104517700),(1623,463914747386470468),(1624,2990405),(1625,6912622639),(1626,56628204453895),(1627,17614360195764927892965315670062546948),(1628,1139548160517742812),(1629,136904768757944),(1630,7674638256168252850309),(1631,32988368994321),(1632,262470492037476336092465086468),(1633,139103322013844),(1635,846777897163423897),(1636,6789217058628868055173),(1637,140204444549304),(1638,63778253305456582278062212),(1639,74357424376962982666748038),(1640,828750302635163783),(1641,101165338599559),(1642,72241878047169870420320452),(1643,1049447026616762533),(1644,828750302635262087),(1645,68915560935102388437721220),(1646,68915560935102388437680260),(1647,120960977502356),(1648,1044961022799421613),(1649,454892702778236933),(1650,129757876101284),(1652,8117472710526579810452),(1653,815243901531111464),(1655,14765711556),(1656,1148557009912316094),(1657,1153058405952585881),(1658,125908847050953),(1659,9408979023553500029150),(1660,9445795942809799827632),(1661,563003285842878496),(1662,68725651120160),(1663,1153045214564786336),(1664,9408852909568585629841),(1665,32988570296337),(1666,14765670533),(1667,436899746758762521),(1668,77078319064778147395240038),(1669,53327991848980),(1670,9408911461862038323398),(1671,56628204609558),(1672,1148545463832068262),(1674,981897982155882520),(1675,68723637723161),(1676,1153061707239112879),(1677,1153061707440578750),(1678,123709488177287),(1679,99516138307731),(1680,125907571474579),(1681,1148557008301613246),(1682,1013429776953188487),(1683,51682885484566),(1684,51682885484569),(1685,720660063086346249),(1686,77380587633858430155210914),(1687,563017029805056045),(1688,136904701313193),(1689,1153060606586691772),(1690,125908846977172),(1691,1108007568553951385),(1692,1153058408234393753),(1694,17181909223),(1695,5903647236803349586053),(1696,1040449725517054102),(1698,563000534513369133),(1699,8449514099453962723388),(1700,7416419872881677353108),(1701,77078097838972647616594086),(1702,47834259144711),(1703,463926292795433001),(1704,125908175888532),(1705,7748537829052388778132),(1706,1153061708313141438),(1707,8560329699926145007752),(1708,140754602811582),(1709,9408852908469007302810),(1710,436889298781020182),(1711,34088417493021),(1712,47833453633555),(1713,68725987065885),(1714,140204713099439),(1715,1108003719927685270),(1716,463918595274121235),(1717,8486258934725663432754),(1718,1148536114896076968),(1719,17114800329),(1720,123708817047700),(1721,140204444549345),(1722,135254830145734),(1723,1108007568553951367),(1724,999917328668999815),(1725,122060220784775),(1726,495452590436966473),(1727,136904097587335),(1728,8560050449808729710601),(1729,9076838537839242788999),(1730,136905708339425),(1731,136904768757975),(1732,1139538264443338916),(1733,1108003719927357575),(1734,6308945987),(1735,9445872501804441862292),(1736,1031445274437263513),(1737,47832916992025),(1738,140754603155657),(1739,53332488618013),(1740,9445804950007913455761),(1741,47830903496712),(1742,8449491560009442959410),(1744,8264952045737202655257),(1745,139103321661585),(1746,9445881507354093740240),(1747,495452590638293065),(1748,66496380738436621734060102),(1749,47830433693704),(1750,127008023060630),(1751,1139534415212748953),(1752,1153045214564942025),(1753,950360688592978068),(1754,68726725271643),(1755,1144032513120985220),(1756,32040076422541273222185026),(1757,463918595878494230),(1758,8117513257767505510534),(1759,5838782483),(1760,238715522013962260),(1761,563003284634443793),(1762,563009333559263261),(1763,1148555359436914863),(1764,1008890439305035872),(1765,1148557009912447198),(1766,9408852905719624155286),(1767,32988368936977),(1768,122060220211335),(1769,1008890439170834528),(1770,124809335308436),(1771,53332622811168),(1772,17614238560735380151456110419145769004),(1773,252559716987521837668862312452),(1774,1652857348336697348),(1776,9298059812248247607377),(1777,1071984268623061157),(1778,178283314408939000453610389508),(1779,2028404386586195586886435954900998),(1780,16712130662),(1781,1008926177124515936),(1782,262474421489161483201370275844),(1784,9335047910078071111704),(1785,60480052051990),(1786,454892702778335252),(1788,549710364806472495737670254724),(1789,12685050031),(1790,15089828501747556081668),(1791,328789163828871193),(1792,119687567288493311217205314),(1793,120959769190533),(1794,9076870067985173766183),(1795,454892702644117512),(1796,4095654608808867905580),(1797,9076870067985174806567),(1798,140203236565158),(1799,633902377325933420680353144854),(1800,1139537711398584407),(1801,391853302507315220),(1802,262474119257666047147497807878),(1804,56628070391816),(1805,9187514498681872695496),(1806,68726724976693),(1807,56628405936150),(1808,463918593932075033),(1809,495452590168531017),(1810,463922444504473625),(1811,968375085693083795),(1812,216195324652494865),(1813,74659581981825655412949145),(1814,55528357437448),(1815,436899746758729745),(1816,88512363937800),(1817,9445881521099197178046),(1818,92365486620705),(1819,47830433603591),(1821,6308945939),(1822,129757876101316),(1824,1328620168083259436),(1825,454917443333464069),(1826,262474118076930293647676858374),(1827,98530332314965985013850118),(1828,4161232934),(1830,47833453936665),(1831,11073454133),(1832,51131451678741),(1833,10773389486384832880644),(1834,139103322169540),(1835,139103322169477),(1836,10939580516),(1837,32039854985043497655459884),(1838,119989097627484737488863255),(1839,1134991228871409788),(1841,30225949706249592599789572),(1842,7268845915344198598789),(1843,9408870893176205656088),(1844,9408852910117267865652),(1845,222108462866476),(1846,1148545463832297670),(1847,1135026966690889852),(1848,1144038015041675465),(1850,1148544911861424294),(1851,109409662066710),(1852,9150598490336890814584),(1853,981897982156111924),(1854,981897982156013608),(1855,17114800357),(1856,140754602934447),(1857,9408979010358152175778),(1858,77078356061839740596592736),(1859,140200551743650),(1861,68726725247029),(1862,67623992074276),(1863,2028404387190916764624879892971526),(1864,1819512527668027438),(1865,92367365840936),(1866,563000534983155748),(1867,1153045214430601376),(1868,77078356052834191414673556),(1869,47834259333127),(1870,633901773822803796036825047065),(1871,1153061707239112815),(1872,88520954478620),(1873,88520953921552),(1874,9445795938959898312873),(1875,102266461036706),(1876,14315123785353289572356),(1877,77380661420849020725223623),(1878,9445804946159153053865),(1880,9408979009256023203868),(1881,1148541065248735328),(1882,10847144917140509089798),(1883,1324114371378741267),(1884,490925348289396781),(1885,9445881440274957778969),(1887,69519875951159203171213364),(1888,428359293447726618612752400430),(1889,9335097462319832473769),(1890,1116976830361927800),(1891,9076843046387410395302),(1894,47830903496724),(1895,5192923322995532342541559224672418),(1896,1148554259388268664),(1898,1139548160047980764),(1899,1139536614974202025),(1900,136904298537113),(1901,9371707181903916376196),(1902,9297920205609078169724),(1903,2150175607069896720337864199553028),(1904,139104932528297),(1905,15944596504596),(1906,6936804533563708219540),(1907,60480052543535),(1908,1148557008704381135),(1909,125907840344228),(1910,9408956494009484279928),(1911,1139537714687156393),(1912,1139536614974365892),(1913,70126184003803232857030790),(1914,1112516666678870180),(1915,139648245620868),(1916,126455716831366),(1917,70126183868677649702387846),(1918,1121531562514907305),(1919,89162190343223924555874370),(1920,2150190453584585906418744278794244),(1923,32038969473756369778688004),(1925,270245116042616837),(1926,1044961022799544357),(1927,139103590228131),(1928,136904834859108),(1929,9445881522749001294014),(1931,1769987775509184518),(1932,74357498236005667501695111),(1933,184663529318678545),(1934,981897982156275784),(1935,131407143452876),(1936,1148544363783618662),(1937,9445872507302469673133),(1938,1153051262549614759),(1939,65894242622850078675615876),(1941,436900846203306001),(1943,9408843893572164190248),(1944,9445881521099733999679),(1945,391835709717291015),(1946,436889298781020180),(1948,2150158270771006118239079124811820),(1949,105016045502636),(1950,270245118056177705),(1952,9408843893572164059160),(1953,9445881522746383835298),(1954,1143969834246488105),(1955,810731505945059460),(1956,40133852299281),(1957,1144051210186948680),(1960,9408979012007419617442),(1961,1148557008704020642),(1962,10201341985),(1963,9445881522749202399285),(1964,1148557008704413871),(1966,9261310487124505911462),(1967,348491517697194590451075377167460298203298),(1968,9224371956933029675195),(1969,17045921817),(1970,124809201172684),(1971,17046151221),(1972,1139547611433074913),(1973,136347495178265),(1974,7674566190327542120583),(1976,77380587539285586021253207),(1977,1139532215585407016),(1978,120959433744517),(1979,1044961022799741061),(1980,14905446626656480796713),(1981,17249050720),(1982,8191286718314249896081),(1983,8301967182756507205777),(1984,127008962584740),(1985,860289795288826018),(1986,139103053660188),(1987,1000287592003346619396503273478),(1988,1819512527667970077),(1989,76473081297118850762317849),(1990,29140078297108),(1991,51682885386247),(1992,125908712800453),(1993,53330475188249),(1994,116004785676310),(1995,364833905914200072),(1996,1002757728392889523761355890709),(1997,140204713124047),(1998,1139532215585505332),(1999,123151745261621),(2000,9445746397716005101769),(2001,7674732831760427630725),(2002,51683154124822),(2003,77380587539285038010277984),(2006,16980385945),(2007,1139537714418712663),(2008,14765555733),(2009,122406174444905658178486278),(2010,262463237855265752723526688774),(2011,139103724937380),(2012,9372085527155850346583),(2013,391853302507372569),(2014,55529364168745),(2015,139649251844149),(2016,77380587521262942582677526),(2018,14765744324),(2019,16980336836),(2021,9076870067984973611171),(2022,54432134520902),(2025,436896994557108244),(2027,9150485859658302169097),(2028,9445881522749135298680),(2029,1126035160598937763),(2030,9445872507300859060397),(2031,9445881522747256332450),(2032,1153058410314670233),(2033,77380587633862830148174024),(2034,77380587633794102684196905),(2035,139104932405401),(2036,9445872512250003816648),(2037,139103321890840),(2038,463922444773285961),(2039,454903698095808517),(2040,9445872497403442348194),(2041,62871780490838325389951121),(2043,1035911484024823841),(2044,53332152623112),(2047,436891499951816733),(2050,810701262730567705),(2052,103906600550417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196457284f310f1 0x10dc2ab85550f5e 0x1cdc3a187d90f7e 0xe1c71b8ddb0e76) (w 0xca408080f90712 0x49c6858d930296 0xcc11386ed04d6 0x38440e282e5000a)) (q (w 0x19b2135c06f05ee 0x2904135443785ca 0x1bc17b8e11038a 0x3a0c7a18f40838b) (w 0x14bc40987231926 0x71403788170b16 0x3a0c7a18df084d7 0x154c40987231926))) (q (q (w 0x714037881704d6 0x27dc616891084d7 0x1c8c7a9824b03ce 0x21dc13288ad0eda) (w 0x1bb40cb8bc50c52 0x52c0138033044e 0x20dc7c28eb083cf 0x2e7c1c287231ab2)) (q (w 0x9c00281e71762 0x49c685814b1c6e 0x3d5401981c504d6 0x65c42741c580de) (w 0x1bc0e2882e832f 0x24b471b819680df 0x6d40938d0b0296 0x1bb400281c500de)))) (q (q (q (w 0xbf2019c033044e 0x3844412406f9e72 0x19842428a2c832f 0x2c9c14e86a31d9e) (w 0x7d476b8f0f0ea6 0xeba0e2c7230dbe 0x232c3a041e7802e 0x4940f487670e6e)) (q (w 0xc0415482e705d2 0xe6c17e81471f1a 0x92e1b380ff073e 0x92c132cf0b0299) (w 0x229a125c36701fe 0x240c4478901145e 0x3efc48c426b920a 0x22a46a788a2853b))) (q (q (w 0x208a173c8851156 0xba639888151072 0x1cc4445883911c5 0xf5c75d829c890b) (w 0x3884487429d9126 0x3eb4174829d1072 0x9ac39882e7090a 0x3dec069429d8066)) (q (w 0x68c52e40d38066 0xb5425886650392 0x7263988889022e 0x20544128d4f1045) (w 0x1b140e48e9d103a 0x3fc414e80d30e62 0xa74069854b0e62 0x154c7ca8fc08393))))) (q (q (q (q (w 0x26b214ec54b1b62 0xb9e2a58731037a 0xa7639881270539 0xb9c14e82e9102d) (w 0x1ad2135c03304d6 0x198c66a86c309c6 0x1cc467c868f0dfa 0xd5c1838a5b0986)) (q (w 0xb9c19d8b8b176e 0x1cc44d68ff10346 0x72413580d30a96 0x7262d586c509e2) (w 0x109c409815719b5 0x218c26189ad053a 0x215c2ee8d4f07a2 0x1cc42d3820f1072))) (q (q (w 0x214c43788730a96 0x7240e8801510d6 0x3a747f541578066 0x9ac0e4c7310d8a) (w 0x34c36281570c4a 0x55c3988f7082af 0xf5c536426b81a6 0x1cc449f826a85cf)) (q (w 0x2f020abc15701a6 0x3fc422426b8a96 0xc1e1ab8a0685d3 0x3192242c11502f9) (w 0x2f147c444af81ea 0x1c947ef8d2289c7 0x10a402e841e89e7 0x16d64df882e89eb)))) (q (q (q (w 0x36ea2dfcb711d75 0xcc3d846359752 0x19940198f7a8ccb 0x199601981571042) (w 0x1dec3a182551969 0x1992336c3871cd6 0xed449546c39f5a 0x21d237ec2f70e62)) (q (w 0x205c3a5c731076a 0x55c36188130dfa 0x43c76d46658cca 0x21041238da08d87) (w 0x3dec4868ad3049e 0x91e0198901027a 0x93e25684b9002d 0x1cc4477886306f9))) (q (q (w 0x35a47f78cb686fb 0xb942f7837d0976 0x1439883b505ee 0x19940ab8247053a) (w 0x12ee2df88b486fb 0x1d2c441808310c5 0xa741c3837d0976 0x2140ab82470e62)) (q (w 0x2a4a1bec6650b4e 0x9ac2618db10dc6 0x152c09e82f70996 0x1d2a135c731076a) (w 0x364c31a84bb10c6 0x91c3988127053a 0xa761be81570cca 0x21bc3a5826b1151)))))) (q (q (q (q (q (w 0x55c3328247053a 0xa7603b8b9484d7 0x92a1bec02f0815 0x35647d3424b834e) (w 0x3b521dacf7b121a 0x12ee787854b0a32 0x132e3308f231e75 0x24347d383b51336)) (q (w 0x18543218f7b0976 0xcc0ab826b05ee 0x2b9419185de876b 0x16fe3498d7c8a33) (w 0x229a25dc7310975 0x9ac1da882115b6 0x55c25d803302ae 0x92c42043b584d6))) (q (q (w 0x18d601985ad044e 0xcc31a81c5114d 0x10a20e2c033121a 0x12ec0e2424d849a) (w 0x7160ab83b504d6 0x1cec1db80770815 0x12042ac8db90f92 0x2b9427f84cf0c56)) (q (w 0x49c28d8739000a 0x2a5a135cd6907ae 0x1dc43ba873b178a 0xcc7d68902876b) (w 0xcfa1dbc1c5104a 0x7140ab822705d2 0x13cc45e42e9876e 0x211451981a7054a)))) (q (q (q (w 0x269431c82e91156 0x55c11389231416 0x240c2a58873118e 0x71448783b70066) (w 0x71448181570976 0x3e7c17d41578066 0x17cc03383f8838b 0x2fcc5e242e98be2)) (q (w 0xede0d38ee318c2 0x55c70887b101a5 0xcc48687230066 0x15660198e8489e7) (w 0x34c2ac82471041 0x91e019890d09e6 0x91c279cfaf02ad 0x15640e482468ab3))) (q (q (w 0x2f1454b87428393 0x1824599874a8c6b 0x91c2ac81570392 0x91e06d82768393) (w 0x1bfc333820b1bd5 0x17347598b5d0e3e 0x1b7c43585a90c9e 0x82e1c582750d7a)) (q (w 0xb9410581d50389 0x17c01981c902ae 0xcc43588a71f72 0x7242d486031d86) (w 0x7240698eef02ae 0x2c64205403382ae 0x25cc3558ed480bf 0x3c947ae40d38a96))))) (q (q (q (q (w 0x16a476a85fd0c86 0x55c0e2ca330e62 0xcc279854b0392 0xcc0e4854b0dba) (w 0x9d60d38d9a8417 0x214c40980811066 0xcc27980d30416 0x218c0e240d38392)) (q (w 0x13cc069854b0dba 0x34e01981c902ae 0x34a0e2cee3109d 0xce0e480330976) (w 0x16a430083c31321 0xce0e481570066 0x245448f82411161 0x353c48f40d39132))) (q (q (w 0x28420abc9151132 0x24620e4cdf51f6a 0x22d444e89230482 0x34e01980d3130a) (w 0xcc0abc15711d5 0xe2e6a789188417 0x22741c58a11121d 0x228a25dc8b505ca)) (q (w 0x2394471888b1fca 0x1a8438483570976 0x18e410589850d9a 0x1cb40ab40d381a6) (w 0x212a069c03301a6 0x1cb47ab4157835e 0x82c7cd8e7a8417 0x1cb442d872d1926)))) (q (q (q (w 0x35aa069c0d30c4a 0x22741c5890f05ca 0x34c47780d3116a 0x82e3a0878281a7) (w 0x19ec21d438b85a6 0x1b3225dc0fd1bfa 0xcc7ec44f39fd2 0xcc06985599266)) (q (w 0xd2606983490c9f 0xf5c01989f11131 0x20c444e46658692 0x19941a48b9b111e) (w 0x1c8c499434981a6 0xd2601983490e5a 0x33cc7fb8fbb1049 0x240c019891f01a6))) (q (q (w 0x247c39683491126 0x32621a4c0330692 0x49c47788510aa6 0x34c679881d041e) (w 0x222c472803311d6 0xd24475872d0692 0x267c6c743498066 0xd24069864f0b8a)) (q (w 0xbea069c3490e62 0x77401982e51272 0x226401989151162 0xcc2ac43498066) (w 0xcc49943498692 0xd261a487230ab3 0x34e3968d3d01a5 0xd2213ac08104e9))))))) (q (q (q (q (q (q (w 0x2047fc434981a6 0x1ddc1ac82fa8c9f 0x85c6ed877103ca 0x2e74193812b0bde) (w 0x141210bc2e51456 0x181451246658aca 0x18b431585d88cf7 0x18a451c89288dbb)) (q (w 0x28e445646e38c5e 0x18b431585da8dfb 0x197632e8b4e8c5b 0x378a37fcc810755) (w 0x9b421e84b90cd6 0x1d2e1048a888e13 0x9da3b1c6391471 0x1453387ab0a6a))) (q (q (w 0x22746b9888e8ed3 0x1eb62a184e88ef3 0x1ebe09a856714ad 0x1216277848509cd) (w 0x23b2096c02d0259 0x1ec6485891711a2 0x3f323d9c45b0c7d 0xca23dfc47b08f2)) (q (w 0x3e4080874b171e 0x130c42d47c985ca 0x10322a2c5450b32 0x1ad23e5c14b18e2) (w 0x219a3e7c1d103a6 0x3fc41f48318066 0x280415382369073 0x1a32428c1dd0102)))) (q (q (q (w 0x1abc2fd4875891a 0x21f635f8cf690f3 0x2226241801d07f5 0x1992448c55d0a89) (w 0xfcc68646658d7e 0x9c0a348978cce 0xf7c55448bd8296 0xb3463d4215842a)) (q (w 0x33f460f877a87bf 0x1afc2b286309187 0x16a42ff85f08c63 0x4bc3fd48cb8d72) (w 0x108a495c0a10136 0x336449587fd025e 0x3832211c16302ba 0x139a495caf700ce))) (q (q (w 0xdcc79e49398a92 0x25360b48380927f 0x10ea4acc12f1a3e 0x13c2ee49918a62) (w 0x266e626814b009a 0x1f0a4cfc5af0739 0x22f40a582eb009a 0x2e7c4cf83270656)) (q (w 0xeb41d78504934b 0x26d629d8022935b 0x75434b87630ba5 0x1d8e1b4830105fa) (w 0x3d43578b0f0601 0x14bc31c8d3519ea 0x277e1e186f70dea 0xfb40e781d30bed))))) (q (q (q (q (w 0x1bfa4fbc8670d82 0x1b04434841f1b16 0xcc45246ff87da 0x282e3998d3c940f) (w 0x28be17283691421 0x220a520c4d50f9d 0x1c9c4f14a5d92ba 0x32146a787e093c7)) (q (w 0x1c9c4f183330fae 0x297443388830d6e 0x278e00f80150036 0x278c43d88111105) (w 0x2894441481190f6 0x21ec408886f0c22 0x1b7c52048119026 0x2906599887293c7))) (q (q (w 0x8a534c6bd1105 0x26a418c4a8986de 0xd5c1b4836f10ae 0x3962549c1cd03a2) (w 0xc9415389c11946 0x1c7c1c28399050e 0x1a5c36b86930db2 0x217460f86f70df2)) (q (w 0x1af4019887f10ee 0x5400d801f0fca 0x144c27c4a9790e6 0x11642294ac7899e) (w 0x1edc304885288a7 0x2b4e43b885d0f52 0x160c2c389a91b51 0x1f5c435879d035e)))) (q (q (q (w 0x3964304868d0e56 0xb1c56988490c72 0x14bc54983990736 0xf44563885d08a6) (w 0x21cc3f286bd0bf6 0xcc43f81cf03a6 0x1e7600a801f0036 0x47427f85831b71)) (q (w 0x217413c801f1476 0xe7c23a844710ee 0x1e741c2838715a6 0x123c54b8ac708a6) (w 0x17ec1e8848b0906 0x74c0e787e50d7a 0xcc43f8a9310e6 0x11d400a801f0036))) (q (q (w 0x5400f8a410fc2 0x29a42fd479d8036 0x73c433879d07f2 0x1e7600d887303a6) (w 0x1e7243ec56510f9 0x196c3f2479d94ba 0x1e7400d8015003e 0x1b947ed479d90e6)) (q (w 0x21cc3038b329477 0x181c4fb479d8f3a 0x13bc29786f893ef 0x29a631088529483) (w 0x1a5c4ef87dd03ba 0x45c41d82fd0602 0x6c00a801f01ea 0x37b4298886a93bf)))))) (q (q (q (q (q (w 0x3f6c2ee8dbf158a 0x25cc35286ab041e 0x1f5c0ef81dd10ae 0xefc2d385b90c42) (w 0x34d427787dd0766 0x1bd437b845d0a5e 0x21dc00d8015003e 0x9bc1c08318952f)) (q (w 0xcc13c81cd03a2 0x1f745088a6895a7 0x1a5c569883b1a8e 0x73454989df152e) (w 0x7c019887f0f3a 0x20ea4efc01b002a 0x1bdc34b8ad31422 0x13bc052852f0fae))) (q (q (w 0x1f7454984f11de6 0x17540e981cd142e 0x6c019887f0f3a 0x20ca534c015003e) (w 0xb7c1cf87fb0356 0x214c052825b058e 0x73c569883b1422 0x1f74019887f1526)) (q (w 0x7c0e981cd142e 0x21aa54bc01b002a 0xbb456287451322 0x3f6c10881df17d2) (w 0xcb435286ab0fae 0xb9442b8b0b12e6 0x2a5c34b86f70a5e 0xefc61e85b90c76)))) (q (q (q (w 0x1f742d38a690766 0x7340e88a171526 0x1e7443b885d03a6 0x5400f803310fe) (w 0x20ea435c9df0036 0x3d4549811713fa 0x7c019887f10d6 0x21ae441801b002a)) (q (w 0x277e0e981cd0b99 0x1ac116825b10a5 0xb1c3458499081a 0x250a116c1cf039a) (w 0x1f7c32c8c2f0646 0x8b41cc83870f02 0xf5c43b86390c7a 0xabc32a85a71526))) (q (q (w 0xcc43f8da7168e 0x120412a87aa845b 0x1a5436c8dbb09f2 0x8b461e86f50772) (w 0x21742d38da71946 0x21fc54983d710ee 0x19042ee422d8066 0x1b64229847b1afa)) (q (w 0x1bd437c84090d26 0x277c2e786390766 0x74c0e6822d10de 0x2a4c1eb887710ba) (w 0x71a116c03310fe 0x177427c82af0902 0x1a5436c84531afa 0x217437a86f90d26))))) (q (q (q (q (w 0xcc43f83d710ee 0x185410787d68c83 0x1f843ce886f045a 0x54409881110d6) (w 0x2ffa534c01f0036 0x13e403f8ac70b02 0x1a4c34c87d70dee 0x1efc53485dd0c2a)) (q (w 0xecc204840b08aa 0x21bc32086390ba2 0x21dc42e81d3039a 0xcc43f8a9307ae) (w 0x1e7443587e1045a 0x6c00a801f1022 0x2b1c39f46419026 0x1b6439f486f8dee))) (q (q (w 0x21743df886f0baa 0x328c54983d70baa 0x21be019887f0b4e 0x7340e8832d1615) (w 0x1d0c424877e94d3 0x28f407d85b303c6 0x23e4204802b0f8e 0x1343128a691076)) (q (w 0x1b142d6886f081a 0x21dc1eb822d0baa 0x2d1c157885d1526 0x21ac3f086411b4e) (w 0xcc43f88130f3a 0x204400d8015003e 0xecc2d98a408057 0x11ee23d8cae845b)))) (q (q (q (w 0x278a320c351079d 0x1afc3e7479d8d7e 0x29743f347c78dae 0x204600d8015003e) (w 0x20ee2b785750899 0x212636f8723164d 0x74c0e686430ba1 0x21be25089c090d7)) (q (w 0xae409802b1021 0x74c0e68613142d 0x20461ba802283a7 0x2c32409c48307f5) (w 0x149470d48f98a92 0x1f9a375c6eb088e 0xe0429549e38f3a 0xcbc5cd87d68a57))) (q (q (w 0x14ac00d8015003e 0xac13c826f10ae 0x111c2208a3a9483 0x29761c28a4e9477) (w 0xd8408080f90f85 0x28f46fa893f041a 0x21dc42e88511402 0x1f0e172808103ba)) (q (w 0x20ca42ec4630b39 0x9bc295487786de 0x15b42cc426f84f2 0x28062a1859c8a57) (w 0x29a62a485430899 0x14124cbc6c1132d 0x4d44ed4a938d76 0x2a5e311898493b7)))))))) (q (q (q (q (q (q (q (w 0x13b2549c5651525 0x2b4e297853b18e6 0x1bda56dc32f1a61 0x5cc0114af982e6) (w 0x133c6da84f882e7 0x1b9c7af8d0c95ff 0x196c30486a90dca 0x13f2586c72b02fe)) (q (w 0x1abc05a4b0f8d2a 0x181420a84e90cee 0x2d3e08a84ea9693 0x2d6e08681130fcd) (w 0x2dfe04a80890fcd 0x169c0428c2b072d 0x2e746c98bb0810b 0x2e6c6f44397800a))) (q (q (w 0x30dc2754b819362 0x2e4618d8b8b86a2 0x2b5250dca1b1421 0x12fc5e44ad5836e) (w 0x3bfc71d44bf8966 0x18745c84b959d6e 0x2c7c4d586b30da6 0x36ec4774b1f8662)) (q (w 0x178436989230c3a 0x47435284cd11fe 0x1140af84eb1662 0xc141988cdd11b2) (w 0x268c0af4305963e 0x7f4491820f1dee 0xcc40ea8305163a 0x3bdc6a44305913a)))) (q (q (q (w 0x1a945958351079e 0x2caa2f0c3310da6 0x187c2f046418c82 0x26fc18281f503e6) (w 0x32542754305916a 0x248c30f86d30d4a 0x178648c832f1a62 0x1b4a46ccc591361)) (q (w 0x3d442788d90c3e 0x7d419781d50bc2 0x23660d4884e8bc3 0x22d20a2c0f50289) (w 0x24cc182882f0bc2 0x268e58e89328bc3 0x20458ecd9b01c1 0x24cc58188ef163f))) (q (q (w 0x268e44e830b1346 0x24cc4d18ae91219 0x27bc44e49a38616 0x3d8c4d1882e95d3) (w 0x2e6c47749a3905e 0x1b4c47f861d1753 0x20bc27586a509aa 0x1b4c5c088ee975b)) (q (w 0x22745d68cd714e2 0xa5c1858311105e 0xc4649989a31246 0x1ea24d1c6d717c9) (w 0x14dc2c84bad8aae 0xfcc32e4bb78942 0x1bec290842e8cbb 0x335c2e186cd0d6a))))) (q (q (q (q (w 0x272c26a81fb09d6 0x227447f89b101c2 0x27bc47745c38afe 0x2f0644e8a710df7) (w 0x30424b83d113e1 0x191405a801d1246 0x1f942a9867d0cde 0x136426b858b0b96)) (q (w 0x14bc5e084eb0d5e 0x1bea05ac127113a 0x7ec0fe80b519d2 0x2d62e18127113a) (w 0x2d24060cbaf1245 0x13bc1d989ef11de 0x2d2648c889d03aa 0x310c78f84ad1bc5))) (q (q (w 0x378c2f484269783 0x1ac03d880d098e 0x2c4435a85ab1b36 0x138410083cf04e2) (w 0x9c644e804508ce 0x1ec21484c71019 0x9c437d814b00d6 0x227436580b51692)) (q (w 0xc0c18785c3024e 0x2d65d4892280f7 0x213a138cd3d190a 0x1ec138446786de) (w 0xc0c18785c3113a 0xa3c14d887080f7 0x29c45d444e184da 0x1b1c36484eb09c2)))) (q (q (q (w 0x1ec35286b91bd2 0xc0c18785c3113a 0x1b1e0938ae880f7 0x2982438cbc518c1) (w 0x23bc574c6ed1502 0x1a946a94b498d8e 0x2a04642861d09c2 0x1bb436388ef1692)) (q (w 0xc0c18785c300f6 0x1ee45a8305105e 0xc52181c127151d 0x49c107830313ea) (w 0x2c0c37d4303916a 0x24cc09383031246 0x3d455f4303913a 0x16b457e8b911e96))) (q (q (w 0x23fc0708b6109aa 0x1ec44e882f0606 0x22d418285e10622 0xc1441788d91266) (w 0x2e6c4bb407b9266 0x270c36888ff1bd2 0x23fa181c89d0e66 0x10045c584d504e2)) (q (w 0xc3c36586c912ea 0x2462138c89d0606 0x13ac6a883b3175e 0x213a181c6a51bd2) (w 0x3612188c52f12be 0x2d8c0ea830f0606 0x3612181c82f04e2 0x9c418188ef1702)))))) (q (q (q (q (q (w 0x178444e807b121a 0x24cc45a8305105e 0x9c652f884e80f7 0xc0e07f83750601) (w 0x3dd2182c375109d 0xf0c0be4315808a 0x2fc25a80ce8b87 0x170e2e18d508bc3)) (q (w 0x213a363c1bb1019 0x1b2e07a86c991d2 0x2b237dcf671c9d 0xd9c56a495f8ae2) (w 0xe45a1831492eb 0x1b0c0ae4977822a 0x58a361cef702c2 0x6f436181150072))) (q (q (w 0x27d61678e6a8d87 0x257a547c55709fd 0x4e46454afd8272 0x2d0e02084ea9607) (w 0x2e0626a8b49808a 0xc0203dc6fb00f5 0x1bee1b48e951532 0x1bec49a86cb1699)) (q (w 0x2f2458189628d97 0x1bee26a89990a86 0x15747c889391791 0x51a49cc4d50ac6) (w 0x8fe0d4823f0f9a 0x3d40ea89af0b69 0x8fa5c8cc030f9b 0x44442787e507de)))) (q (q (q (w 0x1bec4868a4b116a 0x2c1e181d51722 0x8fe601804101ea 0x213c11f89a711dd) (w 0x1bee07a81f5113a 0x20bc37d86c91169 0x222237dc0f503aa 0x16742d085430a92)) (q (w 0x1bec36489be934f 0x29a364c1d501ea 0x7d40fd815b13a2 0x22d40de819f02d2) (w 0xd4444481d50d96 0x123c11f8883190e 0x3e441fa87e501e6 0x1a9c28384e90a86))) (q (q (w 0x1146db89390a12 0x29e26a86c909d6 0x68c2c884a50d8d 0x36dc274852f02b6) (w 0x23bc26a84eb008a 0x29c486823f0d92 0x124428f8c4287eb 0x12641e8868b0a0e)) (q (w 0x8dc207840b058e 0xd4427481d5113a 0x36dc2e483b31716 0x23bc26a84eb008a) (w 0xfd4035823f0d92 0x27c219880c8d8f 0x135427583b30d8e 0x243411f86c911de))))) (q (q (q (q (w 0x29e1fa806b014e 0x142c28f848b1f21 0xfd636084d5190e 0x10ce0fa80811139) (w 0x135427580451605 0xb7c44e46c78d92 0x1234205868b0102 0x12642a9850707a2)) (q (w 0x213c0d485910b16 0x203429785471f22 0x1a1a365c3b31742 0x124428346fb8e6a) (w 0x1f142c44889891a 0x374406847c58812 0xb641628df9016e 0x310c335851f04da))) (q (q (w 0x1f1424c86fb1112 0x15fc5d0880d0d96 0x29c41788ef0d8a 0x14bc2e483b306a2) (w 0xfd403d823f1716 0x13ac27480450d8e 0xb1644186c909aa 0x2a8c20584331169)) (q (w 0x141c427893507a2 0xb144868939169a 0x135427583b30d8e 0x20bc11f88ef0d92) (w 0x2045ee40a7814e 0xb7c6ff889c847f 0x2043e542c5858e 0x172678c8c7c8867)))) (q (q (q (w 0x1b1e36083f315d9 0x1b2626a8b491605 0xecc365c9950181 0x16d44178b31184e) (w 0x75410182f701c2 0x227448c84d509e2 0x1bee5c080a70d92 0x35e23e2c4d51685)) (q (w 0x4445e487e50ac6 0x139c27585490a86 0x80e26a87c50406 0x159c4418c870181) (w 0x1141d9891903aa 0x1b2437d890d0406 0x13543d64203814e 0x1a9c07987e48d93))) (q (q (w 0x148c283850907de 0x75436546fb8a3e 0x309c1d9891909aa 0x114581804509aa) (w 0x97c68f83388d97 0x34406b85ed0306 0x1ac30482c50d16 0x2e8440683d10816)) (q (w 0x64406b4183905e 0x8f42fb419181a2 0x143c16f819104a2 0x1b040e187e50306) (w 0x16942d3880d1246 0x1b140ea85b91742 0x20bc02283b309aa 0x1f343654183921a))))))) (q (q (q (q (q (q (w 0x30448c4191814e 0x11ac23081828183 0x23bc1e78c9b0ace 0x4f40608dad190e) (w 0x24640ea88830322 0x29c10180450766 0x60e0228b0300f6 0x47407a86fb09dd)) (q (w 0x24340d9814b029a 0x12b426184b91792 0x378a0c8c4d5083e 0x8120e1c26d13d6) (w 0xfb420b81c31906 0x20bc40687e50322 0xe405280a30126 0x64631084d500d6))) (q (q (w 0x320c102873509c1 0x213a0e1c6c50fca 0x14bc3cc8e9506be 0x7cc18a83bb116a) (w 0x116c15781c3004a 0x16e42db85dd12e2 0x2f242d38fc7126a 0xfb41f784b91246)) (q (w 0x10a41d383d107ce 0x24b43108191084a 0x60c48c84d503aa 0x100403d80a70406) (w 0x3d418283008323 0x47c1c48bfc8387 0x31dc7a4814d073e 0x18f40d3836f1dc6)))) (q (q (q (w 0x213c5c2804906c6 0x139c088852f0fca 0x1040e188b50b6a 0x89c26a81d501ea) (w 0x80c0c1819111de 0x3822024c0a71232 0x169c2ee8971055e 0x135402484ea8387)) (q (w 0x152474b40498306 0x1f9408e8d788407 0x162c61981470aa6 0x23a40d788b50b6a) (w 0x14bc2a7884f1792 0x139c48680f50082 0x24d472a8fc709d6 0x64426a81d50092))) (q (q (w 0xe7a024c0a70306 0x2a32053c28d050e 0x1364641418380e2 0x4041b0874a8323) (w 0x26bc51e893f01f2 0x1962146c2e50652 0x16bc03a82c59bba 0x36fc11882331be6)) (q (w 0x49c4f8820f07ba 0x13f423e8e1480eb 0x18ec2888bc709f6 0x16f45e0869b0d32) (w 0xecc53883bf0b72 0x181c2ea840103aa 0xecc2dc8918860b 0x133434c84eb1aa2))))) (q (q (q (q (w 0x2fcc438884e86bf 0xeee49688db036a 0x244c1e183051231 0x236c49680751246) (w 0x49c019893503aa 0x13f441483d1044e 0x3d41dd890d06be 0x12447f81d5024e)) (q (w 0x23fc09381c500f6 0x1e045bd40758092 0xf4c17586f70dea 0x349c7268327129e) (w 0xb241ca82cd0726 0x23bc0408dff0296 0x75446d892d00ea 0x49c03d8033126a))) (q (q (w 0x82a03ac04911fe 0x16bc0e2c2d3070e 0x52c1cf839b00fa 0x7d448c863d1ec6) (w 0x24b43788a3d116a 0x49c019893503aa 0x7d45e5420b913a 0x28f437a88b50d26)) (q (w 0x82c233830583aa 0x82e44e8033126a 0x3a2c48c81f51169 0x36aa1afc1d5170a) (w 0xcac02a84031762 0xe4e0938e4d173a 0x1d0c3b88d691d6d 0xe4473587770306)))) (q (q (q (w 0xe461dc83930712 0x3a6c1c48e411d69 0x1a6c34c83270652 0x24b406085b90baa) (w 0xdbc1c843939232 0x253c1e98e5a8723 0x21b437b84fd0db2 0x18f431d83930722)) (q (w 0x24b417b81f51232 0x307c09381d511b6 0x1d444e820b06be 0x12447f8033126a) (w 0x11fc45a88ef00f6 0x12447f8033126a 0x42a105c1d500f6 0x52c6d581a71d6e))) (q (q (w 0x1dc475a80011c6e 0xca473587770ebe 0x49c1938389070e 0x39ac46c899e8003) (w 0xdbc3d4853f1382 0x16ec6da845906da 0x236c49683430dea 0x11fc45a81f51232)) (q (w 0x1a5c03a889d03aa 0x13f423e82eb0d36 0x24d409389530d3a 0x1ec02488ff0066) (w 0x16e431d8c0a8217 0x246434d82ed0216 0x82c20088b503ea 0x23640a58e371a16)))))) (q (q (q (q (q (w 0x75423f8075113a 0x23fc0198935024e 0x376a085c07b0092 0x2e146168bf5172a) (w 0x442f89c08687 0xe241a1863d0c76 0x42c1938329070e 0x33ec0a588bd1c6e)) (q (w 0x49c46d892d11b2 0x11fc45a81f51232 0x12447f8033126a 0x1d444e81d500f6) (w 0x3354124868a8217 0x175406083b3074e 0x18f400086210986 0x7d448c892d0c72))) (q (q (w 0xcc49a847f116a 0x75403d804911fe 0x42c4868075113a 0xdb400040c18416) (w 0x24b40608305185a 0x11fc45a81f51232 0x12447f8033126a 0x1d444e81d500f6)) (q (w 0xf4431089068003 0x1a742dc84fd0766 0x42c48680010d36 0x22d40fa89190416) (w 0x49c03a889d08fe 0x23fc019893503aa 0xb4a000c07b0092 0x1d0c3c2812500da)))) (q (q (q (w 0xe6c154877f0eee 0x2b34427406d873e 0x28dc361890c80eb 0x35240e588ef101a) (w 0x16d419681f31dee 0x20bc0ea847f116a 0x23fc01989350002 0x16d2060c07b0092)) (q (w 0x40ea80f50602 0x234404887e48217 0x35a092c3a9124e 0xb4440681c10142) (w 0x49438e839f058e 0x3002092c89d0986 0x358c2c8855708aa 0x1bdc16886d90df2))) (q (q (w 0x494486853b073e 0x227446d892d0802 0x496019893506de 0x358c60f84791381) (w 0x14ec2c88fff0e02 0x11dc23c84f88417 0x2e32182c4550952 0xf4c2d6840d0e3a)) (q (w 0x1e043ea89c10c7e 0x7ec0358b528687 0x116c48c840f03fa 0xc141a1844f1946) (w 0x1b6445a87b70f72 0x21b460f86f90d26 0x236c49686f71d2a 0xb3416482c703aa))))) (q (q (q (q (w 0xc1644e82d1101a 0x22d21a1c2991765 0x2245be835f88fe 0xc54277834301ae) (w 0x70426483050a5e 0x2034085820b121a 0xb1c16882c9059a 0x227409288ef073e)) (q (w 0x24b4441836f0182 0x20bc49a81d511b6 0x12447f80330002 0xcb41af40c180f6) (w 0x306060884e8217 0x14bc2a184bf0609 0x1364087823709d2 0x28404488ef0fca))) (q (q (w 0x22740ea806b0072 0xcc49a884f06de 0xf405b4125921a 0x2fc06a80cf051e) (w 0x15242a18bc9097e 0x7fc05d8c8c8417 0x43c08b87e5180a 0x82c18a8ef702b6)) (q (w 0x6bc406890d024a 0x23fc03d884f0356 0x68c000882f0092 0x42c36141258182) (w 0x75442781af121a 0x3040928033126a 0x20bc02488ff00f6 0x11441de40018002)))) (q (q (q (w 0x1ee1b78d028093 0x30639986110da9 0x3e42085c55d0159 0xf145a741258ae2) (w 0x136408884e88417 0x394350852c846f 0x1354364810b0aba 0xa3e30e8ad08217)) (q (w 0x16a46f489891195 0x13ac2ca8e64860b 0x23143b743439a0a 0xe460de816286bf) (w 0x10740768b8b1615 0x57466c81630756 0xe4e2748b2b0b2a 0x2c2c66c8cd71955))) (q (q (w 0x1acc26c83af150a 0x36cc1a143938726 0x30ea1a1c39312ee 0x42c08d43938e56) (w 0x150c2748d051e8e 0x4c4285410b89b6 0xeee29d8d96872b 0x5a207c6171411)) (q (w 0x13a220ec78d07ce 0x1146297853b1352 0x3552230c3c91ae1 0x1aec6ba44678caa) (w 0x12fe2a48e7a8953 0x35b226dcd6f1169 0x1c844e18b5f0c32 0x4e417a44e19166))))))))) (q (q (q (q (q (q (q (q (w 0x1ad473d834d1ace 0x3f8c2d5854f0a8e 0x1adc19a8a970c1a 0x1c844e18b5f0dbe) (w 0x257427084d51166 0x156c2a78fe285eb 0x33c4789856f1cf6 0x1adc26a84e105ea)) (q (w 0xbd645987210dbe 0x26146b7861f01a5 0x34e17a88a51166 0x132c59342f59842) (w 0xbd47ce8f130c22 0x22cc39086df0d6e 0xb0c13e40d381a6 0xd363968c8485eb))) (q (q (w 0x2b42069c0d31169 0x4e44d644cb8c3e 0x46a270cc870276 0x12f473d450b8022) (w 0xb4411a453f8962 0x149c2f18a928b77 0x18446b945278d56 0x1a3c14f82f48b7b)) (q (w 0x1b3217ac3470d22 0xecc56e45dd8c22 0x17cc0338a508bc7 0x149435a45ed8be2) (w 0x39e07180e70a12 0x14841fa80ed0d69 0x135407384e909d6 0x19721fac5a90d82)))) (q (q (q (w 0x191471e45258d82 0xfd230bcf910c1b 0xcf41fd43f58026 0x1c4533433d8e26) (w 0x24ac1fc407780ee 0x365c41b465d95ee 0x1b262a1853e8d87 0x2b2365c1b50b21)) (q (w 0x126436146f1826a 0x1b0e36488a70a5e 0x22d2364c6bb0de1 0x2b0c45346f18d6e) (w 0x1c766148cb48df7 0x3332262c4c501dd 0x1afc60647358136 0x131c3108d988ee3))) (q (q (w 0x19842ba87708eef 0x14962fe85248ee3 0x16623c6c0891ed9 0x1c8c64947ad8a7e) (w 0x35a3e2c8b50f73 0x1b0c2ce47cd8d06 0xfdc6a046c38b42 0x232e09a898c90bf)) (q (w 0x20da474ca2109cd 0x38c1d649139ac6 0x249e2548d7f14ae 0x112a49ccc351c35) (w 0x10741e2852d01d6 0x6428540eb89aa 0x254e5c787aa8a17 0x10e27380430a59))))) (q (q (q (q (w 0x3142085c8cb0215 0xa0c4d2452d879a 0x25de2bc88b48507 0x1c6469682c31459) (w 0x1f1445942c38dbe 0x341449389ca8f8b 0x1cac3d6498989aa 0x1bec4bb852f116a)) (q (w 0xb0a37dc7c50882 0x4ec4c347ad8e46 0x14ec3d688b28f8b 0x25dc45a86bf114e) (w 0x261e41b88570a5e 0x1dc3d5410b8216 0x52c29e853501ee 0x123443e88b3028e))) (q (q (w 0x227c0858e7b08ea 0x20dc0d386fb115a 0x25dc6ba88cb102e 0x22d45a0811d0d7e) (w 0x51a085c98709aa 0x107437280eb1f62 0x215c297810b1146 0x205c41b81a70df6)) (q (w 0x1afc6bb8d751196 0x22d45a0811d12ee 0x12fa075c98709aa 0x187c19a410b8a86) (w 0x1bee51288b4897f 0x1bec25f87270da1 0x22d435f88cb1162 0x1efe23b87be897f)))) (q (q (q (w 0xd1e1a382911f05 0x2a540808029135d 0x20e641c881e8053 0x16cc3d98cb10091) (w 0x1cfa018c0310516 0x122c63445b38baa 0x2b8c2c7473f87f2 0x8cc51484051016)) (q (w 0x1ece0ea803d0072 0x11ca4bbc1af1099 0x39ba239c3cb0162 0x162c29784730af6) (w 0xd5c56a880b12ee 0x242c27c87b30632 0x1a0c34286790aa6 0x38cc38f82070e56))) (q (q (w 0x464312865b0bf6 0x1ad426b84cd1136 0x16ea239c8ed0d8a 0x137c50145bb841e) (w 0x137e26f86e88c4b 0xc62374c1110631 0x3e442e547b39716 0x135c28584ea92ef)) (q (w 0x150c2a48e7c930f 0x2656168807a931b 0xeb41d586070849 0xaa422a89c0934b) (w 0x307c1cf839b0df2 0x13455249ad99fa 0x3fc004404f809e 0x25e47998a668013)))))) (q (q (q (q (q (w 0xc162ff8304937f 0x278a2ffc69d1d35 0x6c00a801f0066 0x2d143aa897093a3) (w 0x278e0d380228eab 0x274443f88770736 0x7c00a801b0056 0x1541cb49eb870a)) (q (w 0x3934766832b117a 0xadc4a24397824e 0x376215bc39302fe 0x375c2c5858f0a62) (w 0xc9c75a83289407 0x150c2a488dc9413 0x294635d8710946f 0x1b22182c5d50609))) (q (q (w 0x6fc7bf46c98ae2 0x2a362a48fa094e3 0xe5239ec7230e79 0x1b04270439589ba) (w 0xbd61a382f489c3 0x19021a3c1cf0dfd 0xf4c5474641822e 0x2a3e6c68b728dff)) (q (w 0x267a249ce030925 0x2f54461499f8712 0x12ee0d484ba9187 0x109a4d6cbd51359) (w 0x130c1c94a93814a 0x1bf631486fc952b 0x2f32306c3c10c19 0x373a54bc72b0dca)))) (q (q (q (w 0x27b45264aa586da 0x251415a85f293db 0xe7215ac6bd0d52 0x12c424b4ac38362) (w 0x2bb61368b3e95c7 0x2c2e36c85130ded 0x8c22dbc2810b6d 0x15946bb4b27972e)) (q (w 0x152478e4b3f8d7e 0x18446c34b438a86 0x3c60d580f0968b 0x21762b3885d1629) (w 0x177a58ac0770ef5 0x102a5a4c2ad0562 0x28025a7c40d0092 0x9b43354a018ac2))) (q (q (w 0x293475284910ca6 0x34f45b6840f04a6 0x1b3435289990986 0x18746c3440f8c3e) (w 0x23144b4884c96a7 0x2dce4ae882c92d3 0x2dee2ce84630b41 0x2b725bec3b31485)) (q (w 0x83c4a04b81879a 0x37c18f8b9e9283 0x1d9c3a0873705d6 0x30f4016828b0b62) (w 0x33d218fc5a7175e 0x3b725c2c4d70a86 0x32cc3364b6b96d6 0x247604d891c8cdb))))) (q (q (q (q (w 0x2e3637285730e31 0xbbc5768ea704f5 0x2640f98b750636 0xcb443f8e5f0266) (w 0x1d445fb8ee484f7 0x16cc5b389211602 0x163c2a98557126a 0x37842c885330a72)) (q (w 0x23b446b83911216 0xcb46a4894b122e 0x9ec0e5880b0356 0x2a144ac41cb909a) (w 0x72c76e82f1138a 0x181c1ff41cb865a 0x14ce6648e5e84f7 0x13a4a5c15d02c6))) (q (q (w 0x3ed44d7404f8096 0x2243f14959947a 0x196c3e04b01812a 0x21340788385126a) (w 0x1fc1688e191242 0x3c619688ed1136 0x13243e0c9e91269 0x1f02078c0f11016)) (q (w 0x25ca078c0f10986 0x242a3e0c4d70a86 0x14cc0ae40f181e2 0x242c08b81bd0722) (w 0x2dac0b140f181e2 0x14ce08b832d0afa 0x14722bec1171295 0x248419383850e7e)))) (q (q (q (w 0xb8c35686b1019a 0xc644058d4f0d4e 0x11401f8b39122e 0x4cc08b83b3079a) (w 0x23f449a8e5f02a2 0x226c476811d026a 0x11cc2e4404581e2 0x7f41e889211d0e)) (q (w 0xc6427e8dbb03f2 0x1aac35984cd0d5e 0x21fc02284eb0d4a 0x23f449a8e5f022e) (w 0x14cc476811d026a 0x1162be83311262 0x11c26b80b10aa1 0x352a0fec4eb09de))) (q (q (w 0x135c27e8e6f07a2 0x11ce35e84cd0d5e 0x147c3a884891099 0x11cc4b9842f0a42) (w 0x245c0668d4f1242 0x7f41e583cd007e 0xd5c1858ad51016 0x4d447e8935008a)) (q (w 0x47409981511cbe 0x14cc44d857f022e 0x116476857d01e2 0x13643a3816b085d) (w 0x144c0bd8540819b 0x1644064844308fa 0xb4456a858f081a 0x2c044058de1036e))))))) (q (q (q (q (q (q (w 0x1140ad806b019a 0x45c46b892911da 0x14cc078889b0afe 0x56c066891c808b) (w 0x114078857f022e 0xf4412784208193 0x23f426684d709fa 0x397c09a83c512ce)) (q (w 0x15f4064811d02a2 0x14e45d64045808a 0x3262c8858f0a26 0x128c24f87011381) (w 0x112463083890192 0x24a41cf836b06b6 0x21340d180f111ae 0x45c0e5889b05a2))) (q (q (w 0x11602281bb1016 0x11447e895d1269 0x326547877a808b 0x33609884dd1681) (w 0x1d0c078cbc518d9 0x5ee0d3897918c2 0x72e0a388af0299 0x7f64518d6f1161)) (q (w 0x22a43aa8ca10485 0xf440a380f51806 0x256c28288ab023a 0x162c2a98479180e) (w 0x1afc3658cfd183e 0x22b407584d5116a 0x26b2121c8a3036a 0x164423c855516ee)))) (q (q (q (w 0x22940da889f0b16 0x130c4f442438486 0xd6e46588a48617 0x1df403b8f970819) (w 0xdae32c87d90fb6 0x1cac1018e690d85 0x128e0de88a688e7 0x1c6c29f8295056d)) (q (w 0x1cac42b865b152e 0x13763958db0856f 0x6fc41b89950fed 0x147610189508a27) (w 0x2d04239811d1c61 0x3afa290c4d5116a 0x2be2299c6550cb6 0x68c2cf88370a5e))) (q (q (w 0x1b5c09381490296 0x1af429f856d0e2a 0x2294299872b152e 0x3772299c0810a42) (w 0x35a41088755053a 0x22d429988ab16e2 0x14844528401113e 0x1d2445a429d8102)) (q (w 0x42c206849d0fee 0x229414e847507a6 0x27ba14ec0810a42 0xa744538127200a) (w 0x12765588326853b 0x1bea299c3cb09dd 0xb740c345398c3e 0x34c289851c830f))))) (q (q (q (q (w 0x147629c88850e66 0x14e4442851301a5 0x34e399851d0d86 0x12fa289c48d1499) (w 0x26fc70044bf8d8a 0x27bc21a84bb0242 0x227c4568f33029a 0x20406988a7036a)) (q (w 0x126c30888a90772 0x6d437d85910942 0x34c45384bf114a 0x14bc5f784ee8243) (w 0xecc0da80810242 0x285a069c0d3114e 0x486357817d0072 0x34e06984db1145))) (q (q (w 0x34e06985391109 0x35bc0fe8b7114d9 0x229406988b50cf6 0x12fc3628539110a) (w 0x7f634d8bb881a7 0x12ee3088d4f1151 0x14763788ac90da1 0x19ec45584bb0d99)) (q (w 0x1bc426d88a3116a 0x205c28e897f1276 0x1b1425f88a501a6 0x12ee326868a81a7) (w 0x318a03bc0770295 0x244c45944bf8aae 0x281c14e88b289b7 0xa7645280d31162)))) (q (q (q (w 0x341a239c4a308e5 0x1efc21d44a38a76 0x14e64d685908a3b 0x3e722bec53b06de) (w 0x177a2c7c7ad0ee2 0x2d241ce82a70556 0x167e45e8dec8557 0x136a239c57f08e5)) (q (w 0xe243a044db940e 0x22c427884da8b93 0x136e453855701a6 0x6bc6b185550af9) (w 0x281c459889f106e 0x229c06988b109e2 0x6bc2be44db89b6 0xd6e26d835a8d87))) (q (q (w 0x205c0da80eb0b15 0x136c45288a706b6 0x1afc42b858e86b7 0x22941ad8553116a) (w 0x2ddc585458f89b6 0x22b425082bd06b6 0xd6c3658479113e 0x3ac40b858f1166)) (q (w 0x90c45384db114a 0x2294075858f1166 0x90e40b88a709b6 0x90a15ec2a108e1) (w 0x90e26d88a51196 0x22921adc8b508e6 0x90c2a985651a52 0x204290829c88e3)))))) (q (q (q (q (q (w 0x181c2fe88a31152 0x205c1218471056e 0xa7645a888506b6 0x34c458887d140d) (w 0xc2412142b78486 0x1cac32d829d0613 0x373214ec243116a 0x49c5dc88a507a2)) (q (w 0xc94195869b023a 0x83c2b683091292 0x1aac79844718486 0x229419286bf1b9a) (w 0x47409383d10d36 0x19546f985df0bb6 0x83c40b824308e2 0x22d4395829d1156))) (q (q (w 0xa761ad8243110a 0x1594395885716b9 0x892238c6bf0486 0x964130847380b6) (w 0x136e16d861503e2 0x22a44b883d11ae9 0xd6c19c847109b6 0x198c32a829d01a6)) (q (w 0x22ac35f82430aca 0x15fc13588a281a7 0x11c645288ab0486 0x33546d883bf165d) (w 0x42c23884c30c42 0xd6c40b866101a6 0x34e121872b053a 0x1ddc1638ac30fed)))) (q (q (q (w 0xd6c40b84711d5a 0x90c3958309053a 0x3ac379410b81a6 0x3a9c29f868d0c72) (w 0x1c5436b86e70dca 0x22cc08585650d7e 0x215c39580d3056e 0x34e45a829d0486)) (q (w 0x34c45a856d1619 0x34e1218857053a 0xbe2075c6351f11 0x824593410b891e) (w 0xa762b48b128487 0x1ed215bc45914e5 0x1e4a17cc55f0ad2 0x47c65b43098222))) (q (q (w 0x11c60178cc086b7 0x136e2d485fd19c1 0x2782290c5ff178d 0x27c19b453f8e62) (w 0x117a2c7c15b02ba 0x1d7c0828b9d0712 0xb40f4876d0ed6 0x3767c780dc88bf)) (q (w 0x2e9a2edc03311bd 0x152429945df8aea 0x17fe09b885e8a67 0x3322378cb6701a5) (w 0x33cc069414f829e 0x1c060488cd08df7 0x1d1e1728aaf1079 0x2f8a3bbc375101d))))) (q (q (q (q (w 0x774146479386c2 0x1f6e2978a1a851b 0x3c02133c2670e3d 0xb944ab8329055a) (w 0x1d862a48760855b 0x4e44b147f7822e 0x20de1f5841e902f 0x20f242bc28b0601)) (q (w 0x114416485f956a 0x221601b844490fb 0x23c244fc03311e9 0xcc47948a38066) (w 0x229e22d8c0a914b 0x28e226fc4df0041 0xdb43c048a98d2e 0x22a645482fc9157))) (q (q (w 0x34a3edc7db10c9 0xd9c41f40e181c2 0x271c0aa833490cb 0x297c41f415580ba) (w 0x2c2c2be48ad8102 0x355c1e28b028afb 0x2f22457cdad0c16 0x124427483510a3e)) (q (w 0x9143f285f515de 0xfb44578093013a 0x182c3698c0709aa 0x384454342458d72) (w 0x20bc172824511fe 0x182c56d8acf01a6 0x12bc06942458d72 0x124626c823709d2)))) (q (q (q (w 0x227406982e51e89 0xa7e14f8652895f 0x2f2431285e90d15 0x2b5a2f4c42707d2) (w 0x164c48681b5098e 0x17a41638074915f 0x1c0c49a829f115e 0x20bc18c835106ae)) (q (w 0x12bc38882f10222 0x91444e849109b2 0x182c0008f811232 0x2c7203aca610d72) (w 0x20bc505890d036a 0x227403a806b0e22 0x3e0435c860b048a 0x1244381837f0002))) (q (q (w 0x3e0448c8245113a 0x1ba2248ca610002 0xb4470344af85e2 0x1b4c19a80a1101a) (w 0x3e0448c86b90c16 0x1d40358245113a 0x424884af01a6 0x25c04687e480eb)) (q (w 0x13bc08c8334811b 0xeec48640979c06 0x24d42c984918932 0x118c4278bc91f8e) (w 0xfc41f489a5012e 0xfa64418429084a 0x124649a8491109d 0x2ba424845938b26)))))))) (q (q (q (q (q (q (q (w 0xf144d283f1084e 0x1ae4369824507d2 0x182c441807514c2 0x2ca41d743e99416) (w 0x1b4c27380970d5e 0x164a04bc6b90c16 0x220c20d8097069a 0x1d41f486b914c2)) (q (w 0x402418c4097848a 0x20bc19a81b10837 0x1f94275809b0d66 0x220c20f83f102aa) (w 0x1ae430586d30002 0x2344068245113a 0x55604b807507d2 0x227400084e50835))) (q (q (w 0x1ac43698245066a 0x6c435c860b1652 0x244417808d101a 0x1d40aa83c50fca) (w 0x51420a424587d2 0x6c447f8127048a 0x24402c882f1b5a 0x25c0aa83c50fca)) (q (w 0xfa4035808d101a 0x19bc2e6407580ea 0x25e1b489fc811b 0x52a0a2cadb01a6) (w 0xda452d415580d6 0xfa62aa8fa4848b 0x34c1988f35105d 0x2a040a2889d012e)))) (q (q (q (w 0x282c69e86d3121a 0x1d447786b90c0a 0x16a40468304828b 0x2c7a046c6050002) (w 0x34c198882f036a 0x712182c919145e 0x28c406941c58712 0x22745678adb105e)) (q (w 0x2434540808d060a 0x18145058d3d0da6 0x51403a88ef0d72 0x236153821680eb) (w 0x1d0a03ac67b00e9 0x17bc735812b005a 0xca46df82fb05fa 0x51617280051456))) (q (q (w 0x1792182c6671895 0x2f1c0e4441586d2 0x77417280050486 0x106e02d88788393) (w 0x1e32248c13517c1 0x5940c045938376 0x60668f80d282cb 0x28e22f4c11701a5)) (q (w 0x14ec13b4605947e 0x19ee3578c268c17 0x67235cc7210585 0x79a0cec0bd071a) (w 0x79e25b84ab1a4a 0xeb21c6c0171e4d 0x3a4c44d44b79666 0x309c3598cdc8dd3))))) (q (q (q (q (w 0x46418a8db28e23 0xdbc41f43159786 0x33c14980b68f1b 0x1ab43d940b781aa) (w 0x2ec2149c7151292 0x1434e82ed1d36 0x14d629a89c08f67 0x20fa1c6c01d0719)) (q (w 0x27e441f487993fe 0x22c64ff8840915f 0x3442179c2f309bd 0x1f2470944df840e) (w 0xca410480050ef6 0x1bd2104c2e5024e 0x822459c3731d72 0x1dea104c2e5127e))) (q (q (w 0x1449f89fd0f92 0x25ac41e47c985ca 0xcbc06988b585ca 0x1adc7f086d1103a) (w 0x1b466b986230e52 0x1adc38c85270e35 0x34a293c5650e52 0x15ac33548cb865e)) (q (w 0x329c5b682531d5a 0x13a4385850b1bf6 0x1b3435086a50a96 0x187c76c807515a2) (w 0x244e39989a116c6 0xae4136865319f1 0x27b412983a684db 0x19aa129c4c30d1e)))) (q (q (q (w 0x24c468825304da 0x1a94653848b1332 0x244c3668b5f081e 0x187c368807516c6) (w 0x1b4447742538e66 0x2a4a129c25304db 0x3bec58380670b2e 0x188c03a800104ba)) (q (w 0x20bc4c780a50666 0x3f1215cc26d0da2 0x188c2148e710a86 0x2f22207c6d104da) (w 0x36c42a1854b0a26 0x188c39984c316da 0x94c20783bf0786 0x2da2207c6d104da))) (q (q (w 0x23fa197c32f0222 0x50c08e812714ae 0xcbc069884f01fe 0x20343f281b10002) (w 0x1ac04e80a30126 0x9b415c8253081e 0x260c27441438da2 0xf041268eea8363)) (q (w 0xe1c2e4424d8972 0x9b61e28ef284a7 0x1b842a3804309d1 0xcbe396889a8573) (w 0x39f2207c1871979 0x269c25445138ade 0x1941ff459780ea 0x172666380d280cb)))))) (q (q (q (q (q (w 0x28b2329cf9119dd 0x1afc2ba893d091a 0x379c31d87aa8aeb 0x3ec0818d4d14ce) (w 0x27f437c86950db2 0xb941ba8d450dee 0x26cc7e988148da3 0x11dc2f546e181ea)) (q (w 0x11de1ba86d10dee 0x22722f5cad301a5 0x15ec797491392ba 0x24ee35584ea923b) (w 0x16842d185691319 0x24f65e2877e8b47 0x263473e855f0b39 0x167610185a30962))) (q (q (w 0x20d2248c3e70921 0x4e428345a3953a 0x3f607e8b8e9297 0x1dc43d687b90a25) (w 0x2b72289c6bf10a6 0x3a3451c495181ea 0xf0c242496b86d2 0x10442e08970890b)) (q (w 0x2a52208c3d10826 0x6fc54544138c0e 0x17060d181270296 0x1c5a29fc4bd0a7d) (w 0x317a4bfc663183a 0x25c44d49838af2 0x263e26a835101ea 0x10f426a811718ad)))) (q (q (q (w 0x294430e86110882 0x154c6298834822f 0x6d403a843d1c36 0x45e0698117102a) (w 0x31e44e981910fad 0x1aec08b84d5077e 0x45e44d898f01a6 0x20d2220c52f1555)) (q (w 0x2d42370c88d0dc2 0xe14735872704fe 0x1ea441a86e90a9a 0x154c44e85570d6e) (w 0x221c0da8cfb0b46 0x45c4468853112a 0x22722d1c89b089e 0x168c40a8cf30e4e))) (q (q (w 0x14ec55545a381a6 0x268641a898f86d2 0x162c700863314cd 0x1d44498895110e) (w 0x20d429d80fb0206 0x113c07a8351099a 0x168c71a888d1342 0x26ca08bc1171136)) (q (w 0x168e07a889b1342 0x14bc6758aab01a5 0x214c2bc89891afe 0x226c44e8e9301ea) (w 0x20d455986e08c67 0x168c40a86331d26 0x6ec69f45a39136 0x111c2b7833c8c67))))) (q (q (q (q (w 0x147c2bb8e7c867b 0x15fc03a89390dc3 0x24e62d189cb022e 0x1f5c20e80ed0c49) (w 0x214c52b8d7f0952 0xf142d586e10d76 0x2b744e589391806 0x3b62d1811700ea)) (q (w 0x34a254c57b1139 0x15fc5f542f185e2 0x171c66e46e1822e 0x13bc18a8db30da6) (w 0x171e27486b30d4a 0x13a426b84a91cf9 0xaa47c6806e8953 0x162a037c39b073e))) (q (q (w 0x1b8425447d78a62 0x3562254c5a3022e 0x268c38a45a38e4e 0x227435b86610e4e) (w 0x1c9c24487188dc3 0x39f444e86b70dca 0x12a437488350dc2 0x14ca08bc89b022e)) (q (w 0xcc49444a9822a 0x69c07f8f8c8a67 0x28e41408e8c8dc3 0x24e61b280a7073e) (w 0x36b24d0c52f0e91 0xc3c12f49a3826e 0x7e4069430f84b6 0x7b60f680d283f3)))) (q (q (q (w 0x34a198c33101a5 0xc640694317862e 0xc6e18d80d28633 0x34a08dc2f70235) (w 0x444069410d821a 0x44e08980d28223 0x34a186c30d01a5 0xcb406941198232)) (q (w 0x7ce0f980d2865b 0x34a177c2ef01a5 0x7d4069437986f2 0x7ee0fd80d283eb) (w 0xce219ac2f70669 0xbdc19b433985ee 0x7fe17b81fe866f 0xdfa102c2f70409))) (q (q (w 0x25cc069437f85ee 0x269e59580d292e7 0x34a4d6cb3101a5 0x28cc06949b3950a) (w 0x27b658480d293c3 0x34a1f2c3e501a5 0x259c0694a079866 0x282e63980d292cf)) (q (w 0x34a516cd9101a5 0x34e40694a339786 0x28fe6d780d29473 0x5f2526caf301a5) (w 0x31e4069417d85ee 0x2ae05580d294a3 0x34a52bcdbd01a5 0x271c0694a5b9746))))))) (w 0xc4e18980d2938f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2080933),(1,144296340689158281091032394228289358675972),(2,67),(4,238706724847099912),(5,125908847091913),(6,609136020754357694537387278470),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,80273342496796),(20,29139205824517),(21,1335320),(24,59928820097061),(25,16979533911),(26,62871669742819887916654734),(33,5071152112789361013403091452731526),(34,138550613057660),(36,1459221260285812740),(39,5838544903),(47,609138438938087832520227323912),(50,69521425946093487897444506),(52,7305658333200229924999),(54,144294180267719673645361034118545182703620),(55,2150158270771006118242927549612052),(57,328789163828887559),(58,2040039),(59,119988581118641876454522898),(61,68722698199057),(65,9445881440274957803545),(66,463926290983280672),(70,17614340000019892293831589929423274023),(75,8389042196),(83,7315234848),(85,120960708714548),(86,1108007568822427798),(90,9371981927315749019673),(91,62871669612198455084646532),(96,136904567431352),(97,139103590490260),(99,68723033743380),(100,2150168177011292778917105923964932),(101,140754468610253),(102,1148541614467260563),(105,1474612),(110,28412966719607987209674756),(112,8412152194057900466201),(115,74357276821027540949966995),(117,17613751723477724889580296993608187910),(118,9298280527665604337704),(119,1153061707440586897),(120,122406174350330066272149510),(126,14647012048045386948629),(131,17614238573116594006839822205619388460),(133,126457260597391),(134,84122639949876),(136,10000425012),(137,84122639835188),(139,1135044006570106920),(140,10000310324),(141,684629066775560245),(144,574473397017020715468198314121),(146,1031446924644434117),(150,262473513614020486333089488917),(161,136904298537032),(162,3911164655021572136998),(167,6789217054780443140229),(170,75318694191126),(171,136347495702561),(178,5718905027003175641100),(179,15089733919008555704326),(185,5387052824445118062613),(187,51130847731741),(188,24741763350557),(189,3911007003743766126598),(190,70126147096801535897665589),(191,1153061709118496990),(192,84672462872628),(193,40134322102279),(195,102266460979345),(196,7674638251220450508936),(200,13154820243),(202,68723033915428),(203,9334863232799689334808),(206,9408839372927153684625),(210,328778717394550801),(214,684626314707345432),(216,120960372940853),(225,32040334703973305313345580),(226,3910993497343937282064),(227,33551602609416438540681262),(228,3911164655021102276637),(229,123615875086324776118198292),(233,15369576611),(235,2150150837085292667578302660231172),(243,68010121084113462272213138),(244,10773348923201055662084),(245,10773348927599370608644),(246,95119098552372),(249,92919806599220),(250,125905424130100),(252,95118829854772),(253,125905692565556),(254,56629546868777),(255,774711505958502453),(256,1026915284316102788),(257,140752589529248),(258,1026915284114505781),(260,309517049565627119885565108249),(261,115462211051653),(264,463926292795170823),(266,56630687506439),(267,2150187988283678258524364005031976),(271,95668787273862),(272,1035941177416278183),(273,98531217785703672605704233),(274,126455515504774),(278,5460799251301416796197),(283,14765432979),(284,1955571067137462280200),(285,10133848102),(287,463910896545333273),(288,486445391383273513),(289,27490945146916),(290,97315168100384),(291,1033125767164584837124),(293,3689740657049234284569),(294,8560320687229332037801),(295,119860794826885),(297,213862125658156),(298,1787976885251268612),(306,2213847997219260760069),(307,631423777755140872551546732710),(308,7637857366808617689224),(309,463923544016363545),(310,70126184003803228830482565),(311,138550814466100),(312,139641533702152),(313,262474117892480867309090684934),(314,391853302507347993),(315,1033125766064871882756),(317,8597146621932096512134),(318,102266259734690),(321,262463237892195271317433557014),(326,309517050082104426002456453142),(327,139104932782281),(329,42540468488704678120736745594021126292),(330,1153052362061512877),(334,1153061707440578720),(335,1135037413527748797),(341,56629546836000),(342,2150190453584585937943940529537028),(345,980481760485000033621063688206),(346,631425288912419899384035377314),(347,68727664648261),(348,76472749431397802812129414),(350,15905955972),(352,8302021209458690121872),(353,77380661434359819607441570),(354,33550569483644323670048772),(357,436883251869720593),(362,16980385952),(371,3800421132488487018521),(372,609138438975003871660595593416),(375,12550823988),(376,12013690932),(377,9076816011044274528403),(378,9445777915214869012642),(380,9408852910117939150934),(383,238718270792957957),(385,562979092895604761),(386,9445881510652964102334),(387,12684894256),(388,1135006621899997308),(389,140202833682585),(390,103916265185332),(391,70124376051729629281689736),(392,139652808810604),(393,1112492474402897972),(394,120958628569221),(395,828760198978109492),(396,846774597487591476),(397,846777896022474804),(399,144296839433615389063690686815651437387782),(406,101716168220724),(407,1157562004707180584),(408,136901614051380),(410,101716101103669),(411,136351858360373),(412,136351858229301),(414,9408947489558740263112),(415,3763527633344072458260),(416,269902968788186869195566759980),(417,5213156216205652856548465168294036),(419,574474001627545014367587459225),(420,1139536063473451095),(422,139104933036233),(423,8560329692229227577479),(424,14094540948),(425,1108009767241474203),(429,17614360195764927892965315670062587908),(431,16912654389),(433,68725651234845),(437,18445188599786478631996119143256629266),(440,454903698095841285),(443,1135030266232520901),(444,139100906020916),(445,8560226109437798195345),(446,328801257114370053),(447,16912982069),(449,1013430876867526816),(453,32038674262801896899411984),(454,981900731069595794),(455,9371945884229978734734),(456,1013411081496985736),(457,9408884439714115485872),(458,1108003719121936531),(459,391847254589407257),(464,80273342496835),(467,1044958822098567304),(468,125907571515539),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(474,730406688509696678035254820870),(475,3911007003743766126614),(477,68725986951197),(478,1459221259950268420),(483,8560320698774204096645),(487,1026932878649892996),(495,68722496970784),(496,11953940563712092479558),(497,12027736546106405347334),(498,140204712501300),(500,53332421566486),(506,8523427206779433664659),(508,963883583378350214),(509,1035941177416278150),(510,9335183030162929844424),(511,1035945575865442438),(515,130300517253180),(519,62871005538427247334113413),(520,71334039844705392101482597),(521,1148544913673625776),(522,68723637919785),(524,563003284902903825),(525,74357719596926305678991495),(526,8043748802220925706402),(529,6789122479188066500624),(534,53330475188253),(535,1135030266031128724),(537,4990022472863264430258460295430169),(538,19949194611138482535448580),(539,2213847995020170379270),(540,68726255132717),(541,15053020595190753755202),(543,923326993851793540),(544,995364241152581652),(545,436891499951816712),(546,932334193106534532),(548,53330475032593),(549,986377388634980484),(550,119860593524899),(552,7748321630426986422324),(553,51132458672198),(555,1148557009711014095),(559,2150183032290694211254387390742549),(560,125909182554260),(563,1153061707440439407),(566,9999654941),(568,262470492037476336092465086485),(569,126455515504777),(571,20771337602317833480787848560290103325),(573,463924642991120452),(575,8389042212),(578,70126147137336682128670873),(579,9150661540731674001528),(580,105009870503965),(584,118211393167513),(585,68010194641375386232037509),(586,1153060607593316540),(590,47833453936662),(593,563003285104205849),(595,936860884424458385),(596,123708816695429),(599,103366241058963),(603,8560329691126360490116),(605,8781695128562264572077),(607,436896997912944672),(610,1153061707440529553),(613,139104932782249),(617,108312969494662),(621,127008962420909),(622,1148541614937571529),(623,1148545463832068135),(624,1040453574143000708),(625,262463237855234218180017823750),(633,77380587629361430081011912),(634,1044949476249731207),(635,17614299425299583302691257629165535298),(640,1148553160883421371),(643,122060220711062),(645,98966248267911),(646,140202162593927),(649,9408979009258304897064),(651,441403896880578610),(652,495452589698629695),(653,6912925703),(654,1010191112391524742975638306882),(656,47833655091207),(658,127008962699471),(659,77078208528443739909718206),(660,1148541614937571481),(661,1153061707440685264),(662,1031445275376517253),(665,68177841971287),(666,20771337599837721755952508793843449885),(668,309514329667076999896671682592),(671,139103322226893),(672,307041169708493860410606764060),(674,1153060607929073883),(678,34088887230489),(684,139654957301847),(685,139102650998985),(698,9445881522746920943823),(702,309514329777703414545927897117),(711,74960042364633607356711057),(713,936832844864520327),(715,77380439947316950916989088),(718,9445881507350603628584),(719,17614360255194815450199050153248342034),(721,140204444344510),(725,15436906723),(727,3288719382),(728,88255311515560969450618884),(729,255046176790539395337235800130),(730,139647976374296),(731,486444291670286381),(733,56627600433160),(734,140204444524769),(735,554003234219024457),(736,8301791526423221575705),(737,70126147051756743531069572),(738,139104932864184),(739,9187469441792596050068),(740,846777895754080308),(749,1139528366891671624),(750,140754200477925),(751,9408956492909435781240),(752,932333093527847048),(753,14429618245),(754,34088887427113),(755,328789163828887577),(756,10268876852),(757,63475837256996001871011892),(758,74357719601440902302081201),(759,55528894382125),(762,1071984270166769830),(764,140204444524728),(767,1040449725516685447),(770,563009333827641380),(773,309514329703673219129381273604),(774,127008962617545),(779,1040457422635385037),(786,9076816019291618295955),(787,40133852315665),(790,7181492262),(792,1148557008301646014),(793,689133216293068933),(794,1002753497152480338513062150150),(795,139653077540880),(799,1639370194458083372),(800,8412661163496614076548),(805,973052910991602402545413726274),(807,436896997510029337),(808,626467786025566774630070681732),(809,1031445275578392782),(811,201218077802542),(812,201218077605934),(814,9408879935014238273736),(818,1148541614467727558),(820,9335097462319832735945),(821,1144045712428351662),(822,2150190459931741683865219334553604),(829,1026945523033211012),(860,77078356174465468966076578),(865,4612122917074501124125),(867,1040455223410835663),(868,136903896260761),(869,53332488618009),(871,140204444156073),(872,2535563671553291239534039881023517),(878,7181492294),(880,29140078272537),(881,16912310325),(884,138549739888680),(885,628949711544995949054438998202),(887,563009333827764284),(888,1148555906038005812),(893,1153058405080047668),(894,98964436107371),(895,436896997912944662),(896,905324690909896839),(898,1153061699789250623),(900,76775349870719781553152165),(904,68916151244425195292885124),(905,140202431144134),(909,1153061708313116862),(910,56631425908743),(922,7785431311701242953865),(923,1751936540138848260),(924,47834259308569),(925,1769950938648330244),(926,140204712624301),(927,631424986976031819071848169606),(928,1751958533056086060),(929,1823994134176776196),(930,1842008532686258180),(931,900788649783107609),(932,140202833838225),(933,262463237744544753136515039236),(934,3252489),(935,3350793),(936,1148555359436914878),(937,140204712960220),(938,1648374095245066310),(941,122407539720160235898421252),(943,3318037),(944,123708817088660),(945,8560320682276428357652),(948,20771337599837721755763337266649415684),(949,3252517),(951,9999712309),(952,140204712845519),(953,3252519),(955,684615866931126296),(956,1121523861839151144),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,1842030525603495980),(964,127008023109777),(965,140204712886460),(966,117656133484605),(967,141302345039912),(969,68725651234869),(970,3252549),(971,68725651497020),(972,3318085),(974,140204712845475),(976,3252551),(977,3318087),(978,31133049948873631759269904),(979,30528181174660752589791238),(980,14942340130748496445506),(981,14610298737421724516418),(982,9408979023552426246306),(983,136904298913945),(984,9297771570875368996936),(985,26296830035468166193389572),(986,981902380337037398),(987,1819512527466668073),(988,17114833101),(989,563005484933161020),(990,360328106927792153),(991,56630687965263),(992,123709756448921),(993,49268339290218264353120281),(994,9076798001593970188423),(995,1148536116573659259),(996,309517048569435383161589932057),(997,4990022472863264430258459691393032),(998,77682080885699778205286536),(999,137455463973027),(1000,80273342496875),(1003,563003286044237856),(1005,563005482785480745),(1006,1026900988382969956),(1008,900800198816596040),(1009,1134987379439861884),(1010,139647775719556),(1011,963850593599782998),(1012,1035908187637710950),(1013,684627416702812184),(1016,51682885287961),(1017,9408947490108965724358),(1019,1013422629590573209),(1020,140204713124024),(1021,657604719426961424),(1025,990907379897245849),(1027,68727664844845),(1032,5387052824449413259317),(1033,1035942826683719814),(1035,1013428127551529107),(1036,1139547611433074872),(1037,1008886589873487968),(1044,391858250309730311),(1048,139102583545977),(1051,8560226112736668975239),(1052,963853888912793621),(1053,1148540514956050595),(1060,140204712960188),(1064,3726571094802340061209),(1066,53330340872217),(1067,490925348289355796),(1068,563005483322351657),(1069,140754468692168),(1070,1153045214095057056),(1071,7379260632768388177945),(1072,138003474841748),(1074,117653516034101),(1076,1040449724912705683),(1077,139103590449315),(1078,68725651431484),(1079,17614238560735380225243086713983975468),(1080,262463237117301404836852572166),(1082,9445795929614452318384),(1083,10939768893),(1084,117653515968537),(1086,138550612819992),(1088,139103322169492),(1090,7637681711578803675270),(1092,131406069620886),(1096,1153060607929049303),(1099,9408884439714182652111),(1103,1139537163924217958),(1104,8389091360),(1105,1139533865389334624),(1106,1139536064412590180),(1107,4021714505176413519878),(1108,563009331076177940),(1109,15089999660526044921902),(1110,7895593813251373473817),(1111,963817602814459924),(1112,123151745196057),(1113,563017027187785773),(1114,109955995050009),(1116,8449491581455825870908),(1118,17593863946245),(1120,454900949786730537),(1121,1783494178089844768),(1122,16911933493),(1124,2150098844208105591415719610859524),(1125,136901614182452),(1126,88255274414892394825711620),(1127,2150098844208105591414070947512326),(1128,125909182521480),(1130,1116972980930379896),(1132,139644486557721),(1134,1117012568181407864),(1140,990907372111732806),(1148,1153045213423935648),(1155,1044958822098583748),(1161,118208775528488),(1166,1148540514217558056),(1171,9187478466033005797508),(1173,140203236565127),(1175,22542538678277),(1179,463922444504809545),(1180,68723033874464),(1181,16845930644),(1182,2150098843603384418175927833501702),(1183,562979093835259945),(1184,56629546786838),(1185,463922444504735766),(1186,1148555905367113890),(1187,1071984270166614182),(1188,1153061708313116883),(1189,122060220711059),(1190,1135011021490184339),(1191,8254898198),(1192,14430011413),(1193,262470492037476332790977060868),(1194,1153060608667254932),(1195,4161183766),(1196,32038969428721474224758790),(1197,1148539965200285846),(1198,17114521753),(1199,135254628819094),(1200,84122774044758),(1201,1013428127551529110),(1202,115462211010693),(1203,115462210887732),(1204,138546787033113),(1205,68726724927524),(1206,1148557009912430812),(1207,1013411081497002120),(1208,60480052568134),(1209,120960373170228),(1210,436878303664775185),(1211,8707908163813708087502),(1212,184665178854596613),(1213,9372008966515028426852),(1214,9408947493957323702462),(1215,77380661420849021664755887),(1216,1013394038865428616),(1217,9445881518898629935266),(1218,140204713124072),(1219,986396082614501511),(1220,1121518367771648162),(1221,17114521750),(1222,1013431426019033128),(1223,563003283292266516),(1224,1010196854899879905402200621122),(1225,8707894651363880632489),(1226,68722228437009),(1227,127008694263961),(1228,123709152665801),(1229,3800484196624749502471),(1230,7181320242),(1231,3154378774),(1232,140202833223773),(1233,1040449724912705671),(1234,69822882403525879189782660),(1235,115461875507252),(1236,84122639171612),(1237,1112492474403037332),(1238,118210654576692),(1239,3557064724),(1240,16712130646),(1241,828760199582089268),(1242,5387052824449413554269),(1243,140202162569366),(1244,1116976830227611700),(1245,238713322386694149),(1246,1148544912062988454),(1247,982950687764323439362969903122),(1248,262470492037476332793191841836),(1249,140754200223928),(1250,103366442524819),(1251,896305396288897076),(1252,7933005284632488460420),(1253,14765711508),(1254,1026935627428962436),(1255,574464933982412659306904363028),(1256,140204712419449),(1257,1108003719927636103),(1258,9408979025202364457129),(1259,139104932921528),(1260,490936345016475656),(1261,123709488152729),(1262,9335052421375286984858),(1263,129757943210147),(1264,1139514621251829812),(1265,657599221733793817),(1266,140204712927420),(1267,1153061707440586912),(1268,140202833739929),(1269,140200551669881),(1270,6789203547829985910836),(1271,328785314934104086),(1272,463918595072925721),(1273,1040445326731427912),(1274,1819512527802212369),(1275,127007083225174),(1276,29140413816852),(1277,3557007380),(1278,4026966036),(1279,3557007385),(1280,140752589643936),(1281,20771337609746077662833545067477958688),(1282,905307647808536721),(1283,125357748543540),(1284,10847144909993683369990),(1285,81922609283100),(1286,135254830145686),(1287,887310291930628229),(1288,454896551270432809),(1289,1044947826982289544),(1290,125908511482057),(1291,1044961022799585444),(1292,127557107785864),(1293,4612140932571314167849),(1294,12818202662),(1295,13540387581146570522690),(1296,108307264643142),(1297,9408956488510449180792),(1298,17114800360),(1299,29140279623709),(1300,53332622778385),(1301,4161183782),(1302,1031445274437034036),(1303,68726255165481),(1304,139641533702165),(1305,120960373006388),(1306,310770916827136005),(1307,1117016417478754424),(1308,1153058408234164276),(1309,140204243116195),(1310,4026966052),(1311,1139534415212519476),(1312,76171513848413715312484404),(1313,463926291520200745),(1314,1153060609605869629),(1315,77380034150470326601253037),(1316,68723637919776),(1317,9999654948),(1318,564561413225772584451523641396),(1319,563003283896442905),(1320,118210989957172),(1321,1148553160883396798),(1322,12130544221903226470881691335905116169),(1323,8117513257766230212660),(1324,3557081110),(1325,1121523861571182644),(1326,860256254814494745),(1327,29139004497928),(1329,83015275585544),(1330,114905475416096),(1331,1787965337157812228),(1332,123709890871459),(1333,9076816018191838306482),(1334,328801260268757017),(1335,1108012517094449353),(1336,1013423728363749521),(1338,56629009915926),(1339,16912310364),(1340,53332488560657),(1341,6912614447),(1342,64987068151839250660401172),(1343,88512363921416),(1344,17249017980),(1345,75318694191124),(1348,657599221734547517),(1350,1153045214564819145),(1351,14647138180724011745284),(1352,1153061706232332450),(1355,140203236532443),(1356,14093623317),(1357,140204712976574),(1358,563003286043729945),(1359,53332622934041),(1360,12818284576),(1361,68723033743385),(1362,68722496839697),(1363,74357719601440902301278233),(1364,47833453740057),(1365,563000534983155732),(1366,1044961022799282309),(1370,563003283292266521),(1371,139646365769753),(1372,29139004497942),(1373,436900845800652817),(1374,17614360195764928003663795611616092181),(1375,328785314934104084),(1376,3726571094801937383449),(1378,140202833838287),(1379,51133398310982),(1381,122406174444905658178387972),(1382,68722698199065),(1384,139104932921559),(1386,53330340814865),(1388,123151745032217),(1390,14430011540),(1391,9445804950009323200717),(1392,139104933036216),(1393,8781663611061588770958),(1394,495452589698629654),(1395,936844940499099784),(1397,29140078370836),(1398,16912982191),(1400,135254360244374),(1402,9445881521099733999806),(1403,140203236565190),(1405,1108007568553853078),(1406,135254628819091),(1407,563009333156831302),(1409,139652406370436),(1410,60480052314153),(1413,68725852823612),(1415,67625804152854),(1416,1144052860663341242),(1417,1153045214564835488),(1418,2150116177182228783602249391816713),(1419,1153045214095073440),(1420,9076870067985174544455),(1421,828750302635278469),(1424,1139536613296603300),(1425,140752589652175),(1426,1842030525804879918),(1430,1013411082570768519),(1433,15571148963),(1434,1013430327111630998),(1435,1040457422433992870),(1437,62870636617056572025143429),(1438,495452589698654246),(1439,1148541614467727495),(1440,1148541614467727510),(1441,1013431426019295304),(1442,136904567431383),(1443,463926292795432998),(1444,56629546967087),(1445,1040455222470705287),(1446,139103322128532),(1447,11953940559863398596612),(1448,77380661402821425928437922),(1449,136904298913993),(1450,138551887462461),(1451,9445881518899099295766),(1452,9445881510652762488994),(1453,7896021699202881994838),(1454,77380661402821424854696098),(1455,140754200363223),(1456,136904768676024),(1457,136904298799288),(1458,1153061709319733421),(1463,8560194582591139094664),(1465,1148556457873997848),(1468,1153045214564942031),(1469,1153045214564819104),(1470,887265758219247657),(1471,7895895594564756512854),(1472,125908510998661),(1473,140754602811567),(1474,125909182669001),(1475,2150190454793806905467598824349700),(1476,9445881522749001416894),(1477,1049454175321366676),(1478,1153061708849963198),(1479,1787965337627713540),(1481,60480052568105),(1484,1153058410314768537),(1485,463918595274252313),(1486,5838979091),(1487,4160954387),(1488,436889300592959505),(1490,121502545199136),(1493,68723436593188),(1494,1002763471934474052089535889474),(1495,56631627382820),(1496,19949194611137382822494212),(1497,13221855373),(1498,110016861820443818581393452),(1499,563003284903239712),(1500,56631426072617),(1501,2150190453584401461496005454520324),(1502,9445881522749269713084),(1503,1148536116574019785),(1506,14942159953224739758086),(1507,47832111587335),(1508,139652608147660),(1511,122060220735623),(1512,16912310332),(1513,20771337619641134942900394858547036164),(1515,905324690909896837),(1517,1139547059999326328),(1519,68726054076475),(1522,68727664812061),(1523,9408965508355497582782),(1524,56631627472937),(1526,1117010915222388856),(1529,22542136057863),(1532,32947139744644019507281964),(1533,90712461066248),(1537,125908511432852),(1539,127008492937417),(1540,1639378441399271473),(1543,9408884439714182586569),(1544,1783483730783322156),(1545,14698111124),(1546,53329871110173),(1548,936859236700397701),(1549,1153045213558153369),(1551,8389361723),(1553,1117012568382709880),(1554,68726255394893),(1555,1026936177184374916),(1558,59380540940324),(1559,463924644064911433),(1560,463924644199129120),(1562,138553499295951),(1566,59380540940356),(1571,9408974512256620175567),(1575,32989308690452),(1576,120960709066900),(1579,8412697197792869286036),(1580,47830702170132),(1581,633902378211985201893505482950),(1584,1819512526325678109),(1587,140204444549335),(1594,140204444491960),(1595,68723637747741),(1598,74357498236005667501834374),(1599,1044945627757289607),(1602,140754200477897),(1604,56631627259945),(1607,6493974569610130817159),(1608,436900845800595473),(1611,436892599463739424),(1613,1067478469435760772),(1614,828750302635278483),(1615,2150190453584290749503065928286212),(1616,56631627210784),(1617,563005485335814217),(1618,463922444504735785),(1619,1035950524204638342),(1620,463926293332353097),(1622,52232104517700),(1625,6912622639),(1628,1139548160517742812),(1629,136904768757944),(1630,7674638256168252850309),(1631,32988368994321),(1633,139103322013844),(1637,140204444549304),(1639,74357424376962982666748038),(1641,101165338599559),(1644,828750302635262087),(1646,68915560935102388437680260),(1647,120960977502356),(1648,1044961022799421613),(1649,454892702778236933),(1650,129757876101284),(1655,14765711556),(1658,125908847050953),(1661,563003285842878496),(1662,68725651120160),(1663,1153045214564786336),(1664,9408852909568585629841),(1666,14765670533),(1668,77078319064778147395240038),(1669,53327991848980),(1671,56628204609558),(1674,981897982155882520),(1675,68723637723161),(1676,1153061707239112879),(1677,1153061707440578750),(1678,123709488177287),(1680,125907571474579),(1685,720660063086346249),(1686,77380587633858430155210914),(1687,563017029805056045),(1689,1153060606586691772),(1691,1108007568553951385),(1698,563000534513369133),(1703,463926292795433001),(1704,125908175888532),(1708,140754602811582),(1709,9408852908469007302810),(1710,436889298781020182),(1711,34088417493021),(1712,47833453633555),(1713,68725987065885),(1714,140204713099439),(1715,1108003719927685270),(1716,463918595274121235),(1719,17114800329),(1721,140204444549345),(1722,135254830145734),(1723,1108007568553951367),(1725,122060220784775),(1726,495452590436966473),(1728,8560050449808729710601),(1729,9076838537839242788999),(1730,136905708339425),(1731,136904768757975),(1732,1139538264443338916),(1737,47832916992025),(1738,140754603155657),(1741,47830903496712),(1742,8449491560009442959410),(1745,139103321661585),(1746,9445881507354093740240),(1750,127008023060630),(1753,950360688592978068),(1755,1144032513120985220),(1757,463918595878494230),(1759,5838782483),(1760,238715522013962260),(1761,563003284634443793),(1762,563009333559263261),(1763,1148555359436914863),(1764,1008890439305035872),(1765,1148557009912447198),(1767,32988368936977),(1768,122060220211335),(1769,1008890439170834528),(1770,124809335308436),(1773,252559716987521837668862312452),(1777,1071984268623061157),(1778,178283314408939000453610389508),(1779,2028404386586195586886435954900998),(1780,16712130662),(1789,12685050031),(1790,15089828501747556081668),(1792,119687567288493311217205314),(1793,120959769190533),(1794,9076870067985173766183),(1795,454892702644117512),(1797,9076870067985174806567),(1798,140203236565158),(1799,633902377325933420680353144854),(1800,1139537711398584407),(1801,391853302507315220),(1805,9187514498681872695496),(1806,68726724976693),(1807,56628405936150),(1808,463918593932075033),(1809,495452590168531017),(1810,463922444504473625),(1811,968375085693083795),(1812,216195324652494865),(1813,74659581981825655412949145),(1814,55528357437448),(1815,436899746758729745),(1819,47830433603591),(1821,6308945939),(1822,129757876101316),(1825,454917443333464069),(1826,262474118076930293647676858374),(1827,98530332314965985013850118),(1828,4161232934),(1830,47833453936665),(1832,51131451678741),(1833,10773389486384832880644),(1834,139103322169540),(1835,139103322169477),(1836,10939580516),(1837,32039854985043497655459884),(1838,119989097627484737488863255),(1841,30225949706249592599789572),(1843,9408870893176205656088),(1845,222108462866476),(1846,1148545463832297670),(1850,1148544911861424294),(1851,109409662066710),(1852,9150598490336890814584),(1854,981897982156013608),(1855,17114800357),(1856,140754602934447),(1857,9408979010358152175778),(1859,140200551743650),(1861,68726725247029),(1863,2028404387190916764624879892971526),(1864,1819512527668027438),(1866,563000534983155748),(1868,77078356052834191414673556),(1871,1153061707239112815),(1872,88520954478620),(1873,88520953921552),(1876,14315123785353289572356),(1877,77380661420849020725223623),(1883,1324114371378741267),(1888,428359293447726618612752400430),(1890,1116976830361927800),(1891,9076843046387410395302),(1894,47830903496724),(1896,1148554259388268664),(1900,136904298537113),(1903,2150175607069896720337864199553028),(1904,139104932528297),(1905,15944596504596),(1907,60480052543535),(1908,1148557008704381135),(1909,125907840344228),(1910,9408956494009484279928),(1912,1139536614974365892),(1913,70126184003803232857030790),(1914,1112516666678870180),(1915,139648245620868),(1916,126455716831366),(1918,1121531562514907305),(1923,32038969473756369778688004),(1926,1044961022799544357),(1928,136904834859108),(1931,1769987775509184518),(1933,184663529318678545),(1934,981897982156275784),(1935,131407143452876),(1936,1148544363783618662),(1941,436900846203306001),(1945,391835709717291015),(1955,810731505945059460),(1956,40133852299281),(1960,9408979012007419617442),(1962,10201341985),(1964,1148557008704413871),(1968,9224371956933029675195),(1969,17045921817),(1970,124809201172684),(1971,17046151221),(1972,1139547611433074913),(1973,136347495178265),(1977,1139532215585407016),(1979,1044961022799741061),(1980,14905446626656480796713),(1982,8191286718314249896081),(1984,127008962584740),(1986,139103053660188),(1987,1000287592003346619396503273478),(1988,1819512527667970077),(1989,76473081297118850762317849),(1990,29140078297108),(1992,125908712800453),(1993,53330475188249),(1996,1002757728392889523761355890709),(1997,140204713124047),(2001,7674732831760427630725),(2006,16980385945),(2009,122406174444905658178486278),(2011,139103724937380),(2013,391853302507372569),(2014,55529364168745),(2019,16980336836),(2021,9076870067984973611171),(2027,9150485859658302169097),(2030,9445872507300859060397),(2034,77380587633794102684196905),(2035,139104932405401),(2038,463922444773285961),(2041,62871780490838325389951121),(2047,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34a530c2f71bf5 0x3a640694a739d06 0x26ae4d580d2950b 0x34a4eac9d501a5) (w 0xbdc3284a879ea2 0xf1e1e380d28ca3 0x34a545c2f71f15 0xbdc0cb4a939c56)) (q (w 0x2a5617b8e10832f 0x34a557c2f71e8d 0x8dc06946418c82 0x200e40180d2846f) (w 0x34a558ccdd01a5 0x271406941918322 0xd0e1a180d2938b 0x34a37ec2f70df9))) (q (q (w 0xbdc4c34ab399c2 0x142e17b850a930f 0x34a3e0c7c101a5 0xbdc0904045808a) (w 0x2b0e6d980d28243 0x34a43ec87d01a5 0xbdc2c74ac996b6 0x12be25780d28b1f)) (q (w 0x34a0a7c14f01a5 0xbdc2e143098612 0x1fde3fb80d28b87 0x34a26dc4db01a5) (w 0x1c440694acf9732 0xc5618a80d28e23 0x1212149c29301a5 0x171c06942f785ee)))) (q (q (q (w 0x34e18780d2890b 0xbfa187c4c101ad 0x14ec36842ff8202 0x155c23b85888b8f) (w 0x14ec37b862f0b8e 0x1ad223bc375000a 0x2bea2c4c6e705de 0xd7445545c78d7e)) (q (w 0x1d2c03987428d6b 0x1b4626a8bbe80e7 0x2662373c56509b9 0x10c01048ab89aa) (w 0x46c4b18507003e 0x13543508d05155e 0x2cd400e40439156 0x2b24ccc3ef12c6))) (q (q (w 0x258c010855d0086 0x22ac00c823701c6 0x1afc68287e48087 0x2b60218d1d09aa) (w 0x283452886e71605 0x341408d46e78ace 0x135402180ad0dce 0xeac09b89988087)) (q (w 0x380c087802b09ce 0x10c45584d5027a 0x2aaa021c4d509d2 0x205c01040ad86ea) (w 0x1b9e02185490a86 0x13942108dd11109 0x10844b284448843 0x347444183e709aa))))) (q (q (q (q (w 0x1b4426186e70086 0x19945e443e78ac6 0x745348017075a 0x150c2a486e707ce) (w 0x3ba021c4d50086 0x7f419240ef8e56 0xa1e14385b683fb 0x1afc372856f0e29)) (q (w 0xb6616c868c87cf 0x7f2210c6a7062d 0x3a7c58241fd841e 0x172a2dbc1fd070a) (w 0x19961e086450c26 0x13ac020829b03fd 0x1a8c3528ef50b96 0x18fe22e863e8da3))) (q (q (w 0x1b9e30d81f50ba5 0x10a238ac96102b9 0x2b3a40bc613049e 0x23d2442c3310842) (w 0x223403580750b76 0x4c04c8b7f0ffe 0xccc08a83908027 0x258e4328fbc9157)) (q (w 0xb94194811d1301 0xe46198839092cb 0x1d447a820f12c9 0x4541c888ab111a) (w 0x258c44640138026 0xe4647d8ed911e6 0xd0c3888a930da5 0x3b6419886fb0bd2)))) (q (q (q (w 0x23ec1c8801310ce 0x4c2de88fe8027 0x1a945c5401391f6 0xccc3674343910a) (w 0x1364613439191f6 0x1c461298ea88d9f 0x1ffa1c8c39111fd 0x22340dd88ab932a)) (q (w 0xcc24b2c83f0722 0x4c47888fb12ea 0x22340dd87ff107e 0x1fe447f49758722) (w 0x23ec4b288fd12ea 0x259630889848ff3 0x1c844b28fe511e5 0x1d447a88ff0dbe))) (q (q (w 0xe4444688fb12eb 0x22347de88f2930b 0xe444c288fd06d2 0x23fc39385dc930b) (w 0x23ec4c285dd9362 0x26663938ace930b 0x27b458d82e30475 0x83c4c283310ff2)) (q (w 0x23ec03a88f5111a 0x22ac41f423b8722 0x5840ae8ac90112 0xcc43fc823b12c2) (w 0xe4447d888d130a 0x172438184848477 0x8ec47e86fb0bd2 0xe4447d89850662)))))) (q (q (q (q (q (w 0xac4515423b8ff2 0x31c41f42af855e 0x77431f42b181ea 0x98e1318bab1c3a) (w 0x74c39a86130851 0x15f2242c3c30752 0x1ba441a858b0aae 0x1bd22bec88d111e)) (q (w 0x118c2a845c98d2e 0x1bee24180168c7f 0x74c24281e70c7d 0xbda0f3c3a909ae) (w 0xe320f3c1e70c26 0x264c21284650906 0x135c35783c30c36 0x12141d481d30e6a))) (q (q (w 0x5f433486fa85ef 0x79c30986af084a 0x74c24287350786 0x5f617b83a909ae) (w 0x28b423184ad0719 0xea426b848502fa 0x79e300834e82fb 0xeb217bc0f5131d)) (q (w 0xd3e214841f0122 0x1962c881a300c9 0x1943d880ad1081 0x147c291854707de) (w 0x24400e81e7084a 0x354407a84010b5a 0x33d423184990a5e 0x184c1a784ad0986)))) (q (q (q (w 0x269c0e983a90416 0x1942048c3c302fa 0xec42128551014a 0x130c04883ad0896) (w 0x82c309834f08c6 0xea40be89a719ea 0x25da048c3c303a6 0x2b62a88f650c86)) (q (w 0x5f64078e2f0fdd 0x79e40580091059 0x210440080091041 0x6b60d685908013) (w 0x2440f38091156a 0x151c004817d00d6 0x130c26384ad015a 0x107c035849908c6))) (q (q (w 0x184c04883c3084a 0x292c6a840098a5e 0x18340ea855109ae 0xcc61a83ff1f02) (w 0x5f62bf800909e2 0xf0c7c287631099 0x300c07a8a150c26 0x156c7e380ac83cf)) (q (w 0xd3e50a86130786 0x20b41d4c1a9139d 0x3d40f382f7069e 0x184c04883c31806) (w 0x207a0f3c57f0a5e 0x79c41c883f0752 0x184c04883c302fa 0x152c451417d8a5e))))) (q (q (q (q (w 0xbde0ea830283cf 0x208461a83ff1f02 0x24048890b1082 0x6621d4c17d03ce) (w 0x123434784658b2a 0x84124848b091e 0x46c55781ff01ca 0x172c6a880390536)) (q (w 0xf0c35186a51dea 0x2e1426186130122 0xeb2242c8d10a92 0x3e0453780390042) (w 0x1682300c1d30b52 0x1ac261846514fe 0x348407280e301ea 0x123c65381d3075a))) (q (q (w 0x1524242860107fe 0x241d488d1170a 0xdc0908d50890b 0x1d8a090c3c3013a) (w 0x1214690882d01ea 0xea44688121075a 0x2441e181d303ce 0xea60be80090c26)) (q (w 0x10c26a895b1219 0x92612481fe890b 0x147c2a882f71dd5 0x484557848505ef) (w 0xd3c4858c030c26 0x10c04888211082 0x1212300c17d0752 0x2432071cc0301c6)))) (q (q (q (w 0x174c338867d07ce 0x147c071844b0082 0xd3c30084290c7e 0x5f41d48c030086) (w 0x38e30983c303a6 0x19f45af83e71265 0x205c21485d30ce2 0x184c1e180370082)) (q (w 0x256c49940379806 0x74c01b8aaf124e 0xde26a8c030122 0x5f6021834f05ed) (w 0x1b4c384824d03fd 0x93677586131ade 0x20ac498817d1095 0x3bac2148039049a))) (q (q (w 0x147c28185510c7e 0x10c1f6834f006e 0x2430980910786 0xc0c415403781c6) (w 0x24c40ea884b0122 0x924345417d81c6 0x1042468ef31bc6 0x190c5ed8a8b1846)) (q (w 0xf0c0be8fc70186 0x24441580090c26 0x10601b80e311f6 0x69c23282450d1d) (w 0x35441d68aaf01ca 0x4842478c35091a 0xffc49886af082e 0x2c8450b8ef3194e))))))) (q (q (q (q (q (q (w 0x20ac42580411f02 0x184c04883c303a6 0x10601b80e30012 0x50c39986d11909) (w 0x38e30983c30802 0x30d4321872d0d0d 0xffc20b848d01c6 0xdc02080751de6)) (q (w 0x2630983c30012 0x24c33288d10aa1 0x354406185c30d5e 0x24008850b130e) (w 0x2630980910786 0x1abc26c8f770235 0xf0c00484e709de 0x20da004c6130122))) (q (q (w 0x2b201bc01d095a 0xebc20f84e70986 0x74c1d6843f088a 0xf0c00481910c26) (w 0xdc25c84f48083 0xf1c3578966806f 0xf0c01b8040815b 0xde3098009015a)) (q (w 0x223a020c1ad1041 0x30e42088011e36 0x24424c804100ca 0x354407a8b85088e) (w 0x13d426385230a5e 0x112c3518d770b52 0x6440e98613015a 0xf0c00484e70a3e)))) (q (q (q (w 0x34a032c03709ae 0x19c03286e70d02 0x2b422584f500ba 0x135c6a8819103a6) (w 0xf0c3098009006e 0x5340d1819880cb 0x16402b84990082 0x244032842500d6)) (q (w 0x14bc6a880f5170a 0x135c27385230a3e 0xdc22584f5098e 0x240c881d3015a) (w 0x30a02bc3c30c26 0x285c0fa80410d96 0x13d424c84c700ae 0x354427380f50a5e))) (q (q (w 0xdc5c284d70896 0x74c0048191015a 0x2630980910786 0xde26c84d70719) (w 0x10640089951081 0x15e32381fb0ba5 0x20fa02cc6a312f9 0x15ec02c406582f6)) (q (w 0x30e15e80d0815b 0x22a2069c53b1095 0x3dac41540e386d2 0x26fc07b81ca81cb) (w 0x50e55c884a8243 0x6bc443857d1135 0x226c29d888f106a 0x1ee448e417b8afe))))) (q (q (q (q (w 0x646771883482fb 0x33f40a582a91629 0x69c60f8c77159a 0x225407b84e90a5e) (w 0x222c4898815110e 0x3d45a6889b0086 0x4740c8883509aa 0x22720c8c913102a)) (q (w 0x16820c8c1911316 0x12cc0df856b0f1e 0x72e3958d1a835b 0x6ac1cd8385113a) (w 0x223401988350dd2 0x6b60d687f50322 0x2a5c44983d711d1 0x126425e8e7d006e))) (q (q (w 0x223444e81ad131a 0x2634445852b0322 0x64644e872b035a 0x6440fdc56d09b9) (w 0x6460d6898d113a 0xcc278817b1069 0x32fa0bdc191111e 0x178c20541ad8d6a)) (q (w 0x9160ad83d100d6 0x9260bd89131119 0x164436184791ac5 0x93629d86f70db2) (w 0x20540da88350dd2 0x64444788870492 0x154c3e541918dda 0x1dc47b942499922)))) (q (q (q (w 0x226c0bd888d0a26 0x22620bdc89d0322 0x22720c8c17b051e 0x15d444e42bd8af2) (w 0x64415e8e1b065e 0x5ec44c84d500ea 0x62c2cb41918dda 0x1ca44c582bd8a4e)) (q (w 0x10c44e87790aca 0x22640c880ed111e 0x170444540ed82f6 0x22340de88151b2a) (w 0x226444e872901da 0x2274394859d02f6 0x3dca076c17b1132 0x214c35b82c30cc2))) (q (q (w 0x226408b8dcb0e42 0x646076888f02f6 0xd3436686110691 0x64444e42f78e5a) (w 0xc0e35b86b88323 0x5f60c8817d1139 0x5f408b80ed111d 0x313a076c17b1132)) (q (w 0x134c2e6411786b2 0x28ac028895682f7 0x64634b8d4482fb 0x1dfa197c55d11b9) (w 0x1712039c00500e6 0x156447f434f9196 0x24ca1c6c34f13ca 0x152c1a7887b150e)))))) (q (q (q (q (q (w 0x15b468c434f8066 0xe6c1c288ff0e4a 0x20fc40f89e1034e 0xe341ab834f10ce) (w 0x8dc59683ae869f 0xcb42a58973062a 0xd3e1a7813d0056 0x1004397861f09e5)) (q (w 0x49c0a1438d8a96 0x50e1c68fad1056 0xe441c6c879103d 0x22ba0a1c34f0286) (w 0xe461d98cc301ea 0x3d42a5873112a9 0xe4461e8639115e 0x50c452834f05ca))) (q (q (w 0xea62a58cb88723 0x11a43da8ee911fd 0x9ca1d4c89f0752 0x1e172800701b6) (w 0x2d3435584d70751 0xb9445780f51986 0x9ce1c88143069e 0x19b419184d11b75)) (q (w 0x6ac169434f800a 0x95413b83918f0e 0x12741cd8399173a 0x32cc28d83d7069e) (w 0xcc1394255800a 0x34cc1fe41438286 0x9ce2a584950e16 0x25542348b230f69)))) (q (q (q (w 0xcd4186885b1986 0x23ec39785c504e6 0x50c200854b0692 0x9dc1a4801284ef) (w 0x1ca009c1430802 0x1ffa039c389070e 0x9ca13bc2d11b46 0x9dc39882d5060e)) (q (w 0x50c07684010066 0x83403242738026 0x19647b80050bce 0x9de3ff874911fd) (w 0x207c2a5806505a2 0xd240a1827301da 0x1bda032c4010286 0x4b474a41439532))) (q (q (w 0x4b61b48c1f1556 0x9ce08f81230e6d 0x351451583890259 0x4c46f412d85ca) (w 0xb5636286110c3a 0xb5616a89b11ed1 0x187407088ad11bd 0x207c16a88f10c22)) (q (w 0x1b32183c6c50476 0xc3632185cd0d46 0x1b1411d881f01c2 0x1cb44ba82d511e2) (w 0x240704307860e 0x23c4362823b103e 0x237a16ac97505aa 0xc1c0ea82d5047e))))) (q (q (q (q (w 0x8ec40f807511ea 0xe3446542d58d8a 0x3b4362823b1dc2 0x137446f42d585aa) (w 0x1d4c3dc806505f2 0x3df2183c8ff0a96 0x984076438d8376 0x7d60fa80ec84c3)) (q (w 0x43608682f1062d 0x23521d4c9f71349 0x2352098c131026e 0x3bf407641378176) (w 0x23e04780ec8787 0x37120a1c14313f9 0x97407643c786ea 0x153c2a3801c84bb))) (q (q (w 0x13c443483a887fb 0x240c57b890c8753 0x77448083d107ae 0x8bc0398a2a882f) (w 0x11963c88b4f0456 0x105c27e81290e6e 0x241400281db03ba 0x11a6172893f178e)) (q (w 0x1412189591081 0x12161728bc7120a 0x134439b841708c9 0x12140ed81dd08d2) (w 0x24140028bc7127e 0xf4426f441785ca 0xe14726832b08cb 0x196c0938aa700b2)))) (q (q (q (w 0x23451544698d7a 0x12160ee8604811b 0x13542ad82b90839 0xaa446442b987de) (w 0xe7c025839b0dc2 0x3fc1b3814d028e 0x91e01682468097 0x23d21f7c95702fa)) (q (w 0x2b64410449580ea 0xcc41f44b39eaa 0x18ec15b8c3c8973 0x243402188ee856f) (w 0x137e36f8bbc89af 0x155c70081210875 0x1b6437c858b08aa 0x6a407685910dee))) (q (q (w 0x48c45341218a76 0x387c52189af023e 0x13ce07081dd0482 0x1fa427980431035) (w 0x1f743f5840109e2 0xfb463e44f381da 0xec427986070d82 0x184c0bd8ef089e7)) (q (w 0x5ee1d884f30c86 0x3962279ca4301c1 0xcec55845038b5a 0x3d428187dd0f86) (w 0x2e6c43980751c26 0xeac0e880ed0fc2 0xcec1374503827a 0x74c3ee828d0a27)))))))) (q (q (q (q (q (q (q (w 0x3b41d087d10d8a 0x49c376813d0756 0x1f92146c7e70a06 0x149e43d851f9ade) (w 0xeac3f38503051a 0x3e444f581ca851b 0x23541d586bf1476 0x3692281c7e5168a)) (q (w 0x15243f2852b8e56 0x10c28189cd079e 0x4e01980128a07 0xa3473a80830fd1) (w 0x10f41fc81cf0056 0xefc3f080130fc6 0x1cac1e485030fce 0x1fa2009c3ab1106))) (q (q (w 0x27ac46a428d85ce 0xeac5348d6f0396 0x2b142af844c8ab3 0x4c1d5855909ba) (w 0x4e00983cf0fca 0x220c72c872b0105 0x4c2d681d30fc2 0x140c3f383ab0056)) (q (w 0x140e3ce87e48027 0x15661d5887f0fce 0x29b40768d810815 0x17dc5d083d10ff6) (w 0x73c26983b30762 0x15d6009881b0756 0x1824076885901c1 0x1b044fb87e10aea)))) (q (q (q (w 0x15643ee87e70766 0x15d61d580131036 0x1f5a2becab50045 0x1e143be85979616) (w 0x328443b839f05a6 0xeac1d087d1036a 0x30f431d8baf0516 0x1f845d085a708f6)) (q (w 0x206c3ee87e90766 0x20ec282428b8026 0xb1c20888830d7e 0xefc0da8877073e) (w 0x13cc61e86390516 0xecc2ac85750fd2 0x1f74009881b0756 0x6c2145c7e709aa))) (q (q (w 0x2d8451288cb1622 0x13543e782790c3e 0x6c637683ab0d76 0xa2e1d5828b0055) (w 0x8a208c02b0755 0xcc3f188770242 0x89c14583a10fa2 0x10441d580131036)) (q (w 0xa32090c3ab0a4e 0x104414583b300ea 0x4f442c8512851b 0xd243f1828d044e) (w 0xecc11381210fc2 0x104414587dd0756 0x169c23d85b28243 0x182431087e90fc2))))) (q (q (q (q (w 0xfa40a5806b04b6 0x1bbc163863b024e 0x1f8c0da887710aa 0x134c1d983a10066) (w 0x10443ee83ab039e 0x3b414580131036 0x35bc441428d8242 0xb7c3fd807d10c6)) (q (w 0x73c269806b04b6 0x484076861f0822 0x4861d5828d10f6 0x4842088d9b0515) (w 0x1044009881b036a 0x2e342d18f908243 0x220c1c286b70e4e 0xac0d887e71b26))) (q (q (w 0x18446c487e30756 0x6c61d884d30242 0x1c9c5af82e70fcd 0x1fa401583b31106) (w 0x74c3f0861100ea 0x6c407681210756 0x1f3c39386ea8363 0x9e426a8b5f0d76)) (q (w 0x29043f3427980ea 0xec42698d8904f2 0x1f8403a87e90c22 0x6c409083ab03a6) (w 0xeac2fe8b328363 0x3fc01142798242 0x1be2145c3ab0056 0xa2c18c8357136a)))) (q (q (q (w 0x206c07a81d10c72 0xa2e26983ab0026 0xa3600989b51035 0xa3437b87c71105) (w 0x744269831906ae 0x2ed20e8c4d50756 0x10ec29886d91a5e 0x3e408087450faa)) (q (w 0xf541ed84a103a2 0xb9c53687bd0fce 0xa2c4ef861501da 0x3d401582790fd2) (w 0x1f841d983a10fa2 0x16b4009881b03a6 0x206a145c3ab0242 0x2afa146c0130afa))) (q (q (w 0x2a0a1eac7bd0b0e 0x185416f825b036a 0x73e0e783d501da 0x173431c88770df1) (w 0x282c0e843d58c2a 0xb9c55f87e70352 0xa340e783d501da 0x2e8413c87fb0fd2)) (q (w 0x1f8426983b30762 0x206c09083ab03a6 0xeac145802b0026 0x21fc28188308027) (w 0x23541d580130243 0x297c41940138362 0x395440d80e10102 0x4c435802b09e2)))))) (q (q (q (q (q (w 0x6c40bd88628363 0x5ee076802b027a 0x1f9c41885270691 0x1f8c0bd801310d6) (w 0x484265887a82f7 0x1132090c17b0fc6 0x1adc3dc8a3b1f36 0x484418887b0fca)) (q (w 0x11b401141218fc6 0x1f920bdc01315ba 0x3f9c0d8c2f70d6e 0x5ec3f3803311ba) (w 0x48421f844b088a 0xebc00989a70fc6 0x27543f2417b8242 0xcc46e81b10c3e))) (q (q (w 0x1114225843f0fc6 0x46c27541b18242 0x4841d780130362 0x14bc53e41b182f6) (w 0xeb456e84e701ea 0xebc0bd87eb036a 0x4c72a881b0242 0x4860d887e70fc6)) (q (w 0x3b20bdc11b15b9 0x159417c41b18c42 0x7462bb8d7a839f 0x1bf20e9c0751c35) (w 0x5440a742798c5e 0x54621e8616829f 0x260a145c6bf0679 0x54207428d8d7e)))) (q (q (q (w 0xbde3148bf885cf 0x39a17cc1c10925 0x18a41a040e781d2 0xcf61d1847081d3) (w 0x266a0ebc1db03ad 0xccc07643418b4e 0x3b21a4c6d50667 0xb6c07643a38c3e)) (q (w 0x7be0f780ec85b7 0x3b20f6c1ed01d9 0x188c07643ab8c32 0xf6e30a80ec87ab) (w 0x3b2207c60301d9 0x183c07644118c12 0xb7e16f80ec889b 0x3b216bc2d701d9))) (q (q (w 0x28c076409f813e 0x29605280ec8147 0x3b204cc09901d9 0x24c076408b8116) (w 0x7ce0f980ec8127 0x3b210cc21901d9 0x874076421b8436 0x7c60f880ec843b)) (q (w 0x3b20fbc1f701d9 0x944076409d813a 0x8f611e80ec84a3 0x3b2196c32d01d9) (w 0x964076446d9196 0x95e12b80ec84b3 0x3b212fc25f01d9 0x89c10f40ed84b6))))) (q (q (q (q (w 0x8061138200843f 0xb820ffc22703fd 0x89c19d425b844e 0xcd6113833485c3) (w 0xdaa113c227066d 0xa0c1cd43378c56 0x26dc3f24283873a 0x83c1d68a59023a)) (q (w 0x206c4ed817a8677 0x17f419d87e882f7 0xa343f2436b87b6 0x7542e886790c8e) (w 0xdac4d687eb047e 0xf6c2fe87e10fd2 0xdae00983b10c26 0x4c1d88f0d047d))) (q (q (w 0x26b211fc36b0fd6 0x8fe009823f0676 0x17dc2f882bf043d 0xdac1d683b10d82) (w 0x8fc00487e0857f 0x173a11fc2bf0fd2 0xf1c01142bf83ea 0x25dc31c8013057e)) (q (w 0xdac22584450762 0x8fc15f817b0242 0xdac1d680130762 0x173c14d81fe82f7) (w 0xccc369423f8b96 0xcee05284248537 0x28e0d880a316dd 0x10921b5c3ad13b5)))) (q (q (q (w 0x173a238c0a50362 0x1544401449387b6 0x134e31c896a8997 0x13aa279c6bd0fe5) (w 0x155c2aa86c31416 0x17ac1d081b50b16 0x206c0098121075e 0x144e40887da8a07)) (q (w 0x2443ee89a708e2 0xeb41d781210026 0x156640881208a4f 0x1b644e0822d08f5) (w 0x1f441d0869f17be 0x11ee09085a71946 0x37e06f860b10d9 0x37c07a81e308f5))) (q (q (w 0x1c744fe8a3d03ca 0x48409e85a705ca 0x11ec1578ee688f7 0x206c29387e10ab2) (w 0x1bb400984cb0b4e 0x484225843f075e 0x172c0ea84d2855f 0xec400983db0926)) (q (w 0x39b43f4447b8242 0x124e1d683b1055e 0x1f742bf82af0fd1 0x124c3f242af88f6) (w 0x11ec3ee82af0822 0x4f401542af8afe 0x24ec0bf87e88927 0x3d42b6872b04aa))))))) (q (q (q (q (q (q (w 0x31c0a28bc90bde 0xdd400987d105ca 0xdc41b587e70242 0x1f84157881b0046) (w 0x111400983ad08e2 0x1f74249843f0896 0x482063c13d08f6 0xdae06382af8a26)) (q (w 0xdac3ee802b02f5 0x2e1a1b5c7e7027a 0xc0417e8dc103b6 0x8c275837501ea) (w 0xac3f483af07ae 0x243f0823f0bfa 0xec400987d10742 0xdac0638121027a))) (q (q (w 0xaee15d821e847f 0x31c11f82af0fb9 0xac1d784ea818f 0x4f400980c70bd2) (w 0x8fe1ed82be818f 0xabe19983a31975 0x17c21b5c6b71331 0xec432d8b33075a)) (q (w 0x1445e943718fca 0x2b044288e071756 0xdc2028c08103ba 0xdd422043718822) (w 0x46c01184ef01fe 0xdd61b48aaa8047 0x1fac00980230241 0x1a744144023818e)))) (q (q (q (w 0xdc21d7c2fb0f4e 0x332c3f2443f8d7a 0x110601183a308da 0x11045cd851f0fc1) (w 0x1d43f480c70fd6 0x11b45b0444191aa 0x11043f380230746 0x7342e7444591aa)) (q (w 0xec4009817b0c22 0x5ee22087e711aa 0x1f942b282bd1681 0x361c3998b5309aa) (w 0x5ec22280e11036 0x11043f380c70fd6 0x1faa0bdc02311aa 0x2d0215ec0c70296))) (q (q (w 0x1afc3958af50d56 0xe1415e811d0fca 0x484544839a857b 0x10c3f042bd857a) (w 0x1fec26480ee8883 0x31c3f582bd00fa 0x1fac4f184410fca 0x2c2c29c42bd818e)) (q (w 0x162c544859108f2 0x6d409089b50742 0x31c3f582bd1036 0x10fe21f87e4857b) (w 0x13fc2678c2f0b65 0x169c1eb81270e72 0x1fa42d383a11946 0x48406387eb087e))))) (q (q (q (q (w 0x206a220c2bd0fce 0x1ce41f483d1120e 0x1f9c00984cf024e 0x6c406387eb057a) (w 0xadc2cf44458fc2 0x1fec483881b0366 0xbb439c83d10146 0x4c3e886970d3a)) (q (w 0x110422287e10362 0x49c090843f0fd2 0x31c3f582bd0fce 0x106419e831e8897) (w 0x1fec40d81b31d9a 0xf441ee80a3120e 0x8c00987d10742 0x110422287e10362))) (q (q (w 0x112c19482130a36 0x1fac21f87e9024e 0xaf43f38121018e 0xadc50f87548147) (w 0x2b9458784ff0902 0x1f441d081270146 0x10fc3f48441088a 0x1f9c09080c70fd6)) (q (w 0x1c1419540a3857a 0x49c1078b931c4a 0x14bc0b986f6856f 0x4840bf8b5710c2) (w 0xaf43f381270026 0x3d435e80c70fd6 0x1fc41d68e0a82e7 0x52c0b985531f96)))) (q (q (q (w 0x181c3f080811c26 0x1fa432d86bd154e 0x49c05183b1056e 0x31c3f582bd0fce) (w 0xb84137850282e7 0x48437681730e56 0x1b1401180c70fd6 0x28c15e87e702f6)) (q (w 0x1f92051c7dd0fca 0x173c0e683ad15ee 0x1f845cd87e90bfa 0x1f9c0518009047e) (w 0x31c3f58023057a 0x3b2009c0130762 0x3392051c2db03e2 0x99402541218c8e))) (q (q (w 0x69c025c0ff06ce 0x5ee16f830e82e7 0x9f20e6c3db0d15 0x292132c2db05ae) (w 0x9be0ae815b044e 0x3c1a136c01104d9 0x14e1948a2b00a6 0x174a15bc563065d)) (q (w 0x296215ec6450792 0x1a6409387390bae 0xc7e1718318861f 0x4a197c0331059) (w 0xb40f4433d811e 0x150c2a48d1483d3 0x4cc09780128743 0xec61ab831a875b)))))) (q (q (q (q (q (w 0xf2619983d50da5 0x2f9a1eac3850ea1 0x2ee432a869b143a 0xa6a21fc20f160a) (w 0x62c3a8429b8d6e 0x8742fa418d831a 0x4bc07943f187e2 0x10bc1058c1306e2)) (q (w 0x1af42f989470d5e 0x2ab2079c65b07e2 0x7de20785a903ee 0x284a0ffc70903fd) (w 0x2102105c3c10c26 0xf344d6437193f2 0xdc607a83708783 0x2b3c2f483430da9))) (q (q (w 0xa6410243438662 0x18403380ed01a2 0x442638c7f05be 0x81619a83a280c3) (w 0x2bc214cc4d5199d 0x1d426a8ccf00ba 0x7d418b44418d76 0x11161968a0705e2)) (q (w 0x112e1d1829b1219 0x972238c09902c5 0x98212ec2611df2 0x37240af447985b6) (w 0x124e6b7890c88f7 0x112c2498d4f11c1 0x2402225c0751206 0x112e486844b1cfe)))) (q (q (q (w 0x56218fc31f0649 0x200408e832d013e 0x68c0d585af0592 0x21041b7839b0732) (w 0x2424451890b0712 0x124e2f484f10896 0x2e74659808d1d1d 0xb942f2817d0732)) (q (w 0x124c1b4808d8712 0x228c4858905117e 0x5f6225890909e2 0x313a249c2131455) (w 0x11f427d436186c2 0x1e541de447d89fa 0x13647068c268993 0x8b402444cb8026))) (q (q (w 0x1d14206840b0f36 0x132c481851b07ae 0x264470801301b2 0x3b4035808f014a) (w 0xdc41b4890d117e 0x25c01681d505ca 0x228c485832d08fe 0x126225890909e2)) (q (w 0x240c0a285ef04a9 0xf6c20888e11202 0x25c01680490362 0xcb41b482e508fe) (w 0x228c485813d120a 0x126225890909e2 0x1efc0188aff0b65 0x95c035840d0816))))) (q (q (q (q (w 0x4a018c3d703aa 0x2641288255821a 0xc741a74251811e 0x68c7508c77063b) (w 0x95c0f98dc902b2 0x17a41dc863d04a2 0xc423f8baf185a 0x240c2d38b471946)) (q (w 0xf6c20888e11202 0x242c48288bf0362 0x112c48484f11146 0x11fc22240318092) (w 0x2640ea8dd30026 0x97c12c808f014a 0x228c48580490062 0xc6278844b1212))) (q (q (w 0x23c04c823d04a9 0x24045a389028093 0x6c41ed841111c2 0x17a40f9847a847b) (w 0x242c13081d508fe 0x112c48484f11146 0x1ee03d884084a3 0x5140958de7059e)) (q (w 0x20041b482e514b2 0x22fc128809f0092 0x242c1038dbf120a 0x112c48484f11146) (w 0x24e40ba82468093 0x5140958de7025a 0xb9423f809714b2 0x8f4024832d06d2)))) (q (q (q (w 0x22fc01882071b7e 0x228c485813d120a 0xc6278844b1212 0x2424451807b1215) (w 0xb1c40084f10896 0x19d434287168093 0xc416f804880f7 0x228c517890a8063)) (q (w 0x126278844b1212 0x2404048841711c1 0x228c48580310092 0x126278844b1212) (w 0x3e084800f0eb9 0x4b66df892f0a42 0x4f445f8e0d040e 0x2444708031121a))) (q (q (w 0x83c09641758092 0x24447081751206 0x124018813d117e 0x36fc49782c4825b) (w 0x8441078b9317d2 0x2404018817d117e 0x38b47354175825a 0x1cdc095804f0656)) (q (w 0x36fc08487590ebe 0xe1402c8b188213 0x4a45ce855309fa 0x8340078e3b09a2) (w 0x3e35e8109040e 0xf44303840b11c1 0x16e42d285fb0be6 0x24bc0178027040e))))))))) (q (q (q (q (q (q (q (q (w 0x1af432d800f03be 0x4b448081751206 0x4f448288bf0092 0x269a007c031121a) (w 0x1d2c0ef85b90766 0xca41938807070e 0x1a54266869909a2 0x242c48288bf0d3a)) (q (w 0x112c48484f11146 0x39ac7218742804f 0x36fc194832b0d36 0x201c47082070a42) (w 0x1aa436b84f30bf6 0x242c0188905117e 0x112c48484f11146 0xbe486865b0d7a))) (q (q (w 0x1d2c4de8e4311c1 0x1a6c1758207100e 0x2e74193832b129e 0x154c0178751070a) (w 0x9c27e84fb07a2 0xc44868905117e 0x242427888a31216 0x281402040278896)) (q (w 0x169402f402f91c2 0xbc72183b900f2 0x2382017c65b0d7a 0xb4403c8801140a) (w 0xbc10382310466 0x34ac11a402f83be 0x20044ca82d11d42 0xc92020c8e1140a)))) (q (q (q (w 0x8c40ec80730566 0x1edc7358e488093 0x1fc05c405f859a 0x10402f82350092) (w 0x299c3a1811d120a 0x12645f873b0eae 0x1ce1ae836d0e95 0x1b6c60f81710689)) (q (w 0xe6416887b70372 0xc8c19080730736 0x1f7c3b286570092 0xbc3a287370e86) (w 0x9c08e81290256 0x4f448288bf1206 0x242c018817d121a 0x24242f484f11146))) (q (q (w 0x3c5c3ec40278896 0x36fc02086591b92 0x83c6a78b9317d2 0x5f445f80270422) (w 0x13c4451890b0062 0x9e22589090bd2 0xef41e98cad09f1 0x1b640dc853d0f56)) (q (w 0x1bd437c839f0d2a 0x1fc0f58e5306da 0x1d9c02f88cd0462 0x1d0c533879b0eca) (w 0x241445f87450e6e 0x2444708521027a 0x228c4858dbf1202 0xbe225890909e2))))) (q (q (q (q (w 0xf441eb8af71205 0x81c5fd85ce8083 0x12670685a90bfa 0x240c1078a35005d) (w 0xc420583b30092 0x240404888e10082 0x240a020c90d004e 0xbc103820f1c1a)) (q (w 0x244470804100f2 0xc448680271202 0x77422e82f6804f 0x2bac0718aab06c2) (w 0x3c01383690602 0x228c485817d0062 0x3e278844b1212 0x323a013c3a31031))) (q (q (w 0xe8c665402f8116 0x10624188748063 0x25fa024c95d1041 0x137c38389e108c6) (w 0x171a02fc6df0c92 0x196c1f8407387f6 0x7b413040798362 0x16e10c805b04fa)) (q (w 0xf5c2db85531949 0x104410d8ec68173 0x4b603f85ba8213 0x1a320b8c56316f1) (w 0x5d63358fdd04b6 0x1a42020c0410a09 0x5f61ed864705b6 0x6e61ed81f50ba5)))) (q (q (q (w 0x1afc2b28b3f0019 0x3e4432281b8801b 0x77e2fe8ade83b3 0x196c1c982950569) (w 0x8365cd892083d7 0x35d438d848d0019 0x8a108c56509aa 0x86600b8021003a)) (q (w 0x24844128aa31089 0x16e02d82588463 0x8400e80170025 0x5400d8022802f) (w 0x2c5c00b4021803e 0x5a11ac85d1402 0x48211eca010ad6 0x157c00b412183e2))) (q (q (w 0x94647c8cff0ad2 0x8e04780990045 0xd6a12ac00f11e1 0x19bc5f3425b9f1a) (w 0x15c354828d1d0e 0xf6c2bc82bf0372 0xace28a851680af 0x15041c38e511f0d)) (q (w 0x17bc15989c10f52 0x32a44e042b385ca 0x165c1c387111406 0xda45248939176e) (w 0x11fc01682e51966 0xa1c73542bf812e 0x1ad41cf839b058b 0xab2167c43b0f52)))))) (q (q (q (q (q (w 0x39ac16dc7110eb6 0x24e41cd82eb870e 0x20b2180c47f06d2 0x14fc00b432192d2) (w 0xd3e3248016868b 0x1cac0e58b8d002d 0x2f147a482d286b7 0x119c28c43618f06)) (q (w 0x474156436d870a 0x338c5658e6a86e3 0xe4e1b3842d13f2 0xef649c85831a89) (w 0x37921e9c63b1d15 0xef406e43f19b9e 0x11fc01682e508be 0x7b423c43bd812e))) (q (q (w 0x10362b9801687f7 0x5a20bc2551041 0x1aa40f58897097a 0x2a5c395856502fe) (w 0x17c1f38016888b 0x316a02fc7710e46 0x1aa46e343e78d7a 0x97a225c6bd0212)) (q (w 0x97e20882d70436 0x1a222fc5a9154d 0xfdc10e808b0276 0xfbc129875880d3) (w 0x1c045c02d020a 0x299a10ec1e3020b 0x291a1fbc7731d6e 0x14045ac83e704ca)))) (q (q (q (w 0x104432d86bd0ada 0xe6a1f3c72b152e 0x10fa233c39d1ef2 0x142428386ab07a2) (w 0x10fe70f811d0d7e 0x29aa23cc58904f9 0x4d4319447b85de 0xb9412189588997)) (q (w 0x5043b388cc8487 0x39720a0c92f04e6 0x36c19442738646 0x24ac15d44cd85da) (w 0xb9449f42bb9c1a 0x115c2a2834489a7 0xd162b286bf0e56 0x72c38c86e5002d))) (q (q (w 0x115e2b286bf0e56 0x212402f866313c1 0x13143f644df8d7e 0xe1c1b487c8898b) (w 0x7741d744ef8712 0x1ea42ab8f2a875f 0x39ac3bd827307d2 0x112420c835d0712)) (q (w 0x6dc1ef82d115aa 0x2a5c0ef801684e7 0x11fa0efc65b0e56 0x96c685435d87de) (w 0x96e0da82e51966 0xf442028a630b8d 0x101603e8a5487df 0xf821aec35d012d))))) (q (q (q (q (w 0x151c00b44498f32 0x1ee43b887ad09f3 0x12cc15f44fb8d7e 0x257440e8825105a) (w 0xac27d80050dc6 0x2ac1458376857f 0xdbc1264377935a 0x13ec43e880f049b)) (q (w 0x1415f83770966 0xae024802b09f6 0xa44fe835904b5 0xa04735425b836a) (w 0x3a447c9839f147a 0x32cc12d80f90e86 0x23b40c182e50052 0xafe0da80051242))) (q (q (w 0xc043a1818311c9 0x25c0148e6b01f2 0x6d415f8a4f1272 0x13ec45886e3000a) (w 0x13ea010c02b0042 0x28c48b42bf93a2 0x19cc0b6897104fa 0x6845c686550cc6)) (q (w 0x3e4a051c6e50e3e 0x3ae0da8b9f01d6 0x5c1a981d90b55 0xe140d080a302de) (w 0x17403382ab01d6 0x4ec28783d10216 0x24a426a86bf0032 0x23b442681b50306)))) (q (q (q (w 0x6615f80051242 0x245c051c3cd00ad 0x21546048281185a 0x2f1427187d31cd6) (w 0x51c4cf82830026 0x64039811d0272 0x21347ff81831252 0x23b40da80051242)) (q (w 0x7341e74019857e 0x3445d9803f0542 0x125c1e8840b00d6 0x2e8440584b5017e) (w 0xc2462882650766 0x19843e28c350a02 0x135435f8019087a 0xac01082bf11da))) (q (q (w 0x884031850e8033 0x7d41ed80ec80e7 0x33f41f781c281a3 0xb3c2988c1f0b22) (w 0x2edc65085a71862 0xfbc1be413b836a 0x52c0a687cb086a 0x4a0b7c4d50d7e)) (q (w 0x88403989b70272 0x210c16f80a301a2 0x1ce26a86bf0fde 0x6d412688470275) (w 0x2fc06181cc8277 0x1fbc421852d096a 0x14045058265186a 0x4ec03986610f8a))))))) (q (q (q (q (q (q (w 0x60c0b7806b00fa 0x93415f84d50d7e 0x93441e81b5000a 0x93442281b5000a) (w 0xac00281b50032 0xa2c7c840198042 0xd843bf405780ae 0x15c48084390e82)) (q (w 0x2b3463b8a7b070e 0x238448181831082 0x1415f890b120a 0x14d202bc13d0966) (w 0x1bd437b80a708ba 0xe141c38be70dae 0xdbc5668c7714f6 0x198423a89051082))) (q (q (w 0x240c48580570966 0x8409e80050032 0x4a00cc02b057e 0x5600f80150036) (w 0x255a00dc1af0499 0x99a00fca49027e 0x255c52c8385040e 0x199c1f9850f023a)) (q (w 0x203a010c4d50d7e 0x6c41e402b8036 0x6600a801880af 0xa3474386770e3d) (w 0x97412781ef0dca 0x27241e2809d0852 0x14144ae81390672 0x640d88a0d1aee)))) (q (q (q (w 0x5426a86bf0d8a 0x257427d832080e7 0x41404b40c3802a 0x1012082c47f0036) (w 0x215407c87cb0712 0xda404b81b5149e 0x1a2c24c84d50d7e 0x140413280170c9a)) (q (w 0x4e600a827f0d7e 0x22d209dca5d14a5 0x84082813b0272 0x1427d86e30186) (w 0x9fc60384110baa 0x196c35f850104fa 0x8600a80730896 0x1dec061cb8f14b1))) (q (q (w 0x9641c48387040e 0x27f40ea802d003e 0x242c410836908fe 0x9f413f8021120a) (w 0x112c280833904ca 0x1cc32d841112ba 0x1427d86bf0d8a 0x1894217401f802a)) (q (w 0x27244e38a5705e2 0x29446bb85050b56 0x135435f80218012 0x7c00c801509f6) (w 0x16408489448033 0x16600a865b0ea2 0xc7a039c0f10c69 0xe740758357054e))))) (q (q (q (q (w 0x21340398e6b0736 0x23b418481b50306 0x3ae002887d1252 0xc92078c95d0055) (w 0x4e617186ad07aa 0xd5c7c981c510a9 0x3b410381390632 0x60c0b7806b00fa)) (q (w 0x6c5058847107a 0x99426a8d83036a 0x7b460380f104fe 0x196c35f850104fa) (w 0x3ac00a84110896 0x13546c18c07000a 0x140413e81ed04fe 0x64225865b0d7e))) (q (q (w 0x7e00a84fb003e 0x39ac075c18300e5 0x242c4108d17034e 0x7c42088e1120a) (w 0x112c280827d04fe 0x6432d8c0712ba 0x5400284fb0d7e 0x136c10d84788033)) (q (w 0x7e00a8e0d0b52 0x111209cc18b0421 0x4e409dc0150822 0x1cac021898b046a) (w 0x8c200cc6bf0032 0x13bc20a4139887e 0x20411c8abe827f 0x7663c88b4e838b)))) (q (q (q (w 0x47c3a18e6b08cd 0x7144f78bf3059a 0x20b417282ff036a 0x6449488ed12ba) (w 0x71600a800509f6 0x1334103820f1ccd 0x6c7de808b1046 0x209c1b4847f012e)) (q (w 0x1400c895d09a6 0x14426441ed838a 0x3e424d8a6d0f56 0x10cc1f78bb70b2e) (w 0x6d44f78abf1376 0x6426a86bf06d2 0x4fa028c00504f2 0x7b400c805111ce))) (q (q (w 0x13ec09c4051838a 0x301c4ae80150032 0x14015405180a2 0x241409f80488273) (w 0x13ec028890b0032 0x21c40b74049802a 0x2040da8abf17e6 0x13ec43e89290032)) (q (w 0x14600a80050092 0x5402884fb11d9 0xae4070887c80a3 0x13c402885050012) (w 0x12400c84d50d7e 0x140784051802a 0x25e473140f180a2 0xfbc08f816f14da)))))) (q (q (q (q (q (w 0x10cc4f7844317e6 0x16b404084d50d7e 0x6d400c84f101c2 0x3c602480f1000a) (w 0x14402bc00500ad 0x301c01040f181e2 0x8600a84d50d7e 0x12402886ed01e2)) (q (w 0x3c600a84fa80a3 0x210425980eb18c1 0x8447088bf120a 0x208400c80f10092) (w 0x2dca010c05112ba 0x4744ab83850c62 0x762024c0211316 0x11fc12981db0456))) (q (q (w 0x35d41e88279145e 0x255c52c84d30d7e 0x644c5811d0092 0xecc4a881488093) (w 0x640248a6d0102 0x35d41e8898b023a 0x3e8c06340498d7e 0x209440280cd0382)) (q (w 0x474205807f1282 0x29b4241848f1316 0x1b1c1e88add0766 0x13a42a18351002e) (w 0x35d459f8049138e 0x6401084d50d7e 0x25044724049802a 0x271c2748b430d8e)))) (q (q (q (w 0x257440e88ed0e8e 0x2cfc02180190092 0xf444c5811d09aa 0x841a286bf1aea) (w 0x4540634019802a 0x662bc80188043 0x12626a85e906a1 0x1460d880a51431)) (q (w 0x2742318aaf09d1 0xfb46d68425083e 0x102a03fc3bf09aa 0x1ee42ef404d809a) (w 0x31e00a86bf0f5a 0x3364758abb1011 0x3c639683a316bd 0x24ca0a4c6430399))) (q (q (w 0x5be29780c7818e 0x25b4181856f069d 0x39a0e0c0150ee2 0x5ba073c0170b56) (w 0x103c2e6416f81e2 0x5bc0698930838b 0xda43b789ca81a7 0x2a045af416f8a5e)) (q (w 0x27ec42641cd8746 0x34c0b781cc83b3 0x5be2b8801681a7 0x210c092c5770249) (w 0x33bc1d988451486 0x212c00a80751312 0x736069852f0a76 0x73429780c71261))))) (q (q (q (q (w 0x2304092890e818f 0x33bc1d9884506ce 0x14bc00a80751312 0x33ba0f6c0c701a6) (w 0x494677421196fa 0x2b4210dc9171312 0x184448c42218c22 0x5410d81c115a2)) (q (w 0x734069852f0422 0x2402063c1ed018e 0x34e4818a43024a 0x359c00583bf01cd) (w 0x142c557811b0532 0x135467789cb1a0a 0x2e29786bb00ea 0x34e1d9807501a5))) (q (q (w 0x1aec19983a30da5 0x262467780d301cf 0x14bc00587af002a 0x5c400b400b818e) (w 0x31e398853f1122 0x34e42589ff1055 0x2a5c145411b8016 0x2b1426184bd002e)) (q (w 0x257449941718a56 0x2e005811b0383 0x194a08dc6c11b05 0x26220e6c55d0ac6) (w 0x257c00b41ed802a 0x86e00a827c8423 0x2782118c0151289 0x545ae4239802a)))) (q (q (q (w 0x93e00a8b50849b 0x34b212ec0150839 0x545394267802a 0xa3600a8a8484fb) (w 0xbd2150c01509c1 0x541fa42a7802a 0xae600a8e868557 0xb0a15fc0150f59)) (q (w 0x5415a42c3802a 0x61e00a8186856b 0x992166c0151521 0x5402d4265802a) (w 0x7ae00a81ea80b7 0xf9a02fc01500bd 0x5426f42cf802a 0x5600a80a285c7))) (q (q (w 0x28e2a581cd018d 0x7fa063c1c101a5 0x184c1058eeb0136 0x1abc61183468137) (w 0xfb427989bd0e26 0x30d40e941c18c0e 0x5a0e6c57903da 0xcd436941d38a92)) (q (w 0x7fe03a892283db 0x982105c6bb0791 0x24d2130c25908e6 0x3c60788a3106ea) (w 0xbd61d18d871219 0x9c2078c0f1105d 0x31c07888ef0102 0x270a078c82f0016)))))))) (q (q (q (q (q (q (w 0x3c43938c67040a 0xa3c4b440f1818e 0x2bf4009420586ea 0x272c1a883c50aa2) (w 0x274c10280f515ba 0x13542bf828f0d76 0x18740f6420585ea 0x3c400582050d76)) (q (w 0x1874633882f018e 0x5d2078c0c701e2 0x1c3c2358a61019e 0x1924065815309ce) (w 0x1d43968ae107fa 0x2aac0ec40cf86a2 0xd4407a80cf118a 0x11046b3810b003a))) (q (q (w 0x1d426a8af10532 0x1b2409a80e70d76 0x33e105801d92ba 0x5c04d8a1b1231) (w 0x24d41b484910d92 0x33c00e828f00ea 0x3c400e861d18ce 0x3802005c00b018e)) (q (w 0x71200ec58300ee 0x32c24340778b52 0x26e42d86890d22 0x24c2063c52f1a01) (w 0x79406440cb9ac6 0x2fc05b40c983c6 0x43c08a8136816f 0x82067ca05033e)))) (q (q (q (w 0xd2c4ee4021821e 0x1a946ac821b11ba 0x1e2c15f826716ca 0x1c8c74087b90dbe) (w 0x39c2978a7881cf 0x23ac2a9893301e3 0x43c1dd8930821f 0x35a087c8eb094a)) (q (w 0xd439e41158166 0xb3425a80bf006b 0x1c8c3dc80e717b6 0x6ec2a9893305be) (w 0x4de069810f1012 0xa8a0a9c0b102f5 0x5d605781ef080e 0x237405e816d0435))) (q (q (w 0x6ec1c6819f0336 0x76625a8ff2838b 0x64e0c98a651979 0x19cc33b8b3b01d9) (w 0xd54353824f0e3e 0x64c0ce821b044a 0x76446e86e50ea2 0x54c0ba82b9038a)) (q (w 0x14ec04f81bb0022 0x5920a9c2df1262 0x2ec01781990152 0x2374059817a8153) (w 0x2f40b4816b0436 0x6ec1c6819f0336 0x2a40098aa1013e 0x14ec16f81531d8a))))) (q (q (q (q (w 0x6ec09b893106fe 0x34c2a9810f1012 0x2a61b381af1266 0x1ee47688ba501cd) (w 0x24cc05480b38196 0xb7401a40a9835e 0x6ec16684b5017e 0x3c4073880917b6)) (q (w 0x21ba01ac7230f72 0x22841c48591127e 0x23ac49288d31abe 0x24c429d82e5035e) (w 0x154c2aa8557006a 0x23ec475893301a6 0x24cc05980a90016 0x1c8c5c44035835e))) (q (q (w 0x29244fa839e8153 0x212a059c7a906d2 0xa541664035806a 0x39c5ed8661095a) (w 0x1b6c5f240bd8e46 0x1eec05940cb9382 0x155c2aa853b06ce 0x3b14010858e8167)) (q (w 0x20240a981bb00c2 0x23ec49288d30166 0xd9c00489150016 0x3b4405e8931014a) (w 0xd40d880d300a2 0x18ec1e340619266 0xb946a283890196 0xfc76240e78a76)))) (q (q (q (w 0x131c067818906f6 0x33e40481bb05be 0x1e5a078cd5f1095 0x1632087c53b06ce) (w 0x234c08780e7093e 0xd40048915124a 0xe1406789310a76 0x2f41bf806101e2)) (q (w 0x29402881b11da2 0x212c06980351266 0x334c010816280c3 0x202405081bb017b) (w 0x1841138c1505a2 0x55c01a80d31096 0x30d413d837a806b 0x131c70183c51832))) (q (q (w 0x80c5008e7880c3 0x33e0de872b13d2 0x24cc06980351212 0x27c19980bc806b) (w 0x27e417880d0376 0x2f64168091122d 0x34e07d866d0859 0x23f2073c23b103d)) (q (w 0x24c00940f185aa 0x25c0784093813a 0x4f441c800b006a 0x3c84054409d8016) (w 0x37a43dc8d93070a 0xd403a89211246 0x2ae442740a9813a 0x155c760824e821f)))))) (q (q (q (q (q (w 0x198427c41378aa6 0x1ee435b8dcb0586 0xe8c512810e82a7 0x43e04e8127006a) (w 0x280411e8b13002d 0x3c840a941578406 0x28bc487416b8f72 0x1d449180a90bf2)) (q (w 0x4f40878335006a 0x23bc00489188153 0x43c710809c82eb 0x3614470409d8152) (w 0x3212054c0090c22 0x1d449188e50e4e 0x5ee0ff8034821f 0xd41d18349105d))) (q (q (w 0x2a0401a4193813a 0x18e4059897a8337 0x213c35183c71ac6 0x27c19986d3036e) (w 0x14417892d0002 0x64c0cd80350746 0x27e005809d01ce 0x353c48c86110619)) (q (w 0x2c0738a81126a 0x27400080751246 0x3ecc73540b3806a 0x28ac1c484d3119e) (w 0x13da0c9c20f06d2 0x64c21b419b8b02 0x343c094812b0327 0x248c496800505ca)))) (q (q (q (w 0x274073803500ea 0x27c05983690016 0x1d414d88248167 0x3e6c206419d8746) (w 0xd439387b902a6 0x126451085d282a7 0xf5c0be81f10c8e 0x14ec3dd80ca82fb)) (q (w 0xf5c707849c833f 0x674393800b01ce 0x71601a809d0166 0xda40cf83890925) (w 0x714094812b086e 0x209c002817d1046 0x6740a9882d06d2 0xe8c1a4800b01ce))) (q (q (w 0xd404e80b30e4e 0x155c740824d04fe 0x39c35b85530aaa 0x27405987270016) (w 0x250c073419f806a 0x10da0e2c00b013a 0xda40e281290256 0x54c416819f1ac6)) (q (w 0xd2400580e7033a 0x27401a87270746 0x5ac49041538166 0xd4059872700ea) (w 0xc9c1f48e5a82d7 0x67e3678012833b 0xb940ee819502d5 0x1adc39386cd1e22))))) (q (q (q (w 0x5ae0a980350166 0x16ca0e2cf9b002d 0x7120ecc5550aae 0x71639387b910b6) (w 0x71448b83690325 0xb9468781290256 0x39c20080051222 0x5ac73f800b013a)) (q (w 0x353c059803502a6 0x54c005809d01ce 0x2441140b382d6 0x289404f412b903a) (w 0x3ef204fc0350746 0x54e12086a1148a 0xd320b5c0b302e9 0x1cb40b588ef02a6))) (w 0x2cc04f803502f6 0x153926a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2080933),(1,144296340689158281091032394228289358675972),(2,67),(3,32040297594293682069217299),(4,1876169),(5,14429388853),(6,77077507516134644034158792),(7,123155570753623),(9,9798992004),(10,9408870920112965058600),(11,14631420108),(12,17114521721),(13,68725986836509),(14,144295842390985996104586373734242491482130),(15,77078097838974297084166184),(16,10268876934),(17,689131016530862120),(19,1139547611432681512),(20,29139205824517),(21,684615869347151896),(23,6493974569610130808872),(24,140204444155944),(25,16979533911),(26,16643981365),(27,14161658060),(32,633899657759884120562375188656),(33,15101255881),(34,138548733771828),(36,118211258556468),(37,3911007010341037252633),(38,328801260268740615),(39,5838544903),(40,112713431982120),(41,2150111225421887192654812081700868),(43,109959552180296),(44,77078097838970447452274728),(45,574460400068223070638363279400),(47,9408979023553499947060),(48,623989487541841848978103124101),(50,1139536065151549513),(52,1040449721154461736),(54,144294180267719673645361034118545182703620),(55,2150158270771006118242927549612052),(57,122406432757871135072395270),(58,2040039),(59,1062976521021718568),(60,1148544912062472232),(61,9408965512754282086577),(63,574474001627522492517870641192),(65,9445881440274957803545),(66,463926290983280672),(69,262459308219090639182606016530),(70,3911101593081916858415),(71,84121834545192),(72,15369576601),(73,110510717607976),(75,8389042196),(76,84121834528808),(77,633901773822853363672420843640),(78,8053497881),(79,65977207660584),(81,139103590686935),(82,110511187370024),(83,7315234848),(84,1121531562514186312),(85,120960708714548),(86,1148548762098589886),(89,65977207824437),(90,9371981927315749019673),(91,62871780490829527484792964),(92,9445881440274957803561),(94,1135017615338274840),(96,136904567431352),(97,14647012061240398913540),(99,9408852909564558975069),(100,17614319700279128350402244766807138326),(101,20771337609744868921526411569718984733),(102,74960780162320816201777184),(103,1148554259522068600),(104,8449401510561984184360),(105,1182079707975948635102183661618660775169269764),(110,28412966719607987209674756),(111,309514329334900468891244347396),(112,8412152194057900466201),(113,68726724927508),(114,136349643374625),(115,117655797940248),(116,32946918338680239438708780),(117,14942191498763566293017),(118,8560081975006121230376),(119,140202833739921),(120,136903559970902),(121,42374254107338315629301536958507548712),(126,14647012048045386948629),(130,2535563674575974669401744050815000),(131,17614238573116594006839822205619388460),(132,1108012517094187048),(133,126457260597391),(134,828752501658509364),(135,136905707274312),(136,10000425012),(137,84122639835188),(138,62871706577759590912499848),(139,3959857172),(140,10000310324),(141,1040453574143393927),(144,127008962355240),(146,125909048418501),(149,83569595187224),(150,56629748113425),(152,9150553418602596302968),(155,23386869877176679710988449997489820458531649175598),(156,83571273113624),(157,1148544913673740328),(159,563008231094689817),(160,247607957051745748504121892885),(161,945824649412313141),(162,3911164655021572136998),(164,9335124483916388761640),(167,689133765310586932),(168,127008962724045),(169,1143982483126886453),(170,75318694191126),(171,17181712544),(178,5718905027003175641100),(179,15089733919008555704326),(183,122609976590540),(184,140202833838295),(185,477417847941996569),(186,17046470728),(187,51130847731741),(188,24741763350557),(189,139646030626869),(190,633895426261040314365682196520),(191,1153061709118496990),(192,84672462872628),(193,40134322102279),(195,12483698833),(196,7674638251220450508936),(198,1148555359436415127),(200,563017579560869933),(202,68723033915428),(203,9334737104521325355032),(205,17614299425299583524083711711071748162),(206,2150175604651713039715281226006550),(207,1026930676136460420),(210,328778717394550801),(214,123617277219021112790482961),(216,15638011944),(220,1062975419294580776),(224,77078171625942894737825912),(225,32040334703973305313345580),(227,33551602609416438540681262),(228,3911164655021102276637),(229,140202833731774),(230,9408974521602200494280),(231,1148541615004549206),(232,14430101639),(233,123709890969806),(235,262469584605138265085242023954),(236,255046177048829846113990811714),(239,1148544913942257870),(243,1139532216121892960),(244,10773348923201055662101),(245,77380661425344924375326928),(249,90718635196456),(250,125905154768936),(251,127008962027560),(252,95118829854772),(253,140202833838281),(254,56629546958889),(256,1026915284114505769),(257,140752589529248),(260,309517049565627119885565108249),(262,76170812696489731849265177),(264,1108003719659225238),(266,56630687506439),(267,2150187988283678258524364005031976),(268,119860593524789),(269,12483674284),(270,2150187988282423762820015870640149),(271,95668719894569),(272,139104932896983),(273,98531217785703672605704233),(274,126455515504774),(275,136351857418281),(278,5460799251301416796197),(280,140204578291884),(282,140752589611168),(283,14765154356),(284,139100905914420),(287,1031448572635545640),(289,32038969428718725445689350),(290,64987105329087717628346441),(291,1365185175439756402694),(292,40878122108415084103726418137956098056),(293,3689740657049234284569),(296,1153061707440529568),(297,213862125658156),(298,123159664861280),(299,6789194543930004275240),(300,8560118009300832780328),(301,32040334685952308592975892),(302,981902929958609095),(303,1040432680737505320),(304,70126183868681498664402984),(305,13429792686745225437225),(306,12483698728),(308,7637857366808617689224),(309,463923544016363545),(310,8560325195776761331845),(311,74960817127884703157878837),(313,37782843009597785174777873),(314,391853302507347993),(315,1013430876799418384),(316,8389484597),(318,1148557008100360244),(321,3911007015288839544854),(323,55531914272813),(325,1148544363515273416),(326,9408979010355735986228),(329,42540468488704678120736745594020855860),(334,1153061707440578720),(335,1135037413527748797),(336,127008492937348),(339,1153049061915877565),(341,1040457422702567571),(342,2150190453584585937943940529537028),(343,136904298405928),(344,963852242262868021),(345,168797668312495662340071768507744478674950),(346,77078282337941882249027756),(347,9150598493086072537208),(348,17114325164),(349,1148544913941979177),(350,127558718431396),(352,8302021209458690121872),(354,14905446648649733365809),(357,436883251869720593),(358,140754602811564),(359,140203236532264),(363,11879702568),(364,9445804952206936760465),(365,4516045199541174904832100624824719644232400900),(367,11879456808),(368,136351858229289),(369,1148557008570081332),(371,7674683292164526555269),(372,609138438975003871660595593416),(373,17614360195766439160911289001315549188),(375,12550823988),(376,12013690932),(377,9076816011044274528403),(379,4021840609816753848364),(380,8302025709209892561029),(386,9445881510652964102334),(387,139103322161238),(389,140202833682585),(391,463925193283641369),(392,139652808810604),(393,1112492474402897972),(394,120958628175924),(395,828760198978109492),(396,846774597487591476),(397,846777896022474804),(398,262474421378417961215692431364),(400,138548666662965),(406,101715093651496),(407,684615321202122776),(408,136901614051380),(410,101715026550825),(411,2251570318789153807915918123278354),(413,8560194582591139160104),(414,689131016531509288),(415,3763527633344072458260),(416,463926289104052231),(417,1153058407227531316),(429,1148553160010858686),(430,562984041838772248),(431,16912654389),(433,68725651234845),(437,140204443902004),(438,77380661308180405898756159),(440,3062906324572005821166662866583556),(442,68725651185684),(444,139100906020916),(449,1013430876867526816),(453,32038674262801896899411984),(455,9371945884229978734734),(456,119685464129957286631448605),(457,2150185511193899046344696401207302),(458,1108003719121936531),(459,391847254589407257),(464,1013431426018902040),(465,16712015912),(467,1044958822098567304),(468,69823399088004176815374468),(469,136904835899432),(470,10268893316),(471,30528587021051370249035817),(472,828752501322260532),(474,730406688509696678035254820870),(475,3911007003743766126614),(478,2535563673971511854170021369708568),(480,1031442522436575284),(481,1121531562514907176),(487,1026932878649892996),(489,563005484933161013),(493,15638241320),(495,68722496970784),(496,11953940563712092479558),(497,12027736546106405347334),(498,140204712501300),(500,53332421566486),(504,11964390749664490471950667410875400196),(507,119989651124392436487471108),(508,963883583378350214),(509,8560118007649551155240),(511,1035945575865442438),(514,1480779323962796200058800211902473),(518,140202699505868),(519,128108608659496),(520,15638257704),(521,1148544913673625776),(522,68723637919785),(523,123159664394264),(524,563003284902903825),(525,74357719596926305678991495),(528,1112490274037334068),(529,6789122479188066500624),(534,53330475188253),(535,1135030266031128724),(539,2213847995020170379270),(540,68726255132717),(541,15053020595190753755202),(545,436891499951816712),(548,14942313103653039841350),(549,1148544913472086056),(550,128108608430120),(552,7748321630426986422324),(553,51132458672198),(555,1148541614467678398),(559,74357719601440902502604825),(560,125909182554260),(562,1148545463831027751),(564,9408884439713913167897),(566,136901613223976),(568,6789122479188067000360),(571,4612122915423555747869),(573,9076816018191838306356),(574,47834259382294),(575,8389042212),(578,563009333827641385),(580,105009870503965),(584,118211393167513),(586,136903559790678),(590,47833453936662),(593,563003285104205849),(595,936860884424458385),(596,123708816695429),(599,103365100068916),(601,15033630753),(603,8560329691126360490116),(604,139102583201820),(605,8781695128562264572077),(607,436896997912944672),(610,77380661308234286330216464),(613,968358042457481349),(614,2550308883),(617,68723033874473),(619,139652405919816),(621,127008962355252),(622,1148541614937571529),(625,262463237855234218180017823750),(634,1044949476249731207),(636,139103053660364),(640,1148553160883421371),(646,140202162593927),(652,495452589698629695),(653,6912925703),(654,1010191112391524742975638306882),(656,47833655091207),(658,127008962699471),(660,1148541614937571481),(665,68177841971287),(668,309514329667076999896671682592),(678,34088887230489),(685,139102650998985),(708,9408947487359112798260),(711,74959304463343812181368885),(713,936832844864520327),(721,140204444344510),(725,15436906723),(728,88255311515560969450618884),(729,255046176790539395337235800130),(730,139647976374296),(734,140204444524769),(735,554003234219024457),(740,68726724984883),(749,1139528366891671624),(750,136904567341142),(751,9408956492909435781240),(752,932333093527847048),(755,328789163828887577),(756,10268876852),(758,74357719601440902302081201),(759,55528894382125),(762,1071984270166769830),(767,1040449725516685447),(786,9076816019291618295955),(787,40133852315665),(790,7181492262),(793,689133216293068933),(794,1002753497152480338513062150150),(795,139653077540880),(800,8412661163494734856244),(805,973052910991602402545413726274),(807,436896997510029337),(812,201218077605934),(814,9408879935014238273736),(822,2150190459931741683865219334553604),(829,1026945523033211012),(858,1842040974185308206),(867,1040455223410835663),(878,7181492294),(881,16912310325),(888,1148555906038005812),(895,436896997912944662),(896,905324690909896839),(905,140202431144134),(906,6789122479188066992214),(909,1153061708313116862),(910,56631425908743),(924,47834259308569),(925,1769950938648330244),(927,631424986976031819071848169606),(929,1823994134176776196),(934,3252489),(935,3350793),(937,140204712960220),(944,123708817088660),(948,20771337599837721755763337266649415684),(949,3252517),(955,684615866931126296),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,1842030525603495980),(964,127008023109777),(966,117656133484605),(969,68725651234869),(972,3318085),(976,3252551),(977,3318087),(978,31133049948873631759269904),(980,14942340130748496445506),(981,14610298737421724516418),(985,26296830035468166193389572),(986,981902380337037398),(988,17114833101),(989,563005484933161020),(991,56630687965263),(992,123709756219444),(998,77682080885699778205286536),(1016,51682885287961),(1019,1013422629590343732),(1033,1035942826683719814),(1052,963853888912793621),(1060,140204712960188),(1066,53330340872217),(1067,490925348289355796),(1071,7379260632768388177945),(1072,138003474841748),(1074,117653516034101),(1080,262463237117301404836852572166),(1086,138546787024920),(1088,139103322169492),(1090,9445854452216728027188),(1092,131406069620886),(1103,1139537163924217958),(1104,8389091360),(1105,1139533865389334624),(1106,1139536064412590180),(1108,563009331076177940),(1113,563017027187785773),(1116,8449491581455825870908),(1118,17593863946245),(1121,1783494178089844768),(1122,16911933493),(1130,1116972980930379896),(1132,139644486557721),(1134,1117012568181407864),(1173,140203236565127),(1179,463922444504809545),(1180,68723033874464),(1182,2150098843603384418175927833501702),(1184,56629546786838),(1185,463922444504735766),(1188,1153061708313116883),(1189,122060220711059),(1190,1135011021490184339),(1193,262470492037476332790977060868),(1195,4161183766),(1197,1148539965200285846),(1198,17114521753),(1200,84122774044758),(1201,963825851366285353),(1202,140204713124069),(1203,115462210887732),(1204,138546787033113),(1207,1013411081497002120),(1216,1013394038865428616),(1221,17114521750),(1224,1010196854899879905402200621122),(1226,68722228437009),(1227,127008694263961),(1230,7181320242),(1231,3154378774),(1232,140202833223773),(1233,1040449724912705671),(1235,115461875507252),(1236,84122639171612),(1237,1112492474402766900),(1238,118210654576692),(1239,3557064724),(1241,828760199582089268),(1244,1116976830227611700),(1247,982950687764323439362969903122),(1248,262470492037476332793191841836),(1250,103366442246196),(1253,14765711508),(1254,1026935627428962436),(1259,139104932921528),(1260,490936345016475656),(1261,123709488152729),(1267,1153061707440586912),(1271,328785314934104086),(1272,463918595072925721),(1273,1040445326731427912),(1276,29140413816852),(1278,4026966036),(1280,140752589643936),(1282,905307647808536721),(1283,125357748543540),(1284,10847144909993683369990),(1287,887310291930628229),(1288,454896551270432809),(1293,4612140932571314167849),(1297,9408956488510449180792),(1299,29140279623709),(1300,53332622778385),(1301,4161183782),(1303,68726255165481),(1305,120960373006388),(1307,1117016417478754424),(1308,1153058408234164276),(1310,4026966052),(1311,1139534415212519476),(1313,463926291520200745),(1316,68723637919776),(1318,564561413225772584451523641396),(1319,563003283896442905),(1320,118210989957172),(1321,1148553160883396798),(1324,3557081110),(1325,1121523861571182644),(1331,1787965337157812228),(1334,328801260268757017),(1336,1013423728363749521),(1338,56629009915926),(1339,16912310364),(1340,53332488560657),(1350,1153045214564819145),(1351,14647138180724011745284),(1354,1139537709519003701),(1355,140203236532443),(1357,140204712976574),(1358,563003286043729945),(1359,53332622934041),(1362,68722496839697),(1363,74357719601440902301278233),(1364,47833453740057),(1369,1044961022799355956),(1370,563003283292266521),(1371,139646365769753),(1374,17614360195764928003663795611616092181),(1375,328785314934104084),(1377,950360687451996212),(1379,51133398310982),(1381,122406174444905658178387972),(1382,68722698199065),(1386,53330340814865),(1393,8781663611061588770958),(1394,495452589698629654),(1395,936844940499099784),(1398,16912982191),(1403,140203236565190),(1407,563009333156831302),(1409,139652406370436),(1415,67625804152854),(1421,828750302635278469),(1426,1842030525804879918),(1435,1040457422433992870),(1438,495452589698654246),(1439,1148541614467727495),(1443,463926292795432998),(1444,56629546967087),(1445,1040455222470705287),(1447,11953940559863398596612),(1450,138551887462461),(1456,136904768676024),(1457,136904298799288),(1469,1153045214564819104),(1472,125908510998661),(1473,140754602811567),(1478,1153061708849963198),(1485,463918595274252313),(1486,5838979091),(1494,1002763471934474052089535889474),(1496,19949194611137382822494212),(1497,13221855373),(1499,563003284903239712),(1501,2150190453584401461496005454520324),(1506,14942159953224739758086),(1507,47832111587335),(1511,122060220735623),(1512,16912310332),(1515,905324690909896837),(1524,56631627472937),(1526,1117010915222388856),(1529,22542136057863),(1539,127008492937417),(1543,9408884439714182586569),(1544,1783483730783322156),(1549,1153045213558153369),(1551,8389361723),(1553,1117012568382709880),(1554,68726255394893),(1555,1026936177184374916),(1559,463924644064911433),(1560,463924644199129120),(1571,9408974512256620175567),(1576,120960709066900),(1579,8412697197792869286036),(1580,47830702170132),(1584,1819512526325678109),(1594,140204444491960),(1595,68723637747741),(1604,56631627259945),(1611,436892599463739424),(1613,1067478469435760772),(1614,828750302635278483),(1615,2150190453584290749503065928286212),(1616,56631627210784),(1617,563005485335814217),(1618,463922444504735785),(1625,6912622639),(1644,828750302635262087),(1647,120960977502356),(1649,454892702778236933),(1650,129757876101284),(1655,14765711556),(1661,563003285842878496),(1662,68725651120160),(1666,14765670533),(1668,77078319064778147395240038),(1669,53327991848980),(1674,981897982155882520),(1675,68723637723161),(1676,1153061707239112879),(1687,563017029805056045),(1691,1108007568553951385),(1698,563000534513369133),(1703,463926292795433001),(1709,9408852908469007302810),(1710,436889298781020182),(1712,47833453633555),(1713,68725987065885),(1714,140204713099439),(1715,1108003719927685270),(1716,463918595274121235),(1719,17114800329),(1721,140204444549345),(1722,135254830145734),(1726,495452590436966473),(1732,1139538264443338916),(1737,47832916992025),(1742,8449491560009442959410),(1750,127008023060630),(1755,1144032513120985220),(1759,5838782483),(1761,563003284634443793),(1763,1148555359436914863),(1770,124809335308436),(1773,252559716987521837668862312452),(1778,178283314408939000453610389508),(1790,15089828501747556081668),(1792,119687567288493311217205314),(1794,9076870067985173766183),(1798,140203236565158),(1801,391853302507315220),(1806,68726724976693),(1807,56628405936150),(1809,495452590168531017),(1811,968375085693083795),(1812,216195324652494865),(1819,47830433603591),(1822,129757876101316),(1826,262474118076930293647676858374),(1827,98530332314965985013850118),(1830,47833453936665),(1834,139103322169540),(1835,139103322169477),(1845,222108462866476),(1851,109409662066710),(1855,17114800357),(1856,140754602934447),(1861,68726725247029),(1872,88520954478620),(1873,88520953921552),(1877,77380661420849020725223623),(1894,47830903496724),(1896,1148554259388268664),(1903,2150175607069896720337864199553028),(1905,15944596504596),(1910,9408956494009484279928),(1915,139648245620868),(1934,981897982156275784),(1935,131407143452876),(1945,391835709717291015),(1956,40133852299281),(1964,1148557008704413871),(1968,9224371956933029675195),(1969,17045921817),(1971,17046151221),(1984,127008962584740),(1988,1819512527667970077),(1992,125908712800453),(1993,53330475188249),(1996,1002757728392889523761355890709),(2006,16980385945),(2011,139103724937380),(2013,391853302507372569),(2014,55529364168745),(2027,9150485859658302169097),(2034,77380587633794102684196905),(2038,463922444773285961),(2047,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2732746 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c1b48fbd02e9 0x3f920a9c09f0166 0x28bc476416b8dbe 0x35bc08788e302d6) (w 0x54c39386b71cfe 0x27e04f80b3006a 0xabc1d18d73105d 0xd4005809d082e)) (q (w 0xcd406088228167 0x55a060c09d006a 0x353c0608153837a 0x2c04e80e702f6) (w 0x54a060c0350e66 0x30405941538e66 0x2c04e809f082e 0xd40a983348183))) (q (q (w 0x2cc005809d082e 0x27c20b80c118ea 0x2ce01a800b013a 0x27420b82af105d) (w 0x2d8a060c00b006a 0xd404e881d066a 0x105c01a80c102a6 0x2cc005809d013e)) (q (w 0x35bc0a9881c8183 0x27404f84170182 0x2e01a80b30016 0xd620f84f507fd) (w 0x143bd8e450185 0x12c427409d8306 0x27e44f89208097 0x12a059c4b91099)))) (q (q (q (w 0xc82025cf6311b6 0xcc49a40c18066 0x1e4c3ea82628187 0x384c290820902ce) (w 0x6cc252824882a7 0x5ae16f825882cf 0x5ee491801911e9 0x2c00c8173109d)) (q (w 0x6ce0b980b28327 0x64e002800b0326 0x71646381731089 0x77647b80191259) (w 0x5a0c9c00b0326 0x6447e415182a2 0x3040c941ed926a 0xf4459b40c18016))) (q (q (w 0xecc1198a6d040e 0x190c7db8e3d03aa 0xa404e41938102 0x1f603e8166813b) (w 0x9e41c383890139 0x11fc42a8281149e 0x213a04ec1b506d2 0x6448641678032)) (q (w 0x2740f8c8f103df 0x24b402541ff8016 0x5ec0ff82cf0097 0x9e409f41ff8016) (w 0x315a0ffc0c103fe 0x15ec2b986af0b52 0xcfc2348aa701ea 0x81632d86bd0822))))) (q (q (q (q (w 0x3e46fe801d151d 0x10ec29c87ab0202 0x33ec25f8bb700de 0xda44638903036a) (w 0x274486401d84f2 0x304200801d040a 0x5ac406401d83fe 0x302037c627040e)) (q (w 0x740e282cf156e 0x54a00ec0c104f2 0x7fc00e800504f2 0xb9455e401d8182) (w 0x3060b3883e813b 0x40600581dd02e6 0x40445d801911b5 0xcc48541018016))) (q (q (w 0xdcc42b88a882a7 0x133c617833682cf 0x1ce44a18ae51692 0xf5c0938d93061e) (w 0x7408080051ad2 0x27f414489ae803b 0x5ae00c882e8203 0x2c00e81c5903e)) (q (w 0x414167882083ff 0x20b44128827000a 0x7441781ff032e 0x1642bd865c840b) (w 0x78c13f88230572 0x20bc35e847f040a 0x7fc2788197105a 0x65e00e8401104a)))) (q (q (q (w 0x5c14f85630081 0x35f424089368083 0x114c34986950ed2 0x4a46a288b303c2) (w 0xb9428d8101147a 0xe42080c37307ae 0x29241cc843714ce 0xb464f831d173a)) (q (w 0x146c659809708fe 0x4a61b4800505ca 0x14dc204845b0df1 0x4e419741e18942) (w 0x2c0ff801d03c7 0xcbc4138128840b 0x2c0cb81ff003a 0x40458788b28413))) (q (q (w 0x824080c3d705ca 0x2c0cb81ff065e 0x13e20cbc01d104e 0xaec18242098a9e) (w 0x208a105c72b0cba 0x814410820b1f7a 0xda441284f10802 0x2c00e8197065e)) (q (w 0x81600e882f03fe 0xbdc1f08aff0a39 0x8ce3c0879b07ae 0x3a43e987bf0891) (w 0x38742298ac704c6 0xe62074c3d70f26 0x16fa11dc2c91692 0x114c3ef86f70cb2)))))) (q (q (q (q (q (w 0x3a411987810856 0xee45dd40e987ae 0x3a45218b471422 0xf5c1b4823b09a6) (w 0x65c0ff832f040a 0x2c00e8005104e 0x28f40f489fc803b 0x246400c88f281d3)) (q (w 0x15c403f8016832f 0x2b203fcc070aee 0x1fa056cc0f0cce 0x5cc420407f889a) (w 0x3e0448b41e9917e 0x7fe51e8fbd03aa 0x12e00580190095 0x141b283590139))) (q (q (w 0x272102c2e51966 0xe6c51e8281070e 0x6d412d8205073e 0x2761728cb3000a) (w 0x6cc102c53311ed 0x12c01988bb0016 0x6426b404b8016 0x16643dc81ce8367)) (q (w 0x79c47f87250986 0x6cc45185db0066 0x12c4b441cf8016 0x79e05d80128097) (w 0x2ad4422807f107d 0x1fe00e804b10be 0x23ba0b7c57702dd 0x1b2119c8df0032)))) (q (q (q (w 0x14014838701f2 0x9e45278369067e 0x12c03f81b51272 0x12c13c809c8053) (w 0x14dc4c840298052 0x2760c88d2e80ff 0xd42af83bf002d 0x3e620988da806b)) (q (w 0x64642782cf1089 0x8ee47282cf11dd 0x5cc16380f9118d 0x9e411d8191159a) (w 0x12c014827903d2 0x150c26e40f9803a 0x311c2b6823d802e 0x1d840d88009109e))) (q (q (w 0x3d407f883d0483 0x7ec42742498dda 0x10c40e141fb907a 0x7ec0b9824b074a) (w 0x45c1ba81670a5e 0x3e40f482790492 0x12c014801d04f2 0x3e4021883881f3)) (q (w 0x210400e80ff107a 0x74a014c02901fe 0xa404b40f98a86 0x311c07c40298096) (w 0x3e60d8800909ba 0x10c47f80ef0ffd 0x11741d740ef8986 0xa207fc4851436))))) (q (q (q (q (w 0x12c13c804b027e 0x12e00581c50053 0x15dc0e8894b0025 0x151c10483c504ba) (w 0x45e26a89cb09d6 0xe9c5a583c50025 0x20b2049c1b10126 0x2a5416788210272)) (q (w 0xa4417804b0052 0x3e46238034827f 0x130c0198009105e 0x12c278800b1042) (w 0x4fc00e881d0362 0xa40f140358052 0xd6005804b006a 0x7401a877701fd))) (q (q (w 0xa4005804b065e 0x76014801d0256 0x23f2014c55b022d 0x5fa01ac2551f5a) (w 0x1184179404b83d6 0x86c2ff80210026 0x14940fb812109aa 0x7436085a90212)) (q (w 0x27cc255842681ff 0x2a5c0288016822f 0x1004052811711fe 0x45e47a8411003a) (w 0x5c17484a90cf5 0x2a5c35e865b188e 0xda44fe80f511fe 0x1bb447a8411003a)))) (q (q (q (w 0x7412a8035022e 0x4ac4cb801c8257 0x4fe0bd800a8257 0x7c4005412b8256) (w 0x15a4025412b8256 0x1974395804b8962 0x23d4207811711fe 0x3fc09f41178256)) (q (w 0x2c0f8812b022e 0x24c097826e81ff 0x740de800b0d8a 0x8ec1ec804c8127) (w 0xb411680931bb6 0x51451e80f5000e 0x17bc1b48097011a 0x1416789190186))) (q (q (w 0x3c01986e305ca 0x24e00580ff003a 0x12e395804b03bd 0x13a40ad84d90045) (w 0x3d429781bd1dee 0x1dc31c80e30df2 0x12c061800106d2 0x2c00e81f7081e)) (q (w 0x7407f800f0126 0x25c07a826e80ef 0x27c36281bd075a 0x9b400e84f10016) (w 0x3c27880770362 0x24e00e80a501fe 0x1c6ed80550099 0x2342f781e5045a))))))) (q (q (q (q (q (q (w 0xd7c51e89fd028a 0x243c04988e505ca 0xda444f891b000a 0x3fc2788077013e) (w 0x33f4001404d8016 0x211429786db0356 0x36426c84e90286 0x56c2c78023100a)) (q (w 0x3d41e681bd075a 0x23404b8d9d005a 0x1342d682e508fe 0x246c00286c506d2) (w 0x13c40058077013e 0x13600e80ff001e 0x268c19d83c50751 0x15622680a507da))) (q (q (w 0xef203bc1bb0b1d 0x24e00e813d08ee 0x48424582b900b1 0x24d435e8af70cba) (w 0x1b8c27885ad0126 0x2c01985d5009a 0x25c10e809281c7 0x7409e847f08ee)) (q (w 0x3ffc5d64093809a 0x22c1f480c9035e 0x1c1918e6b070e 0xbec17e8145042e) (w 0x7409e8005011a 0x231402682e50bde 0x38c04988ed122e 0x2c2ea80330dc6)))) (q (q (q (w 0x38e00d80c08193 0x13406480ff800a 0x3eda08bc00b0baa 0x48617282fb03aa) (w 0x484095c3670181 0x2c064811703da 0x4f40028104822f 0x34da082c04d003a)) (q (w 0x23fc2a984d50d82 0x1e0c1698a9b1452 0x10b4154838504a6 0x1c04581af144e) (w 0x7409e82fb05fa 0xb942f7810503da 0x2c2ea81dd009a 0x8cc08b81970256))) (q (q (w 0x23fa003c00b0192 0x1341b384891536 0x7400380550baa 0x862045c00b0182) (w 0x28ac1c280ad14a6 0x11342bf80f3040e 0x8432d80510d7a 0x13400e800700f2)) (q (w 0x15404588ff0baa 0x3ca028c01d000e 0x27e40a280f5040e 0x1134172857f06ce) (w 0x1c00e813d017a 0x1343718093126a 0x2c02880330baa 0xcc3718093109a))))) (q (q (q (q (w 0x1e00585d500a2 0xb400e813d01b9 0x14617282fd05f6 0x15609a84910421) (w 0x1e043d4807f07a5 0xe1c73585570aaa 0x17bc1b4835d00a2 0x4f40028cb3077a)) (q (w 0x24c23b82e5003a 0x1e600580330dc6 0x28f41cf828101d1 0x380421d876b164a) (w 0x142c284a103b2 0x15542ab82e51966 0x66c2d382b28117 0x1e942048a7908b2))) (q (q (w 0x4f400285570116 0xb94659851b003a 0x12840e3408b87ae 0x28a426787a50f7e) (w 0x32cc04589371c46 0x1b8c03c809f11da 0x1c00e813d000a 0x22e005803305ca)) (q (w 0x7409e81010251 0x15b4294801c8193 0x20f4565877e81bb 0x374297809d183e) (w 0xb9465980050a36 0x32423f8097005a 0x1b8c02680c911de 0x202a064c00b0066)))) (q (q (q (w 0x47412381ab0b1e 0x4f436283270736 0x28f417282fd003a 0x1cac1b640dd8016) (w 0xf5c0de88c501ba 0x24d4476835f0a36 0x13400580330192 0xa7478e404d803a)) (q (w 0x6f4064ca010406 0x13412a40dd8e56 0x3fc026c01d0116 0x2c059808b8016) (w 0x10b407d82ea81d3 0xbf451e802d01d2 0x23dc172800510ca 0x134005800702f6))) (q (q (w 0xe7c0d780b281d3 0x3a41b28a3d0502 0x72045c00b0116 0x2dec3da4035806a) (w 0x8c160872b053a 0x2c362858f02b6 0x23fc2b6801d037a 0xa040bb839e8047)) (q (w 0x255c1c382ad1a8a 0x20fc07d8023023a 0xda404b8a3d005a 0x22c47880350562) (w 0x5ec47b82e5000a 0x8e0058007009a 0x1c490891b0125 0x27460f8370806b)))))) (q (q (q (q (q (w 0x1b140d1817704de 0x27f407d801d000a 0x19b2026c3690016 0x1341cf8a490502) (w 0x1b8c016824101f6 0x141af89fd147a 0xcc01a836905ca 0x8c03c82550016)) (q (w 0x338c069404d803a 0x1442688c513f2 0x255a03cc2e50bde 0x47467180fb0cda) (w 0x2314137884d13fa 0x17bc03c8255037a 0x13410280bd06be 0x4f400286c5006a))) (q (q (w 0xcc00e802305ca 0x258413740358016 0x3b4163839f0346 0x6c464f826d040e) (w 0x25c51e81d5005a 0x1436282b106d2 0x169c38e88f7014a 0x2440cb82e50bde)) (q (w 0xd40bd801d0046 0xe4a026c00b000e 0x2cc17285ef000a 0x100402688fd039e) (w 0x65c2d3871d11ee 0xb9400e80230122 0x2c003803502f6 0x80c14e80168047)))) (q (q (q (w 0xd639581bd1402 0x1dfa026c01b107d 0xe7c1c3828105b6 0x3040d7842d01f6) (w 0xb94659892d000a 0x28f44fe802d1246 0x13c400380191ece 0x912003c00b0046)) (q (w 0x6cc4ed8135037a 0x27f407a800703e2 0x64278801d1ece 0x1da003c00b0046) (w 0x2b5407a880d026a 0x1b1400e8f6713fa 0x8e00580070032 0x8e01181ef0015))) (q (q (w 0x25bc0ae805d0041 0x4d44ed86c5044e 0x1c00e8023037a 0x322448b40218016) (w 0x2292011c0071242 0x1c011809f1912 0x23ca011c0210016 0x244010800712c6)) (q (w 0x23140ff402d803a 0x244011802d0066 0x8e0058007003a 0xe1c07d81030005) (w 0x27e40bc8243011a 0x23140e481af085a 0x1447e8bc70166 0x1c01082e5040a))))) (q (q (q (q (w 0x14c5a740038016 0x40c3cc822f0452 0x5e47de8a3d01f6 0xd9c4fc8c61144e) (w 0xcc2ed883f035e 0xb9410280050006 0x2c00380210046 0x8e01a89348007)) (q (w 0x2c0118033060d 0xc12a8021003a 0x2a001c021003a 0x2764111402381fe) (w 0x8ac27e8e8b08aa 0x37c03f819d0452 0x1e8c2ab8e1f14b2 0x14412381db0f02))) (q (q (w 0x6c1c483871cd6 0x10541b48097032a 0x134c00e813d000a 0x8c00382e5178e) (w 0x1c52011c00304f2 0x23cc6ce81bd079a 0x841588369145e 0xb6172801d000e)) (q (w 0x4c01d88b91085 0x3ec7508cd902c6 0x28f40ea81d701b2 0xd7c5178389070e) (w 0x1c20a8369012e 0x89c016801d0dda 0xc00386c504f2 0x8401182550016)))) (q (q (q (w 0x24448c4003803a 0x224009400791de 0x7639589e68017 0x8648c8ce51245) (w 0x8e2011cea30845 0x203418c870305b2 0x222424c84a50d4e 0x36dc0d785911ace)) (q (w 0x17a406080070002 0x82429784d509e2 0xc00c80450156 0x2fc253838e805b) (w 0x16b4321802c80a3 0x243400180450782 0xc0228019147e 0xfcc1ca8012805b))) (q (q (w 0x28e2029c6c10bfe 0xb8c49980030e5a 0xc022802d0006 0x8e45c18208805b) (w 0x1de39188490ea6 0x114019807991fe 0xd0a016c003005a 0x24ca044c0030e5a)) (q (w 0xc048808900ee 0xb60018045005a 0x3e4410d800308f5 0x136c2928109047e) (w 0x11600186c10b52 0x14646b483e9066d 0x1bfc1eb8e4d0712 0x136425b4077824e)))))))) (q (q (q (q (q (q (q (w 0x1af41ed81f7003e 0x7e001892b15ee 0x2bdc24585fd08d1 0x235c03b809f0cba) (w 0x7b4278802d105a 0x22e00488ed126a 0x23b40258083013d 0x242c00483db0e56)) (q (w 0x20b40f684f10116 0x24d2041c935005a 0x24476820d0416 0x7b4278808b1216) (w 0x20e041802d105a 0x8ca045c4e50631 0x23600480830066 0x22e001808b0e19))) (q (q (w 0x176424c86550291 0x2c0c28783d10812 0x8e416b8021024a 0x16941d983cd0116) (w 0x6e435186a90d62 0x16b432183db1b12 0xc00c84d503ea 0x23fa046c08d0106)) (q (w 0x1ac404582391aca 0x36240dc86a30d52 0x2340fa864307b6 0x22e00180830066) (w 0x5d2046c0091039 0x5aa049c0190b5a 0x5044f74097805a 0x23640018005157e)))) (q (q (q (w 0x64c2d68923041e 0x24c04b80190106 0x28c486408b8116 0x1e404180190116) (w 0x1e600180830066 0x20e001846d0785 0x1e44988e7f1269 0x24e17189328117)) (q (w 0x22a04bc1191701 0x88400180790126 0xde413240938116 0xf6c39188490136) (w 0x24c400180090c86 0x247a04dc0791266 0x212411c8b9b1eb2 0xc00488eb1266))) (q (q (w 0x24c47d802d1056 0x1e604d80791262 0xc1d5846d13ad 0xb44b2882e8137) (w 0x2d2016c08b00f2 0x1d4004809b12ca 0x24c078808b005a 0x18c0af402d80f2)) (q (w 0xa44009808f04ae 0x269c1778381079a 0xc6c5618317021a 0xb437685e9065a) (w 0x3e42031c00303ea 0x17fc00982ab00a6 0xc1e089ad09aa 0x15ac2b0815080a7))))) (q (q (q (q (w 0x22e048805680f3 0x142049c0ff0059 0x15ac47f880d026a 0x5c25881bd006a) (w 0x23fa028c0030f82 0x4b40bd8053006a 0x24c0f8846100a2 0xc04882330bd2)) (q (w 0x22e045802c80a7 0x1f7c3be86b503c1 0x7f41c486590fb2 0x18b459e85570aaa) (w 0x141078ca507ae 0x1bcc35a807e8137 0xa9434586390dea 0x1cfc10f86d7056a))) (q (q (w 0x1af432d84750906 0x2bdc706892b0576 0x17f426d80050cba 0x211442788470006) (w 0x244002801b0136 0x22c016805309e2 0xd4003408b80c6 0x29c440640078b5a)) (q (w 0x250400e8385023a 0x4b41eb81bd03fa 0xc442cd401d8962 0x8403c81bd0c72) (w 0xb42d680011246 0x17a423080170962 0x7401a80030f82 0x1f042f48461002e)))) (q (q (q (w 0x22c00780070006 0xcaa003c06300a6 0x256a00ec49d1c0a 0x1241e085df0262) (w 0x8600180e709aa 0x19643ec864b0b21 0xf5c67d80050a32 0x358c2ab842d0712)) (q (w 0x212c1b781af0a76 0x1aac2174053924a 0x1af432e873f088e 0x247c57b892b0576) (w 0x17a401686ed00a6 0x13c412a893311d6 0x8406780030122 0x1e03180071266))) (q (q (w 0x1c41081390059 0x8c47b0821a8043 0x34641d08d15006e 0x5f415c82cd0ada) (w 0x1cac15e804b104a 0x207c04681f507b6 0x8441780030032 0x2092025c0071056)) (q (w 0x207c105872b0172 0x12c010808d0802 0x1c415882f0032 0x8604981f0800f) (w 0x6c025c0091079 0x1eaa031c02d000a 0x2ec41fb84d1133a 0x52c45e80710f66)))))) (q (q (q (q (q (w 0x6c6858bb7097e 0xfa40028077036a 0x18c0168003024e 0x240a031c0070042) (w 0x24470801f04d6 0x840038063121a 0x18e00482328043 0x2ecc0df802f0025)) (q (w 0x33bc40682371466 0x9dc00184d50032 0x9fc5528cfd0a5e 0x69407e8f48805f) (w 0x94c3bd878305a6 0xb1c1548387005e 0x69c5668bd10a9a 0x1437680c106de))) (q (q (w 0x1c010802d00c6 0x18e0018096805f 0x1d0c3bf8aa51bc9 0x22844cf80f71c6e) (w 0x69c771814b117a 0x1400488e7107a 0x2822038c02d024e 0x10141da80a70b92)) (q (w 0x3dc0a5899f0306 0x31641b781a7159a 0x9ac09380050322 0xbc01680710afe) (w 0x212c010c021000e 0x6841428164805f 0x10b456683851cd6 0x42c1b7853b036a)))) (q (q (q (w 0x47c091850f0c6a 0x23ac4928005023a 0x1afc022800909aa 0x7d41ed82bd0bbe) (w 0x840178007036a 0x12ba017c003005a 0x19c46a822515da 0x1bb400a8bed0a1e)) (q (w 0x177c35f804509aa 0x840fa83db057a 0x34200ac003005a 0xc0358fd705be) (w 0x6d4017814a80cf 0x84004801500ce 0x844848933000e 0x204c15384ae802b))) (q (q (w 0x1afc59f8d7511aa 0xadc499872b08ae 0x7d41ed82bd008a 0x5403184d50012) (w 0x56001802111f6 0xbe4998bed1315 0x2aa410380670295 0x23ac1eb8127036a)) (q (w 0x54499801f123e 0x844848009000e 0x5b4559821a802b 0xdc46e86a31ab6) (w 0x72c1ad8e81146e 0xe14499872b1dda 0xdbc425401f8006 0xaf400f80e50736))))) (q (q (q (q (w 0x7d409e802d07b6 0xc00a80070042 0x504107817a802b 0x8cc0408abf0296) (w 0xec200fc003000a 0xc8c706839b0002 0x52c07a8141040e 0x7c1198081157e)) (q (w 0xc00285ad0012 0x7c0d380c0803f 0x1c09e801505c2 0x358423e8e46803f) (w 0x1e8453384d11b7e 0x239a010c127000a 0x204010877b0012 0x228445e8f3307be))) (q (q (w 0xb4093814b133e 0xdc0d3804a806f 0x12e5cd8844808b 0x243435e865b08bd) (w 0x82c42740678bfa 0x6d4278804b00ce 0x1142008037034e 0x7e00a8007003e)) (q (w 0x7c47d8063005d 0x5413a884a805f 0x1c017800911d6 0x359c1084007803e) (w 0x39fc00082bd1606 0x18c35d84d50c22 0x19fc1304015800e 0x1b5435185cd15da)))) (q (q (q (w 0x11b41d580830626 0x1d401686ed03ea 0x1a00fc003000e 0x29d200ac0150bba) (w 0x452d402f824e 0x1c3088e7f105e 0x4dc54f40378006 0x168c5c68017089e)) (q (w 0x20f41c283890a76 0x6d467d88a1005e 0xb45cd80a911ce 0x2d439386b7000a) (w 0x5400f80370012 0x240a016c00700ea 0x16f4016810f1aba 0x1d400480b50d6e))) (q (q (w 0xdc093801f000e 0x6bc63b4007802a 0x5600181f88013 0xc6a00fc003062d) (w 0xc088402d8006 0xde0018112805f 0xbc2022c0030231 0xc177404b8006)) (q (w 0x19e001837880c7 0x26e2035c0031351 0xc4d640718006 0x20e00189b280f3) (w 0x1bc2045c0030471 0xc1f2408d8006 0x24e0018a068123 0x2ec204bc00312cd))))))) (q (q (q (q (q (q (w 0xc070409d8006 0x28e0018a4c813f 0x2942053c0030301 0xc05540a98006) (w 0x2ce0018a5a8157 0x9f205ac0030625 0xc14640b98006 0x33e00189aa817b)) (q (w 0x1902068c0030b69 0xc22840d38006 0x37e00189a681b3 0x16c2070c0031389) (w 0xc56140e58006 0x3b6001887c81d3 0x53a078c003095d 0xc3fb40f38006))) (q (q (w 0x3f600187c081f7 0xa4a080c0030bd1 0xc19841038006 0x4260018314820b) (w 0x1622085c0031109 0xc210410d8006 0x44e001846c8223 0x7ca08bc0030659)) (q (w 0xc1b541198006 0x48600183fa823f 0x17a02dc00300b5 0xc024405f8006) (w 0xeb464e80128007 0x23ea024c70117ae 0x7c44844123892a 0x3e410800f024b)))) (q (q (q (w 0x4a60548bcf0025 0x28a095c117101d 0x283c61380550d4e 0x40403c8003026a) (w 0xeb202ac00709aa 0x131c5028429078a 0x1e608080a10c0e 0x156c017816f0251)) (q (w 0x11400940298052 0x46400f402f805e 0x46401640a3808a 0xb60708013008a) (w 0x802022c3eb0025 0x33c36940e18106 0x25c10040cf820a 0x2cc06786a5052e))) (q (q (w 0x1c08081050da6 0xcbc41540cf8c3a 0x4a63598c268233 0x1c48a88a5122d) (w 0x2fcc45e8020825f 0x2641d64021824e 0xcf209ac15d02c6 0x57a09bc1611636)) (q (w 0x1407541398262 0x34142a18c5681d7 0x46c15086c7005e 0x46e00384d50ace) (w 0x4d60de81010269 0x4c041894d014d 0xb6051802d005e 0x1240ae80f3033d))))) (q (q (q (q (w 0x4040de816319b2 0x4044c04049800e 0x1c070801e8107 0x3866a78824803f) (w 0x11c2079c1170269 0x389c09b8131006e 0x44c08b882a806f 0x4de00d88428263)) (q (w 0x208c08b80491202 0x245448c8019025e 0x1c09b413f800e 0x15b407c88e28283) (w 0x24640a0890104d6 0x4fc00381970066 0x245448c8019025e 0x4c2097c007000a))) (q (q (w 0x103209fc117038a 0x23fc05e87b90af6 0x4fc0e280550202 0x39c02a882a8283) (w 0x3b420a0c13f0282 0x1c449980bd0f72 0x50408c8033022e 0xb147c9407181da)) (q (w 0x3040398f8910aa 0x169c0da8ca10682 0x1ce014823303ba 0x27347a486370705) (w 0x220472b8e5501ea 0x8cc03981f10a96 0x1ce00380190052 0x82400b85730171)))) (q (q (q (w 0x1ee43918091059a 0x1403988ff0123 0xfc4036407383da 0x100442680f709c6) (w 0x49c0da88bd1a16 0x3284141814b070e 0x8542998033036a 0x15b407c40b9824e)) (q (w 0x24d405c8153017b 0x1dc13540b98066 0x1cc01980b911da 0x1c6038812f000a) (w 0x1c449880911265 0x7c2039c0ff00e3 0x4fc0e28073026a 0x40405481388173))) (q (q (w 0x23ec415813f014a 0xa2c2a840f98172 0x15fc07c80030156 0x24cc03886ed0baa) (w 0x3e605c88fb1056 0x23400b85951d55 0x40400180ab1aea 0x10c14585650d7e)) (q (w 0x23ec07c8125006e 0x4fc05c89331056 0x2f447f40378baa 0x7c403886ed0086) (w 0xb1468b407380e6 0x3040d38acd01d6 0x169c0ee80730466 0x1ce01b8071025e)))))) (q (q (q (q (q (w 0x13a4217804b0c49 0x143405cc02f0026 0x1bb402180a909aa 0x3e649988fb0d7e) (w 0x3e207fc3890595 0x1cc03885d50b56 0x30bc06640f9800e 0x29e4475892500fe)) (q (w 0x31455280ff0f02 0x6d445088eb124a 0xe24143838a818b 0x10b456688a1018a) (w 0x6d449285a7000a 0xdc097836f01f2 0xde03880731096 0x99462380410205))) (q (q (w 0x35d4246843d0e56 0x2cfc01786bf0aca 0x34145800709aa 0x17542d584d5021a) (w 0x3e435f80710dda 0x24cc47d8037024a 0x2702006c00700e6 0xde298807f035a)) (q (w 0xdc2c58cfd020d 0x22846508c310832 0x3fb201bc1b70b4e 0x1e9424d85b303b2) (w 0x1b742d38ca3006e 0xdc011404187ae 0x203c423811700d6 0x20ba011c01b0082)))) (q (q (q (w 0x10637680f3017a 0xd8a035c0f31039 0x6ac1c587ed018e 0x31dc1cc827f0346) (w 0xdbc38d836d0572 0x20bc407856d0e56 0x1b74109865501e6 0x1ac1eb8b471afa)) (q (w 0x14011800f0082 0x4bc00680710b4e 0x10609a800e8047 0x1d3c3a6807f1185) (w 0x13444ce8037010e 0x22f403b809d05da 0x30c46858ca10296 0x85409385a7036a))) (q (q (w 0x2f442740378036 0x2284143893c80d7 0x2b347718bd1010a 0x1bb42d3836f034e) (w 0x2104035883c80e7 0x85401b826b00e6 0x8c3768005024e 0x36006812f00e2)) (q (w 0x16ca011c5571ac5 0x358c01185551946 0x18f437c40378b4e 0x1eec29d836f0196) (w 0xe2429d836f00d7 0x8e0118cfb18ee 0x3c4345865f0115 0x1c00989cd1936))))) (q (q (q (q (w 0x14444a98a0880e3 0xf2c07280170d36 0xecc64b8071004a 0x1e2416f820918a2) (w 0x3ac3b687750822 0x1a4060802f1ffe 0x6d403e8183101a 0x1354119811b024a)) (q (w 0x23fc36080010052 0x2464496800d1246 0x1c609f8069800e 0x248c08d80e30249) (w 0x36b2039c8ff001a 0x248c03980a91606 0x1ce49a88ff001a 0x15447f407180e2))) (q (q (w 0x1c60e2800500e2 0x14038806900e5 0x1c600d884e80d3 0xcc49a8049001e) (w 0x1b2024c82f022e 0x228445e80f70872 0x69c1b78c59159a 0xcc49a884f024e)) (q (w 0x24b448c80690092 0x244024c007000a 0x4d4071800e80d3 0x207c09f806911fa) (w 0x1a60248019000a 0x2340b1818d02bd 0x21144078101014a 0x3a036c00d0256)))) (q (q (q (w 0x34412801b059e 0x1ce01980ed00da 0x1cc079801b001d 0x1401980ed00da) (w 0x562036c04900d2 0x154c1d68a291d46 0x86c03185010146 0x40408b825f0242)) (q (w 0x18e32d84110d7a 0xeb4009804b0059 0xb608b8099011e 0x34422883d00c6) (w 0x12403680690066 0x10640781170082 0x3c07982cf1049 0x104002800d0036))) (q (q (w 0x124034803301da 0x6c04881ec8083 0xb3c0f8404b8182 0x5ec02480050096) (w 0x119427f404b801a 0x104423485530fe2 0x344228063824e 0x1a6020804b0092)) (q (w 0x100c0728063121d 0x1a7439c847d07c6 0x1db43cf83290d36 0x13c5e2873b1bb6) (w 0x52c4cf88bd01ee 0x49c03481a71dc6 0x1240258005001a 0x152020c0070082))))))))) (q (q (q (q (q (q (q (w 0x10441588fb0262 0x1c4c017842e8093 0x196c02f83ed1446 0x12e26a89330d7a) (w 0x22841cf83890715 0x9fc6e1836f085a 0x15e422585010436 0x2494425804b11d6)) (q (w 0x17c4988049036a 0x4ec09286bd0cb6 0x10448f893311f6 0x154c6b14049801a) (w 0x97c090821b0a02 0x1af40488931005a 0x196c208882b0262 0x212c006891f1266))) (q (q (w 0x99425d402d8082 0x140402c8c23002e 0xe142a98a53015a 0x212c29d8c770b16) (w 0x24449881b50d7a 0x247c01684110cb6 0x12e0208933001a 0x2702027c0411095)) (q (w 0x154c02c827f176e 0x31dc2c583850712 0x23ac37f804f0a76 0x24c44508cfb0096) (w 0x1af449280050122 0x49c499800d123e 0x12401681b50082 0x34167891e805b)))) (q (q (q (w 0x10401689091266 0xb600080b2801b 0xc4417800d0746 0x16a020c00d0226) (w 0xbc045806705ae 0xe8c0138111016a 0x9e00689350226 0x243442784b30045)) (q (w 0x4f400288ef16c6 0x40138041125a 0xe8c5b088ff1232 0x8e003800d0226) (w 0x8c1eb806f1551 0xe8c5b088ff024e 0x3403a89230226 0xc2011c0010082))) (q (q (w 0x36011800d0226 0x24cc019802911fd 0x3b2011c00d019e 0x23bc011802780e2) (w 0x8e002882f121a 0xa6011809101d9 0xbe0038005026d 0x1e40658be902f5)) (q (w 0x1bdc3ff863b0db2 0x5e41c482d10df2 0x6bc29d839b073e 0x8cc0ee80c10f1a) (w 0x2e2018c00d0032 0x1afc51180a90b56 0x23ac47d81c109aa 0xbc37680050062))))) (q (q (q (q (w 0xbe0038023001e 0xbe01781c51055 0x28141d6813300c1 0x6c42382730fde) (w 0x3408084f10dda 0x22018c057000a 0xc400740098712 0xa4002802b005e)) (q (w 0x47c40e4029801e 0x8e01180291ade 0x3bdc134868504d9 0x281460d80a100f2) (w 0x213c4ca81bd101a 0x5c47f89330186 0x3ec07e8043019e 0x8c41788ef01a2))) (q (q (w 0xc2c0114029801a 0xa401180dd0052 0x344ca84c48057 0x207c08c872b101e) (w 0xac40e8d6f0086 0x1dea011c0230052 0x22844cf802107be 0x3404f8127036a)) (q (w 0x30947004029800e 0x3dc4df8a9d0946 0x24b40198147126a 0x27c093891911b6) (w 0xae003800d0352 0xbe00682d11c51 0x20342638155084d 0x83c4f883d1005e)))) (q (q (q (w 0x24cc03a861d1246 0x49c42781a90056 0x344778023013e 0x24b41db402b800e) (w 0x49c427800d11b6 0x8c477804311fe 0x3422015c02b121a 0xf44103820f0052)) (q (w 0x13446b084cd133a 0x3ccc45e809d05da 0x27c09381b51a16 0x3182014c007001a) (w 0x3ccc5e2801b1252 0x49c0da8d0b0052 0x14003800d013e 0x8c015809f0066))) (q (q (w 0x3b8a014c007001a 0x12cc018cc611f32 0x21040068127027a 0x14014890511e2) (w 0xa6011802b0032 0x1060068007013d 0xdbc2c5855700d5 0x33ec425853b0012)) (q (w 0x140da80911262 0x1046b78915124a 0xa400380230056 0x1046b789088083) (w 0x23b2014c02b0052 0xac00c85db00ae 0x1aa020c02911c2 0x20f45aa853b0012)))))) (q (q (q (q (q (w 0xf7404888ed19f6 0x238c45b88e713e2 0x2384011809f036a 0x10447586b7021e) (w 0x1c00680290056 0xe7c16880ee8013 0xc1c41f81ed06de 0xa6006804311f6)) (q (w 0x81442688711d99 0x3042020c00d000a 0x211c1cb88a10042 0x2a3411e4021801a) (w 0xe6c1c281cb0ada 0x1041ef802106de 0xa402180331e66 0x35bc39582510346))) (q (q (w 0x25c0224021801a 0x6144a48ae3014e 0x72c330818b031e 0x35bc2b684dd146e) (w 0x8c010872b04a2 0xc2010c0090056 0x8cc093883d034e 0xa600688b711ce)) (q (w 0x1ff2018c72b0191 0x83c01881bf005e 0xa447586b7021e 0x84004802b0046) (w 0x132c4064009801a 0x2ac613852f14f2 0x86003840109aa 0x8447f8033004d)))) (q (q (q (w 0x86417890d11b6 0xfc50781891019 0x1a0c3428a790076 0x42c06f80d301b2) (w 0xb404480e901da 0x3440108933020a 0x24340008401105e 0x193c04f4001800e)) (q (w 0x1c006890d0002 0x13407640018012 0x8600c80050122 0x67c613805d0835) (w 0x1ec2f64023800e 0x11ac06a88611baa 0x1af408085930176 0x35a013c4c10cb6))) (q (q (w 0x5a4276818708d6 0x9c00984d9014e 0x130408083ad02b2 0x61c0b480a6804f) (w 0x11bc2c980d70026 0x294c00b84c1004e 0x4e1d6865b0d7a 0x9e16e84c10229)) (q (w 0x148c05381e70331 0xf3c00b857319be 0x40400982b9004e 0x2da009c007075a) (w 0x8c009843d096a 0x4e32d86bd0202 0x8e1e580b1008d 0x87c05787cd0be9))))) (q (q (q (q (w 0x371c0bf82b9030e 0x15cc3728a530a02 0x196c35e83f9002e 0xb9a013c00d0022) (w 0x12d42bd80bf0a02 0x4c04a8023004e 0x8e32d86bd0202 0x87c118807b0be9)) (q (w 0x9c2608ae701ae 0x4432d86bd07f2 0x542f0800d0572 0x8c0098039007a) (w 0x9cc3f78ea30023 0x26c4078847108a 0x3b400d84010032 0x1b1400780210066))) (q (q (w 0x340048001000a 0x20240dd80108027 0xdbc0298ad5123e 0x2574007884b01ce) (w 0x2440768401023e 0xdc073400f801a 0x20ac03a8825039a 0x3c4118821101e)) (q (w 0x1004009809101da 0x1c00280010012 0x1c094801e801f 0x3ccc76f4011801a) (w 0x27c2218a770b16 0x2040a5814d01b6 0x7c2009c007001a 0x4242978013024e)))) (q (q (q (w 0x52c07a8011004a 0xb8404884b3029a 0x20409e84010d8a 0x27a002c00d000a) (w 0x46003800d1f76 0x7344818b9b11e1 0x244008890900ea 0x2420080050966)) (q (w 0x34007813d0002 0x248c09680508003 0x20bc47f89970006 0x18cc0054003801a) (w 0x39dc37b40058106 0x14bc2b580bf15c6 0x12a417c80171e3e 0x2034002811d1dee))) (q (q (w 0x248c427836f132a 0x100404980fd1a9e 0x3b4003800d1232 0x34400184f100ca) (w 0x1c0008009105e 0x1601a81c48007 0x8d42a4818b08ad 0x39c005c98b02e2)) (q (w 0x1fb2002c72b000a 0xdbc4ca86f71342 0x15b40bf880f0dae 0xd44118d4f104a) (w 0x14395803301da 0x382007c007001a 0xd4411882b00ea 0x240018005001e))))))) (q (q (w 0xe003800d0002 0x1c6c35483850039 0x1632d86bd02fe 0x1e0d380eb18c1) (w 0x24427800d125a 0x774003400f8006 0x2112003c00d0182 0x52c0d3856d000a)) (q (w 0x1cac04081271736 0x1e0038005801a 0x179a005c72b0015 0x55c0df87ff05a2) (w 0x2c3958123041e 0x240038005001a 0x800f0006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h79 h96 h106 h108 h120 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3909,(R u1 Z3 1),(R u1 Z3 1)⟩,Z932,Z1818,Z2676⟩,⟨⟨Z161,(R Z4015 u63 63),Z161,Z161⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R u120 Z2901 120)⟩,⟨⟨Z473,Z4133,Z473,Z473⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2207,Z3199⟩,⟨(R Z695 u142 142),(R (R Z1550 u78 78) u96 96),Z2437,Z3525⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z984 u91 91),(R Z1866 u108 108),(R u120 Z2692 120)⟩,⟨⟨Z185,Z4037,Z185,Z185⟩,(R u85 Z1112 85),Z2022,(R u121 Z2935 121)⟩,⟨⟨Z516,Z4152,Z516,Z516⟩,(R u27 Z1355 27),(R u101 Z2310 101),Z3291⟩,⟨(R u79 Z776 79),Z1659,(R Z2486 u108 108),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3952 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨(R u79 Z344 79),Z4086,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1169 85),(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨Z567,(R u21 Z1458 21),(R Z2354 u42 42),Z3323⟩,⟨Z821,Z1750,Z2570,Z3745⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3993,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1041,(R u101 Z1932 101),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z417 1),Z4105,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1229 u96 96),(R u106 Z2148 106),(R u121 Z3137 121)⟩,⟨(R Z616 u108 108),Z1507,(R u79 Z2412 79),Z3424⟩,⟨Z900,Z1787,(R (R Z2620 u59 59) u179 179),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3915,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z941 27),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2680 120)⟩,⟨⟨Z172,Z4021,Z172,Z172⟩,(R u21 Z1081 21),(R u101 Z1988 101),(R u120 Z2907 120)⟩,⟨⟨(R Z483 u42 42),Z4138,(R Z483 u42 42),(R Z483 u42 42)⟩,Z1322,(R Z2219 u108 108),(R Z3206 u122 122)⟩,⟨(R u79 Z755 79),(R u32 (R u27 Z1558 27) 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3935,(R u1 Z38 1),(R u1 Z38 1)⟩,Z990,(R Z1870 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,(R u21 Z1131 21),(R Z2035 u56 56),(R u121 Z2939 121)⟩,⟨⟨(R u27 Z528 27),Z4158,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3296⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨Z88,(R Z3956 u78 78),Z88,Z88⟩,Z1027,(R u101 Z1896 101),(R u120 Z2793 120)⟩,⟨⟨(R Z379 u136 136),Z4090,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u32 Z1187 32),(R u120 Z2057 120),Z3087⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1478 85),(R u106 Z2366 106),Z3351⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1755 106),Z2586,Z3752⟩⟩,⟨⟨⟨Z139,Z3999,Z139,Z139⟩,(R u21 Z1052 21),(R u101 Z1937 101),Z2850⟩,⟨⟨(R u65 Z441 65),Z4109,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3150 121)⟩,⟨(R u79 Z656 79),(R u32 Z1513 32),Z2416,Z3489⟩,⟨Z906,Z1797,Z2632,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,Z1845,(R u120 Z2684 120)⟩,⟨⟨Z176,Z4026,Z176,Z176⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R u120 Z2911 120)⟩,⟨⟨(R u106 Z495 106),Z4142,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1331,Z2276,Z3240⟩,⟨(R u79 Z759 79),(R u32 Z1609 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3941 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z286,Z4047,Z286,Z286⟩,(R u21 Z1144 21),(R u120 Z2045 120),(R u121 Z2943 121)⟩,⟨⟨Z542,Z4165,Z542,Z542⟩,Z1436,Z2332,(R u120 Z3304 120)⟩,⟨(R u32 Z794 32),(R u101 (R u65 Z1704 65) 101),Z2548,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1031,(R u37 Z1906 37),Z2797⟩,⟨⟨Z402,Z4094,Z402,Z402⟩,(R u32 Z1199 32),(R u57 Z2080 57),(R (R Z3101 u108 108) u122 122)⟩,⟨Z599,(R u85 Z1490 85),(R Z2379 u78 78),Z3372⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R Z2592 u122 122),Z3811⟩⟩,⟨⟨⟨Z150,Z4003,Z150,Z150⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),Z2170,Z3178⟩,⟨Z675,Z1517,(R u79 Z2421 79),Z3500⟩,⟨Z922,Z1801,Z2641,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,Z1854,Z2688⟩,⟨⟨Z181,Z4031,Z181,Z181⟩,(R u85 Z1108 85),Z2011,(R u57 Z2926 57)⟩,⟨⟨(R u106 Z505 106),(R Z4147 u63 63),(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1339 u122 122),(R u37 Z2287 37),Z3260⟩,⟨(R u79 Z772 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2482 u108 108),Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3947 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,(R u37 Z1885 37),Z2753⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4080,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1159 85),(R u120 Z2049 120),(R u121 Z3027 121)⟩,⟨(R u79 Z551 79),(R (R Z1443 u91 91) u96 96),Z2344,Z3318⟩,⟨(R Z799 u15 15),Z1728,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3989,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u37 Z1910 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,(R u120 Z1218 120),(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57)⟩,⟨Z612,(R u32 Z1501 32),(R (R Z2406 u15 15) u63 63),Z3412⟩,⟨Z896,Z1774,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨Z157,Z4008,Z157,Z157⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u120 Z2896 120)⟩,⟨⟨Z462,Z4128,Z462,Z462⟩,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z690,Z1533,(R u79 Z2427 79),Z3519⟩,⟨Z926,Z1813,Z2645,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3910,(R u1 Z6 1),(R u1 Z6 1)⟩,Z933,Z1822,Z2677⟩,⟨⟨Z162,(R Z4016 u63 63),Z162,Z162⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R u120 Z2902 120)⟩,⟨⟨Z476,Z4134,Z476,Z476⟩,Z1316,Z2213,Z3200⟩,⟨(R u79 Z752 79),(R (R Z1552 u78 78) u96 96),Z2439,Z3545⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3932,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z985,Z1867,Z2693⟩,⟨⟨Z186,Z4038,Z186,Z186⟩,Z1128,Z2026,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z520 27),(R Z4153 u63 63),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u27 Z1358 27),(R u101 Z2311 101),(R u120 Z3292 120)⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R Z2487 u108 108),Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3953 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,(R u101 Z1892 101),(R u120 Z2790 120)⟩,⟨⟨(R Z349 u69 69),Z4087,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),(R u120 Z2054 120),(R Z3050 u91 91)⟩,⟨(R (R Z586 u28 28) u140 140),(R u21 Z1462 21),(R u106 Z2356 106),Z3325⟩,⟨Z830,(R u106 Z1752 106),Z2577,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3994,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1046 21),(R u101 Z1933 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z434 65),Z4106,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u106 Z2152 106),(R u121 Z3138 121)⟩,⟨(R Z617 u108 108),Z1510,Z2413,Z3446⟩,⟨Z901,Z1788,Z2626,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3916,(R u1 Z11 1),(R u1 Z11 1)⟩,Z943,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2681⟩,⟨⟨Z173,Z4022,Z173,Z173⟩,(R u21 Z1083 21),(R u101 Z1995 101),(R u120 Z2908 120)⟩,⟨⟨(R Z484 u42 42),Z4139,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1325,(R Z2220 u108 108),(R Z3207 u122 122)⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3937,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z261,Z4043,Z261,Z261⟩,(R u21 Z1133 21),Z2042,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z532 27),Z4159,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2322 101),(R u120 Z3298 120)⟩,⟨(R u32 Z791 32),(R u101 (R u65 Z1692 65) 101),Z2537,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3958 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1028,(R u101 Z1898 101),(R u120 Z2794 120)⟩,⟨⟨Z386,Z4091,Z386,Z386⟩,(R u32 Z1190 32),Z2059,Z3096⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1481 85),(R u106 Z2367 106),Z3352⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1756 106),(R Z2588 u122 122),Z3756⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z2858⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3155⟩,⟨(R u79 Z657 79),(R u32 Z1514 32),(R u79 Z2417 79),Z3491⟩,⟨Z908,Z1798,Z2636,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z954 27),Z1847,(R u120 Z2685 120)⟩,⟨⟨Z177,Z4027,Z177,Z177⟩,(R u85 Z1105 85),(R u101 Z1999 101),(R u57 Z2923 57)⟩,⟨⟨Z499,Z4143,Z499,Z499⟩,(R Z1336 u122 122),(R u37 Z2278 37),Z3241⟩,⟨(R u79 Z761 79),(R u32 Z1614 32),Z2475,Z3633⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3942 u78 78),(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z289,Z4048,Z289,Z289⟩,(R Z1154 u151 151),Z2046,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z543 79),(R Z4166 u63 63),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1440,Z2333,(R u120 Z3307 120)⟩,⟨Z795,Z1712,Z2560,Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R u37 Z1907 37),Z2804⟩,⟨⟨Z403,Z4097,Z403,Z403⟩,(R Z1205 u56 56),(R Z2086 u42 42),(R (R Z3102 u108 108) u122 122)⟩,⟨Z603,(R u85 Z1493 85),Z2382,Z3378⟩,⟨(R u85 (R u65 Z875 65) 85),Z1770,(R Z2593 u122 122),Z3816⟩⟩,⟨⟨⟨Z151,Z4004,Z151,Z151⟩,(R u85 Z1064 85),Z1957,(R u120 Z2890 120)⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R u121 Z1280 121),Z2181,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z683,Z1518,(R u79 Z2424 79),Z3501⟩,⟨Z923,Z1808,Z2642,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z1857,Z2689⟩,⟨⟨Z182,Z4032,Z182,Z182⟩,(R u85 Z1109 85),Z2016,(R u57 Z2927 57)⟩,⟨⟨(R Z506 u78 78),Z4148,(R Z506 u78 78),(R Z506 u78 78)⟩,(R Z1340 u122 122),(R u37 Z2290 37),Z3261⟩,⟨(R u79 Z773 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2483 u108 108),Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3948 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨(R u79 Z331 79),Z4083,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1166 85),Z2050,(R u121 Z3028 121)⟩,⟨(R u79 Z556 79),(R (R Z1445 u91 91) u96 96),Z2345,Z3319⟩,⟨(R u79 Z808 79),(R Z1734 u42 42),(R (R Z2566 u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u37 Z1911 37),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z408 1),(R Z4101 u63 63),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1221 120),(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨(R Z613 u108 108),(R u32 Z1503 32),(R (R Z2408 u15 15) u63 63),Z3415⟩,⟨Z897,Z1775,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u120 Z2898 120)⟩,⟨⟨Z465,Z4130,Z465,Z465⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3187⟩,⟨Z691,Z1544,(R u79 Z2428 79),Z3521⟩,⟨Z927,Z1814,Z2646,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3911,(R u1 Z7 1),(R u1 Z7 1)⟩,Z934,Z1825,(R u120 Z2678 120)⟩,⟨⟨Z163,Z4017,Z163,Z163⟩,(R u21 Z1079 21),(R u101 Z1986 101),(R u120 Z2903 120)⟩,⟨⟨(R Z481 u42 42),Z4135,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1319,(R Z2217 u108 108),Z3204⟩,⟨(R u79 Z753 79),Z1553,Z2444,Z3546⟩⟩,⟨⟨⟨Z35,Z3933,Z35,Z35⟩,(R Z988 u91 91),(R Z1868 u108 108),Z2697⟩,⟨⟨Z187,Z4040,Z187,Z187⟩,Z1129,Z2029,(R u121 Z2937 121)⟩,⟨⟨Z521,Z4156,Z521,Z521⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3293⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),Z2488,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3954 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u101 Z1894 101),(R u120 Z2791 120)⟩,⟨⟨Z353,Z4088,Z353,Z353⟩,(R u85 Z1171 85),Z2055,Z3052⟩,⟨(R (R Z587 u44 44) u140 140),(R Z1470 u157 157),Z2358,Z3327⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1753 106),Z2579,Z3747⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3997,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1048 21),(R u101 Z1934 101),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z437 65),Z4107,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u106 Z2161 106),(R u121 Z3143 121)⟩,⟨Z618,(R u32 Z1511 32),Z2414,Z3469⟩,⟨Z903,Z1791,Z2627,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3917 u63 63),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z944 27),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2682⟩,⟨⟨Z174,Z4024,Z174,Z174⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R u120 Z2909 120)⟩,⟨⟨Z488,(R Z4140 u63 63),Z488,Z488⟩,Z1326,(R Z2221 u108 108),(R Z3209 u122 122)⟩,⟨(R u79 Z757 79),(R u79 Z1599 79),(R (R Z2459 u64 64) u176 176),Z3603⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3938,(R u1 Z43 1),(R u1 Z43 1)⟩,Z995,(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z270 u5 5),Z4044,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R u121 Z2941 121)⟩,⟨⟨(R Z534 u15 15),(R Z4160 u63 63),(R Z534 u15 15),(R Z534 u15 15)⟩,Z1434,Z2325,(R u120 Z3301 120)⟩,⟨Z792,(R u101 (R u65 Z1698 65) 101),Z2541,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3959 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1029,(R u101 (R Z1904 u69 69) 101),(R u120 Z2795 120)⟩,⟨⟨Z400,Z4092,Z400,Z400⟩,(R u32 Z1193 32),Z2064,(R (R Z3099 u108 108) u122 122)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1484 85),Z2369,Z3353⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1758 106),(R Z2589 u122 122),Z3757⟩⟩,⟨⟨⟨Z146,Z4001,Z146,Z146⟩,(R u85 Z1060 85),(R u101 Z1939 101),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 (R u27 Z1251 27) 57),(R (R u106 Z2168 106) u122 122),Z3158⟩,⟨(R u79 Z660 79),(R u32 Z1515 32),(R u79 Z2418 79),Z3495⟩,⟨Z920,Z1799,Z2639,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z956 27),Z1848,(R u120 Z2686 120)⟩,⟨⟨Z178,Z4028,Z178,Z178⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨⟨(R u106 Z500 106),Z4145,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1337 u122 122),(R u37 Z2281 37),Z3258⟩,⟨(R u79 Z763 79),(R u32 Z1620 32),Z2477,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3943 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1880 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z292,(R Z4049 u63 63),Z292,Z292⟩,(R u85 Z1156 85),(R u120 Z2047 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u79 Z545 79),(R Z4167 u63 63),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1441 u91 91) u96 96),Z2339,(R Z3313 u96 96)⟩,⟨(R u32 Z796 32),Z1724,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1033,(R u37 Z1908 37),Z2806⟩,⟨⟨Z404,Z4098,Z404,Z404⟩,Z1214,(R u121 (R u106 Z2093 106) 121),(R (R Z3104 u108 108) u122 122)⟩,⟨Z605,Z1496,Z2383,Z3380⟩,⟨Z883,Z1771,Z2594,Z3817⟩⟩,⟨⟨⟨Z155,Z4006,Z155,Z155⟩,(R u85 Z1066 85),Z1958,(R u120 Z2892 120)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,(R Z1282 u91 91),Z2183,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z684,Z1519,Z2425,Z3505⟩,⟨Z924,Z1809,Z2643,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,Z1860,(R u120 Z2690 120)⟩,⟨⟨Z183,(R Z4033 u63 63),Z183,Z183⟩,(R u85 Z1110 85),Z2018,(R u57 Z2928 57)⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,(R u27 Z1352 27),(R u37 Z2291 37),Z3262⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2484 u108 108),Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3949 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,(R u101 Z1889 101),Z2771⟩,⟨⟨(R u79 Z334 79),Z4084,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1167 85),(R u120 Z2051 120),(R u121 Z3036 121)⟩,⟨Z565,Z1447,Z2349,Z3321⟩,⟨(R u79 Z810 79),(R Z1737 u42 42),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u37 Z1913 37),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z414 1),(R Z4102 u63 63),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1224 120),(R u121 Z2106 121),(R Z3129 u63 63)⟩,⟨(R Z614 u108 108),(R u32 Z1504 32),Z2409,Z3417⟩,⟨Z898,Z1782,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u120 Z2899 120)⟩,⟨⟨Z470,Z4131,Z470,Z470⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3193⟩,⟨(R Z692 u142 142),(R (R Z1547 u78 78) u96 96),Z2429,Z3522⟩,⟨Z929,Z1815,(R u120 Z2674 120),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,Z936,Z1831,(R u120 Z2679 120)⟩,⟨⟨Z164,Z4020,Z164,Z164⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u120 Z2906 120)⟩,⟨⟨(R Z482 u42 42),Z4136,(R Z482 u42 42),(R Z482 u42 42)⟩,Z1320,(R Z2218 u108 108),(R Z3205 u122 122)⟩,⟨(R u79 Z754 79),(R u32 (R u27 Z1554 27) 32),Z2450,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3934,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R Z1869 u108 108),Z2700⟩,⟨⟨Z190,Z4041,Z190,Z190⟩,(R u21 Z1130 21),(R Z2034 u56 56),(R u121 Z2938 121)⟩,⟨⟨(R u27 Z522 27),Z4157,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),(R u120 Z3295 120)⟩,⟨(R u32 Z789 32),(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3661⟩⟩,⟨⟨⟨Z87,(R Z3955 u78 78),Z87,Z87⟩,Z1026,(R u101 Z1895 101),(R u120 Z2792 120)⟩,⟨⟨Z369,Z4089,Z369,Z369⟩,Z1182,(R u120 Z2056 120),Z3085⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R u106 Z2361 106),Z3328⟩,⟨(R u21 (R u1 Z842 1) 21),Z1754,Z2583,Z3750⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1049 21),(R u101 Z1936 101),Z2849⟩,⟨⟨(R u65 Z440 65),Z4108,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1242 57),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3144 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1512 32),(R u79 Z2415 79),Z3488⟩,⟨Z904,Z1796,Z2630,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3918 u78 78),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z945 27),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2683⟩,⟨⟨Z175,Z4025,Z175,Z175⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R u120 Z2910 120)⟩,⟨⟨(R u106 Z489 106),Z4141,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1328,Z2222,(R Z3210 u122 122)⟩,⟨(R u79 Z758 79),(R (R Z1601 u91 91) u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3939 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1001,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z285,Z4045,Z285,Z285⟩,(R u21 Z1142 21),Z2044,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z539 79),(R Z4161 u63 63),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1435,Z2329,Z3302⟩,⟨(R u32 Z793 32),(R u101 (R u65 Z1703 65) 101),Z2547,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3960 u63 63) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1030,Z1905,Z2796⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,(R u32 Z1196 32),(R u57 Z2076 57),(R Z3100 u122 122)⟩,⟨Z596,(R u85 Z1487 85),(R u106 Z2372 106),Z3359⟩,⟨(R u85 (R u65 Z868 65) 85),Z1761,(R Z2591 u122 122),Z3810⟩⟩,⟨⟨⟨Z149,Z4002,Z149,Z149⟩,(R u85 Z1061 85),(R u101 Z1940 101),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z449 65),(R Z4113 u63 63),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3166⟩,⟨(R (R Z669 u69 69) u78 78),(R u32 Z1516 32),Z2420,Z3496⟩,⟨Z921,Z1800,Z2640,(R Z3896 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,Z959,Z1851,Z2687⟩,⟨⟨Z180,Z4029,Z180,Z180⟩,(R u85 Z1107 85),Z2009,(R u57 Z2925 57)⟩,⟨⟨(R u106 Z501 106),Z4146,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1338 u122 122),(R u37 Z2284 37),Z3259⟩,⟨(R u79 Z771 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2481,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3944 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1882 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4079,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1157 85),Z2048,(R u121 Z3026 121)⟩,⟨Z547,(R (R Z1442 u91 91) u96 96),Z2343,Z3317⟩,⟨(R u32 Z797 32),Z1725,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3692⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1036,(R u37 Z1909 37),(R (R Z2828 u56 56) u63 63)⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,(R u120 Z1215 120),(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨Z608,Z1500,Z2387,Z3384⟩,⟨Z894,Z1773,Z2610,Z3818⟩⟩,⟨⟨⟨Z156,Z4007,Z156,Z156⟩,(R u85 Z1068 85),(R u37 Z1959 37),(R u120 Z2893 120)⟩,⟨⟨Z460,Z4127,Z460,Z460⟩,Z1288,Z2188,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z687,Z1525,(R u79 Z2426 79),Z3517⟩,⟨Z925,Z1811,Z2644,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z983 u91 91),(R Z1865 u108 108),(R u120 Z2691 120)⟩,⟨⟨Z184,Z4036,Z184,Z184⟩,(R u85 Z1111 85),Z2020,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u27 Z515 27),Z4151,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u27 Z1353 27),(R u101 Z2304 101),Z3263⟩,⟨(R u79 Z775 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2485,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3951 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨(R u79 Z335 79),Z4085,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1168 85),Z2052,(R u121 Z3037 121)⟩,⟨Z566,(R u21 Z1449 21),(R Z2351 u42 42),Z3322⟩,⟨(R u79 Z812 79),(R u106 Z1749 106),Z2568,Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1040,(R u37 Z1915 37),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z415 1),Z4104,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1227 120),(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨(R Z615 u108 108),Z1506,Z2411,Z3418⟩,⟨Z899,Z1785,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨Z160,Z4014,Z160,Z160⟩,Z1076,(R u37 Z1970 37),(R u120 Z2900 120)⟩,⟨⟨Z471,(R Z4132 u63 63),Z471,Z471⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3198⟩,⟨(R Z693 u142 142),(R (R Z1549 u78 78) u96 96),Z2435,Z3524⟩,⟨Z930,Z1817,Z2675,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
