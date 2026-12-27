import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563585773596) (lf 57349) (lf 57349)) (lf 22542605918217) (lf 6912794631) (lf 16712130743)) (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 15101206735) (lf 17249018081)) (node (node (lf 100615582834835) (lf 139653278580836) (lf 100615582834835) (lf 100615582834835)) (lf 1107986125593821334) (lf 123710025195679) (lf 3424565)) (node (lf 123705863954585) (lf 69823216705567) (lf 1007723) (lf 3359091))) (node (node (node (lf 9463472261) (lf 105563719991326) (lf 9463472261) (lf 9463472261)) (lf 483375) (lf 12175328519692063703106) (lf 16980598971)) (node (node (lf 113810124972175) (lf 139650191573046) (lf 113810124972175) (lf 113810124972175)) (lf 97318390276241) (lf 1613973) (lf 3514795)) (node (lf 88520954929289) (lf 35738222026805) (lf 15101321437) (lf 3440961)) (node (lf 417827) (lf 140200686117039) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 9597689991) (lf 1597475) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 15906513101) (lf 1153060609606779068)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 14832853147) (lf 3424537)) (node (lf 981886983952621714) (lf 106115557187765) (lf 125909249589412) (lf 3359055)) (node (lf 125906229502117) (lf 175926223011888) (lf 9372022478413690945710) (lf 13087408144))) (node (node (node (lf 40133852209157) (lf 123156577386536) (lf 40133852209157) (lf 40133852209157)) (lf 4228259887) (lf 14966989007) (lf 9408965512754617893054)) (node (node (lf 10268876947) (lf 1925192) (lf 10268876947) (lf 10268876947)) (lf 103366241173652) (lf 139103322218715) (lf 3309863)) (node (lf 1288063580369010702) (lf 7084401006900703232156) (lf 1108012517094375590) (lf 3440993)) (node (lf 100617059377319) (lf 680003) (lf 811059) (lf 10201096216)))) (node (node (node (node (lf 9518817198302440767492) (lf 123155772080156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 113263053914246) (lf 1144050661371723958)) (node (node (lf 112710479126669) (lf 139650057355316) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622097) (lf 14027432081) (lf 3162371)) (node (node (lf 100615985488019) (lf 138553901154406) (lf 100615985488019) (lf 100615985488019)) (lf 4094124059) (lf 140202699612319) (lf 3408183)) (node (lf 88521223381137) (lf 69823216607263) (lf 2056427) (lf 3408249))) (node (node (node (lf 10000375941) (lf 123155906297886) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318609442) (lf 1925325) (lf 9372081034554964132026)) (node (node (lf 927837191354310790) (lf 123158187999296) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686289) (lf 22951903302) (lf 3211529)) (node (lf 720660063086346376) (lf 68723570860085) (lf 9445746397716005126304) (lf 3547567)) (node (lf 29139809902597) (lf 140200551866527) (lf 69826438291535) (lf 3441023))) (node (node (node (lf 11208351879) (lf 15435874339) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 15906611405) (lf 210015244730478)) (node (node (lf 7748434236364146507923) (lf 876611) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 9224371956933029675162) (lf 3244315)) (node (lf 103914386186381) (lf 139100906021045) (lf 7449927779) (lf 3408215)) (node (lf 1026919682631073957) (lf 141300197744801) (lf 17248936113) (lf 126453501706256))) (node (node (node (lf 40134926082057) (lf 15771959336) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 16040714439) (lf 141304359002305)) (node (node (lf 86321931657349) (lf 125359358771296) (lf 86321931657349) (lf 86321931657349)) (lf 1499191) (lf 15101305037) (lf 3195179)) (node (lf 122606352326807) (lf 1564735) (lf 6913040457) (lf 3391845)) (node (lf 127005875314855) (lf 1859779) (lf 2023651) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 15771861020) (lf 1204359) (lf 1204359)) (lf 92919873962120) (lf 44535120453641) (lf 2056315)) (node (node (lf 918828892453707908) (lf 12214403126) (lf 918828892453707908) (lf 918828892453707908)) (lf 11215841098488869093392) (lf 745555) (lf 3227907)) (node (node (lf 819742003734659206) (lf 16912449643) (lf 819742003734659206) (lf 819742003734659206)) (lf 12685107355) (lf 1144037465621479582) (lf 3522871)) (node (lf 123705863938193) (lf 96114251522628260181950494) (lf 68726792233005) (lf 3539321))) (node (node (node (lf 13221798021) (lf 136350046027806) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 1794243) (lf 1711436586065559612)) (node (node (lf 10035389090457605734408) (lf 15772155968) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12953460881) (lf 2039961) (lf 3522833)) (node (lf 102815008792731) (lf 35738221912093) (lf 1876069) (lf 3408201)) (node (lf 88255274378863047984037892) (lf 140200551768223) (lf 16040911055) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 5436465223) (lf 1720444884832075838)) (node (node (lf 29139004465171) (lf 16912449603) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136125476) (lf 68725718605853) (lf 3522847)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 56631493189671) (lf 3440987)) (node (lf 1368103) (lf 869299194305052832) (lf 130857723101360) (lf 139647641436176))) (node (node (node (lf 92919001325703) (lf 100067638165556) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 16040714383) (lf 17249067201)) (node (node (lf 10268876933) (lf 136354475212896) (lf 10268876933) (lf 10268876933)) (lf 170428463505446) (lf 123709890863261) (lf 3326251)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 6912811049) (lf 3244397)) (node (lf 127005338427527) (lf 15369543813) (lf 2056403) (lf 136349643374616)))) (node (node (node (node (lf 1089541) (lf 10603487262) (lf 1089541) (lf 1089541)) (lf 368675) (lf 12101424440460528091144) (lf 8523833435)) (node (node (lf 9961593105864873598982) (lf 12214689846) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783057) (lf 14698569875) (lf 3326211)) (node (node (lf 18790686740) (lf 138555109113976) (lf 18790686740) (lf 18790686740)) (lf 12550824091) (lf 193520556802128) (lf 3277119)) (node (lf 123708011454609) (lf 106115691372719) (lf 15906676909) (lf 3391869))) (node (node (node (lf 2617319431) (lf 12080021539) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 7315529805) (lf 141304224653533)) (node (node (lf 7674638256168252850312) (lf 589891) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 8255152219) (lf 3293461)) (node (lf 102815008776339) (lf 68723570810925) (lf 125909316706469) (lf 3244363)) (node (lf 99517145063557) (lf 1441187619047702576) (lf 16040714415) (lf 98965710602256))) (node (node (node (lf 22541666164743) (lf 105564391079976) (lf 22541666164743) (lf 22541666164743)) (lf 15906218125) (lf 5302181903) (lf 9445881521099734106302)) (node (node (lf 29139004465157) (lf 15033172040) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 68725718491165) (lf 3309861)) (node (lf 157232243359758) (lf 103915996946589) (lf 131407143297191) (lf 3342685)) (node (lf 56628540203047) (lf 1153027620231053472) (lf 1007715) (lf 92369177608216))) (node (node (node (lf 92919001391241) (lf 12080185396) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 53331750395977) (lf 141304224751809)) (node (node (lf 12147990677) (lf 15301697636) (lf 12147990677) (lf 12147990677)) (lf 135801968320663) (lf 16980353181) (lf 3309873)) (node (lf 106113677910173) (lf 69823350956079) (lf 8120770601) (lf 3285391)) (node (lf 1035923583082487942) (lf 6912811079) (lf 1728691) (lf 10469269532))))) (node (node (node (node (node (lf 286725) (lf 10469531676) (lf 286725) (lf 286725)) (lf 10920688686960707141640) (lf 98531217785703672605851654) (lf 17114783975)) (node (node (lf 95117487743109) (lf 15772057652) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 123709085573265) (lf 17249018049)) (node (node (lf 87421443301511) (lf 15435915366) (lf 87421443301511) (lf 87421443301511)) (lf 1107989974220062870) (lf 140202833862863) (lf 3506485)) (node (lf 106113677910161) (lf 34638307647519) (lf 1941739) (lf 3391859))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (lf 876591) (lf 1695949) (lf 17114816731)) (node (node (lf 96217938911367) (lf 12885450816) (lf 96217938911367) (lf 96217938911367)) (lf 11879686313) (lf 120960373522580) (lf 3547567)) (node (lf 10805780631) (lf 35738222026781) (lf 15101321425) (lf 3473729)) (node (lf 811043) (lf 140200686117023) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 10134560903) (lf 589859) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 14832738501) (lf 1139548160517701820)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 14967070875) (lf 3473689)) (node (lf 1286173) (lf 106115557187741) (lf 1062975421309026468) (lf 3178833)) (node (lf 125905692565637) (lf 106115691421873) (lf 17248936173) (lf 9664266256))) (node (node (node (lf 22541666230281) (lf 125355600674856) (lf 22541666230281) (lf 22541666230281)) (lf 3288719375) (lf 16040730831) (lf 141304359002361)) (node (node (lf 99516339626131) (lf 16643981384) (lf 99516339626131) (lf 99516339626131)) (lf 99517749035156) (lf 123709890977949) (lf 3326247)) (node (lf 88521357615255) (lf 9298023808194401697964) (lf 1108016365720617126) (lf 3490145)) (node (lf 96218610196615) (lf 1614019) (lf 679987) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 1035941177349128326) (lf 2039929)) (node (node (lf 112710479093893) (lf 105565330604086) (lf 112710479093893) (lf 112710479093893)) (lf 35737416605737) (lf 15101206673) (lf 3187075)) (node (node (lf 100615985488007) (lf 139653412798566) (lf 100615985488007) (lf 100615985488007)) (lf 94905178124558541550665754) (lf 140202699514015) (lf 3424567)) (node (lf 106113677893785) (lf 96111964126363120197550110) (lf 1941613) (lf 3424633))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 1695939) (lf 2072701)) (node (node (lf 44531361898505) (lf 125357211287616) (lf 44531361898505) (lf 44531361898505)) (lf 106114751733905) (lf 2801734) (lf 3211535)) (node (lf 1269787) (lf 35738221977645) (lf 1859683) (lf 3227975)) (node (lf 55528894308389) (lf 105015642808479) (lf 69826438291503) (lf 3506559))) (node (node (node (lf 13355835527) (lf 876579) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 14832738445) (lf 1720444884832075838)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 1810525) (lf 3277083)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 7449927751) (lf 3424599)) (node (lf 1026915284316102788) (lf 106115557105825) (lf 15906513073) (lf 15771762704))) (node (node (node (lf 79791760605864921497911300) (lf 136350717116456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243471) (lf 13893165199) (lf 17249067257)) (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036711974) (lf 16980386013) (lf 3244331)) (node (lf 122606218076311) (lf 35738356244535) (lf 6913040425) (lf 3408231)) (node (lf 127004935774343) (lf 1613893) (lf 2023635) (lf 126454038577176)))) (node (node (node (node (lf 1597575) (lf 136349911810076) (lf 1597575) (lf 1597575)) (lf 96768366002312) (lf 4899528713) (lf 8523849851)) (node (node (lf 25840603766799) (lf 123157516910646) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783081) (lf 679955) (lf 3252619)) (node (node (lf 1253401) (lf 16913358972) (lf 1253401) (lf 1253401)) (lf 16845873339) (lf 1144037465621381278) (lf 3391803)) (node (lf 123708011454621) (lf 106115691405495) (lf 13429720636300764741676) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 138549069316126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 1053962173398220994) (lf 14020088513050138345532)) (node (node (lf 6493974569610265067656) (lf 136352327729216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 16644833432) (lf 3178773)) (node (lf 120407194837147) (lf 68723839311917) (lf 7315693637) (lf 3457353)) (node (lf 99517413531813) (lf 9371810785588751483038) (lf 16040911023) (lf 86871082516496))) (node (node (node (lf 7305658333200028598407) (lf 17046683683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 7449747535) (lf 141304358985919)) (node (node (lf 15944596496389) (lf 16913031292) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125460) (lf 68725987057741) (lf 3178789)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 61029808136231) (lf 3178845)) (node (lf 30239724216359) (lf 1153027620231151792) (lf 1153052362329948336) (lf 85772107743256))) (node (node (node (lf 84122371432581) (lf 105565196386356) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 1712209) (lf 141304358772929)) (node (node (lf 12147957909) (lf 138553498501216) (lf 12147957909) (lf 12147957909)) (lf 1396149973036711974) (lf 139103322218653) (lf 3178801)) (node (lf 8191210140627843072142) (lf 35738356211743) (lf 8121000009) (lf 3309933)) (node (lf 127005875298439) (lf 1026932878448541828) (lf 2056371) (lf 138548666662936)))) (node (node (node (node (lf 1409359877) (lf 92369580261406) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 647245) (lf 8523833403)) (node (node (lf 87420906365063) (lf 15772074038) (lf 87420906365063) (lf 87420906365063)) (lf 12953460911) (lf 1728709) (lf 3350935)) (node (node (lf 153933305774088) (lf 139654620758136) (lf 153933305774088) (lf 153933305774088)) (lf 16845856923) (lf 23623114844) (lf 3350935)) (node (lf 8264866511433774596240) (lf 106115691372703) (lf 16980484301) (lf 3416479))) (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 7315628109) (lf 139104127525053)) (node (node (lf 7674638256168252833928) (lf 1597512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 12765696388745191374874) (lf 3326229)) (node (lf 120407194820755) (lf 68723570810909) (lf 130307497435301) (lf 3260747)) (node (lf 125906229469349) (lf 175926223028284) (lf 140203773452495) (lf 100065222246416))) (node (node (node (lf 40133852209159) (lf 11274838056) (lf 40133852209159) (lf 40133852209159)) (lf 8707709976289488437388) (lf 7449731087) (lf 9445881521099733975230)) (node (node (lf 10182728842672787832836) (lf 15301640264) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103915996995749) (lf 12839366271999406604316) (lf 3326245)) (node (lf 157234323775514) (lf 139100905971885) (lf 1108016365720846534) (lf 3318163)) (node (lf 56628540137479) (lf 1153027620096835744) (lf 1007699) (lf 98966247473176))) (node (node (node (lf 684626317392527492) (lf 123157382692916) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452263) (lf 53331750395921) (lf 17249050849)) (node (node (lf 12147925125) (lf 15772450916) (lf 12147925125) (lf 12147925125)) (lf 855784546461073558) (lf 139103053652125) (lf 3326257)) (node (lf 123705863954589) (lf 69823350956063) (lf 893035) (lf 3309935)) (node (lf 1035927981531652230) (lf 4899528711) (lf 1126035161941164210) (lf 92369446043676))))) (node (node (node (node (node (lf 155655) (lf 13087506460) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 127007486173319) (lf 17114783927)) (node (node (lf 112709673787525) (lf 136351522422836) (lf 112709673787525) (lf 112709673787525)) (lf 1450033) (lf 14027448465) (lf 17248821441)) (node (node (lf 100615985504407) (lf 15772467302) (lf 100615985504407) (lf 100615985504407)) (lf 9076653868811560468630) (lf 123710025097375) (lf 3522869)) (node (lf 123705863954577) (lf 69823216672815) (lf 1958123) (lf 3252619))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (lf 483363) (lf 1679555) (lf 17114816699)) (node (node (lf 113811198828687) (lf 13087801408) (lf 113811198828687) (lf 113811198828687)) (lf 106114751766673) (lf 22951903302) (lf 3383707)) (node (lf 10268893321) (lf 68723839311931) (lf 15101321377) (lf 3506497)) (node (lf 1351717) (lf 105015911309471) (lf 9298226494919463764140) (lf 3383707))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 15906480325) (lf 1153060608667254972)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 14698569883) (lf 3490073)) (node (lf 51129237069845) (lf 139101174472891) (lf 129757741613220) (lf 3293521)) (node (lf 125906229436549) (lf 106115691421857) (lf 16040960209) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 126455112319016) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 14027448463) (lf 17249067261)) (node (node (lf 10537312403) (lf 16912449608) (lf 10537312403) (lf 10537312403)) (lf 846776247694688404) (lf 16980353243) (lf 3522857)) (node (lf 105014166282395) (lf 9298023808194401632412) (lf 9076870067985174806694) (lf 3514795)) (node (lf 127005338443943) (lf 1630403) (lf 1666398938913718322) (lf 10201137176)))) (node (node (node (node (lf 1204357) (lf 126454307012636) (lf 1204357) (lf 1204357)) (lf 96768366002340) (lf 126457193447558) (lf 3080313)) (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 1008921229322190992) (lf 3195139)) (node (node (lf 711652314142883974) (lf 16643981419) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819341499) (lf 1144037465621479630) (lf 3473719)) (node (lf 123705863938201) (lf 96114251527134608856891438) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 1794255) (lf 1711436586065690716)) (node (node (lf 44533509398537) (lf 126456722931776) (lf 44533509398537) (lf 44533509398537)) (lf 12953460905) (lf 2040033) (lf 3326223)) (node (lf 10404369013426366930962) (lf 35738221977629) (lf 15504023779) (lf 3260743)) (node (lf 55528894341157) (lf 140200551833775) (lf 13503516619794991923246) (lf 3539327))) (node (node (node (lf 11208417415) (lf 1925155) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 8707854109071898083468) (lf 210015244730430)) (node (node (lf 15944596496403) (lf 16643981379) (lf 15944596496403) (lf 15944596496403)) (lf 837769598330101906) (lf 68725987057755) (lf 3359007)) (node (lf 8117288054694580748428) (lf 106115557138605) (lf 6912794663) (lf 3490135)) (node (lf 1026919682362613892) (lf 141300197728433) (lf 140753462198480) (lf 136349106503696))) (node (node (node (lf 84122371432583) (lf 138549740404776) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 16040845519) (lf 141304358969537)) (node (node (lf 10537345173) (lf 15033262176) (lf 10537345173) (lf 10537345173)) (lf 170428463505458) (lf 15101304989) (lf 3260715)) (node (lf 122606218076303) (lf 35738356244511) (lf 8121016393) (lf 3457383)) (node (lf 100617059360903) (lf 15369609413) (lf 2023603) (lf 10201423896)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 96768365985928) (lf 5436416069) (lf 8389615707)) (node (node (lf 43432789811215) (lf 125356540198966) (lf 43432789811215) (lf 43432789811215)) (lf 97318524493969) (lf 1794259) (lf 3260675)) (node (node (lf 153933305774088) (lf 17046683755) (lf 153933305774088) (lf 153933305774088)) (lf 12819325083) (lf 1843297) (lf 3244349)) (node (lf 106113677861009) (lf 106115691405471) (lf 16980484325) (lf 3219847))) (node (node (node (lf 1105927) (lf 139648580960286) (lf 1105927) (lf 1105927)) (lf 1925307) (lf 1679437) (lf 1711436585126035516)) (node (node (lf 7674566190327676371080) (lf 138551351017536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 1794139) (lf 3227925)) (node (lf 102814874558611) (lf 68723839311901) (lf 7315693605) (lf 3162443)) (node (lf 95119098552453) (lf 9371806279240076607646) (lf 17114718415) (lf 9663963152))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 5436465167) (lf 141304358756543)) (node (node (lf 29139004497941) (lf 17046683715) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 53332555702301) (lf 3195173)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 13208364209366475784230) (lf 3277149)) (node (lf 30239321546759) (lf 1153027620231151776) (lf 140753461969072) (lf 86871619387416))) (node (node (node (lf 92918464454789) (lf 12080144436) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 53331750412361) (lf 17249050873)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 105015642841239) (lf 16980353229) (lf 3211569)) (node (lf 88521357631641) (lf 69823350956087) (lf 8120999977) (lf 3211631)) (node (lf 819750800968704134) (lf 1630279) (lf 1859795) (lf 139648178307096)))) (node (node (node (node (lf 2483101701) (lf 98966650126366) (lf 2483101701) (lf 2483101701)) (lf 876589) (lf 647235) (lf 17114833147)) (node (node (lf 96216999387271) (lf 136351656640566) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 1810629) (lf 3416479)) (node (node (lf 18790686728) (lf 139654889193596) (lf 18790686728) (lf 18790686728)) (lf 9224227824150620029082) (lf 23623114832) (lf 3375425)) (node (lf 303139) (lf 140200686117047) (lf 16980484269) (lf 3441021))) (node (node (node (lf 4764852231) (lf 12885426211) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 14027432133) (lf 1153060609606910172)) (node (node (lf 1812111379) (lf 15033172035) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 14967087323) (lf 3375385)) (node (lf 120409073901723) (lf 68723570745373) (lf 129757741859012) (lf 3293515)) (node (lf 125905424130181) (lf 1441187619047702576) (lf 140203773452463) (lf 105562780467216))) (node (node (node (lf 13745036271621) (lf 13087604776) (lf 13745036271621) (lf 13745036271621)) (lf 1433647) (lf 12322920481182758518798) (lf 9445881521099197104318)) (node (node (lf 10182836931262867980292) (lf 15435874376) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996881045) (lf 12839492372788972978204) (lf 3211559)) (node (lf 1288063580369010702) (lf 139100905971869) (lf 1108016365720846502) (lf 3375457)) (node (lf 88859811084653856798556166) (lf 1597507) (lf 1007667) (lf 100065759117336))) (node (node (node (lf 756688309476966532) (lf 125356405981236) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819226767) (lf 53331750363153) (lf 17249050817)) (node (node (lf 6641530511650192507012) (lf 136354743648356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1107989974220161190) (lf 9298167940976811278492) (lf 3375413)) (node (lf 88521357598865) (lf 34638576148511) (lf 909419) (lf 3342703)) (node (lf 1384489) (lf 6912860231) (lf 17114800375) (lf 98966515908636))))) (node (node (node (node (node (lf 286739) (lf 10469572636) (lf 286739) (lf 286739)) (lf 92919941079177) (lf 126457663250626) (lf 16577781943)) (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 15101206733) (lf 9482770506747171569856)) (node (node (lf 100615582834823) (lf 136354877866086) (lf 100615582834823) (lf 100615582834823)) (lf 4228358203) (lf 140202833862815) (lf 3359031)) (node (lf 123708011454623) (lf 69823216672799) (lf 1925347) (lf 3375481))) (node (node (node (lf 13221568645) (lf 10603790366) (lf 13221568645) (lf 13221568645)) (lf 876603) (lf 1794253) (lf 16846119099)) (node (node (lf 927837190414786694) (lf 12885491776) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460909) (lf 2801746) (lf 3178761)) (node (lf 10805780617) (lf 33539064504349) (lf 17248821469) (lf 3522881)) (node (lf 29140078370853) (lf 140200551866551) (lf 1957999) (lf 3408255))) (node (node (node (lf 13355786375) (lf 15301640227) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 13758931085) (lf 2089087)) (node (node (lf 12013756563) (lf 15436636262) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 16846119067) (lf 3522841)) (node (lf 51131384569877) (lf 103916399665309) (lf 1892455) (lf 3359063)) (node (lf 810742502202318980) (lf 141300197744829) (lf 16040960177) (lf 125353990062096))) (node (node (node (lf 40134926016521) (lf 11275165736) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 14966972615) (lf 141304359002337)) (node (node (lf 12147925139) (lf 17046683720) (lf 12147925139) (lf 12147925139)) (lf 103366241058964) (lf 14832853149) (lf 3162411)) (node (lf 122606352326811) (lf 9298010295745849426076) (lf 8121016421) (lf 3539297)) (node (lf 100616656707719) (lf 1728707) (lf 2056439) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 10469859356) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 5436416071) (lf 17181909238)) (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416572945) (lf 1728595) (lf 3219847)) (node (node (lf 819738705199775878) (lf 16644923512) (lf 819738705199775878) (lf 819738705199775878)) (lf 12685107379) (lf 1008928926708908190) (lf 3506487)) (node (lf 106113677893777) (lf 96114251527134608856825886) (lf 68726792429613) (lf 3506553))) (node (node (node (lf 11074183301) (lf 10604077086) (lf 11074183301) (lf 11074183301)) (lf 1925293) (lf 1925327) (lf 1711436586065690684)) (node (node (lf 10035244958226898321416) (lf 12885778496) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 11879653521) (lf 1843353) (lf 3457297)) (node (lf 87421711769747) (lf 68723839311925) (lf 1053968771944571074) (lf 3342663)) (node (lf 55528894275589) (lf 140200551833759) (lf 17114718439) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 1695823) (lf 210015244632126)) (node (node (lf 29138736029715) (lf 16644595832) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 53332555816989) (lf 3490079)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 61029808365607) (lf 3539287)) (node (lf 1026919682631049348) (lf 141300197728417) (lf 140753462198448) (lf 138548129792016))) (node (node (node (lf 92918464454791) (lf 139649252048936) (lf 92918464454791) (lf 92918464454791)) (lf 7449468943) (lf 14966972559) (lf 17249067233)) (node (node (lf 99516071190661) (lf 15772418144) (lf 99516071190661) (lf 99516071190661)) (lf 170427993702438) (lf 139103322218701) (lf 3309867)) (node (lf 7010483411371519295630) (lf 69823350956091) (lf 8121016361) (lf 3178861)) (node (lf 127005875364007) (lf 13758931077) (lf 2056419) (lf 15771828248)))) (node (node (node (node (lf 106662426886276) (lf 139648446742556) (lf 106662426886276) (lf 106662426886276)) (lf 385069) (lf 5436416009) (lf 8389615675)) (node (node (lf 9961593105863934074886) (lf 126456051843126) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702697) (lf 1728659) (lf 3293443)) (node (node (lf 153933305774088) (lf 17047576702) (lf 153933305774088) (lf 153933305774088)) (lf 16845889723) (lf 193520556802128) (lf 3211583)) (node (lf 123708011454617) (lf 140200686117051) (lf 15906676941) (lf 3375485))) (node (node (node (lf 1006706695) (lf 11274616867) (lf 1006706695) (lf 1006706695)) (lf 128655344124076) (lf 6241787981) (lf 139105067180221)) (node (node (lf 7674638256168252850316) (lf 139650862661696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 6241869907) (lf 3277077)) (node (lf 120407060603027) (lf 33538661785629) (lf 13134568224772871192612) (lf 3195211)) (node (lf 125905692598437) (lf 1581121) (lf 17114718383) (lf 92368640737296))) (node (node (node (lf 13745036271623) (lf 100066832859176) (lf 13745036271623) (lf 13745036271623)) (lf 15906349229) (lf 7449731143) (lf 9445881521099734106334)) (node (node (lf 29138736029701) (lf 17047249022) (lf 29138736029701) (lf 29138736029701)) (lf 11363464594523139899412) (lf 68725987057693) (lf 3227941)) (node (lf 1302559) (lf 139101174472861) (lf 127008828350631) (lf 3293533)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 140753327751344) (lf 10200834072))) (node (node (node (lf 92919001325701) (lf 13087703092) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 53331750412305) (lf 141304224751841)) (node (node (lf 10537312389) (lf 126459138850916) (lf 10537312389) (lf 10537312389)) (lf 105015642742935) (lf 14832738461) (lf 3244337)) (node (lf 88521357631633) (lf 35738356146207) (lf 6778593321) (lf 3244399)) (node (lf 1035927981531660455) (lf 5302198343) (lf 1859763) (lf 86871887822876)))) (node (node (node (node (lf 2483200005) (lf 100066161770526) (lf 2483200005) (lf 2483200005)) (lf 385059) (lf 745551) (lf 16980599003)) (node (node (lf 96217938927759) (lf 138550679928886) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766697) (lf 1810581) (lf 3449251)) (node (lf 153933305774088) (lf 1548349) (lf 193520556802128) (lf 3408193)) (node (lf 319523) (lf 106115691307167) (lf 15906480301) (lf 3506557))) (node (node (node (lf 4765048839) (lf 548899) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 14832771277) (lf 1153060609606910140)) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 16846135515) (lf 3408153)) (node (lf 981886983952629915) (lf 95509714830349899919622172) (lf 129757741858980) (lf 3342667)) (node (lf 99517413499013) (lf 175926223028272) (lf 140203773255855) (lf 9664225296))) (node (node (node (lf 22541666164741) (lf 11274879016) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 14027448519) (lf 9445881518900173848766)) (node (node (lf 99516071190675) (lf 876616) (lf 99516071190675) (lf 99516071190675)) (lf 103366241173668) (lf 15101305051) (lf 3227943)) (node (lf 157234323775502) (lf 139100905906333) (lf 1071983720075411622) (lf 3408225)) (node (lf 88859811120685952352403462) (lf 581699) (lf 811091) (lf 105563317338136))) (node (node (node (lf 1155085) (lf 126455917625396) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 12396576851988690042896) (lf 141304224555201)) (node (node (lf 87421443301523) (lf 138553766936676) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220161174) (lf 140202833862875) (lf 3391797)) (node (lf 106113677910169) (lf 69823216705591) (lf 876643) (lf 3482023)) (node (lf 26940786663461) (lf 5302181895) (lf 16712130791) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x129248fc3730775 0xff4252492187f2 0xbec2f683029247 0x1b043c6876085f7) (w 0xb9a492c51b0607 0x249e07a81bf06b2 0xb9a494c2c105fd 0x193207ac0f50372)) (q (w 0x24b61c3892b8c26 0x24be12782510295 0xe5e1cb83a1046d 0x1da2498c5db0c99) (w 0x1d1c25547698f36 0x1af449ac6a51267 0x23a49cc11d126f 0xd3c170493b888e))) (q (q (w 0x24fe3d28746927b 0x1af44a0c7a50e0d 0xadc08c82ed1287 0x251e3cd8798928b) (w 0x146c31689498ebe 0x25362c684d31297 0x8a41c281d305d5 0x1a4c36986eb0362)) (q (w 0x2434486910d16 0x17b42fb855c8da7 0x5541888140929f 0x24fc35e4951829a) (w 0x19342ee82ec92a7 0x1a843d4870f12ab 0x255e3a5874d0d3e 0x256628285010865)))) (q (q (q (w 0xbb24adc5e3094d 0x187431e495d856e 0x25863d287a292bf 0x18c432689638f2e) (w 0x35416949658c26 0x25a62f1832d12cf 0x8da4b5c5e70c79 0x238a1cac395073e)) (q (w 0x25be3f2896d8962 0x18343d187a50f0d 0x1874334864092e3 0x20c40c388b292e7) (w 0x1e6c38f497591e2 0x19b433188b492ef 0x247433c88b692f3 0x16544af497992f2))) (q (q (w 0x22d445b897b9156 0x25fe3ca873692fb 0x26060cb817f1051 0x19024c1c4af10c1) (w 0x1e943ae49858c3a 0x14744c4c7a3130f 0x1a943c085e49317 0x26361d882368f03)) (q (w 0x1c024c7c4af11b1 0x19a445947018f1a 0x25e64bc89191236 0xbfa4c8c9410df9) (w 0x1d1a4c9c605075e 0x26562528987930e 0x1c944cbc7650ec5 0xef44cdc51d1333))))) (q (q (q (q (w 0x267e4bb86fe933b 0x12944d0c5db0c91 0x269635087aa9347 0x18fa4d3c79b0ebd) (w 0x23ec11b49a98c3a 0x19324d5c1b30376 0x1e9438e49ad86ea 0x26c63338984935f)) (q (w 0x1fda4d9c56711d1 0x250438e49b58316 0x26e60ba816e936f 0x1ff24ddc1b3046d) (w 0x17b417049bd81e6 0x270614f8236937f 0xb524e1c2ad07b5 0x3cc42a49c5856e))) (q (q (w 0x27260798878938f 0xefa4e5c5950c89 0x3cc44449cd936e 0x1834350878e939f) (w 0x1d6c39e47638ec6 0x274611484210dde 0x274e07382c505c1 0x268a4eac0e7002d)) (q (w 0xf4a22cc45908b6 0x6cc173445b855a 0x275e1a886409347 0x27660bf83a307b1) (w 0x1bc6114869b0de1 0x276e37f879b0f11 0x277e4e289dd8c1a 0x12924f0c60505fd)))) (q (q (q (w 0x79c17d49e39262 0x19024f3c39b13cb 0x188411b49e986ba 0x26f607689bc93d7) (w 0x8da4f6c1751035 0x1e6c37f49ef848e 0x233e467801693e3 0x13ee27d859b0c89)) (q (w 0x158a4f9c7650e05 0xb824fac1e90c0e 0x78417d49f786ba 0x27ee1d3823693f3) (w 0x183a4fec9af0f45 0x8524ffc5fd0cc6 0x5d44144a01855a 0x1e343c54a03831a))) (q (q (w 0x1932503c721140b 0x16542e64a098c32 0x283630f84c89417 0x26c2377c6ef0451) (w 0x7ac1094a0f89d6 0x126409b84c89423 0x284e15683d88933 0x1e8c50ac931094d)) (q (w 0x1d7450bc6a50e8e 0x209641280169433 0x27da50dc2530b9d 0x40400b49f78582) (w 0xab41094a1d820e 0x235c50e88a0943f 0x28864db83ba943b 0x288e352870705dd)))))) (q (q (q (q (q (w 0x1e72380c7010f39 0x1c043184a258f1a 0x275607d89d4944f 0x18ba514c4d70c61) (w 0x16942e84a2b92c6 0x28be1ba82ea945b 0xf42518c71d0775 0xbaa519c27704e2)) (q (w 0x1e6251ac3751442 0x28de1dd897792ee 0x119c51cc4c30a19 0xb4a51dc17302de) (w 0x25fc3ba4a3d8bc6 0xde44bfc5ad0842 0x1ea43a689e2947f 0x1c2c387869f0d42))) (q (q (w 0x1d2a520c37505d6 0x29163d48a438f1a 0x178c4d68a47894a 0xefa520ca410bba) (w 0x187432b4a4986f6 0x1ea43c6870a9497 0x293632682eb0e17 0x1a42527c0670f5d)) (q (w 0x294600486eb0f0a 0x294e1a4835b046d 0x108452ac4cd0a35 0x16b43ba868f0e6e) (w 0x1ea4495864906f2 0x184c3f087ed0ec2 0x19241bc85ac8d1f 0x145a52bc6131256)))) (q (q (q (w 0x1d843478a5989a6 0x1a7c3a584aa8ec3 0x1fcc1fa876114b7 0x11e452d868e8ec3) (w 0x113c3f283f50ec2 0x1fcc02883e50812 0x151c34186750fbe 0x18c2347c5ff0c1e)) (q (w 0x297628f87619292 0xb424ddc9bb05c5 0xb041714a5f856e 0x1a3c33587f494c3) (w 0x852347c5ff0c1e 0xb0c11b4a6380ea 0x16862d0853e94cb 0x8da533c2b705d5))) (q (q (w 0x1932534c34b06be 0xdec28e8a6b9312 0x1a6634d869894db 0x8da34dc2c50191) (w 0xb8c17083a5049e 0x5a537c2c11252 0xb1c2fd4a7181c6 0x1eac4cb851694e7)) (q (w 0x1d943a64a75925a 0x8da53cc70f14ef 0x184c3184a7b858e 0x269e4d386fe94fb) (w 0xf524a4c9490a3d 0x26641dd4a7f8726 0x265428d4a818a36 0x2a1618f83d69507))))) (q (q (q (q (w 0xeea51bca370c61 0x2a1e169899f933e 0x173c22f859f0865 0x146a2cfc3e50baa) (w 0x9342e647618ec2 0x261c28d4a898baa 0x2a360bb80b89517 0x1692547ca790955)) (q (w 0x8da548c5cd1512 0x25dc3174a938c4a 0x2a5e19783c1152b 0x12ac54cca7905dd) (w 0x117c2ea4a9b856e 0x2a7e14283c0953b 0x2154550c0691271 0x1b1e35186c69547))) (q (q (w 0xe52552c58b0b9d 0x5e41ed83d906a6 0x2aa62ff860e954f 0x1a4634986910011) (w 0x1a4e13b827107a5 0x47a555c48d0b99 0x11042d24925924a 0x1752556c5cf0baa)) (q (w 0x4c40b84aaf88e6 0x2ace031811c9563 0x174255ac6f10ef9 0x2ae62398ab78b16) (w 0xbfa55dc4730ba1 0xb7a55ec1ef14f6 0x1a8c3724abf8582 0x1c4635187108dcb)))) (q (q (q (w 0x3d4560c2c5002d 0x79411b4ac385c2 0x2b1e3418858958b 0x1c12564c13102a1) (w 0x294411446a38d46 0x294616585fa8e0b 0x1082375c6eb0451 0xd0411b47398e72)) (q (w 0xd641a382369597 0x2b02561cac3159b 0x2b0617382e10372 0x16242f983131375) (w 0x2b3e23e87d09377 0x2b4633586751239 0x1424569c1330991 0x1e6c35f4ad58c46))) (q (q (w 0x5dc05d4ad78dfe 0x2b6e012807c95b3 0x183a56ec24f05c1 0x1dfc3994adf8cf2) (w 0x31e06382cc8e67 0x552166c5dd1359 0x1943db4ae18102 0x168c29f4ae380d2)) (q (w 0x2b9e2ee864c95cb 0x22574c9430239 0xbc2344c68b0d12 0xbc538468b870e) (w 0xb045668abf05c2 0xadc54c84a894e3 0x2a4e2c48a9295d7 0x7d2538c1ef14e1))))))) (q (q (q (q (q (q (w 0x60c1e84ac39586 0x2bbe099843295db 0x1c84360c78d0d81 0x2bc61b982f08f1b) (w 0x1022579c61d0cb1 0xdbc55a4af587ca 0x1924326826d0b5a 0x2bde56b82d4956b)) (q (w 0x1d1a57cc061023d 0x2bee1e089af935e 0x106257ec2b705dd 0x21ca57fc4a307d6) (w 0x2aa2580c88b1536 0x9c00b4b038cea 0x8542fc82c50946 0x2b040d9824905c6))) (q (q (w 0x125c00b4b0593aa 0x275417185fb0372 0x2b0c27e8b0514ca 0x1024211842d085e) (w 0x7a40f28ac11376 0x1444ea85570bfe 0x123c54149bb87ca 0x135c11b83130bf6)) (q (w 0x298417087fb049e 0xf940fa82c114e2 0x155c02885ff07ea 0x26b45634a6590d2) (w 0x184c3a5869f0f52 0x1984247886f094a 0x1eda538c3f50bf6 0x2bc4032881b151a)))) (q (q (q (w 0x1a8435e870f023a 0x12ac3a3874d0d4a 0x18a4336836510b2 0xfd41718adb14e2) (w 0x21a443683e513aa 0x5ca350c85710be 0x26b440d8859079e 0x1d2c34f87a9125a)) (q (w 0x43c43786130956 0x1a842f982c50cc2 0x11ac216886d07ea 0xf94204846708be) (w 0x1d7428d410f90ae 0x12ac2658a8a8d3f 0x5c01884a30d43 0xb8417385f9058a))) (q (q (w 0x9dc13881ef021e 0xfd4532822b0462 0x155c2ac81d10bfe 0xf9402889d50d1e) (w 0x14544dd886d1552 0x178c177410f9606 0xfc42a0474b8952 0xb1400b8a2d14cb)) (q (w 0x117c21189d505c6 0x28b2538c3e50812 0x125c516c017038a 0x102422f84230bf6) (w 0x9c453882db07ca 0x155c581822b0466 0x29c62ff80510ab2 0x1d2a545c5e30951))))) (q (q (q (q (w 0x18a2383c7070e8e 0x17fc3078a710cd6 0x102421682311606 0x1d1e028823307ca) (w 0xb8417382c51459 0x8ac58189d50ab2 0x117c211874704e2 0x14411983e50812)) (q (w 0x28b63c6811c8e8f 0x1a408e4a718782 0x2a341e088a6951b 0x24cc35286bd0e3a) (w 0x7142d285d1050a 0xc4c2fd8497002e 0x10bc22f82370682 0x93c18f84090846))) (q (q (w 0x7d41608a6105c2 0x27544dd810f0e8e 0x14542ff83f507ca 0x1a3c2ab855900a2) (w 0x135c34f410f9606 0x1d1e06b811e8813 0x147431782851571 0x1c743ae87970782)) (q (w 0x26ee54d889e9267 0x53a55cc05115e9 0x24d44994ac1825e 0x184c3418b01065e) (w 0x15640e883f51376 0x2da4ddc10f1606 0x17743184ac3810e 0x1a7437f879905a6)))) (q (q (q (w 0x26ec33588a08d3b 0x18bc1428ab6958f 0x1a9438e87970782 0x117c57585db0e0e) (w 0x15640e883f51572 0xb4a352c32f158e 0x2b42383c6c513e6 0x22da352c9bb0d4a)) (q (w 0x1a0c4dd86a50cd6 0x12ac4c3851c8d4b 0x27ce15480b69377 0x1a3c1fa8aa1114d) (w 0x2b1e35281e910b2 0x2b1a4cac9950a39 0x1a0c45a4ac78d06 0xfd455088e49603))) (q (q (w 0x1a940f4886d0d1e 0x54c3fb4b059606 0x2c2603487fa960f 0x1e5a545ca8b05a1) (w 0x176c2544b0b926a 0x2c3e06584a2961b 0x2402588c75f0a35 0x2c564738b138aee)) (q (w 0x19ac29f8b1790de 0x184c2c582d1034a 0x1e6431886350bba 0x155c588879b0dfe) (w 0x17ea2abcb05065e 0x295a37fc4970592 0x1e543d287750f46 0x108430987371266)))))) (q (q (q (q (q (w 0x22e446f88e70f33 0x21ba3d1c44f0a8e 0x2a8442d88670f32 0x134c266866b0f46) (w 0x151c582832f0aae 0x1a3c227855907ea 0x13342488a828aaf 0x1e8e09780c88f33)) (q (w 0x125c164893381ca 0x155c551887894af 0x155e087868f07ea 0x155c563868310e5) (w 0xea43304557821e 0x290433588888d1f 0x1a94438868310e6 0xfd40e8855703d2))) (q (q (w 0x7a442c410f821e 0x43c30745579116 0x12c40288af50bfe 0x1a9603980b4821f) (w 0x1752551c0790171 0x4cc0a74ac78cea 0x267e4cf82d0960b 0x17ea588c33b0ec1)) (q (w 0x145a58cc31b0632 0x2043524b1b88f2 0x2c7618883628d4b 0x29a347c6250d1d) (w 0xa3c1e04b1f84f2 0xbcc53c84a89643 0x2b2e1a68aca9647 0x2a8a592c24f06c9)))) (q (q (q (w 0x12b44794aa3855e 0x26464c882d2964f 0x26de1df89b705e1 0x2bba594c4ad11e9) (w 0x25640b9817108d6 0x43c5944aef87ca 0xf02595caa90cd6 0xdec3264b2d866a)) (q (w 0x175422085ce965f 0x2cce1fc84aa9663 0xf641ea82991595 0xf6c1528396966b) (w 0x91c16f4b3787aa 0x2ce6126863f0be6 0x254e5998953022d 0x24aa59dc09f0171))) (q (q (w 0x1a0430749a5934a 0x8b41d94b3d8bfe 0x14b42b04b3f8456 0x2c0864b418bfe) (w 0x21c0aa4b43801a 0xf6c12382e6968b 0x1a403187c2968f 0xd444898aca9693)) (q (w 0xd0c1a982369697 0xb0c0e582de969b 0x64c1ed4b4f845a 0x13c028830096a3) (w 0x16a42d589d096a7 0x27561f289d496ab 0x2d325abc29b07b1 0x2d661ec83db0732))))) (q (q (q (q (w 0xa6c11b8b4d14fd 0x207253fcb59054e 0x256643b888312b2 0xf541ed82a70729) (w 0x1db63bf876c96b7 0x2d762d383f50ac9 0xb8c170830d1649 0xe5413883d8964b)) (q (w 0xe525afc34d1596 0x2d861ea83db054a 0xa645b1c09f0505 0xd345658b5f072a) (w 0x17cc1704b5f96c2 0xe64153823696cb 0x2d9e1ea83db0726 0x1e2a5b4c1ef05f9))) (q (q (w 0x2896318878b944a 0x1e1a5b5c6850b9d 0xe4c11b4b6d927e 0x2dc6098831c96df) (w 0xbf25b9c4eb0c89 0x53a5bac605073a 0x15bc46e4b778262 0x18fa5bdc57916f3)) (q (w 0x9cc4f74b7d8b2a 0x2dfe023856093df 0xb8417382c313dd 0x17bc32c4b8187b6) (w 0x2e1630185651707 0xb8a5c3c5f705bd 0x9d432c4b898bee 0x1a6634c800884eb)))) (q (q (q (w 0xc025c5c29b1595 0xe645654b8d83e6 0x5ca5c7c3db07b2 0xc341d94b91813e) (w 0x27ee1d689fa8767 0xb8a5c9c23106c9 0x9ec17e4b95838a 0x24a413b8300972f)) (q (w 0x27f43274b998582 0x2e763038b689737 0xeca5cfc6071251 0xb8a1d9c9291732) (w 0x2c0884add95ba 0x1ca43934ba1801a 0x2e8e4fd89288e4f 0x5525d2c48b0175))) (q (q (w 0x29142534ba78056 0x29bc1d94ba9965e 0xece16082e11732 0x1912537c6051745) (w 0x18144944ba384a6 0x2a4c32c4bab873a 0x1d364d2874c975b 0x26960c3839507b1)) (q (w 0x8da5d7c04d05f9 0xd9a5d8c355068a 0x156a1b3c22b0462 0x1ca43684bb38a5a) (w 0x28ae515892a8da3 0x2cba5dac6130c95 0x281c1df4bb78c26 0xcd43ff4bb98c1a)))))))) (q (q (q (q (q (q (q (w 0x16dc5494bbb913e 0x26345dec65f0cb6 0x263630185af0d1e 0x2e2e5c78b8b16cd) (w 0x2e3e1a682a707b5 0x18f45dfc5ef0a85 0x8dc1d4865a9783 0x160c31f4bc39526)) (q (w 0xf541708b810be6 0x179c32f4b8186a2 0xb14088465d8cba 0x9440e5465f8582) (w 0xb449d4bc58056 0x1260248b1e9277 0x1702314c5890c51 0xf9420345c18b0a))) (q (q (w 0x102e1f2840a880f 0xfca297c3e90a5d 0xf9420643f387c6 0x16962c185a4881b) (w 0x31a58fc6011251 0x180430740c78632 0x24f6075893c8633 0x77a2c9c57b0b25)) (q (w 0x67c0ee41df833e 0x100e1ef840283bb 0x6c22d6c57d0b59 0x42c4f341b1833a) (w 0x1a960c486a493cf 0x2af259cc35b1671 0x8bc2cf4abd8c0e 0x2bbe0bd8aee8b3f)))) (q (q (q (w 0x2c425b0c18316c1 0x15f45aa4b1189ae 0x2d7e0c18b5e96ab 0x22369c19d0da5) (w 0x1a3400446978d2e 0x2634a80088d1b 0x8a234ac6e70451 0x1bb411446e78dd2)) (q (w 0xc2e389830a8453 0x1082374c7350841 0x1cec21046ed8e6e 0x1cd639e84208e27) (w 0x1172210c73f0841 0x1d4425d445d8e82 0x17963c185e48977 0x1172366c7a50d99))) (q (q (w 0x1e6c185445d8f4a 0x17963cd85e48617 0x1b12357c77f0d5d 0x1d9436746c58eca) (w 0x1ac639486b08d9f 0x1ba234ac7930d29 0x1e5436a46e98f26 0x1a363ca868c8dab)) (q (w 0x1bb2373c7950dcd 0x1e1435a46ed8f2a 0x1b5e3c286d68d6b 0x1caa36fc7850dbd) (w 0x1de439647298f0a 0x263bc80088e57 0x1c4a114c7790451 0x1d6c35c47138ef2))))) (q (q (q (q (w 0x1cb63ad87448d73 0x1a5a39bc75b0ead 0x1d6c39a46978eb6 0x1ab638d86ac8e6b) (w 0x1b8a36dc71b0db5 0x1c6c35d46e38e36 0x1bee38d86fa8d77 0x5a215c42b002d)) (q (w 0xf8c00b43e787ce 0x1c6e420801687c7 0x5a39dc8cb002d 0xf9400b43dd87ba) (w 0xfa61f4801687cb 0x5a212c425002d 0x217400b44318862 0x1cfe46180168e7b))) (q (q (w 0x5a3a0c8bb002d 0x234c00b4745914a 0x1d5e46b80168ea3 0x5a3adc88f002d) (w 0x1f8c00b4765918e 0x1dfe45f80168ef3 0x5a3c1c877002d 0x201400b47858f82)) (q (w 0x5600a8432802f 0x10ca007c00f0865 0x2af417d40138026 0x41c08087448867) (w 0x15e42ba88da8f27 0xaec15c87048f2b 0xb6416981a90e0b 0x2b7401281ca8f37)))) (q (q (q (w 0x5446747a585c6 0x1f06487800f0026 0x1f8e083810107c5 0x20160838101119d) (w 0x1582420c37305d9 0x21de0f4885d8c0e 0x223e3d6871105d9 0x175c31082a306c1)) (q (w 0x22962ca86450c7a 0x14fc161859906c9 0x6ec5c482e705c6 0x165c24385cc9177) (w 0x230e12b8640917f 0xb82463c38712b9 0x17cc3128add06ca 0x6ec16282e29197))) (q (q (w 0x235e4fd89e091a7 0x27863068a070775 0x21fa55ec32d06f6 0x173a5e3c87907f2) (w 0xfec3484bc98b5e 0x2f2e25384ab0926 0x2f361bd83731141 0xb8a5e7c2b71081)) (q (w 0x15cc4804bd18372 0x15cc4134bd391ce 0x15cc4484bd59056 0xdcc4484bd7912a) (w 0x15cc43e4bd9904e 0x15cc4724bdb90f2 0x16bc4a74bdd91fe 0x281e503860c97bf)))))) (q (q (q (q (q (w 0x1e0a5f0c335123e 0x2a4a5f1c1070202 0x19642ae859903ca 0x14b430185af1792) (w 0x2f9e0f4855c97cb 0x13e43224be98b5e 0x2fb61d083d897d7 0xf5414c82a516dd)) (q (w 0xe641ec4b6f87b6 0x2fc627c864097df 0xb7a5f9c4730175 0x2d3c1618bf5805e) (w 0x2ce41398237169f 0x2fde5c083db07aa 0x27aa5fccbc502a9 0x27ae3228641049a))) (q (q (w 0x2fda5fdc61d0cb5 0x2d3c1704bf786a2 0xa6411b4b4f8586 0xda41e84bfd854a) (w 0x3006069811e97ff 0x146a601c2c316e1 0xafc1764c059312 0x22841d1881e980f)) (q (w 0xe6c1ce88349813 0x178c1764c099812 0x303631086409817 0x146a607c0090d6d) (w 0x91c0e54c11899e 0x305622380909827 0x305e3de81771001 0x1a5a60cc4490c81)))) (q (q (q (w 0x543a24c1b819a 0xbba60ec00f0026 0x4c3ab4c1f83aa 0x2fea610c917001e) (w 0xe8c1eb4c238cd2 0x309e1c0864c984b 0x30a63d686d102b5 0x1d74388896112a9)) (q (w 0x18bc48849558ece 0x1c62615c57b0b02 0x30b6183838f0452 0x18b2617c02d07e5) (w 0x185c3184c318b02 0x984132864a9867 0x984132864e986b 0x30e633489a8986f))) (q (q (w 0x1bca612c6711849 0x1ba43a14c3b8d2a 0xb04170474388fe 0x2d8e1d58b62987b) (w 0x294a61fc3af17f5 0x1082620c58504f6 0x97c1784c438df6 0x15ec618425f84c2)) (q (w 0x31161928c329863 0x3092607cc0f01b9 0x1b1c3c84c2582f2 0x1bde34886f6988f) (w 0x1ce2624c5af0ba9 0xd4455f4c4b88ea 0x227c33e888a989b 0x1d5406684dc989f))))) (q (q (q (q (w 0x314639c87130d22 0x314e2c0857d0c91 0x31561b7861b0c99 0x315e332867d116d) (w 0x315c45a86711239 0x984131815e98af 0x316e2d7865c98b3 0x192262ec31f0775)) (q (w 0x318628e8c5f88a6 0xf8a631c36f0775 0x1a408f4c658062 0xc941b683ba98cf) (w 0x31ae2ce81ca98d3 0x3c00a80130e7d 0x31be2d7866098db 0x502638c0fb0ea1))) (q (q (w 0x2fe41734c7382f2 0x31d61b4864c97f3 0x16b260ec8b11839 0xddc1df4c778eee) (w 0x31ee30d864a98f3 0x26a263ec5b51495 0x2da63fc35b0b3a 0x2612640c0a1090a)) (q (w 0x1dcc2c949858cca 0x1df42d64c838e6a 0x321e181811c990b 0x318a644c5af0ab9) (w 0xa2c3774c63864a 0x7bc2ae4c8b850e 0xe641e94c8d8b66 0x1c744b0864c991f)))) (q (q (q (w 0xe4638c83909923 0x204a38cc5ef0cc1 0x1c9c1dd4c93866a 0x325e64883ba992b) (w 0xeea64ccc5513a1 0x238a64dc6c10e42 0x327e47e8c9d8aee 0x193a650c78d023d)) (q (w 0x2e6c1df4ca392c2 0x329631086429737 0x25044b082cd05d9 0xa6c1cb8bac859b) (w 0x30f25d6c671054e 0x32a61a78ca781f2 0xbc2655c4f50f81 0x15ac4834ae995d2))) (q (q (w 0x32be2d38648995b 0x15842ad827b046d 0x19042ce85ef0c42 0xda41e94cb18c8a) (w 0x1c2c4964cb3863e 0x5dc05a468b8d16 0x10b4050848509fa 0x32de310863e996b)) (q (w 0x158a602cc051255 0x167431f4cb98b66 0x225265dc23714a6 0x184c3b04cbd8aee) (w 0x33060098c64997f 0x156a661c00f07e5 0x28da662c6570bde 0xeea51bc4d7066a))))))) (q (q (q (q (q (q (w 0x250c1784a95952a 0x22ac2bb88a69287 0x245c00a8c20998f 0x328e651875c9843) (w 0x26a208ac6c50229 0x132c28d4cc98cc6 0x333623486609997 0x2d7c59a827f1595)) (q (w 0x147a59ac18316c2 0x135c28d447b88f6 0xa9c14d823696bf 0x31fe63f8396854f) (w 0x1472667c18f07b5 0x334608f83038606 0x334e07c80fb002d 0x23844138b350f85))) (q (q (w 0x1c744a082ec99ab 0x33661dd85dd19af 0x334a4bbc9770781 0xdd41664cd381ce) (w 0x156c13d81f4859b 0x15ac4564cdb8ac2 0x161c2974cdd9156 0xb3438e83be8a5f)) (q (w 0x75c4db4cdf86ea 0x2fd65fa82e0936f 0x146a60ccc191991 0x26243244cc9932e) (w 0x184c3244ce18a36 0x8dc1d4865899c7 0x3396154829d1526 0x552548c5b51521)))) (q (q (q (w 0x13d44af4ce78112 0x27c05b4ce98b36 0xec432c4ceb853a 0xeac5b44ced8b6e) (w 0x3e456682e096d3 0x339667285d499df 0x18fc5fa8c6b05bd 0xa42635c5e70bda)) (q (w 0x15cc42f4cf19886 0x31e61448c7899e7 0x57a67ac44507e5 0x30ec1484cf786e6) (w 0xdc40ec82ea9877 0x33ee0ed82ee99f3 0x1d1267ec6ef0d2e 0x218a67fc06f00ea))) (q (q (w 0x1d8c28d4cf399e6 0x340e2b388649a03 0x341605c8021016d 0x11141f989270b49) (w 0x341e14683c0924f 0x202a684c1e105f9 0x229a685c8070ae6 0x1572686c8ab0ae6)) (q (w 0x191c2ad8b2b9656 0xcbc3174d0f8bfa 0x344e2338af49a23 0x18a268ac0c30281) (w 0x1e3a329c653062e 0x11f428e4d17932e 0x2e401080909a33 0xd345a34021816e))))) (q (q (q (q (w 0x2e025a3c673072e 0x18145794d1b8cfe 0x3fc081873c9a3b 0x348633d863c9a3f) (w 0x2fba691c5950c79 0x2d9c1a28bb1054e 0x2e363038b8c9a4b 0x2bd2693c4cb12c9)) (q (w 0x16bc5d64d2988be 0x1145bf4d2b8c06 0x34b62cb85d696ff 0x129a697c5db094d) (w 0x26ea698c51b130e 0x345c28e4d3388fa 0xf4c2e38c389a2f 0x171e57985b71762))) (q (q (w 0x259261cc6131621 0x1d824b2c4d70676 0x19a45794d358bb6 0x34e633e8d249a6f) (w 0xf5269dc09f02dd 0x219269ecb8f072e 0x34c269fc85f0ada 0x350e3b08d418bb6)) (q (w 0x18d24ecc67113b1 0x2b740e549499292 0x2ea6a3c2e31a8b 0x12542514d49810e) (w 0x35364a782fc9a97 0x353e2cc81c10a7d 0x43e2ad810f0ab9 0x129a6a8c52d0a7d)))) (q (q (q (w 0x1aec2104d53927e 0x355e335860e9aab 0x356607480730251 0x2e5a6adc52d0a79) (w 0x42c39e4b9784fe 0x7cc5a04d5d8212 0x18045d78b1e9abf 0x19d43074b1f8582)) (q (w 0x1d742ed8d52975f 0x171a536c51d14da 0x13e44b94d6198fe 0x29ac28d4d6386ae) (w 0x132c6b2c61114d7 0x14b40874d678c7e 0x2f2c39c4d698bfe 0x116622c845c9ad7))) (q (q (w 0x11762ca896b175d 0x27ba6b6c5fd17f5 0x9c40fc4d6f8726 0x35be6b78abe9ae3) (w 0x5a60b4816b0299 0x13346b9c4911a61 0x2db65b6860c9aeb 0x35de1f083df0952)) (q (w 0x18346bcc9410f0d 0xadc6bec2ed1af7 0x360629685fa9aff 0x1eb4368838702b5) (w 0xaac3df4d83925a 0x1efe02a80650426 0xb9c17082c518c9 0x361e06a81189b0b)))))) (q (q (q (q (q (w 0x255a6c2cd850945 0x19e44eb4d8986ea 0x36362db865c9b17 0x12926c7c28102e5) (w 0x1e1c3064d91927e 0x36566bb88cc9b27 0x14a26cbca050c19 0x366e33d8d998916)) (q (w 0x1902637c60318dd 0x16bc32b4d9d8cca 0xcbc1dd4d9f8c06 0x368e3c8860c9b43) (w 0x36961f083df0951 0x16d46d3c5030cb9 0x36ae3c7860c9b53 0x19126d6c253038d))) (q (q (w 0x24fc6d24daf86ae 0x36ce1ab86409b63 0x19726dac1bb05cd 0x190a6dbc5b50a16) (w 0xd5431f4db989f2 0x36f63c4860c9b77 0x35b26dfc61d19d9 0x12c44664d6d8cc6)) (q (w 0x19b43074dc19aee 0x335c1dd466d8bfa 0x370e055811c99af 0x247a6e2c28f077d) (w 0x184c4d64dc78e3a 0x372e1b983be9b93 0x56c6e6c6cf0e1d 0x14fa6e7c84106e6)))) (q (q (q (w 0x37244514dd18b2a 0x1eac33a868311a2 0xf841ef84a514ee 0x374c33588d49ba7) (w 0x3756032811c9ba7 0x84a6ebc2b705a5 0x17746be4dd980e2 0x376e1ca83d09afb)) (q (w 0x36aa6eec4171375 0x377e08e8dab8d8a 0x53a6f0c4ed0a51 0x37960c98de3869e) (w 0x175a6f3c5070a51 0x25c44d64de9855a 0x9dc1ec4deb8c26 0x281c1e04ded841a))) (q (q (w 0x32de2ca8cb6940f 0x15026f7c04d0421 0x19fc4eb4df18a5a 0x13fc31184c89be7) (w 0x1184231865c9beb 0x37e61ba82ec9bef 0xcbc1684dfb856e 0x37fe4c5864e9bfb)) (q (w 0xb8a700c1d71481 0x38162a08e038942 0x23142b488c10376 0x183c2f485ed0bfe) (w 0x228c3df89389c0f 0x183c2fe88d51b12 0xf7c1f08aeb03a2 0x374c6d28e0710ea))))) (q (q (q (q (w 0x12c43f0888d1172 0x2bae04480ba8f7f 0x2aa44624e078912 0x374c3df885b0ae2) (w 0x35a23dfc8b9111a 0x118c2e7488d8b5e 0x259a704c5d71ba7 0x1ad438a4e0b856e)) (q (w 0x1c563328dbe8d6b 0x2326464883f1875 0x365261dc5b90b9d 0x37dc2e947bf8f7e) (w 0x36fe16483009b2b 0x36b62a08dad0a79 0x272a706c1e90421 0x199431e4e0f8cf6))) (q (q (w 0xbea708c61d0b2a 0x199c4af4e13873a 0x7a41804e1589d6 0x386607982e29c2f) (w 0xb8a70dc5f70601 0x31f270ec1bb01be 0x9440e34c7d8a06 0x38862cc853e9c3f)) (q (w 0x1502711c1bb14c1 0x12045484e258942 0xbba548c66f0846 0xea46014e2792b6) (w 0x8dc5498acd1807 0xb7a714c2a9053a 0x2702715c1bb0586 0xa5c2e749c18526)))) (q (q (q (w 0x38b63228a690b66 0x38be0f282970425 0x156a718c60705f9 0x2bd42af4e338c06) (w 0x16bc30185629c6b 0xdfc1c289d09c6f 0x38ee01881c69c73 0x14fc71ec53d049e)) (q (w 0x16544e5863d0bde 0x14b443b4e3f8cea 0xb0407c82e29c83 0x8dc5348ca49c87) (w 0x4c00a8778994b 0x1a6a722c7ef001e 0x3472723c49701ce 0x256c1764d1d93f6))) (q (q (w 0x8da724c93f1282 0x190431e8257061a 0x1c1638282d29c97 0x28a6309833b1451) (w 0x6c2726c3390c61 0x1bac34b86d7183e 0x90c31a4e4f8dde 0x251c4f8833905a2)) (q (w 0xbbc01f84a89ca3 0x1e443c38711127e 0x395622884029ca7 0x290272bc3751429) (w 0x17fc429884907f2 0x2112520c19f0bfa 0x6846fe4e59895a 0x25c44984e5b833a))))))))) (q (q (q (q (q (q (q (q (w 0x25c61bd8b6d094e 0x159c41b8e23108d 0x103c2554b6d8ade 0x1d9c72fc51d1cbb) (w 0x47435e86c7127e 0x355406e4e6180d2 0x1d743d5811918c2 0x1d3c49f8a770d8e)) (q (w 0x34c425384d309ae 0x212c41f80070006 0x174206ecd750c26 0x249c6aac3f3087a) (w 0x398441b8e23052e 0x132c25180311086 0x2e5c170831f0ec2 0x213467780f91c86))) (q (q (w 0x214430986010582 0x135c19a8760924f 0x123c49387f91cc3 0xb3c428861301ba) (w 0x249e3008bae81bb 0x326c08c40dd81ba 0x398e1fc89389937 0xe646844e6580d2)) (q (w 0x21242b888429a13 0x211406e88529ccf 0x180430786810cd6 0x374341883c81bb) (w 0x12c43eb40dd8632 0x2f4206ec0dd1cd3 0x40438d4e6b81f6 0x3cc5b64e6d820e)))) (q (q (q (w 0x181c42480dd109e 0xb047358e6c96db 0x39c61608e189cdf 0x29bc11b83930765) (w 0x2e644268e710366 0x24a65b68e6f1252 0x24a406f80ef0e35 0x2db4737830103ce)) (q (w 0x39ac38d49298582 0xc040f380e716db 0x8c1084e6f8582 0x25c442940238372) (w 0x6cc6b789fb107a 0x844109881905ba 0x8c38d80430216 0x374427884d05ee))) (q (q (w 0x1345b64d6f8182 0x39bc0608d6f05fa 0x159c4234b6d8582 0x10c1088d6f8376) (w 0x30417c80230e36 0x213c5b686071092 0x35bc4274e6f81ba 0x2db4303884901ba)) (q (w 0x39d61cc89f89ce7 0x213473982df1596 0x852737ce6f0582 0xf0408f828500aa) (w 0x18343c887270d8e 0x20f449487d70196 0xc7c06e884f1cde 0x21246b782c105be))))) (q (q (q (q (w 0x3744278b6d0c0e 0x211c2b988429253 0x37442789291c46 0x79c061810c9253) (w 0x20dc2bc884296db 0x37606e884f1252 0x47a494c9a1094d 0x16546a8406380c6)) (q (w 0x21226b7c1bb1343 0x39be30785ff0ad2 0x183c2f485ed1c09 0x210c73788470376) (w 0x183c2ff8e669c0b 0x39be0e08ae49ccf 0x38167028e67106d 0xbba733c17f07a9))) (q (q (w 0x180c5794d7b9af6 0x18344274e738b5e 0x39e618f86429cef 0x1eb43878a771cad) (w 0x1c2c3254e7b8e22 0x6840cf82ee8e17 0x38163418e049cfb 0x1eb472b8d5710a5)) (q (w 0x1c3c3888a4114ee 0x210c702883d1cfa 0x213a520c0dd1076 0x37441d8a411af6) (w 0x39f206ec1a1033e 0x213c30687910e22 0x35ee25788449483 0x147a702c573108d)))) (q (q (q (w 0x79465c4e7f88fa 0x19c42d78aac9973 0x376e0bf8dda9d03 0x2d5a741c3411c55) (w 0x34f45c78acb072e 0xb5c19d87f89a7b 0x6740d080cb01da 0x284a742c0dd1072)) (q (w 0x11a457a4e87873a 0x4a2745c55d1d13 0x1c6a746c10700e2 0x4a418080770592) (w 0x3a3e30381e91d1a 0x39b43528d330f69 0x2bd4235845f1d1e 0x103674683f5081a))) (q (q (w 0x15b44248e411c09 0x10362578845081a 0x20da702c4b11481 0x20f40c58579081a) (w 0x1034258884e881b 0xcec3fc8e051076 0x3a144218e5b05a2 0x37441c89f1033a)) (q (w 0x321c68c440d8342 0x63c3da8c8780ca 0x3816341860e8f6b 0x396c41c4e6d8c02) (w 0x39b441e4e8581ba 0x2bd2747c9f11d0a 0x157410985b116fe 0x14b40f48e41055a)))))) (q (q (q (q (q (w 0x15e44248847106e 0x21da748c56d0ae6 0x3a444214e939d16 0x3a3c4278e85107a) (w 0x15b44214e9193e2 0x213c74886071092 0x1ed41ed4e8f9d1e 0x39dc72c8683055a)) (q (w 0x1ed454688368f6b 0x1fe436287871086 0x35418f870f1282 0x20ec16a82d105de) (w 0x1f5c742883d1d1e 0x6740d0819f081a 0x10364f880dd1072 0x15c4423888d1091))) (q (q (w 0x12b442288430aee 0xfdc62f84188f6b 0x1dbc6ad86e907d6 0x15c442385931092) (w 0x86442180690aee 0x10ec2c5884b107e 0x29f43c0862f096e 0x6843da88530c26)) (q (w 0xcbc3d387310346 0x396c35187a10dfa 0x10343c4860d109e 0x36f220cc0dd1072) (w 0xda46a64731881a 0x1ed61dd85a703d2 0x183c34184191079 0x210c2b888490bfe)))) (q (q (q (w 0x20ea20cc731109e 0xcbc73e8ce30f6a 0x1a0c335883d10a6 0x1c2438f80dd1072) (w 0x106441b840d0f4e 0x1cc442785ff0c1e 0xf042698cf08f6b 0xcbc28d8d190922)) (q (w 0x211441e85a9094a 0x355c256868310a6 0x20fc10f82190c1e 0xfe406e88391096) (w 0x1ed442483f90aaa 0x39f441d86011086 0x1c7c0d1819f0832 0x1dac3af87490e12))) (q (q (w 0x39a4398884f081a 0x343a10fc731109e 0xb1c17e440d8b5e 0x18344ed82d48833) (w 0x37441c819d0342 0x190427c87f88e63 0x210c1fc8a9a8ed7 0x18042ff883b1092)) (q (w 0x37441c819f0c1e 0xc7c196876a833f 0x165424e8d5a8ed7 0x17c425147b59c7e) (w 0x214433a819e906f 0x1dac41c419f843e 0x2774168476b81ba 0x317e2db8bb0911b))))) (q (q (q (q (w 0x2cea678c1390191 0x353603c8d0f852a 0x29026dec19f1ced 0x51c3fc4a41833e) (w 0x21345b3818b0a36 0x14dc4234e3f863e 0x19144e583eb0b16 0x1fe42f884f90946)) (q (w 0x38fc41e832d0ed6 0x37441c81a3033a 0x32c10f8851063e 0xcfc35a80da87d7) (w 0x89410c80070006 0xb541f587d68433 0x1a8c3b4899705a2 0x36f43c887890f1e))) (q (q (w 0x37441c819d0342 0xeea112ca411076 0x8946bd433f86f6 0x12bc3eb42258fae) (w 0x8640a3851a87d7 0x18642f24219843e 0x1ad60d181a10922 0x146c3ebc43709b9)) (q (w 0x199442986b50a3a 0xcb406d86bb0eb2 0x1a8c4cb82d10432 0x18343c887890f1e) (w 0x8941f588450e62 0x67400380030342 0x67c427821f10a2 0x2eca001c0dd1072)))) (q (q (q (w 0x42c4248aef0c0e 0x210c1f9871b0ada 0xda42d3802d088e 0x123c49886490946) (w 0x67c427884d0bb6 0x214427c878712c2 0x1c4473e883b043e 0x19ec3b540078f22)) (q (w 0x68c00385e50c22 0x53c09781550f12 0x87c42884f902f6 0x1a8c168831f0196) (w 0x6840ce860d0f22 0x20e439880d50ff2 0x213c4b8881901ba 0x2114003c003033e))) (q (q (w 0x18343c789970a36 0x20ea0d1c19f109e 0x1bf44a08e7d1a4a 0x86610f8851109a) (w 0x5542f88c2f0945 0x1fe432089cb09f6 0xb4406580d5063e 0x6740d0821905aa)) (q (w 0x19fc00180dd1072 0x86610f885109d6 0x1fe406a8af71b0d 0x6740d082190326) (w 0x86600180dd1072 0x20f410c8d011089 0x68e0cf884f0346 0x3184112c4511619))))))) (q (q (q (q (q (q (w 0x10dc3a986e907d7 0x25844cb851d0fae 0x1e1c3c786b5127e 0x1cc430680d50f12) (w 0x20e410f884b107e 0x67c427800301ba 0x1c41e41a38346 0x1e0d188450432)) (q (w 0x67e0cf89dd109d 0x14720d1c2c716e1 0x13e46ce421988e6 0xb4406a831f0ff2) (w 0x214c30e819f05aa 0x6740d08003000e 0x37441c821f10a2 0x12ac5ae89288007))) (q (q (w 0x1e30382fd0bee 0x173c2eb84630b81 0x166c24385d681bb 0x67e2d38aba833b) (w 0x39ca0d0cdc10fc1 0x180c6ab421f8cca 0x43e2ff810e888f 0x2da235ac60317d1)) (q (w 0x17fc6c0471b8c0e 0x117633a845c8e63 0x30623b5c61d1195 0x10bc54847e18c3a) (w 0x206662b897c8ff3 0x31fa41cc6711a79 0xa4c6f6483b8ce2 0x20fe2118cb4907b)))) (q (q (q (w 0x171a421c6711ac1 0x10b428945c78cd2 0x17a42b1442d8a22 0x17f46ab45118abe) (w 0x157e1628e1c8a27 0x23da2b1c6630fc1 0x31323f0c56f0aea 0x34c60d48458366)) (q (w 0x5466048478006 0xd745b289e89093 0x34fa425c4f901f2 0x293c3f2484d96f6) (w 0x199c525484f9692 0x214e3378d9890a3 0x17ea465c6751095 0x1cb43b9497d8a5e))) (q (q (w 0x277622286448ee7 0x32c427a84e51839 0x14442d985b114a6 0x250449f8e2703a2) (w 0x22b41fa86bd0bfe 0x1a42b88939023a 0x19d418c888b1162 0x250449f8e2693d3)) (q (w 0x21644f488a69483 0x15a445549e98fbe 0x2a4610a81bb149f 0x33fc07388d3149d) (w 0x37543de82af1522 0xfe4255874f0d8e 0x183c2ff88a7115a 0x12c43ef867513d2))))) (q (q (q (q (w 0xfe424984a893d3 0x2a463028c3e949f 0xc14888c90ded 0x1e9403883e68def) (w 0x31b23d2c5f9004a 0xd6c32248c991f6 0x79c1084abb8b3a 0x15d44374aef80e2)) (q (w 0x1c40f1821295ef 0x6cc3ab823716bb 0xb0c16289170372 0x2da407982e696d3) (w 0x2dc615f82ee96d3 0x2fa60798d451c31 0x239c60cc4d7197d 0x85260dc8e5100e))) (q (q (w 0xb9c03b8c2f8796 0x85261fc0f30372 0xf360dc8a13079a 0x82a1e1c3c30429) (w 0x161456589c104f6 0xb9c1e183cc9427 0x3cc03b8c3f0372 0xf3627e84a28787)) (q (w 0x30fe212843107c6 0xb8c2fc82c51bde 0x128a636c34f06a2 0x109c25f8c7f87e6) (w 0xd442c488390c52 0xab46ec44bf8682 0x135c4a44cb5809a 0x26ac0f288f69293)))) (q (q (q (w 0x306a660c5730ada 0x84c66088e11072 0xd3c1a08351063e 0x38bc304897c9837) (w 0xd444898b4b1072 0x135c65f891a8c13 0x306c48788131072 0x40415684bf0c12)) (q (w 0xd4418f8cb5187e 0x31b416d8123069e 0x3cc1e184b1024a 0x125c65a83e6897f) (w 0x241225fc3c3097e 0x2704470890f0ada 0x134027820b0aca 0x17b42fc8a13187e))) (q (q (w 0x157c0dd82e31712 0xf0c0798125097e 0xd3c1a083510962 0x1c46178128897f) (w 0xb8c2fc8609987e 0xf0c079855f0376 0x25f625f834f06a2 0xb8c2fc82c50c11)) (q (w 0xd3c1a883c301e6 0x23842b9890e8c13 0x2d2e2588a1391f6 0x29d260dc56d1211) (w 0x2d741f34c2f88fa 0x16e4203805298db 0x2d7461f4cb58502 0xd3c1a88c6d16bb)))))) (q (q (q (q (q (w 0xf0c5a589c11596 0x31b6079897d0682 0x4fc21384c118fd 0x31b409fc4971c8e) (w 0xf0c079812902fe 0x25f425f834f0682 0x3cc3d28c3e8983 0xf361f983cc8f4b)) (q (w 0x19c42e8850d1b1d 0xf64224843f187f 0x10f461f443f8846 0x108c21f84a3088a) (w 0x4ec1ca83d9079a 0x1e9424b8e47027e 0x2704260812700e2 0x25f43048b4b1596))) (q (q (w 0xd441a0834f097e 0xf361e180f3069a 0x3cc1e68db51425 0x1e4109443f8962) (w 0x2464617891a8893 0x20c44b6889d0f9a 0x17442398a74897f 0x2da45ee8bd717aa)) (q (w 0x169425184cb097e 0xb842fc8db507e6 0x3cc61e82e70366 0xab4338867d0962) (w 0x12fc6ec8424897f 0xf44519827f0892 0xab407982e1058a 0x11240c58b5c8893)))) (q (q (q (w 0xb142fc83c30cfa 0x376c17082c3046e 0xb9c0d982ad087e 0x12aa224c3cd01e6) (w 0x49c10944bf930e 0x8dc22489c30d26 0xb0c0d982ad087e 0x3cc1e682e105ce)) (q (w 0x10fe2b988e8879b 0x23c446c80f31b6a 0x4fa224c4b1079a 0x494038877f0abe) (w 0x15b4475413f81e6 0xf0c09f821303ca 0x2704565834f11b2 0x23c422488ef0682))) (q (q (w 0x10fa09fc4b1079a 0x2364038877f0abe 0xf0c1e684b111e2 0x40c07f877e8893) (w 0x5fc22481290983 0xf0c07983cd027e 0xf0e3318a4a827f 0xf3624384f10a51)) (q (w 0x1832224c39b05f5 0x18643244609944a 0x1e966be864a8d27 0x2a42397c72f0805) (w 0x17d4251497d8cce 0x147421b851a930f 0x28960018ab49427 0x1e6a53ac00316a9))))) (q (q (q (q (w 0xc344479b8006 0x2600180088d13 0x1a62346c0030d19 0xc34846998006) (w 0x1a5e00186968d23 0x1bc2377c0030ddd 0xc37546f18006 0x1a5600186948dd7)) (q (w 0x8a2373c0030dcd 0xc5e542298006 0x2ad60018c989523 0x322a4e8c00313a1) (w 0xc6284b4b8006 0x2d760018c0e96ab 0x33f25b4c0031859 0xc6b54bcb8006))) (q (q (w 0x30b60018e38981f 0x393a382c0030e09 0x11cc2eb40038006 0x11d44e84c2f850a) (w 0x31462ff8896987f 0x2a1a59fcb3f039d 0x1082636c37b15ce 0x1b840ee4c8b9426)) (q (w 0x159c44b46e18d2e 0x1c4c3aa4c99912a 0x56a67ec7d71983 0x1ba43a987d7028a) (w 0x146c28e8a1308a6 0x265c38e86cd0afa 0x1a5c377415b8e4a 0x1d0c14689d08d9b)))) (q (q (q (w 0x349628e8a130faf 0xeec38e8db102b5 0x193c4958a0918da 0x253c180415b86f6) (w 0x34f62968be698db 0x1eb26a2c5c10ba1 0x56e1bd815b192a 0x325612982470ba1)) (q (w 0x1a9e03586890d4d 0x355e0d886970db1 0x242a1e1c5fd0785 0x1dfa6b0c5fd0bfe) (w 0x23bc00a800f0026 0x35ee34c84209ad7 0xeec1e0836b1695 0x2d465a68b509b1f))) (q (q (w 0xda41ce895d0fb9 0xe143858a669b33 0x2772385c1d90b56 0x6ac16a44438886) (w 0x317e62f8d3693bb 0x367610980250419 0x36c612c825702a9 0x136a6dacac50a21)) (q (w 0x355a374c6e90ea6 0x1d4e16882d3003e 0x1cc5fe80830165 0x70e0e185449aaf) (w 0xbfc53dc1e114f5 0x235a6dec60105f6 0x2e5253dc2fb14f6 0x27ec3304dc181de)))))))) (q (q (q (q (q (q (q (w 0x37b63038e169bb3 0x21a26f7c1e90ac9 0x34f270bc579055a 0x11c57a4d3d8c0e) (w 0x2f9e3038be69c3b 0x156a71cc3f50a21 0x319471fc55d00a2 0x161c2c28e3e9c9f)) (q (w 0x1ce439484029cb3 0x16141588aaa8807 0x12b42c1842f0852 0x1b146c347298d06) (w 0x396e72c8af49557 0x1cba734c6030cb1 0x184c316472f8d32 0x39de1fa84aa9ce7))) (q (q (w 0x204273ec6070aca 0x243a408c9131b72 0x1ca647087291c2e 0x385e29f8e3b0a79) (w 0xca2f2c4930bc9 0x34da019c08107e2 0x122c2e64d378c06 0x161408788ef0d02)) (q (w 0x2382742c5870b06 0x243c4348e8f8af2 0x8cc11782b31d0a 0x3624255422f8e52) (w 0x2fa61608be89d0b 0x8cc47d89ab0a7d 0x8ce2c38583046a 0x8d62c3858517cd)))) (q (q (q (w 0x1c444b08ae705d5 0x18344d5c7910f0e 0x302e60584a897cf 0x1e1c49f87910e22) (w 0xcbc19688109d23 0x204618f85830b12 0x1e1c49f896113c5 0x245c48783750c1a)) (q (w 0x157444d86030bfe 0x161c2c28051046a 0xfd411787291162 0x2f9e1ba8be693c7) (w 0x278e21789e315e9 0x161c2c286071bdd 0x3a562c285109bdf 0x17fc48b8be7121d))) (q (q (w 0x3a540e8855b1c66 0x161c2c28def1136 0x278c11787291162 0x278e08282fa845f) (w 0x2a7e3948a9f1161 0x8bc48285670465 0x1c9c4088a9e97cf 0x220c3c887291162)) (q (w 0x274254fc60d17ce 0xb0417e4be786e2 0x3a5624884a49bdf 0x274274bc56d11c1) (w 0x144c4874e9984da 0xcac3784e9b953e 0x204457d4e9d8642 0xbf416088830956))))) (q (q (q (q (w 0x204639488b1050a 0x24fc4b089311241 0xda41df871d15f7 0x337c44d86011022) (w 0x22c414288e107f2 0x243c11789050e52 0x1ca674d8917153e 0xa60a88029029d)) (q (w 0x8bc408c5711209 0x1ca454fc86911c2 0x3a6e0d482d08e53 0x14fa74fc33313a1) (w 0x1ca42c38583040a 0x24142b488e08e53 0x2a7c39488fb045e 0x161c2c1853e845f))) (q (q (w 0x160c11785ce8e53 0x28844ae4a9f8b0a 0x3a86309862e9443 0x193a751c683153d) (w 0xdd46c4895b111e 0x3a9e33a8a9e9d4b 0x2a7a754c93f1241 0x15a44824eab8cd6)) (q (w 0x12b447788e1021e 0x2042756c5870b0a 0x12b447788e1021e 0x8cc43485870b0a) (w 0x269c16842339d5a 0x174415a84730a3a 0x12b424d88ef0bf6 0xcbc11785850b12)))) (q (q (q (w 0x3a8c4588ea71226 0x6942c185870a7a 0x220c75688fb0e52 0x154c52642338466) (w 0x3a946c48e8512b6 0x241444d858986ea 0x184c11985ff0c02 0x3a8c4588eab122e)) (q (w 0x278a119cea71226 0x28b41df472986d2 0x220e65083c09023 0x255c447c95b111d) (w 0x278e1ba8dc911f7 0x102a516c1ab05a1 0x33c5e54a4d8096 0xc7c1694ea381ae))) (q (q (w 0x345e68b860c9d4f 0x17442398233121e 0x23bc2c18585045e 0x35ea755c8b10d0a) (w 0xae41684ead819e 0x3ac62d486489d5f 0x243a54fceab153d 0x38ca755c2330ada)) (q (w 0x161c21785851cb6 0x1a1c75589050c06 0x2a7c31583b70a2a 0x37543e546878466) (w 0x160c2c285d10916 0x18343c886c7045e 0x1f2e119890f11de 0x2d2a3b7c6950edd)))))) (q (q (q (q (q (w 0x1a1c3e54a9f8d2e 0x11cc68b46878fde 0x8bc2c185850ba2 0xb2408489328f97) (w 0x1a1c47047ef892e 0x8bc2c185850b9e 0x19ec3e588ee8d0f 0x8cc48786871226)) (q (w 0x8bc2c185850b9e 0x16c34686f48d0f 0x31ea3e5c29100c2 0x17c34b48e186de) (w 0x1bac0ea86909267 0x185c194862e98f7 0x2bd2755c9d11cb7 0xe43a54eb3809e))) (q (q (w 0x1b9c36e4eb58076 0x3ae61b483ba9d6f 0x1bba75bceb703b9 0xbc275dc37906de) (w 0xb40aa4ebd83a2 0x3b0624585d29d7f 0x3a3e1198e8f121d 0x3b0e1198e97121d)) (q (w 0x3b163c389611255 0x19ec4898ec78c1a 0x160c2c283750b9e 0x8d444d88ef045e) (w 0x3a3c4348ec3120a 0x2daa489c233121e 0x23bc11785830b0a 0x23bc48988b091df)))) (q (q (q (w 0x39642178af49163 0x22c448b86031c66 0x161476189050b0e 0x22c622989d08b0f) (w 0x11ea477c95b1081 0xdac375447b89a6 0x1a2435980da9227 0x299c0ff82d08d13)) (q (w 0x1c9c38886a30772 0x2dae23b89d0922f 0x84c3c381d11481 0x174424680790c1a) (w 0x160c21784290b0a 0x161c28a8687045e 0x3a3c43482351136 0x8cc4878e97120a))) (q (q (w 0x8ce02c811a845f 0x12a211ac50712f9 0x1e02214c6990802 0x115c671442f8972) (w 0x19722c1c4a50973 0x18ba2c2c3af0cde 0x1c5c1c745878b1e 0x190c30886488d0f)) (q (w 0x226e30b862e90d3 0xc0430386051215 0xcac0d682d8920b 0x161e1998586921f) (w 0xbfa4bec0eb13ed 0x31d417f49f7873a 0x8da63ac5e70c22 0x8bc17f83930732))))) (q (q (q (q (w 0x16042bf87809cb3 0x69c19582d88aff 0x309e30d8c268f03 0x1b4a747c6190841) (w 0x1b4e0d582b7034e 0x193274bc09b00a5 0x38ca761c61b060e 0x27da764c5af0a5a)) (q (w 0xd5c44549f78c0a 0x8bc4fd4ecb8ffe 0x3abe1948eae93f7 0x3b361b683770dd5) (w 0x2622a1c63b0a85 0x19cc6f3409984d6 0x25ee4bd88b484d7 0x22a20c0c1810fed))) (q (q (w 0x387a6f3c67b0cfa 0xe746114e1f8056 0x39e41694c238c0a 0x3b3e2d78e689cf3) (w 0x3226301852d1911 0x3b46302839d0cb5 0x1d42769c67b10f5 0x17bc29e4ed5820e)) (q (w 0x180c2de88509daf 0x65c5a383d490a3 0x51c1dd4b47845e 0xe5e1178396828f) (w 0xe5211bc22f046d 0x8bc2194395845e 0x2a9e1178aa68867 0x29a2556c22f1559)))) (q (q (q (w 0x8bc5664a69845e 0x2b2e1178aca959b 0x2d625a6c22f1699 0x8bc5ad4b59845e) (w 0x2636117898c96b7 0x27ba5c5c22f1715 0x8bc5b349ef845e 0x2d861178b6096cf)) (q (w 0x2ec24d2c22f1349 0x8bc5294bb1845e 0x2f0e1178bc294a7 0x29ba1d9c22f0765) (w 0x8bc46b4a6f845e 0x3e117800e91af 0x2dba5fbc22f17ed 0x8bc59b4b6f845e))) (q (q (w 0x27ae11789ea966f 0x4a5fec22f17f9 0x8bc00a4013845e 0x32c61178cb0802b) (w 0x32ea5d6c22f1759 0x8bc6614cbb845e 0x33be1178cee9987 0x171a421c22f1085)) (q (w 0x8bc59a45c7845e 0xa9e11782a6966b 0x20e2672c22f19c9 0x8bc41d4839845e) (w 0x34ae1178d2a9077 0x29fa69cc22f1a71 0x8bc7254a7f845e 0x34761178d1c9c97))))))) (q (q (q (q (q (q (w 0x38b24e0c22f1381 0x8bc7144e2d845e 0x32961178ca49c53 0x21226edc22f1bb5) (w 0x8bc7404849845e 0x36f61178dbc9d03 0x37625a8c22f16a1 0x8bc6da4dd9845e)) (q (w 0x355e1178d569b6b 0x317a562c22f1589 0x8bc53d4c5f845e 0x29ee07f8750845f) (w 0x26043f381870fa9 0x3b6e3428b8a9db3 0xbea76ec00f0f05 0xdc43774edf8216))) (q (q (w 0x3c00a875a9dc3 0xa742d98b629dc7 0x543a84b6383de 0x5400987649dcb) (w 0x5e43d84ee7801e 0x2f2260bcc170306 0x4c76e4ee98b16 0xa7c1cb4edd802a)) (q (w 0x3882775c3d507b6 0x16642a24e21836e 0x20f45654eed836e 0xebc117483d8376) (w 0x27041e84eef820a 0x20ec22d4ef1872a 0x3c00a873c9de7 0x3bde4e083d89deb)))) (q (q (q (w 0x3bce1a886691de5 0x270a4dac17f1369 0xe4c4e049c386a2 0x2fba77cc3db07aa) (w 0x3be41a28bb11382 0x36361d88d8c97df 0xec411b4efb94a6 0xbf40b18b6c9dfb)) (q (w 0x8bc11b82c7063a 0xec254422f8c0a 0x2db62ee82d0863b 0x3b9600780131dc9) (w 0x1bba77fc23b0771 0x1fea780c3210656 0x2db43184f03866a 0x3c1e1fd84a89e0b))) (q (q (w 0x60650181811011 0x3c260ba817d0f61 0x3c243fb81890f65 0x27b64f687fa8f67) (w 0x3bee3328efb1309 0x37c2784c2af0425 0x30c0a74f0b8376 0x3c3e04f80b29e1b)) (q (w 0x279202bc0570239 0xa8c11b49e5820e 0x4c411b4f11852e 0x5540a780871e27) (w 0x6ec55f4f1594d2 0xeac1d282369e2f 0x3c6e720890a9e33 0xf4c149829f045d))))) (q (q (q (q (w 0x11b4287422f873a 0x215278ecbfb15e6 0x3c7e42b87fb12fa 0x3c00a8013002d) (w 0x3c8e12786449e43 0x35aa792c2c90f05 0x227a793c5090a16 0xb246f64ed59daa)) (q (w 0x16bc15185ce9e53 0x3bd60098ef49e57 0x8da771c0131dc5 0xb046f64f2d8726) (w 0x29a45bb82369e5f 0x3cce13381dc9e63 0x38c279acb71180e 0x4c47784f3783d2))) (q (q (w 0x3ce62fb82fc9de3 0x23a79dcef1029d 0x52c1e8844b0556 0x112e77883951e76) (w 0x3b7a4e1c67f1385 0x2d944eb4ef183ce 0xa7c1ca4b6586a2 0x399e73383db1e7b)) (q (w 0x2e62796c3991e59 0x42c3bf4b998c0e 0xeac4fc4f3f8212 0x3d0e2e285109e83) (w 0x14a27a2c24305a1 0x3d2633d8f478902 0x8da7a5c68514fd 0xee27a6cf191562)))) (q (q (q (w 0x165476b4c35986a 0x73c1064ed79a46 0xa9c1eb4f4f9b3a 0x42c08488ce9ea3) (w 0x3d5674585609ea7 0x29ba7abc3ad1c95 0x39641d94a6f900a 0x2b2a72cc2c115ba)) (q (w 0x294c5924f599a12 0xda44954f5b85c2 0x3cb44fc4f5d85fa 0x3d661608f589ebf) (w 0x8dc1518e1d0425 0x253c43b827f08d2 0x3d8616385f705f6 0x2b927b1c6010602))) (q (q (w 0x40c4674f65836e 0x268c2254f6781fe 0x157207ac34f01ea 0x2a4c601444b8b66) (w 0x14143e049a3846e 0x3da669485d49807 0xb7a7b5c5051e91 0x16e42e94f6d840a)) (q (w 0x3dbe529863b052e 0x233a7b8c5090f81 0x19ec6914f73808a 0x2e1c57282369eeb) (w 0x8541388a531c56 0x3fc3ad4e2b8422 0x1dc03887509eef 0x3ac56682e69ef3)))))) (q (q (q (q (q (w 0x38ae0dd8e2a81d7 0xb9c16181b3046d 0x3df65668f7b85c2 0x362c7bfc5e70c1d) (w 0x93c1ed4d8b8cf2 0x73a7c0c187134a 0x9a43254f838016 0x3e1e28889069f0b)) (q (w 0xfa27c4c5bf0cc1 0x38ac6e8807700e2 0x1f02715c1bb0abe 0x3dc27c5c4ff0a06) (w 0x2b142254f718a16 0x17bc3108f8d846e 0x7a47b08dec9f1f 0x3e467888d9c9ec3))) (q (q (w 0x29ea61ac3791869 0x169c2884a7b8206 0x3d8e0f48f629f27 0x3d527cac5bb15e9) (w 0x3c646de4f9783d2 0x3dde0818f769f33 0x3e6e08180ff0ead 0x3e7628f89990781)) (q (w 0xf927cfcad70231 0x9c40fd4fa196a6 0x3e960e882ee9f47 0xbbc5b4c26716d1) (w 0x1dbc2c94fa792ba 0x2ac61d48ab08edf 0x37227d4c4691c39 0xf624b1ca7d12c6)))) (q (q (q (w 0x18047cb4fab84fa 0x40408387409f2f 0x3ebe099814c9f5b 0x3baa7d8c1b51e31) (w 0x111c4504eeb969a 0x2d341ed4fb3912e 0x62c7754fb58316 0xe8414983d89dd7)) (q (w 0x17fc7aa4eeb9dd6 0x3bae0c58eea9eab 0x35ee20083fd1af5 0x8da7c9c3f51f25) (w 0x46a14ac2a1052a 0xc7635f8749063a 0x3b827dbcaf50ac9 0xec45794ee186d6))) (q (q (w 0x3bda7dcc6030b7a 0x399c1aa8345072a 0x17bc6e84e6782fe 0x37427ddcf751def) (w 0x3bbc4c981b70bee 0x112c11b4993820a 0x3c6418285f7058e 0x121c4244eef8c0e)) (q (w 0x229476b861f0902 0x2a12424cf751f76 0x3cb41e948a586d2 0x8ba542c2ad0b3a) (w 0x5827ddcbef0c3a 0x29a46584161825a 0x142c7714cb19972 0x29a43204fbd8a12))))) (q (q (q (q (w 0x3f060bb80b29f7f 0x5e45538f3d07a9 0x1b4e0d486d29e7b 0x27aa54cca99094d) (w 0x12c57a4fc384e6 0x19642368bfa9f8b 0x3a2466d4fc78c3a 0x3f2618f82d89d13)) (q (w 0x31ae33c835118d5 0xb5225ec4bd1db9 0x16741cb4fcb8da6 0x5540b181529f9b) (w 0x3f3e56b811a82c7 0x18fc1e9859d0729 0x3f4e4f488729fa3 0x173a7eac0a3046d))) (q (q (w 0x34ac2d7821f1f9a 0x3f5e2bb88fc9f9b 0x38c27ecc04d0ac1 0x27041094fdb858e) (w 0x2bde57b89009fbb 0x157269bc5bd1a6d 0x15d43f44fdf8b7a 0x3f8e2ba88549fc3)) (q (w 0xe5c69b4fe590fa 0x3cb269bcbb106aa 0xe547a84845908a 0x3674021807a9ea3) (w 0x3c00987409fcf 0x7847a74fe9802a 0x3fae56b82d89e9f 0x30727f6ccb7054d)))) (q (q (q (w 0x2df42e7861f0b62 0x14f412782470886 0x1654296853f1c2e 0x15d42b788ab115a) (w 0x1674795444383fa 0x8dc5628fde9e57 0x166c2eb4fdf8c06 0x3fc62d982369fdf)) (q (w 0x30862d785b11841 0x19147f9c59d046d 0x19042f78621191a 0x3fde1d482369feb) (w 0x3fe62ce82490b9d 0x2bd259dc29d1675 0x3dac2888eef0216 0x3fee534817b03de))) (q (q (w 0x31b26c8c3f51b21 0x2343e04c6d8c0e 0x2360a781550266 0x112c7fec2710b9d) (w 0x68e0d182369fff 0x29a41af85b71a39 0x3ff613d8ffca003 0xeec801c9fd15cd)) (q (w 0x14fa51ac375146a 0x3e4a802ce17048e 0x3084087500783a2 0x3bf61d48efca013) (w 0x3fea700c3f91c01 0x3fee534835f0b66 0x347212cc2590295 0x1a5c78045bd8b7a)))))))))) (q (q (q (q (q (q (q (w 0x113c12e89d0a017 0x168c78c81a2a01b 0x142c7f441a38c86 0x142477a500f8a12) (w 0x404e39a8ebaa023 0x405631e85ef1c2d 0x3f1c2b184bd0c81 0xf041b4831f1ada)) (q (w 0x12f62fe861d077e 0x334280bc0590239 0x14247734cd180d2 0x406e1868360a033) (w 0x2b92441c0691105 0x1af2572c5a31e46 0x69c1684f239c92 0x3a60748ae0a03b))) (q (q (w 0x233a543d003150d 0xa047db4ae180da 0x30527dbc0a50146 0xb046e04c15805a) (w 0x3dde0828f769b83 0x67263ec66718f9 0x181c646419d8cf6 0x400e24884a6991b)) (q (w 0x1cba6ecc6051bb1 0x2b344d1472f87be 0x3d2e0c98f4a9347 0x3f32743c6711d0d) (w 0x1994800501f8ce2 0x100e1ef8402a003 0x35ea5a3c673168d 0x19f45424d7b87be)))) (q (q (q (w 0x3ede13c8fb6950b 0x31d265ac5b31969 0x1479a4c758be6 0x3eee3348fba9e6b) (w 0x289279dc1791e75 0x8bc77c4a2598a6 0x36140058cf4845f 0x190c2fc84a30a76)) (q (w 0xb9c27c82e10be6 0x355a6c2c35d01f2 0x5e407a4d57832a 0x32d613d8cb481eb) (w 0x357a0d1ca690345 0x21447254ef996a6 0xea465d502197f6 0x19143108ff2a047))) (q (q (w 0x40965348ff38c82 0x17bc3108f65046d 0x6ec6e841a38346 0x300e2808c02a04f) (w 0x3aca814cd8d2049 0x34f47208f6108d2 0x3ace633886a9a7b 0x2e4678c8b911e99)) (q (w 0x87a7a6c5071df5 0x199430e8fb92046 0x288e51186bca047 0xeea815c13302e1) (w 0x2d2c1014a87950e 0x142c1d88f888407 0x87c13b8c889f13 0x370456e8a6ea05b))))) (q (q (q (q (w 0x5ec2944a6f8582 0x120e24185289b83 0x40be0bd8c030a51 0xefc818ce490e39) (w 0x40d675a811ca067 0x40de40d85751055 0x1f863f08d0310c5 0x33ca681cfe10fb1)) (q (w 0x15bc4854cf38f2a 0x3fe431f4fe190de 0x87c2d789fb0b3a 0x193a7fcc61d0cca) (w 0x24fc25289ab200e 0x22524d5c78712c2 0x26aa81cc8570aea 0x179c225503b86ea))) (q (q (w 0x17a42fb82fea07b 0x14b471e8d50a07f 0x87c79589fa9c7b 0x167c7ef4f2b8cca) (w 0x4f426450419e22 0x24042b3890aa087 0x21f42b3887ea08b 0x100e2288402a08f)) (q (w 0x2f22824c9b311d5 0x35443328c89040a 0x13cc716504b8b2a 0x1292826c67b0b2a) (w 0x42c3ab454b8a96 0x18346238118a09f 0x1fa42b387ea988f 0x294c6068236a0a3)))) (q (q (q (w 0x15cc2b388dc981b 0x236c2b688f6a0a7 0x38746da5055a0a6 0x415e11885b31c5e) (w 0x4c00a800f07d1 0x17dc1638fdea0b3 0x416e0f489fb1c62 0x417630384f91fe9)) (q (w 0x129c3a786c70231 0x284c3a1851ca0bf 0x1b144cb8c6100c6 0xb5437e870312c2) (w 0xb646a986fc80c7 0x181c27c8ff5063e 0x14746088402a0c3 0x265c18e84a51426))) (q (q (w 0x1bf438189f1127e 0x4184403832d05b2 0x18a18ec8df0a8e 0xc742f185db0922) (w 0x217c46d88df0356 0x21f2031c8791172 0x265218ec8550aee 0x1472201c413082e)) (q (w 0x24fc3b384a5081e 0x100c08f86bd0d8e 0x1bf41fa89348807 0x16cc0f782d30a22) (w 0x13e47fa9025063e 0x25a458444178c0e 0x265636386a3023e 0x24c43248c61147d)))))) (q (q (q (q (q (w 0x1d9c3d68a1318a6 0x124420b8995147f 0x100c2f185db07c2 0x1472201c547063a) (w 0x176c51f44178822 0x100c031499587c2 0x21aa031cff9162e 0x18c33a8403993e)) (q (w 0x23d4256891a80c7 0x2c2625688d8947f 0x15dc474506191c6 0x27c47e4506390c2) (w 0x23f435f8ff50356 0x12b475984eb10d6 0x21ea759d0630c0e 0x3acc4428fc9895a))) (q (q (w 0x418e7fd8ff49d67 0x202427c8b632049 0x4182832c8290f8a 0x19ec4784eb39d66) (w 0x18e0318eb30cea 0x1fa4759c5770fc9 0x2272031c0630fb2 0x18e03190619606)) (q (w 0xaec833cf9f05a9 0x41ae6308a24a0d3 0x1e8a836c49320bd 0x24dc08c47a3892e) (w 0x1c12837c03b126f 0x6be48782d9035e 0x2182382cebb0775 0x11d4809490f895a)))) (q (q (q (w 0x1a4c668864f1426 0x1b1c3b386bd12c2 0x18a809c069023e 0x67c66850718f6a) (w 0x3fe4802891b2026 0x2334486852d0b2a 0x47c35f89f10f02 0x67e44e88e300d2)) (q (w 0x3fe62ca8e3d1c1d 0x41c40cf88f109d6 0x13d477a419f80c6 0x1ed4435501389ca) (w 0x22120cfc063033e 0x67e031819f0f6a 0x18c0cf87b50fe1 0x67e30f86fe80c7))) (q (q (w 0x2aa2838c5771155 0x18c66390738cf2 0x41d68398858998f 0x18c83a87b5198d) (w 0x1ed627c8dae80c7 0x25ca5acc18f16b1 0x16cc2ea4cc79a6e 0x36be28a84b29a6f)) (q (w 0x3fe464f507580c6 0x27aa83bc4eb10d6 0x23c24f5c3d70532 0x18e031907520ee) (w 0x257a83ac6071fe9 0x18a461c61d1186 0x33243c7495f988e 0x104474a8c0e9993))))) (q (q (q (q (w 0x332a83bc06108ea 0x41e6306878f132e 0x1cba83dc3eb0a39 0x19f442c507d88ae) (w 0x27ec66588c2a0ff 0x2fc43e95081843e 0x4206332908097e3 0x24c4841c4571d31)) (q (w 0x129c25589290922 0x1fd2842cc551426 0x1fb40d090852102 0x1a8c3ed87df0f02) (w 0x1e1c4b0893f0f22 0x1f64306878f132e 0x139427a8e44a10f 0x24c47618e98a113))) (q (q (w 0x114466387f51252 0x146c509851d0996 0x129c24887ed0342 0x256c16a82d3034e) (w 0x25844cb90870956 0x1e1c3c786a3127e 0x1f643ee860d0f22 0x3a66031895f0fb6)) (q (w 0x3b0e33d866511e9 0x421e04080f702a9 0x2e2845c0a102e5 0x4236050817308c2) (w 0x3f0e1ea8fc307b5 0xb640d58ff90fd1 0x42462759074a11f 0x1e4435184eb211d)))) (q (q (q (w 0x18c74c87e70c1a 0x18e4af87d90fb6 0x4242847cd2f165d 0x1f74031831f0cf6) (w 0x18e4af8e990fce 0x21da4afc62b15a1 0x73a74ccf97009e 0x3e5e1068d9d04a6)) (q (w 0x129c4cac4911329 0xe42848c8b31236 0x3cac84842298452 0x46435e86c7127e) (w 0xe460318547124e 0x417a655c4e51955 0x8da848c2d30bc6 0x26546a9509384e6))) (q (q (w 0xe4449388f0932b 0x42562d389288723 0x1d74288893f12c2 0x425e4dd851d07ea) (w 0xc621c8c39120c1 0x25a478346778cee 0x23f44f8893f035e 0x204c35f86bd06f2)) (q (w 0x3fec08c8c9b1092 0x181c7fa831f11c6 0x22cc27588cd121a 0x19dc11a891b110a) (w 0x1afc4f89090846b 0x181c74950618232 0xcfc48d4e9383d2 0x3fd4795831f2123))))))) (q (q (w 0x2cbc48d50998c0e 0x13ac32089b10c22 0x26c418f90609363 0x26c608c86bd12c2) (w 0x22cc4d882351061 0x144211ac677110a 0x154650467795ea 0x8d633d82349363)) (w 0xe4411a84ad1139 0x23580c6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3456759802112509794809503356645026060241616900),(3,115465034386579483327250559),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(16,515044718053547161499015979150),(17,815244452427899013),(20,8117414157133615939717),(25,69217054412140212074381445),(36,113260906021007),(43,153933305749511),(49,76473081297127651217424404),(70,41210530509533317509903960959219826808),(76,9961593115210722435078),(99,100067639189659),(110,9445877009802451091630),(116,66497856775238581711151237),(117,815247201072816281),(122,7121258456903845126292),(135,1121527164602957921),(138,235846922043400),(159,1008912431551160473),(163,11806335077677747380245),(173,4685909879624235917343),(176,5801467372029653294544076086067214),(177,66497856770734981949587596),(180,67405731727066671241920652),(192,725163659088871452),(206,139103322087600),(207,9335160511064878538899),(208,548888),(209,626466878998967003452074614941),(215,51177428023221085793878941840464576518),(216,10773348923201055662084),(225,1062975419295572101),(238,10847144907794660253702),(239,10847144912193109417990),(257,8194826372417464354146006098804744),(268,23624032353),(271,140204712976574),(274,188024743403599),(276,311992928758686608703401328670),(279,633902378359356468307472752792),(281,1261030437329993735),(282,5132021616057103316927511477297172),(283,12483674284),(300,71635791567149200395419796),(303,170427993694255),(309,77077323026172059369865375),(314,77380661420849018577494191),(330,102266461036689),(339,12953534641),(358,227057674494007),(381,104465886920854),(385,18858385488),(389,126035017979635242799349786),(396,17181909175),(398,1026919682361860148),(415,1441221704109490207),(435,1135011022027219100),(458,106115691282591),(459,140200686117036),(473,76775866208404963610247316),(481,1148557009912447198),(486,9445746397714998100125),(494,80273342496835),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(501,115465403821325875768074319),(505,125358017388676),(513,136354744041592),(515,15436726471),(516,226507784724509),(517,126457663250566),(518,140204444541154),(523,1585320400047890441),(524,1107989974488637606),(528,15053020595190753755202),(530,112709740839044),(532,123625283092458096472244228),(533,113809252466820),(534,139653010940062),(535,15237452008780970213426),(536,120406322233476),(537,1040435979809554582),(543,1026943868463743049),(545,77380587372627656836644905),(547,17114800359),(548,869295344537821334),(549,1108012517094187174),(556,1022653937483642268201379291206),(557,1153027620231151785),(558,139104932896988),(573,1585335794821341201),(577,77379554490089513927573649),(588,9224371956933029240979),(604,1720444885033148487),(605,15495814511654205014042),(606,6491004975547004824793043308019760),(607,2891846),(608,8264857501485405077600),(637,1153060606586618013),(648,130857387475110),(649,2089209),(663,15436906723),(673,76473007717346079250292900),(677,188023938277458),(683,8523260544995784310824),(687,1031423831812808851),(689,1148557009912176828),(703,227056332455986),(705,14094852773214035787855),(706,9408911458013143294111),(707,14020088513049668362285),(708,572024229798092855),(713,1639370194458083372),(719,9445804942310728138925),(720,1139536614974398628),(722,1135037413527748780),(726,1648378493358686254),(734,77380661434351570652618924),(736,1144045712428351662),(739,1148557009710751934),(754,1878068121399869459),(772,563017031751532604),(788,1144052860663316666),(809,1157563659545428159),(814,1153061708313116862),(815,815249949449183366),(822,17114800321),(827,1071983718732972166),(835,118479379190005248588890142),(836,19948309149407446254534660),(837,572025875844087839),(838,1769950938648330244),(839,9408947493956987871391),(840,1787965337157812228),(841,210015244632155),(842,1751958533056086060),(843,1823994134176776196),(844,1842008532686258180),(845,7748447747163028619411),(846,15385147558008749203476),(847,27649646684),(848,14831853638),(849,3547445),(850,7674552683927042113669),(851,178283314408939000453610389508),(854,3350799),(855,3481873),(856,3547409),(858,1148544913740587177),(860,3318037),(861,3350805),(864,3449113),(866,3514649),(867,3547417),(870,262463237744553761983627837444),(871,3514655),(872,3547423),(873,421971238626495623837783361260723659489286),(874,3219749),(875,3252517),(877,3350821),(879,3252519),(880,252559716987521837668862312452),(881,3350823),(882,3547433),(883,1769972931565568044),(884,262472305979671133941301526556),(885,1783483730447679532),(886,14499618272979467206722),(887,1819512527466643500),(888,1842030525603495980),(891,1176501089039917271056484411686916),(893,3350833),(895,1126035161940942995),(896,3121461),(898,122113314269300151913250860),(899,1265544484197122068),(901,4686022490505305563183),(904,3547447),(905,14794766178158820032578),(906,1148557009710604447),(908,9408947493957323702462),(909,1040432131183337631),(915,3547457),(916,824250001945468991),(917,3285319),(918,3318097),(919,30830486416546749686530052),(920,9224493560170953719986),(921,3481929),(922,14942340130748496445506),(923,3318109),(924,14610298737421724516418),(925,80273342496875),(926,756685010740740136),(927,1026900988382969956),(928,80273342496840),(929,262470492148165809933201719312),(930,864771401797632064),(931,1261037034399662085),(933,1540401501561085990),(934,188574768013374),(936,1134987379439861884),(937,51177306242105847302383458256748167174),(939,1143994578694602878),(941,819735405523927094),(944,563017030140919868),(945,2891897),(946,1035908187637710950),(948,3416421),(949,9408969986663605567636),(950,3481959),(951,32947139744644019507281964),(953,2990417),(956,684627416702812184),(959,1008886589873487968),(960,11363487112520941248532),(961,810728206269186100),(962,657604719426961424),(965,3121529),(966,2629913),(969,7084373967159050666048),(970,15301812265),(972,68725987041350),(973,51177427936563469212387987541813526534),(977,6567757048903082606739),(978,14093884495994609451063),(985,725163654659670032),(986,1153060608667033757),(991,1491011),(992,1117012568181407864),(997,12130544221903226470881691335905116169),(1003,144294679032498808326202026140991415001134),(1008,126459139391609),(1009,887309742174822532),(1015,100615985537171),(1020,1148556458747240655),(1026,9150409303414520447096),(1032,292768063860973576),(1036,8117432152838212714560),(1042,711649014467035166),(1051,138003474841748),(1052,140200686035104),(1053,1148557006153965749),(1054,77379701933420670235254944),(1055,623989487800123290906336002184),(1056,1396151622304153631),(1057,1148557009710751925),(1058,9334921801040758481065),(1059,14942159953224739758086),(1060,5192923325414011229617768054988956),(1061,140754468380829),(1062,15436415097),(1063,83572547723273),(1064,9408979015306290380975),(1065,9408852909568585629841),(1070,1040455772025577638),(1076,115461750888668854173556846),(1083,1040455772025577641),(1089,22065294554938933353062420),(1094,544968543817842724),(1095,210579428458551),(1101,1711436585125773371),(1106,9445602257235134111805),(1112,2251609936497483573855380341899308),(1117,76170776109298042581254292),(1119,1153052361860325581),(1121,1153061709319733421),(1123,1396185707164639263),(1124,1026940575633997924),(1125,139104932503709),(1127,1116972980930379896),(1129,1031423831812767891),(1131,1148518522240204950),(1136,1720444884026400827),(1143,1540401501225541663),(1149,210565000052791),(1154,6752310062980900307046),(1159,136900472733736),(1161,119687567144360528807575596),(1163,1072075721353374567144484126761),(1167,1441187618913443871),(1168,188023401234505),(1169,188023401234511),(1170,436899743067701256),(1171,16980582583),(1172,210029673177198),(1173,210015244755006),(1174,1720444885032951839),(1175,6383316631413488566420),(1176,210015244410942),(1177,122406174390860263425384454),(1178,3383366),(1179,4697825300),(1180,4697825288),(1181,108313439240333),(1182,869294245831483545),(1183,3383639),(1184,3383607),(1185,154485544902694),(1186,279253417023709204),(1187,3416445),(1188,4612172460518827065373),(1189,563017030879158364),(1190,563017030409396301),(1191,130857387319462),(1192,544759509646406076895413289100),(1193,463910895471460360),(1194,194072325636151),(1195,188574767497271),(1196,8302039248048467902494),(1197,2801715),(1198,170428463505461),(1199,141304224751742),(1200,3383679),(1201,4686035995257544867895),(1202,4686035998006122553373),(1203,11363464594523139842073),(1204,11363568183911840456729),(1205,1153060609405583580),(1206,10268639304),(1207,8053653528),(1208,69827109068831),(1209,1148557007965921468),(1210,9150310206077084893214),(1211,209461327659056),(1212,1157494381789249600),(1213,77380661285711338512613440),(1214,1139511323186667673),(1215,274854729019115366590001463342),(1216,869283249036984350),(1217,92369245175848),(1218,140204712886460),(1219,124809335308436),(1220,3137889),(1221,25703489616),(1222,9445881510652762488991),(1223,10268442696),(1224,1400652473018236948),(1225,77078356084358838245122201),(1226,15939846936156990873665),(1227,3514721),(1228,2892097),(1229,21542740048),(1230,3579028674008131797040),(1231,2398355985748044693540),(1232,139103724937380),(1233,9408654724793481027741),(1234,9445746381770133438623),(1235,2892085),(1236,1153061709319864508),(1237,13909885432915416301623),(1238,1720444884831707191),(1239,2810177),(1240,176480810377236),(1241,1026943868463800416),(1242,869283249036443676),(1243,3800322047248498556969),(1244,57429843203460139597349006),(1245,6510215238),(1246,84122639171612),(1247,135802303979668),(1248,106115355779241),(1249,9335065917328211648672),(1250,1387138925356941332),(1251,756688860037414952),(1252,84122639335476),(1253,1153060608197492924),(1254,170978420703280),(1255,1143998427991883828),(1256,262470492037476332793191841836),(1257,12617949331),(1258,109413554888838),(1259,9445872513898734166197),(1260,1148524019664019609),(1261,3088693),(1262,11363649242107862130708),(1263,544965795038658580),(1264,66524816064572),(1265,69827377504311),(1266,855784545856987271),(1267,869295344739147911),(1268,1139547607808778304),(1269,633901772789642017670159401105),(1270,6198831172421740118044),(1271,105015844151461),(1272,3416373),(1273,7674624745369370738828),(1274,1071983718196240553),(1275,1148524020133937302),(1276,855784546259771542),(1277,140200551833772),(1278,3137857),(1279,17114833145),(1280,106114214822024),(1281,725165861937872926),(1282,3449209),(1283,66524816048176),(1284,210015244476478),(1285,1153060608801546448),(1286,9335052421375286984858),(1287,140204712927420),(1288,1040428282288341127),(1289,23623114829),(1290,210029673177150),(1291,27717001278),(1292,23690469438),(1293,1153052358303129765),(1294,9371635123209427206198),(1295,106114214838408),(1296,292768064666525749),(1297,154485075099686),(1298,115457101795687043277791276),(1299,1391681012522254396),(1300,14020097521897922011165),(1301,4686036011753104982076),(1302,11363649245956354228265),(1303,11437553318590417354790),(1304,226503757905980),(1305,869298093920936096),(1306,571992890830938150),(1307,4612235510912603635741),(1308,1144037465621381275),(1309,628941247145531512119742349454),(1310,1387154318989631508),(1311,139646433427552),(1312,27716411430),(1313,3449175),(1314,3137879),(1315,25703366726),(1316,1441221704109391903),(1317,9445881522749001547998),(1318,126457663250575),(1319,188023401160723),(1320,9224480046622017282195),(1321,139100905971886),(1322,193522435891291),(1323,824246153520529555),(1324,1585335794821365837),(1325,3448902),(1326,4612235510914415722556),(1327,1387141674270367780),(1328,100617461989524),(1329,792726454156796037),(1330,125909249327237),(1331,1396149973036736550),(1332,139100905914525),(1333,572024229395660862),(1334,572010484359241759),(1335,631424381885793091214239760504),(1336,292766964349345800),(1337,9224480046622017282231),(1338,314470321470415540720478142508),(1339,3514711),(1340,2810167),(1341,9297875169613139968124),(1342,1711437685778513980),(1343,1153027619761160349),(1344,436899745752399932),(1345,53332488634438),(1346,9335119960524209971369),(1347,4685765762786892619796),(1348,140753461969069),(1349,12618960093589497356324),(1350,153936527171609),(1351,2547782),(1352,1788117073453924356),(1353,140204578291884),(1354,4612235516959917588540),(1355,4612235516959917514800),(1356,45083668135974),(1357,38486598393894),(1358,1153052360383717552),(1359,2150098845719447346883892655210500),(1360,40136872370201),(1361,7674606730971398152334),(1362,140753461706861),(1363,1153027619291390109),(1364,17181909223),(1365,235848801165337),(1366,9445868003702573760684),(1367,140753461706833),(1368,77077212197062438848536726),(1369,153934379556881),(1370,63473212927219888730776961222961381420),(1371,130855843790957),(1372,13826056359),(1373,1153060607593193645),(1374,4686017966014822866973),(1375,103366375415972),(1376,66497856775239681491239059),(1377,62870636653085369849487502),(1378,1040433780048076967),(1379,1139547610896007344),(1380,66497856896837421320347788),(1381,106115557138606),(1382,103915996954781),(1383,9371594577066536345673),(1384,141303955308668),(1385,75566055071195379098968221),(1386,9408830389920510238877),(1387,2531609),(1388,62870636590033324993511560),(1389,756695457309204614),(1390,99517749108884),(1391,139104933036225),(1392,74959046177398833338679416),(1393,756683907134595081),(1394,9445872502354264948909),(1395,210015244238899),(1396,279253416017076232),(1397,62871706577752443885592712),(1398,7121298999746992791697),(1399,824251651548455047),(1400,1396151622304055327),(1401,9445881522749001547966),(1402,13826056326),(1403,1144039660952993913),(1404,1261048029516038149),(1405,1860056472005189694),(1406,170427993727014),(1407,812155164439587352626661474312),(1408,1157563659410440256),(1409,16980582631),(1410,66499000599473590939918484),(1411,544750442628953971534915158044),(1412,16710893640),(1413,3121222),(1414,22952239174),(1415,120960373522453),(1416,563017030140600349),(1417,1144039658133987369),(1418,139653278580777),(1419,139653278924926),(1420,1108009767241474203),(1421,1585320401323008073),(1422,9298023808193998979227),(1423,1121500773102297223),(1424,1441187618913329169),(1425,3025581314150834257958),(1426,76169411045732989051043988),(1427,138555176222816),(1428,139654687866976),(1429,75264709141078651300274302),(1430,1441220604597764125),(1431,1720444884831707167),(1432,140753461944496),(1433,22952075337),(1434,1153027619626934417),(1435,9445881489759759761553),(1436,1153060604975915181),(1437,7674633752569565028488),(1438,16711999713),(1439,628942455813101224312129699972),(1440,1121523316177813670),(1441,86871620378757),(1442,66497856833787026402869393),(1443,77077322904563873509220500),(1444,79167588868105),(1445,14905446628855839596585),(1446,106115557081245),(1447,1026924081684324520),(1448,9445746381770133455005),(1449,1107994922022486151),(1450,168797668150216573936684183442075429158916),(1451,1153027620231045280),(1452,9445602261084499320977),(1453,1153027620096704671),(1454,19949194611137382822494212),(1455,193522435891229),(1456,1153027620096696465),(1457,1040432130981879953),(1458,9445872497404247711892),(1459,1153027620096893088),(1460,311992928795602618697113722910),(1461,17614238560735380151424580822902341649),(1462,1387176309222187044),(1463,9445602263833748177041),(1464,170427993604115),(1465,1153060608667295932),(1466,1148524020133937318),(1467,66497856896837421320347796),(1468,126451957956649),(1469,15436029993),(1470,1153060609606852796),(1471,1108012517093875847),(1472,9445872482560035258516),(1473,9445881518900173889726),(1474,77380661366797577248817318),(1475,124807187701924),(1476,124806717800596),(1477,1153027619761332384),(1478,1040432131183132807),(1479,1153027619627049120),(1480,549700692145356836058130727057),(1481,9298023808193663434908),(1482,1031423832416747653),(1483,1108016912255041711),(1484,1040432131384664214),(1485,572017630178164784),(1486,1040435979809603759),(1487,1040435979809628310),(1488,100066162565253),(1489,9445872497403912102053),(1490,8301827554674377588872),(1491,66497856797758229383905413),(1492,572024228388806687),(1493,1148524020133961878),(1494,1148553160883183793),(1495,16980582646),(1496,139101174472878),(1497,1108016365720871110),(1498,1720444885033402430),(1499,1720444885033033759),(1500,66524816064560),(1501,9297978754048064987190),(1502,9445881518899099844780),(1503,1130533264211607716),(1504,77380587570812985120686244),(1505,77380661402821424854696095),(1506,125355601207437),(1507,126455917371444),(1508,1153061708178972848),(1509,421967749342159459622661963987299036446724),(1510,1144014365272825887),(1511,1396151622304178207),(1512,815249400431542405),(1513,139653278580857),(1514,125354929758238),(1515,125356540370998),(1516,819741998432395327),(1517,125356406153268),(1518,138553766936697),(1519,140203236155558),(1520,4612230989720118878237),(1521,6752319063033396625460),(1522,77380661335271279808610473),(1523,17614096554156082120668585983862038572),(1524,8412539555860442194052),(1525,1153060608666992797),(1526,9445881489758954578080),(1527,9445872482560169549984),(1528,77380587633840835350724632),(1529,6493974569610130817105),(1530,103366241173637),(1531,77380587534764394274947232),(1532,564567155771003225575670390932),(1533,9445881522749001416894),(1534,106115355779217),(1535,869298093987987519),(1536,1261023840260128773),(1537,9150598493085333971064),(1538,572025878663102526),(1539,170428463505427),(1540,869299739899117598),(1541,1540401501561143351),(1542,9445872497403442348204),(1543,846783026726185151529126215684),(1544,193520556793885),(1545,1026918033095172228),(1546,108313439338637),(1547,725166955476254736),(1548,572025878662840349),(1549,1135033558257049673),(1550,981897982156210240),(1551,1396146124410396679),(1552,1076487319165960318),(1553,1148557008100139191),(1554,9408708775685859303581),(1555,210015244214303),(1556,210560637722650),(1557,208924121587772),(1558,2576128490155799620174094440783916),(1559,140753326710833),(1560,208915598762076),(1561,1711436584052031547),(1562,115464222261428487545389103),(1563,210015244132399),(1564,572025878662783005),(1565,1153051260871901359),(1566,103366375415956),(1567,17614238560735380151456110419145769004),(1568,1139542110049312935),(1569,11252991316006586122306),(1570,1711436584052072507),(1571,8120377364),(1572,1153061707843240112),(1573,980480551227314684194674253890),(1574,1139516820879220900),(1575,1157525168114368566),(1576,1121532109115932726),(1577,25636626539),(1578,210015244263483),(1579,141295700901952),(1580,157233451491359),(1581,1153061707843354814),(1582,175934544551998),(1583,9408979023550479843517),(1584,14094897809210108289103),(1585,1441221708136063035),(1586,108312969494662),(1587,1261048030589820948),(1588,1441220604597854239),(1589,76473745681688467896443048),(1590,1071983717189468310),(1591,1148555359436914878),(1592,9297974246605583335548),(1593,65893578449967793822720146),(1594,1720513058646966399),(1595,1783486482179801134),(1596,1441187618040832017),(1597,17613609726801645310645872814238875652),(1598,1148557009711014095),(1599,8412706204991989383300),(1600,7637744768021773295756),(1601,269902968788186869195566759980),(1602,1837529677708247086),(1603,53331213099025),(1604,140203236565158),(1605,123323420585954960200024130),(1606,127008761110703),(1607,9445602263833748308143),(1608,176480140083262),(1609,9150287690829337731133),(1610,130855843766437),(1611,572024227247931452),(1612,1035953270835585078),(1613,292768064666279956),(1614,136347495735337),(1615,136354743648297),(1617,194072326029374),(1618,9335115471767049961629),(1619,103366375415965),(1620,106115154485405),(1621,1139547059999326328),(1622,1117019159478968361),(1623,210022760964218),(1624,633901773749043862782241743005),(1625,1153027619290603581),(1626,1076456528276422791),(1627,1153060608197230779),(1628,1108012515215138985),(1629,9445872513896452366510),(1630,1026920775497990185),(1631,572025878663102524),(1632,12876304794493026664514),(1633,1026940575633998021),(1634,77380661402830224773333190),(1635,1148557008704340161),(1636,25300836444),(1637,23624130657),(1638,77078245480477032680317118),(1639,9445602263833278390417),(1640,3579028678404768735252),(1641,99515802632220),(1642,9445602259978007330832),(1643,292768064666525746),(1644,553978492455714871),(1645,74357461319984127709347974),(1646,1035953271506206761),(1647,69823350890544),(1648,572024230268117084),(1649,210015244755054),(1650,77380661402830223229313169),(1651,66498484090639526938181777),(1652,140754603188429),(1653,7674633752569565028492),(1654,9445881521099733590175),(1655,99517749117085),(1656,63475505413779753958277267),(1657,15302197369),(1658,130307430326404),(1659,1288065231247106062),(1660,11437445232199360462895),(1661,1396172513025081351),(1662,2515281262251981717995589676318748),(1663,7084310912915574169664),(1664,8120967260),(1665,1026913084218744856),(1666,7674638256168252850309),(1667,1441187618913361937),(1668,9076667379610442653865),(1669,125354795540508),(1670,125357211459648),(1671,62870599741582824055120008),(1672,14020088513050138124341),(1673,14966907014),(1674,981886983952621719),(1675,8120967248),(1676,193520556646417),(1677,9335065917328211574932),(1678,9445881522748464226476),(1679,6198822165229935296552),(1680,1139548160517742812),(1681,1153060609606852828),(1682,479135186863242091029740933185040082673710),(1683,995365345026359356),(1684,14027382918),(1685,140203236270257),(1686,1153047412648550576),(1687,2801787),(1688,6510313554),(1689,53331213467665),(1690,563003285909954620),(1691,1153048512159940783),(1692,139101174423712),(1693,57430433512784046031290513),(1694,127008962437289),(1695,126455112474664),(1696,8255184988),(1697,68725987049532),(1698,76775497444674020832575662),(1699,8412530547011919970436),(1700,62870636653085369849487496),(1701,120960977502356),(1702,62870599741582824055185553),(1703,125909249466541),(1704,129757876101284),(1705,3383378),(1706,8781713153955353460868),(1707,58337533764408135539343493),(1708,5903665252851260727429),(1709,129757876101316),(1710,6752265023136403062824),(1711,9187519006128649724039),(1712,136905774579814),(1713,140204712665245),(1714,1130473331968671806),(1715,633901773380063927714825642046),(1716,1121527164602982497),(1717,1008926177124515936),(1718,1148557009912316094),(1719,1139537714687156393),(1720,1035925232349929606),(1721,6510313563),(1722,8389402715),(1723,991299),(1724,3088695),(1725,32040334654432609967423492),(1726,67628085788727),(1727,66524614680629),(1728,9224480049372071608498),(1729,572025875844030490),(1730,16980025501),(1731,153935184896025),(1732,188574767521847),(1733,1139547609687924917),(1734,1153061707238989983),(1735,122113314174702019414515753),(1736,27717591122),(1737,3375225),(1738,77380661366800326631866544),(1739,3448953),(1740,93701159728911094554992664),(1741,9335065933273747423377),(1742,96768366002309),(1743,1153061709118496990),(1744,1441220604597878837),(1745,3539065),(1746,2801731),(1747,9445881514501254799550),(1748,1153061707440578750),(1749,2302073),(1750,8449626707038980866180),(1751,16644243553),(1752,8744747577974843482260),(1753,9445872513898734166173),(1754,8781690619463803961513),(1755,1153061706232479903),(1756,1139548160517439645),(1757,9445872513899807908013),(1758,9187334333253415149718),(1759,1107986124788383891),(1760,77379554490089513994674333),(1761,1261052427562524687),(1762,1441187619047546897),(1763,1855518784631529503),(1764,1720444885033033783),(1765,1441187618577842207),(1766,2547999),(1767,292764215704543258),(1768,139103590695076),(1769,1153051261006373040),(1770,153936527040529),(1771,1387141674270367764),(1772,9408965508355497320620),(1773,7121289985950399848601),(1774,53331213467657),(1775,8120377352),(1776,9445746397715199426717),(1777,66498041337256560517398676),(1778,68010194790009567702106260),(1779,141304223498304),(1780,1153051260939149481),(1781,572025880273494071),(1782,1040432131183288470),(1783,1107989974220185766),(1784,127008962543780),(1785,9335178524913699397813),(1786,9408852908469007302810),(1787,1153061706366836926),(1788,1396185707835744306),(1789,1396185707835744309),(1790,11363757335096190189604),(1791,572017632325795902),(1792,4685936905620382212137),(1793,108314043498660),(1794,16712122561),(1795,7563957791726800871560),(1796,140753327743152),(1797,11363464595622852796441),(1798,1040432130579267720),(1799,1139536614907412668),(1800,140204712960220),(1801,1148524020133838998),(1802,140204713017569),(1803,8707894651362471149736),(1804,99517749035161),(1805,1108010315185176726),(1806,13826056329),(1807,98967322140813),(1808,125909249401001),(1809,1031424932129874068),(1810,125909249327253),(1811,188037292548134),(1812,9408654726441876037777),(1813,1139536611954204825),(1814,77380587570814084632092829),(1815,127005338443912),(1816,1040435979809603750),(1817,1148548762367180998),(1818,8781690634858308878470),(1819,140203236311206),(1820,130857387212871),(1821,887308094182588581),(1822,8707903660211597377704),(1823,1108016365720846471),(1824,1040457421293019305),(1825,100617461989533),(1826,981897982155882520),(1827,99516138307731),(1828,27716468791),(1829,9445872513898734149806),(1830,14020088513049064284205),(1831,74357719596934551949320338),(1832,15385147558008279416877),(1833,1697902143186812935),(1834,12027736547755672788998),(1835,1720563082667237431),(1836,9372053975570247237780),(1837,1711436585125765173),(1838,22951895113),(1839,193536998514761),(1840,563017030140698653),(1841,56629747982344),(1842,56629748113433),(1843,9445872482559229943961),(1844,9445881521099197178046),(1845,99517749076101),(1846,16711688375),(1847,1139536614974202029),(1848,100617461989529),(1849,1711437685778645084),(1850,869295345141883030),(1851,2801863),(1852,762647537982319881949832167444),(1853,170982581477431),(1854,12618644930137408594086),(1855,1585320401322975249),(1856,77078319199902630703136940),(1857,1031430430090764457),(1858,69823686516791),(1859,1148524020133863584),(1860,74357756490422698361815174),(1861,9076838540037191942278),(1862,6752269527285920596103),(1863,123315119627687931564097602),(1864,207262639964215),(1865,1040455771018829958),(1866,22951977030),(1867,59847953106111429574983815),(1868,9187519004478375534743),(1869,11363464594523139940357),(1870,15089914069593136472110),(1871,20771337592410081520240230993746149422),(1872,1711437685778645052),(1873,3456759802610970293228846919682433648594984981),(1874,69826370871351),(1875,1387212592636117012),(1876,227056064020553),(1877,517249969098023311461261407400700556984364),(1878,17614096554156082120614521895129235460),(1879,1387177408666705956),(1880,1720444884832018511),(1881,83569662042136),(1882,1540401500554076167),(1883,262474118076930293647676858374),(1884,175934678769724),(1885,14905541226988472623148),(1886,170435509993527),(1887,66498188942734347585355909),(1888,9445804952208077619345),(1889,141304223744096),(1890,207266465685566),(1891,69827377963070),(1892,140203236565190),(1893,9334903781686459678748),(1894,14610298723676822274079),(1895,1153061709118496958),(1896,9445881521098123124919),(1897,1157564204535513140),(1898,76167972019532010070442038),(1899,1153060608197492932),(1900,869283245211238424),(1901,1013416031312847008),(1902,981897982156111924),(1903,855784545655709831),(1904,14905446628856175190060),(1905,981897982156128310),(1906,1135026966690889852),(1907,1035947774888738918),(1908,1153061707842977901),(1909,9445881489758484668569),(1910,125907236135081),(1911,8523220015354763010198),(1912,855784545857036423),(1913,1148557006153883817),(1914,981897982156013608),(1915,139105067114660),(1916,75264709109552351511199879),(1917,9408979010358152175775),(1918,140200551743647),(1919,11806208975238779478053),(1920,14905446628856040955950),(1921,6198808639032118452264),(1922,114859316620739711664037924),(1923,188021991874567),(1924,92919873806472),(1925,1040457421158785193),(1926,66497856775238581576958099),(1927,53199193144132843315757192),(1928,12483698857),(1929,783720903834050715),(1930,626464157218668824716580651153),(1931,1031427681043259561),(1932,105015642783903),(1933,76775239046128054444212326),(1934,633902378470275643323538981022),(1935,76470756885714495001133084),(1936,981897982155915292),(1937,18858098743),(1938,6752319077325906935860),(1939,9408848406517640323168),(1940,1040432130579153043),(1941,1148557008704037033),(1942,106115691372716),(1943,1040432131384615062),(1944,626464157218722868461999202452),(1945,10847144917140509089798),(1946,11438305440069153259539),(1947,1040435979809603753),(1948,1108010315655078054),(1949,544751954893114210583397507220),(1950,9445602263832808644765),(1951,8264965591174996852832),(1952,824254950418931862),(1953,1067480119307190438),(1954,11363685274753373192237),(1955,9445746397716005118112),(1956,9335065933273747808416),(1957,123708011634845),(1958,9408979012007419617439),(1959,68915524037109542349537449),(1960,77378373745327715139190943),(1961,9150409306713055330424),(1962,1121523315976224902),(1963,77380661434362018496241847),(1964,9076667382909313130665),(1965,58035486812987758201766036),(1966,115461492395537950768619645),(1967,7121267467402507264150),(1968,127005875314838),(1969,1121523313090568342),(1970,1139536614974136489),(1971,9150301217023463555192),(1972,1153052359846658182),(1973,9335065932173363380383),(1974,6936791021115759992999),(1975,633901772826603069157905178793),(1976,9408956492908697215096),(1977,9150337241971252297848),(1978,1139548160047980764),(1979,716156463525953590),(1980,9297920205609078169724),(1981,846776247426293908),(1982,815247201408360596),(1983,17181925625),(1984,9445746381770133381279),(1985,1026919682631049351),(1986,14093884496541143916583),(1987,9150657026134043983974),(1988,9408965512752537133215),(1989,9408956494009484279928),(1990,9076838540036319576233),(1991,9335183040058936885417),(1992,102265924141189),(1993,127004733988935),(1994,1148549312122773638),(1995,8744783610621226983590),(1996,9187302802008508194966),(1997,9371662145907978174590),(1998,3579082725450198777904),(1999,20736843796),(2000,9076694401208206639236),(2001,1035927981732978822),(2002,170435509936178),(2003,51510140682738183577860897397419638814),(2004,16040648841),(2005,9445602257236141539471),(2006,824242854582845512),(2007,66499000473372251483439244),(2008,7047480487808664330373),(2009,1121496371229933622),(2010,9445602257236074406041),(2011,9076838540035581272207),(2012,9445881522747994398879),(2013,77078355922232001378459800),(2014,9408843892471176093750),(2015,9445872513898734010525),(2016,53198602834803988945272968),(2017,9445872497404247769248),(2018,13826056335),(2019,9445881522749001294014),(2020,136901278040116),(2021,28320028710927873761723731219455199240286527176710),(2022,1153061709319823553),(2023,169876224376840),(2024,77380587633843586546925727),(2025,1139547607807819828),(2026,837764099362381959),(2027,1117018059967111209),(2028,9076838540037124710535),(2029,1040435980078080166),(2030,869296994006646920),(2031,9408879933363091505321),(2032,1144040760464621689),(2033,810740300024422452),(2034,1026919682362253364),(2035,53198971810221708677349513),(2036,119860593524808),(2037,1265544484197007380),(2038,9445872502352050094257),(2039,1153060606788083888),(2040,131407143190700),(2041,1153060607593250990),(2042,77380587615850080905953463),(2043,1148522920018280607),(2044,76473081517835373604405416),(2045,626467483646510892937246924957),(2046,140753327480999),(2047,77380329325407001470845103),(2048,1148557005885464733),(2049,2801755),(2050,8707894651362471190696),(2051,127001042673703),(2052,75264155684706096182706273),(2053,2150098845719558045365482201071620),(2054,512560070679870683213390626860),(2055,1148540514217484360),(2056,77077249176143169047486504),(2057,1139532215585407016),(2058,633901773380099974107588034728),(2059,153934379556871),(2060,77077507507122496574054502),(2061,7084410015749225414812),(2062,11363464594523139973161),(2063,140204712976577),(2064,5192928284428645743145361986011356),(2065,1148557008704020639),(2066,1153060607593136285),(2067,1139536614974202025),(2068,77380661434346625333190813),(2069,67103463518288104782012566),(2070,1148557008704413871),(2071,5192910944804508034723052925460600),(2072,21542453303),(2073,35738289102896),(2074,12618969216237137240071),(2075,1026913084621398046),(2076,1026920781873881142),(2077,13909885432915416326199),(2078,1130530515231039654),(2079,124807321936022),(2080,5192928279894472853236560499785897),(2081,75566055071195379099197599),(2082,1144040764491153529),(2083,1035953270701367348),(2084,1035953273654157408),(2085,1148557008704413865),(2086,9335092958720137961629),(2087,76773541770015293968515198),(2088,1035953268822319128),(2089,15436030053),(2090,15436906617),(2091,1040444775365705897),(2092,124809201172684),(2093,1148544910854815913),(2094,9445872503451226136733),(2095,5503131668),(2096,32988905807892),(2097,5192923330552167346442218062995613),(2098,5192923326018437079250962384912400),(2099,238718270457454612),(2100,238710573137821715),(2101,945892580172179107348673470508),(2102,1677885459),(2103,13745237598215),(2104,1026926273056210985),(2105,139104932913345),(2106,9445872503453373661367),(2107,6936846557056639626116645272100873),(2108,14832050273),(2109,14094897927407943819343),(2110,33551454954395203388096516),(2111,1157564203729944616),(2112,12987656384900228374625),(2113,2251609936497299083896645445173292),(2114,7748752081750438537141786883137580),(2115,8117414157133615865989),(2116,1139532215585275928),(2117,67103020796430335752716433),(2118,512564606734553706001419346056),(2119,1720563082667237407),(2120,96723437632118461076832287),(2121,105015844151468),(2122,210029674094719),(2123,1040422781911310416),(2124,435603970086730068347994059602512459603999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36721c8c6790631 0xbf47a982c71382 0x7a4303839b0892 0xab454285d68893) (w 0x3eec48d909708e6 0x3a4a542c39103d2 0x3f747a7806f0a5a 0xd145d883cb0336)) (q (w 0x2fbc542835706aa 0xe4422488f103d2 0x3d3c5d8419b8cfa 0x3fd41568d3d06aa) (w 0xe4633f84eb0c0e 0x41cc44e419b8336 0x66e03182350336 0x8d627284f51e41))) (q (q (w 0x132c27c851b1011 0x112651e8d528797 0x28f629681bd14c9 0x14420cdcc470335) (w 0x1924542c5a71cee 0x24fc650cd530bb6 0xf9443b4d5392c2 0x2a14494487787d2)) (q (w 0xc8c19886ee950b 0x124430c84ba9cef 0xc9c19b86ee8977 0x3eee6a98d929e9f) (w 0xbec718804f1e49 0x39047b28a3d1e5a 0x4082792c1e90a5a 0x187430186670a0e)))) (q (q (q (w 0x426e79587f4a043 0xb4a84ec1e91aa5 0x427484d509f8572 0x426e30687870fba) (w 0x4286306909d0f0d 0x18e0cd909b00c5 0xda42b285f71c61 0x24a449883f50b4e)) (q (w 0x24fc4b084a70956 0x249c3f8509b8c0e 0x18e0cd87dd00c6 0x18342d38e391d21) (w 0x250475e89610f4a 0x38e61ba8d930337 0x124c3704ebd90e6 0x124c2bf86e6a147))) (q (q (w 0xc1c0ee86e10dba 0x99c00e8eb50482 0x2574177811b1bae 0x1c4436386a3127e) (w 0x277c30687910f0e 0x90617487bf056e 0x12ac52090071251 0x2b060728ac0a00f)) (q (w 0x428a852c4ad1165 0x392452084a7070a 0x428e17487bf127e 0x258417781d11509) (w 0x46435e8941127e 0x246a542c063056e 0x13ac25688312042 0x46435e89411082))))) (q (q (q (q (w 0x246a810c2b7214a 0x429e4ae8369043e 0x2a1408c86bd1282 0x158a854c063188e) (w 0x3f1c2848d6b1d4e 0x158e47a86631ada 0xcac16c823b0781 0x7740008a909d4f)) (q (w 0xba43df86eb0dbe 0x77410f891483bb 0xadc17785471d4e 0x25741b8836b06d2) (w 0x158e2b18828a157 0x250449f87252155 0x1afc35e86c513e2 0x18c54281fd0232))) (q (q (w 0x42b61b4821ea157 0x46435e894112ba 0x18c54290ab116e 0x25046fd90a6950b) (w 0x311c853c1190d7a 0x1cac3aa50ab80c6 0x25a401f84dd1caa 0x146c509851d0922)) (q (w 0x17fc2b184a70956 0x21041b490212156 0x1d9c4ae82ef1bf6 0x1b1c4f88941127e) (w 0x18ac08c86bf0d7a 0x18c15b8c470a8e 0x25848034563950a 0x158c453472b927e)))) (q (q (q (w 0x1cac35e4563950a 0xda44a247558232 0x180c6638cab1f8e 0x41cc3aa89791236) (w 0x311c3158563076e 0xdcc510456380c6 0xaf411e81dc950b 0x24fc17682f11936)) (q (w 0x46435e894104be 0x198c25e8879215a 0x1b1439587251112 0x41cc43981190d7a) (w 0x7f42b188851102 0x77662380630a8e 0x18c58190a71165 0xd1415344bd988e))) (q (q (w 0x129c2498fca8ac7 0x75417487bf06fe 0x21ba0eac2b705de 0x1d5633c87551f9a) (w 0x1baa64dcc5303a9 0x69c0d488f91522 0xb4c16a8b41060e 0x74413384ab07ea)) (q (w 0x24fc4ee895d05de 0x1afc35e89f11282 0xba43df875518ce 0x12f403182b703ba) (w 0x326c7244755a152 0x27c44a0893f12c2 0x277608c86bf0d7a 0x3f1c27284f51fd1)))))) (q (q (q (q (q (w 0x19e42ff88e7198e 0x1af44a0895d06d2 0x1d5442f89dd0232 0x12f4854806303ba) (w 0xfd45a0831c897b 0x24fc52084ab03a2 0x215443c8c670d7a 0x311c0ee84bd110a)) (q (w 0x26b43fa41dd80c6 0x40ea25ec6110c3a 0x1e1c4b083751262 0x19e433287f48cf3) (w 0x1e1c4b084bd0c82 0x1f4c27c87f10c1a 0x375c18f87df065a 0x1fc430687910d46))) (q (q (w 0x12f60ee87db00c6 0x375c76c831f1f85 0x1e4438886a3118e 0x331c3fa860d0fb6) (w 0x18c28a867f09d6 0x19e625e81dd0fe2 0x2d843d78d190fc9 0x1c4425e88c70faa)) (q (w 0x375c18f878f132e 0x1f9c30687910d46 0x7743ed87f10cf2 0x3f1c844406380c6) (w 0x180c33ccd99198e 0x1c4425e80630fea 0x1f6c3f8860d0f22 0x24c44d5406383ba)))) (q (q (q (w 0x12aa0eec78712c2 0x26ae1778755807e 0x18e25e867d00c5 0x12f618f832d17e1) (w 0x18c33a8aa900c5 0x27762bb87e880c7 0x40525a0ceb30fb1 0x13e47df4ae595ca)) (q (w 0x79481287fe97e3 0x38742884c9b83d2 0x3d242e585c5041e 0x3c440ce45c58a52) (w 0x157425185b11986 0x17bc2f886210c3e 0x20c26ccc4eb0bce 0x3e0c57a4e5597aa))) (q (q (w 0x14a47a18f490b8a 0x11a40098af48b8b 0x2b141f685610aba 0x17c4310861f0946) (w 0x418a759c52d0bce 0x202c4158ed98c0e 0x42c6944f43912a 0xa5c2d98eef0baa)) (q (w 0x3fd4658902506be 0x32c627c81e90c0e 0x32bc73e4d299052 0x24fc4b085ef0c22) (w 0x39f67dd8812995f 0x17142808cb11dc5 0x19041af817b1ed6 0x13ac6cc863d0b36))))) (q (q (q (q (w 0xfd46da45c59caa 0x258449484ab0b4e 0x18344594db5927e 0x36d438e8787067e) (w 0xc7c1af834b0b8a 0x41342758d990c82 0x32c2758c9b1cfa 0x34a21a5c06301aa)) (q (w 0x23c440488a912e2 0x18c06a834b1126 0x17162bc88068697 0x128a694c7fb1026) (w 0x36d62f8861f1986 0x3d0c2ba8ffb10ad 0xf347b58db50c82 0x366a6dac4eb02f6))) (q (q (w 0x36d481b4d9b8322 0x426a6dac4eb1ff2 0x29a642b8a6903de 0xf8a72acfd710d5) (w 0xfc41f68013002a 0x47484d86bc9cfb 0x3bd453484fa9e87 0x29a61f384a289f7)) (q (w 0x4c0078cc3002a 0x14043ca84fa9987 0x32c6da90370a0a 0x13ac7fc806301aa) (w 0x409227dc60d0f0e 0x3d2684d8db583de 0x1e1c27d89711116 0x3d0a27dc4eb0c1a)))) (q (q (q (w 0x40940f788e300d2 0x13ac27d889d10d6 0x13ee03180d51a52 0x1e443638ab320c9) (w 0x2184454860d12e2 0xd2c27d889311e2 0x3e5a1a5c06301aa 0x326c2ca84fb852e)) (q (w 0x1ffc27c8e2d204a 0x32c484c88309a53 0x183440988b309f2 0x34a484e871d0f0e) (w 0x4212658c06301aa 0x41d418f8a070516 0x1fec40088030796 0x265c49f85150ffe))) (q (q (w 0x1e1c4b08c530f1e 0x165481c43cb8c1a 0x14742d984730b9a 0xf2c27c8f49204a) (w 0x18343c3878f132e 0x38c413985d48797 0x1d7428e8473129e 0x36d481285b32136)) (q (w 0xf2c44e881309f2 0xd2c03180d51962 0x2a4422b8c768697 0xbea1e5c4ab1252) (w 0xfec49c4c77809e 0x15e446c4cb180b6 0xd2c33d84b29a53 0x3d0e0c98fc28697))))))) (q (q (q (q (q (q (w 0x1ffc4498ecb09f2 0x190464d8d989e93 0x224c76584f9209a 0x326e1db909d0ffe) (w 0x20242758ff90f29 0xd5c82e4ecb8ff6 0x18343c38c9b1d96 0x18c06580d50696)) (q (w 0xedc03180d51e92 0x7bc5d84c9b8696 0x36bc64d4ecb9aa6 0x24ec79689ea9937) (w 0x27ae1ab81551b62 0x128c4f581930965 0x13e43da86410be2 0x326c44e881306ae))) (q (q (w 0xd2c03180d50196 0x2c4358876693d7 0xd2c33e89ea8d63 0x261c018820e8697) (w 0x474749878300aa 0x3bbc142810b0212 0x1e4412b8a070d8e 0x3fd43068d21063e)) (q (w 0x181c0f488491b32 0x41f2107c87309d6 0x12ac494806900b2 0x3fe47f249eb823a) (w 0x21c403180cb041e 0x22144398971103a 0x13ac76c834b09d6 0x21cc4b8881d10e2)))) (q (q (q (w 0x21ea107c34b110a 0x83e1a5820f1b5e 0x24a422b84910e85 0x15e42558ab3094e) (w 0x25844cb851d1426 0x1e1c3c786c7127e 0x428442a860d0f22 0x21d4440820f1da6)) (q (w 0x83e1a5888510e2 0x86264dc1ef195d 0x3e5c84e85d70eba 0xab41c88f2510f6) (w 0x24c21c8c67d03d2 0xf2c49484a704da 0x33406989ea8797 0xe462a3839110aa))) (q (q (w 0x13e43208db5195d 0x25841c887fd06ae 0x1e443c386c7127e 0x21c4107867d0c1a) (w 0x83e031834b110a 0x13e430f849515a5 0x183439587868697 0x38b40f284fa8723)) (q (w 0x13ee33d904d204a 0x22cc4f5ce7b1bf5 0x3af44424caf8722 0x472657c20f195e) (w 0x7f46ccc6e10072 0xbbc36382e90f7e 0x1c444ae8385056e 0x19fc7a14db18f22))))) (q (q (q (q (w 0xe441074db586ae 0x33d40c98ebe9c5b 0x19042f884a30966 0xd5c27c87b51396) (w 0x35433e8e2d1026 0x32be65780630196 0x24fc52087552145 0x32bc1c888848eab)) (q (w 0xf2a107cb03041e 0x2d2a1e5c93f12c2 0x32be1e083bb06de 0x2fc2716c31910e1) (w 0x2fc273dc61d1f72 0x187427c88c30b7a 0x126624c80148b7b 0x31f42cd84ff1e41))) (q (q (w 0x18743018e151b3e 0x3af676188171012 0x21ba75fc4f91db1 0x13e448d84fb0af2) (w 0x83c03180d51d7a 0x166c27f8cc289f7 0x31f66cf8c7d1c22 0x330e30e86031c2a)) (q (w 0x13e476180cb09f6 0x83c03180d51d7a 0x22a43888bce89f7 0x358c3c888931052) (w 0x23d430685bd1cf6 0x330c4734ed391e2 0x3af427c8ed309f6 0x3b0c03180d50196)))) (q (q (q (w 0x3ad437044fb841e 0x3af615b8fa49987 0x284c01d845116a9 0x400c28d811d0a3a) (w 0x3b0e48a88d50956 0x35c107862b2102 0x1e4436384fb00c6 0x1e3c4cb8787127e)) (q (w 0x31744454ed38c1a 0x1ffc27c8d630c82 0x199410f836912ba 0x265c7698ec30c3a) (w 0x1c9c38886c7127e 0x18343c887870f1e 0x35c06a820f0c56 0x371a27dc4fb00c6))) (q (q (w 0x20c47248c5d863e 0xda432088b3113a 0x13e46b185bd1cf6 0x204c30e8665043e) (w 0x35410784fb1236 0x47227dcb0300c6 0x142c1e143038606 0x108c213850e8b7b)) (q (w 0x142c27a8edc9b8f 0x367c6768e4b0a12 0x180c30e8665043e 0x39ee27d820f1112) (w 0x3854275866718f9 0x180c30e80630196 0x199e27d820f1112 0xc7c43890310775)))))) (q (q (q (q (q (w 0x230c32088731a3a 0x16bc332861d198e 0x13ec444821f06d2 0x15cc3974c7d841e) (w 0x57c255887d007a 0x119c368893f1d92 0x1d7424980d3089e 0x34c43fe850f0ece)) (q (w 0x132c27c84e50a36 0x87c6cf836918fa 0x2074333887b0cca 0x18c2a388851cf6) (w 0x83c27d88890c3a 0x21243ec403d9606 0x3afc2b985790fd2 0x19ec01e87f109d6))) (q (q (w 0x37ec3ee40d3876e 0x18343c8871101a6 0x34e01e87db0fe2 0xd542e5839507b1) (w 0x391430f86410c7a 0x3dac33d8529090e 0x174a107c4eb030e 0x18845d882a70b66)) (q (w 0x39142cd8d2116e6 0x3dac10785010a46 0x13ac06987df030e 0x1fd43f2867b007a) (w 0x1a22069c03d0fce 0x13ac6da420f8342 0x18341e5878689f7 0x3643fa81a10a8e)))) (q (q (q (w 0xf43ed80630fa6 0x25c43ef84fb0fca 0x1fd43f380d30faa 0x129a031c03d0fe2) (w 0x5dc78a40d38926 0x14746088c4a89f7 0x36bc03145239426 0x7447c984a480c7)) (q (w 0x258451789310c9e 0x166e1ba8941127e 0x172e1c281d314cd 0x19e2031cb0300c5) (w 0x3ae231ec6030cd2 0x1f7c332821f097a 0x1e4439387110c7a 0xf43ed87f10c1a))) (q (q (w 0x18e58180630c3a 0x20a225ec1011e51 0x14a31ec105211e 0x1016202856508e2) (w 0x21ea2b2c4af00c5 0x26c05a4667895e 0x2b9c3088e788cf3 0xb346c946898c9a)) (q (w 0x375c19688089093 0x1b4a517c0cb01da 0x1e1c49f871101a6 0x307c4ef860d0f22) (w 0x18343c88711056e 0x1fec55e881a8da7 0x110e221885895cf 0x21845b9c579131d))))) (q (q (q (q (w 0x24fc4b0863d1ec2 0x18f6031860d0f0e 0x10ca625c6f11909 0x18fc2ce8c7d9e5a) (w 0xf2c46c463f98ea 0x41c080877f0032 0x379c4548ecb0c7e 0x44c0d085470c7a)) (q (w 0x18343c3896100c6 0x18fe3888dfa8c7b 0x18f4449860d0f22 0x16747a84c8591e2) (w 0x331e32086450c42 0x36d606880d90d2d 0x20241938f4f0da6 0x23b418f8cc709f2))) (q (q (w 0xadc60f88c71052 0x18343c887110b96 0x6944d088e8864f 0x218419382d1145a) (w 0x379c45489811cce 0xadc4638829190a 0x1c44351863d1126 0x44c0d0860d0f22)) (q (w 0x159447a88f100c6 0x18c25880630cce 0x172e6da8f4e864f 0x2574177833716d1) (w 0x1af44f889411bae 0x35415b81190d7e 0x1afc4f88968866f 0x18f606a8d8720be)))) (q (q (q (w 0x375a2a6c54d0955 0x3ada333c11915ae 0x153452046d38706 0x159c47c4c1f927e) (w 0xcdc18f890316fa 0x832642c0d50cce 0x13944644db5855a 0x33a430e897316fa)) (q (w 0x18ec6ca850e9193 0x3ef2287c65d09ca 0x2ec462f8d8d0c0a 0x1c1c08c463b8746) (w 0x1122383c2b701aa 0x361c35f86bd13e2 0x15c4471444981aa 0x36562ca8e3c98bf))) (q (q (w 0x331e27c8179198d 0x2aba70ac56d11cd 0x139427a85191842 0x36743ab4aaf8996) (w 0x279c0f089f90212 0x205c1ca83371142 0xedc1ab83551762 0xf4a4f3c157122a)) (q (w 0x331c40b83371812 0x399c15687f513ce 0xcde0ab8915076e 0x279e4ae8aab0e1d) (w 0x16dc2878e1120a9 0x27041cb8bb10a2a 0x415273cc355068a 0x39e630e8e7916fa)))))))) (q (q (q (q (q (q (q (w 0x39ee3e4847d11b9 0x39e67e68e791099 0x3c84642cc851c89 0x2ec431d8d8d0a12) (w 0x55c30e8647076e 0x3b8a31dc3a31b6e 0x8bc2728235190a 0xedc733863b12e6)) (q (w 0x55c6b1861d0c8e 0x21341d18db719d2 0x8d618f8448845f 0x257231dce151215) (w 0x5ca642c387151e 0x27c846816f1472 0x110e16784429473 0x22aa75cc56d1159))) (q (q (w 0x3ae48258ebf8ae6 0x2102221c443114e 0x411a547c2b7151e 0x8dc2db850f1c22) (w 0xd541a28397054e 0x15c442a450f86a2 0x143e7e6850e9d73 0x18745be8fcd208d)) (q (w 0x1f82761c5150a1e 0x2df47e68ec31de6 0x143e28a850f0c3a 0x46455780cb16c9) (w 0xda472486bd0eba 0x4fc156845b0fea 0x3fc23f0c3510a2a 0x3fb465b85cf1cde)))) (q (q (q (w 0x15d448085950a5a 0x385448587e110de 0x17323f0c88906a2 0x30742ca85b71bee) (w 0x173a557cce909ca 0x25ec2ca8aaf04e6 0x16dc31585671156 0x34324bdc87314a6)) (q (w 0x294c4bd88ad205a 0x159c455497b90e6 0x32de30e8b7d155f 0x14442ea85f71ed9) (w 0x11842ba88591c66 0x32dc4568d9f08ce 0x13944558c1d0b6a 0x18744bd898516fa))) (q (q (w 0x36324bdc87319d2 0xd1476e82370a12 0xe8c6db835106aa 0x13942b38ee6868b) (w 0x36dc1a289731192 0xd161d18ce91f9a 0x17cc464c1b305bd 0xab422d8fd1072a)) (q (w 0xea46db497386a2 0x250449f88ee996f 0x1f3403288e291df 0x8ac11683b49cdf) (w 0xd8418785fa9d87 0x125470888c30a5e 0x187410f8f1d09ca 0x3b2e0068cf486c3))))) (q (q (q (q (w 0x3b4e2ce82490ba5 0x16dc3208bf106c1 0x187478e8af309ca 0x3b4e2308ed286c3) (w 0x373e15f80bd1b9d 0x279a2dec5b50b79 0x7547244ed9870e 0x1af44f88941127e)) (q (w 0x180462841d58d7e 0x1fd473288e698a3 0x3bce7f5811e9dc7 0x239a78ec32d01aa) (w 0x13e46d94f258ad2 0x117424e853c9b67 0x187c73e4f298b2a 0x348a76bcd231dae))) (q (q (w 0x16c424e8e7d0c3e 0x3d0e2ca8d691ab6 0x1f420eac1d518cd 0xaac3e84f4980ca) (w 0x12c43ec4f518426 0x15c422387ea9edb 0x1fd425887e51eda 0x15a44314f838962)) (q (w 0x31ae635860e9f27 0x2ebc7d2c5e91e51 0x27a64f48c6b1f73 0x181468e8ed31495) (w 0x13fc6cf4c6b8b6a 0x347607982e089ff 0x263a769c50b1b19 0x3fca7ddc8e90ae6)))) (q (q (q (w 0xe8c6db4fbd9762 0x139427a8d6a9f7f 0x8da7e8ced71f97 0x18847b28f111876) (w 0x369a61dc5950bde 0x15cc3f24feb8742 0x12bc7f9c7e91fe3 0x30ee61d8ed69feb)) (q (w 0x128a2dfc5bf1fd5 0x26444ae4feb8bd6 0x3fe663981529323 0x3fee72486bd0239) (w 0x462803c56b10bd 0x2482791c3731e46 0x302a810c8410bc6 0x14444a0893f07ea))) (q (q (w 0x2ba408e81d10d7a 0x40de55d8c0ca05b 0x3fda1a2c3450a1d 0x4062287cdb71da6) (w 0x32dc7734ff78a16 0x3bec6c684e51976 0x33a430e887f1fee 0x7c3488522996f)) (q (w 0x265c3518dd705a2 0x26ac0698d770f1e 0x1c443c3893f056e 0x331a65dc60d0f22) (w 0x65469c4cc786ae 0x406639a8b4a9df7 0x86115829d0041 0x30346c7825d1ced)))))) (q (q (q (q (q (w 0x132c26787351576 0x147428d8a1308ea 0x40ee73b8d8ea073 0x411e23c84d50a3d) (w 0xdc4826c287077d 0x40e440b503ba076 0x24845125039922a 0x1a6282ec4910c32)) (q (w 0x41bc210874300ba 0x304406a811f20da 0x39e202ec51d1426 0xd144bd422f845e) (w 0x223c50a497b859e 0x341a447c38712ae 0xfac3a189d10662 0x39e6477869e942b))) (q (q (w 0x14745098c111429 0x1e443c78727132e 0x28564b08c55127e 0x4052826c3792099) (w 0x16544e5835506a2 0xb3c6ca884ca02b 0xb74251505f9396 0x15e44734bc19782)) (q (w 0x16e47ff884ca0c7 0x3ffe81b8bc11cfa 0x17bc2f3859510aa 0x272c691861f0be2) (w 0x15bc43f5065a0be 0x419482f89cb1b2a 0x17bc2f8861f1ffe 0x165469189cb0bce)))) (q (q (q (w 0xf04617851e9fff 0x41e47ff4c2f863e 0xa7411b4fff99e6 0x3ffc6948860a0bf) (w 0x4196069820e9fff 0x39f400a83e90a85 0x13d42728013001e 0x41be2c5853c8a87)) (q (w 0x1cb439a905d08fd 0x14745098ebb07d6 0x24fc4b089970776 0x1e3c145828f0e4e) (w 0x183450387910f0e 0x417607984a28e5b 0x41d607981051cb1 0x41e628a907f1ffd))) (q (q (w 0x14547ff866510dd 0x41fe1668786a0fb 0xcfc2f590751035 0x3864018831f0946) (w 0x271c1608be905c2 0x2fa642b864710aa 0x15cc75d828d0e85 0x2fa419683c10776)) (q (w 0x14741f5873520fe 0x216c83e8c111426 0x24fc3c8872710ce 0x1e3c4cb878712c2) (w 0x332c83c88630c1a 0x2fa6306878f132e 0x386683b8c01181d 0x28541bc8c37077d))))) (q (q (q (q (w 0x284c28e83eb1c32 0x216c332886f1822 0x1e44363872710ce 0x265c3c38961127e) (w 0x3ffc5f487d90f1e 0x285683c860d0a2a 0x14741f5900319f9 0x1994437851b1426)) (q (w 0x216c28a8fff0c56 0x1e1c4b0893f10ce 0x2854306878f132e 0x137666084dc87d7) (w 0x26aa50ac06d0251 0x1e44388869912b6 0x1e1c49f80d31b4a 0x300602f8c0097d3))) (q (q (w 0x33064b0893f20f5 0x38663c789970f0e 0x1cb283acc531229 0x1e541f5472d865a) (w 0x31842288a4687d7 0x38643064a478a3a 0xcc414583c0a0ef 0x21a42d385d0a0f7)) (q (w 0x16542968d95200a 0x192413685ac90d3 0x41f62ed8931200b 0x41e42bc867d114d) (w 0x41f283cc5151ffe 0x3c7a3bdc7350ef6 0x21944d68869059e 0x1254821486990de)))) (q (q (q (w 0x28e614e8a389e3f 0xb843f18b9914a5 0x21544e388570582 0x38d2573cae71092) (w 0x2cc51a806d03a2 0xa742d9848510ae 0x294c675871b013e 0x93c71e8c1505b6)) (q (w 0x14b429e8d51063e 0x8da14ec17d0b2a 0x12142d88021192a 0x188430f8e7d0142) (w 0x35440be829d0c86 0x1654296853d07da 0x1474265847d0f6e 0xfc457387630a36))) (q (q (w 0x1654426852d0a7a 0x3ffc332886f07d6 0x8642f90790a2a 0xfc43f186070765) (w 0x14f44e488791122 0x239c296872d1092 0x6841db884d11be 0x41e440385790226)) (q (w 0x165428a8fff0cca 0x86010857907d6 0x18642528a4510d1 0x11cc67e840f0922) (w 0x41dc28d851d1426 0x219c08981a10c56 0x41e442f876310de 0x50c28a8fff0cca))))))) (q (q (q (q (q (q (w 0x8427c884d0a8e 0x1844512429d87d6 0x1e1c6dc823912c2 0x25f43068d951c2e) (w 0x41e483b88491122 0x213429685470b2a 0x199414e857911ce 0xfac01085151ffe)) (q (w 0xa7630584b28043 0x242a010c0210a2a 0x3ef21f5c67d045e 0x11cc26585d50b66) (w 0x1cb633e851d0a36 0x38543f1c67d045d 0x19f41a287e090d3 0xfae43483ea8fc3))) (q (q (w 0x193a434c4790841 0x7c107497d8712 0x3b46a68f14841f 0x26b441088010f7a) (w 0x18ac3d984dd0c32 0x26b626581130342 0x20b23bdc4910ef5 0x1f5a522c81f213a)) (q (w 0xdec5248a09186e 0x37a2573cc53184e 0xe147a74b998cfa 0x21cc65d80d90d12) (w 0x10845f48b991032 0x38ac70890750e6a 0x44c0d0862b0b2a 0x1e1c4b087910d46)))) (q (q (q (w 0x11d42398a130a62 0x146c26784cb0a3a 0x1702344c78f132e 0x1e45518d0f0142) (w 0x228240cc5d102fa 0x2e644534aa39e36 0x395c4734be98b2a 0x2fa60108be91c22)) (q (w 0x38444738e1915cd 0x1e4439381130342 0x284c28e878712c2 0x1e3c4cb851b0996) (w 0x4147a081a295cf 0x22420d1cae7104e 0x272643c89c91c46 0x2a8a573c36b0dcd))) (q (q (w 0x110a551c3f507f2 0x191c3158c57045e 0x1a62117c2cf00c6 0x12aa221c0d7019e) (w 0x2d5260ac51d0822 0x284c2558451099e 0x2d5600d851d0a36 0x25ca64ac6652051)) (q (w 0x315c19b49738cfa 0x35c1204337916e 0xfc22b85530e5e 0x24a419b88349977) (w 0x840fe862b1976 0x3d219bc4ab01a6 0x22dc40b888901f2 0x124c5ae4cbb906a))))) (q (q (q (q (w 0x12ac00d803b16aa 0x369408e8119094e 0x211433e845a96ab 0x424827484586a2) (w 0xd163f183449a1f 0x22223f1c5470cca 0x22421f5c54707d6 0x223c4134d4d8ada)) (q (w 0x847338d4d1b2b 0x15b43f2867d0ada 0x15b445387e307d6 0x19a47e6834487d7) (w 0x19a603187ea868b 0x225c416888f1215 0x1f8c3b1872c8fc7 0x19a4156867d1cce))) (q (q (w 0x1d8e1f583450042 0x1f8e010904b1a19 0x11f445586891359 0x258445780210ae6) (w 0x146c70c888f0f0e 0x265c28e84731426 0x1f8c45b88a70f1e 0x1d8c456888b0c1a)) (q (w 0x29021f5c3eb0cd2 0x1e1c49f8961066e 0x21e219bc56d0c1a 0x169c34946898ada) (w 0x17423984dd0baa 0x41d428e851b1426 0x25843c886c71c32 0x18343c789970f0e)))) (q (q (q (w 0xab433e863b0d12 0x44c01e80210c56 0xd141f587bf0ada 0x35c0678db080bb) (w 0x21fc120890b0c1a 0x7f41a2805d112e 0xfac089803d0042 0xcdc1c388b680bb)) (q (w 0x1e44388822f12ba 0x21cc456888b0c1a 0xfac089803d00ba 0x1762a39054807b) (w 0x38445be84cb185d 0x1c9c332861d0b2a 0x41543c789970f22 0x1752117c03d0c1a))) (q (q (w 0xa144cb83378432 0xda43068bb90f1e 0x199411785af043e 0x10f429e422f807a) (w 0x13e479843458882 0x41141668c9887d7 0x2fa444844418a8e 0x147428d84730996)) (q (w 0x24fc4b089970882 0xf430687870f1e 0x242a220c22f0ada 0x2f4a26ec897059a) (w 0x18343c382b70b36 0x110411784dd17ae 0x1d8e01e860d0f0e 0x36e226ec4dd0f0d)))))) (q (q (q (q (q (w 0xcb440b84f91d66 0x166c16880cb063e 0x1a8c3c382b713be 0x14b47b2860d0f22) (w 0x1dec252459b8042 0x41dc28e8a13081e 0x166c44c88a11122 0x165426e8d51034a)) (q (w 0x24fc4b089970ec6 0x1efc30687870f1e 0x166e220822f007a 0x21c44448e3910fd) (w 0x1104117803d0b36 0x12442a58692807b 0xdd46be8588845f 0x152e661811c8883))) (q (q (w 0x36522cdc66512f5 0x8445388e712e6 0x1a4e2b6859b1122 0x3dbc2da84611495) (w 0x38445be85430bd2 0x199430e81bb204e 0x151c01090550ec7 0x15b422088e68ef7)) (q (w 0x224401e877b0d26 0x223c41644418ada 0x1a4e456890b12e6 0x1a4c1c887e1116d) (w 0x2862349c2cf0042 0xab422d872d06d2 0x313c450889706a2 0x18ac2cd86931116)))) (q (q (q (w 0x166e220803d0042 0x183441688ef0f0d 0x1902349c665196e 0xeec28d831f0996) (w 0x2f52396c71d0eba 0xda4811872d11de 0x19943b18693043e 0x1d8e16780210c3a)) (q (w 0x2f4a26ec4dd0c19 0x1d8c26e8d6f1c72 0x166c220803d0042 0x1f747158bd689bb) (w 0x137601e802109ba 0x2d52349c2cf0d25 0xb344aa89570d7a 0x240c349890b06ea))) (q (q (w 0x1cb2349c2cf0c56 0x199410f83691c92 0x15f45aa472d8c3a 0x3a944aa89570d7a) (w 0x2d523b1c3750e56 0x1e3c363893f132e 0x1dee30687910f0e 0x1a4c3968763122a)) (q (w 0x1dea349c2cf0c56 0x166c26e86931132 0xf4167862b0882 0x110655788ac807b) (w 0x118c76b84f50919 0x19f45cc8efb0b9e 0x229a26ec595055a 0x13742cdc8ad0ada))))) (q (q (q (q (w 0xf4010851520aa 0x343226ec515053a 0x41c43b8d9d055a 0x1a4e25e81e91ec2) (w 0x1cb681b82971a6d 0x1a4c03188451a19 0x34f4010803d09ba 0x137601e802109ba)) (q (w 0x406a349c00f07cd 0xd846358543049e 0x38444c989a909f2 0xd862ca86050cca) (w 0x147423988191cf5 0x281c5228997050a 0xcb455e87870f1e 0x34922a1c87f0c1a))) (q (q (w 0x265c61b8c55045e 0x1e3c503893f12c2 0x237c306832d0f0e 0x41dc2a1856d1392) (w 0x8be31d81130342 0x284c2078e9519f9 0x265c83b851b0a3a 0x18343c3878f127e)) (q (w 0x684315856d1206 0x68c30645438226 0x8bc2a1880709f2 0xd8431d859505d2) (w 0xf426e83b720aa 0x21fa0d1c5150042 0x15b43f2422f8d12 0x12ca26ec7eb06c3)))) (q (q (q (w 0x68e28a860b0346 0x294c78881e10419 0x68c0dd8f170692 0x68e01e802120aa) (w 0x68c79590a117a5 0x68c69e8021007a 0x361a010c03d0042 0xf630687910d8e)) (q (w 0x68e7ee83931fb5 0x2cbc1a4c5db1241 0x14a22a1c961127e 0x125456a4689830a) (w 0x1f864e787f48ef7 0x1f8e7708cfb0d2d 0x41b240cc0fb0ef1 0x10042554845819e))) (q (q (w 0x13ac61d8f7492e7 0x15b446c897b8cf6 0x264e82a884d0042 0xab45cc8dd31fa1) (w 0x26a645485951bce 0x41524d6c56d11b1 0x264c475884d12f6 0x2ae42ae49938042)) (q (w 0xdd40cd49c98ab6 0x23a42b988d8939f 0x29162578a198042 0x2abe5298ba31819) (w 0x2ae64238af90d2d 0x40dc396848120ad 0x1cb633d84eb1576 0x2af60f486071bdd))))))))) (q (q (q (q (q (q (q (q (w 0x18a56acab90ddd 0x264c3968993148a 0x2182396ccf31432 0x8446c80210af2) (w 0x844d4872c9433 0x16ec78f8d6a9353 0x3c9c5e186610c72 0x187429685a10a7e)) (q (w 0xea61d482310c06 0xcb4404818107d5 0x20a41d481a505a2 0x264c51782b71082) (w 0x60611880210e5a 0x1a8c0c0905b1125 0x18347ef87910e22 0x84031887b064e))) (q (q (w 0x264c396852d1eca 0x1cb450c89a91ade 0x15944c940219326 0x16547fe903c8303) (w 0x294c33d852d1eea 0x604275872d1326 0x842758e0f0042 0x19f445940218e5a)) (q (w 0x401c46d41818cea 0x15c444843a991ba 0x15967c9886487d7 0x15c42d0c57711ed) (w 0x24e22b2c5650c73 0xea2396c0590802 0x3db443543a98aca 0x264e2b488fc8acb)))) (q (q (q (w 0x34ba4d4c51310dd 0x100a50cc5891b12 0x1b1c4ca44038042 0x39524cac11d0d7a) (w 0x13ea517c8e30042 0x39dc1dd4a4596c6 0x34a597d04d15f3 0x2cbe59786971b12)) (q (w 0x151c4ee80691329 0x15943b18856932b 0x30045974565859e 0x1c7435e811d0076) (w 0x22441ba872b1d0a 0x265446f88070fca 0x212c010862b0aca 0x12c403183190f7e))) (q (q (w 0x40da2b2c6750752 0x40b42d885b31f96 0x1f9c449806906ea 0xc642b288d910c2) (w 0x19d41d484b100c6 0xda481645658806 0x224c2d7821f00d2 0x23644308a3f0fce)) (q (w 0x40e23b1c6750632 0x1b1436387250ece 0x239c4508069023a 0x1d8c2898f831352) (w 0x212c18c87bf0aca 0x8433a84b100c6 0x18a2b2c3a90806 0x19d44f487638962))))) (q (q (q (q (w 0x100e1d484030aca 0x15960108a2f095a 0x265630d837f0c99 0x32342ad859f046d) (w 0x39a42f786230c4a 0xe7433885af1a56 0x28be0c8852893d3 0x344251fc0fb1729)) (q (w 0x3444457478b8f16 0x27f43254b2f9102 0x2d8e2d88bb296ab 0x3d0a5cac20507a5) (w 0x74c63d4b998cea 0x2e8e2c58d1083a7 0x20425e1c68111e5 0x2d4c57a481186e6))) (q (q (w 0x2d4e2ae85610b62 0x33c06b81d305dd 0x10405341d3856e 0x4940b889b908de) (w 0x156c02881f4814f 0xd041534be98aba 0x2e3c5ad89a5181b 0x2a965528632934b)) (q (w 0x1912617c0510609 0x1fc261dc59d06aa 0x2fbc5fb4c4f895e 0x2fdc03183a897ef) (w 0x2fde33f8bef0753 0xd440e08f2d07a9 0x13ac6914c55989a 0x2b925fbc67f17ee)))) (q (q (q (w 0x31542f78bef0c6e 0x13ac70784eb0cfe 0x19fc5f783a917ee 0x313464d8aae8753) (w 0xfe448383271be6 0x1946ea89390d7a 0x149461188e31236 0x6643e684eb0cfe)) (q (w 0x12b401085150fe2 0x18de2b488e2864f 0x385a193c3270751 0xc9a1d4c53f04a2) (w 0x139c3bd4327895e 0x2abe19d87068ef7 0x462572c33b1c15 0x2bc200dc11d0036))) (q (q (w 0xdc01c8cf71b9a 0x373c00d811d16ba 0xde4778f230d7a 0x1d7408e80ad0a39) (w 0x40c41df8e490d7a 0x2fde0cc80b897df 0xe525d9c5ff1765 0x144644435586aa)) (q (w 0xce480e40519d92 0x7145c48a649847 0x4e609c8364989b 0x315607f8e47025e) (w 0x1082635c31106c9 0x146c5098c7b899a 0xa2614487429933 0x2ee43068d7904bd)))))) (q (q (q (q (q (w 0xaf401c86cc9937 0xbb4178801b023a 0x1c4460386c71936 0x46201cc60d0f22) (w 0x1a0c5c54cb78196 0x33de196815a9987 0x31b267dce1b16fd 0x8ac0f7843304fe)) (q (w 0x3496197815a8867 0x11d423c8cfd1505 0x2edc5368a091262 0x12ac53b87ab06f6) (w 0x36741518f189263 0x17745d1854494db 0xcbc16c82d3034a 0x108c21e8d449747))) (q (q (w 0x264615b8990887b 0x844577807710ed 0x248225ec4bd03d2 0x1af44f8893f12d2) (w 0x21de06a81190d7e 0x1742446c32f1119 0x12fc28d45a58b4a 0x128c1fa86a0897f)) (q (w 0x342348d6907e6 0x3040278af50846 0x10ec37440c5818a 0x18743328b7c88d3) (w 0x102e22f840a8ba3 0xbb2350c3691b41 0x400c26d46e9939a 0x1cde39b80d512d3)))) (q (q (q (w 0x273615b832f19ad 0x2bbe1608acb05c1 0x3d6417e8b95157d 0x27bc1ed4b958582) (w 0x334c2514d3787aa 0x1822669c4cb09ae 0x41047194d458bba 0x16bc2f786230c4a)) (q (w 0x2dd26a6c66f1b3e 0x2eae1608bab009a 0x2d726b7c0cf0d19 0xba43df8c0712ba) (w 0x27c44a38f049af3 0x14d46a889009afb 0x18d40d2858b0c76 0x251c26b833b1afa))) (q (q (w 0x41a229ac60d0f12 0x239a6d8c0cf0356 0x343c7cc4dcd8ae2 0x379e2b489009ba7) (w 0x33bc7ad4de991ce 0x144408b8b970196 0x26ec3b383f50d8e 0x37be160847d1a32)) (q (w 0x144402180c50ead 0x8dc14a8b970426 0xb047b184ad11ea 0x316450888903d2) (w 0x39c3ab806f1e11 0x314118830d1ef6 0x7a44738def0fa2 0x22844448abd1e5a))))) (q (q (q (q (w 0x1f42062c4ad11ea 0x1540328213055e 0x239c45081e9018a 0xa5618188f4818b) (w 0xa442c784150a6d 0x1af43b4894104be 0x29c437d811d0d7e 0x1a0c6ba88b70842)) (q (w 0xa5423a847915a2 0x23d448d88d5122a 0x1a0c45b425f863e 0xbbc0e88f54852b) (w 0x7f412f85e10a56 0x2aa408e86bd1282 0x284212fc8e71236 0x17743b0441580de))) (q (q (w 0x3052295c4d705de 0x14ac3878a77132e 0x38bc0e88cef102e 0x105412f80550426) (w 0xc7c3e88ad1055e 0x239c47a891b1552 0x24040d282db0fea 0x97e48d84ad0376)) (q (w 0x1d5c03781eb1e11 0x6e43e8825f13a6 0x242c6b080c5190e 0x12b447388f51bd2) (w 0x22240dd81b90366 0x31648d84b10fea 0x35d445b87351b1d 0x11d423c8ad10d06)))) (q (q (q (w 0x47436287250606 0x12b447388f500d2 0x246c46a89151552 0x21ba12fc86f063e) (w 0x1bfc3ab44158aee 0x8dc7ad8313163e 0x35a45cb8aef19de 0x105448081c50a5a)) (q (w 0x17fc47382db049e 0x1fd412f88a105ba 0x2cf447a425f9236 0x21ba12fc91b04be) (w 0x97c48582db9b9a 0x1056687830084bf 0x24046b485c31ab5 0x21bc25085771552))) (q (q (w 0x14ae25688f511ce 0x178611b82c305c1 0x24040e08d690b66 0x239c25688f50aee) (w 0xb6c485852b10de 0x14ae1fb893885b7 0xc0a37dc47914b1 0x94c06e430380d2)) (q (w 0xb6a06ec22b048e 0x222425880c504be 0xcbc6be40c59236 0x3c7440b84f9123a) (w 0xcbc779425f8996 0x28462b8890a85b7 0x71c1298a599ab6 0xb3c01784a1039a))))))) (q (q (q (q (q (q (w 0x239a577c86f11ce 0x357a52cc25314b2 0x1cc4063893907ea 0x308409b84c70eae) (w 0xb3c6e6890b021e 0x1fd4473806911ea 0x1a445b8f1d102e 0xfb40a987f511ce)) (q (w 0x296424d849d0a72 0xb3c0e3824f04a2 0x3c7440b8aef095a 0x239c03481a5116e) (w 0x2842063c86f0fea 0x125429e85972012 0xfc447384a3130e 0x97c35f811c826f))) (q (q (w 0x239c03488f5026e 0x2bbc25680c70fea 0x2c4c43781a5116e 0x2ca063c86f11ce) (w 0x2ce0c780bb08ca 0x91c06e8c210b9d 0x139c27b868304a6 0x35419d8ef2826f)) (q (w 0x72448e8137102e 0x12b416781a50806 0x21bc3fa88e700d2 0x18c5084137818e) (w 0x27c416c833b123a 0xb3c06a811f0d7e 0x47212fc7f500d2 0x35a2201ca5f15ae)))) (q (q (q (w 0x13dc29cca111842 0x4dc12f881709ce 0x239c25688f5034a 0x125429c413790de) (w 0x14e6473886f0946 0x1a0c5b1848d0bad 0x24e44858d6107ea 0x9440aa818f1dc6)) (q (w 0x38ec29d8247049e 0x239c03488f50a72 0x14f2123c86f0fea 0x14e64c382518b2e) (w 0x31ca123c24707da 0x54c0aa84a3098a 0x8b4127800d0062 0x91c5e281c9039a))) (q (q (w 0xb3c0d2825f102e 0x2bbc47384ad10de 0x31e48d8137018e 0x31a09bc32f133d) (w 0x4da063c91b0962 0x7364508bcd056e 0x22da123c4b11235 0x97e18f832f1e76)) (q (w 0x97c52f89350df9 0x128c29d896b123a 0x97e0db85eb034a 0x24fc3d08b0d0c59) (w 0x22da262c6fd0d46 0x297c18f832f1e7a 0x14f448e858b098a 0x97c265849d09f2))))) (q (q (q (q (w 0x205c6f385e9034a 0xfe483380cb01aa 0xadc6b081a511ce 0x97e3fa86011142) (w 0x1fd40d282b720cd 0x10547d882fc898b 0x14ee23a89ba882b 0x76c398ca230239)) (q (w 0x9942aa493580b6 0x1c3437485df0eda 0x76467c83711646 0x97e12f860e8aab) (w 0x246c0638247052a 0x1c3606786e08dd3 0x464177801b1d6a 0x343a3b6c2b70806))) (q (q (w 0x22840f48f631b3a 0x2354792890b0eda 0xcbc49f894103fa 0x9841428901034a) (w 0x2b441978da10782 0x1c0c4f886c50e3e 0x1ba43fa825f0dfa 0x246c06280c7048e)) (q (w 0x79c52b87568edb 0xad41968301102e 0x10524b5c2d505b2 0x1d5c16881e7056a) (w 0x205c48e8a57065e 0x18044b580d512be 0xcbc5684415834a 0x343c20a496b94be)))) (q (q (q (w 0x10560d2896b1142 0x247440b84f902c5 0x58e18f832f065a 0xbf40f48f251215) (w 0x36f40b182d1056a 0x25ac45086011e32 0x105401581b5005e 0x97c0d289010eda)) (q (w 0x31c12386e90fea 0x34420b1c91b018a 0x8fc568806b0692 0x1a343f186a91a0e) (w 0x6c0678eb50dc2 0xadc1778119023a 0x1b1437e893f1282 0x98435187a10e06))) (q (q (w 0x27c438f83bb0782 0x1fd446a891514be 0x1ba412f81fd034a 0x6dc6e988a1048e) (w 0x3140638163037a 0x35c805406b9236 0x24d48338555019e 0x97e47382b707f2)) (q (w 0xcbc48e80631216 0x6dc6e988a100d6 0x24543748163037a 0xb3c48d81a511aa) (w 0x31412387f5018e 0x2f3412f8a2080d7 0x18c48583191142 0x69446a891512be)))))) (q (q (q (q (q (w 0x36ca0b1c7f5059e 0x22dc4bc825f9efe 0x91c48d862b02c6 0x7447a84163906a) (w 0x24e454d805500ca 0x239c554890b07f2 0x1fd430786011142 0x26bc4ad43498d06)) (q (w 0x24e220ac1371b42 0x73c551868d9bba 0x3b3411c8dbd1686 0x35c348841506d2) (w 0x239c8308cb1019e 0x235448a81cd05d2 0x20d43fa82cf034a 0x24741a488b7065e))) (q (q (w 0x31c48d81631652 0x2aac38140c7848e 0x69419682d902c7 0xa5418c41cd81aa) (w 0x131445041cd839a 0x205c3fa80d5039a 0x314123806b018e 0x16c08e406b9236)) (q (w 0x31e7ec8cda818b 0x13dc27380b3001d 0x13dc273800e8167 0x91411f8a06839b) (w 0x247427c8154848b 0x73c18f83390056 0x32ec07a817914be 0x8e445b81a5102e)))) (q (q (q (w 0xbb41778b69106a 0x91e1b4895c81eb 0xd264e981e70ead 0x21ba20acabd2089) (w 0x18ec2bc852d1d26 0x14b442e44c591ce 0x1aa450f8fe08d53 0x1360268043009e)) (q (w 0x1312374d06310dd 0x1546ef404d809a 0x2bdc82281e9143e 0xcec16c404d809a) (w 0x256c16844c581aa 0x1e443c386a3127e 0x13403547038c1a 0x14746e1815e809b))) (q (q (w 0x2d6441a83690fa2 0x23d41568f3d07a6 0x35ec485476d9e96 0x34c50981e90036) (w 0xf2417d90030956 0x2ac3a147e3922a 0x1474509815f08a2 0x400c255811d182a)) (q (w 0x1f8c1e883691812 0xab47a588f50eda 0x1b1c17488d5122a 0x265c3c3893f0da2) (w 0x1a8c26288170f1e 0x2474444860d0f22 0x2d323a1c1a50042 0x205c3a1824f1ebe))))) (q (q (q (q (w 0x18343c886a3098a 0x694010891d1112 0x261c837862e8e87 0x38ec26585dd0196) (w 0x35f416882d90392 0x1e244a3831f049e 0x222430687910d46 0x7260d28021123a)) (q (w 0x1db60c78ab30fa1 0x132c276851b11e9 0x1db43c7899702aa 0x247435184c5102e) (w 0x1e4436381a50042 0x256c16a476d8c1a 0x387c0e4876d0196 0x1a8c49f874310de))) (q (q (w 0x222430687910f0e 0x181c7f041c9834a 0x36ac08c80cb1cb2 0x2b2c1a447438392) (w 0x6e479689f905f6 0x1340e487430366 0x2f4c035404d80d6 0x99c2a541c98376)) (q (w 0x24fc4ae82ef0693 0x1e1c06787110d8e 0x235430689df0f22 0xca45e581fd056e) (w 0x99c06780d70672 0x257417789c514be 0x235448a87110d46 0x368c15b8021123a)))) (q (q (q (w 0x22840e48889034a 0x1ac374806b009a 0x726831806a809b 0x18ba2a5c2b71119) (w 0x251c29987439a5e 0x14ce3c3893f0f12 0x14de31785d90a6d 0x1b9c36e90351e65)) (q (w 0xbb41b8836b05de 0x163c29985368bb3 0x1b1c38885d90666 0x1e244a387690f22) (w 0x159c3068787127e 0x14de1b88c9a8a67 0x24fc48a895b0a65 0x6ec480860d0f0e))) (q (q (w 0x13445b854b1112 0x6940358021123a 0xa420e4c1c910de 0x1b9c34b86f500ae) (w 0xf041dd82610dde 0x176649f895a8a67 0x1da6035860d0f0e 0xc7c19a8ca7102d)) (q (w 0x223444481c91142 0x8448e81a50ed2 0x281c035804d116e 0x1db6035804d116e) (w 0x239a20ac1bb0829 0x1b1c437811d00d2 0x1f8e035860d0f22 0x47448580551c5d)))))))) (q (q (q (q (q (q (w 0x6ec4808cef0ace 0x18343c886c70fc6 0x1da444688890582 0x22dc010891d034a) (w 0x724450806b009a 0xeec1b484148fc7 0x105630687910e4e 0x21bc02c88471695)) (q (w 0x4746348119082a 0x1b1c39388d5122a 0x247419a860d0f22 0x257e6358e46882b) (w 0x32dc6878757187a 0x1ba40d981b91de2 0xeec1b48415106a 0x1db43f18817066a))) (q (q (w 0x22843b4888d1112 0x1e4439386c70392 0x69402688b70c1a 0x1360358021123a) (w 0x6e461e8c550ead 0x8444487e10366 0x72602687f500d6 0x177411482450c5d)) (q (w 0x55c0e4888d0572 0x251c1db81a5122a 0x279450382610f12 0x1c9c1dd83691142) (w 0x8448e860d0f22 0x72602687f500d6 0x134420ac92313a1 0x1824485823f0876)))) (q (q (q (w 0x17742f18f370c5e 0x251c46a8915056a 0x18343c3893f0f12 0x28744af87568ed3) (w 0xb040d981b91a3a 0x31a43b4888d1112 0x22844f281c9106a 0xedc02687f5034a)) (q (w 0xeec13083690286 0x281c30687910e4e 0x1ac010891d066a 0x22240dd8bd28393) (w 0x8448e81a50a96 0x2d7a0e4c1c900d6 0x18343b4c78f132e 0x1ac0e486e88edb))) (q (q (w 0x1f8603c86e88393 0x265c2578d1911e9 0x1f8e473860d0f1e 0x23d23f0c7e10fa2) (w 0x1f8c3fa495f895e 0x22323f1c06b009a 0x222430687870bb2 0x8448e81a50372)) (q (w 0x287409445d980d6 0x3e6c477883492d7 0x18343c3812912f3 0x1f440c485d912d6) (w 0x205c3f080ed0fc6 0x1ac02687f50392 0x4a44bc8a1c8bb3 0x13345b547e381da))))) (q (q (q (q (w 0x14745098c790666 0x1f445908c690a36 0x5d40c488f5106a 0x63646a8915031a) (w 0x146c2658d4b12a1 0x3c3c3e8495182ae 0x281c5908237050a 0x554188831f049e)) (q (w 0x18343c88727029a 0x265c4a888351996 0xc4006860d0f1e 0x6343f1895f0056) (w 0x1e1c3c78727132e 0x1764437860d0f22 0x72440b80ed0fc2 0x8402687f5123a))) (q (q (w 0x2c740aa400d80d6 0x31f431d418d829a 0x228450e8bd3036e 0x7240de8bd28393) (w 0x13425787f48393 0xce419486d28bb3 0x25742b68a411356 0x25ac41a82b714be)) (q (w 0x1c440fe89151f36 0x1e1c49f87910d46 0xba40e447e18c1a 0x3d452f41c99742) (w 0x55c08288a1056e 0x4943f081bd0392 0x1a8c38881a5122a 0x62c07688e70f22)))) (q (q (q (w 0x4fc4448535102e 0x23d4010891d0c1a 0x34643e840f5916e 0x239c07a812900f2) (w 0x265c40b80ed0316 0x1834444878f0a6a 0x24742ec88f5027e 0x1343fa806b0042)) (q (w 0x1ac374800d116e 0x1a8c4a38ba2801b 0x2eca026c7910f12 0x1ae2968d611656) (w 0x23fc07ac5691211 0x19bc62441c991ca 0xa0614080a88a6b 0x2a522ecc30d0769))) (q (q (w 0x15a443e46e999b2 0x2ebc2f48f290fc3 0x221c43c876310fe 0x1f8e2448fee8ec7) (w 0x3b724a8c57110fd 0x12aa4afc481090e 0x24b43d48a43178e 0x25ae3b18e2d1552)) (q (w 0x25e62fe8b83021d 0x3ed24cfcb4d07ad 0x22124d7c18b17da 0x2d7c3fe49e58cda) (w 0x307c553875d1423 0x38b44b5887f103a 0x279444482ad1552 0x25ae44286830ec6)))))) (q (q (q (q (w 0x21543418aa912a1 0x24aa4a8c88512d6 0x122476e48fb91f6 0x2d6c14d8b4c92d7) (w 0x2876553817913cb 0x22147e4895110f1 0xa6c5d88fec92a3 0xb2e16580c89447)) (q (w 0x356a4dec1431379 0xa0252bce7d0b2e 0x16c348428188e2 0xc7c304447180c2) (w 0x3b240288af494b3 0x2a8e1178bdb152b 0x193a325c3750c95 0x19f4511464f86f6))) (q (q (w 0x2aae0508edc9447 0x33a256bd0050c99 0x1a147604aef8cca 0xac405d4b1d8562) (w 0x139c5694b1f832a 0x2c8e2738fae95a7 0x33f2594cb4d07a1 0x2cae39a83331cee)) (q (w 0xa645fe8b4d1591 0x2b263388c5a8533 0x3a7a59ec23d0071 0x31a41df83c106ee) (w 0x39f42cb844c96b3 0x392c13f8a4a96d3 0x1472525c61d0cb6 0x19945254b6b88ea)))) (q (q (q (w 0x2e8e23887389707 0x35ba5d9c3751b89 0x9248494bc581ae 0x8c530430d861a) (w 0x5ba011c1b903d2 0xb1c09883050092 0x108c22f85a4979b 0x33bc14b8cb920ae)) (q (w 0x16962ff810f0bee 0x2fb62b4856712dd 0x2ff657a84671999 0x2161f780850899) (w 0xdb61bb836d0d29 0x17ec18980e71879 0xb042968607092e 0x305607382e4889b))) (q (q (w 0x8dc0e0853f04ae 0x1134160852d03de 0x1134745885c889b 0x4629686070022) (w 0x125473e82510025 0x13c18283170bf6 0x8dc160855915ea 0x181c2968c8d1a9e)) (w 0x3178b62 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3456759802112509794809503356645026060241616900),(3,115465034386579483327250559),(4,1805979735667294212),(6,17047003262),(7,119860593524869),(8,1040457420286369939),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,18790686725),(16,2072697),(17,1040432131384615045),(20,8117414157133615939717),(25,69217054412140212074381445),(27,19949674348097532512665625),(28,299613528476544799992709480473),(30,66524010487833),(36,113260906021007),(38,113949707990238809494560788),(40,140203236565127),(43,153933305749511),(46,15301812327),(49,139103724535960),(53,9187550532427632853094),(66,8707854109071897665669),(70,41210530509533317509903960959219826808),(76,9961593115210722435078),(83,3854088676190388249236063426576521),(89,547227834528895546174341185669),(98,153936527040519),(99,74357461319984127709347991),(105,2801683),(110,1153061158020030629),(116,66497856775238581711151237),(117,815247201072816281),(122,1135033558256885833),(135,1121527164602957921),(138,235846922043400),(155,4611978786491584626724),(156,623979815212817127169307402387),(159,1008912431551160473),(163,11806335077677747380245),(173,4685909879624235917343),(176,5801467372029653294544076086067214),(177,169878103498777),(180,67405731727066671241920652),(192,141304223694912),(198,5111711971772587458231506138464396),(205,15238051006225121263671),(206,139103322087600),(207,9335160511064878538899),(208,548888),(209,8523265057398552051848),(215,51177428023221085793878941840464576518),(216,10773348923201055662084),(225,1062975419295572101),(228,138553902006396),(230,121509860581509),(233,51509734935509093791522633484526100501),(234,314468809206178739378416984084),(238,1697984061635018807),(239,10847144912193109417990),(257,8194826372417464354146006098804744),(263,1365185175439622160390),(268,23624032353),(271,140204712976574),(274,188024743403599),(276,311992928758686608703401328670),(279,126455917781044),(281,1261030437329993735),(282,103907405832217),(283,12483674284),(288,36573769426860688531464212),(290,66527768879149),(291,170437120548917),(296,125909249663172),(300,71635791567149200395419796),(303,1153060609539448989),(309,77077323026172059369865375),(314,77380661420849018577494191),(320,131402243891334),(324,17614096561584327188257083269163917359),(330,1157564758922084416),(332,544751954487231792268566470796),(334,15033630841),(339,12953534641),(357,7748474768760792842387),(358,227057674494007),(365,37781330178397317089099784),(381,104465886920854),(385,436893149219332121),(389,126035017979635242799349786),(390,12819341489),(395,8818584124654525800629),(396,17181909175),(398,1026919682361860148),(403,139103321989303),(411,1585407822296121441),(415,1441221704109490207),(418,125909249695949),(420,3813849425608767342576058227803715171034218500),(421,1139532766213562525),(426,1139516821416157343),(432,83571004727320),(435,1135011022027219100),(438,14352044306644888551455),(456,127002116825143),(458,106115691282591),(459,140200686117036),(468,8707894651362471116941),(473,76775866208404963610247316),(481,1148557009912447198),(485,15237582618116758192132),(486,9445746397714998100125),(494,80273342496835),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,124804368744580),(501,100062470783017),(505,125358017388676),(513,2213857015964125831176),(514,609136323133350497794323972231),(515,15436726471),(516,226507784724509),(517,126457864577158),(518,140204444541154),(522,56826647010265992593040693969094557740),(523,1585320400047890441),(524,1107989974488637606),(528,15053020595190753755202),(530,112709740839044),(532,123625283092458096472244228),(533,113809252466820),(534,139653010940062),(535,15237452008780970213426),(536,120406322233476),(537,127005875363990),(542,76775497444672370961154222),(543,1026943868463743049),(544,1035953271506673728),(545,15089733919008555704326),(547,17114800359),(548,32988905840665),(549,1108012517094187174),(556,1022653937483642268201379291206),(557,1153027620231151785),(558,139104932896988),(564,269902968640626434001976442908),(568,14647043593583743614985),(573,1585335794821341201),(577,77379554490089513927573649),(588,75566055071188231870718099),(604,1720444885033148487),(605,1891581668658733082),(606,1040432130579267737),(607,6510313542),(608,8264857501485405077600),(610,11363757328497979400217),(622,126454038732824),(637,76472675441731484377055377),(639,9445881521098727366875),(647,1153061706232332447),(648,130857387475110),(649,2089209),(657,119696643127111071534956573),(661,43435608449032),(663,15436906723),(665,3568500365629460897859111363821633588982595588),(666,1148544913673683120),(667,66524816007215),(668,1031445274705821844),(669,53331616145478),(673,15237582618666513997855),(677,4612230989720119058468),(678,22952075303),(682,3800344566895902867503),(683,8523260544995784310824),(687,1031423831812808851),(689,139101174472881),(690,16980410536),(703,227056332455986),(705,14094852773214035787855),(706,9408911458013143294111),(707,14020088513049668362285),(708,572024229798092855),(713,1639370194458083372),(717,126456723087424),(719,9445804942310728138925),(720,1035953265466482729),(722,41875732776545441840859784664675754081),(726,1648378493358686254),(734,1148557009912193183),(735,9445881507353221144751),(736,1144045712428351662),(738,85770027474972),(739,1148557009710751934),(741,262463237855265752723526688774),(744,140204712960188),(748,9371806280889344049310),(752,846776247426318484),(754,1878068121399869459),(772,563017031751532604),(788,1144052860663316666),(795,136347495751781),(796,126459138613289),(797,139653412798585),(798,35737684910105),(799,1950128462002315317),(805,14093884496544365289527),(807,1720444884026400799),(809,1157563659545428159),(814,1153061708313116862),(815,815249949449183366),(819,270246217768968212),(820,1139509671972618264),(822,17114800321),(827,1071983718732972166),(828,62870046294216368882516103),(835,118479379190005248588890142),(836,77379554490089513994674321),(837,572025875844087839),(838,53331213467673),(839,9408947493956987871391),(840,1787965337157812228),(841,8043730788922128744582),(842,1751958533056086060),(843,1823994134176776196),(844,1842008532686258180),(845,7748447747163028619411),(846,15385147558008749203476),(847,27649646684),(848,1441256892508151861),(849,3547445),(850,7674552683927042113669),(851,178283314408939000453610389508),(852,1040457421293019302),(854,3350799),(855,3481873),(856,13023761630398553096200),(858,1148544913740587177),(860,3318037),(861,3350805),(864,3449113),(866,3514649),(867,3547417),(870,262463237744553761983627837444),(871,3514655),(872,3547423),(873,17614339905927684190041041413173665798),(874,3219749),(875,3252517),(877,3350821),(879,3252519),(880,252559716987521837668862312452),(881,3350823),(882,3547433),(883,1769972931565568044),(884,4612172442925433061431),(885,1783483730447679532),(886,14499618272979467206722),(887,1819512527466643500),(888,1842030525603495980),(891,1176501089039917271056484411686916),(893,1585335794821341257),(895,1126035161940942995),(896,3121461),(897,66524480446500),(898,122113314269300151913250860),(899,270246217769000985),(901,4686022490505305563183),(902,16948995716527066676862577939511820292),(904,3547447),(905,14794766178158820032578),(906,1148557009710604447),(908,9408947493957323702462),(909,1040432131183337631),(915,3547457),(916,824250001945468991),(917,227064654323767),(918,56627600498695),(919,30830486416546749686530052),(920,247725469846413320),(921,3481929),(922,14942340130748496445506),(923,1002834798520928812165306195989),(924,14610298737421724516418),(925,80273342496875),(926,756685010740740136),(927,1026900988382969956),(928,80273342496840),(929,1711555883278630972),(930,864771401797632064),(931,1261037034399662085),(933,1540401501561085990),(934,188574768013374),(936,1134987379439861884),(937,51177306242105847302383458256748167174),(938,15237582618115550019588),(939,1143994578694602878),(941,819735405523927094),(944,563017030140919868),(945,136901278269492),(946,1035908187637710950),(948,207266331238429),(949,9408969986663605567636),(950,68727597703197),(951,32947139744644019507281964),(953,2990417),(956,684627416702812184),(957,140202430685341),(959,1008886589873487968),(960,11363487112520941248532),(961,810728206269186100),(962,657604719426961424),(965,13909408048607880814645),(966,2629913),(969,7084373967159050666048),(970,15301812265),(972,68725987041350),(973,51177427936563469212387987541813526534),(977,6567757048903082606739),(978,14093884495994609451063),(985,725163654659670032),(986,1153060608667033757),(991,1491011),(992,1117012568181407864),(997,12130544221903226470881691335905116169),(1003,144294679032498808326202026140991415001134),(1008,1026919677999783988),(1009,1153060606586519697),(1015,100615985537171),(1020,1148556458747240655),(1026,9150409303414520447096),(1032,2398324453952106733576),(1036,6678405983749633261592),(1042,711649014467035166),(1051,138003474841748),(1052,140200686035104),(1053,1148557006153965749),(1054,77379701933420670235254944),(1055,623989487800123290906336002184),(1056,1396151622304153631),(1057,1148557009710751925),(1058,3556974611),(1059,14942159953224739758086),(1060,69827109068855),(1061,140754468380829),(1062,15436415097),(1063,83572547723273),(1064,9408979015306290380975),(1065,9408852909568585629841),(1076,1010191112170163810792387452994),(1083,3800358077694650589209),(1089,22065294554938933353062420),(1094,4612230989719984816164),(1095,8523276319),(1101,1711436585125773371),(1106,9445602257235134111805),(1112,2251609936497483573855380341899308),(1117,76170776109298042581254292),(1119,1153052361860325581),(1121,1153061709319733421),(1123,1396185707164639263),(1124,846776247694762153),(1125,139104932503709),(1127,1116972980930379896),(1129,1031423831812767891),(1131,1148518522240204950),(1136,1720444884026400827),(1143,227053513662495),(1149,69827377479735),(1154,6752310062980900307046),(1159,136900472733736),(1161,119687567144360528807575596),(1163,1072075721353374567144484126761),(1167,1441187618913443871),(1168,188023401234505),(1169,188023401234511),(1170,436899743067701256),(1171,16980582583),(1172,210029673177198),(1173,210015244755006),(1174,1720444885032951839),(1175,6383316631413488566420),(1176,2576128492271235310037360770801692),(1177,122406174390860263425384454),(1178,3800358072196891090951),(1179,4697825300),(1180,4697825288),(1181,108313439240333),(1182,869294245831483545),(1183,3383639),(1184,3383607),(1185,154485544902694),(1186,279253417023709204),(1187,3416445),(1188,4612172460518827065373),(1189,563017030879158364),(1190,563017030409396301),(1191,130857387319462),(1192,106114952658996),(1193,463910895471460360),(1194,194072325636151),(1195,188574767497271),(1196,8302039248048467902494),(1197,2801715),(1198,170428463505461),(1199,1013429776953016372),(1200,3383679),(1201,4686035995257544867895),(1202,4686035998006122553373),(1203,11363464594523139842073),(1204,12840474159157208514588),(1205,8043721781721263382580),(1206,10268639304),(1207,8053653528),(1208,69827109068831),(1209,22952075271),(1210,9150310206077084893214),(1211,209461327659056),(1212,77380661416341023655182433),(1213,139103590686889),(1214,1720444884026253343),(1215,274854729019115366590001463342),(1216,869283249036984350),(1217,92369245175848),(1218,140204712886460),(1219,124809335308436),(1220,3137889),(1221,25703489616),(1222,9445881510652762488991),(1223,10268442696),(1224,279256165937225748),(1225,1117018059967357001),(1226,210015244214327),(1227,3514721),(1228,2892097),(1229,21542740048),(1230,3579028674008131797040),(1231,77378373754329416970010781),(1232,139103724937380),(1233,9408654724793481027741),(1234,9445746381770468884639),(1235,2892085),(1236,136900472979496),(1237,1540401500554412039),(1238,123153423327328),(1239,9445881489758954430617),(1240,176480810377236),(1241,1026943868463800416),(1242,869283249036443676),(1243,3800322047248498556969),(1244,57429843203460139597349006),(1245,6510215238),(1246,86321931657268),(1247,135802303979668),(1248,106115355779241),(1249,9335065917328211648672),(1250,1387138925356941332),(1251,756688860037414952),(1252,1108016365720846542),(1253,1153060608197492924),(1254,562985691710414901),(1255,15238051006225121288247),(1256,262470492037476332793191841836),(1257,12617949331),(1258,109413554888838),(1259,9445872513898734166197),(1260,1148524019664019609),(1261,3088693),(1262,1026904282823467032),(1263,544965795038658580),(1264,66524816064572),(1265,69827377504311),(1266,9445602257784890712221),(1267,279253417023741977),(1268,1148553160413421751),(1269,69823350890549),(1270,6198831172421740118044),(1271,105015844151461),(1272,3416373),(1273,7674624745369370738828),(1274,1071983718196240553),(1275,1148524020133937302),(1276,855784546259771542),(1277,140200551833772),(1278,3137857),(1279,17114833145),(1280,106114214822024),(1281,725165861937872926),(1282,3449209),(1283,66524816048176),(1284,210015244476478),(1285,1153060608801546448),(1286,9335052421375286984858),(1287,140204712927420),(1288,12987318561594747396148),(1289,23623114829),(1290,5903647236803349586055),(1291,27717001278),(1292,69825901109303),(1293,1153052358303129765),(1294,140750441668765),(1295,106114214838408),(1296,292768064666525749),(1297,139103590424753),(1298,115457101795687043277791276),(1299,1391681012522254396),(1300,14020097521897922011165),(1301,4686036011753104982076),(1302,11363649245956354228265),(1303,77379554490089513994657937),(1304,226503757905980),(1305,869298093920936096),(1306,571992890830938150),(1307,4612235510912603635741),(1308,5152286693895557650829802397114504),(1309,628941247145531512119742349454),(1310,127008962322565),(1311,125906229543045),(1312,27716411430),(1313,3449175),(1314,626467483461876802519519363217),(1315,12987079852120919916623),(1316,1441221704109391903),(1317,9445881522749001416924),(1318,126457663250575),(1319,188023401160723),(1320,9224480046622017282195),(1321,139100905971886),(1322,193522435891291),(1323,1040457422635385037),(1324,851249057238032476),(1325,3448902),(1326,4612235510914415722556),(1327,1387141674270367780),(1328,100617461989524),(1329,792726454156796037),(1330,125909249327237),(1331,1396149973036736550),(1332,8117450179332826775684),(1333,572024229395660862),(1334,7047480487808731439237),(1335,631424381885793091214239760504),(1336,292766964349345800),(1337,9224480046622017282231),(1338,314470321470415540720478142508),(1339,3514711),(1340,2810167),(1341,9297875169613139968124),(1342,1711437685778513980),(1343,1153027619761160349),(1344,436899745752399932),(1345,53332488634438),(1346,292766964819337247),(1347,4685765762786892619796),(1348,140753461969069),(1349,12618960093589497356324),(1350,153936527171609),(1351,315287711735259167),(1352,1788117073453924356),(1353,140204578291884),(1354,140203236565198),(1355,4612235516959917514800),(1356,45083668135974),(1357,38486598393894),(1358,1153052360383717552),(1359,2150098845719447346883892655210500),(1360,40136872370201),(1361,1148531166757724212),(1362,940911809890787226538344153148),(1363,1153027619291390109),(1364,17181909223),(1365,65893984251314717351600180),(1366,9445868003702573760684),(1367,562980193548083225),(1368,77077212197062438848536726),(1369,153934379556881),(1370,63473212927219888730776961222961381420),(1371,130855843790957),(1372,1002816059322052934992117514246),(1373,1153060607593193645),(1374,1040435979809628329),(1375,103366375415972),(1376,8117414157133750182035),(1377,62870636653085369849487502),(1378,1040433780048076967),(1379,1139547610896007344),(1380,1148544913472233662),(1381,106115557138606),(1382,103915996954781),(1383,9371594577066536345673),(1384,141303955308668),(1385,9224371956382669463709),(1386,381133864703174555897174829952797652434950),(1387,14094960859604891517006),(1388,62870636590033324993511560),(1389,756695457309204614),(1390,99517749108884),(1391,139104933036225),(1392,74959046177398833338679416),(1393,756683907134595081),(1394,11363757329598631878681),(1395,118780872779649556926545964),(1396,279253416017076232),(1397,62871706577752443885592712),(1398,7121298999746992791697),(1399,17114833101),(1400,1396151622304055327),(1401,9445881522749001547966),(1402,13826056326),(1403,1144039660952993913),(1404,122113314174702019548659741),(1405,1860056472005189694),(1406,170427993727014),(1407,812155164439587352626661474312),(1408,1157563659410440256),(1409,16980582631),(1410,66499000599473590939918484),(1411,544750442628953971534915158044),(1412,16710893640),(1413,3121222),(1414,22952239174),(1415,120960373522453),(1416,563017030140600349),(1417,1144039658133987369),(1418,139653278580777),(1419,139653278924926),(1420,1108009767241474203),(1421,1585320401323008073),(1422,1071986468787331217),(1423,7674714813513627435144),(1424,1441187618913329169),(1425,8080394567646874599564),(1426,76169411045732989051043988),(1427,138555176222816),(1428,7121298993149788815517),(1429,144295177675546342347365594925718141517869),(1430,1441220604597764125),(1431,114855037223830736656498795),(1432,140753461944496),(1433,22952075337),(1434,1153027619626934417),(1435,9445881489759759761553),(1436,1153060604975915181),(1437,7674633752569565028488),(1438,2454434025279855001543575337312281),(1439,628942455813101224312129699972),(1440,92369178107928),(1441,86871620378757),(1442,66497856833787026402869393),(1443,77077322904563873509220500),(1444,79167588868105),(1445,14905446628855839596585),(1446,106115557081245),(1447,1026924081684324520),(1448,9445746381770133455005),(1449,9076838540036118298790),(1450,1445725307562475582),(1451,1153027620231045280),(1452,53171655395067583412431608611286155295),(1453,1153027620096704671),(1454,19949194611137382822494212),(1455,193522435891229),(1456,1153027620096696465),(1457,1108012517295775942),(1458,9445872497404247711892),(1459,1153027620096893088),(1460,69219120722229034256801932),(1461,193520556695625),(1462,1387176309222187044),(1463,9445602263833748177041),(1464,170427993604115),(1465,84120760483881),(1466,1148524020133937318),(1467,66497856896837421320347796),(1468,126451957956649),(1469,15436029993),(1470,1153060609606852796),(1471,1108012517093875847),(1472,9445872482560035258516),(1473,1148557009710989532),(1474,77380661366797577248817318),(1475,124807187701924),(1476,124806717800596),(1477,1153027619761332384),(1478,1040432131183132807),(1479,1153027619627049120),(1480,549700692145356836058130727057),(1481,9298023808193663434908),(1482,77380329122719726250139817),(1483,1108016912255041711),(1484,1139547610426417249),(1485,572017630178164784),(1486,1040435979809603759),(1487,1040435979809628310),(1488,100066162565253),(1489,2150158270771006149771421596925961),(1490,8301827554674377588872),(1491,66497856797758229383905413),(1492,572024228388806687),(1493,1148524020133961863),(1494,1148553160883183793),(1495,16980582646),(1496,139101174472878),(1497,11806488200064608313361),(1498,1720444885033402430),(1499,1720444885033033759),(1500,66524816064560),(1501,9297978754048064987190),(1502,9445881518899099844780),(1503,1130533264211607716),(1504,5192923327529778987905855465693365),(1505,1157563659410440288),(1506,14499438108649850052614),(1507,126455917371444),(1508,1153061708178972848),(1509,421967749342159459622661963987299036446724),(1510,40877939517238254298639882952757133456),(1511,1396151622304178207),(1512,815249400431542405),(1513,139653278580857),(1514,125354929758238),(1515,125356540370998),(1516,819741998432395327),(1517,125356406153268),(1518,138553766936697),(1519,140203236155558),(1520,4612230989720118878237),(1521,6752319063033396625460),(1522,77380661335271279808610473),(1523,17614096554156082120668585983862038572),(1524,74357719596934550942761128),(1525,1153060608666992797),(1526,6913040408),(1527,3578961118363983749137),(1528,1153060609606402205),(1529,6493974569610130817105),(1530,103366241173637),(1531,68009752068149049088393352),(1532,564567155771003225575670390932),(1533,9445881522749001416894),(1534,9408965512752000385158),(1535,869298093987987519),(1536,1261030437598470149),(1537,9150598493085333971064),(1538,572025878663102526),(1539,170428463505427),(1540,869299739899117598),(1541,1540401501561143351),(1542,106115557138609),(1543,846783026726185151529126215684),(1544,193520556793885),(1545,1026918033095172228),(1546,846776247694688403),(1547,725166955476254736),(1548,572025878662840349),(1549,1135033558257049673),(1550,981897982156210240),(1551,27716804663),(1553,11363757328498919055401),(1554,9408708775685859303581),(1555,210015244214303),(1556,210560637722650),(1557,208924121587772),(1558,2576128490155799620174094440783916),(1559,74356280566225577106915463),(1560,208915598762076),(1561,1711436584052031547),(1562,115464222261428487545389103),(1563,210015244132399),(1564,572025878662783005),(1565,1153060607593291949),(1566,103366375415956),(1567,17614238560735380151456110419145769004),(1568,1139542110049312935),(1569,11252991316006586122306),(1570,1711436584052072507),(1571,8120377364),(1572,1153061707843240112),(1573,33551602663459632861003820),(1574,125906229297285),(1575,136354542321688),(1576,136905774383158),(1577,25636626539),(1579,141295700901952),(1580,157233451491359),(1582,1855586954687995935),(1583,136347495751721),(1584,14094897809210108289103),(1585,1441221708136063035),(1586,108312969494662),(1587,1261048030589820948),(1588,1441220604597854239),(1590,1071983717189468310),(1591,1148555359436914878),(1592,9297974246605583335548),(1594,1720513058646966399),(1595,896320791733649543),(1597,1010196854899879905402200621122),(1598,1040437629076996246),(1599,8412706204991989383300),(1600,7637744768021773295756),(1601,269902968788186869195566759980),(1602,571995639274446879),(1603,53331213099025),(1604,140203236565158),(1605,123323420585954960200024130),(1606,127008761110703),(1607,9445602263833748308143),(1608,176480140083262),(1609,9150287690829337731133),(1610,9408979010358151995549),(1611,572024227247931452),(1612,123323420671528301392150594),(1614,136347495735337),(1615,136354743648297),(1616,15238731167973737021567),(1617,194072326029374),(1618,9335115471767049961629),(1620,106115154485405),(1621,1139547059999326328),(1622,1117019159478968361),(1623,122113314269300151913250857),(1624,4899151879),(1625,1153027619290603581),(1626,1076456528276422791),(1627,18791702553),(1628,1108012515215138985),(1630,1026920775497990185),(1631,572025878663102524),(1632,1860180168674123855),(1633,1121502422369738912),(1634,77380661402830224773333190),(1635,1153060605781074077),(1636,25300836444),(1639,9445602263833278390417),(1640,3579028678404768735252),(1641,63475837468670134038831197),(1642,9445602259978007330832),(1643,292768064666525746),(1645,74357461319984127709347974),(1646,1035953271506206761),(1647,69823350890544),(1648,572024230268117084),(1649,210015244755054),(1650,77380661402830223229313169),(1651,66498484090639526938181777),(1653,7674633752569565028492),(1654,9445881521099733590175),(1655,99517749117085),(1656,63475505413779753958277267),(1657,15302197369),(1658,130307430326404),(1659,4685909879623765975069),(1660,11437445232199360462895),(1661,74357461126311749398634631),(1662,2515281262251981717995589676318748),(1663,7084310912915574169664),(1664,8120967260),(1665,1026913084218744856),(1666,7674638256168252850309),(1667,1441187618913361937),(1668,9076667379610442653865),(1669,125354795540508),(1670,125357211459648),(1672,14020088513050138124341),(1673,14966907014),(1674,981886983952621719),(1675,8120967248),(1676,193520556646417),(1677,9335065917328211574932),(1678,103366241173657),(1679,6198822165229935296552),(1680,1139548160517742812),(1681,1153060609606852828),(1682,4686035998006323879967),(1683,995365345026359356),(1684,123153423269929),(1685,140203236270257),(1686,1153047412648550576),(1687,2801787),(1688,6510313554),(1689,53331213467665),(1690,563003285909954620),(1691,9445602263833949544608),(1692,139101174423712),(1693,57430433512784046031290513),(1694,127008962437289),(1695,126455112474664),(1696,8255184988),(1697,68725987049532),(1698,563016480049299507),(1699,8412530547011919970436),(1700,62870636653085369849487496),(1702,1148544913673797801),(1703,125909249466541),(1704,129757876101284),(1705,227064654643327),(1706,8781713153955353460868),(1707,58337533764408135539343493),(1708,5903665252851260727429),(1709,129757876101316),(1710,6752265023136403062824),(1711,9187519006128649724039),(1712,136905774579814),(1713,140204712665245),(1714,1130473331968671806),(1715,633901773380063927714825642046),(1716,1121527164602982497),(1717,1008926177124515936),(1718,1148557009912316094),(1720,1035925232349929606),(1721,6510313563),(1722,8389402715),(1723,991299),(1724,93694038664112275101630468),(1725,32040334654432609967423492),(1726,15385147558008749203492),(1727,66524614680629),(1728,9224480049372071608498),(1729,572025875844030490),(1730,16980025501),(1731,153935184896025),(1732,188574767521847),(1733,1139547609687924917),(1734,1153061707238989983),(1735,122113314174702019414515753),(1736,27717591122),(1737,3375225),(1738,86869942009911),(1739,3448953),(1740,5679327248739455240542899692257284),(1741,9335065933273747398801),(1742,96768366002309),(1743,1153061709118496990),(1744,1441220604597878837),(1746,2801731),(1747,9445881514501254799550),(1748,1153061707440578750),(1750,8449626707038980866180),(1751,16644243553),(1752,454892702174224403),(1753,1153060609606557853),(1754,106114214838436),(1755,1153061706232479903),(1756,1139548160517439645),(1757,9445872513899807908013),(1759,1107986124788383891),(1760,77379554490089513994674333),(1762,1441187619047546897),(1763,123160269267102),(1764,1720444885033033783),(1765,1441187618577842207),(1766,139646433288233),(1767,292764214429392915),(1768,139103590695076),(1770,153936527040529),(1771,1387141674270367764),(1772,9408965508355497320620),(1773,7121289985950399848601),(1775,8120377352),(1776,9445746397715199426717),(1777,66498041337256560517398676),(1778,68010194790009567702106260),(1779,1144039658134233161),(1781,572025880273494071),(1782,1040432131183288470),(1784,127008962543780),(1786,9408852908469007302810),(1787,1153061706366836926),(1788,1396185707835744306),(1789,1396185707835744309),(1790,11363757335096190189604),(1791,572017632325795902),(1792,4685936905620382212137),(1793,108314043498660),(1794,16712122561),(1795,7563957791726800871560),(1796,140753327743152),(1798,1040432130579267720),(1799,1139536614907412668),(1800,140204712960220),(1801,1148524020133838998),(1806,13826056329),(1807,98967322140813),(1808,125909249401001),(1810,125909249327253),(1811,188037292548134),(1812,9408654726441876037777),(1816,1040435979809603750),(1819,140203236311206),(1820,1040401341031653431),(1822,8707903660211597377704),(1823,1108016365720846471),(1824,1040457421293019305),(1825,100617461989533),(1826,981897982155882520),(1827,99516138307731),(1828,27716468791),(1829,9445872513898734149806),(1830,14020088513049064284205),(1831,74357719596934551949320338),(1832,15385147558008279416877),(1833,1697902143186812935),(1835,1720563082667237431),(1836,9372053975570247237780),(1837,1711436585125765173),(1838,22951895113),(1839,193536998514761),(1840,563017030140698653),(1841,56629747982344),(1842,56629748113433),(1844,9445881521099197178046),(1845,99517749076101),(1846,16711688375),(1847,1116971880478351369),(1848,100617461989529),(1849,1711437685778645084),(1850,869295345141883030),(1852,436899745752342559),(1854,125908712800453),(1855,1585320401322975249),(1856,77078319199902630703136940),(1857,1031430430090764457),(1858,69823686516791),(1859,1148524020133863584),(1860,74357756490422698361815174),(1861,9076838540037191942278),(1862,6752269527285920596103),(1863,123315119627687931564097602),(1864,207262639964215),(1866,22951977030),(1867,59847953106111429574983815),(1868,9187519004478375534743),(1869,11363464594523139940357),(1870,15089914069593136472110),(1872,1711437685778645052),(1873,3456759802610970293228846919682433648594984981),(1874,69826370871351),(1875,11807303351597028188180),(1876,227056064020553),(1877,517249969098023311461261407400700556984364),(1878,17614096554156082120614521895129235460),(1879,1387177408666705956),(1880,1720444884832018511),(1882,1540401500554076167),(1883,262474118076930293647676858374),(1884,810740298816233524),(1885,14905541226988472623148),(1886,170435509936181),(1887,1026926276277510208),(1889,1144019320927789214),(1890,207266465685566),(1891,69827377963070),(1892,140203236565190),(1893,130307430326419),(1894,14610298723676822274079),(1895,1153061709118496958),(1896,9445881521098123124919),(1897,1153061706232357023),(1898,76167972019532010070442038),(1900,4685720721840870236185),(1901,1013416031312847008),(1903,855784545655709831),(1904,14905446628856175190060),(1906,1135026966690889852),(1907,1035947774888738918),(1908,1153061707842977901),(1909,9445881489758484668569),(1910,125907236135081),(1911,8523220015354763010198),(1913,2213847999418284015624),(1914,981897982156013608),(1915,139105067114660),(1916,75264709109552351511199879),(1917,1139516820878991505),(1918,140200551743647),(1919,11806208975238779478053),(1920,14905446628856040955950),(1921,6198808639032118452264),(1923,188021991874567),(1924,92919873806472),(1925,1040457421158785193),(1926,66497856775238581576958099),(1927,53199193144132843315757192),(1928,12483698857),(1929,783720903834050715),(1931,1031427681043259561),(1932,105015642783903),(1934,2398315440155648008200),(1936,981897982155915292),(1940,139104932896994),(1942,106115691372716),(1943,1040432131384615062),(1945,10847144917140509089798),(1946,11438305440069153259539),(1947,1040435979809603753),(1948,1108010315655078054),(1951,8264965591174996852832),(1952,824254950418931862),(1954,11363685274753373192237),(1955,9445746397716005118112),(1956,9371594577064925274121),(1957,123708011634845),(1958,9408979012007419617439),(1961,9150409306713055330424),(1963,77380661434362018496241847),(1966,115461492395537950768619645),(1968,127005875314838),(1969,1121523313090568342),(1971,9150301217023463555192),(1972,1153052359846658182),(1973,9335065932173363380383),(1974,136900472274968),(1976,9408956492908697215096),(1977,9150337241971252297848),(1978,1139548160047980764),(1979,716156463525953590),(1980,9297920205609078169724),(1982,815247201408360596),(1984,9445746381770133381279),(1986,14093884496541143916583),(1987,9150657026134043983974),(1988,9408965512752537133215),(1989,9408956494009484279928),(1990,9076838540036319576233),(1991,9335183040058936885417),(1992,102265924141189),(1993,1026913080930017320),(1994,1148549312122773638),(1995,8744783610621226983590),(1996,9187302802008508194966),(1998,3579082725450198777904),(1999,20736843796),(2000,9076694401208206639236),(2001,1035927981732978822),(2002,139104933044453),(2003,51510140682738183577860897397419638814),(2004,16040648841),(2005,9445602257236141539471),(2006,824242854582845512),(2009,1121496371229933622),(2011,9076838540035581272207),(2012,16980582629),(2013,1026943870611431520),(2014,1153060607593291950),(2015,1153061706232504479),(2016,53198602834803988945272968),(2017,9445872497404247769248),(2018,13826056335),(2019,9445881522749001294014),(2023,169876224376840),(2025,1139547607807819828),(2026,837764099362381959),(2027,1117018059967111209),(2033,810740300024422452),(2034,1026919682362253364),(2035,53198971810221708677349513),(2036,119860593524808),(2037,135804451586196),(2040,83571004710936),(2041,125354527105048),(2042,125359426052120),(2043,9408875428115404546150),(2044,36558191927280464109599749622318907532),(2045,34088551653384),(2048,1148557005885464733),(2049,2801755),(2054,512560070679870683213390626860),(2055,1148540514217484360),(2056,77077249176143169047486504),(2057,1139532215585407016),(2058,9445872502353862074536),(2059,153934379556871),(2060,2150158270771006118245676664365097),(2063,140204712976577),(2064,103374595022287392515481631),(2066,1153060607593136285),(2069,67103463518288104782012566),(2070,8781690544688220807176),(2071,5192910944804508034723052925460600),(2073,35738289102896),(2074,12618969216237137240071),(2075,1153060607593193646),(2077,122113314174702019078856733),(2079,124807321936022),(2083,1585320400316342301),(2084,1035953273654157408),(2086,1441221704109383721),(2088,1035953268822319128),(2089,15436030053),(2090,15436906617),(2092,124809201172684),(2093,1148544910854815913),(2094,990907379897245849),(2095,102266461061265),(2096,32988905807892),(2098,12617699060402448547844),(2100,238710573137821715),(2101,945892580172179107348673470508),(2102,1677885459),(2104,1026926273056210985),(2105,139104932913345),(2109,1441187617906696221),(2110,14094960859603549184078),(2111,207266465194039),(2113,2251609936497299083896645445173292),(2115,8117414157133615865989),(2117,67103020796430335752716433),(2118,512564606734553706001419346056),(2120,96723437632118461076832287),(2122,210029674094719),(2123,1040422781911310416),(2126,1860113651979329663),(2127,1387141674538803220),(2130,123707944009792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0439e8579119d 0xf8a226c1f3038a 0x11322acc54114ca 0x156472085c30632) (w 0x4418b856103e6 0x319429e86070a5a 0xc5c2b081f30ab2 0xc5e30380110a5a)) (q (w 0x7cc1f281c50ab1 0x44296855d0ab6 0x2e32008c3170c0e 0x235c1d94317820e) (w 0x14f21d9c2c115ba 0x8c4314444d9cfa 0x217616389ee8ab3 0x3ad240cc0e71031))) (q (q (w 0x1e1c49f87910e22 0x2e3606a811e93df 0x308621184270a19 0x315660090170d21) (w 0x216250ac1031429 0x28ba62dc8a91a9a 0x6444294a2f8916 0x6c01f8d7890a7)) (q (w 0x1c44748811905e2 0x30fa635c7910d8e 0x284c28d851d099a 0xbb479982ee987f) (w 0xee411f862e98e7 0x9b467143b98666 0x13a43e04c799256 0x19c47df4c9b89be)))) (q (q (q (w 0x16fe33985be994f 0x2062035c54700d5 0x8b46ab467381e6 0x3a60c480e89033) (w 0x366a464c34d1191 0x3ec62644f389e6 0x2b4e24a8ad2989b 0x331a65dc67d1f79)) (q (w 0x18144f44cc78cfa 0x332e2f38f8e93d3 0x312a019c0f70065 0x5dc5c84c4b8afa) (w 0x333633e90149723 0x10f24d2c6851349 0xfdc29d443d888a 0xa660c78298888b))) (q (q (w 0x41a229dcda51521 0x2f043224a91819e 0x10de21b8cfc8c8b 0x2fe2144c2230511) (w 0x181c5a94bc181f2 0xa2614487d696a7 0x225a3ebcc1b11c9 0x5525fcc8910ada)) (q (w 0x93e70f818d049e 0x6ec7418ac51b69 0x2cba66cc52d1a9e 0x188c27f4b2f8af6) (w 0x14046e044ff8cde 0x15bc4844ce989c6 0xe6199803899fb 0x1062687c9fb1779))))) (q (q (q (q (w 0xccc683441993f6 0x343e3028d0e9a0f 0x352e3038cb91ef9 0x17bc54982710ab9) (w 0x15b44064d4d8c06 0x15e44364d57900e 0x4443c4d6f91ca 0x4442a4d9b9122)) (q (w 0x366e6cd857910ae 0x1df6747877d15ad 0xce4750824314bd 0x1e244a387910d46) (w 0x2e4e1158b9295af 0x368e5db89fd067d 0x259a6d5cf2d05f9 0x3bc17349678676))) (q (q (w 0x137c2748fe89b7b 0xdec648833e89bf 0x37062298ce29923 0x150256bcad70c19) (w 0x370e0de83f1130e 0x27e46e9ce21046d 0xcbc4f049f9a07e 0x37a61978a069bbb)) (q (w 0x374e2fb82c71ba5 0x37be17f82c713f1 0x40aa6f9c02110d9 0x2392705c50902ea) (w 0x2f4270ac9090ae2 0x138c2644bd18582 0x270410641338266 0x24a2264c1bb1d06)))) (q (q (q (w 0x15408e44e38aa6 0x2d4e0f48b529c2f 0x1af436387671981 0x2f942cc83969c33) (w 0x2f2615686711792 0x2d6a5f2caf519b5 0x16bc4bc4cdb8d06 0x142432d49798cd6)) (q (w 0x40476a45098c46 0x196e1748e5917a2 0x2f725e8c4af027d 0x2f4425889191176) (w 0x144402582829177 0x157c5ee404b83e2 0x27120f8cd6f1ef2 0x31222afca5f0b96))) (q (q (w 0x22ec6b745cb8ce2 0x271625788f29177 0x364a139c2730565 0x7c409442b391de) (w 0x12c46b7891897a3 0x24640798bd09893 0x41725e8c1750962 0xfbe73583ef0bf2)) (q (w 0x20cc0a788ef18b9 0x17e60918a7b1a2a 0x1d7462ecd190f9d 0x20cc09488ef0312) (w 0xfbc2fc8bd103e2 0x13dc6248f7d0462 0x24644e288e501e6 0x3cc45d84270962)))))) (q (q (q (q (q (w 0x22ea0f8c4b11232 0xfbe258891901e6 0x17cc3bd8f891dc9 0x395c735891d0bda) (w 0x23bc4198bd114f6 0x3df40f8893f12c2 0x364c1f780f31892 0x35ba0f8c4b11232)) (q (w 0x14540f888b5027e 0x7c62588919138a 0x227c079865b1add 0xfbe258891903e2) (w 0x227c1f786070fad 0xfbe258891903e2 0xfbc4fd8b9d1835 0x2394258891919de))) (q (q (w 0x7c444f82c115ba 0x12c448c88bb01e6 0x5f450a41f181e6 0x68e0f481a287df) (w 0x20722fcc0691249 0xaf466b465b8a0e 0x24fc60548bb864a 0xaa482f49c59282)) (q (w 0x29ee1bd8a6a942b 0x2ece3d687271765 0x41342c385831569 0x1c9c4a3893f12c2) (w 0x184c3b3875f0eba 0xa2c4bb85868b07 0x27f463c49778666 0x265c6604bd1a09a)))) (q (q (q (w 0x3e72605c71d0e4a 0x372260dc33509ae 0xdd41dd4bb39766 0x7c0ef82029893) (w 0x278c08c8bd118c6 0x3d8a0efc0010dc6 0x77c42a82039d32 0x1cd439c8c0f08e2)) (q (w 0x34c28e84750842 0x1b1c3728a43132e 0x1eac26684d30e4e 0x338c67087ad0f52) (w 0x278c438810f0b4e 0x220420688890c26 0x1f6c43c876310ea 0x254443984ad10f6))) (q (q (w 0x39720efc5470c16 0x425c49587a91486 0x19ac79b888906d2 0x12b443d831903d2) (w 0xcda18ec31d0ec6 0x40cc72482850eba 0x19ac2d7897906d2 0xc7443889e31112)) (q (w 0x21cc256887b0ec6 0x17dc296860b12a2 0x77e258887903be 0x77c43f87e110f1) (w 0x1e0c3f787fc863b 0xfc453581e709ae 0x374c77683690602 0x21ec7a08f991bde))))) (q (q (q (q (w 0xcde3b18613095a 0x6f43dc82af14c5 0x4244dd878308fa 0x12b443d83370216) (w 0x29ec26b8930866f 0x21c475c8337103a 0x144c44486130b12 0x1d8c43a8881178e)) (q (w 0x21cc256887b10f2 0x77c43f860b12a2 0x184c2c441df863a 0x17fc438888910fe) (w 0x1d8c0ef86010bfa 0x77e305895110e6 0x221218ec2451d41 0x338a19bc1df0c1a))) (q (q (w 0x25840f4894f0b4e 0x18c44383370f0e 0x1e1c4b08f5d0226 0x221c30381e9066e) (w 0x27ca19bc11300c6 0x15e442a4589810e 0x21e40ef8885066e 0x366c44243379112)) (q (w 0xba47f286e383be 0x1b960ef888503fa 0x22145f181bd17b5 0xcdc3ed84bd03be) (w 0x2f6a19bc6e510aa 0xcdc6f684331ba6 0x77c44286e510aa 0x12f60db84bc866f)))) (q (q (q (w 0x191c2a38bdf1209 0x70a372c1e9066e 0xa84126807b004e 0x6dc25e820d1c1a) (w 0x7a4720804f20b6 0x221419b86e517b6 0x22147f181c383be 0xba4371424d83be)) (q (w 0x70e0e1824d10fa 0x8be0ef822f1109 0x2f40ac41c38386 0x6c6bd4097812e) (w 0x145c21c862c817b 0x34c05e424d89a6 0xdc434a40bd8956 0x12e625c897e866f))) (q (q (w 0x221442a857910f1 0x1cac43844bd83be 0x77c4428d930386 0x183460f87868c5b) (w 0x70c438862d10fe 0x25aa316c1df110a 0x13344bf4695890a 0x2214680887a8dc7)) (q (w 0x34c5ae46e583be 0x377c08c801b13de 0x1b1c49f86e509ae 0x1f6c30687910f0e) (w 0x221c0e1887110ea 0x21ec0ef88850042 0x2e40448aaa8dcb 0x5d415780790176))))))) (q (q (q (q (q (q (w 0x11cc23e87b90ec7 0x21e468b84bd10f6 0x1b9431688890ef6 0x221c43d84d70ffa) (w 0x1e0e0ef88850042 0x21ca3f0c6711dd5 0x1e0c40e87e10566 0x222425e81c310e2)) (q (w 0x135c3fe86e50c5a 0x2214010888710f6 0x1a543b1478383be 0x18b444484bd0ef6) (w 0x265c73f87b91422 0x183473c878f103a 0x8444381c310e2 0x1b9443d81df110a))) (q (q (w 0x3ba44a546958f06 0x34c42b685db10fe 0x222425e82ad0ce2 0x221401088870c5a) (w 0x12f63c1887b03be 0x21e425e869510e5 0x1972316c4af097b 0x21c41b483730cb6)) (q (w 0x247a32dc4bd0386 0x1140fd40398072 0x21cc71c88708cbb 0x8bc0ef88850386) (w 0x17541428bb88d2b 0x13fc2d7895f0cb6 0x8bc34a88890cde 0x12f40ef888510e6)))) (q (q (q (w 0x16d45d685d48cb7 0x12f432d86850902 0x77c55188848d2b 0x8ba34ac8890d2a) (w 0x8be44486950c06 0x34b225cc4910971 0x223c4ac4695890e 0x15e442a82ad0d2a)) (q (w 0x196c342887917b6 0x21c40ef8885097a 0x1ee234ac22f0386 0x61c294848b1baa) (w 0x223c3c8881d0d8e 0x8bc0e188710c1a 0x77c44288790d2a 0x1a5625e865b0d0a))) (q (q (w 0x14b43138e211f19 0x20740c38b5a8dcb 0x184c304888f063e 0x1a5426584eb110e) (w 0x22140e18871045e 0x12f432d868503be 0x70c31687da8387 0x77e2358a4c8387)) (q (w 0x1a0c1ea8c0d07b1 0x288c5a782a6845f 0x282a25ec2ad06a2 0x8f4458462d8cf6) (w 0x28246138a130a3a 0x265c19f864f186e 0x1e1c3c7872712c2 0x193e1bd8bb90f22))))) (q (q (q (q (w 0x16fe2df8bb1141d 0x3d1a32dc8390385 0x344c56446958a06 0x2fa23b1cec900a2) (w 0x1e0e30185af0a5a 0x36ca3dccacb0385 0xd440e147db906e 0x1e4439380388fc3)) (q (w 0x39c46940398c1a 0x132410a80450ea2 0x6ec74189c1189a 0x1ff60108bdd0042) (w 0x353a40ec0e718e1 0xdfc18548558a5a 0xb9a185c61b057a 0x3f0a30dcb871c4a))) (q (q (w 0x21c61a88b81093e 0x244a2c2c5af0b09 0x1ae406d8c0706e2 0x7c0d886d90dae) (w 0x2d3414c8f0e8d73 0x36244ad8cd68533 0x21ce2738b048db3 0x2d3243ac4b10fd1)) (q (w 0x5260bb81491a76 0x238a1cfc39f1699 0x1dac0e148798042 0x21ee4f28aa68ed7) (w 0x135c40380f91bc5 0x360c535812b0996 0x21c446c88e50c26 0x20e44738369095a)))) (q (q (q (w 0x2e3c1178395104e 0x12aa117c8910d06 0x330c11748398aa6 0x184c515422f8386) (w 0x308c1268c8290fb 0x1d741fe84910c5e 0x2a6c54c87970dfa 0xadc46f88b91482)) (q (w 0x2d6a43fc1d70c26 0x1a2c413887f063e 0x1a0c46e81d70ad6 0x217c1178e6d1122) (w 0x21fe1b488fa8d17 0x1a2e3418aa90d15 0x239a035c5af00d5 0x1a2e34588818a26))) (q (q (w 0x144c1ec887f11cd 0x2244341868b055a 0x1c1c403468b9cda 0xab41ed831f06ae) (w 0x118c7f448858d06 0x139427a85cf0bae 0x15946668a230b2a 0x239444288878d06)) (q (w 0x8bc73688910d16 0x308c3808e4c845f 0x2216305896e8d17 0x2242117cb09045e) (w 0xcec6eb88898632 0x7ea458c0d50d06 0x8341e9804504ee 0xb4c0d2831f1402)))))) (q (q (q (q (q (w 0x41cc44882b705aa 0x1a0c45888e5124e 0x58e0b180d5055a 0x23ea458c68304bd) (w 0x144c44888e7070e 0x209c45888e50632 0x1a0c0b1880702f2 0x201c0c7884e82c7)) (q (w 0x27c43628967023a 0x75c17787090e1e 0x2aa446e8889056e 0x8bc0b1885f0d06) (w 0x15ac46d48898962 0x8bc0b188869163 0x12c43f2888911ca 0x34c42ed8a6a82c7))) (q (q (w 0x221c2658d8a910f 0xd4425e83d306d2 0x5e46ca43518d06 0xc7c22d885e897b) (w 0x1b1c3b08cd51566 0x29ac3b38369070e 0x12f440384d716be 0x1a0c1a888e50c26)) (q (w 0x22421a8c4ad11b2 0xd463f283511cda 0x70c1a8866d11cd 0x58e258822f02c6) (w 0x3512099c5010265 0x8be4b3833b09ae 0x114401d80bd0e5d 0x35d4255851d1426)))) (q (q (q (w 0x1e3c4cb8787127e 0x1e44363801b023a 0x7e46b88f0e86a3 0x18344ed822e897b) (w 0x5c4237816e845f 0x179615d85e488df 0x1cbe022804305f5 0x377a444c2b117ed)) (q (w 0x213e3f2885f109e 0x68e0d181e91fcd 0x65c0cc8f61109d 0x24c619d84489227) (w 0x3cb422d494b8386 0x70c16088c91596 0x415222dce751262 0x3cb45ca82f90992))) (q (q (w 0x116c4a582c11192 0xc9c4728685109a 0xab40d142f98fca 0x201c17c884f1226) (w 0x68e0cb81930332 0x3d2c5b38235100d 0x1f943428b8b0386 0x68e28a898f0346)) (q (w 0x129a11ac61314b1 0x338c255824d0972 0x25844cb82f998f2 0x1e1c3c78947127e) (w 0x237c45c860d0f12 0x184c0d188d90a8e 0x116e69c88e511ce 0x116a25cc31f1831))))) (q (q (q (q (w 0x184c304445b8ce2 0x135c4f488e70993 0x29fc5b38807063e 0x236469c88e508b6) (w 0x30e4472445b8346 0x213e0c5880710f2 0x213e42789e911cd 0x347456583c51739)) (q (w 0x213c0e143c58582 0x23640b1845b078a 0x350458843c58346 0x236443c88e509ae) (w 0x213222dc18b100e 0x116c427c1c3027e 0x21e61e2884c88b7 0xd0c6e18fad13f1))) (q (q (w 0x132c26b880701da 0xf4418f9055197e 0x239474388e7055a 0x320c75543439a72) (w 0x113c26680938126 0x4ac24c851b02ba 0x1d043e180c9093a 0x9c21e82f7010e)) (q (w 0x17d46da825b042a 0x6dc77685990bde 0x414c2168dd31c42 0x265c746824d20aa) (w 0x3b41a986d1128e 0x201c3d687a70f56 0x8e441389650c9a 0xda4796839b0732)))) (q (q (q (w 0x3a1c47386130686 0x23944278879055a 0x58c1e2845b1a72 0x68c46c88df1172) (w 0xd0e65481c284b7 0xc6c2518ecb1ff1 0xc6e0a985f1098e 0x2760f6809d0505)) (q (w 0x68c0b1825b0965 0x96e12182d883db 0xa6c1538b4d16ed 0x27a4426429b82f2) (w 0x11fc3b98592878b 0xe244e8442d8872 0x125c0868e588873 0x1ff46b7410d8bd6))) (q (q (w 0x116e0f887f2887b 0x350a0dfc1bf1b79 0x126640b847f89ae 0x43c2e184a10a79) (w 0x2aa429686811126 0x14fc12b8258898f 0x12b44494259925e 0x38123fecb990ee7)) (q (w 0xad46fe48798bfe 0x6ec3728d810386 0x1134351849b034a 0x170c3d6853d0a7e) (w 0x17fc4508ce30b62 0x43c2d387fd113e 0x21e4445852d0ee6 0x35c75646e5888e)))))))) (q (q (q (q (q (q (q (w 0x1a8c5218a8a9227 0x24be67187ad0f52 0x2aa24a5c06b1141 0x191c03546e58dca) (w 0x1eec0bb824e80d7 0x2c8440f853f0996 0x34942e184c70c62 0x1b9442b888b065e)) (q (w 0x1ffc3d687270c26 0x338c3d389471452 0x70c296810f0b4e 0x1ff444f806b1142) (w 0x1ae55486830ee6 0x169c2068ce11141 0x131e2968773021e 0x227c26386131295))) (q (q (w 0x2b342f044c78ffa 0x1ffc07c85b31a9e 0x1ff444f84c709ae 0x1ac2968773021e) (w 0x238482686f080d7 0x2584392877d0f02 0x1b1470c847913e2 0x47c66886bf0d7a)) (q (w 0x3c0465744c780d2 0x284c3be45e1a09a 0x1c946058961132e 0x1a5c34c85e10e3a) (w 0x32c426380d7019e 0x169c2a3891111a2 0x43c472840d123a 0x21b400881c30a5a)))) (q (q (q (w 0x131c6e98b52898f 0x14b464684b10fe6 0x7cc63b8d5e898f 0x4dc63283690dcb) (w 0x440e182b50592 0x17fc77c4137834a 0x398424e8b068ee7 0x1e0606081090186)) (q (w 0xbfc1b48b551b41 0x4dc3b983e30f02 0xc400686131a4a 0x14f429f8e3d0752) (w 0x10342d385ff0b86 0x70c296810f1a7a 0x4de2638aa90022 0x131e16980cf0ea5))) (q (q (w 0x4da3b9c4b10fe5 0x2a3209bc06b1732 0x169c67187ad0d8e 0x2e6445a810f10b2) (w 0x1f7c296840d116e 0x4dc69e88a70962 0x1f7a09bc06b1cda 0x177468847818962)) (q (w 0x23862968f288ffb 0x2c640f980c907c5 0x323411b8eef058e 0x1dfc0b286e49297) (w 0x20243f7824f02a6 0x38f41d481a51e3a 0x3cfc4a585990a7e 0x128424e849b07e2))))) (q (q (q (q (w 0x218446c80690bfe 0x103447a8da31052 0x22a419787e70a5a 0x39b425888e1164e) (w 0x54e25680110386 0x5dc0c6883f0399 0x20243938b210f8a 0x946888f1d0f42)) (q (w 0x16640d28e1f005e 0x356c6f88dad0b16 0x368c034882902a6 0x23d446c832f0c26) (w 0x12b443088a90fce 0x39b400881c30962 0x2384593852d081a 0x1ac69e813700d6))) (q (q (w 0xbf42fb8202805f 0x1f72035c1e90bfe 0x34c62a41378962 0x59619986f082a7) (w 0x39820e6c7fd05a5 0x2d72101c4d71a82 0x6c08c85db1cc2 0x34c3b386c71a62)) (q (w 0xea628d875d127e 0x30fa372c3991739 0x31a41e0828b050e 0x11c422287388ffb) (w 0xcb444148e1819e 0x252e4cd8a489107 0x23624a8c39b1dbd 0xbc47489598aee)))) (q (q (q (w 0x20a45368f3e92bf 0xcbc7b1806b1b46 0x23d44938b2703d2 0x224c4af8861088e) (w 0x257c73688a892bf 0x3047d0495f9126 0x172418689f5187a 0x17267978abd0582)) (q (w 0x2edc1fa8a5b0f51 0xfa40608b251a96 0x2d4c2e482130086 0x8c7978f3f1052) (w 0x2f0c16081e9157a 0x111c47a85ff1606 0x8e18c86831152 0x23a4011895910c1))) (q (q (w 0x224c4af81c3005e 0x13c404581688047 0x4cc0bd800f079a 0x16bc2f78e688183) (w 0x8e25680228267 0x2ab20b4c583148d 0xbc65e44f19436 0x6bc4d38c3e8b07)) (q (w 0xcbc543837906de 0x3aec6058da08b93 0x33c34c86970842 0x184c4a685c901ae) (w 0xcbc65f84cd1962 0x338c630897e8b93 0x1e5c3cf8961132e 0x13342e482170b0e)))))) (q (q (q (q (q (w 0x17261978cbf129a 0x256630988990f7e 0x330428d894d0dc5 0x25843098ce318f2) (w 0x1b8e3cf89970f2e 0x8ac2d2c5b30b49 0x1ffc4afc0f91efa 0x184c4ac81c31cc2)) (q (w 0x225431585471f66 0x4dc2c18857005e 0x224443c888b0046 0x160c581889e8b07) (w 0x1d7c3d3906a8b07 0x35c1ff869692b3 0xb6459786ef13a2 0x25644f889471d5e))) (q (q (w 0x25dc5e8894d099a 0x184c1978db10ec2 0xf7e1ef81c30356 0x312c2f1841d02d1) (w 0x25644f88eaf145a 0x24bc4bb894d0afa 0x13345e881ab07be 0x70c309832f0ec2)) (q (w 0x17844fe8ce282d3 0x14ac5e8873512fe 0x230447c84d3099a 0x70c19781690ec2) (w 0x26ea0d5c0690c26 0x1a0c83843df88e6 0x2d0a1ffc02f1552 0x33bc1d98d470e36)))) (q (q (q (w 0x312a20ec2c101f2 0x33bc59f426d84da 0x367467f8cb90212 0xabc78483f5041a) (w 0x290c3de88010956 0x1d743d48d1916be 0xda417a909d1256 0xbc2ff806b1ec6)) (q (w 0x8c33a88b50cd6 0x1a0c1ff88590aae 0x1a0c45385831552 0x385c78442f59552) (w 0x1af43ae8d190f9e 0x1dcc47281e9213a 0x8c55486750b06 0xffc2bb886c87ff))) (q (q (w 0x19d401788ff11ca 0x172443143ff9552 0x1a822e4c61310ce 0x160c84e806b0e3a) (w 0x1722350c3ff05ea 0x151c0d586a110b6 0xbd45548683005e 0x6ae01182cf07fe)) (q (w 0x42c1d28f910ef1 0x1ac25887d50212 0x34942c181e91ec6 0x6ac01182f507fe) (w 0xbc25889dc8b93 0x6ae0d585c91eda 0x5a442f45c9910a 0x6ac46d85c90d42))))) (q (q (q (q (w 0x8c0178547059e 0xffc17a8aa90d06 0x33bc0d985a482d3 0x8c017841d1c86) (w 0xb0455486830cea 0x12c40d5c5ff0b06 0x8c17a8e61100e 0x5a40e183ff0c26)) (q (w 0x290c4cb8e5e883b 0x111451287a90f56 0x202c40786e30b0e 0x398430985471006) (w 0x70c20e84b10356 0xbc1ff861302d2 0x24aa011c2f50046 0x1d5a0b4cda113fa))) (q (q (w 0xbc58a41ab96fe 0xbe554866b0046 0x10c78c8b4300f5 0x3d8403582a3055e) (w 0x12c4006820d1c1a 0x8c017886f03d2 0x8e2c18aa90cd6 0x29c2017c2c51829)) (q (w 0x1ae14282af1e92 0x83402a81d10e61 0xcbc03582f5842a 0xb3c15b8063123a) (w 0x6aa1ffc7f5116e 0x92456241ab804e 0xb140d58211042a 0x2e2417182e70586)))) (q (q (q (w 0x3401183ff0386 0x21bc2ff84b111ce 0x7fc17741ab8942 0x1af42018a711282) (w 0x1a448e811d065e 0x70c15b87f500c6 0x239c45b80230962 0x39f458941ff8356)) (q (w 0x189c6c044038b62 0x31fc42a82370586 0x16cc0058403084e 0xba42ff810f1d12) (w 0x126c01188e703fa 0x43c2968b12821f 0x12840d581ff11ce 0x2522087c4ad11ea))) (q (q (w 0x21e408741ab8676 0x7fe2e1853e821f 0x43a201cee119ad 0x37c458b410f893a) (w 0xbd2087c00d021e 0xbd615a82c31e22 0x1d5c03581eb0419 0xb8c735831f01ce)) (q (w 0xffc0e182f505be 0x1fd400688e7076e 0xa5408780230962 0xcbc6eb406b9552) (w 0x341c3c68dd4821f 0xbd61b588ba852b 0x29721ffc3fb0955 0x186a20ec4cd0c2a))))))) (q (q (q (q (q (q (w 0x257c3e9449b8376 0x1ac22d86131cc2 0x21e43ef866b175e 0x1f9c55485ff0a62) (w 0x6ec0ff4583895a 0x160c3f4852d1ad2 0x7fe25687e71552 0x1a0c03589eb0fbd)) (q (w 0x2aa40ff81c3088e 0x18fc3d641ff8046 0x12c40ff45839b92 0x2aa433a87f283ff) (w 0x2aa434187de8b93 0xdcc66b463f8962 0x1b8e4b0864a8d43 0x1c6e25684b10fcd))) (q (q (w 0x245a398c5bb1b4d 0x1eb46e44803856e 0x2082401c32f1006 0xe1c53548bb911e) (w 0x23e60ff8b409183 0x223c3d781770fa9 0x28dc3e949179766 0x245e1ba8613122e)) (q (w 0x1f544398a571c89 0x1f6407c8917111e 0x28dc3e98acd0b62 0x103403583750c26) (w 0x18fc0ff80230a5a 0x70c38d8d690b66 0x103403583751006 0x1f6447c87e90a5a)))) (q (q (q (w 0x12c431f81ff0046 0x103672381c283ff 0x1722079c0f30385 0x221a0ffc4b103fe) (w 0x3c0c43645c986ea 0x1a7e395869e8c7f 0x2fba401c9e311c9 0xbd42228d7517ce)) (q (w 0x216442f886d0f6e 0x23e617487bf10ce 0x24231fc63f10b1 0x24605c80b50496) (w 0x1af205ac9c50d79 0x3c1c5ae424b859a 0xba43df85e3057e 0x3e341878e02857f))) (q (q (w 0x215424d8f0b0376 0x278c454430f8a5a 0x1ac25680230937 0x2c0c5934917888e) (w 0x2e1248bc879122e 0x25e4035494987ea 0x2a3442c886d13c6 0x1cac03549598d7a)) (q (w 0x256448b802312f2 0x8c43c81c31b0a 0x16924acc91703fe 0x17fc7be822b061e) (w 0x70c48b88cb01f2 0x70a2d2c959061f 0x29dc069495981f2 0x4646bc8b5d0e1e))))) (q (q (q (q (w 0x40b465886bd00c2 0x50c17487bf1c92 0x8c0ff85a506d2 0x4c349495f8b5e) (w 0x1af4546886c8d27 0x1ac47d8e491196 0x16941b4830f12be 0xc3e0e181ff0046)) (q (w 0x22d22d2c4cf1ae5 0x1044742880109ae 0x1af43ae811d0a3a 0x2ebc035872b0d3e) (w 0x21e41878023088e 0xc3e2ff891703fe 0x51e35e81470231 0x1ac18788030045))) (q (q (w 0x229c2ff8447175e 0x146a187c30f02c6 0x28f45f244119946 0x1c3a401c52d0016) (w 0x58c4534115822a 0x5e4341887a9197 0x245e1b989cc90f7 0x1c0631787011bad)) (q (w 0x22a24afc4710239 0x3f3c4b34965895a 0xcec380496b81aa 0x21e445a470181aa) (w 0xc3c223806b13d6 0x14ea4bbc0231606 0x1efc37581d314f2 0x22bc63380d705d2)))) (q (q (q (w 0x1bf46118879114e 0x8c18782b70d7a 0x278c395897703fe 0x25dc47d838506fe) (w 0x29e463941d38046 0x25e6030805b0a76 0x7442d3844f0ced 0x1eac54d8ce30efa)) (q (w 0x1a4453b803507f6 0x151c37886eb0a76 0xe141bf82e90f7e 0x184c3cb824d11f6) (w 0x35c067872b0eba 0xce47a2862e806b 0xd44bc811a8cef 0x1b7437586bd0a8e))) (q (q (w 0x1e5c37e86770dce 0xe1415b86130e56 0x22bc45388fb06fe 0xc3c0e9887913c6) (w 0xd64bb81ff0046 0x8c2568e050935 0x17fc4bb806b006a 0x184c54b4023888e)) (q (w 0x1ae1b58336806b 0x2b6c04084bd05f9 0x2b740858d5d1e32 0x18040118a610766) (w 0x5dc65482c103a7 0xc3e1a781c283ff 0x12fa189c3130c51 0x8c432833787f2)))))) (q (q (q (q (q (w 0x15a4432434f82c6 0xd3a223c1630046 0xd3e3fd886109ae 0x175c2e784632025) (w 0x218c22e85951446 0x111e341886d088e 0x215c447887b1035 0xd3c336886f1cda)) (q (w 0x1ce21a7c4ad088e 0x394c34887530b1a 0x176c30a80d101b2 0x39443048dd70c6a) (w 0x1e4435182b70676 0x1f62068c789128e 0x111e06589c70232 0xcec06882250c11))) (q (q (w 0x2baa068c787127e 0x70a112c18f0562 0xd44306446399a6 0x18343c3893f01a6) (w 0x126e285901086a3 0x422a25ecbf50385 0x1843a3458d8a16 0x1e0c13b87628bff)) (q (w 0x213467983c51912 0xf16437834f10d6 0x158e1ec856307a9 0x23a3a3ccc910c1) (w 0x5e44398b2306a6 0x341403e4763884e 0x1f60ef840b0172 0x1cf20efc5a7156d)))) (q (q (q (w 0x25a205d0871582 0x16c238811918b2 0xc7618e8eba812f 0x26c02382190171) (w 0xa4419283c08433 0x86403e477d987e 0x119c203407d82ee 0x21bc2fe866b177a)) (q (w 0xa1403e881b067e 0x2cac1dd83c106d2 0x2164089877d0472 0x135c3fd8023069e) (w 0x1cd437c847d0f6e 0x219c269885b08ea 0x2c34317407d899a 0xe61b980388433))) (q (q (w 0x2562203c4ad10d5 0x2164315863f065e 0x1be66408ef48c7f 0x111c363876716bd) (w 0x3e60e180f90ff6 0x24e402a8e2915b1 0x286401b886f1036 0x70c011886510b6)) (q (w 0x111e3fd834f10b2 0x206c18f833f1351 0x215c16081ff05c2 0x34643db8089088e) (w 0x1fec239885f07f2 0x8c4328b5f0a3a 0x216408980f90386 0x24fc05e433f869e))))) (q (q (q (q (w 0xcfc3b3875d0d8e 0x219421a8d7510ce 0x2f67b6886d0046 0x217c2228a4f1745) (w 0x1b047b68d75023a 0x2f438e8721127e 0x10d4436886710b6 0x3e4a05ec02310ca)) (q (w 0x248424784a307da 0x8c432885f09ee 0x464470811c867f 0x1e6419f874f0d8e) (w 0x219c42d885f07f2 0xcfe0118865086a 0x1a74223c75f16bd 0x218e26b80d50efb))) (q (q (w 0x178c15c82610829 0x3a9c2668da10782 0x1a7449f872505a6 0x1afc35e86c513e2) (w 0x32c08c8415865e 0x216c43187fb067e 0x10d4011886510ce 0xcfe1a78859065e)) (q (w 0x1df619784d70ef9 0x21b405e833f1ed9 0x3b43be87fa817b 0xd3c42c886d138e) (w 0x134c34e433f8196 0x3e43bec6bf082a 0x8c432886710b6 0xd3c065863f10b2)))) (q (q (q (w 0xcfc3ec80cb0232 0x2b7468740f990da 0x3bd219fc66b0582 0x70a31fcdb70a12) (w 0x34d454142c5858a 0x219419b885e90c7 0x25de26588798046 0x1f40b5816d00a5)) (q (w 0x2b3467c814f0816 0x7fc59d885703ee 0x2164011886502ee 0x1fec42f87d9069e) (w 0x2d62029c47309ae 0x1d74029881b012e 0x1c9c38886c70da2 0x1d3c49f86ad017e))) (q (q (w 0x11f402a847115c6 0x12ac49b84210e72 0x111426989bb1272 0x35d442f887907f2) (w 0x216c0e184b10fb2 0x21941a7885910ce 0x238483040538046 0x105408f407d9272)) (q (w 0x218c269807c812f 0x2fe1fc879900fb 0x216c258885f0fb2 0xcbc011886510ce) (w 0x1d820b5c34f10b2 0x14a0b6c615099a 0x3e4436897702d6 0x12fc20083a880a7))))))))) (q (q (q (q (q (q (q (q (w 0x368c19f886e83ef 0x215c16082e1063e 0x1f640fb84d7006e 0x219442d81c30962) (w 0x5ac1a788590046 0x2bec51840379036 0x7fe2f1867683ef 0x2b8c160817703a5)) (q (w 0x21bc4f1893910ae 0x217c1fc834f10b2 0x74e3ec802310ca 0x19ac2da848519c9) (w 0xcfc42b43a98bfa 0x21b43db829511f2 0x14c07c834f10b2 0x1dec77a83a910be))) (q (q (w 0x70c25887d903a6 0x14c01b80bd02d6 0x135c3fd84d301f2 0x19ac6db403790da) (w 0xde01b887880a7 0x2f61dd89c50e39 0x2b0c042809b0e79 0x2d341b1824904ae)) (q (w 0x55427d812f0262 0x5ba042c089029a 0x28540988151061a 0x26c33c80b70086) (w 0x21407b80e50e7a 0x1422042c08919d6 0x8448840e5875e 0x54633e8c3a81f3)))) (q (q (q (w 0xf04688823b16d9 0x30720b5c32b048a 0x74e7908ee5066a 0x70a124c3590385) (w 0x24f40e141b38366 0xb7e16f81c2852b 0x70a171c2e30385 0xd040e142e185c2)) (q (w 0xd061a681c2867f 0x70a172c2e50385 0xb3c07e42e785ce 0x38e07181c281fb) (w 0x70a06fc0df0385 0x3bc0e140e781ce 0x3ee07d81c281df 0x70a0dcc1b90385))) (q (q (w 0xb0c0e142c18582 0xd1e1a381c28587 0x70a0ddc1bb0385 0x7140e141c18382) (w 0x71e16781c6838b 0xd8a0e7c2cf039d 0xb740e1434d859e 0xd661ae81c285bb)) (q (w 0x70a1adc35b0385 0x2b340e1435d957e 0xea659c81c286c7 0x70a205cadd0385) (w 0x294c0e14415964a 0x19e65c381c28c2b 0xd9a356cb890385 0x2d3c0e14367859e))))) (q (q (q (q (w 0x197e32f81c28e7b 0x70a431c8d30385 0x31040e14879987a 0x238667781c291a7) (w 0x70a421c8430385 0x20ec0e148f9966a 0x24f66f281c29077 0x70a4bbc9d70385)) (q (w 0x29840e1469b8d36 0x266e4df81c292f3 0x70a4d3ce430385 0x2aec0e149a99c52) (w 0x4fe09f81c2937f 0x70a425c84b0385 0x2d1c0e149c793aa 0x275e72c81c293ab))) (q (q (w 0x70a4edcb9f0385 0x3c5c0e149a39346 0x270e4e181c293bb 0x70a4f2cd1b0385) (w 0x20f40e149f39db6 0x27d65b281c2907b 0x70a4fccd8b0385 0x36140e140eb81d6)) (q (w 0x28067a681c293fb 0x70a504ca6f0385 0x23240e14a0b9a3a 0x283e1678f969193) (w 0x70a334c2cf0cd1 0x2f040e146458c8a 0x286e81b81c29423 0x70a512cc4d0385)))) (q (q (q (w 0xb3c03149a5934a 0x636167818c80c7 0x70a515d05d0385 0x2eac0e149d393a6) (w 0x4600881c29463 0x2cba127c2cf049d 0x33640e14a37859e 0xece1d981c2947b)) (q (w 0x70a523cd4f0385 0x28fc0e146738ce6 0x7c60f881c2947f 0x70a524cdbd0385) (w 0x116c0e14a4d9ce2 0x21c643881c288b7 0x70a21ec43d0385 0xbc0e1461b8c36))) (q (q (w 0x6fe0df81c2805f 0x70a40ec81d0385 0x21540e1410d821a 0x21616780848387) (w 0xbba167c0651719 0xe1c4a24115822a 0x1574598905890ab 0x265c0688516949f)) (q (w 0x1834304878f0b02 0xcec17487bf09ae 0x189416185fa81a3 0xd8c5a289a28a2f) (w 0xb0c1a382e48c13 0x596192816494a7 0x1c8449f86c102a5 0x41ec75d41538e3a)))))) (q (q (q (q (q (w 0x1cd439c81530776 0x41b20a9c4d5099e 0x1bac80b8691108e 0x4134600836f1d76) (w 0x302c70c83bb20f6 0x334836415382a6 0x29662ed8e60908f 0x7364f889470399)) (q (w 0xf3252dc69d0f11 0xf243304a6182f6 0x65432d43c98cae 0x29b62f682e294c7) (w 0x335a537c67d0ac5 0x164a538c2b7065a 0xcbc3188d110876 0x158c1aa8b5a8b27))) (q (q (w 0xad417145638cfa 0x1e8e16287a2856b 0x2692327c64f0c19 0x177431749a5830e) (w 0xcec26b869c94f3 0x1e766cb879c94ff 0x132c28f4a879ce6 0x125c24a86929517)) (q (w 0x24fc4b08928892b 0x24a60278c2e8d27 0x290425584e30ea9 0x35c271c961127e) (w 0x1c662f487188eab 0x3254bc04d0c19 0x2a661b489fb1256 0x3e1a551c9fb0cb1)))) (q (q (q (w 0x462553c1d103ae 0x3d5a3bec32f0efa 0x183232ac61d0caa 0x218401b886b0e8e) (w 0x1d1e28a886d09ae 0x21ac6b68aef0935 0x21b61d7862b1be6 0x2aa64368747121d)) (q (w 0x1614554884d10d5 0x21b43a388610a0e 0x19bc1e6863e8b0b 0x16143fd817b0a0e) (w 0x21aa2c2c3af0c0a 0x273c42b463f99e6 0x21b630687870022 0x2842554c5471099))) (q (q (w 0x37cc18f832f10da 0xc72554caa910ca 0x1c9c1dd8789128e 0x1d0a18ec60d0f22) (w 0x161440d423f847e 0x1bbc7708c6910ae 0x2ae418e886f047e 0xcd41dd8cb104c2)) (q (w 0x1c9c42d8867165a 0x1e244a387910d8e 0x21843c3893f01a6 0x18343c7899716be) (w 0x37543db423f9be6 0xac40cc83d8863b 0x1a144958369063a 0x218411f8859078a))))) (q (q (q (q (w 0x25843c886c716be 0x18343c789970f0e 0x2d7c4c1423f9be6 0x1e3c4cb823f0fb2) (w 0x8fe42f8df30c1a 0x19bc6d4431d8ff6 0x356c250824e8b0b 0x206c2c5817b1aa2)) (q (w 0x845db8ea110da 0x1e1c4b08789128e 0x13b442c8df30c1a 0x93e679884d063a) (w 0x214c29a8a8904e5 0x16bc233845f0b0a 0x21bc3378ec9152a 0x13b44268cf3049e))) (q (q (w 0x2b8c08e424f863a 0x2a5442642738322 0x9cc508866f0d2a 0x217c30687910d8e) (w 0x12bc18e84ed0fb2 0x2164127832f063e 0x2aa443744a19be6 0x9cc276824f0942)) (q (w 0x1e443638859063a 0x12bc3ec885f0c1a 0x61c3428b5a849f 0x2b52139c31f049e) (w 0x17fc366431d867a 0xc743fd83430672 0xe0424984ab07f6 0x24ac25388570712)))) (q (q (q (w 0x219c139881b125a 0x217c25787d910b6 0x258449f87910d8e 0xf146f9860d0f0e) (w 0x400c4bf4273849e 0x25841e28ce3063b 0x37cc3068787127e 0xfe41fb886710b6)) (q (w 0x3a8430986310876 0x1e244a383c504e6 0x217c1278df30c1a 0x1e1c4b083c518f2) (w 0x12ac1278df30c1a 0x93e3068787127e 0x24fc28e84510955 0x18343c789970f0e))) (q (q (w 0x1a62139c24f10c2 0x12ac00d811d0076 0x146c50984cd0842 0x37cc42d886701a6) (w 0x1e1c49f87910d8e 0x2184306878f132e 0xb9201dc273049e 0x2e7469f43438382)) (q (w 0x843a387fb11c2 0x2934079840b1532 0x2184306878712c2 0x1f641608df3049e) (w 0xf421c0c8570076 0xa5418782c3054e 0xda40bf823f0ff6 0xf14496892b1036))))))) (q (q (q (q (q (q (w 0x1e1c4b08df310b2 0xe0401d87d90c1a 0x21c27b86f8847f 0x268c3bd89a90c12) (w 0x265c68c885e852b 0x93c430860d0f1e 0xa0c0e88e268713 0xa541d885b7013e)) (q (w 0x27b41c487b71352 0x1f6407987470ff6 0x1e44388893f0076 0x37cc6f5886f0042) (w 0x1e1c11f88ef1036 0x93c43083810c1a 0x26a40408c80847f 0x11dc8018734852b))) (q (q (w 0xeec23d851d1dc2 0x14c46414381865e 0x133442f8b6b0c7e 0xe041148c451136) (w 0x5ac6f483bb04c2 0x182c42d886708f6 0x251c3c886a30e4e 0x265c3c3893f0f12)) (q (w 0x93c430860d0f1e 0xf1442c832f02ae 0xe066f9823f0c8e 0x21627b84890109) (w 0x2ac477e8a151585 0x12143528d1f0b1a 0x21477a849b0142 0x5d411f83810f6e)))) (q (q (q (w 0x1fec3bd803b0fb2 0xe062b6897e810b 0x393431883091895 0x124426684bb1242) (w 0x216c43382730702 0x338c11f893f140a 0x251c309824d18f2 0x25843c789970f12)) (q (w 0x93c430860d0f0e 0x214437885f1be6 0x274423b8290810b 0x31a41b682610de6) (w 0x37a41dd8a1302da 0xcbc139c51d02d6 0xac40f78b288613 0x1edc2b68865000e))) (q (q (w 0x24ac68c885706d2 0xf140c5885f125a 0x21440d830910b2 0x37cc42d88670ff6) (w 0x251c3c886a30e4e 0x1e1c4b0893f0f12 0x2184306878f132e 0x8fc01d87d9049e)) (q (w 0x93c43080210e8e 0xee27b8ce6800f 0x101a042c37314e1 0x16d4809423f800e) (w 0x17f433183c31496 0x21ac11f8861006e 0x249c42b424f800e 0xdc01188651432))))) (q (q (q (q (w 0x1c435834f10b2 0x8fc430824f10de 0x118423685cc847f 0x8fc2ca845d2026) (w 0x1594003886b0cea 0x8fc01b890e847f 0x427a003c00710d6 0x122c34440378642)) (q (w 0x93e05683c0847f 0xc2606a80211025 0x25d41c385bf1235 0x64c1848945188e) (w 0xc2625683b70a2a 0xda42818df70a51 0xd3e76c89e71236 0x204c1a78f6b1061))) (q (q (w 0xc24256867f09d6 0xd3e28284828613 0x20c2184c0210611 0x8448d888f198e) (w 0xc2625683091ac6 0x1fc21b6cb3311c5 0x12bc18484ad0042 0x8425688e28613)) (q (w 0x1f040118ee68703 0x241c25780628713 0x13bc27083888763 0x25ec0038ccd0ae2) (w 0x23f42b483b08787 0x841e183b1895a 0x2792184c3090702 0xe06184819701e6)))) (q (q (q (w 0x238c7378953120d 0x27d406580210fe2 0x15944e18ccb0332 0xe040a88e0f095a) (w 0xc2427589770fc2 0x26fc66541518cfe 0x8447e8569120e 0x19ec25684eb0c82)) (q (w 0x20c4500891a8613 0x247c1ba84eb095a 0x408448343818776 0x2bbc7c588511062) (w 0x13ac49f89411402 0xf0c166891a8787 0xe0438e84ad0c2a 0x42941848021063e))) (q (q (w 0xc261d881510042 0x257436e837115cd 0x1615b800518e6 0xc262b280210611) (w 0x23c21b8c579000d 0xdf44ae4381895e 0xec603c856486fb 0x25044b08f8514cd)) (q (w 0x1bc46743c3870a 0x11621e2c00700ea 0x258449f8dc10b52 0x19f46b28b7c880f) (w 0x1f9c5d88cbb0996 0x1fd41cc8369064e 0x15cc3f84399873a 0x25ba228c7e9124e)))))) (q (q (q (q (q (w 0xe661cc84510042 0x68a228c2c11191 0x175a22cc7e90ae6 0x414423981e9141e) (w 0x24ac3d589970a3a 0x3cb41c989c108a2 0x1fcc1b484590fce 0x340c1ce87f50732)) (q (w 0x2fb43f543938fe2 0x1fa41c980230733 0x1a0c7f887f08727 0x1f921c9c3930fd2) (w 0x1fc42968e2106e2 0xd843f843718046 0xe4c1b887eb1cda 0xda476343619e5a))) (q (q (w 0xe4e4ee800686e3 0x1ad40d9831f0cf1 0x37740088d0313c2 0xd843ef836909ba) (w 0xdc61b887f513f6 0x3640a2830b0005 0x1a8c1e18dd714be 0x1e443c487870e22)) (q (w 0x184c264860d15ae 0x3b12001c33b056e 0x3e542b040d986ea 0x1244dc41458aba) (w 0x3bca024c17508de 0x190202fc0d700be 0xc2e2f3899b093e 0x193204ac09502b9)))) (q (q (q (w 0x15cc47844519852 0x85610a800688b3 0x1d940038a3d0e7d 0x11762b685790ae6) (w 0x15cc003886311d1 0xc3c173446d8af2 0x120e3f082e088ef 0x1a24dc5f705c1)) (q (w 0xb1417141bb8376 0x6fa25dc0df0943 0x19f443841bf8682 0x13be0e28a4889c3) (w 0x1f0222ec45d0e81 0x35244d14529890a 0x204a2dfcb3b1352 0x1f8448c830f0972))) (q (q (w 0x158448344b99236 0x4a45f68047008a 0x7047b388cf11fa 0xb0c1538ddb037e) (w 0x5fc08989d31416 0x33cc24d899b05ce 0xb9c6ed81b30382 0xa9a2e6c2e71826)) (q (w 0x7041708ddb0586 0x173609f82e70b9a 0x13bc6ed873d054d 0x6fe09f85cd037e) (w 0xf4a2e6c5f305c1 0x9d61cb823704ea 0x1232304c5af1959 0xf242e98dc708c2))))) (q (q (q (q (w 0x6cc47e80070c12 0xa9c13a81c104a6 0x6fc32d8a630ce2 0xb9c4ea85cd1336) (w 0xf262588a0b0586 0x15d4474876d1015 0x9d40e081b3000e 0x62c2e682c30ce2)) (q (w 0xf244ea8a0b0cb6 0xb9c4cd884303e2 0x135c258881284eb 0x6fe66d81be8793) (w 0x225a230c8fb1121 0x118425583f911f6 0x118649587a91486 0x1826414888f1125))) (q (q (w 0xed4519844b08c1 0xb0c15383d106d2 0x49450589d7001a 0x7c413a849b1336) (w 0xed617381bf09c2 0xf441b480c708c1 0xb0c32f82a7009e 0x4fc505800d10f2)) (q (w 0x7c40df83b50252 0xb9c24d899b09c2 0x48e09180c784ea 0x20c440984d71181) (w 0x2dea0dfc613113a 0x184c53583690096 0x1ffc44787f6876b 0x8dc65a83b509ae)))) (q (q (q (w 0x33cc27781c108ba 0x4fc0038609037e 0x5fc0c5800d0246 0xb141608275018e) (w 0x48e17382c3054e 0xda4010888711e1 0x3432083d30996 0xa9c09181f10cfa)) (q (w 0x9d417385cd0586 0x12c406381271416 0x48e30488f4818f 0x1a1469b82c31415) (w 0x31e17380c7032e 0x2cc42ea8df70919 0x1ee41cb8a630b6e 0xa9c25780c70682))) (q (q (w 0x23c20cbc0c7067e 0xe545ab41c18972 0x31c1a0817f0f72 0x15e443e88e684eb) (w 0x2ab42c5883d000e 0xf641b4827f0b9e 0xd0418f87b9054e 0x1f840f88197067e)) (q (w 0x223c3ff427f818e 0xc7c65f84d7136a 0x12643f081f1061e 0x1f840f8830f063e) (w 0x9d40cb827f0246 0x246a091c0c7095e 0xc3c09188f1037e 0x12bc06387e103e2)))))))) (q (q (q (q (q (q (q (w 0x48e2588275032e 0x48a0cbc4af027d 0x135c2e242758ce2 0xc3c0cb8007046a) (w 0x8d606387e103e2 0x191c11a84b10381 0x2bda11ac0c7095e 0x251c31a858b0a7e)) (q (w 0x34356860d0f12 0x7c418f84d704ea 0x8d40cb80c70fc2 0x65c32d8816832f) (w 0x8d409183cf061e 0x9d40e04123818e 0x12c406384af0246 0x4fc5b980068247))) (q (q (w 0x12bc09184b111e2 0x1ee4372884e8247 0x4fe09182c1018e 0x184c48d8a091325) (w 0x48c06387e103e2 0x65c5858630832f 0x7c409f83c9063e 0xfe4063830f0fc2)) (q (w 0x70609f896c832f 0x1b942588197120d 0x48c16080c70f72 0x12c447881c1027e) (w 0x1a063c4af027e 0xb0418b407180e2 0x31e07980c68247 0x206405d84650151)))) (q (q (q (w 0x1cc0ca822b054a 0x4fe10880068153 0x2a720cbca1f000d 0x3b242d78a951a56) (w 0x8c22c41c18ce2 0x2f243c1421191b2 0xe841ce821111d2 0x172c6fb8d6a8423)) (q (w 0x19643118d2b1662 0x19c42d786030422 0x7441fa8e368423 0x1d2a11aca410956) (w 0x156c2ae83f503a2 0xdbc14586f084eb 0x413474e83bb0782 0xa962ce8dba84ff))) (q (q (w 0x38e09780e3029d 0x1d9218bc5710f91 0x5443ad433f8ada 0x61c13543b5864e) (w 0x318452a8ab4830f 0x400c00d8c0e84d7 0xf3e27c87da8793 0xa941cb85fd0b8d)) (q (w 0x11663a8867d0c3a 0x1164230c021119d 0x843a844598ea2 0x1594684875a88cb) (w 0x179c2f980cb10aa 0xf3c65d89cb104a 0x331c1ab8db31096 0x1d5c33e83e309f2))))) (q (q (q (q (w 0xcda22cc75108b2 0xf9c1f184a30996 0x11943e081630712 0x1dfc212842b0862) (w 0x381219bc751076a 0xcdc07e87e10616 0x44c23287c108b2 0x19f421284310856)) (q (w 0x15cc3a040fd8ea2 0x391425884608617 0x1094218842b01fa 0x28643ab40fd8ea2) (w 0x1d1449389ff0eb6 0x843e0838901fa 0x1d44212842b0862 0xcde2b9873e81fb))) (q (q (w 0x28da072c60501c9 0x6246ac43b58b02 0x1186337869488b3 0x295a232c48b1111) (w 0x1224112448d8846 0x6160c2834e844b 0x12a1a7c2c11b55 0x1814551404b8b66)) (q (w 0x126e2bd876e8933 0x25fa005c00b0151 0x15ec64140a98afa 0x13861ba86d88973) (w 0x522059c0810165 0xcbc0e64149873e 0x5163018144839b 0x2f32053c127014d)))) (q (q (q (w 0x184c61a4127874a 0xa660c18298873f 0x5521d2c3fd080d 0xa7c003431b8636) (w 0xa861508006853f 0x1a151c2a3000d 0x6cc00341b5836a 0xa4e14980068367)) (q (w 0x1a155c2ab000d 0xabc00342ad855a 0x8161028006855f 0x1a14bc297000d) (w 0x1e400342098412 0x1de03b800680f3 0x1a03ac075000d 0x6e4003406f80de))) (q (q (w 0x7860f080068373 0x1a0f1c1e3000d 0x7ac00341e583ca 0x7a60f4800683d7) (w 0x1a0dbc1b7000d 0x81c00341bd837a 0x79e0f38006840f 0x1a106c20d000d)) (q (w 0x84c003420b8416 0x7d60fe81f4800f 0x72a0fcc1fd03f1 0x7f40e341cb83fa) (w 0x2ee459e83ba838f 0x84e0dd854083fb 0xff62658b0f13bd 0x14f42a08253038d)))))) (q (q (q (q (q (w 0x101e0f4856084a7 0x13f2277c6050019 0x152c51582c311c2 0xf8c07e862b095e) (w 0x10c421283e7034a 0xff454344fd846e 0x1134764858b0eae 0x13f43a280c7039e)) (q (w 0x6941f483e301fa 0x10ac21883e507ce 0x1d040db8336839f 0xcdc0f281ce866f) (w 0x1e2a19bc741067e 0xff6446860d0bba 0xcdc3ad81e9067d 0x12c446743378e82))) (q (q (w 0x84a19bc337067f 0x7ec13d8aad1536 0x18041fc80dd0eb6 0xf8c30787410bfa) (w 0xe2407e862b07d2 0x8c212842b0862 0x376467820503a2 0x238423181d3197d)) (q (w 0x3f431583e30582 0x10ac218842507ce 0x32c238809683a7 0x134c2d484a30e72) (w 0x2a4465f892f0996 0x1e640e981fb865e 0x1d6c0f0874107f2 0x1dfc3a2875713c6)))) (q (q (q (w 0x37434086830cd6 0xf8c07e873b07ba 0x10c41c483e7034a 0x37646784250856) (w 0x7ee1fc879903f5 0xb040e985590bf5 0x1d6c300874103f6 0x39143a2875713c6)) (q (w 0x12c4341866b0eca 0xf8c39d83dd0046 0x69407e862b07d2 0x10ac218842507ce) (w 0x84c39f41d38efe 0x3f43ce863483f7 0x52c18a814084f7 0x9ec18f8ddb07a2))) (q (q (w 0x3b40c584a30996 0x1dfc23e81ab002e 0x1e43c2808f095e 0xff43a282ad000e) (w 0x162c2cb83e70862 0x14f40d28337036e 0xfa41f185410e82 0xc2c39f414181fa)) (q (w 0x15e43a041418282 0x6ae13b81f48297 0x282a0a0c14b0281 0x15cc0fd41f58582) (w 0x1d040a583e907c6 0x181c20341418282 0x5060a0833e83f7 0x2d3213bc33512c5))))) (q (q (q (q (w 0x296c306427b83c2 0x311c3bc4315865e 0xab41ec43378282 0x12b419b88ce867f) (w 0x32c1f18a68866f 0x341c3824337866e 0x1cfc2c58bbe8713 0x6942b98ed10c66)) (q (w 0x259c262875b0bba 0x1e24351894715ca 0x1d143ab860d0f22 0x35419d83150992) (w 0x13b42938521002e 0x1d0446783370996 0x5043bc83e3095a 0x34043bf431581fa))) (q (q (w 0x2dac1e44337862a 0x24fc3c886c706a2 0x18343c789970f0e 0x101e1568c248793) (w 0xcdc1e4c4d30791 0x5043bc873b07ba 0xcde18a877f01fa 0x58c0118b330ec9)) (q (w 0xac40c783d887bb 0x3464495878506d2 0x24fc53b875d0f56 0x184c588801707ba) (w 0x5e0b1868301fa 0x1d5a1eec5690e7d 0xcdc46780170cda 0x5e18a877f0e8a)))) (q (q (q (w 0x183c0e9854107b9 0x1d5c50c875b0c02 0xfa41f187410a26 0x8c3b28315002e) (w 0x5e0a083150966 0x28643a2856902c5 0x84c289873f0eae 0x1d9400b83e907c6)) (q (w 0x15c43a041d38046 0x74e011876503a6 0xc560e983190eb5 0x8c41ae81f901b9) (w 0x194c314831305fa 0x19ac1f384310bf6 0x1d6c1608601062a 0x3f431583e903a6))) (q (q (w 0x233c01181410ef2 0x3f618580dd802e 0x1cfa0e9c61305f1 0x52c10940fd81fa) (w 0xf8c1f4801701fa 0xb441b40fd81ba 0xabc0c88ba48297 0x17fc37041f98102)) (q (w 0xb5201fc03f07f2 0x7606b811b003a 0x8c615781e90415 0xb565ee86a90fad) (w 0xbe60f381f319f9 0xc2e15181b70415 0xc2c11b82c70601 0x14b402780470896))))))) (q (q (w 0x1f5c16a85790c0e 0x11e17c88e517ba 0x3a2a17cc5991aa1 0x1f5c16a86070a5a) (w 0x79c07e42d597ba 0x7a402382d48617 0x24340118902808f 0x8c25887ea85ab)) (w 0xa8c14b82368627 0xcde0f48006862b 0x15121eec1e916e9 0x1f4c59707da)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,21104030033899525672078827244522545170),(2,6287809451250353056671672226349075),(3,96768164429864),(4,1805979735667294212),(5,58337054081508224680427653),(6,17047003262),(7,119860593524869),(8,127008962437172),(9,119860593524871),(10,119860593524883),(11,80273342496821),(13,18790686725),(14,11364455386441161318405),(16,2072697),(17,2040039),(20,8117414157133615939717),(23,103365100068916),(25,8449347462419258081413),(26,4686036004053637832752),(27,1387144423317872660),(28,309521583738395428196966457369),(29,7564011834922329342097),(30,66524010487833),(31,46524460644180556933683895065135751186),(35,9298199445277173030952),(36,470467693448185180483509993616),(37,1040435979339817095),(38,113949707990238809494560788),(40,140203236565127),(41,1148554808070226079),(43,153933305749511),(46,15301812327),(47,2213848002167801323525),(49,139103724306485),(53,14352044306644888641580),(55,79723788034088),(56,84121834545192),(58,79723788017704),(59,84121834528808),(60,84122371432488),(62,20771337609744868737031949235798843417),(66,292764215905869853),(70,41210530509533317509903960959219826808),(72,515044717463179285298995593348),(73,34712057827480193221319086663090532467538193948687),(74,10551893428619366842385),(75,170158797820741754382772532258128628187144),(76,9961593115210722435078),(78,71938096854073946101915783),(83,470469809068369506084565680265),(84,33551455035463848864268334),(89,66800272769640569601327237),(90,154486081830967),(94,315287712205078583),(95,2535563674878206155837746635513881),(96,42540367024654714735253421508955111557),(98,153936527040519),(99,12953264180),(104,37783396411902403402858525),(105,2801683),(108,1697926886896181303),(110,80273342496888),(111,84122639949876),(113,66497856775239681491230772),(114,1153061707037728927),(115,10000425012),(116,8117414155484079988869),(117,783716505653289012),(119,84122639835188),(121,10268876852),(122,1135033558256885833),(124,8322490475),(125,10000310324),(126,9798992004),(134,628937317546177834629358207028),(135,11363757335096324431892),(138,2029367048981818015752),(145,1040432129505288244),(147,4989982850318530796942535959953552),(153,1153061707843395774),(155,136901411913752),(156,623979815212817127169307402387),(159,91270472073256),(160,84122438516868),(162,1148544913740447878),(163,124531165755384482742116377),(164,58337644381824382372290701),(165,1130524462682316933),(168,139103321989175),(169,21103644608692004141345673642869235737),(173,4685909879624235917343),(176,5801467372029653294544076086067214),(177,16711688264),(178,15089999660526313381934),(180,572025876515373109),(181,940931155286215545140632002605),(182,68725987041340),(192,141304223694912),(194,9445746396615620681873),(195,9408852908468268966047),(198,5111711971772292256281481385705525),(203,106114013265960),(205,15238051006225121263671),(206,139103322087600),(207,9335160511064878538899),(208,548888),(209,1013416031312355400),(213,860287595594170409),(215,51177428023221085793878941840464576518),(216,10773348923201055662084),(217,95118829191208),(218,95118829854760),(219,125905692565544),(220,90718635196456),(221,125905154768936),(222,125905155432488),(223,614073271440214840638880809057),(224,140203236565185),(225,127008962355252),(226,125905155432500),(227,774709854475821097),(228,138553902006396),(229,1026915284114505769),(230,15385147566805177770004),(231,38384987943461728570342399482931388471),(233,63478344985992276066438654363905564738),(234,314468809206178739378416984084),(238,1697984061635018807),(239,114361021358189),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,127004801294376),(246,106115153993800),(248,138548733771828),(250,103366375186484),(251,4685936905620382269500),(252,8301741978034516303912),(253,1040455772025577512),(254,792318199059693735408094863385),(255,114859316620756205881958445),(257,68725986828317),(258,97317987590184),(259,91820295004200),(260,97317853143080),(261,792724804889280552),(262,96768164659240),(263,1365185175439622160390),(264,1148544913606451296),(265,1031448572635545640),(266,96768030212136),(268,14021065795818545004604),(271,140204712976574),(274,923344037020311688),(276,311992928758686608703401328670),(279,4612231007312170688537),(280,8523220010955307024424),(281,1261030437329993735),(282,1860174679707017271),(283,12483674284),(287,9445746397716004724881),(288,36573769426860688531464212),(290,66527768879149),(291,170437120548917),(292,103915459944500),(293,154489907060791),(294,14021110831815758454861),(295,11806281034482084618249),(296,125909249663172),(297,8449626707035758698537),(300,69219341880469543971930260),(301,11363685274753373151252),(303,1153060609539448989),(309,4259921471596003737765284261537266373740576812),(310,4095636594410694066220),(313,284381915163660232042497569126261164803325110203514911),(314,103374595666392860080226359),(315,4686035995257544826909),(317,7121294493397982355496),(319,123624471543818438381576233),(320,131402243891334),(324,17614096561584327188257083269163991089),(329,106114751782952),(330,631411987850383259507547480116),(331,11879702568),(332,544751954929949145337651363976),(333,8117436684477735870612),(334,15033630841),(335,106114751766568),(336,97318390079528),(337,11879686184),(338,1153060609606557869),(339,12953534641),(341,106114751537192),(342,12953460776),(343,11879456808),(345,66524816007199),(346,90169886015539),(351,846773051796784138341539028996),(352,12282388532),(353,12550823988),(354,12013690932),(357,7748474768760792842387),(358,227057674494007),(359,10330505473189151449105),(362,8053940326),(365,37781330178397317089099784),(366,103914923008052),(367,103366039732276),(368,103366039601204),(369,97867541938228),(370,846774597487591476),(371,103365100077108),(378,68723839295543),(380,127008962355364),(381,104465886920854),(385,436893149219332121),(388,1139536065150394423),(389,824250550828695592),(390,12819341489),(391,106115556941876),(393,16710942744),(394,12483698728),(395,1035907084031696912),(396,17181909175),(397,5091471663012079701385450131456140),(398,846784538473863567665070096430),(403,139103321989303),(411,1040432131048800296),(415,1153027620230922280),(416,106115557072948),(417,8449455560357066211380),(418,125909249695949),(419,103916399468596),(420,3813849425608767342576058227803715171034218500),(421,1139532766213562525),(422,9298023808194401632309),(423,9076667379610039926836),(424,4612231012262926155801),(426,1139516821416157343),(428,139100905775156),(429,139100905906228),(430,103366375276596),(432,869299743725125656),(433,103915527053364),(435,1135011021691519029),(438,188033132331111),(440,7047480478460130828312),(446,1396148323769294879),(448,136349710483552),(452,1000352270494192435406595129361),(456,127002116825143),(457,1031427681042202664),(458,106115691282591),(459,140200686117036),(460,126454038568984),(463,115464222261430136812830767),(466,1860056473481830479),(468,1153060604707446836),(472,1139536060319146121),(473,9076662876008936013876),(474,1711473419906539573),(476,114859759342613973703311405),(481,15237582629110666403887),(482,9150242665829321605160),(484,37783396452457892477943833),(485,15237582618116758192132),(486,9445746397714998100125),(487,9445872484210107981972),(494,9408879915220948369448),(495,14026547270),(497,108311694327940),(498,109411205955716),(499,116008275722372),(500,15369609380),(501,100062470783017),(503,716156463324733575),(505,125358017388676),(510,4612231013360290144292),(511,22951829511),(513,122105418783588137889579052),(514,609136323133350497794323972231),(515,9408708775684718436392),(516,226507784724509),(517,97868145918004),(518,84672462872628),(520,572017632325894206),(522,76169411045731338307141684),(523,1585320400047890441),(524,9408947465916823994534),(526,563003285842821180),(528,15053020595190753755202),(532,123625283092458096472244228),(534,32946918298147842523758608),(535,15237452008780970213426),(537,127005875363990),(539,307041169708493862060008423452),(540,21103644591356310488466181659103166495),(542,1135013217291935796),(543,1026943868463743049),(544,1035953271506673728),(545,15089733919008555704326),(546,6510207049),(547,228706807980061),(548,32988905840665),(549,1108012517094187174),(550,1062975421309206734),(552,572024227046350874),(556,707149264204210309),(557,138546787024920),(558,7121100811673621438516),(560,1148541614803247264),(561,63475837256996001871011892),(562,1013416028762390664),(564,269902968640626434001976442908),(566,67705306796760723930816564),(567,7637807818416556556438),(571,869284898573287476),(573,1585335794821341201),(575,68725986787357),(577,1139516820543406132),(582,127008962724045),(586,14161658060),(588,9445881521099196784812),(589,4021840609816753848364),(592,90169886793780),(604,32946918338680239438708780),(605,90170222338100),(606,103366039478324),(607,6510313542),(608,8264857501485405077600),(610,11363757328497979400217),(611,51177306242105847302383458256748224518),(612,572025880273715260),(622,126454038732824),(623,123709890871368),(624,69823350931511),(625,1860056468783693828),(631,135801968304254),(632,9445868003702573760677),(633,1139534415682314385),(637,76472675441731484377055377),(639,140203236532443),(644,9445881518898898518175),(647,1153061706232332447),(648,130857387475110),(649,2089209),(651,9408947487359112798260),(657,119696643127111071534956573),(660,9150566960191360868472),(661,43435608449032),(663,15436906723),(665,3568500365629460897859111363821633588982595588),(666,1148544913673683120),(667,66524816007215),(668,1031445274705821844),(669,218276009943044),(673,15237582618666513997855),(677,4612230989720119058468),(678,22952075303),(682,3800344566895902867503),(683,8523260544995784310824),(687,6247244621162348395399592877989894),(689,139101174235295),(703,227056332455986),(705,572025876515315765),(706,140202833731774),(707,14020088513049668362285),(708,7674624745370176069774),(710,77076658808251026444042385),(713,940944446718709452740103675948),(717,126456723087424),(719,9445804942310728138925),(720,1035953265466482729),(722,6510305309),(726,1648378493358686254),(734,1148557009912193183),(735,631412290081838163164841181236),(736,1144045712428351662),(740,572010485164548151),(741,1148544912532709552),(744,140204712960188),(748,9371806280889344049310),(752,122113314269300151913193513),(754,1878068121399894035),(764,3579082721600297181204),(767,1261048031395127301),(778,139100905914420),(781,125906699190324),(790,1139541562978214096),(795,136347495751781),(796,126459138613289),(797,139653412798585),(798,35737684910105),(802,633901773380099974109601497140),(805,14093884496544365289527),(807,38387859362265205253349407),(810,9408979010907908071607),(814,1035927981531652233),(819,270246217768968212),(820,1139494275453984792),(822,17114800321),(825,81922609283096),(827,114859316620756203868667949),(828,124807187562548),(835,118479379190005248588890142),(837,37783433282871452972195881),(838,53331213467673),(839,9408947493956987871391),(840,1787965337157812228),(841,27717001326),(843,1823994134176776196),(845,7748326147773932134452),(846,15385147558008749203476),(847,1040401339421261879),(848,292766964819312671),(849,3547445),(851,178283314408939000453610389508),(854,124805576818740),(855,3481873),(856,13023761630398553096200),(860,421967749281309754024528143833368843452437),(861,3350805),(864,3449113),(866,3514649),(867,3547417),(871,3514655),(872,3547423),(873,17614339905927684190041041413173665798),(874,3219749),(875,3252517),(877,3350821),(879,3252519),(880,252559716987521837668862312452),(881,15237582629114357489719),(882,1040437629077045423),(883,1769972931565568044),(884,4612172442925433061431),(885,1783483730447679532),(886,14499618272979467206722),(887,1819512527466643500),(888,1842030525603495980),(891,1176501089039917271056484411686916),(893,1585335794821341257),(895,1126035161940942995),(896,37783433354930146722947097),(897,66524480446500),(899,270246217769000985),(901,4686022490505305563183),(902,16948995716527066676862577939511820292),(904,3547447),(905,14794766178158820032578),(906,1148557009710604447),(908,1148548762098712766),(909,16710893592),(915,3547457),(916,824250001945468991),(917,227064654323767),(918,56627600498695),(919,104465886683271),(920,9445881510652964102334),(921,3481929),(922,14942340130748496445506),(923,1002834798520928812165306195989),(924,14610298737421724516418),(934,188574768013374),(937,51177306242105847302383458256748167174),(938,124826276595932303762595861),(944,563017030140919868),(945,66195809783272061550067844),(948,207266331238429),(949,9408969986661927780404),(950,68727597703197),(953,138555176222744),(957,140202430685341),(958,2535563674878206124311999018115092),(959,1008886589873487968),(960,136902083084312),(966,2629913),(969,7084373967159050666048),(970,15301812265),(972,68725987041350),(973,51177427936563469212387987541813526534),(977,5866771763054439981108),(978,14093884495994609451063),(985,725163654659670032),(986,1153060608667033757),(988,106115557081140),(991,1491011),(992,1117012568181407864),(997,12130544221903226470881691335905116169),(1003,138553901154425),(1008,139101174472756),(1009,1153060606586519697),(1015,100615985537171),(1020,1148556458747240655),(1022,479170744280076426255279550720858522984479),(1025,9076838541686929277061),(1026,9150409303414520447096),(1032,2398324453952106733576),(1038,1134989028707237940),(1052,188023938277415),(1053,1148557006153965620),(1055,623989487800123290906336002184),(1056,1396151622304153631),(1058,3556974611),(1059,1946361875),(1060,69827109068855),(1061,140754468184116),(1065,9408852909568585605265),(1070,860288146155643045),(1076,1010191112170163810792387452994),(1081,8080520668986331078804),(1082,136904499298328),(1083,3800358077694650589209),(1085,136902150971549),(1086,572025879401054268),(1087,105011884302391),(1088,16711139400),(1089,180758892735805324996622098452),(1090,16710696984),(1091,69825498677310),(1095,8523276319),(1106,9445602257235134111805),(1112,125351238369321),(1117,864777998397079607),(1119,1153052361860325581),(1121,1153061709319733421),(1123,1396185707164639263),(1125,16710697024),(1127,1116972980930379896),(1129,1139542110049198132),(1131,1148518522240204950),(1136,97868213100596),(1143,227053513662495),(1148,1153027618150424628),(1149,69827377479735),(1154,6752310062980900307046),(1161,2150158270771006118239077379776518),(1163,562985691240636447),(1168,188023401234505),(1169,188023401234511),(1170,436899743067701256),(1172,9076694405056833142919),(1173,210015244755006),(1174,1720444885032951839),(1176,68723033743385),(1177,122406174390860263425384454),(1178,3800358072196891090951),(1179,4697825300),(1180,4697825288),(1181,108313439240333),(1182,68010194789996373361197108),(1183,3383639),(1184,3383607),(1185,154485544902694),(1186,279253417023709204),(1187,3416445),(1188,77380661366797576711749703),(1189,4685909887870908629023),(1190,563017030409396301),(1191,130857387319462),(1192,869295344537821319),(1194,194072325636151),(1195,188574767497271),(1196,10537312308),(1197,2801715),(1198,170428463505461),(1199,14647975842557651525650),(1200,3383679),(1202,136902083346496),(1203,11363757328498918924313),(1204,12840474159157208514588),(1205,4611924736697375596552),(1206,10268639304),(1207,8053653528),(1208,69827109068831),(1209,22952075271),(1210,9150310206077084893214),(1212,100616321007668),(1214,1720444884026253343),(1216,869283249036984350),(1218,140204712886460),(1219,124809335308436),(1220,3137889),(1221,25703489616),(1222,9445881510652762488991),(1223,10268442696),(1224,279256165937225748),(1225,1117018059967357001),(1226,210015244214327),(1227,3514721),(1228,2892097),(1229,135802303709236),(1230,3579028674008131797040),(1231,77378373754329416970010781),(1232,139103724937380),(1233,9408623198495705374772),(1234,123708011438132),(1235,100616321081396),(1236,9408636702147627589684),(1237,1540401500554412039),(1238,123153423327328),(1239,9445881489758954430617),(1240,176480810377236),(1241,1026943868463800416),(1242,869283249036443676),(1243,3800322047248498556969),(1244,57429843203460139597349006),(1245,6510215238),(1246,86321931657268),(1250,227053849264183),(1251,109411407282228),(1252,1108016365720846542),(1254,562985691710414901),(1255,15238051006225121288247),(1256,262470492037476332793191841836),(1257,12617670708),(1259,9372053975568166846516),(1260,1148524019664019609),(1261,1040435979809374260),(1263,544965795038658580),(1265,69827377504311),(1268,140203236270263),(1269,69823350890549),(1271,207261632897031),(1272,3416373),(1273,1013416031312674868),(1275,1148524020133937302),(1276,1139547609687924788),(1277,140200551833772),(1278,16979828788),(1279,17114833145),(1281,725165861937872926),(1283,66524816048176),(1284,631424381885793075820741197876),(1285,103366039642164),(1286,9335052421375286984858),(1289,23623114829),(1291,27717001278),(1292,69825901109303),(1293,1153060607593136180),(1294,140750441668765),(1296,292768064666525749),(1297,139103590424753),(1298,15369019444),(1299,1391681012522254396),(1300,14020097521897922011165),(1302,11363649245956354228265),(1303,9445746397716004708497),(1304,1148524020133584948),(1306,571992890830938150),(1308,5152286693895557650829802397114504),(1309,628941247145531512119742349454),(1311,125906027847732),(1312,27716411430),(1313,3449175),(1314,626467483461876802519519363217),(1315,125909249400884),(1318,100616321048628),(1319,633899657833711630902858481830),(1320,9224480046622017282195),(1321,842263300809064500),(1324,563003285305827357),(1326,4612235510914415722556),(1327,1387141674270367780),(1328,9445746397714998091933),(1330,125909249327237),(1333,572024229395660862),(1334,135800693096500),(1335,139101174481056),(1336,292768064330965021),(1337,9224480046622017282231),(1338,314470321470415540720478142508),(1339,3514711),(1340,1711436585125773363),(1341,4686022487209253806111),(1342,1711437685778513980),(1343,15385147560757058314260),(1344,436899745752399932),(1345,53332488634438),(1346,292766964819337247),(1347,572025880273846364),(1348,140753461969069),(1349,193528878342224),(1350,153936527171609),(1351,315287711735259167),(1353,140204578291884),(1354,140203236565198),(1355,69218234859630892633464852),(1357,38486598393894),(1359,2150098845719447346883892655210500),(1360,40136872370201),(1362,940911809890787226538344153148),(1363,74962182358064795186700327),(1366,9445868003702573760684),(1367,562980193548083225),(1369,153934379556881),(1371,130855843790957),(1372,1002816059322052934992117514246),(1376,8117414157133750182035),(1379,1139547610896007344),(1380,1148544913472233662),(1383,9371594577066536345673),(1384,141303955308668),(1385,1126021967331451037),(1387,4686036011199792324653),(1391,139104933036225),(1392,74959046177398833338679416),(1394,11363757329598631878681),(1396,279253416017076232),(1398,7121298999746992791697),(1399,17114833101),(1400,1396151622304055327),(1401,9445881522749001547966),(1402,13826056326),(1404,122113314174702019548659741),(1405,1860056472005189694),(1406,170427993727014),(1407,812155164439587352626661474312),(1408,1157563659410440256),(1412,16710893640),(1414,22952239174),(1416,563017030140600349),(1421,1585320401323008073),(1422,1071986468787331217),(1423,7674714813513627435144),(1424,1441187618913329169),(1425,8080394567646874599564),(1427,138555176222816),(1428,7121298993149788815517),(1430,1441220604597764125),(1432,140753461944496),(1433,22952075337),(1435,9445881489759759761553),(1438,2454434025279855001543575337312281),(1441,86871620378757),(1444,79167588868105),(1445,14905446628855839596585),(1446,106115557081245),(1448,9445746381770133455005),(1454,19949194611137382822494212),(1456,1153027620096696465),(1457,1108012517295775942),(1460,69219120722229034256801932),(1461,193520556695625),(1463,9445602263833748177041),(1464,170427993604115),(1468,126451957956649),(1469,15436029993),(1473,1148557009710989532),(1480,67102135271649454511538321),(1481,1135012671898640540),(1483,1108016912255041711),(1485,572017630178164784),(1488,100066162565253),(1491,66497856797758229383905413),(1492,572024228388806687),(1495,16980582646),(1496,139101174472878),(1498,1720444885033402430),(1499,1720444885033033759),(1500,66524816064560),(1501,9297978754048064987190),(1506,14499438108649850052614),(1509,421967749342159459622661963987299036446724),(1511,1396151622304178207),(1513,139653278580857),(1514,125354929758238),(1515,125356540370998),(1516,819741998432395327),(1518,138553766936697),(1520,4612230989720118878237),(1525,1153060608666992797),(1526,6913040408),(1528,1153060609606402205),(1529,6493974569610130817105),(1532,126456051998774),(1533,9445881522749001416894),(1534,9408965512752000385158),(1535,869298093987987519),(1537,9150598493085333971064),(1538,572025878663102526),(1539,170428463505427),(1540,869299739899117598),(1543,846783026726185151529126215684),(1544,193520556793885),(1547,725166955476254736),(1549,4612122911576070422557),(1552,139653010940109),(1553,11363757328498919055401),(1555,210015244214303),(1557,208924121587772),(1558,2576128490155799620174094440783916),(1560,208915598762076),(1561,1711436584052031547),(1564,572025878662783005),(1567,7139717697535322551235190590914604),(1569,11252991316006586122306),(1571,8120377364),(1572,1441221704109490231),(1573,4095636594410358423596),(1575,136354542321688),(1576,136905774383158),(1577,25636626539),(1579,141295700901952),(1581,77077544396099340535857192),(1582,12987642814170781196361),(1583,136347495751721),(1585,1441221708136063035),(1586,108312969494662),(1588,1441220604597854239),(1589,1697891148070354969),(1590,1071983717189468310),(1591,1148555359436914878),(1594,1720513058646966399),(1596,210015244754991),(1597,1010196854899879905402200621122),(1598,1040437629076996246),(1599,8412706204991989383300),(1600,7637744768021773295756),(1602,571995639274446879),(1603,53331213099025),(1604,140203236565158),(1605,123323420585954960200024130),(1607,9445602263833748308143),(1608,572024227247915039),(1609,9150287690829337731133),(1610,9408979010358151995549),(1611,572024227247931452),(1612,123323420671528301392150594),(1613,1117016417478754424),(1614,136347495735337),(1615,136354743648297),(1616,15238731167973737021567),(1618,9335115471767049961629),(1619,140201625657503),(1621,1139547059999326328),(1624,4899151879),(1625,1153027619290603581),(1627,18791702553),(1629,139102986444974),(1631,572025878663102524),(1632,1860180168674123855),(1634,77380661402830224773333190),(1639,9445602263833278390417),(1646,1035953271506206761),(1647,69823350890544),(1648,572024230268117084),(1649,210015244755054),(1652,9445746396065931976861),(1654,9445881521099733590175),(1656,63475505413779753958277267),(1658,130307430326404),(1659,4685909879623765975069),(1660,11437445232199360462895),(1661,74357461126311749398634631),(1666,7674638256168252850309),(1667,1441220604597739537),(1669,125354795540508),(1670,125357211459648),(1672,14020088513050138124341),(1676,193520556646417),(1680,1139548160517742812),(1681,1153060609606852828),(1682,4686035998006323879967),(1683,995365345026359356),(1684,123153423269929),(1685,140203236270257),(1687,2801787),(1689,53331213467665),(1697,68725987049532),(1702,9408970011955728621740),(1704,129757876101284),(1705,227064654643327),(1706,8781713153955353460868),(1707,126454307168284),(1709,129757876101316),(1712,136905774579814),(1715,633901773380063927714825642046),(1722,8389402715),(1723,991299),(1725,32040334654432609967423492),(1726,15385147558008749203492),(1727,66524614680629),(1731,153935184896025),(1734,1153061707238989983),(1735,122113314174702019414515753),(1736,27717591122),(1740,5679327248739455240542899692257284),(1743,1153061709118496990),(1745,572025876515356703),(1746,2801731),(1751,16644243553),(1753,1153060609606557853),(1755,1153061706232479903),(1756,1139548160517439645),(1759,1107986124788383891),(1762,1441187619047546897),(1764,1720444885033033783),(1765,1441187618577842207),(1766,139646433288233),(1767,292764214429392915),(1768,139103590695076),(1770,153936527040529),(1771,1387141674270367764),(1772,9408965508355497320620),(1775,8120377352),(1776,9445746397715199426717),(1779,1144039658134233161),(1780,563016478237302832),(1781,572025880273494071),(1786,9408852908469007302810),(1788,1396185707835744306),(1789,1396185707835744309),(1791,572017632325795902),(1792,4685936905620382212137),(1794,16712122561),(1795,7563957791726800871560),(1796,140753327743152),(1797,77077101530108245583274134),(1800,140204712960220),(1801,1148524020133838998),(1802,138553901154345),(1804,154489907322959),(1806,13826056329),(1811,188037292548134),(1816,1040435979809603750),(1819,140203236311206),(1820,1040401341031653431),(1823,1108016365720846471),(1828,27716468791),(1829,9445872513898734149806),(1831,74357719596934551949320338),(1832,15385147558008279416877),(1837,1711436585125765173),(1840,563017030140698653),(1841,56629747982344),(1842,56629748113433),(1846,16711688375),(1847,1116971880478351369),(1849,1711437685778645084),(1852,436899745752342559),(1854,125908712800453),(1856,77078319199902630703136940),(1864,207262639964215),(1866,22951977030),(1867,59847953106111429574983815),(1869,11363464594523139940357),(1872,1711437685778645052),(1873,3456759802610970293228846919682433648594984981),(1874,69826370871351),(1875,11807303351597028188180),(1876,227056064020553),(1879,1387177408666705956),(1880,1720444884832018511),(1882,1540401500554076167),(1883,262474118076930293647676858374),(1885,14905541226988472623148),(1886,170435509936181),(1887,1026926276277510208),(1889,1144019320927789214),(1890,207266465685566),(1892,140203236565190),(1894,14610298723676822274079),(1895,1153061709118496958),(1897,1153061706232357023),(1903,855784545655709831),(1904,14905446628856175190060),(1911,8523220015354763010198),(1915,139105067114660),(1917,1139516820878991505),(1918,140200551743647),(1919,11806208975238779478053),(1920,14905446628856040955950),(1926,66497856775238581576958099),(1929,783720903834050715),(1932,105015642783903),(1934,2398315440155648008200),(1942,106115691372716),(1946,11438305440069153259539),(1948,1108010315655078054),(1951,8264965591174996852832),(1957,123708011634845),(1961,9150409306713055330424),(1971,9150301217023463555192),(1972,1153052359846658182),(1976,9408956492908697215096),(1977,9150337241971252297848),(1978,1139548160047980764),(1979,716156463525953590),(1984,9445746381770133381279),(1989,9408956494009484279928),(1999,20736843796),(2001,1035927981732978822),(2002,139104933044453),(2003,51510140682738183577860897397419638814),(2004,16040648841),(2005,9445602257236141539471),(2006,824242854582845512),(2011,9076838540035581272207),(2012,16980582629),(2013,1026943870611431520),(2016,53198602834803988945272968),(2018,13826056335),(2019,9445881522749001294014),(2025,1139547607807819828),(2026,837764099362381959),(2027,1117018059967111209),(2037,135804451586196),(2041,125354527105048),(2042,125359426052120),(2043,9408875428115404546150),(2045,34088551653384),(2048,1148557005885464733),(2049,2801755),(2054,512560070679870683213390626860),(2055,1148540514217484360),(2059,153934379556871),(2060,2150158270771006118245676664365097),(2063,140204712976577),(2066,1153060607593136285),(2070,8781690544688220807176),(2071,5192910944804508034723052925460600),(2074,12618969216237137240071),(2077,122113314174702019078856733),(2079,124807321936022),(2083,1585320400316342301),(2084,1035953273654157408),(2086,1441221704109383721),(2089,15436030053),(2090,15436906617),(2096,32988905807892),(2098,12617699060402448547844),(2110,14094960859603549184078),(2111,207266465194039),(2113,2251609936497299083896645445173292),(2115,8117414157133615865989),(2118,512564606734553706001419346056),(2120,96723437632118461076832287),(2122,210029674094719),(2127,1387141674538803220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277c45381a317f1 0x261c065860d009a 0x6945bd844d0376 0x23941f4848d0b2e) (w 0xfb421384230042 0x1a142eb404d89d2 0x2a5c4568425855a 0x1f5c22689870196)) (q (w 0x12342cb81bb0042 0x109c211848707d2 0x15e42b684e907da 0x109c246404d809a) (w 0xcbc7cf82d88857 0x109406587f11166 0x17bc4c38d211232 0x165c0d281bb089a))) (q (q (w 0x241c2b8848707d2 0x108c02688e30856 0x12bc27483ed084e 0x165c212404d895a) (w 0x10405b4425890e 0x3dc7a940418176 0x10ae4ac8476884f 0x177c254855115f9)) (q (w 0x8dc09a80fc8863 0x3282226c1ef03e6 0x11c64b0893f03d2 0x6c223bc07101f9) (w 0xae475782d3003e 0x12a636a86e70652 0x22a2274c37b1d89 0x40407e44fd8422)))) (q (q (q (w 0x3fc07e4521820e 0x4d416545278206 0xb2e2b488ea826b 0x384a2a0c1b91499) (w 0x29922a2c10703ce 0x65a2a8c52d037a 0x23a42ba904903d2 0x9a61348eb68ab3)) (q (w 0x3be07781b905cd 0x159610a8fa3027d 0xbec180885d000d 0x16060f082368af7) (w 0x235c4fd82c705f6 0x16a615182148b2f 0x4bc0988fd501b9 0x3720b8c17102e6))) (q (q (w 0x23c206ec1070202 0x25e22e2c4b1135a 0x6f407e45c78376 0x15640de813e8b9b) (w 0x23c408381010efe 0x171447581e90962 0x3b1439488288ab3 0x23ac0f4860d09d2)) (q (w 0x31f414f800689d3 0x22a447581e90ab2 0x8447985c509d2 0x36fa274c4b111e2) (w 0x1c403b80fd0202 0x181c0f484e90ab3 0x23c469485c511d6 0x15e447844e98962))))) (q (q (q (q (w 0x3edc0b745df8962 0x9642f68395046e 0x125c09781350192 0x3b409480710efe) (w 0x1b7479a80031012 0x177c2a884a90982 0xf0c06c88a91302 0x184c47688bd15ae)) (q (w 0x1c4444788290f0e 0x224c30687910d46 0x23c401088f309d2 0x23ac29685310962) (w 0xf8a001c8d90b8a 0x84c25d8a6d1c7e 0x3cc29685510376 0x22a432585a70af2))) (q (q (w 0x184c46c8003018e 0x1e1c4b085c511d6 0x23cc27488930c1a 0x3eec25888f10042) (w 0x23aa001c4b111e2 0xc47a82110b8a 0x2e041800a826b 0x1a1a041c2c913ed)) (q (w 0xca484f42118dce 0x20e080808284b3 0x7a41f1c9ad11d5 0x13a42ac800689d3) (w 0x23d425888f10c0a 0x3cc23644e98006 0x69446c80fd0a96 0x1c106807100ee)))) (q (q (q (w 0x12c4478802111e6 0x13a444981351152 0x81c25d80fc88db 0x1a6a2acc07100ee) (w 0x31bc0e78167092e 0x15a447581e503d6 0x23a40dc84c111b2 0x20a40d98efd0376)) (q (w 0x7445788a030ed6 0x3cc30687910e22 0x8447981a50a96 0x4d445484b111e2) (w 0x1304094800311ea 0x6942a580f30372 0x7445788829042a 0x23cc30687910e22))) (q (q (w 0x22a425888f10042 0x2bf42ac4167826a 0x1e4438881d102ce 0x11b425888f10c1a) (w 0x3aa0b3c4e91126 0x1c44596880915fa 0x22a430687910e4e 0x23c401088f3026a)) (q (w 0x15020e7c1d10962 0x79c08080fd1bd2 0x8140e788930b2e 0x12c4478802111e6) (w 0x4d4454800311ea 0x181420c41cf850a 0x10666e58828840b 0x69477e80a7027d)))))) (q (q (q (q (q (w 0x10644d181310a96 0x1e443938b2d1012 0x23d410288930c1a 0x23cc09a88a90006) (w 0xa1425888f10042 0xc541578297039e 0x23c469481670546 0x10ec24d40038962)) (q (w 0x4d62bd813e814f 0x59e17e830d0419 0x73e1bc85ab1769 0xd043dc81e1069d) (w 0x8dc0d98214840b 0xc6a1a7c1e3008a 0xf3c2ca8cf5005a 0x36cc1ab87b509f2))) (q (q (w 0xb606580d5102e 0x71a18dc1e50895 0x2a246a640318062 0x8da1e7c5af0a6a) (w 0x7ac1064419853e 0xf360c983cc8897 0x24243f58ae51019 0x13060c9899e88db)) (q (w 0x3f21a7c34f0419 0x3e00a8013001e 0x172c59880138902 0x562d784ff055a) (w 0x1894153852507b1 0x1702274cac91d9e 0xd9e1eb85d306ce 0xf4c1ae81b31e59)))) (q (q (q (w 0xbe21ebc2ad040a 0x3dc06042f9836e 0x17dc2fa8017060a 0x3edc05280a30bde) (w 0x13042d981ef0506 0x28e1cd86070fde 0x83401381eb00f5 0x14b40dd8213042a)) (q (w 0x168c0db853e804f 0x1c403b8016814b 0x15ec0da830a8183 0x6de16480c0836b) (w 0xeca109c1b306b9 0x84a06fc10101be 0xdcc0fe421386b6 0x1dc20fec2e90f7e))) (q (q (w 0x3a182c1b10dae 0xed4488430b9c0e 0x10be25b842e86b7 0xd3c10a807701f9) (w 0x26f40758a53052e 0x164a075c1bb0976 0x14240074305860a 0x14263378585096f)) (q (w 0x20b2292c0a1001d 0x8320fec90303fa 0x2045f9453583a2 0x96424d81cc8ab3) (w 0x1b5c0d883fc8af7 0x5ac6348ecd0936 0x1c9c3c489470d46 0x3aba1fec60d0f22))))) (q (q (q (q (w 0xff41148617060a 0xa4423d857b01ae 0xeec13084a90dea 0x5ac3c78997140e) (w 0x1c9c3c489470d46 0x8a6197860d0f22 0x5f4705858d001d 0x1a8c393816a860b)) (q (w 0x1ae43c489470f22 0x1a8c087854b0e22 0x16a21fec60d0f22 0xc3410544a98366) (w 0xc3f342f785ee 0x30418a83368af7 0x31b47188101074e 0xe9e2d781e9129e))) (q (q (w 0x16361ee85f703f5 0xbec2c6804f0289 0xf742fb81e9073a 0x51616182de809f) (w 0x5dc04382a10175 0xa863018cc48177 0xe7614b81e5000d 0x36c6bf806b0d65)) (q (w 0x6b4002c005003e 0xffc06986e080d7 0x24fc4ae8a410706 0x1b7c79a869087bb) (w 0xa8418a859e8b27 0x180c283868f131a 0xa8633784ff0b5e 0x8da100c20113bd)))) (q (q (q (w 0x9241a145178a2e 0x23ac00888e88493 0x6aa1a1c56f0aea 0x308a0d5cc8900a2) (w 0xca46194597856e 0x9861308c3e8b3f 0x168e1458333140d 0xc2a182c1050609)) (q (w 0x3a14ac29500e6 0x16bc33784ff117e 0x16a603287ca8617 0x5a272c4e5001d) (w 0x1bc03a814d025e 0xabc70384f70112 0x17060dd820a802f 0x852019c1bd0065))) (q (q (w 0xe447245c5837a 0xe63df8891104e 0x152c3b48005021d 0x1e4435187110fbe) (w 0x1c6418d8a92800b 0x145a2e9c5af18de 0x322429681c303ca 0x86c25c8e5a8a2f)) (q (w 0x50607881408437 0x1e5225cc1891c0d 0x38da2efcb7b091a 0x149405c45f383d2) (w 0xabc292c1771c0e 0x5fc2b145f580f2 0x1826242800e8bf7 0x14961578e070a4a))))))) (q (q (q (q (q (q (w 0x2ec230bc4b50dd9 0xabc19b462383c2 0x18a60c583d08c4b 0x18ce53a897d13a1) (w 0x18fe6118a2d0935 0xbec11c82c70b01 0x1a8c753458185fe 0x5dc292464d8e4e)) (q (w 0x98c368815e82ef 0x16ac3198b9b0f5a 0x17d43e64217842e 0x462131c47308fa) (w 0xd1400745ab9286 0x175c2e785ef0b72 0xda42c08eba868b 0x8dc16382fe8b03))) (q (q (w 0x15c448345f59e32 0x203407687ea8c67 0x3744018853c8ca7 0x19d42ca8d230bde) (w 0x19664d883ba8063 0xbec05281e10be9 0x1bc07e465ba07e 0x19bc530800e80df)) (q (w 0xd1232fc17b08c2 0x229a1a2cd230b2a 0xa4c64746638ad2 0x348c30f83448cff) (w 0x60465d82ad068b 0x1a262a880fc8d0f 0x11d623a898b1d61 0x421c04080750531)))) (q (q (q (w 0x7840cb429982f2 0x63c8438075169a 0x1541128e6e831f 0x544193889c832f) (w 0x16547048caa82a3 0xedc0c082ad0d0e 0xbec31183d2844b 0x188e5138dd6864f)) (q (w 0x139e27b84e7001d 0x32fa27bcc810f81 0xa0458e4687865e 0x95412b8041016e) (w 0x2dbc1ec839b1e5a 0x106342848b0332 0x233a05bc671135d 0x238a12bc3ef08b2))) (q (q (w 0x2a4c6ec42818c66 0x22b456f890887df 0x32cc60244598046 0x197410a468f997e) (w 0x15c4456465d841a 0x242c34389088d2b 0x1a662b488948d0f 0x45a34dcdcd1215)) (q (w 0xadc7d341179cde 0x108422190608d4b 0x1572354ccb1088a 0x3aa2359c52d03d2) (w 0x12ca35ac6bd0bc6 0x2f2a35cc8b302a2 0x742a786cd8bca 0xadc17789950cee))))) (q (q (q (q (w 0x153e67189470c26 0xe2c29286170e2d 0x46c12c805500d2 0x274789438b82ae) (w 0x34147a988cf08de 0x27624280a10b12 0x1f047a981491645 0x15c400b829907a2)) (q (w 0xe2c065809d09ce 0xac42a7889d0fde 0x3ac43e685a706d2 0x346463c8ce31256) (w 0x1d743d58179049a 0x1c4436386a3128e 0x1d2449f8a771026 0x23341b68b110e9e))) (q (q (w 0x184c3f888b3121a 0x238c48386b91232 0x122c0c28366813b 0x162c73783690996) (w 0x1c044b589910c46 0x184c40980d50676 0xadc34289191236 0x238c3f88571055a)) (q (w 0x22946eb4149920e 0x1afc35e89f1138a 0x120481742998236 0x10944c943678846) (w 0x238c2b88685205e 0x2c8c0a58ad28717 0x121c60187c10ec6 0x39bc14c80cb0716)))) (q (q (q (w 0x1fc42b882ad07f2 0x1a14276836711c6 0x52c245838a8297 0x526483814909da) (w 0x39bc08b86b512d5 0x1020a5c0d511c6 0x52e3f8814b0562 0x22740a58f4b1025)) (q (w 0x27447889750292 0x1ae448c81571166 0x28ba04ec91b120e 0x52673781971806) (w 0x24e20a5caaf0fe1 0x1dec3e08197832e 0xfe43f8814b1026 0x61a0a5cca711c6))) (q (q (w 0x12cc6538c9b090e 0x52c44e80e50f82 0x246404e8671194e 0x27645989070d72) (w 0x181c0f48f3903f5 0x162c24585d68297 0xadc4b587011cde 0x19dc75b41878fe2)) (q (w 0x27c44a383c304b2 0x46c1fd86bf0d7a 0x13b40a48299022a 0x238c48681871026) (w 0x1fc444e82b70d0a 0x24642a382ad0c26 0x2874409414980c6 0x238c034896b030f)))))) (q (q (q (q (q (w 0x7ee3f8889d056e 0x1a143f880d5030d 0x540a4891a830f 0x18c48c81fb030e) (w 0x256c4b341498d0a 0x27c403189190fe2 0x61e35e893f0d7e 0xa6c1b38427024d)) (q (w 0x28c27682b1054e 0x46a051c6070d0a 0x28c40980d5030e 0x5241cd833f00d2) (w 0x36bc47889750d0a 0x238c0ab88b3013a 0x604193409d8fe2 0x5e459440a3855a))) (q (q (w 0x1c3c53b8972824f 0x19dc3778bcb0d2e 0x33c27187970dfa 0xe1430982b701ae) (w 0x1b920a4c8fb06fe 0x2d342d981ef129e 0xce455b862e830f 0x9660e08fd683f7)) (q (w 0x25843498c790151 0xcfe35e8e19064f 0x1b0c065873315fd 0x11cc737811d0532) (w 0xf346f08853092a 0x246c27684610d0a 0x64c47183f9190a 0x2744188aaf1026)))) (q (q (q (w 0x22cc3f881511232 0x3e2a14ccdaf11e2 0x321448d8299032e 0x2abc40988e307f2) (w 0x54448c809d1062 0x1fc44598daf11e2 0x1af449f836c832f 0x10440980d5022e)) (q (w 0x241c0cb889d1e96 0xab46d788f10fe2 0x9bc0b041179166 0x1b243bb85ad0442) (w 0x400c06986510a76 0x1b3c53b87ad0bfe 0x392438787110d7a 0x2abc1c388c707ee))) (q (q (w 0x33ea0b0c613190a 0x834012807b0086 0x181c0f483370082 0x5448d8161113a) (w 0x1fc415681170a8e 0x2464342809d1062 0x22cc6d788f102a2 0xe845a8407b91c6)) (q (w 0x204c48d84e91a56 0x15c45578161120e 0x1fc404e8831113a 0x23c40a889190d0a) (w 0x1ec47188b31b5e 0x544498891880f7 0x1fc44598daf11e2 0x36bc7a588f0813b))))) (q (q (q (q (w 0x274409807b1166 0x2760f4820c80f7 0x1aa208bcf711929 0xcbc65f819789a6) (w 0x1540bb8e6e8443 0xa661e2817684df 0x253c49485ef17f9 0x40044c2438b8aba)) (q (w 0x35426b89248743 0x1ec43b88128787 0x246403189070fe2 0xd2c3e043cd91c6) (w 0xd9c14b819d1806 0x19ec27583cd204a 0x42420cec9190966 0x1a5c12e8f8b1e02))) (q (q (w 0x13cc0c882af1c0e 0x18406790250e4e 0x204c3a780551cde 0xdb46588939126e) (w 0x23340ce88310c7a 0x13ac3f8807b121a 0x241c1fc84b30cf6 0x2a84471891900c6)) (q (w 0x2464031890707f2 0x197a031c7f111c6 0x246c0cec4ed0ef6 0x18c259889d0b06) (w 0x9541a6434b80f6 0x2b4c59188730c4e 0xebc5308508869b 0xa621b3c66f0c0a)))) (q (q (q (w 0xedc06587ef069a 0xd9c1a5429980f6 0x1fc422488128697 0xd3603d8063065e) (w 0x1c9475381af014d 0x1b144f8869d039a 0x29e197811f0d7e 0x2bc05884530131)) (q (w 0x1c8c4b086af19c6 0x1bbc1c4828d0e3a 0x184c64b836f06f2 0xa6400b8c028133) (w 0x63403f80990f9a 0x1aac27686ef0472 0x35c0678bc50d2e 0xde41b780a70196))) (q (q (w 0x24344668cb1192e 0xcbc31588e3076e 0x12cc1a6817b02ae 0x18c4f1889d0c26) (w 0x7e200bc07b0fe2 0x2660848f53078a 0x5c48d85070695 0x227200bc34d0966)) (q (w 0x25044838bcf0be6 0x246c35e83f507f2 0x20c46d1811d1272 0xcbc3f888e3002e) (w 0x2a7a00bc07b00c6 0x325c44181a906de 0x35478e88471962 0x238c48688cd1026)))))))) (q (q (q (q (q (q (q (w 0x184c00b832f0fe2 0x16b2057c06300f6 0x136c6718571083e 0x69c2c889611afa) (w 0x3aec01a871d0e3e 0x1dd43ac8b4b0bc2 0x33c5e284430d2e 0xde41b780a701ae)) (q (w 0x184c1978cb1192e 0x243446680af0286 0x12cc28a87f111c6 0xd603d801700c6) (w 0x241c2bb8ec911f9 0x246c49c83f507f2 0x1fc44718017006a 0x18bc0ef8ce2802f))) (q (q (w 0x3aec32687a10f5a 0x3544238c970d2e 0xcbc48688cd1026 0x12cc245806100b6) (w 0x5c0348e6f055e 0x1ec30987f111c6 0x14045c8403580c6 0xd40bb80bb0132)) (q (w 0x368c4f18831113a 0x15403d8063065e 0x39bc24588e300d2 0xd625987f1002e) (w 0x6447038f8b1bc1 0xd448d866f069a 0x39bc034848b055e 0x238c259801700aa)))) (q (q (q (w 0x7a477740178fe2 0x110c8018c8a806b 0x3864200893f0ece 0x47449c86bd0d8e) (w 0x18e393824e80c3 0x1ee590878d1565 0x4a204cc4d31a85 0x1e407480a7900a)) (q (w 0x28ec2358fc4815f 0x6547d580b88163 0x32ec3e6847300f2 0x1d742658d190a3a) (w 0x238c1568a17110e 0x78409080068177 0xf4c44e8bb10146 0x2ec1b4838714de))) (q (q (w 0x17ec41882ad0302 0x241a051c0171166 0x246c80f80bb8c6e 0x22cc11288fd0146) (w 0x16cc24e8cba8147 0x288c2ca8d5b0b9e 0x238c2b889071fae 0x22cc48c81810146)) (q (w 0x5fc0c581be823f 0x115c58d80a88243 0xdb4255900318f2 0x24fc4b08693132e) (w 0x135c51487970f3e 0x55e48d88e3119a 0xb5c06d85490bc9 0x30b421082430d76))))) (q (q (q (q (w 0x18bc4958ce31d62 0x29dc35189470f56 0x23341b6874f0e92 0x184c00b8113121a) (w 0x2d345d34191856e 0x644483839d042a 0x246c26584cd09a6 0x41444e8f670032)) (q (w 0x55c40980ed0252 0x5c0bf82ad13b2 0x24fc1b683ca8323 0x640c886310f2e) (w 0x238c46681291ece 0x3b448d861302fe 0xab44ec81571026 0xd4c49d4191802e))) (q (q (w 0x125c56084a3029a 0x132c52e412f825e 0x1e43e6847d025e 0x238c07681910182) (w 0x204c48d861302fe 0x5c15689d902ae 0x7042788214825f 0x53633882ad0b5e)) (q (w 0x2c7c1ec8255072d 0x11f43e68195166e 0x24fc3ae851908e6 0xab40a6890706da) (w 0x2a920a6c67111c6 0x129c48385db0b5e 0x1d744a3893f06da 0x1f3423e85190ebe)))) (q (q (q (w 0x55c338814d00f2 0xab4315801709ae 0x63c402414d91c6 0x346449687cd113a) (w 0x24fc53b875d0f56 0x7ac78688ce831f 0xe740038ba1169a 0x63c1b68907066e)) (q (w 0x4a441888e3055a 0x32fa0c7c18b01da 0x2da0c7c18f0996 0xfe419340b7855a) (w 0x11144dd875d09a6 0x11f468c841d14ba 0x1e40c741918c26 0x2dc48d81910f9a))) (q (q (w 0x238c097814d1026 0x47c4598017119a 0x18bc126863e825f 0x5363cb86fd0eba) (w 0x2a462584d30d15 0x1a4c80184ab08ae 0xe141bf814d127e 0x2a615b861311f6)) (q (w 0x12ac0e883691291 0x250449f8a4112ba 0x16bc47e8a2d0dfa 0x15c448386710382) (w 0x2a20a6c8e3056e 0x41444e80a98ae2 0x55c40980ed0252 0x238c00b88cd1236)))))) (q (q (q (q (q (w 0x65623f8812831f 0x5fc0c78671143a 0x61c319418f802e 0x201404080b302aa) (w 0x62c07682b10252 0x644409889d0f9a 0x233448d8157111e 0x63c41888e3002e)) (q (w 0x34ac4d781948167 0x2cc3388c5f120e 0x7bc31940b3802e 0x4c41538127824e) (w 0x1fbc17d82570092 0x2a444e81050736 0x246c0ab881301da 0x1264718017119a))) (q (q (w 0x276462f8d2b120d 0x552024c0170092 0xd4c04383691a4e 0xa043038c7d05fe) (w 0x1cc40288cf0592 0x1f340c580ed00da 0x223c0c88813113a 0x5c466891b02ae)) (q (w 0x27a444e40a991c6 0x2a462f814d120e 0x4bc05980491062 0x2ec2024c8b3023e) (w 0x2a61ea83d90526 0x200a059c0c10251 0x39f2097c3f11fd6 0x14b409782530ec6)))) (q (q (q (w 0x241c1528c7c825f 0x1d744b08c750ae2 0x60477d87cd1a32 0x53648d88b31232) (w 0xe6c14d812705f5 0x3d9c0b8412781da 0x143404687c10116 0x23341b48c2d089e)) (q (w 0x23ec0aa891b121a 0xce426584cd09a6 0xcec40980ed10e6 0x223c418831f002e) (w 0x3382045c91b0a2a 0x23ec1c284451896 0x246c30988e30ae2 0x74403c8006811b))) (q (q (w 0x265c68c82f30f9a 0x24ac3d687ab0e22 0x246409083d106d2 0xba415b82ad0146) (w 0x12418f88b3002e 0x359a051c91b11c6 0xda47968cbb0b3a 0x24640c083d30cfe)) (q (w 0x29a090c8b3055a 0x3b43e680790016 0x24ac3d589971a32 0x18a41b4839b1e5a) (w 0x48419d88130316 0x5c051889d055a 0x238c024831f1166 0x22c046400b9236))))) (q (q (q (q (w 0x158c48c83290672 0x5c447883102fe 0x2c48d80491166 0x15c41e5875c8117) (w 0x20143e680191a32 0x233448c814d1df6 0x23648d88e31166 0x28e4718105024d)) (q (w 0x20c4222843908a1 0x3b40a7812b0146 0x233426584cd09a6 0x62c30988e3121a) (w 0x11141368450814f 0x53c095857119c2 0x238c051883101da 0x204c053818b0c26))) (q (q (w 0x23419483390676 0x246c005808b113a 0x5c4598049063e 0x33841368c048147) (w 0x139c22786130ae2 0xce440980a70146 0x2274046833b0652 0x5c48d800b0116)) (q (w 0x238c024831f1166 0x198412e8a928017 0x180c22785bb13a2 0x317c12c89068117) (w 0x47c19d8813016e 0x22cc00b88e30016 0x246c4f5800b8092 0xc040db81348093)))) (q (q (q (w 0x502046c60703d2 0x4a404d80a381c2 0x11cc0be80790172 0x346428e82850f9a) (w 0x2bec38e875d077a 0x33c2053c8e31236 0x17b411b8c6501c2 0x196c0528dd10a7a)) (q (w 0x15a424788fd0b2a 0x79c81f893f1242 0x29608282fb03c2 0x5f403c80a30251) (w 0x2943ae8d190f9a 0x29c1b482fb03ce 0x2464082808d120e 0xcb467b8c391062))) (q (q (w 0x2274471891b0016 0x2ca051c0170092 0x3b408281750fde 0x1f340c480ae814b) (w 0xc7c3ae84f91a32 0x34940ad85431232 0x2c07680a51062 0x12444e88e31236)) (q (w 0x28e0518813002e 0x346403b86250f99 0x11c4046875d100a 0x246c00b80a3120e) (w 0x28e4718049113a 0x308426185290121 0x233c04d817302de 0x2460be80e101e2))))))) (q (q (q (q (q (q (w 0x29e47185710145 0x411c6088b6b0841 0x2be38e875d04fe 0x2ce68c89991641) (w 0x1bb43ba907d094d 0x24fc8238c1116d6 0xf2a05cc0af12c2 0x243405780a70032)) (q (w 0x2c47180a3119a 0x7cc74b40af9236 0x4ec73e8fd681c3 0x125c16480c90946) (w 0x32ac05780e101fa 0x24640a18091211a 0xf0414289071872 0x1c9c1dd83690162))) (q (q (w 0x243405380b90ece 0x12444e8105119a 0xcb405987cd02fa 0x33dc41888e30146) (w 0x145400b891b0016 0x39f40cf80fc8123 0x16546ad852d16c6 0x2441d8807300da)) (q (w 0x1c9c1dd83690162 0x1f340be80b90ece 0x29c48386070166 0x30e44188919020a) (w 0x2434466832d19ee 0x12444e891b002e 0x2c051851511c6 0x1ce0398ae08123)))) (q (q (q (w 0x13da053c83f09cd 0x2c8c0c682a91c0e 0x28e2057c01701da 0x13e427d40b98756) (w 0x145405380ae81c3 0x26e2053c00b076e 0x3c6411b809b0262 0x29c0408087119e)) (q (w 0x1fbc03980b901c2 0x1f343d9810501da 0x5c0ad80b31062 0x238c024889d1236) (w 0x204c00580a30a2a 0xa3c358409b8122 0x1fc033847d1a32 0x5d452281550f9a))) (q (q (w 0x11f4147894a80cf 0x125420283e680ff 0xfcc2518987092e 0x71c22689a10762) (w 0x53c0aa8805010e 0x1f340c4803b01d2 0x181c033883100fe 0x238c024889d1236)) (q (w 0x3b427c831f0146 0x2c04d832f1232 0x18cc00b80911026 0x2832024c8e30146) (w 0x36dc11b87c10622 0x2e0c72588c30bd6 0x3634577861d130a 0xda46db40678cca))))) (q (q (q (q (w 0x19c2658cab1502 0x19e3328aef1ee2 0x124033847f1231 0x2fea033c00b065a) (w 0x2964541407f8cca 0x16d4655408789ae 0x199430e8b830cae 0x26e196847e8123)) (q (w 0x230c2978a73046d 0x32ac24a85b71c22 0x181410f8fc715e6 0x28e57786650c3a) (w 0xda432a84cb1501 0x26c48c80a30122 0x20c4042889d0c0a 0x2c024832d00ce))) (q (q (w 0x45c350883080cf 0x13e45778985063e 0x34c1ff820e810b 0x1a8c49f810f14be) (w 0x98c28e87670eba 0x12400b81130ef6 0xcbc033881311c6 0x24600589171062)) (q (w 0x1c7c4f885970805 0x26e19782b71b1e 0x5b422280990e69 0x238c48688cd0136) (w 0x21448c8091065e 0x1240338813056e 0xe82042c00b113a 0xfe4699409189f2)))) (q (q (q (w 0x1241d389070133 0x26e00b808511c6 0x4a440285591375 0x1f340c48079055e) (w 0xe9c48383f90136 0x3b404288e30092 0x26e00b80671026 0xc140398089014d)) (q (w 0xebc3f780b30f9a 0xcbc471801702ea 0x204c04280911232 0x2c04d804900ce) (w 0x3b340d4853a80e7 0x24fc1dd82d11846 0x1d9c3ae87270d46 0x3a6c29d40a3865e))) (q (q (w 0x1c7c39c893f13e2 0x1ff437d8b6b0e3a 0x28e197816d0146 0x1c7449f840f0949) (w 0x29e19787fd0a3a 0xa1c14583f713a1 0x1c9c49f83c1094a 0x134c05387670eba)) (q (w 0x17742f182b90ec2 0x1cc418816d0146 0x24448c832f0136 0x2c024890d119a) (w 0x214033881311c6 0x302005c0170702 0xf3c6cf40178202 0x2d82024c5030902)))))) (q (q (q (q (q (w 0x2422033c0a906aa 0x17a039c7eb155e 0x12c43fa405f8352 0x22442b88896810b) (w 0x29e256800a8137 0x1fbc07e81e712a1 0x2be08580fc8153 0x11144dd844310d1)) (q (w 0x2ce15b8937126a 0x5da074c4b10fa9 0x20603a80811646 0x14c0078e7d0a71) (w 0x3c633580e5075e 0x1c1c08bcdb31019 0x22b42f38c510cea 0x2c01184591212))) (q (q (w 0x19e0c18066823f 0x24e2090c3f9126d 0x182093c7b100ca 0x22a445787bd00ca) (w 0x179c6d988328263 0x49c0988e0510f6 0x35400583190f7e 0x2052093c3f9190a)) (q (w 0x22aa033c87b00ce 0x19242b486111a46 0x1eac1b482830b4e 0x29dc4ab809f03a2) (w 0x12ac07084f91536 0x2c03388b51002 0x333a033c2af07f2 0x20cc3fb882106ae)))) (q (q (q (w 0x321409382af00ce 0x19e06a80cb07f2 0x227c445825f0ffd 0xc6483080d500ce) (w 0x2c02070c11f0016 0x251444b411f8cea 0xda400581210046 0x45e08b8908824f)) (q (w 0x19c44f8db30ffd 0x179c09380d5022e 0x8c1568e0507a6 0x47c070831f0632) (w 0x19c49b40e18016 0x384456888b07f2 0x2c08f83190046 0x1540e8811480cf))) (q (q (w 0xb410a820d056e 0x144c48e800d1142 0x22da016c00b055a 0xc6401688b513fe) (w 0xb60058067023e 0x24fc34988391481 0x2c01688ca80cf 0x2032016c00b095a)) (q (w 0x584039882d10f6 0x18ac089800b0046 0xc7c43f83d280e7 0x5243cb8c2a81c3) (w 0x384333862b00ce 0xab418c87bf00e6 0x134c48940738016 0x32c422289371aea))))) (q (q (q (q (w 0x225c44c83f90d1e 0x8c15680731126 0x1ce00583190f7e 0x1bf438887ab0a9d) (w 0x1d3c3a48a770d7a 0x38638584ab00ce 0x22b4457888b07f2 0x1efc309802300e6)) (q (w 0x2c465800b0632 0x15449c4073805a 0x358400683f9042a 0x2c1568e050a26) (w 0xfe46ba80b2822b 0x8c45688af0167 0x454454888b0016 0xb400583190f7e))) (q (q (w 0x1ce00588cb00e6 0x17d2070c61301c1 0xabc10a80b9036a 0x1be03a806e8173) (w 0x20407e40758172 0x1ef460b80750216 0x1d2040c8010fde 0x20460b80f7015e)) (q (w 0x1d640087ef0f7a 0x20601180991159 0x309c2d381fb187d 0x1d743d58ce318f2) (w 0x24fc53b8473128e 0x208459989bb0e92 0x2043de8075055e 0xfe4070888b0c02)))) (q (q (q (w 0x8c45688af1146 0x22dc3098b110016 0x19ac34188a71152 0x12b4016800b00e6) (w 0x1ce4f5802d8016 0xdcc03f8ff71059 0x13e44c2407586d2 0x28844068081863e)) (q (w 0x3584577807514e2 0x2c01189091216 0x266016812100eb 0x13e46f38ef71a45) (w 0x21dc48e800d102e 0x16f425b40b9805a 0x2a1451087f706d2 0x386005880f1e02))) (q (q (w 0x16dc14b83df158d 0x24d434b80e117e2 0x21dc1fc82b70aaa 0x2bbc30e800b005a) (w 0x1c54547882881c3 0x1874070880917e2 0x386016887707f2 0x15403281770f9d)) (q (w 0xfe43bd893901ef 0x4545478832822b 0x33c05c80e1102a 0xfe43df809901ae) (w 0xb4039807510ee 0x2642fe80b88133 0xb4005807300ea 0x2f64807807e80eb))))))))) (q (q (q (q (q (q (q (q (w 0x204403407f86d2 0x2bbc03f8a711442 0xb447385fd11ca 0x1d603980750016) (w 0x242c48a80b311e9 0xcbc333407f8f7e 0x3c21a86a88103 0x2034416877b00a6)) (q (w 0x26600580231206 0x1e842b486a3098d 0x24d4059821d076a 0x245c4e683690132) (w 0xadc3df83b71aea 0x26606a802d065e 0x271437e85690ea5 0xadc49a83f91dc2))) (q (q (w 0x1940bb87c48167 0x2e63bd893900aa 0x27c438e8eff05a1 0x21041b987091282) (w 0x1a5c05980b91052 0x33c06b82b7126a 0xfe406a880911da 0x1fc040809911d6)) (q (w 0xcbc00580230f7e 0x2ce4738099805a 0x76c3a780630d4d 0x2a6c25589391376) (w 0x1dec00784351af6 0x35d41b48bd900a6 0x237446f8807139a 0x35c06a80cf11b2)))) (q (q (q (w 0x1efc04c80b30102 0xb4197800b0046 0x2252031c07300ea 0x409414b8569068a) (w 0x225c43b87ff09f2 0x2244005802d0046 0x2242039c063113e 0x2264039832f017e)) (q (w 0xb40318893112e 0x29c00580230f7e 0x227a031c00b0632 0x160c44b407393d6) (w 0x18c33a80730046 0x88203ac00b005a 0x224c44883f90f32 0x1cc3df85831132))) (q (q (w 0x2c03186750d02 0x239a039c075005a 0x1cc56888a100fe 0x18c340866b0046) (w 0x12d421b40738016 0x18425f89bb01ee 0xfe44688911088a 0x18645d44061902a)) (q (w 0x18421b88330922 0x24dc22284bf1376 0x234447283f910ee 0x8c59389091222) (w 0x2c0318675005a 0x1d60b6819680c3 0x231448188eb197e 0x1a3203fc32f0046))))) (q (q (q (q (w 0x1a04030807f07f2 0x206005802d00c6 0x161c79f803311d1 0x1bac2c089470f8a) (w 0x1a5c3a4805500ca 0x24e41bc836f0d22 0x33c0fb8cb10956 0x21dc404893701ae)) (q (w 0x23b445e83f90c26 0x2041978da31052 0x1804031868100fe 0x184016800b00e6) (w 0x19601188dc8067 0x1eac1e08eb10511 0x12ac3a78a770e4e 0x35c0678d7b1376))) (q (q (w 0x134c0b686130efa 0x5a41b7832f197e 0x194039c8b911be 0xb4030800b0066) (w 0x6600c80fc80c3 0x1a04019806111b1 0x1f2019c00b00c6 0x1e64197891511aa)) (q (w 0x23d456888e707f2 0xcc485802d0d02 0x2c031866b0046 0x35c1e586bc805b) (w 0x240c44b81d5151a 0x1efc016800b0046 0x1862b8802c8067 0x2c46580338066)))) (q (q (q (w 0x1f625688ea80c7 0x224203fc0650015 0xcc03f80819432 0x39f4128403380c6) (w 0x144c4854063801e 0x15c4019800b0046 0xcc440407f805a 0x22b2019c00b00fe)) (q (w 0x8c01986011c0a 0x54c2fc407f8016 0x168204cc0d5065a 0x13e4812822b0062) (w 0x1fc04c880d0cea 0x8c01688c51206 0xcbc03a40998016 0x191c04c89090d0e))) (q (q (w 0x2c0118903118a 0x2c011807d00fe 0x1d6005802311ba 0x13e45f5835f0061) (w 0xc62ca800b0cea 0x1e6a04cc06100e9 0x26446540a7873e 0xc440340b38016)) (q (w 0x239205cc02d11b6 0x15ac05c407380e6 0x2cc31e809900ea 0x26403a8073005a) (w 0x2c04c8b090166 0xb42b8807e80e7 0x1fe5b4800e80eb 0x1d600580751195)))))) (q (q (q (q (q (w 0x203406584e7130d 0x24240d283c305b6 0x18c73e8aef07d2 0xebc02980e5001e) (w 0x242c33580750066 0x2c01188f700e6 0x256c05189088133 0x1af4406893f0062)) (q (w 0x2644168a8d0c7a 0x1d4016806911ee 0x2c0118903118a 0xb42b8802d0aee) (w 0x2c011807c8063 0x27ea018c0610062 0x1862c285b51512 0x1ce039803111cd))) (q (q (w 0x26606a8a7f088d 0x19406580f11161 0xb404c880709ce 0x14c0078aef11ca) (w 0x1cc33580e5075e 0x28e018800b0066 0x1224044807f1161 0x139c05180971692)) (q (w 0x2bbc4728099100e 0x394029800f086a 0x1d4032802d075e 0x1cc33588b911be) (w 0x14e018800b0066 0x1b440ac8c690259 0x26ec3a784550e4e 0x35ec21086cb0956)))) (q (q (q (w 0x5b422184d30012 0xcbc3be8d4300be 0x2114403809111ca 0x14c413863d0e5a) (w 0x19401688df1172 0x1cc03a80330062 0xc458440098016 0xc4c004c0090016)) (q (w 0x3e94307402d8016 0xc461c87728063 0x12c43ef887b0fa6 0x1e02018c0090016) (w 0x2400580338d06 0xc42b4887480a7 0xb4005808500a6 0x27ac3ee40318012))) (q (q (w 0x2c25887f50632 0x1dca029c0090062 0x17e00586750012 0x2400589eb026d) (w 0x24018800b010a 0x36c085801880e7 0x1adc2c082d90576 0x1c4c39a82430cee)) (q (w 0x24ac266821b13a2 0x18bc1268eb1073e 0x251c3ae87ab14fa 0x24fc53b87270d46) (w 0xcbc0d0874f0e92 0x184c004800b0c02 0x1f4c3f78b330ad2 0x12c43f687f5010e))))) (q (q (q (q (w 0x2c029805f00e6 0x24018802d07f2 0x12c418c87dc8033 0xfe46428033005b) (w 0x24189808501d2 0x27ac01640318016 0x1fca016c00b0012 0x227a019c7d51a4a)) (q (w 0xca029c833111e 0x2401686750962 0xc400580850016 0xc4a00cc0090032) (w 0x64004800b0ae2 0xb61b4874c8033 0x62018c5710fd5 0x244b7800b0a26))) (q (q (w 0x2600580090e36 0x18343c387550481 0x314370400b8012 0xbbc06b80cf04ce) (w 0x2415b824112ba 0xce01089088033 0x167c728821112b9 0xbf202fc2b7128e)) (q (w 0xa4c20c407383c2 0xe6c17e83d1058e 0x203416787c880eb 0x225c6a8889480ff) (w 0x22653c82d2810b 0x83201ec03d0011 0x12340074091855e 0x11e023889e812f)))) (q (q (q (w 0xcc0058471113d 0x84004860d0f0e 0x9d444f400b8012 0x16bc5ee852d0d66) (w 0x1e1c49f891d0c06 0xcc30687910e22 0x24010800b0012 0xf2a005c0090af2)) (q (w 0x33a404b40998bfe 0x28e24584ed030a 0x2ce19c858f1d41 0x287205cc5730935) (w 0x1b1c04c40bf8d0a 0x2430687870f22 0x22b42ab8d528133 0x15f467140c585d2))) (q (q (w 0x129c1f0809881b7 0x243068787127e 0x38614e80088133 0x6947c084c50fed) (w 0x10403f81e9041a 0x1fe34282ad1e96 0x39672d84690b3d 0x272074c16b1d75)) (q (w 0x1c4400c88a1001a 0x2430687910d8e 0x22dc15688d51216 0x3c61c585f2813b) (w 0x1fc260846d112d 0x22b46c682ad0746 0x38415085070cde 0x264005862b013a))))))) (q (q (q (q (q (q (w 0x18343c886a30d8e 0x6440f407f8012 0x208441a8823009e 0x1c4404c807f105a) (w 0x2430687910d8e 0x23ac1e4851a8033 0x472027c903118a 0x13a03fc4ab082e)) (q (w 0xe0c01f40f789fa 0x257417780d30956 0x20347a58897056e 0x3dc38888c5115a) (w 0x2743c3893f00fe 0x2643c886c71b0e 0x18343c789970032 0x303a00cc0090016))) (q (q (w 0x12ac00783f7086a 0x22bc4518c5b0a06 0x19bc00c84ff002a 0x17fc04e807f01ee) (w 0x1b1c04c800b2006 0x265c3c3893f0f22 0x66004860d0f1e 0xf4283819d1019)) (q (w 0x1f4201fc90b105a 0x2bf46ea81d10122 0x1e4436387110132 0x8c2048c0090c1a) (w 0x37543e8406f80de 0x24445087ef00de 0x20d4006803d102e 0x38401f87910d8e)))) (q (q (q (w 0x24600480990c1a 0x257413a83690265 0x1e1c49f87910e22 0x16bc30180090c1a) (w 0x293c1518498813b 0x1acc2ae87f90bde 0x13fc04e881f03d2 0x180c2d7866f0542)) (q (w 0x18ac070803f0122 0x1bda01fc00b0132 0xf040b580cf06ee 0x375402d8c690776) (w 0xfc08e81190bfe 0x1c9c0058019065e 0x251c3c886a30d8e 0x15e4004860d0f12))) (q (q (w 0xadc751400b8012 0x4e24380128033 0x227a01fc02111e5 0x8445a40918042) (w 0xce412d80888133 0x242b6800a8113 0x52c7d4894e8017 0x7a41b083371c62)) (q (w 0x2763ef82ad0fba 0x1fac04e83910011 0x147427e409d8016 0x19c42e5801508e6) (w 0x1e3c4cb87df055a 0x2400587eb0c1a 0x3dc04e87f481ef 0x424344409d8016))))) (q (q (q (q (w 0x2cc01a87e90216 0x10ec3ea80b90472 0x2edc1cf87dd06de 0x36476284c91d42) (w 0x19a43f9832f0fd6 0x251c3c887270016 0x18343c389610f12 0x1f9a05cc009013a)) (q (w 0x2f3c00287d50542 0x19a43f987eb0fda 0x18343c88711076e 0x2c05c87f5013a) (w 0xdc407840058012 0x3c62d7860303d2 0x3bf42e9850b1529 0x1f540d682390fd2))) (q (q (w 0x1f745e7854b000a 0x2e43fa860301e2 0x27430687910e22 0x243f586690fe6) (w 0xdfc17640058016 0x7fc252400b856e 0x15b4002409d8c26 0x13d427240058012)) (q (w 0x1cc403081aa8173 0x1863378a950902 0x1600485790009 0x2bf436382010235) (w 0x2430687910e22 0x3de010800881e3 0x1efc19583210031 0x42615b8cf905d2)))) (q (q (q (w 0x297c11d836b0031 0x4640848a070776 0x1efc35186c70e4e 0x1c4415b8cf905d2) (w 0x426004860d0f22 0x42e07b800511c9 0x338c1268cc10639 0x184c6d280db18f2)) (q (w 0x258449f8789128e 0x18343c789970f0e 0x2bf208ac0090216 0x257406b80cf0692) (w 0x1b1c38882411aee 0x18343c3893f0f22 0xfd42c641178012 0x12ac1da8899122a))) (q (q (w 0x1408b8351009e 0x1e1c49f89470a2a 0x18343c4878f132e 0x13e00481150216) (w 0xd4208ac5670451 0x18343c3896101b6 0x153457e41178012 0x1e1c49f87910e22)) (q (w 0x31ea08fc0090c1a 0x101c413412189a6 0x22093c8a7100e 0x1a8c044412d988e) (w 0x2263c489470f22 0x110a093c12711cd 0x49a02bcc9900ae 0x19dc0d84131863e)))))) (q (q (q (q (q (w 0x10a458685e30e06 0x134c0908d7b0db6 0x1e244a387910d46 0x243068787127e) (w 0x18d4121842c8267 0x5b4099851f1afa 0x8bc02b8127063e 0x265c4a387910d8e)) (q (w 0x18343c481170f1e 0x159c09680cf01ae 0x4c426340578012 0x25cc2f185db0cee) (w 0x8bc2b380571246 0x24fc4a387910d46 0x18343c481170f0e 0x1408588b90012))) (q (q (w 0xa7c7894057809e 0x2a41e881e10052 0xc7c302817900ea 0x20bc4078c090996) (w 0x30c46158899122a 0x8bc3158057076a 0x18343c48117128e 0x42c027811f0012)) (q (w 0xe340af4029800a 0x1a9c5e280ab0e2e 0x311c20080d30a3a 0x89c111811d0036) (w 0xa41a884ab1b4a 0x1e4436886c7023e 0x1e3c4cb8787127e 0x13c08b80090c1a)))) (q (q (q (w 0x452014c0050216 0x251c1db83b50212 0xa4004860d0f12 0x42c002804f022e) (w 0x229c0d188908053 0x90402bc8d9009f 0x99c6cc40758012 0x15c6bb895d15fa)) (q (w 0x1403a80d7019e 0x1e4436387110052 0x1b3203ac0090c1a 0x1c2c56b837f003a) (w 0xadc6bb895d0862 0x1a8c36387110f12 0x18343c3893f0f22 0x22054c6130012))) (q (q (w 0x24027854707c6 0x375a054c0a90157 0x1a8c38880890d4a 0x426004860d0f22) (w 0xe3c26d841b01c9 0x2f1422187170eb2 0x76402f842f0212 0x10c45728afd03b6)) (q (w 0x1c4415b8d7712ba 0x1e244a387910d46 0x243068787127e 0x1403a80a90156) (w 0x1446f80290216 0x35dc386824080bf 0x15c00440758012 0x6469786768153))))) (q (q (q (q (w 0x1e244a386a311be 0x1e443888d77056e 0x243068787127e 0xe0c81a80750232) (w 0x25741be82ef003a 0x1a8c49f80a9056e 0x1e443c387110d8e 0x24002805f0c1a)) (q (w 0x2ba00cc0290216 0x1bc01a88db037a 0x3aec3e182390166 0x3b1439b87ef0712) (w 0x237441388071122 0xed43c3893f0e4e 0x1c446fd8da3076e 0x251c750843b0f22))) (q (q (w 0xcbc264860d0f12 0x1d644b4401d8012 0x7401b80890de2 0xedc1da893f0d46) (w 0x1c9c3c38961073e 0x251c750843b0f22 0xcbc264860d0f12 0x14ca00ec03d0012)) (q (w 0xcbc634816b1172 0x1e4435186c70e4e 0x18343c48947076a 0x33c06b8009076e) (w 0x203415087f6806b 0xa84413403d902e 0x46401a88dd11ce 0x2430687910d8e)))) (q (q (q (w 0xa400c801d11b2 0x24aa00ec0050216 0x1a8c393873701d2 0xed44b0893f0f22) (w 0x3a8421d8787076e 0x13243068789128e 0x126a01ac009065e 0x1a8c01b80890ace)) (q (w 0x1e1c3c88961039e 0x1e244a38ea10876 0x2419784c90c1a 0x36942994035806a) (w 0x1c9c1978c6902d6 0x24fc3c886a30d8e 0x1e244a383b50f0e 0x35c00483b70c1a))) (q (q (w 0x141c0ce4037819e 0x239c413880700bf 0x1b1c08c80d5006e 0xf8c004860d0f22) (w 0x1400e8547006a 0x42c00c80290012 0x762ba80088033 0x8cc044832f014d)) (q (w 0x1e4435186c70e4e 0x24306878712c2 0x237c00480f1009e 0x1cdc2f040299172) (w 0xcbc53e8d110876 0x251c3c887270c26 0x18343c3893f0f12 0x2fc45340358012)))))))) (q (q (q (q (q (w 0xa406a8807006a 0x42c00c88df0a2a 0xa60028827000a 0xa44b8888f00ad) (w 0xa600480050a2a 0x14014811711b1 0x7400c40298216 0x236c0308b78803b)) (q (w 0x6400288e7003a 0x1f9407080090052 0xc2578005800a 0x4fa00ec0050033) (w 0x23400681010182 0xa600281e9074e 0xd633780490615 0x8dc549849714a1))) (q (q (w 0x14418d82f907ca 0xa445086031d92 0x4a201bc52d0aa2 0x1ecc3ff807901da) (w 0x3ddc68c8a290f76 0x11c440f88910122 0x6842a880370c9e 0x265c3c380050226)) (q (w 0x1e244a3835b0f1e 0xedc010801d0c1a 0x245eb80378012 0x11c45eb40498052) (w 0x18343c380370092 0x3441fe40378012 0x12600480050226 0xbe42338efd0ba5)))) (q (q (q (w 0x13e3018ec9152a 0x14c4024891d1066 0xd6c01b878711de 0x743068789128e) (w 0x15e00483b70042 0x344087806b0091 0x1c4400281130a96 0x7430687910d46)) (q (w 0xd6c02b8bdd0012 0x18340108789128e 0xdc00483b70a8e 0xde01b80091c72) (w 0x12603c82ab0429 0x1e41558ebd0415 0xb440d28c5d000a 0x1e443518711056e))) (q (q (w 0x74306878f132e 0xf4a02bc8e50012 0xc7c62b8d2b048e 0x18343c8871100ae) (w 0xdc45a891d0012 0x419202bc0090042 0x1c4400281131356 0xb4400f8787127e)) (q (w 0x1e4435182b705a6 0x34400fc0090c1a 0x3432035c01d0012 0xf74037c821009e) (w 0x1e1c00281130342 0x2430687910e22 0xdc2a388a7116e 0x25743698afc80eb))))) (q (q (w 0x2430687910e22 0x1d4000806f0113 0xca419c88af116e 0x151c01b800900d6) (w 0x14d4175400180ae 0xf443388369001a 0x222006c2ad07b6 0x1e4438882b71356)) (w 0x243068787127e 0xdf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523260522455191953448),(1,15033639008),(2,1245237),(3,96768164429864),(4,983093),(5,1396185707433091125),(6,767581161964428593223231225896),(7,14631420108),(8,127008962437172),(9,15101280465),(10,9445881510652963987496),(11,6752197464743005823016),(12,10268442677),(13,18790686725),(14,786485),(15,32989040255004),(16,2072697),(17,2040039),(19,69823915484247700778942504),(20,1040432127692677160),(22,188579062997117),(23,103365100068916),(24,1035911482078208024),(25,126452159684710),(26,140203236565217),(27,126997955518504),(28,623976791754340245302686523417),(29,7564011834922329342097),(30,68007833304983519283626012),(31,123153624801376),(32,1013416031312806033),(35,9298199412841378136104),(36,869284898304827432),(37,1040435979339817095),(38,15369773261),(39,1148544913941717032),(40,140203236565127),(41,1135007172259733628),(43,8522963283780273872936),(46,15301812327),(47,140202833338525),(48,1148544913942257705),(49,125909249769678),(50,16710942792),(51,227057674805303),(53,562982942461567016),(55,262474118076970830992393961503),(56,84121834545192),(57,9076653868811560542248),(59,84121834528808),(60,84122371432488),(61,292766963879583761),(62,136904633532512),(63,12988048212902223093785),(64,819724958082596929),(65,1148524020133732499),(66,8707682948089889194038),(67,563003284433412125),(69,2843659470609965209974618256561378944575029292),(70,8523220004908327936040),(72,100063880618038),(73,34712057827480193221319086663090532467538193948687),(74,10551893428619366842385),(75,127008962724046),(76,105561438756928),(77,126456051449897),(78,940937804378232434999706427437),(81,77379775882546341391605905),(82,6752224489640378671144),(87,824246153117843588),(88,76775054583194764663054486),(90,154486081830967),(91,1148524018388901928),(92,16980353230),(93,136354877866085),(94,315287712205078583),(96,689131016530862120),(98,124828675249163324399026216),(99,12953264180),(104,37783396411902403402858525),(105,2801683),(108,1697926886896181303),(109,210015244755051),(110,824242854582845560),(111,9076662876009137332276),(113,66497856775239681491230772),(115,10000425012),(117,1031410636598706216),(119,846760851511083048),(121,10268876852),(122,1135033558256885833),(123,2072629),(124,8322490475),(125,10000310324),(126,9798992004),(134,628937317546177834629358207028),(144,123315045764145496264917058),(145,1040432129505288244),(151,2576047805636335090843313816314334238267056169),(156,623979815212817127169307402387),(159,91270472073256),(162,103366643712052),(163,124531165755384482742116377),(168,1139547060267655288),(177,16711688264),(178,15089999660526313381934),(179,74355911599816155940028456),(181,940931155286215545140632002605),(205,15238051006225121263671),(208,548888),(209,1013416031312355400),(213,9408879935012694573097),(217,95118829191208),(220,90718635196456),(221,125905154768936),(222,125905155432488),(224,140203236565185),(225,127008962355252),(226,125905155432500),(228,138553902006396),(229,1026915284114505769),(233,63478344985992276066438654363905564738),(238,1697984061635018807),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,127004801294376),(246,106115153993800),(248,138548733771828),(250,103366375186484),(251,4685936905620382269500),(254,792351144206987336039570792473),(257,68725986828317),(258,9076667382909312073768),(259,91820295004200),(260,97317853143080),(261,792724804889280552),(262,96768164659240),(265,1139511322648936488),(266,96768030212136),(267,1416241616945905103132765249476379811852443679),(268,14021065795818545004604),(282,1860174679707017271),(283,12483674284),(287,9445746397716004724881),(290,66527768879149),(292,8449410521610939695156),(293,154489907060791),(294,14021110831815758454861),(304,58488567378209362339718684070356852780),(308,274854729018971232707811794950),(309,4259921471596003737765284261537266373740576812),(311,614084151809489360194503909385),(313,284381915163660232042497569126261164803325110203514911),(315,4686035995257544826909),(317,7121294493397982355496),(330,42373564366741046240971477182202290228),(331,11879702568),(336,1148544913673281576),(337,11879686184),(342,12953460776),(343,11879456808),(345,66524816007199),(346,90169886015539),(351,846773051796784138341539028996),(352,12282388532),(353,12550823988),(354,12013690932),(357,1035951066376306761),(358,227057674494007),(362,8053940326),(366,103914923008052),(367,103366039732276),(368,103366039601204),(369,97867541938228),(370,846774597487591476),(371,103365100077108),(378,68723839295543),(379,57733181580107307199561768),(380,127008962355240),(381,104465886920854),(385,436893149219332121),(388,1139536065150394423),(390,12819341489),(391,106115556941876),(393,16710942744),(394,12483698728),(395,1035907084031696912),(396,17181909175),(411,1040432131048800296),(415,695760690085301917891338797122),(416,106115557072948),(417,8264965570280584282153),(419,103916399468596),(423,6862981519123384008744),(428,139100905775156),(429,1711506409751666741),(430,103366375276596),(433,103915527053364),(440,7047480478460130828312),(457,1031427681042202664),(458,106115691282591),(460,126454038568984),(462,127005338173480),(463,115464222261430136812830767),(466,1860056473481830479),(467,9408879909721375940648),(468,1153060604707446836),(472,1139536060319146121),(473,9076662876008936013876),(476,114859759342613973703311405),(491,9445840957362776997928),(497,126458870571104),(498,109411205955716),(500,15369609380),(501,100062470783017),(503,9408911456361258533036),(516,226507784724509),(517,97868145918004),(518,84672462872628),(520,572017632325894206),(522,76169411045731338307141684),(533,106113879220276),(537,127005875363990),(542,1135013217291935796),(543,1026943868463743049),(544,1035953271506673728),(549,1040428281952788520),(557,138546787024920),(558,7121100811673621438516),(561,63475837256996001871011892),(562,1013416028762390664),(570,4686022490508124348489),(571,689131016531509288),(573,1585335794821341201),(577,1139516820543406132),(586,14161658060),(589,4021840609816753848364),(592,90169886793780),(596,95116883034152),(604,7563957790077264994440),(605,90170222338100),(606,103366039478324),(607,6510313542),(612,572025880273715260),(622,126454038732824),(623,123709890871368),(624,69823350931511),(631,135801968304254),(639,140203236532443),(644,9408947486808954355871),(647,1153061706232332447),(648,130857387475110),(649,2089209),(651,77078097838974297084166184),(656,100615582834820),(657,119696643127111071534956573),(659,87421443301508),(661,43435608449032),(663,15436906723),(667,66524816007215),(672,824242853374230568),(674,9408708772935536533544),(680,127008962027560),(687,6247244621162348395399592877989894),(690,8486322019207656554536),(701,15033171992),(703,227056332455986),(706,140202833731774),(707,14020088513049668362285),(708,7674624745370176069774),(713,983018086707045130882353512452),(715,11363757329598632009769),(717,126456723087424),(721,563016478237237289),(722,6510305309),(724,1480779323962796200058800211902473),(725,279253416017076244),(735,631412290081838163164841181236),(736,8449401510561984184360),(738,1031421080818982952),(739,1031424929914322984),(740,572010485164548151),(742,1031415034176127016),(744,140204712960188),(748,9371806280889344049310),(751,119860525735977),(772,119860794851473),(778,139100905914420),(781,125906699190324),(788,7121298999746992775321),(790,1139541562978214096),(793,1117019159478738985),(795,136347495751781),(796,126459138613289),(797,139653412798585),(802,633901773380099974109601497140),(805,14093884496544365289527),(807,38387859362265205253349407),(809,1035909834756816920),(812,5054700644261083422740),(814,8486322025807276703784),(817,105560029306944),(822,17114800321),(825,81922609283096),(828,124807187562548),(840,1787965337157812228),(842,1035933472310951977),(843,1823994134176776196),(844,1026920777511411766),(845,139653412798505),(847,1040401339421261879),(849,3547445),(851,178283314408939000453610389508),(854,124805576818740),(864,3449113),(866,3514649),(867,3547417),(872,3547423),(880,252559716987521837668862312452),(881,15237582629114357489719),(884,4612172442925433061431),(885,1783483730447679532),(887,1819512527466643500),(893,1585335794821341257),(895,1126035161940942995),(904,3547447),(915,3547457),(917,227064654323767),(919,104465886683271),(922,14942340130748496445506),(924,14610298737421724516418),(948,207266331238429),(949,9408969986661927780404),(950,68727597703197),(957,140202430685341),(969,7084373967159050666048),(970,15301812265),(977,5866771763054439981108),(978,14093884495994609451063),(991,1491011),(992,1117012568181407864),(1003,138553901154425),(1008,139101174472756),(1009,1153060606586519697),(1015,100615985537171),(1026,9150409303414520447096),(1032,2398324453952106733576),(1038,1134989028707237940),(1053,1148557006153965620),(1059,1946361875),(1060,69827109068855),(1061,140754468184116),(1065,9408852909568585605265),(1081,8080520668986331078804),(1086,572025879401054268),(1088,16711139400),(1090,16710696984),(1095,8523276319),(1112,125351238369321),(1117,864777998397079607),(1125,16710697024),(1127,1116972980930379896),(1129,1139542110049198132),(1136,97868213100596),(1143,227053513662495),(1148,1153027618150424628),(1154,6752310062980900307046),(1173,210015244755006),(1174,1720444885032951839),(1177,122406174390860263425384454),(1182,68010194789996373361197108),(1183,3383639),(1184,3383607),(1187,3416445),(1190,563017030409396301),(1191,130857387319462),(1194,194072325636151),(1195,188574767497271),(1196,10537312308),(1199,14647975842557651525650),(1200,3383679),(1202,136902083346496),(1206,10268639304),(1207,8053653528),(1208,69827109068831),(1220,3137889),(1223,10268442696),(1225,1117018059967357001),(1226,210015244214327),(1227,3514721),(1229,135802303709236),(1230,3579028674008131797040),(1232,139103724937380),(1233,9408623198495705374772),(1234,123708011438132),(1235,100616321081396),(1236,9408636702147627589684),(1237,1540401500554412039),(1241,1026943868463800416),(1242,869283249036443676),(1243,3800322047248498556969),(1245,6510215238),(1246,86321931657268),(1250,227053849264183),(1251,109411407282228),(1252,1108016365720846542),(1255,15238051006225121288247),(1256,262470492037476332793191841836),(1257,12617670708),(1259,9372053975568166846516),(1261,1040435979809374260),(1265,69827377504311),(1271,207261632897031),(1273,1013416031312674868),(1276,1139547609687924788),(1277,140200551833772),(1278,16979828788),(1284,631424381885793075820741197876),(1285,103366039642164),(1289,23623114829),(1291,27717001278),(1292,69825901109303),(1293,1153060607593136180),(1298,15369019444),(1300,14020097521897922011165),(1303,9445746397716004708497),(1304,1148524020133584948),(1306,571992890830938150),(1311,125906027847732),(1313,3449175),(1315,125909249400884),(1318,100616321048628),(1321,842263300809064500),(1330,125909249327237),(1333,572024229395660862),(1341,4686022487209253806111),(1344,436899745752399932),(1347,572025880273846364),(1349,193528878342224),(1350,153936527171609),(1354,140203236565198),(1363,74962182358064795186700327),(1366,9445868003702573760684),(1372,1002816059322052934992117514246),(1379,1139547610896007344),(1383,9371594577066536345673),(1387,4686036011199792324653),(1396,279253416017076232),(1398,7121298999746992791697),(1402,13826056326),(1404,122113314174702019548659741),(1405,1860056472005189694),(1406,170427993727014),(1412,16710893640),(1424,1441187618913329169),(1427,138555176222816),(1430,1441220604597764125),(1438,2454434025279855001543575337312281),(1441,86871620378757),(1444,79167588868105),(1445,14905446628855839596585),(1446,106115557081245),(1454,19949194611137382822494212),(1461,193520556695625),(1464,170427993604115),(1469,15436029993),(1481,1135012671898640540),(1483,1108016912255041711),(1495,16980582646),(1499,1720444885033033759),(1500,66524816064560),(1501,9297978754048064987190),(1513,139653278580857),(1514,125354929758238),(1515,125356540370998),(1516,819741998432395327),(1520,4612230989720118878237),(1526,6913040408),(1532,126456051998774),(1534,9408965512752000385158),(1535,869298093987987519),(1538,572025878663102526),(1539,170428463505427),(1549,4612122911576070422557),(1555,210015244214303),(1564,572025878662783005),(1567,7139717697535322551235190590914604),(1569,11252991316006586122306),(1572,1441221704109490231),(1573,4095636594410358423596),(1575,136354542321688),(1576,136905774383158),(1577,25636626539),(1585,1441221708136063035),(1588,1441220604597854239),(1589,1697891148070354969),(1596,210015244754991),(1599,8412706204991989383300),(1603,53331213099025),(1604,140203236565158),(1608,572024227247915039),(1609,9150287690829337731133),(1611,572024227247931452),(1613,1117016417478754424),(1614,136347495735337),(1615,136354743648297),(1618,9335115471767049961629),(1624,4899151879),(1627,18791702553),(1631,572025878663102524),(1646,1035953271506206761),(1647,69823350890544),(1648,572024230268117084),(1649,210015244755054),(1654,9445881521099733590175),(1667,1441220604597739537),(1669,125354795540508),(1670,125357211459648),(1676,193520556646417),(1697,68725987049532),(1704,129757876101284),(1706,8781713153955353460868),(1707,126454307168284),(1709,129757876101316),(1712,136905774579814),(1722,8389402715),(1734,1153061707238989983),(1736,27717591122),(1745,572025876515356703),(1746,2801731),(1751,16644243553),(1756,1139548160517439645),(1762,1441187619047546897),(1764,1720444885033033783),(1767,292764214429392915),(1768,139103590695076),(1770,153936527040529),(1775,8120377352),(1779,1144039658134233161),(1780,563016478237302832),(1781,572025880273494071),(1786,9408852908469007302810),(1788,1396185707835744306),(1791,572017632325795902),(1792,4685936905620382212137),(1794,16712122561),(1800,140204712960220),(1802,138553901154345),(1806,13826056329),(1811,188037292548134),(1816,1040435979809603750),(1819,140203236311206),(1831,74357719596934551949320338),(1840,563017030140698653),(1841,56629747982344),(1842,56629748113433),(1846,16711688375),(1847,1116971880478351369),(1849,1711437685778645084),(1852,436899745752342559),(1854,125908712800453),(1856,77078319199902630703136940),(1864,207262639964215),(1866,22951977030),(1872,1711437685778645052),(1874,69826370871351),(1882,1540401500554076167),(1887,1026926276277510208),(1889,1144019320927789214),(1892,140203236565190),(1897,1153061706232357023),(1903,855784545655709831),(1932,105015642783903),(1942,106115691372716),(1951,8264965591174996852832),(1961,9150409306713055330424),(1971,9150301217023463555192),(1972,1153052359846658182),(1977,9150337241971252297848),(1978,1139548160047980764),(1989,9408956494009484279928),(2006,824242854582845512),(2012,16980582629),(2016,53198602834803988945272968),(2025,1139547607807819828),(2027,1117018059967111209),(2041,125354527105048),(2042,125359426052120),(2045,34088551653384),(2049,2801755),(2054,512560070679870683213390626860),(2055,1148540514217484360),(2059,153934379556871),(2060,2150158270771006118245676664365097),(2070,8781690544688220807176),(2077,122113314174702019078856733),(2086,1441221704109383721),(2089,15436030053),(2090,15436906617),(2111,207266465194039),(2113,2251609936497299083896645445173292),(2122,210029674094719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730340 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xadc03789b50019 0x34430687910e22 0xca419c831f003a 0x15c2a3800900d6) (w 0x203a006c0050002 0x40068915016e 0x74002805701a2 0xe9c44540018012)) (q (w 0x1401b8001116e 0x22840e08bd6801b 0x400680090052 0x44c0d08c3e8003) (w 0x31e43c78997000a 0x25844ca8ad718a6 0x229c004860d0f0e 0x2400e8021116a))) (q (q (w 0xc7c15683d0801b 0x24ac00f89b506d2 0x1e1c4b0888f01a2 0xa600280090c1a) (w 0xc7c1568bff03b9 0x14c0bf860d003e 0x84174801d0052 0x400680050012)) (q (w 0xe142af4053806e 0x68402481dd034a 0x26ac35180050226 0x24fc15b87910e22) (w 0x18343c3896118a6 0x265c68c87cf0012 0x2400e860d0f1e 0x34014805311ca)))) (q (q (q (w 0x8400e8001006e 0x1e4c046400d8012 0x140048d0d0aa2 0xde00680371116) (w 0x30c2078a8b029d 0x4a40f581110956 0x34643dd8079000e 0x290c4cb82f9072a)) (q (w 0x24ac3d487ab17ae 0x400483d106d2 0x3444882ad003a 0xdc002818b01da) (w 0xa0c1e385d48093 0x144470e846b08be 0x2d341ce85b303ca 0xab400687ff0092))) (q (q (w 0x5c19b4049806e 0x141568049011a 0x740008c39006e 0x24010800d008e) (w 0x344197801e8003 0x24000859b0012 0x2401080010fae 0x5e2cd8008801b)) (q (w 0x36002800d0031 0x242c06880b71019 0x400280091212 0xde00480210ada) (w 0xdc47380b7100d 0x1f5c004800501a2 0x3400480210002 0x166a006c0050032))))) (q (q (q (q (w 0xeea00cc0090002 0x31a40b58de904c2 0x251c4cb80a5105a 0x1e3c40687270d46) (w 0x18343b487910f12 0x225c481801d11ba 0x400281130342 0x209a01bc32f0012)) (q (w 0x15b46ab80a504e6 0x251c4cb835b17f2 0x1e243c787270d46 0x68430687690f22) (w 0x8400080050226 0x6401b832f0012 0x12bc0014019801a 0x1f5c0028019008f))) (q (q (w 0x6600480210002 0x24006800117f1 0x3042e280fc801b 0x18ec15685450106) (w 0x4004800d20aa 0x2fe2006c0050032 0x2400080171bd6 0x8400087d7001a)) (q (w 0xa45fc40178012 0x3400e80010012 0x8400087d7002e 0xdc45640178012) (w 0x6600b82e90002 0x1da441380a5100d 0x237c453860d0c9e 0x44c0d080090ada)))) (q (q (q (w 0x3400c8047000a 0xbea00cc005002e 0xda400ec62904f6 0x34643ae89611256) (w 0x403c81250f92 0x41c2e64029800a 0xa409482150202 0x30e46ab86530316)) (q (w 0x44c46e9055055a 0xa600480050002 0x140528c39100d 0x57404a8092806f) (w 0x134c26686d1128e 0x301411c87ad0f4e 0x741b48f2d1256 0xb2406487c30256))) (q (q (w 0x30403c8125092e 0xab446f81130342 0x201c076800120a6 0x15b401b88271872) (w 0x7600280090052 0x4a410a81bd1f59 0x201c076818b003a 0x15b415690551872)) (q (w 0x2400280010052 0x3400c84af0006 0x843eb8005002e 0x3a000c0090002) (w 0xfba006c8730076 0x7bc233846b0b12 0x2a546448ec9090a 0x354448540178b5e)))))) (q (q (q (q (q (w 0x27462540199202 0x156c4e483f5089e 0x24b461388910c0e 0x251c3c886a30ade) (w 0x2dec296893f0f12 0x258467185a718f2 0x3dc472860d0f0e 0x7600080090af2)) (q (w 0x113c265800d025d 0x126c625831f1ce6 0x165c005801f114e 0x1c442b7889101b2) (w 0x338c5bd87910d46 0x9343c3896118f2 0x3b4309878f132e 0x201c00e882702ea))) (q (q (w 0x18343c489471452 0x15e42ba80f711ca 0x2e00280090002 0x181c08280b10ab5) (w 0x7441381750016 0x24ac2d3880706d2 0x14543238ce31452 0x1e1c4b08789128e)) (q (w 0x15e407b88e50c1a 0x240028b7b0a5a 0x2bf4448400b8002 0x201c3e18189002e) (w 0x74419787691642 0x239c0e08c89114e 0x1c443938b7b0016 0x3dc472860d0f22)))) (q (q (q (w 0x1400080090af2 0x11c00080090f2a 0x1ab46e84001800a 0x36e2002c0010376) (w 0x7c2004c00106b2 0x12005c0010042 0x393a002c00101e6 0x5d407185e70b66)) (q (w 0x2427c8359194a 0x1c9c82640098002 0xcc419187671896 0x2a04208851b089e) (w 0x3642006c4cb0172 0x16cc38e8aa70bb6 0x18546248a35192e 0x5e0008375063e))) (q (q (w 0x133c19883232019 0x325c3e0823709aa 0x184430f862114d6 0x204c00680170c86) (w 0x26846ad83ed0012 0x241c418852d0386 0xdd42ca81130342 0x25b470082d5111e)) (q (w 0x18ca004c001000a 0x2444e80010022 0x16002896d0962 0x2e473c8ed31061) (w 0x384444e86150996 0x246c50486650ba2 0x400280f30962 0x3f4c4594005808e))))) (q (q (q (q (w 0x31c0f8800b000a 0x2cf427040058002 0x1f5a004ccdf06ea 0x234400480910022) (w 0x400287f31222 0x145c24b83e48017 0x14476486030aa2 0xcc2bc800d8002)) (q (w 0x2394005891d0ada 0x5e25080fc8017 0x83410a8045103a 0x40dd82ad144a) (w 0x2c21e88b4803b 0x36ba005c0210002 0x16e43164005800a 0x187c3228e7d0902))) (q (q (w 0x19ec7ba8a1b0be2 0x1447884eb0b2a 0x16000800b1232 0x171c0b381e71039) (w 0x6ec30082c10726 0x144c48e400b8002 0x7e01189091432 0x227c00f801d1169)) (q (w 0x3852005c0050016 0x2e00580050046 0x160058fb90009 0x2a32005c08111b9) (w 0x291c1b2401d8496 0xb8c161800101d6 0x18ac07986ad05ce 0x400fc1bb000a)))) (q (q (q (w 0x1fc46f587de8053 0xa60028029006f 0xc7c2c586790a7d 0x426b84c9150e) (w 0x269444787d48077 0xec2bd8001018e 0x31c21587f10fa6 0x400281bb0052)) (q (w 0x22cc2bc88a68053 0x11e00087a28077 0xec024c9e30009 0x15e43f2403b8052) (w 0x25a029c001018e 0x1fc202bc5050a02 0xa401d80c700a6 0x19cc00b40298002))) (q (q (w 0x28941068215008a 0x5e00081bb055a 0x7e00080c7003d 0x1b42df84b90c11) (w 0xa54293804701fa 0x1dec0ba80f31352 0xfd474a403b8002 0x70c764900f0116)) (q (w 0xc941b4847b152a 0x37145bd85df0666 0x1c9c01d87c31642 0x1e3c4cb893f0f22) (w 0x1da4403877b11be 0x23bc41382e90f7e 0x18343c380c7114e 0x7c4738001000a))))))) (q (q (q (q (q (q (w 0xee00f85790052 0x15e4473806116f5 0x7c014803b0006 0x2dac80c83be8077) (w 0x1c743ae8a1318d2 0x1efc00188ef1aea 0x22cc257837305d2 0x1448688e3018e)) (q (w 0x71453240038002 0x11c3b540538002 0x2ff40298f67119e 0x3b2402881ab0c06) (w 0xba42b889070a5a 0x246c47180c701e6 0xec00080031062 0x1372001c029003e))) (q (q (w 0x1e1c47787d5009e 0x1fc401487f50c1a 0x5c3ef40298006 0xa60018029002f) (w 0x1fc42bc80030fc9 0xb8a001c0290006 0x74a014c2c501ce 0x251c17487bf00ce)) (q (w 0x1e1c4b0893f0f12 0xee306878f132e 0xab418f8aed004d 0x162c45483951d42) (w 0x23ac6a889cf05f2 0xec41488d90ada 0x6ec089888f01b6 0x1e1c4b08789128e)))) (q (q (q (w 0x9e00080050c1a 0x17044038a530629 0x2dc40e880010376 0x32c02a8eb516ba) (w 0x1da408c8ddf0036 0x1b1c38882e90f7e 0x18343c3893f0f22 0x13e0008003000a)) (q (w 0x164c249857f0e71 0x6c02d82bf16ba 0x46437d8b6b1bbe 0xba43df856d0ed2) (w 0x265c3c886c70e22 0x1e1c49f90030f1e 0x1402dc0010c1a 0xbbc06582b480d7))) (q (q (w 0x83402a81d10236 0x40dd82ad042a 0xc035804e80db 0x23d400683e2809f) (w 0x360018027009e 0x2372013c5f7148d 0x273c4e282f10aa6 0x1c4430983750c96)) (q (w 0x18343c389610f22 0x1bbc68386a6809f 0x14dc0668eb50d2e 0x4646ef801b05ea) (w 0x13c473805f100e 0x1b446f88a70072 0x1c9c17487bf0c56 0x24fc3c886c70e22))))) (q (q (q (q (w 0xe6002860d0f0e 0x15f415e83fb04d1 0x37e44e283b905e2 0x184c2b683750c96) (w 0x251c3c887110e4e 0x18343c389610f12 0x20d401a81fc809f 0xfd41b48e9080d7)) (q (w 0x79404f85110506 0x28c2cc85c3046e 0xc543e880191216 0x14c44ac8a5300be) (w 0x86200cc0010376 0x14dc2d48413048a 0xcd459680cd1bbe 0x1ac00c803d0232))) (q (q (w 0x251c39382e90f7e 0x1b1c6ea893f0f12 0x1e4401c804f0ada 0x66002860d0f0e) (w 0x645f0837318d5 0x8da00cc0050c1a 0xb9201ec3150096 0x3f401e82c3196e)) (q (w 0xda4750831f005e 0x154417c819b0b16 0x142b688ad1aa2 0x166a01ec0010376) (w 0x6401e88b7006a 0x1b1c388878700da 0x18343c489470f22 0x3600680030072)))) (q (q (q (w 0xc00cc1130965 0xa600080288073 0x289410a8f730419 0x40dd8029055a) (w 0xc7c439826e807b 0x1c7435e83bb023a 0xdd441889c502f6 0x12e0008959111e)) (q (w 0x1f341b980b51ba9 0x3e2c02f88531062 0x238c276804b1236 0x4f452382368097) (w 0x12543e085e91bea 0x16142848d8d1936 0x246c418866f1f16 0x41b4837506e6))) (q (q (w 0x12c64980bc809f 0x1447183f90097 0x6ec1f4804f0006 0x1ae000800d0072) (w 0x7ac17285ed0ac1 0xbc40988cf12b2 0x1ba41fa831f066a 0x15442c580010096)) (q (w 0x1ac483852d1aa2 0x6ec00283e9009e 0x401c8003001a 0xe401e88b28073) (w 0x34c348400d801a 0x1baa01cc2e90f7e 0x168c034803911be 0x14dc17a801b202e)))))) (q (q (q (q (q (w 0x24fc3c886c71bbe 0xc002860d0f0e 0x28426f4039801a 0x1545a48465047e) (w 0x236402b8ddf0d0a 0x229c46e882703a6 0x251c17487bf11be 0x1e1c4b0893f0f12)) (q (w 0x14306878f132e 0xea01ec88f0ade 0x18343c3896101b6 0x342bc803c8077) (w 0x2dea01ec0030072 0x15e447388a70382 0xe601e8039001a 0xc01ec1131b5d))) (q (q (w 0x1af42d386e28097 0x13e1ba811d205a 0x23c4030801d1235 0xc2b889070096) (w 0x15e01c88e3001a 0x175426185b1001d 0x23c158848b145e 0xc3c0c9893d02aa)) (q (w 0x14c02b88b30d0a 0x15c4483852d0386 0x13427688e3001a 0x256401c804b11e2) (w 0x184c027400f8002 0x13626b869e8097 0x20c402689a511e1 0x204c02588b3111e)))) (q (q (q (w 0x1a42b88907001e 0x14001800d11c6 0x3fea001c0010072 0x1dac5fe404b870e) (w 0x14476481ab138e 0xc48d81c10c06 0x342b8890705d2 0x4007803911c6)) (q (w 0x1f7400884dc8007 0x2242006c001003e 0xc006800f8af2 0x40088b7a803f) (w 0x36001801f001a 0x1e1c49f807f1121 0x1e44363878f132e 0xc00688930c1a))) (q (q (w 0x1364122849a801b 0xc7c4a782e4803f 0x8dc75081e50b66 0x225c04282f90b16) (w 0x256452980050a62 0x3f201cc0010376 0x8541068a25008a 0x1174156844a808b)) (q (w 0xc7c5dd802f1116 0x162c4508ea10072 0x2fe40428551006a 0x1e244a388910ada) (w 0x18ac29881bb0c1a 0x400680050006 0x1cba006c003001e 0x79c106813f061a))))) (q (q (q (q (w 0xa451f80fd001f 0x416081bb0726 0x340088b7b005f 0xab4022400d8002) (w 0xd600081bb0052 0xa451f800f119d 0x227416081bb0726 0x3e000800d0006)) (q (w 0x484192821702c9 0x29ec64884d3099a 0x92201cc61306f6 0x3a022c00112b2) (w 0x4448388e30ae2 0x40068003113a 0x401380448007 0x33b42f78062801b))) (q (q (w 0x1dec00689a30a1e 0x3600080030cd6 0xd8c1a38297069d 0x2b3c60d400f8002) (w 0x2e4c32e8285055e 0x220447a800f102e 0x8c002862b0a26 0x3f41db84ad0c36)) (q (w 0xc51281bb0052 0x186c18f84e10002 0x1ffa008c0010376 0x224c1fc8087001e) (w 0x3f400888971122 0xa430d8a25095a 0xc01180050376 0xc44b740118002)))) (q (q (q (w 0xc011860b0962 0x16449940278022 0x16ac5748b4b1b9e 0x1efc5ec8827136e) (w 0xc62b888df03ae 0x34022c203100d 0x15c458482f50062 0x9c34d85fd000a)) (q (w 0xc01180110092 0x1cd481d880c8063 0x1d9c41686fb001a 0x1b1436388ef0e4a) (w 0x14ac08e8d750d7a 0xb5403288eb00d2 0x1a6c2fe84ad0062 0x8c3df860b000a))) (q (q (w 0x9c02480110006 0x225c1f58010801b 0x360018023001a 0x15c400184b1002d) (w 0xc0068313110a 0x19c20488008023 0x22dc07e861b001e 0x144c0148a25115a)) (q (w 0x8c00281bb006a 0x3e0008003001a 0x321c41688f90f91 0x38143418d61111e) (w 0x3c4658571115a 0x4400680030046 0xd44b2400f8002 0x15c403e40118006)))))))) (q (q (q (q (q (q (q (w 0xc01188cb0022 0x232a007c00d001e 0x8c44b80350ae2 0x3400780031116) (w 0x1fbc05783b2801b 0xe43e987d512b2 0xfe43098475010e 0x1f943f687eb0fea)) (q (w 0x12c401180050342 0x144c73682c1147e 0x400680030c02 0x209c3f780ae801f) (w 0xecc170831f1b46 0x11400082c112b2 0xb0451f8e6d1102 0x14001800d0c02))) (q (q (w 0x3401785710002 0xc0c23c833e8023 0x23744858d75151a 0x140078011118a) (w 0xc01785130046 0x1a544654005801a 0x8c736802f000a 0x23aa002c003001a)) (q (w 0x12b4584857b1cca 0x3401780030046 0x135c25f4003800a 0x3f403b8564800b) (w 0x18540a28236801b 0x85409f83a903c6 0x1852007c00100e2 0x1dc077813f03ca)))) (q (q (q (w 0x12ec00780fd001a 0x416f400f8002 0x5e00082e28023 0xd02013c00105c1) (w 0x4173402f8002 0xd600089588063 0x3ea01cc00101cd 0x416040458002)) (q (w 0x13600082c28093 0x1f82027c00105b9 0x41ae40518002 0x15e000840a80a7) (w 0x185202cc0010829 0x43b540618002 0x19e00088d280c7 0x12f2034c00111c1))) (q (q (w 0x441d406b8002 0x1be000840c80db 0x269a03ac0011335 0x4425407d8002) (w 0x2060008fd280ff 0x276a041c00113ad 0x44f940858002 0x22e00089f88113)) (q (w 0x282a046c0011435 0x4231408f8002 0x25600089d28127 0xeca04bc0011461) (w 0x4339409d8002 0x2860008a4c813f 0x10f2051c00108b5 0x408640a58002))))) (q (q (q (q (w 0x2a600089fc814f 0x26f2055c00101e5 0x418740b18002 0x2d600089a48167) (w 0x120a05bc001018d 0x409140b98002 0x2fe00081b8817b 0x7d2060c0010365)) (q (w 0x407740c38002 0x32600080de818f 0x12a2067c0010425 0x41a740d18002) (w 0x35600083d681a7 0x150206bc0010409 0x41a140d98002 0x2ce05980268003))) (q (q (w 0x246206fc04d046d 0x110445940e1964e 0x265c4af852281c7 0x25403580fc81cb) (w 0xe402280fc80d7 0x11405f80168073 0x79c030806a802f 0x33c78c82fb03c2)) (q (w 0x301c072406b8092 0x1c8439289410d82 0x1dc23b40cf8e3a 0x2b408e40e58252) (w 0x1c7435e851d077e 0x2b61ba82cd12aa 0x39e28e89891329 0x144156867d07a5)))) (q (q (q (w 0xc605f803081d3 0x3ae04a809f01fa 0xc607e80450061 0x10fa022c0350165) (w 0x25401840b38006 0x2562b981ec8063 0x3b640984d704ed 0x2864001854701c5)) (q (w 0x8dc026808e81c7 0x1361ce80d100c2 0x1444625844f15e9 0x9740f285b3051a) (w 0x1840738dff133a 0x3ac471847d063e 0x1341d880710f9a 0x84459890706ea))) (q (q (w 0x843f8800301c6 0x37c034408f8146 0x3432068c39d01a2 0x1f3206fc0031bd6) (w 0x34403c896d1a32 0x37243d5899701da 0xdc06f88b3120e 0x26201bc0e3011e)) (q (w 0xba43df80f90012 0x400c2298c428013 0x255c28e82911426 0x2b411e826512aa) (w 0x337c752837509c2 0xba43df890d1166 0x23c01d8008811f 0x840514009806e)))))) (q (q (q (q (q (w 0xdec0fb896c806f 0x1ac2198831120e 0x30c06e831f00c2 0x22cc3f8889d01b2) (w 0xee00480a3006e 0x159c001856d11b5 0x36406480fc80c3 0x23dc44a80bd0c0e)) (q (w 0xc5eb408f8006 0x3eb421988dc815b 0x12406c80690ae6 0x16471840ad815a) (w 0x1ffc406804903d2 0x18ac055808f015a 0xbf2047c6131cc2 0x7a4303804906e2))) (q (q (w 0x18404787eb0fba 0x23f2030c0031a1a 0x4fa047c00317da 0xc0440280bf00ee) (w 0x23c48381e90c0e 0x1843f8889d0092 0xbea004c0090076 0x3b7a01dc1e10756)) (q (w 0x18dc47e406183ce 0x64004408f8006 0x19c027820c8013 0xabc3f18ac718fe) (w 0x132c23987af0c82 0x1d7428d851d1a32 0x25bc00b87eb15f6 0x17ac2f684b106ea)))) (q (q (q (w 0x2ebc33a80810bce 0x28c001860b0046 0x2864484404f8012 0x33c0a34067916a) (w 0xb34005880d1206 0x20450c85c906ea 0x2a417487bf0046 0x24011804f00ce)) (q (w 0xc01181c8809f 0x22542b4800a80cf 0x2ebc040860118a2 0x13c001802300ce) (w 0xe643f4404f8012 0xc054c0230962 0x22ac33188ac815b 0x2401189e3017b))) (q (q (w 0x2242061c003009e 0x314444a80c98ad2 0xbf2067c0030c02 0x1a40f084ab005a) (w 0x225446d804907f2 0x225a016c00311ee 0x162c6aa40c98192 0x10c43e80a70126)) (q (w 0xbf400383690756 0x32404181e1172e 0x9c14b831f197e 0x44c323801700d2) (w 0x1e001802d006a 0xb400380490191 0x21a003c023019e 0x23dc40588db07f2))))) (q (q (q (q (w 0x15a4406402d8006 0x1c0168e61100e 0x2f405686130046 0x13c00480030046) (w 0x8464f40078186 0x2600380a30006 0x22016c0991165 0x168c13540098032)) (q (w 0x9343c3896118f2 0x251c309878f132e 0x6606d860d0f12 0x13e45585751165) (w 0x24fc4b08da50031 0xc64f860d0f0e 0xc0048007009e 0x6600180a90013))) (q (q (w 0x2e174801d0015 0x8c33a83190135 0x1c00c800b00ce 0x22d2005c0090046) (w 0x2e004800b0102 0x203200ec9e30135 0x184c73088070ae2 0x3f0418b87c2809f)) (q (w 0xda417e827104f2 0x2d0c015802500f6 0x20c18f81cb192e 0x1f4034802700ae) (w 0x124300804f006a 0x191c00c8113003a 0x184c0048023000e 0x1c66e80030016)))) (q (q (q (w 0x1e00180090046 0x12ca004c0a51231 0x66003800b816e 0x12fc183833d2105) (w 0x350c4a68c0519c2 0x7630984d70b4a 0x144045849f00e9 0x9600188ff1c0a)) (q (w 0x3d4045849f0171 0x940118e050bda 0x96003801902c6 0x23dc40583f90009) (w 0x7440640058006 0x11400285691206 0x58c0118e050bda 0x6401282e90f7e))) (q (q (w 0x1a646284005800e 0x58c0018e050c02 0x160038019000a 0xc47e802111fd) (w 0x23a42b48b08800f 0x23c400cc02311d6 0x760018005007e 0x9600288491151)) (q (w 0x274404283a511d5 0xe7c26c84d106d2 0x202419a84c90776 0x5c79f803b00d2) (w 0x25c441488ed117a 0x251c2c3878712c2 0x12447486130f12 0x18343c8872718c6))))))) (q (q (q (q (q (q (w 0xc00288a9003a 0x1401288930002 0xc00280188003 0x6002800111e2) (w 0x6600180051365 0x1e1c00c872b11d5 0x6600288f10c1a 0x23c400c80951125)) (q (w 0xc000800511d2 0x8c16581628033 0x1447480010032 0x12b400340018006) (w 0x12bc00040058002 0x6600187e9000f 0x3a8200ec9e30009 0x251c19a84c9003e))) (q (q (w 0x1e443938c630f12 0xea00fc0050c1a 0x5c03487ef015e 0xe7c00f40258092) (w 0x25843c88727066a 0x16002860d0f0e 0x1e5400180251129 0x20ac00e80051016)) (q (w 0x20aa002c00312e2 0x14455888f016a 0x1f1a00ec0030002 0x68c04481991baa) (w 0x14455801d112a 0x430687910d8e 0x2002c0030032 0xc00288fd095a)))) (q (q (q (w 0xbc76183d2800b 0x15414283368033 0xbf41b48ddf1772 0x76024860703d2) (w 0x7e40f8bb70121 0x15cc4c780031fe5 0xae00280010a2a 0x1e01580070fe1)) (q (w 0x1e1c4b0907f003d 0x22ec445401f8c1a 0x273c019401f803e 0x1e941788e910aa6) (w 0x1e44388809106ea 0x2f5a015c78712c2 0xc306802b13c6 0xac00e90548057))) (q (q (w 0x24016402b8006 0x425455640098042 0x7c34282ad0032 0x258449f80010c8e) (w 0xc315860d0f0e 0x15cc0d180c48033 0x1e1c00080190ace 0x6601580050c1a)) (q (w 0x400c80b51a19 0xac00480030056 0x3d4c0354009800e 0x1af455c8af88033) (w 0x285c4238cb10e3a 0x5c00c883106f6 0x238c184889d0092 0x23403f825d1026))))) (q (q (q (q (w 0x19ec0a884eb1166 0x2434000851501c2 0x278c00cc003119a 0x204a00fc0070012) (w 0xc7c19a8027006a 0x15c09c806e804f 0x5c018803901fa 0x32c32c820a8057)) (q (w 0x3c6402c80c10546 0xac0f3806106d2 0x368c41880251ea6 0x22740248017004e) (w 0x641db862b003e 0x176200cc0070012 0x11941ec83db04fa 0x12c02a8e6f0332))) (q (q (w 0xab4342864705d2 0x7e00080b51062 0x241c4718e6f1cc5 0x227402080d50c0e) (w 0x22cc34282ad003e 0x400380090032 0x260028575000f 0x240028c9d000d)) (q (w 0xbda000c001095a 0x35c0184005817e 0xc02e88fc800f 0x11c07240098ace) (w 0x23a00cc1750162 0x18c37f40098012 0x1a404f801f81fa 0x181417e81e103ce)))) (q (q (q (w 0x12400b83710fea 0x13bc04e40258002 0x9405580a10a42 0x960008049002e) (w 0x181402483ad00e5 0x181401c801e804f 0x30417b8052803f 0xc0417e804313f6)) (q (w 0x5c034801f03ce 0x7e01386050092 0x9e001800117a5 0x40c07f80bf0019) (w 0x3641680190a4e 0x344092801917a9 0xacc004800d0006 0xc7f980031a16))) (q (q (w 0x15ea006c00317ae 0x28c006876d1fea 0x8d2006c0030042 0x389a00cc787127e) (w 0x6c06689ef0dc2 0x6e08c811d0a6e 0x237402d805f11d5 0x64019880d03fa)) (q (w 0x18343c887270012 0x2400d800d004e 0x1e4436387110f7e 0x343068787127e) (w 0x26ea006c00317ae 0x11f41038e3707ea 0x1e407e87cd0052 0x246c068807700e2)))))) (q (q (q (q (q (w 0x2448388e30fe2 0x38da00dc001001a 0x1c410382091ed2 0x16bc332804d001e) (w 0x3c1018918801f 0x241c48d801b1026 0x400687f10012 0x313c478400f807a)) (q (w 0x204200dc00d001e 0x175414282af1cde 0x19bc27f80131062 0x241c44e85af0542) (w 0x3c478891b0012 0x36000801b001a 0x3e001852f0049 0x148403b8005018d))) (q (q (w 0x7a44828e3106e2 0x40248037001e 0x14bc00f890a800b 0x1400e80030002) (w 0x1600683b70012 0x148403b82f7018d 0x3f402182f6801f 0x4602480290022)) (q (w 0xebc060800f1686 0x7a44828e3113f6 0x124002891b120e 0x160008009001a) (w 0x260118de71215 0x239c0018001000a 0x1600285130002 0xc0008bd31235)))) (q (q (q (w 0x183400c9054801b 0x3e001800d1122 0x1475f401391c6 0x145400580198006) (w 0x6e03680e88017 0xc200ec0031325 0x8b401780c101a6 0x6c00e89071d02)) (q (w 0x1400588b3055a 0x2e0098003001a 0x19c4059801520a9 0x3c00c8003001a) (w 0x5405d400f8016 0x23f445988f10ce2 0x2c0068005001e 0x304008400b8006))) (q (q (w 0x7a4718830113f6 0x3e02480170c0a 0x14bc00f8097000d 0x340058605001e) (w 0x144c45b40078006 0x160008005000e 0xc0008009000d 0x1c336800111ce)) (q (w 0xc3ca4001800a 0x22c403240058002 0xc000800511c6 0x1e2bc8000800b) (w 0x8c00186390001 0xc7eb80008013 0x280070012 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h11 h16 h28 h43 h44 h47 h52 h58 h59 h64 h81 h92 h100 h106 h107 h108 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3946,(R u1 Z3 1),(R u1 Z3 1)⟩,Z992,(R u43 Z1785 43),(R u121 Z3029 121)⟩,⟨⟨Z284,Z4044,Z284,Z284⟩,(R u85 Z1171 85),(R u120 Z2045 120),(R u120 Z3307 120)⟩,⟨⟨Z541,Z4147,Z541,Z541⟩,(R Z1391 u92 92),Z2412,Z3566⟩,⟨Z810,Z1569,(R u37 (R u21 Z2720 21) 37),Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121)⟩,⟨⟨Z335,Z4064,Z335,Z335⟩,Z1220,(R u108 (R u106 Z2158 106) 108),Z3337⟩,⟨Z596,Z1501,(R u108 Z2462 108),Z3616⟩,⟨(R u21 (R u1 Z847 1) 21),Z1588,Z2796,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R Z3207 u122 122)⟩,⟨⟨(R u65 Z434 65),Z4087,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R u101 Z2311 101),Z3434⟩,⟨(R Z670 u69 69),Z1527,(R (R Z2591 u116 116) u122 122),Z3680⟩,⟨Z927,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2858,Z3905⟩⟩,⟨⟨⟨Z156,Z4025,Z156,Z156⟩,(R u21 Z1131 21),(R u101 Z1986 101),Z3263⟩,⟨⟨(R u106 Z489 106),(R Z4109 u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1337 u92 92) u122 122),Z2358,Z3505⟩,⟨(R (R Z750 u11 11) u47 47),Z1547,(R Z2644 u116 116),Z3760⟩,⟨Z967,(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1027,(R (R Z1813 u100 100) u107 107),(R Z3050 u107 107)⟩,⟨⟨Z288,Z4049,Z288,Z288⟩,Z1190,(R u120 Z2053 120),Z3317⟩,⟨⟨Z550,Z4152,Z550,Z550⟩,(R u21 Z1455 21),Z2424,Z3574⟩,⟨Z814,Z1573,(R u101 (R u85 Z2746 85) 101),Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3972,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),Z3155⟩,⟨⟨(R Z352 u69 69),Z4070,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1224 120),(R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59),Z3352⟩,⟨(R Z612 u92 92),Z1507,Z2485,Z3620⟩,⟨Z897,Z1595,Z2823,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z455,Z4091,Z455,Z455⟩,(R u121 Z1277 121),Z2325,Z3445⟩,⟨Z705,Z1533,(R u52 Z2595 52),Z3718⟩,⟨(R Z931 u81 81),Z1642,(R u120 Z2894 120),Z3911⟩⟩,⟨⟨⟨Z161,Z4029,Z161,Z161⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z3294⟩,⟨⟨Z496,Z4133,Z496,Z496⟩,Z1341,(R u106 Z2366 106),Z3519⟩,⟨Z757,Z1553,(R u52 Z2650 52),Z3776⟩,⟨Z971,(R u101 (R u65 Z1704 65) 101),(R u121 Z2936 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1039 u92 92) u116 116),Z1825,Z3105⟩,⟨⟨(R Z298 u69 69),(R Z4053 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1205 u56 56),(R u57 (R u43 Z2076 43) 57),Z3321⟩,⟨⟨(R Z564 u107 107),Z4158,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u85 Z1481 85),(R Z2431 u107 107),Z3579⟩,⟨Z818,Z1579,Z2773,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4074,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u120 Z1228 120),(R u108 (R u106 Z2265 106) 108),Z3399⟩,⟨Z647,Z1514,Z2541,Z3653⟩,⟨Z906,Z1599,(R u120 Z2838 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z465,Z4099,Z465,Z465⟩,(R (R Z1310 u28 28) u58 58),Z2339,Z3467⟩,⟨Z721,Z1539,Z2610,Z3737⟩,⟨Z936,(R Z1653 u92 92),(R u120 (R Z2908 u116 116) 120),Z3917⟩⟩,⟨⟨⟨Z175,Z4034,Z175,Z175⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u120 Z3299 120)⟩,⟨⟨(R u106 Z500 106),Z4138,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2370,Z3525⟩,⟨Z773,Z1558,(R u52 Z2657 52),Z3813⟩,⟨Z981,(R u106 Z1758 106),(R u121 Z2940 121),Z3937⟩⟩⟩,⟨⟨⟨⟨Z35,Z3961,Z35,Z35⟩,(R u21 Z1045 21),(R Z1840 u44 44),(R u57 Z3117 57)⟩,⟨⟨(R Z326 u5 5),Z4059,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1216,(R u121 Z2109 121),Z3327⟩,⟨⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),Z4165,(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,(R u85 Z1490 85),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3610⟩,⟨Z823,Z1584,(R u120 Z2792 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u37 Z1908 37),Z3198⟩,⟨⟨Z404,(R Z4079 u100 100),Z404,Z404⟩,(R u57 Z1242 57),(R u37 Z2284 37),Z3418⟩,⟨Z656,Z1518,Z2577,Z3665⟩,⟨Z923,(R (R Z1628 u28 28) u64 64),(R u120 Z2842 120),Z3901⟩⟩,⟨⟨⟨Z149,Z4019,Z149,Z149⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z3259⟩,⟨⟨Z476,(R Z4105 u100 100),Z476,Z476⟩,(R (R Z1314 u28 28) u58 58),Z2349,Z3495⟩,⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z1543,Z2639,Z3749⟩,⟨Z954,(R Z1657 u92 92),(R u57 Z2923 57),Z3922⟩⟩,⟨⟨⟨Z184,(R Z4038 u100 100),Z184,Z184⟩,(R u85 Z1167 85),Z2022,Z3303⟩,⟨⟨(R u106 Z504 106),Z4142,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1387,(R u106 Z2374 106),Z3550⟩,⟨Z806,Z1562,(R u52 Z2667 52),Z3823⟩,⟨(R Z985 u81 81),(R u43 Z1773 43),(R u121 Z2944 121),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1010 u28 28),Z1788,(R u121 Z3036 121)⟩,⟨⟨Z285,Z4045,Z285,Z285⟩,Z1180,Z2046,(R u120 Z3308 120)⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,(R Z1392 u92 92),Z2416,Z3569⟩,⟨Z811,Z1570,(R u101 (R u85 Z2736 85) 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1052 21),(R u101 Z1889 101),(R u121 Z3143 121)⟩,⟨⟨Z343,Z4065,Z343,Z343⟩,(R u120 Z1221 120),(R (R u106 Z2168 106) u122 122),Z3339⟩,⟨(R u108 Z598 108),Z1503,(R u108 Z2466 108),Z3617⟩,⟨(R u21 (R u1 Z849 1) 21),Z1589,Z2797,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3993 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z443 65),Z4088,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3436⟩,⟨Z671,Z1529,(R Z2592 u122 122),Z3689⟩,⟨Z928,Z1634,(R u120 Z2887 120),(R Z3906 u100 100)⟩⟩,⟨⟨⟨Z158,Z4026,Z158,Z158⟩,(R u21 Z1132 21),(R u101 Z1987 101),Z3291⟩,⟨⟨Z491,(R Z4111 u100 100),Z491,Z491⟩,(R (R Z1338 u92 92) u122 122),Z2359,Z3506⟩,⟨Z751,Z1548,(R Z2645 u116 116),Z3762⟩,⟨Z968,(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),(R Z1814 u100 100),Z3052⟩,⟨⟨Z291,Z4050,Z291,Z291⟩,Z1193,(R u120 Z2057 120),Z3318⟩,⟨⟨Z555,Z4153,Z555,Z555⟩,Z1470,Z2428,Z3575⟩,⟨Z815,Z1574,Z2753,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1894 101),Z3158⟩,⟨⟨Z360,Z4071,Z360,Z360⟩,Z1225,(R (R (R (R u43 (R Z2195 u11 11) 43) u44 44) u47 47) u59 59),Z3384⟩,⟨Z618,Z1511,Z2488,Z3645⟩,⟨Z898,Z1596,Z2824,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4005,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),(R u101 Z1940 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,(R u121 Z1280 121),Z2329,Z3446⟩,⟨Z718,Z1536,(R u52 Z2600 52),Z3719⟩,⟨(R Z932 u81 81),Z1646,(R u120 Z2901 120),Z3913⟩⟩,⟨⟨⟨Z164,Z4031,Z164,Z164⟩,(R u21 Z1143 21),(R u101 Z1997 101),(R u120 Z3295 120)⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,(R (R Z1363 u28 28) u59 59),(R u106 Z2367 106),Z3521⟩,⟨Z763,Z1554,(R u52 Z2651 52),Z3786⟩,⟨Z972,Z1712,(R u121 Z2937 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3958,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1040 u92 92) u116 116),(R u52 Z1828 52),(R u57 Z3106 57)⟩,⟨⟨Z308,Z4056,Z308,Z308⟩,Z1213,(R u57 (R u43 Z2080 43) 57),Z3322⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,(R u85 Z1482 85),(R Z2433 u107 107),Z3591⟩,⟨Z819,Z1580,(R Z2776 u56 56),Z3866⟩⟩,⟨⟨⟨Z87,Z3979,Z87,Z87⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R Z3183 u58 58)⟩,⟨⟨Z400,Z4076,Z400,Z400⟩,Z1229,(R u108 (R (R Z2274 u100 100) u107 107) 108),Z3412⟩,⟨Z648,Z1515,(R u52 Z2553 52),Z3656⟩,⟨Z920,Z1603,(R u120 Z2839 120),Z3897⟩⟩,⟨⟨⟨Z139,Z4015,Z139,Z139⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z3241⟩,⟨⟨Z470,Z4100,Z470,Z470⟩,(R (R Z1311 u28 28) u58 58),Z2343,Z3488⟩,⟨Z722,Z1540,Z2613,Z3742⟩,⟨Z941,(R Z1654 u92 92),(R u120 Z2909 120),Z3918⟩⟩,⟨⟨⟨Z178,Z4035,Z178,Z178⟩,(R u85 Z1157 85),Z2011,Z3300⟩,⟨⟨(R u106 Z501 106),Z4139,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1367 u11 11) u59 59),Z2371,Z3545⟩,⟨Z775,Z1559,(R u52 Z2661 52),Z3816⟩,⟨Z982,(R Z1761 u100 100),(R u121 Z2941 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3963,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R u37 Z1873 37),(R u57 Z3118 57)⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,(R u120 Z1217 120),(R u108 (R u106 Z2145 106) 108),Z3328⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4166,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R u85 Z1493 85),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3613⟩,⟨Z825,Z1585,(R u120 Z2793 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3985,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u37 Z1913 37),Z3204⟩,⟨⟨Z405,(R Z4080 u100 100),Z405,Z405⟩,(R u57 Z1245 57),(R Z2299 u47 47),Z3420⟩,⟨Z657,Z1519,Z2586,Z3666⟩,⟨Z924,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2849,Z3902⟩⟩,⟨⟨⟨Z150,Z4020,Z150,Z150⟩,Z1128,(R u37 Z1974 37),Z3260⟩,⟨⟨(R Z481 u42 42),(R Z4106 u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1319,(R Z2351 u42 42),Z3496⟩,⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z1544,(R Z2641 u116 116),Z3756⟩,⟨Z956,(R Z1658 u92 92),(R u57 Z2924 57),Z3923⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4041,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1168 85),Z2026,(R u120 Z3304 120)⟩,⟨⟨(R u106 Z505 106),Z4143,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1388 u92 92),Z2375,Z3551⟩,⟨Z807,Z1563,(R u37 (R u21 Z2710 21) 37),Z3824⟩,⟨(R Z988 u81 81),(R u43 Z1774 43),(R (R u121 Z2945 121) u122 122),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3948,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,Z1810,(R u121 Z3038 121)⟩,⟨⟨Z286,Z4047,Z286,Z286⟩,Z1182,(R u120 Z2047 120),(R u120 Z3310 120)⟩,⟨⟨Z544,Z4149,Z544,Z544⟩,Z1393,Z2417,Z3570⟩,⟨Z812,Z1571,(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3968,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1053 21),(R u101 Z1890 101),(R u121 Z3144 121)⟩,⟨⟨Z346,Z4066,Z346,Z346⟩,Z1222,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3341⟩,⟨(R u108 Z600 108),Z1504,(R u108 Z2468 108),Z3618⟩,⟨Z883,Z1591,Z2804,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z447 65),Z4089,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),(R u101 Z2320 101),Z3437⟩,⟨Z678,Z1530,(R (R Z2593 u116 116) u122 122),Z3694⟩,⟨Z929,Z1635,(R u120 Z2888 120),Z3909⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R u120 Z3292 120)⟩,⟨⟨(R u106 Z492 106),(R Z4112 u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1339 u122 122),(R u106 Z2361 106),Z3515⟩,⟨Z753,Z1550,Z2646,Z3763⟩,⟨Z969,(R u101 (R u65 Z1698 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3928 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1037 u92 92) u116 116),(R (R Z1815 u100 100) u107 107),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z293,Z4051,Z293,Z293⟩,Z1196,(R Z2059 u100 100),Z3319⟩,⟨⟨(R Z560 u107 107),Z4156,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u85 Z1475 85),(R Z2429 u107 107),Z3577⟩,⟨Z816,Z1575,Z2770,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z372,Z4072,Z372,Z372⟩,(R u120 Z1226 120),(R u108 (R u106 Z2261 106) 108),Z3390⟩,⟨(R Z643 u5 5),Z1512,(R u121 Z2516 121),Z3647⟩,⟨Z901,Z1597,(R Z2829 u56 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),Z1957,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z460,Z4097,Z460,Z460⟩,(R Z1282 u81 81),Z2332,Z3460⟩,⟨Z719,Z1537,(R u52 Z2604 52),Z3722⟩,⟨(R Z933 u81 81),Z1647,(R u120 (R Z2906 u116 116) 120),Z3915⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,(R u21 Z1144 21),(R u101 Z1998 101),Z3297⟩,⟨⟨(R u106 Z498 106),Z4135,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u106 Z2368 106),Z3522⟩,⟨Z765,Z1556,(R u52 Z2655 52),Z3789⟩,⟨Z979,(R u106 Z1755 106),(R u121 Z2938 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1041 u92 92) u116 116),(R u52 Z1830 52),(R u57 Z3111 57)⟩,⟨⟨Z309,Z4057,Z309,Z309⟩,Z1214,(R u121 (R u106 Z2096 106) 121),Z3323⟩,⟨⟨(R (R (R Z586 u11 11) u16 16) u28 28),Z4160,(R (R (R Z586 u11 11) u16 16) u28 28),(R (R (R Z586 u11 11) u16 16) u28 28)⟩,(R u85 Z1487 85),Z2435,Z3601⟩,⟨Z820,Z1582,(R u120 Z2790 120),Z3868⟩⟩,⟨⟨⟨Z88,Z3980,Z88,Z88⟩,(R u85 Z1073 85),Z1905,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,Z1235,Z2276,Z3415⟩,⟨Z650,Z1516,(R u52 Z2554 52),Z3661⟩,⟨Z921,Z1605,(R u120 Z2840 120),Z3898⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R u85 Z1110 85),(R u37 Z1962 37),Z3247⟩,⟨⟨Z471,Z4101,Z471,Z471⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3489⟩,⟨Z723,Z1541,(R Z2620 u59 59),Z3746⟩,⟨Z944,(R Z1655 u92 92),(R u120 (R Z2910 u116 116) 120),Z3919⟩⟩,⟨⟨⟨Z179,Z4036,Z179,Z179⟩,(R u85 Z1159 85),Z2016,(R u120 Z3301 120)⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,Z1379,(R u106 Z2372 106),Z3546⟩,⟨Z804,Z1560,(R u52 Z2662 52),Z3820⟩,⟨(R Z983 u81 81),Z1765,(R u121 Z2942 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3964,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1048 21),(R u37 Z1878 37),(R u121 Z3132 121)⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,(R u120 Z1218 120),(R u108 (R u106 Z2154 106) 108),Z3331⟩,⟨⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z4167,(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,Z1496,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3614⟩,⟨(R u21 (R u1 Z836 1) 21),Z1586,(R u120 Z2794 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3987,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R Z3205 u122 122)⟩,⟨⟨(R u1 Z411 1),Z4085,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1248 57),(R u101 Z2304 101),Z3432⟩,⟨Z660,Z1520,(R (R Z2588 u116 116) u122 122),Z3668⟩,⟨Z925,(R (R Z1630 u16 16) u64 64),Z2850,Z3903⟩⟩,⟨⟨⟨Z152,Z4021,Z152,Z152⟩,Z1129,(R Z1983 u47 47),Z3261⟩,⟨⟨(R Z484 u42 42),(R Z4107 u100 100),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1331,(R Z2354 u42 42),Z3500⟩,⟨(R (R Z748 u16 16) u47 47),Z1545,(R Z2642 u116 116),Z3758⟩,⟨Z959,Z1659,(R u57 Z2925 57),Z3924⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4042,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1169 85),Z2029,(R u120 Z3305 120)⟩,⟨⟨Z506,Z4145,Z506,Z506⟩,(R Z1389 u92 92),Z2379,Z3563⟩,⟨Z808,Z1565,(R u37 (R u21 Z2716 21) 37),Z3825⟩,⟨Z989,(R u43 Z1782 43),(R u121 Z3026 121),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3949 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1018,(R (R Z1812 u100 100) u107 107),(R u121 Z3040 121)⟩,⟨⟨Z287,Z4048,Z287,Z287⟩,Z1187,(R u120 Z2051 120),Z3313⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,(R u21 Z1449 21),Z2418,Z3572⟩,⟨Z813,Z1572,(R u101 (R u85 Z2745 85) 101),Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3969 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1057 21),(R u101 Z1891 101),(R u121 Z3150 121)⟩,⟨⟨(R Z349 u69 69),(R Z4067 u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1223 120),(R (R (R (R u43 (R Z2193 u11 11) 43) u44 44) u47 47) u59 59),Z3351⟩,⟨(R u108 Z609 108),Z1506,(R u108 Z2473 108),Z3619⟩,⟨Z894,Z1592,Z2806,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4001,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z3211⟩,⟨⟨(R u65 Z449 65),Z4090,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1274 121),(R u101 Z2322 101),Z3439⟩,⟨Z690,Z1532,Z2594,Z3716⟩,⟨(R Z930 u81 81),Z1636,(R u120 Z2889 120),Z3910⟩⟩,⟨⟨⟨Z160,Z4028,Z160,Z160⟩,(R u21 Z1140 21),(R u101 Z1995 101),Z3293⟩,⟨⟨(R u106 Z495 106),(R Z4113 u100 100),(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1340 u92 92) u122 122),(R u106 Z2362 106),Z3517⟩,⟨Z754,Z1551,(R u52 Z2649 52),Z3764⟩,⟨Z970,(R u101 (R u65 Z1703 65) 101),(R u121 Z2935 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1038 u116 116),(R u52 Z1824 52),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z296 u69 69),Z4052,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1199,Z2064,Z3320⟩,⟨⟨(R Z562 u107 107),Z4157,(R Z562 u107 107),(R Z562 u107 107)⟩,(R u85 Z1478 85),(R Z2430 u107 107),Z3578⟩,⟨Z817,Z1577,Z2771,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1064 85),(R u101 Z1896 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z374 u16 16),Z4073,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u120 Z1227 120),(R u108 (R u106 Z2262 106) 108),Z3395⟩,⟨Z645,Z1513,(R Z2537 u81 81),Z3651⟩,⟨Z903,Z1598,(R u120 Z2837 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),Z1958,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z462,Z4098,Z462,Z462⟩,Z1288,Z2333,Z3465⟩,⟨Z720,Z1538,Z2607,Z3724⟩,⟨(R Z934 u81 81),Z1648,(R u120 (R Z2907 u116 116) 120),Z3916⟩⟩,⟨⟨⟨Z173,Z4033,Z173,Z173⟩,(R u21 Z1145 21),(R u101 Z1999 101),(R u120 Z3298 120)⟩,⟨⟨Z499,Z4136,Z499,Z499⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2369,Z3524⟩,⟨Z771,Z1557,(R u52 Z2656 52),Z3810⟩,⟨Z980,(R u106 Z1756 106),(R u121 Z2939 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3960,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1044 21),(R u52 Z1837 52),(R u57 Z3112 57)⟩,⟨⟨(R Z323 u5 5),Z4058,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1215 120),(R u121 (R u106 Z2100 106) 121),Z3325⟩,⟨⟨(R (R (R Z587 u11 11) u16 16) u44 44),Z4161,(R (R (R Z587 u11 11) u16 16) u44 44),(R (R (R Z587 u11 11) u16 16) u44 44)⟩,(R u85 Z1488 85),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3608⟩,⟨Z822,Z1583,(R u120 Z2791 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3981,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1907 37),Z3193⟩,⟨⟨Z403,Z4078,Z403,Z403⟩,(R u57 Z1239 57),(R u37 Z2281 37),Z3417⟩,⟨Z651,Z1517,(R Z2566 u58 58),Z3663⟩,⟨Z922,Z1606,(R u120 Z2841 120),Z3900⟩⟩,⟨⟨⟨Z146,Z4018,Z146,Z146⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z3258⟩,⟨⟨Z473,Z4102,Z473,Z473⟩,(R Z1313 u58 58),Z2345,Z3491⟩,⟨Z724,Z1542,Z2636,Z3747⟩,⟨Z945,Z1656,(R u120 (R Z2911 u116 116) 120),Z3920⟩⟩,⟨⟨⟨Z181,Z4037,Z181,Z181⟩,(R u85 Z1166 85),Z2020,Z3302⟩,⟨⟨(R u106 Z503 106),Z4141,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1384,(R u106 Z2373 106),Z3547⟩,⟨Z805,Z1561,(R u52 Z2663 52),Z3821⟩,⟨(R Z984 u81 81),(R u43 Z1770 43),(R u121 Z2943 121),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3965,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1049 21),(R u37 Z1879 37),(R u121 Z3137 121)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,Z1219,(R u108 (R u106 Z2156 106) 108),Z3333⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1500,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3615⟩,⟨(R u21 (R u1 Z842 1) 21),Z1587,(R u120 Z2795 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3989,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u101 Z1933 101),(R Z3206 u122 122)⟩,⟨⟨(R u1 Z414 1),Z4086,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1251 57),(R u101 Z2310 101),Z3433⟩,⟨(R Z668 u69 69),Z1524,(R (R Z2589 u116 116) u122 122),Z3670⟩,⟨Z926,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2852,Z3904⟩⟩,⟨⟨⟨Z155,(R Z4022 u100 100),Z155,Z155⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z3262⟩,⟨⟨Z488,(R Z4108 u100 100),Z488,Z488⟩,(R (R Z1336 u92 92) u122 122),(R u106 Z2356 106),Z3501⟩,⟨(R (R (R Z749 u11 11) u16 16) u47 47),Z1546,(R Z2643 u116 116),Z3759⟩,⟨Z962,(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),Z3925⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,(R u85 Z1170 85),(R Z2034 u56 56),Z3306⟩,⟨⟨Z539,Z4146,Z539,Z539⟩,(R Z1390 u92 92),Z2411,Z3564⟩,⟨Z809,Z1566,(R u37 (R u21 Z2719 21) 37),Z3830⟩,⟨Z990,(R u43 Z1783 43),(R u121 Z3027 121),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
