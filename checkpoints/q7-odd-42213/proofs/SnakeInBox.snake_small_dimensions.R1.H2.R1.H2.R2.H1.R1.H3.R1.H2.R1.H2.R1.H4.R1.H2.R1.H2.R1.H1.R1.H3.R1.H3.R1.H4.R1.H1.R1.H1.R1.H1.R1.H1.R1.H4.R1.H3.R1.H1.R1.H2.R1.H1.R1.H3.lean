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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158724870216) (lf 57349) (lf 57349)) (lf 15906250925) (lf 16040714439) (lf 3227907)) (node (lf 112711552966797) (lf 1387141674136010772) (lf 139103322218715) (lf 3342661)) (node (lf 1677893641) (lf 1564735) (lf 1958123) (lf 92368640737296)) (node (lf 88255274378863047984037892) (lf 125907571875973) (lf 2056315) (lf 98967321215016))) (node (node (node (lf 13221568645) (lf 15301697636) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 123709085573265) (lf 3211543)) (node (lf 6493974569610265067656) (lf 135252682399910) (lf 123710025097375) (lf 3424599)) (node (lf 1286173) (lf 140200686117051) (lf 1957999) (lf 13087473688)) (node (lf 30239724216359) (lf 927851487757353094) (lf 1711436586065690684) (lf 12080144436))) (node (node (node (lf 40134925950983) (lf 16913465468) (lf 40134925950983) (lf 40134925950983)) (lf 97318524493969) (lf 1728709) (lf 3424553)) (node (lf 15944596496389) (lf 68723839311931) (lf 1876069) (lf 3309923)) (node (lf 105014166282395) (lf 1581121) (lf 17248936113) (lf 13087506460)) (node (lf 1384489) (lf 1679555) (lf 210015244632126) (lf 125356540198966))) (node (node (lf 110510650499205) (lf 3691421747) (lf 6241869907) (lf 3408183)) (node (lf 99516339626117) (lf 139100906021045) (lf 1108016365720846534) (lf 3219847)) (node (lf 88521223381137) (lf 1597507) (lf 2023635) (lf 138549069316126)) (node (lf 10994736881380318609442) (lf 15906513101) (lf 17249067201) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 15772221512) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 16040714383) (lf 3350935)) (node (lf 9961593105864873598982) (lf 103366241173652) (lf 15101305037) (lf 3408201)) (node (lf 1269787) (lf 35738356211759) (lf 68726792429645) (lf 123154966773776)) (node (lf 99517145063557) (lf 1630279) (lf 8523833435) (lf 13087604776))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 15101206733) (lf 3424537)) (node (lf 7674638256168252850312) (lf 94905178124558541550665754) (lf 1144037465621479630) (lf 3490139)) (node (lf 88521223397525) (lf 106115691307167) (lf 17114718439) (lf 126454038577176)) (node (lf 88859811084653856798556166) (lf 4899528713) (lf 139105067180221) (lf 125356405981236))) (node (node (lf 40134925950981) (lf 11879702673) (lf 120960373522580) (lf 3244331)) (node (lf 10182728842672787832836) (lf 68723839311925) (lf 125909316706469) (lf 3178861)) (node (lf 999903581619609754) (lf 175926223028272) (lf 140753462198448) (lf 126454307012636)) (node (lf 97318121824421) (lf 1794255) (lf 9445881521099734106302) (lf 16644489270))) (node (node (lf 110511187435657) (lf 92484965266054652776169490) (lf 14967070875) (lf 3391803)) (node (lf 6641530511650192507012) (lf 139101174472885) (lf 1108016365720617126) (lf 3441021)) (node (lf 123708011454617) (lf 811075) (lf 2056371) (lf 12214255651)) (node (lf 1532079) (lf 15906611405) (lf 141304224751809) (lf 15033983072)))) (node (node (node (node (lf 106662426886276) (lf 125359358771296) (lf 106662426886276) (lf 106662426886276)) (lf 1433647) (lf 53331750412305) (lf 3547567)) (node (lf 96217938911367) (lf 1499191) (lf 123709890863261) (lf 3244363)) (node (lf 102815008792731) (lf 69823350956063) (lf 16980484325) (lf 85772107743256)) (node (lf 125906229502117) (lf 6912860231) (lf 16980598971) (lf 126455112319016))) (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 15101206673) (lf 3326235)) (node (lf 679955) (lf 12819325083) (lf 23623114844) (lf 3318163)) (node (lf 103914654638229) (lf 140200551866551) (lf 17114718383) (lf 138548666662936)) (node (lf 127005338443943) (lf 13490512009) (lf 1153060609606910140) (lf 16644472884))) (node (node (lf 40134926082057) (lf 106114751766673) (lf 2040033) (lf 3326257)) (node (lf 10537312403) (lf 33538661785629) (lf 1062975421309026468) (lf 3309935)) (node (lf 88521357631633) (lf 106115557105825) (lf 140753327751344) (lf 92369580261406)) (node (lf 96768366002312) (lf 1679437) (lf 9408965512754617893054) (lf 109964048269376))) (node (node (lf 1155085) (lf 12550856883) (lf 68725987057755) (lf 3375425)) (node (lf 450585) (lf 103915996946589) (lf 6912811049) (lf 3383707)) (node (lf 417827) (lf 1859779) (lf 1126035161941164210) (lf 15033172003)) (node (lf 1417261) (lf 5436465223) (lf 17249018081) (lf 15436636262)))) (node (node (node (node (lf 2483200005) (lf 16644833376) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 12396576851988690042896) (lf 3244303)) (node (lf 44533509398537) (lf 104465887019174) (lf 9298167940976811278492) (lf 3457359)) (node (lf 120407194820755) (lf 96111964126363120197550110) (lf 16980484269) (lf 98966247473176)) (node (lf 1026919682631073957) (lf 127007486189767) (lf 9372081034554964132026) (lf 138549740404776))) (node (node (node (lf 13356032135) (lf 16912449643) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 679955) (lf 3309861)) (node (lf 1220629) (lf 9224227824150620029082) (lf 9445746397716005126304) (lf 3473761)) (node (lf 8117414157133615890572) (lf 140200551833759) (lf 9372022478413690945710) (lf 92369446043676)) (node (lf 127005875364007) (lf 647235) (lf 2089087) (lf 12214362166))) (node (node (lf 92919001325703) (lf 11879653521) (lf 2039961) (lf 3424565)) (node (lf 10537345173) (lf 106115557187765) (lf 13208364209366475784230) (lf 3391859)) (node (lf 106113677910169) (lf 1153027620231151776) (lf 679987) (lf 109961766567966)) (node (lf 483373) (lf 7315497029) (lf 141304359002305) (lf 12885778496))) (node (node (lf 95118293082253) (lf 11363464594523139899412) (lf 68725987057693) (lf 3506497)) (node (lf 450591) (lf 9298023808194401697964) (lf 909419) (lf 3539327)) (node (lf 29139809902597) (lf 13758963909) (lf 17114783975) (lf 1925155)) (node (lf 7315234853) (lf 14027448519) (lf 3162371) (lf 16912449603))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125357748158536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 13893165199) (lf 3252619)) (node (lf 918828891648401540) (lf 103915996995749) (lf 16980353243) (lf 3227975)) (node (lf 153933305774088) (lf 35738356244535) (lf 1925347) (lf 100065222246416)) (node (lf 99517413531813) (lf 15369609413) (lf 8523849851) (lf 100066832859176))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 14027448465) (lf 3227927)) (node (lf 7674566190327676371080) (lf 1107989974220161190) (lf 140202833862815) (lf 3490135)) (node (lf 51129237069845) (lf 106115691372719) (lf 69826438291535) (lf 109961363914776)) (node (lf 30239321546759) (lf 1035941177349128326) (lf 1711436586065559612) (lf 13087703092))) (node (node (node (lf 13745036271621) (lf 17047683198) (lf 13745036271621) (lf 13745036271621)) (lf 11879702697) (lf 1810629) (lf 3522857)) (node (lf 29139004497941) (lf 68723570860085) (lf 7315693605) (lf 3391845)) (node (lf 122606352326799) (lf 1441187619047702576) (lf 17248919761) (lf 109961632350236)) (node (lf 26940786663461) (lf 1794253) (lf 141304358985919) (lf 126456051843126))) (node (node (lf 92919001325701) (lf 3959857203) (lf 12765696388745191374874) (lf 3424567)) (node (lf 10537312389) (lf 139100906021021) (lf 1108016365720846502) (lf 3375485)) (node (lf 106113677893785) (lf 565315) (lf 2023603) (lf 139648580960286)) (node (lf 1433773) (lf 14027432077) (lf 141304358772929) (lf 13422362691)))) (node (node (node (node (lf 1204359) (lf 16644636744) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 8781650092566125265038) (lf 3416479)) (node (lf 87420906365063) (lf 99517749035156) (lf 16980386013) (lf 3424585)) (node (lf 10404224882845128286226) (lf 69823350956087) (lf 68726792429613) (lf 16644177936)) (node (lf 125906229469349) (lf 5302198343) (lf 8523833403) (lf 109962437656616))) (node (node (node (lf 1105927) (lf 15435915366) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 14027432081) (lf 3490073)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 1008928926708908190) (lf 3178845)) (node (lf 88521223397517) (lf 140200686117039) (lf 16040911055) (lf 10201423896)) (node (lf 88859811120685952352403462) (lf 4899512329) (lf 141304224653533) (lf 126455917625396))) (node (node (lf 22541666230281) (lf 106114751766697) (lf 680007) (lf 3260715)) (node (lf 99516071190675) (lf 35738221912093) (lf 129757741859012) (lf 3309933)) (node (lf 999903581619609742) (lf 175926223011888) (lf 130857723101360) (lf 16644276252)) (node (lf 792726454291169416) (lf 1925327) (lf 9445881521099733975230) (lf 138550679928886))) (node (node (lf 110512261177481) (lf 12282405043) (lf 14698569883) (lf 3211583)) (node (lf 204819) (lf 106115557073053) (lf 9076870067985174806694) (lf 3506557)) (node (lf 8264866511433774596240) (lf 1614019) (lf 1859795) (lf 12885426211)) (node (lf 1925295) (lf 15906480269) (lf 17249050849) (lf 15301640259)))) (node (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 53331750395977) (lf 3383707)) (node (lf 113810124955783) (lf 4228309031) (lf 16980353229) (lf 3260747)) (node (lf 120407194837147) (lf 69823216705591) (lf 15906676941) (lf 86871619387416)) (node (lf 125905692565637) (lf 5302181895) (lf 17114816731) (lf 11275165736))) (node (node (node (lf 13355786375) (lf 139653412798566) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 8265082710607389065360) (lf 3391773)) (node (lf 10403094675) (lf 16845889723) (lf 23623114832) (lf 3375457)) (node (lf 8117288054694580748428) (lf 140200551866527) (lf 16040714415) (lf 139648178307096)) (node (lf 100616656707719) (lf 14027399365) (lf 1153060609606779068) (lf 138550545711156))) (node (node (lf 84122371432583) (lf 12953460909) (lf 1843353) (lf 3309875)) (node (lf 12147925139) (lf 68723570810925) (lf 129757741613220) (lf 3342703)) (node (lf 106113677910173) (lf 141300197728433) (lf 1007699) (lf 98966650126366)) (node (lf 96768365985928) (lf 6241787981) (lf 141304359002361) (lf 123158187999296))) (node (node (lf 24740152582149) (lf 12282388627) (lf 53332555816989) (lf 3408193)) (node (lf 253971) (lf 139100905971885) (lf 6778593321) (lf 3408255)) (node (lf 811043) (lf 1613893) (lf 17114800375) (lf 15301640227)) (node (lf 3288703013) (lf 7449747535) (lf 17249018049) (lf 1597547)))) (node (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 14027448521) (lf 3457297)) (node (lf 10035244958226898321416) (lf 1107989974220161190) (lf 140202833862875) (lf 3178833)) (node (lf 981886983952629915) (lf 96114251522628260181950494) (lf 15906480301) (lf 100065759117336)) (node (lf 1026915284316102788) (lf 113812943986823) (lf 2072701) (lf 139649252048936))) (node (node (node (lf 891803995215036551) (lf 16913358972) (lf 891803995215036551) (lf 891803995215036551)) (lf 35737416572945) (lf 1794259) (lf 3211559)) (node (lf 15944596496403) (lf 1548349) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 1302559) (lf 140200551768223) (lf 17248936173) (lf 98966515908636)) (node (lf 127005875298439) (lf 745551) (lf 210015244730478) (lf 13087719478))) (node (node (lf 110512261111943) (lf 12953460881) (lf 16711950537) (lf 3506485)) (node (lf 99516071190661) (lf 106115557187741) (lf 127008828350631) (lf 3252619)) (node (lf 106113677910161) (lf 9445602264933595480224) (lf 1666398938913718322) (lf 123155906297886)) (node (lf 385059) (lf 7315628109) (lf 17249067257) (lf 15772155968))) (node (node (lf 112710479126669) (lf 1387141674136125476) (lf 12839366271999406604316) (lf 3522881)) (node (lf 450567) (lf 9298023808194401697948) (lf 876643) (lf 83572547584016)) (node (lf 55528894308389) (lf 125907840344261) (lf 17114783927) (lf 2031651)) (node (lf 11879686309) (lf 14966989007) (lf 3187075) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 126457259802696) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 16040845519) (lf 3293443)) (node (lf 918828892453707908) (lf 103915996881045) (lf 14832853149) (lf 3293511)) (node (lf 10805780617) (lf 35738356244511) (lf 2056427) (lf 105562780467216)) (node (lf 95119098552453) (lf 15369543813) (lf 8389615707) (lf 105564391079976))) (node (node (node (lf 13221601413) (lf 16644866148) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 14027432137) (lf 3375385)) (node (lf 7674638247921714299016) (lf 4228358203) (lf 140202699612319) (lf 3539287)) (node (lf 10478164998020038606868) (lf 106115691372703) (lf 69826438291503) (lf 123155503644696)) (node (lf 56628540153895) (lf 1646665) (lf 1711436585126035516) (lf 109963242962996))) (node (node (node (lf 22541666164741) (lf 139654889193596) (lf 22541666164741) (lf 22541666164741)) (lf 106114751783057) (lf 1810581) (lf 3162411)) (node (lf 29138736029701) (lf 35738221977645) (lf 13134568224772871192612) (lf 3408231)) (node (lf 855771900802187406) (lf 175926223028284) (lf 17248919729) (lf 123155772080156)) (node (lf 3288670217) (lf 1925325) (lf 141304358756543) (lf 12214689846))) (node (node (lf 110512261111941) (lf 3557187603) (lf 14967087323) (lf 3506487)) (node (lf 12147990677) (lf 106115557138605) (lf 1071983720075411622) (lf 3391869)) (node (lf 123708011454621) (lf 581699) (lf 2056419) (lf 11274616867)) (node (lf 1532077) (lf 15906480325) (lf 17249050873) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 138551887888456) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 1712209) (lf 3449251)) (node (lf 96217938927759) (lf 846776247694688404) (lf 15101304989) (lf 3162443)) (node (lf 10404368998033204142098) (lf 35738356146207) (lf 68726792233005) (lf 138548129792016)) (node (lf 125905424130181) (lf 6912811079) (lf 17114833147) (lf 123156577386536))) (node (node (node (lf 122887) (lf 15772467302) (lf 122887) (lf 122887)) (lf 16040452239) (lf 15101206729) (lf 3522841)) (node (lf 172051) (lf 12685107355) (lf 1843297) (lf 3277149)) (node (lf 121506840682651) (lf 140200686117023) (lf 16040911023) (lf 15771828248)) (node (lf 100617059377319) (lf 5436416009) (lf 141304224522429) (lf 12080472116))) (node (node (lf 40133852274697) (lf 97318390276241) (lf 22951903302) (lf 3309867)) (node (lf 10268876947) (lf 68723839311917) (lf 129757741858980) (lf 3211631)) (node (lf 999903581552459918) (lf 106115691421873) (lf 1153052362329948336) (lf 138548935098396)) (node (lf 96768366002340) (lf 1794243) (lf 9445881521099197104318) (lf 139650191573046))) (node (node (lf 110512261243017) (lf 12550840499) (lf 9224371956933029675162) (lf 3277119)) (node (lf 253977) (lf 139101174472877) (lf 6913040457) (lf 3539325)) (node (lf 303139) (lf 1630403) (lf 1859763) (lf 548899)) (node (lf 1925307) (lf 8707854109071898083468) (lf 17249050817) (lf 15302418532)))) (node (node (node (node (lf 1409359877) (lf 15033262176) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 53331750395921) (lf 3244301)) (node (lf 113811198828687) (lf 1396149973036711974) (lf 14832738461) (lf 3293515)) (node (lf 102814874558611) (lf 69823216672815) (lf 15906676909) (lf 10200834072)) (node (lf 125906229436549) (lf 6912794631) (lf 17114816699) (lf 15771959336))) (node (node (node (lf 11208351879) (lf 2031723) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 1728595) (lf 3359007)) (node (lf 12013756563) (lf 12550824091) (lf 193520556802128) (lf 3408225)) (node (lf 8117414157133615939732) (lf 105015642808479) (lf 140203773452495) (lf 86871887822876)) (node (lf 127005875314855) (lf 13490495625) (lf 1139548160517701820) (lf 139650057355316))) (node (node (lf 92918464454791) (lf 11879686289) (lf 2040009) (lf 3375413)) (node (lf 86321931657349) (lf 68723570810909) (lf 1892455) (lf 3482023)) (node (lf 123705863954589) (lf 869299194305052832) (lf 1007667) (lf 100066161770526)) (node (lf 385069) (lf 7315529805) (lf 17249067261) (lf 125357211287616))) (node (node (lf 9887797121270329483268) (lf 837769598330101906) (lf 68725987057741) (lf 3440961)) (node (lf 450579) (lf 139100905971869) (lf 197918938923048) (lf 3441023)) (node (lf 1351717) (lf 11953832472922519257092) (lf 16712130791) (lf 15435874339)) (node (lf 4094042157) (lf 7449731143) (lf 17248821441) (lf 2031683)))) (node (node (node (node (lf 10000343173) (lf 139653010145376) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 114912858284177) (lf 3522833)) (node (lf 10035389073414974177288) (lf 135252682399922) (lf 123710025195679) (lf 3359063)) (node (lf 981886983818403986) (lf 106115691405495) (lf 139104127590573) (lf 105563317338136)) (node (lf 1026919682362613892) (lf 127007083520135) (lf 68726792364093) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 17046683755) (lf 1122313) (lf 1122313)) (lf 11215841098488869093392) (lf 1728659) (lf 3309863)) (node (lf 29138736029715) (lf 35738222026805) (lf 15504023779) (lf 3514795)) (node (lf 4228112399) (lf 9371810785588751483038) (lf 16040960209) (lf 100066027552796)) (node (lf 819750800968704134) (lf 12175328519692063703106) (lf 1720444884832075838) (lf 109963377180726))) (node (node (lf 84122371432581) (lf 7084346957107568115856) (lf 136354475868312) (lf 3522869)) (node (lf 10268876933) (lf 139101174472891) (lf 131407143297191) (lf 3449251)) (node (lf 123705863954577) (lf 1153027620231053472) (lf 2056439) (lf 126454441230366)) (node (lf 876591) (lf 14027432133) (lf 141304358969537) (lf 16644571200))) (node (node (lf 95118293049477) (lf 1387141674136125460) (lf 12839492372788972978204) (lf 3547567)) (node (lf 10256632915856673882118) (lf 9298023808194401632412) (lf 1007723) (lf 85771570872336)) (node (lf 55528894341157) (lf 15369576645) (lf 16577781943) (lf 16912449571)) (node (lf 12685025453) (lf 16040730831) (lf 3195139) (lf 17046683715))))) (node (node (node (node (node (lf 1204357) (lf 13422649416) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 14966972559) (lf 3326211)) (node (lf 9961448981879765196806) (lf 103366241173668) (lf 139103053766813) (lf 3375433)) (node (lf 87971199090824) (lf 69823350956091) (lf 1941613) (lf 109960827043856)) (node (lf 125905692598437) (lf 8412634141899923931268) (lf 8389615675) (lf 11274838056))) (node (node (node (lf 11074183301) (lf 138553766936676) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 114912724066449) (lf 3408153)) (node (lf 7674638256168252850316) (lf 4228341787) (lf 140202699514015) (lf 3359067)) (node (lf 10478164998020038606860) (lf 140200686117047) (lf 13503516619794991923246) (lf 125354526933016)) (node (lf 56628540203047) (lf 5436416071) (lf 141304224768221) (lf 123157382692916))) (node (node (lf 40133852209157) (lf 12953460911) (lf 1613973) (lf 3195179)) (node (lf 29139004465157) (lf 35738221977629) (lf 130307497681061) (lf 3342697)) (node (lf 999887088878043278) (lf 1441187619047702576) (lf 140753462198480) (lf 125354795368476)) (node (lf 10920688686960707141640) (lf 1695939) (lf 9445881521099734106334) (lf 15772074038))) (node (node (lf 92919001391241) (lf 3959873587) (lf 14832853147) (lf 3522871)) (node (lf 12147925125) (lf 106115557138589) (lf 1108012517094375590) (lf 3416479)) (node (lf 106113677861009) (lf 680003) (lf 2056403) (lf 12080021539)) (node (lf 1925293) (lf 13758931085) (lf 141304224751841) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 139651399532616) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 53331750412361) (lf 3514795)) (node (lf 113810124972175) (lf 103366241058964) (lf 139103322218701) (lf 3195211)) (node (lf 87421711769747) (lf 69823350956079) (lf 13429720636300764741676) (lf 139647641436176)) (node (lf 99517413499013) (lf 4899528711) (lf 16980599003) (lf 125355600674856))) (node (node (node (lf 319495) (lf 16644882534) (lf 319495) (lf 319495)) (lf 8781505959783715618958) (lf 14027399313) (lf 3293467)) (node (lf 221203) (lf 16845873339) (lf 193520556802128) (lf 3342685)) (node (lf 103914386186381) (lf 105015911309471) (lf 17114718415) (lf 16644243480)) (node (lf 96218610196615) (lf 12101424440460528091144) (lf 1153060609606910172) (lf 15772057652))) (node (node (lf 40134926016521) (lf 11879686313) (lf 1843401) (lf 3326251)) (node (lf 99516339626131) (lf 68723839311901) (lf 125909249589412) (lf 3285391)) (node (lf 88521357631641) (lf 141300197744801) (lf 140753461969072) (lf 139648446742556)) (node (lf 92919873962120) (lf 1053962173398220994) (lf 9445881518900173848766) (lf 13087801408))) (node (node (lf 7379454317793297612932) (lf 12148170899) (lf 1810525) (lf 3350935)) (node (lf 204807) (lf 139101174472861) (lf 6913040425) (lf 3359103)) (node (lf 319523) (lf 1728707) (lf 1728691) (lf 13422362659)) (node (lf 128655344124076) (lf 1695823) (lf 141304224555201) (lf 15435874371)))) (node (node (node (node (lf 2483101701) (lf 15772418144) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 53331750363153) (lf 3211535)) (node (lf 927837190414786694) (lf 105015642841255) (lf 16980353181) (lf 3342667)) (node (lf 102815008776339) (lf 69823216672799) (lf 16980484301) (lf 92369177608216)) (node (lf 810742502202318980) (lf 98531217785703672605851654) (lf 16846119099) (lf 16644374568))) (node (node (node (lf 13355835527) (lf 2031851) (lf 13355835527) (lf 13355835527)) (lf 35737416605737) (lf 745555) (lf 3178789)) (node (lf 945853788618653843) (lf 16845856923) (lf 17248821471) (lf 3440993)) (node (lf 8117414155484147122316) (lf 140200551833775) (lf 140203773452463) (lf 10469269532)) (node (lf 127004935774343) (lf 936859236700815496) (lf 1153060608667254972) (lf 105565330604086))) (node (node (lf 110510650499207) (lf 12953460905) (lf 1646745) (lf 3391797)) (node (lf 99516339658901) (lf 68723570745373) (lf 7449927751) (lf 3359091)) (node (lf 88521357598865) (lf 1153027620231151792) (lf 811091) (lf 105563719991326)) (node (lf 368675) (lf 6241755205) (lf 141304359002337) (lf 126456722931776))) (node (node (lf 86321394720901) (lf 1482805) (lf 53332555702301) (lf 3473729)) (node (lf 253959) (lf 139100905906333) (lf 893035) (lf 3506559)) (node (lf 29140078370853) (lf 11953940561512599404548) (lf 16712130743) (lf 876579)) (node (lf 7315267629) (lf 12322920481182758518798) (lf 9482770506747171569856) (lf 2031811)))) (node (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 15101206735) (lf 3178773)) (node (lf 10035389090457605734408) (lf 135252212596902) (lf 140202833862863) (lf 3408215)) (node (lf 981886983952621714) (lf 106115691405471) (lf 9298226494919463764140) (lf 10201096216)) (node (lf 1368103) (lf 127007486173319) (lf 1711436586065690716) (lf 105565196386356))) (node (node (node (lf 40133852209159) (lf 17047576702) (lf 40133852209159) (lf 40133852209159)) (lf 106114751783081) (lf 1810643) (lf 3326247)) (node (lf 29139004465171) (lf 35738222026781) (lf 1053968771944571074) (lf 3539297)) (node (lf 1288063580369010702) (lf 9371806279240076607646) (lf 17248936145) (lf 105563585773596)) (node (lf 1035923583082487942) (lf 1695949) (lf 210015244730430) (lf 123157516910646))) (node (node (lf 92918464454789) (lf 1466419) (lf 1794139) (lf 3359031)) (node (lf 12147957909) (lf 103916399665309) (lf 135805189808295) (lf 3187075)) (node (lf 123708011454623) (lf 1153027620096835744) (lf 2023651) (lf 16644292638)) (node (lf 876603) (lf 14832771277) (lf 17249067233) (lf 138551351017536))) (node (node (lf 112710479093893) (lf 1387137825643986964) (lf 15101305051) (lf 3178821)) (node (lf 1253401) (lf 9298023808193998979228) (lf 1941739) (lf 86871082516496)) (node (lf 55528894275589) (lf 13490495621) (lf 17181909238) (lf 17046683683)) (node (lf 11879686285) (lf 14966972615) (lf 3219847) (lf 17047249022))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1132423c38d0899 0x3ec00148498722 0x125c3a5484b81ea 0x213615d82c70b6a) (w 0xa6614c85630541 0xa8631486dd0d6d 0x9ac14e484f8962 0x3840c4828e90a3)) (q (w 0x214e2c185be81c3 0xcac0f74855862e 0x154c2df43218642 0x1b0e37386c290af) (w 0x1a721f3c3e70105 0x1bc432f48598de2 0x216e37386e48cbf 0x12c42cf885d8d6a))) (q (q (w 0x1426284847510bf 0x78418a81a10529 0x180c31b86490302 0xc2fc86010bf6) (w 0x158c2b684e28c6f 0x218e2c685ae90c3 0x1b8c432c6f10ddd 0x160c2d185bf10cf)) (q (w 0x21ae061827c90d3 0x472436c559058e 0x16ba437c27304e2 0xca40f748718aba) (w 0x11543d2431f863e 0x21d622a87d090e7 0x115c40548778fba 0x1154391487988b2)))) (q (q (q (w 0x18ca43dc8790e5e 0x21f635a86338dce 0x20643af815f0fb9 0x2206373867290ff) (w 0x220e2ee85d30fbd 0x220c42285e90fc1 0x2216370868e9107 0x1aca443c58d0b65)) (q (w 0x222e37788898de2 0x1b5c2ad488d8966 0xcec0f746d78c26 0x196636e8658911f) (w 0x210442185d90fb9 0x197c32a48839106 0x224e19c82989123 0x22562bd83390539))) (q (q (w 0x225e1be85110995 0x1a7244cc4570fa1 0x1aea444c44d1112 0x227633c889b8d7a) (w 0x22861a3889f8966 0x9fa451c8810cad 0x1ad2452c60b0cae 0x16342d848a78dce)) (q (w 0x62c41181ee9153 0xc2c2df48ab8306 0x22be3788670915b 0x19c2310c62101f9) (w 0x53c0a248b18cbe 0x22d60c181ee9167 0xa2245bc0df0e75 0x92c0f748b98ac6))))) (q (q (q (q (w 0x22ee12b835e8497 0x1e0213cc26104f1 0x14442db48bd81be 0x19343588694917f) (w 0x7ba460c1e1077a 0x231628088c38a62 0x231e069826f0511 0xd5a464c0d30021)) (q (w 0xcb41ae48cb84ae 0x182432748cd82b2 0x15ec14e464f83c2 0x234642b844c919f) (w 0x22da311c6db0c45 0x7ec0f748b781b2 0x2356373865691a7 0xa623fbc7f70021))) (q (q (w 0xcc40f748d7835a 0x22be45786ee8663 0x228c1a548d98692 0x23762c485be91b7) (w 0xa7a46fc5110a8d 0x11b2470c5610ade 0x19340f048e38b1e 0x239612b835c8c9b)) (q (w 0x239e28c824f0aa1 0xd7a474c25703a1 0xd12475c16305de 0x196437448b19162) (w 0xb542d1827d0cb3 0x2322374c0c308f2 0x11e42d148c981ce 0x23be28f854a91db)))) (q (q (q (w 0xd52478c6710689 0xa52479c223043a 0x1b92458c30b1162 0x23d61a288819102) (w 0xffc47bc4690951 0x133a47cc14b028a 0x221436648fb86fa 0xc3c442c527077a)) (q (w 0x1bd435188d091fb 0x198c332860d0c1e 0x1a82307c30b052a 0x234637a86658dba) (w 0x156445688ff889a 0xd22307c60f0aaa 0x1b7434549018622 0x24162c685c69207))) (q (q (w 0x198e37a86dd0cc5 0x1802483c5bf052a 0x242600186490db6 0x7ba485c5990ae1) (w 0x183c38d490d85e6 0x2432488c1b5121f 0x11c425842e185c2 0x1b342ff868f077a)) (q (w 0x214c2dd830f0a4e 0x1c7c39586b70dea 0xc3c293490d8b06 0x244e2c188530b76) (w 0x52c0a6815110dd 0xcbc4854915853a 0x3dc3898915052e 0x1cb442580030e36)))))) (q (q (q (q (q (w 0x1682425c71f0e2a 0x1b8c2cf490b8a0e 0x1bbc1eb83d90c26 0x1b343488913077a) (w 0x17f430085ff0c06 0x10d421b80b11096 0x160c2dc871f0e56 0xf5c25743d98e62)) (q (w 0x184c30686b3121a 0x71a1ebc69d0d42 0x12cc35b860d0c82 0x4ac05b46418476) (w 0x294069826f010a 0x4403781970152 0x190437d83d90026 0x14542a28175086a))) (q (q (w 0xf5c26584cf089a 0xe241b683730756 0x1c9c3988039033e 0x1be391871709e6) (w 0x2434052c475095d 0x2234489412b8d6e 0xc2fe85ff0d9a 0xeac058844c8757)) (q (w 0x1a841d780410092 0x1bc095860d0d16 0x1c7c39587150712 0x10638b87310e46) (w 0x15c414e82b30b31 0x4c008890f04e6 0x1a4430186011096 0x10d421b8439077a)))) (q (q (q (w 0x1bec30686a1089a 0x1042098417121a 0x1cac396819f0712 0xf241df87230e3e) (w 0xffc1fc840307de 0x16e401c836d0742 0x179438e89110e62 0x15fc0cf84d50be6)) (q (w 0x15d41c484db08aa 0x1be42e85a28083 0x22d414540b1896a 0xeae130827a8257) (w 0x1cca1ebc26b0515 0x15d42bf80410bb6 0xf6613681ee8083 0x7ba2a2c2610529))) (q (q (w 0x16fa171c2e305ee 0x182430345ff9116 0x182613780b68c0f 0xa24197820303dd) (w 0x190613588510516 0x12ba350c2710ae1 0x212e42a86f71136 0x1a8a42ac193099d)) (q (w 0x9c40f746a38d7a 0x22d6185854490bb 0x195a486c5830b45 0x5d413f48a7914e) (w 0x244644e8344921f 0x222425849178962 0x23d647a85a29233 0x9f4451c8a30689))))) (q (q (q (q (w 0xfe428d83ce9237 0x24761b6854f0a92 0xe82037c06f0961 0x16540f7491f88aa) (w 0xd2c44085a09243 0xb2445849238592 0x11543de492584c2 0x24a61fc854e924f)) (q (w 0x189a3a9c0ed0ea5 0x24ae08185a510b6 0x18b2496c1510291 0xbac18f462d8c22) (w 0x24be0a9835f06ba 0xa498c5750afd 0x180e30189338c02 0x24d6111821d06ad))) (q (q (w 0x40a49bc4330a8d 0xf8428f4939909e 0x52249dc5490a9e 0x193c369493d8222) (w 0x2506283854a927f 0x10342a54943881a 0x6e442e829c928b 0x25261358286928f)) (q (w 0x251c13882b30ae1 0x190a4a5c1b903de 0x184433346438c22 0x253613780108ccf) (w 0x7ba070c28901c2 0x184432e494f8362 0x242648481e08c23 0xef2324c64903c1)))) (q (q (q (w 0xb640f749518d22 0xbc416f81ee92a7 0x2532070c0e105e3 0x253614782890312) (w 0x4aa4aac8810b49 0x4ae2828569055e 0x255e2ed85e51089 0x1294236c11308d9)) (q (w 0x1b9c31349598b26 0x80c144495b8cae 0x2d605a827492bb 0x1c0213ac0770271) (w 0x12d24afc051009a 0x147426649618542 0x25962aa85be92c7 0x17e62fd85f90005))) (q (q (w 0x17422fdc5051241 0x6f2490c593094a 0x1b7431440e181c2 0xae24b4c67512cf) (w 0x16342e4496b84e2 0x25be076876292db 0x1d524b8c5550b75 0xdb448f497381da)) (q (w 0x149c183893e92eb 0x24fe2dd85bf0436 0x1eda4bbc0470205 0x1794498497981e2) (w 0x1124010801092f7 0xa2c0e9856f04de 0x23244a6818303fa 0x62421e801092fb))))))) (q (q (q (q (q (q (w 0xf64464828b0ae2 0xf2c070849912fa 0x11541d083bf0792 0x6d40d8894d0256) (w 0xe446484db0aea 0x3c43c140e186da 0xf661c284ce8257 0xa2c137801111de)) (q (w 0xe841fc83bf1192 0x654477494d86da 0x15c421e88ef8022 0xdb41d083f9077e) (w 0x87422a894d0506 0x136c4bd81e303d6 0x25362ba803909ba 0x15fc4a685db0b31))) (q (q (w 0xf240f4897b0aea 0x7ac22a836d0742 0x9bc477494d8072 0x232426e8289051e) (w 0x253410e81e312f6 0xdb41d083f9077e 0x87601c81eb08aa 0xf2c0f782ab10a1)) (q (w 0xa2410184550742 0x8740de826b07ae 0x15d41b688c901c2 0x3864bd8039095a) (w 0x40a10ec3390ba1 0x8c44a148c9818a 0x1b8c1a584b30b42 0x1f2a477c6710d66)))) (q (q (q (w 0xe44ba494381e2 0x25f60878134929b 0x15c24bfc0f10081 0x5340888599016a) (w 0x25341e4840307fe 0x156418086e90e7a 0x11344298755086a 0x184c34e86ef01da)) (q (w 0x17cc4bc82c911de 0x250c2c1897f0f8e 0x13742ba83890b72 0x3844bd804109b6) (w 0x9f42aa85a2816b 0x25fe30586570dca 0x3c405a85db0f99 0x18cc31340b58082))) (q (q (w 0x3b43ac4125824a 0x1ba42ac89188c67 0x132a374c58308f2 0x1f541b9894b0a2a) (w 0x113427983af086a 0x184c306869d0d16 0x15d425986b30d6e 0x18360da87850fb6)) (q (w 0x4403e8255014d 0x51c197810f03de 0x105c3828151122a 0xffc07687570c1a) (w 0x1441e4840307f2 0xdb422a88770742 0x136c01c85750712 0x1e143ed81b90082))))) (q (q (q (q (w 0x12ca03ec0b5036a 0x1f439f41479112 0x1f8402083890dd2 0x1f7a03ec5db0be6) (w 0x25ec03e860d8be6 0x13cc1c2882680fb 0x4409681290892 0x5342b7827310de)) (q (w 0x12b41b6829d11f2 0x13cc42a8826825b 0x15c421e84410022 0xa5c197859903de) (w 0x20ec01c836d025a 0x20342ed80ed0ec2 0xf24201839907fe 0x1040dc84db0aea))) (q (q (w 0x25ec05a81b50f32 0x195c436844c825b 0x189c309860b0d3a 0x7141a542978c4a) (w 0xdb4096891e838b 0x170c2cc412d8072 0x14144a5829d03ca 0x136c2ba85690ace)) (q (w 0x25ec05a894d0792 0x184e02887388b87 0x5ec345c4cf1051 0x160c13d879b02ea) (w 0x152c28385a10aaa 0x19c4371834b0462 0x1c3a374c2c90caa 0xc0411d814b02a2)))) (q (q (q (w 0x1a2a42ac3450696 0x195c13d84f302ea 0x155442a86730c16 0x20a43a784cb1216) (w 0x18a408184f30186 0x19d437386dd0dca 0x182e02882c90ce6 0x1d3c06184791255)) (q (w 0x8c42a5850710aa 0x25bc028860b0696 0x182e164879b101e 0x18a613e80b90891) (w 0x12c42ac843508de 0x1b9437386b5089a 0x1684376867d0cba 0xd2c118854b0a0e))) (q (q (w 0x1ba4378869d0592 0x100c1cc860b0b06 0x137402083ff07f2 0x1976096838909b6) (w 0x11342ac84350c51 0x195c37285a308de 0x160c32e86730dce 0x1ba4378869d0c16)) (q (w 0xffc26e84db0712 0x1041cc840307f2 0x182e2ed812d0592 0x20a2314c6b50961) (w 0x1e6c407865d89e6 0x5d42ed84cd0d17 0x15542c1850704f6 0x195c37285a30b4a)))))) (q (q (q (q (q (w 0xe6426d86290dce 0x15c2314c12d0592 0x24ca32bc43d04e6 0x1a4436d80eb01de) (w 0x1fac410869d877a 0x244a36ec4f30ee6 0x1b8437886cd0dde 0xef42c1868f11de)) (q (w 0x1f8c403880f0dcb 0x1ba61cc83ef09aa 0x1e1c3c986e50f35 0xe1400986e90dba) (w 0x170c2ed86570022 0x182c314847508e2 0x135405a812d0592 0x136c01c836d0aea))) (q (q (w 0x4b602083ef09ba 0x136e23884371231 0x1af416686f7127d 0x160c25886bb00de) (w 0x182e08780b68b87 0x18a621e827301a2 0x180400180130022 0x1cec1de86910db6)) (q (w 0x136c2e1847908ea 0x183c3ce80eb01de 0x1eb43a985db0f6a 0x4b43d987670f42) (w 0xdb41c484d5033e 0x3844bd80410072 0x17cc3cf404187de 0x106070804100fa)))) (q (q (q (w 0x1ed203ec3330ba1 0x17cc3cf860f0bb6 0x1040da80b50f3a 0x1060708389033e) (w 0x2d606182970205 0x25d42ba80410afd 0x153a020c4590072 0x44c09a40e18bca)) (q (w 0x170e451827a825b 0x15c2300c2d500dd 0xbe215ac2b7056a 0x165403e4691855a) (w 0x1aee112809680fb 0x113236ec23b0695 0xb944a946e58aa6 0x1bbe10182fc8dd3))) (q (q (w 0xbee17d81e505fd 0x207217fc4511035 0x24c42ed804108a2 0x215618885be9037) (w 0x21be2a783e10a91 0x16c42b481fb050d 0x23405448898402 0x15d42f8857e9147)) (q (w 0xd7c0fd828e91df 0x14402587069227 0xb6c17581ee8e0f 0x245625185ca85b7) (w 0x794136819b050d 0x24ae01c829e923f 0x24ce29185251181 0x238414e8223037d))))) (q (q (q (q (w 0x91c1ae48e18ade 0xd7c129831e9297 0xaac377494d86b2 0xc7a377c28b0512) (w 0x9461ac835f04a2 0x7ba4a9c08d045d 0xd7c18e832304a6 0x6e414d498186b2)) (q (w 0xae608882b89307 0x16c24c2c1110269 0x87c46949878a22 0xa24147826d11a7) (w 0x15b4143498986be 0x26362b6828a9317 0x153a110c2210b91 0x181c001442d885a))) (q (q (w 0x263e0dd829e8c0f 0x2a24c8c08d0295 0xaac19e49938116 0xcc619b8330867b) (w 0xa6a4cac1950515 0x88c14f4997844e 0x17024ccc26b10a2 0x15f44c1499b915e)) (q (w 0x21444cc833c933b 0x25764ae828a867b 0x214233dc67d0cf5 0x190419e499f8662) (w 0xcf613582891332 0x2142320c57b133d 0x102a4cfc3270af6 0x17ec2e4440b811e)))) (q (q (q (w 0x57c18f835c9343 0x144c1bd84ca9347 0xbb416e81ee934b 0x26a625e84e0934f) (w 0x17ea4d5c58310a9 0x26b62e785cb0a62 0x26be40682cf0e85 0x23664d5831111b1)) (q (w 0x14a403e888f1359 0x94c1af488f8af2 0x159426849b185ca 0x13fc2d844d18b5e) (w 0xd6414489890ad2 0x15742e7498985d2 0x3e43e145cd8b9a 0x8140cd45cf8eba))) (q (q (w 0x941f349b38046 0xd601a86ba804b 0x14e21f3c5050b31 0xdb41d145398a02) (w 0x12fe1b884be8747 0xe1a1d0c36d0741 0x13fc28f438786d6 0x16662bb88508a3f)) (q (w 0x143a35dc5770afd 0x5bc0d5450f89ee 0x6a60b781a88357 0xdda134c17104d1) (w 0xd941cb437786c6 0xdd61b18374872f 0x12ea293c4f90a4d 0x5b40c044bb89f6)))))))) (q (q (q (q (q (q (q (w 0x222617988888303 0x24724a3c57d128d 0x56c128491d83ce 0x23862b088e084a3) (w 0x24ca300c4790c01 0x5b431b493389f2 0x181630280028c6f 0x782001c5fd0005)) (q (w 0x191c0f045fd8c8a 0x78632581e08c8b 0xaa2134c65304d1 0x1a341de42a98cd2) (w 0x192e34783bc8c8f 0xef2329c6930779 0x1a5c1de46698d2a 0xfde34c83f6877b))) (q (q (w 0x118a346c6a708c5 0x1b0425d44638d52 0x156e36c855a8977 0x1a3231ac6f10c69) (w 0x1b9c154468d8de2 0x156e373855a8553 0xfda30dc6d50c35 0x1af431543f78daa)) (q (w 0x118e35e84628c57 0x17f230ec67d0c39 0x1b7c32345fd8dbe 0xe37080028c8f) (w 0x192a322c6e10c89 0x1b6c341464b8dc2 0x78636781e08cfb 0x18ba329c6cf0ca5)))) (q (q (q (w 0x1ac4342462f8d62 0x181635886048d07 0x18c2334c6b10cd1 0x19bc31f46318cde) (w 0x194633786508c7f 0x421e3c3c70021 0xdac008436f86de 0x19be3f9801086d7)) (q (w 0x421b0c3610021 0xdc4008436d86da 0xf061e0801086e3 0x421e6c3cd0021) (w 0x1fb400846858f12 0x1a4e3f280108d1f 0x4234ac7cf0021 0x1ffc00846978ff6))) (q (q (w 0x1a9e3dd80108d33 0x42354c7f10021 0x1fa400846b18e42 0x1b063d180108d7b) (w 0xf3a008c7410021 0x241e7400f801e 0x3600683ce8013 0xa621e7c1730975)) (q (w 0x98c48444bb928e 0x9f40bc826584ca 0x7c0cd46cf8502 0x1fda36ac28b12ba) (w 0x20dc004800d001e 0x6d42be84e68db3 0x1b7e10585b28db7 0x16544ae82fd0511))))) (q (q (q (q (w 0xcc446746e18ad2 0x1bc60da84e28dcf 0xd72390c4970b6d 0x236c13d47418656) (w 0x1e8e191835c8f13 0x1eee10f82290141 0x9b43e7c027050d 0x222410f81ef123e)) (q (w 0x1f964c4835f06b2 0x1f923f4c58d0b95 0x81c0cd47e585d2 0x15a41438289004e) (w 0x432143c5b70b66 0x30408140af815e 0xae613682b8821b 0x16ca3f6c88b0961))) (q (q (w 0x11cc25847f18b22 0x1c140a8873e8fe7 0xfa424186d88ff7 0x1ffe2c688a90b66) (w 0x1a5205dc0bb0c09 0x2226004800d001e 0x20fc004800d0d31 0x1dc03080aa919f)) (q (w 0x242602b899291b7 0x1fda48fc5870b45 0x17024a3c8db1212 0x1a6a10bc215042e) (w 0x1a0220cc4190c8e 0xd8c00d83750c0e 0xdd6135828886c7 0x1fa234dc33512a5)))) (q (q (q (w 0x89c17049538672 0x19441de49938a02 0x247e160891e8ca3 0x25424dac2e906e9) (w 0xba44a449b7881e 0x26ee28c831e9373 0x26f627e84f90b75 0x26fe183858b0b7d)) (q (w 0x12cc4e0c3f30b75 0x271618383449387 0x40a4e3c02906d5 0xc141a249c980a2) (w 0x39c34b49cb8582 0x47e0a9811e939b 0x22224e7c3010b7d 0x162c2de48898fb6))) (q (q (w 0x274e28c88a893a3 0x108c05349d585e6 0x175444340a7811e 0x19a4365850e910f) (w 0x275e36985268d97 0x26ee1ad89bb0aa1 0x27124ecc52909c5 0x8dc32649c58582)) (q (w 0x6e427149db8466 0x17544ea49dd8a5a 0x2786191835693bf 0x278e33888650b7d) (w 0xc6a4a3c151128d 0x15942e8431b8cda 0x279633d83448cdb 0xafc4f1c9e30689)))))) (q (q (q (q (q (w 0x26fe4df88c093cf 0x20944f4c4f31015 0x27b64b4810293d7 0xd224f7c8650b81) (w 0x16442da499b9336 0x178419089ac93e3 0x91c19089a093e7 0xdd24d0c5e104a6)) (q (w 0x1b624fac2e701ca 0x13bc41749f78926 0x27ee2c786d893f3 0x96c217815b1375) (w 0x109436c49bb8bda 0x54405149fd8836 0xf2404784230932 0x1fb63f688528793))) (q (q (w 0x1f024ffc52d09d1 0x160c0374a0189e6 0x2816279880e9407 0x281e2e3856509c1) (w 0x23d623c82cf11e9 0x28263ea84f30fa1 0x233e41f800f119d 0x12c24f7c9ef0d65)) (q (w 0x10042e84a0b913a 0x283e23c84b0941b 0x2846129824703dd 0x12ca4eac9d50641) (w 0x42150c1030542 0x167a509c0e501ce 0x25541a54a158b02 0x2206440834a92ab)))) (q (q (q (w 0x6f2509c0d31425 0x285e27384e1044e 0x28663ea84ef0fad 0xa2225fc503097d) (w 0x226c25847cf8f9e 0x12c444585ba9437 0x287e2c185ba943b 0x218a510c07b0271)) (q (w 0x1722511c5170926 0x260a512c5310676 0xbc41444983866a 0x194411e4a2781ca) (w 0xc240d38294847b 0xa5611c834a834f 0x1384328c81b09c5 0x168240dc5730b72))) (q (q (w 0x105c2594a298592 0x28b61ff83a29457 0x178c19082e51225 0x26262f789889227) (w 0x16ba517c57b12d9 0x14442d74a318bd6 0x269c50887a29467 0x263a4c0c98105ba)) (q (w 0x14a44d0498f8afa 0x144c2a849a18af2 0x28de2c18600946b 0x21a623c82d510d1) (w 0x6fa51cc55300dd 0x89e01c822709ba 0x5124c0c5ed1301 0xc841ac4a3b811a))))) (q (q (q (q (w 0x17844664a3d9362 0x290621d8448947f 0x1332521c8610535 0x138a522c5150322) (w 0x1332020c4e10082 0x176c2bf4a47897a 0x35402e81069493 0x293625e84ca9497)) (q (w 0x1a124cbc22b132d 0x15fa527c0e701a6 0x17fc2584a518bca 0x16c423785810bff) (w 0x15d425e804094a7 0x806100835694ab 0x21c6288887114a1 0x173252bc4bd0ae1))) (q (q (w 0x8b40a54a598a62 0x297642c844c94b7 0x17ac52fc4310971 0x298e1cc84e094c3) (w 0x171a532c5790a6a 0xd12533c5790a52 0x127c2e64a698592 0x81c0cb449f8a5e)) (q (w 0xd9c1b2844c94d7 0x16ca537c85914db 0x62c14742ef85de 0x29ce1c2844894e3) (w 0x29d629784a70b99 0x16c253bc4970b69 0x12f447d4a7985da 0x29f622c87f494f7)))) (q (q (q (w 0x17762b985dd0afd 0x172a53fc23b0691 0x22b2158c2b70562 0x144426642b78b06) (w 0x2a06130827c915b 0xd52541c05903a1 0x12f42674a85863e 0xfec1fe85cc950f)) (q (w 0x2a2e164827a9513 0x183a546c88d0b81 0x3c43dc460f834a 0x2aa3dcc4590e3e) (w 0x2952547c42b00f6 0x106c2a74a918a52 0x2a5629985489527 0xa8a3dcc7b90fe9))) (q (q (w 0x9cc14f4a978602 0x133c53584ca9533 0x22fa54dc56b14d7 0x17542d74a9d8bd6) (w 0xa7a54fc58d0a22 0x8044544aa1836a 0x62c065828a8403 0x2a8e10281969153)) (q (w 0x872552c5150999 0xce4151421d8af6 0x12f444b4aa78af6 0x2aa622384ce912f) (w 0x92a15cc3330571 0x90c0e8424b847e 0x15f414d4aab8362 0x2abe2bc84e0955b))))))) (q (q (q (q (q (q (w 0x2ac618983151181 0x80c559c029032d 0x15942668ab58996 0x179428888bf0b5e) (w 0x102e20e840a956f 0x27c60f782e313e1 0x24006800f0d61 0x34c3044ab98e5a)) (q (w 0xcc45174609887a 0x82c15581ee945f 0x9f255dc5b30b5e 0xb54476426584ca) (w 0x3ec30248ed8b06 0xfc41cb4abd8c9a 0x5b40b88a8a957f 0x11e4167806e82db))) (q (q (w 0x2b0e2bb8a509583 0xd141678a270e6d 0xc0442986f90cf6 0x2b0c3be85991332) (w 0x1dfc2bb826b0ef2 0x1cde2bb857f0bb6 0x1aec39b85f30ed5 0x1de622c87148e6f)) (q (w 0xa62562c32311ad 0x2b260d68ac7866a 0x40a39bc7370ef5 0x14445234acb8096) (w 0x14a42bc896c959b 0x11640788714959f 0x1dec39b8ad18ed2 0x27fe0d889fe8e6f)))) (q (q (q (w 0x2b4e2f085291275 0x252a542c1591509 0x28f44d886e90642 0x2b5622c877a947b) (w 0x15dc56bc5f30afd 0x1cdc0b6876695b3 0x2b6c56c876a95b7 0xdf42244adb91aa)) (q (w 0x2b6e56d877a95bb 0x1c5456d80f10ed1 0x14bc549471595aa 0x1dcc54887749527) (w 0x1dc43b784f309e2 0xeba548c45108aa 0x191c1b9838b1382 0x143c3ba86c9149a))) (q (q (w 0x14427984f10ee6 0x1db40eb84550ede 0x11841ed85070eee 0x160c48686d70b42) (w 0x5cc0b88a910efe 0x195416486f30d12 0x1dec0b686110dda 0x5b639b87670e2a)) (q (w 0x14840da83011485 0x5b43b54171868a 0x1dd42ba857f0be6 0x1dec22a876f09e2) (w 0x287c0b8876882db 0x1dac3bf82c901e2 0x1cdc3b385f30bb6 0x1d9438a86f30ce6))))) (q (q (q (q (w 0x1dec2ba857f02da 0xd2c23a823c82e3 0xb242588a2b086e 0x1dc43b58523089a) (w 0x292422885f30efe 0x1db40ed81d70afe 0xe3439b87670eee 0x5c43ba838d09b2)) (q (w 0x1da42bb84550ede 0x5cc0b7816d01e2 0x1b1435a869f0ce6 0x1dec3bc877b0e2a) (w 0x5be294881a82db 0x5c62bf857715a1 0x2adc28884431499 0x75e2b3844882e7))) (q (q (w 0x5c20edc3890899 0x5b60b6877d0bca 0x2da0b8c8a50cc1 0xc441a2423d822e) (w 0x13661e9847c88c3 0x1b920b6c16d0ef5 0x14e2330c9c307e2 0xff62a4855107fa)) (q (w 0x1a2628b84290aa1 0x1c7a362c5211289 0xda41e746e594fa 0x1c562ea8ace879f) (w 0x10238fc5791491 0x15f44c140418aea 0x1d962f288708e6f 0x28f2370c58d0dc1)))) (q (q (q (w 0x17844ea47678bc2 0xf261df83c88ed3 0x1396272855f09d1 0x22a2274c5731491) (w 0x1ac385476b84de 0x16c3fb406b8f2e 0x60c4dc476d8f2e 0x5b406080ba8edf)) (q (w 0x3062ef8a5e8177 0x1c742f286bb12f1 0x15ec4a9477188b2 0x1b5402c836e8ee7) (w 0x15c236ac56f003e 0xbcc2db47758af6 0x2b41b147778a32 0x7421b1c16d0206))) (q (q (w 0x280a3bcc059035e 0xd440e9477b88f2 0x624147806306a3 0xd4c0e9477d81be) (w 0x74a1a9c18911ca 0x6241478353069a 0xd3606f80630efa 0xdac1a9c4990891)) (q (w 0x11223bec3c1079a 0xd44083477f870e 0x15bc1a8c77d00b2 0x37c3b5818b0516) (w 0x1dae17382e9069a 0xa2c2b7826f06a1 0xb9c174834d01be 0x206e22c883686a3)))))) (q (q (q (q (q (w 0xdba425c4171095 0x1de43be48718ef2 0xb9c17488710ef3 0xd3440d824b0dd2) (w 0x1dfa438c0df05b2 0x182408d83c308ce 0x564438811b887a 0x115c1a680df020e)) (q (w 0x1dfe3b582e705b2 0x1b5606f86d50ef9 0x296a1a9c38706a5 0x1df62f0854b0952) (w 0xefc1ae83e907be 0xf941ee877c87d3 0xd4c1df83e90892 0x46c08c831f06ba))) (q (q (w 0x16436a843d0c12 0x1ba4125877f020a 0xb9c3b583511036 0x37c17282e905b2) (w 0x74208dc457069a 0x212c421435180ce 0x21e43e4870b1082 0xe1c224846f0ebe)) (q (w 0xa242b78a7108ae 0x17b422c80df06ea 0x2a0c1e043538bc2 0x9bc479835106a6) (w 0xd4612b80df0512 0x17b41a881630ef1 0x7bc137856f069a 0x206c542828904da)))) (q (q (q (w 0x37c147818304ae 0x4140e8434d8236 0x7bc1a688bb126a 0x9b40c182571036) (w 0x37c08d8289051e 0x2062082c4591032 0x174c482411b88b2 0x10a424884b8869b)) (q (w 0xd4e192829886a3 0x1dca1f2c5890b75 0x15ac22443e98bae 0x12cc1e984b08923) (w 0x174e0b6893e87a7 0x1b3a2ebc16d1265 0x5b42fc46cf82da 0xe0b680028bf3))) (q (q (w 0x180a303c16d0c0d 0x5b4302460382da 0x19360b6864c8c0b 0x1922327c16d0c9d) (w 0x5b42fe464982da 0x19160b686448bfb 0x26fa0f0c16d03c1 0x5b446046d582da)) (q (w 0x1de60b689da8ed7 0x2ac234ec16d0d39 0x5b4132477d82da 0x5b60b68abc84cb) (w 0x7423bfc40f0ed5 0x15d43e1481b8366 0xc444b2891a9097 0x181431e81a890e3))))) (q (q (q (q (w 0x194e32986ac8c7b 0x2fc09f802d0c0d 0x1aac26c80c70246 0xf4c1f983bd0c8e) (w 0x18d427c84b10966 0xb633c889b0ce2 0x48e20c82390ed5 0x4fe38d8ac30e61)) (q (w 0xd143388a6f0059 0x170442988dd10e2 0x218414f402d8622 0x18d625e86f089b3) (w 0xc4401689e50df1 0x6043028638805b 0xd362b9834c8303 0x18e62b985751065))) (q (q (w 0x1de2323c6070779 0x1aae1a2834b0606 0x1392356c0f90e25 0x640c046f1929e) (w 0x18820c0c27b04fa 0x6b442e46218006 0x15dc14c829d10bb 0xa6442e86e690e3)) (q (w 0x229619885d090bb 0x1122454c57d1541 0x15f431a48c181ce 0x239601983a08c6b) (w 0x24ce271803909c1 0x14044994935938e 0x19f41cb49338a06 0x6942a2439792a2)))) (q (q (q (w 0x140412d89368cfb 0x114427f83cb078a 0x17cc26585470766 0x20dc28184ff0a02) (w 0x13bc3ca43b39046 0xe821d9c2570766 0xf2c28084e11266 0xecc41685750a06)) (q (w 0x10422d8816878b 0x20b42818501078a 0x15e42e443b38766 0xece1d98836878b) (w 0x6d422dc0f10f8d 0x24ce280850309c6 0x24de2668ab30995 0x205c2f884310a8d))) (q (q (w 0x140c27f85010082 0x7ac0f3825d106e 0x22ac26641e78766 0x13fc0f681eb1046) (w 0x15d441b41eb8a06 0xe412ec4e303db 0xf2c1d085030a02 0x14040f684e08797)) (q (w 0x115c39641ed8a06 0x7b41e584df1266 0x140c280825d03ce 0x7b621b844c83cf) (w 0x193a12ec4e9106d 0x211a1e5c2bd058a 0x137e42c886510ae 0xa6418083490ce2))))))))) (q (q (q (q (q (q (q (q (w 0x1cb440480f10f8e 0x1f6c118845908aa 0x20dc0f3882d0766 0x202212ec25d107e) (w 0x13c441643b389e2 0x20fe0bc827a8f8f 0x22ae2bd83391229 0x140c27f81c90999)) (q (w 0x13b440441c984ba 0x208c0f3882d08aa 0xeca0e4c8370392 0x20dc0f3882d08aa) (w 0x13320e4c1c90f2a 0x15220f3c50309fe 0x97628084ff0392 0x179412e43b38be6))) (q (q (w 0x104276882c84bb 0x114422a88171012 0x1f1a416c5030a02 0x115440b88090082) (w 0x1e54281850108a2 0x9ea0f5c82d03d6 0x97c20684b3114e 0x110440b85710a96)) (q (w 0x724280850508a2 0x1f6c12e883b0592 0x13fc28184cb0766 0x20b441181e702ea) (w 0x116a0e4c1eb0f5e 0x116439681c90aee 0x79e23885d68393 0xd2a0f5ca0b0695)))) (q (q (q (w 0x224413d425d93da 0x116e0bd827a8767 0x9ea27fc89b0965 0x148c2dd450184c6) (w 0x7b61c681ec8a07 0x1de2282c5fd0d91 0xc1c4e845fd8c0a 0x19240d186028d93)) (q (w 0x10e621c86028347 0x1cb607580ef0c0d 0x1e562c382c30b41 0x1ebe0d486450c75) (w 0x1f1e18783070c99 0x3223edc0fb0c05 0x9ea064c5f90c3e 0x18441a185450386))) (q (q (w 0x20da0e1c67b0cce 0x128c1f441c98392 0x11341fa8a1e87d3 0x30625180c087eb) (w 0x128c19c85df0b99 0x142c2d0461f8a52 0x6e429684e49013 0x208e2c385a0902f)) (q (w 0x9a2416c2c70501 0x5f414042698c0a 0xb344044837858a 0x208e16088229013) (w 0x139a41dc3270539 0x273c14e48918376 0x7ba48ac55d0b02 0x72414e831d0646))))) (q (q (q (q (w 0x13f427d86d69267 0x5dc16282808daf 0x25162c483bc927f 0x5ec13081770c6d) (w 0x254e045803a8c6f 0x260e2c582a50b7d 0x26fe29484bd155d 0xf3a41dc57b1075)) (q (w 0xf3e1c5838d0cd2 0xcc24e0c57b0545 0x27064e083318392 0x14024e8c51109a5) (w 0xc3432445018586 0x8640444305860a 0x241415588c28113 0x132c101855f135a))) (q (q (w 0x16344c3851113a2 0x8c55142198392 0x5dc1688280861b 0x230e29483c485a3) (w 0x26b62bc84bd13b1 0x27562bd83270b95 0xd624ecc5650995 0x244e0e481691226)) (q (w 0x7ba190c1c90641 0x72418f41ef8392 0x12ee0e484ba863f 0x24ea497c1c9125d) (w 0x724171493b8392 0xbc60e482f085c7 0xb6a374c1c90dd1 0x7244a642db8392)))) (q (q (q (w 0x223e0e4888e929b 0x942469c1c911a5 0x7244d142518392 0x269e0e489a69347) (w 0xcf2170c1c905c1 0x724320433d8392 0x1b9e0e486e68c83 0x1f92004c1c90011)) (q (w 0x72400647e58392 0x3e0e4800e801b 0x27ca4ddc1c91375 0x72451349db8392) (w 0x27ce0e48a1093cb 0x1da23b3c1c90ecd 0x7244d047698392 0x26060e489809343))) (q (q (w 0x28ba505c1c91575 0x7241254a118392 0x27c60e489f08497 0x2b4a513c1c91509) (w 0x7244384a2f8392 0x22960e488a490e3 0x253a378c1c90de1 0x72442e494f8392)) (q (w 0x1b9405686208393 0x217600486c08c43 0x1a9a51ec3090c99 0x1a6a524c009001e) (w 0x1a6e0dc82490a5a 0x1aa252dc00f0d2d 0x297e004800f001a 0x1fec0ad81530df9)))))) (q (q (q (q (q (w 0x29be290854e8ff7 0x2176007800d10b9 0x134a538c1871549 0x1a1253ec1870a2a) (w 0x22ea541c009001e 0xc7412548bb85d2 0x1e8a542c35f06b2 0x2a1416e89a70496)) (q (w 0x1e8e19d8a588497 0xcec0f74a8585c2 0x2a4616485a48677 0x296a550c55504f5) (w 0xd0a52dc009001a 0x2a8e13d818103e6 0x2a9615e82c50c99 0x168a557c2cf0e71))) (q (q (w 0x175410c4aa19542 0x53c0ab86fc8433 0x1cd40b086fe8dfb 0x2a1444346fd8dfa) (w 0x23405046ff8baa 0x90c12781ee8143 0x1e408881ee8e6b 0x2a161718139026a)) (q (w 0x7ba558c18b1291 0x171a55dc335065e 0xe8e1d183ff0802 0x420e4c3310391) (w 0x46004800f001a 0x9ea55ec2030b6d 0x15220bec2c502fa 0x2a0a567c529049e)))) (q (q (q (w 0x345244a83801a 0xc7618e81ee9493 0x2b46454856d0db5 0x22ea569c56d0535) (w 0x1cd40e848bb8bde 0xc76191831c95ab 0x22a41d8827115a9 0x9ea454c1b515a2)) (q (w 0x107c25c41f983f2 0x24f40f74ad18bd6 0x14444ec493d9576 0xcdc50549d99466) (w 0x2b6e077860495ab 0x9ac4ae89330679 0xa2417086ee9267 0x22a447281d095bf))) (q (q (w 0x8ac20081ef049e 0x15b414c88610db6 0x22a62bb829f04e2 0x258a570c0130c09) (w 0x14b42714ae3830e 0x7bc2fd82b895cb 0x17ee25086d88573 0x1b62568c4a115a1)) (q (w 0x17ac5194ae7894a 0x35c178828e95d3 0x9b40c181ee81af 0x2bae1788289051e) (w 0x20ba576c55d0afd 0x14bc36c4aef89ca 0x144c1bd84d295e3 0x2b9e2538ae695e7))))) (q (q (q (q (w 0x253e0f7894f15c9 0x2a8a454c1b51151 0x21c2551c67b0c22 0x157c26748719576) (w 0x1416282850e95eb 0xada287c6030609 0x1542433c90d10ce 0x44c0994af7884a)) (q (w 0x1f0c38f87cc95f3 0x58c16d835e95f7 0x1b6c1d881d095fb 0xe4432343b1836a) (w 0x18143e34395872a 0x266e11a899a95ff 0x28f2580c3a109d5 0x2b940f743038606))) (q (q (w 0x2aec151856d04e2 0x129c5244a3d8afa 0xb8c2d94a49894a 0x18de0bc86369607) (w 0x1fa201bc0370741 0x1fa62c685c9080a 0x29be12d842f14dd 0x1b3a582c2bb0501)) (q (w 0x14ac27242d185a2 0x2c1e28c83208d9f 0x65a584c1b91479 0x14ac2a74b0b8406) (w 0x164436c89fd13e6 0x2440f74b0d8b1e 0x2acc5868a78961f 0x144426584cd06f6)))) (q (q (q (w 0x3e43af4b0d897a 0x1c5458385489623 0x2092583c9a10a52 0x6542674b1389e6) (w 0x134c41243818702 0x2c5e18e87c8962b 0xc7258cc0ed0ebd 0x256c140476f8ede)) (q (w 0x1b3e1cc86ce9637 0x1542567c519159d 0x14ac4674b1d8a2e 0x14640f748cf8a52) (w 0x16444ee85b7163f 0x7ba590c5b30aca 0x7f42a44b238666 0x9244514b258a32))) (q (q (w 0x2c2658482e29147 0x1362593c38914b9 0x20436c44d98afa 0x2ca609a81390226) (w 0x2842531c52b14c5 0x2cae17182f70a62 0x2592596c5330a8d 0x22c41a28b2f915e)) (q (w 0x2b9c3b948b18616 0x24dc0fd84cc8ee7 0x163c24385b49663 0x16ec18385d6890f) (w 0x233c0204b338b7e 0xcce199833a966b 0x7ba19dc38d0c1d 0x183e2b2859113ba))))))) (q (q (q (q (q (q (w 0x2842584c2f71611 0x2aec25d45378a6e 0xfbc108876a966f 0x2cee33487c69673) (w 0x2cf62d78565126d 0x1daa59fc0510541 0x14412e4b4184c6 0x147455e896284bb)) (q (w 0x2af60bb827a92c7 0x246a06ac0d504e9 0x14c3fb4275965e 0x2441168b00965f) (w 0x17ac3444091812a 0x3060ae80c0812b 0x2292344c57d13b9 0xbc415c48a58af6))) (q (q (w 0x27762ea8b2a8573 0x244a1cbc365072d 0xda41e745e38bc6 0xe561b2839486d3) (w 0x2452048c2250121 0x26f42e942258ad2 0xda627d8368879f 0x16cc2db8591163d)) (q (w 0x40a2e9c2e309f7 0x76c36d4913809a 0x15742b482a283b7 0x17ee24e85fa922b) (w 0x1e5a580c7a30ba5 0x264449e49c99392 0x14d4205493d9576 0x44c0a4440b894e)))) (q (q (q (w 0x9d613a83449323 0x71a58fc031076d 0x257432041c78ef2 0x108425c464184d6) (w 0x5542fd84b88843 0x146459285b09657 0x175438a85290662 0x15b414e4b258b1a)) (q (w 0x2ad45234b438abe 0x2b3c1984a47897a 0xe5a55ac5d50e2a 0xc042e0439787e2) (w 0x13942b685210546 0x2194226838909ce 0x1132567c57d10b2 0x1fc40f744d789ae))) (q (q (w 0x239437847f185c2 0x1bc60f4852d1556 0x16c2472c4551085 0xf41db853d0a7e) (w 0x1afc2c0862d0206 0x16c629084b1143a 0x174c29d81d70b69 0x75e17185b108de)) (q (w 0x16c62be84971641 0x121c555c3790db1 0x298c27081d70a76 0x25920ebc5e505c6) (w 0x24fc075804515fe 0x1bdc08180ef04fe 0x1a94351862d0c22 0x75c3fa8389089a))))) (q (q (q (q (w 0x1ec43cb882502f6 0xb8c2d885e5106a 0x2cda0ebc57d0d12 0x17943af8a770a32) (w 0x205c17145b18b62 0x113407683890b62 0xd140dc8a96902f 0x3b42d882bb05c6)) (q (w 0x15b440b86a50cf6 0x75e2be81d70aca 0x20622d8c4550e95 0x2afc259481788aa) (w 0x196c3e3889b0d06 0x2cdc13a828103e2 0x20943af82c702f6 0x135441a87b10f2e))) (q (q (w 0x1e5c16381c48d07 0x18b408184550f62 0x1a0a0e2c6a50cf6 0x113407680ef08aa) (w 0x75c352c5b1038a 0x1cdc4ba875e83af 0x1b3c272839d01da 0x1a2429681b90ada)) (q (w 0x106425946cf8ba6 0x226c4e18acb07a6 0x195432d88650c56 0x20940bd896584fe) (w 0x115441a87b10f2e 0x15642a98367086e 0x1b3a0ebc1d712eb 0x23941d286a5092e)))) (q (q (q (w 0xb8c2da46a5964a 0x139c296853b0aca 0x1fdc0dd839d09ca 0x15f424b80d101c6) (w 0x3bc34146cf8bca 0x714163844d005a 0x17943d886cf0b62 0x23941d281d70d4a)) (q (w 0x23941d28975164a 0x113c40b41c5964a 0x7161d2887b038a 0x19520ebc04b0e15) (w 0xaec0dc8281159e 0x15f424b8b210ba6 0x12cc3f983968b63 0x226c077844d07a6))) (q (q (w 0xa0432a865b10b2 0x13542d88743058e 0x10dc4b24397900e 0x5ec1cb85590aa6) (w 0x1f8c3c58803100e 0x13cc3d443978f4a 0xeb40a345b18f02 0xe9c25941478752)) (q (w 0x18b442c86bf089a 0x51e0a381030c4a 0x6e413a856d152d 0x2c842e982bb0d12) (w 0x184a1d4c57d092e 0x18b4308810310da 0x16ec4e188fc875b 0x1be41e989bd10ae)))))) (q (q (q (q (q (w 0xea41d686138d7e 0x51c2a98367086e 0x184a0a3c4d50b62 0xe5a1b3c3670aa6) (w 0x51e592868b028e 0x17941cbc9eb0f2d 0x11444004147828e 0x20421d6c80b0753)) (q (w 0x2c12309c78d09e6 0x189c590817b11aa 0x27242458797104a 0x184e309857d08a2) (w 0x184c3d884510f4d 0x1a0e5848b208c27 0x20621d6c6130759 0xeb42f286138bd6))) (q (q (w 0x1c8a0a3c1c5028e 0x1c5c39383ad89e6 0x1f220a3c1c5028e 0x51e0a381c592f6) (w 0x182a345c9c3079d 0x5fc132460b887a 0xd12132c8370502 0x103c59d46a58f8e)) (q (w 0xf9459f85c107a6 0x18b435f862510ca 0x51a2e0c0510206 0x1b1459f46cf82e6) (w 0x2c9459888430b82 0x1fd441a84bd0a22 0x40c31388d5127e 0x1f2444b880b00a2)))) (q (q (q (w 0x14445238a9c8b83 0x170440c848b0d8b 0x1e5a2e0c1470d9e 0x17060a385c102e6) (w 0x51c2e081730f61 0x17040b9872e8b83 0x25c413f4147828e 0x1afc359861110ca)) (q (w 0x1b3e2c786568b83 0x6ec1ce805712a5 0x239627987d4912f 0x282447ec5e91261) (w 0x25c619387e892cb 0x25960a3845512c9 0x25924bac8fd0f09 0x5ce0a3897502e6))) (q (q (w 0x12c2e08a6f0e15 0x17060bd82a10966 0x96c4d3852d0a9d 0x11bc59049659376) (w 0x1afc14084b10576 0x15f4313862d11aa 0x3b44b2875e92eb 0x10344ba8acb0e16)) (q (w 0x202c58388430b82 0x11722e0c4f302f6 0x17044124965961a 0x1e5c39787b112ca) (w 0x51c3ee85ed095a 0x27a20a3c1730f92 0x1b1441285c1889e 0x1b1640c848b0f2e))))) (q (q (q (q (w 0x1b124b2c44f1031 0x218a0a3c173028e 0x16d20b9c58d0dbe 0xb8e59b82e30a32) (w 0xa8a330c6610965 0x38c09c46c584be 0x23c0a546df80ee 0x2a24bac4a110c7)) (q (w 0x26ee047814b07f6 0x9f4362c3010d89 0x1f743a582c7122e 0x26f60da857d0d76) (w 0x213413e86c50689 0x15f433d88a90fba 0x1afc25846c5836a 0x26f42d385ab0d8a))) (q (q (w 0x20922d3c49708de 0x2a94302817f0a22 0x9f428c81ef0422 0x97c13885b504fe) (w 0x20d42be82a3122a 0x243a2d5c7dd0fea 0x2040ed820f0ab2 0x100437a86d90cca)) (q (w 0x163c36d84e30b7e 0x16d43a585650b02 0x9d428c8735058e 0xce455d832f1086) (w 0x3bc3af85ab0602 0x6d42be80ed01d6 0x10dc1b341db8fba 0x7860f0831a841f)))) (q (q (q (w 0x51c2d38ac303b5 0xc6e24189f683b7 0x2a9c18082751085 0x97c076875f0546) (w 0x87c0f7436784fa 0x6d42be83668803 0x76c15d88a90fba 0x83c56741db828e)) (q (w 0x1f740da84d51086 0x195430888a9156a 0x20620edc14703b6 0x1ec20edc1db1586) (w 0x7160e281db1586 0x27ea0edc5e70d75 0x239c2d78095083e 0x2c8451e820b049e))) (q (q (w 0x122c0ed81b50afa 0x76e0ed80ed0ebe 0x76a107c03d13d9 0x11443e441db8bd6) (w 0x7160a381c503b6 0xd4a0edc5e90d75 0x76e0ed8b19036a 0x7140ed88fd0f91)) (q (w 0x6341ec4147828e 0x148452141c5897a 0x154c42b85bb0602 0x3b43ab41db959e) (w 0xd9e131827c86a7 0x51c38d8ac30e5d 0x169e068897c828f 0xb1414081f30695)))))))) (q (q (q (q (q (q (q (w 0x16be22a88008b57 0x51a16ec2dd13e5 0x24c40a3c72f01e2 0x1c9a0a3c1470bca) (w 0x11541d645e789e6 0x258c59e43ad8e2e 0x1b1624b8b028bd3 0x2ab2341c57d0d05)) (q (w 0x160443289cf0ad2 0x1d5e0ae8a608db7 0xe0c006800f06d5 0x6e42e948e7870a) (w 0x2c640f18b3691fb 0x1d2c24587c90ba6 0x1d6a487c1470186 0x1d1424b80ed0d06))) (q (q (w 0x51c061890f0f7e 0x1b6c58485b28d07 0x87c2a746db9632 0x12cc2068861155a) (w 0x174c29686db0d66 0x1f243a5849711fa 0x184c34181470186 0x184e256845c843f)) (q (w 0x159c5318aab0891 0xbdc17184870aca 0x15f459b81e30a32 0x1d2c3098b19092e) (w 0x87c3e480c30172 0x187435f421f828e 0x87c3d842e3813e 0x163c21d846c843f)))) (q (q (q (w 0x3c410f4683892e 0x5b60bb816c843f 0x1de210fc97b043d 0x1b6e1a58345060e) (w 0x5b247ec6bb0f39 0x1b120b6c2910f72 0x163424b81730a6e 0x1b161bc84488a6f)) (q (w 0x1f32487c0f112e5 0x3c43e4491581e2 0x1d2c2ea853712c7 0x51c061821f1086) (w 0xf0c255414792f6 0x124c42e44ab877e 0x289450584a5094e 0x16342ea871514ce))) (q (q (w 0x51c10f87b50af2 0x3220a3c1470ea6 0x3dc30140c98dca 0x5600a80c8843f) (w 0x26da29bc1511509 0x21761e984b30fe6 0x15120a3c1470e5d 0x51a4b9c3150342)) (q (w 0x102401d414792f6 0x28a1cfc39f09d6 0x193c4eb44098116 0x12ee18e84ba89d7) (w 0x269a4bec26108b5 0x26de1ae835f0446 0x243a4b8c57b12e1 0x13c440549bd8522))))) (q (q (q (q (w 0x273e27788249393 0x1cca356c9bd0d59 0x23dc0a549bd81da 0x23604689bb028a) (w 0x202a47bc4f10f01 0x15324ebc70b009a 0x27ae1fd851903fa 0x212a4f6c5590899)) (q (w 0x26f43b1484b8aee 0x27de58d8102937b 0xbba4fdc2c70186 0x110c26542ef892e) (w 0x239a3b2c5110eca 0x282651989d90b1e 0x110c473858f1465 0x144452a8a4d0a56))) (q (q (w 0x290e22c8716944b 0x1d92530c4ed0f1d 0x2a165288a6f8abe 0x15ec50889eb1209) (w 0x126c53349eb8a5e 0x299e06f82888937 0x13ea54bc4a70f45 0xcb453a44fb934e)) (q (w 0x1cd454a81ee9557 0x14442b2859115c6 0x158422447359412 0x2a56277878a9413) (w 0x2c8a3bbc7770fe1 0x26023f8ca75152e 0x11dc25a498182ce 0x8cc1a44aad8826)))) (q (q (q (w 0x2afe0788716956b 0x2ad21bfc37f1181 0xba459e48c1861e 0x2ad628888bf05da) (w 0x134626882850891 0x2400783710995 0x2b3e28888e7001a 0x322571c24903dd)) (q (w 0x141c2654aff81ea 0x236c48486849607 0x3cc10f48db82a2 0x11f6329847c843f) (w 0x1cb2329c053020d 0x1140864909808a 0x2c1e02288c8821b 0x198643288590cc1))) (q (q (w 0x12cc4e183f111fd 0xb2c11b834a91ff 0x16ec10d85269613 0x215e2a988570b77) (w 0x1076213841d1505 0x322213c2490119 0x3d43ed4b0d8032 0x2c6e078871c8fb7)) (q (w 0x2c8606280bd0c0d 0xeda580c5d51601 0x23243024b2386fa 0x1dbc2f688ca964b) (w 0x3c43e1476f85d2 0xf841ee84ca9197 0x10dc26b83e487bb 0x1e721f2c47d07c3)))))) (q (q (q (q (q (w 0x241b744d781e2 0x16d405c8b049663 0x211a59bc5650922 0x219442c88550aa6) (w 0x2cee0ae84b890ab 0x1ac24acc43b12b1 0x1cd45744b3d81ce 0x181239ac5eb0916)) (q (w 0xa8a05dc0bb12ee 0x2b406449778376 0x2d1602386048193 0x2d1e2f285ed0fb9) (w 0x2a564028a951005 0x1e425a4c4f10f79 0x13cc40f4b4b94c2 0x2d2c5a7c4f1169b))) (q (q (w 0x290c3cb4a95952a 0x2d4627688249697 0x1daa5a9c4ed0e4d 0x1a6c29b4b55860e) (w 0x179c0788a008d37 0x2d2a5abc5e50d76 0x3c43de4b4b8256 0x2d2c5ab872316b3)) (q (w 0xe5c2f284590d76 0x2d2e22c8146872f 0x2d5e3cd830b0f05 0x16fa307c55d0c1d) (w 0x9ea5adc58b0626 0x18ec0bf8645057a 0x3ec0be81a90c7a 0x199c308854501ea)))) (q (q (q (w 0x24740f7463b84c2 0x164c2ca868909c2 0x14a44d083c50aca 0x26521e2c3270bc2) (w 0x28a43ec459581ce 0x22bc2de463d8f5a 0x1f6629589a88b7b 0x68a4cac5e51449)) (q (w 0x141c51441a38342 0x18440b6827a944b 0x24ac1d0416d84c2 0x24ae27184e70a56) (w 0x25344d182d913e5 0xe415149a39362 0x2d76228872e9363 0x1f925afc4530e5d))) (q (q (w 0x113c54a47e58496 0x92c3f2c7e5028e 0xc741ac4a958bde 0x26e64dc82e90322) (w 0x17bc54a848b1465 0x92c2d485e8952b 0x122c2f789b90aca 0x1f9454a848b153a)) (q (w 0x1cba125c5ef0496 0x12b41a0887f01da 0x13b440545a988a2 0x16a412545e9904a) (w 0x133410289368497 0x92e229824a8b53 0x26a22f7c48512b1 0xbb418f47e58aea))))) (q (q (q (q (w 0x26fc01c89ac926f 0x25661698abc8073 0xf624d4caff0c41 0xbf24dcc195131a) (w 0x11c41de4117822e 0x106611a8418952b 0xb255ec2c70059 0x11e448b4aff8592)) (q (w 0x2d8e13889f296c3 0x5d42aa8a2509a5 0x2896164828104fa 0x261a5b2c51f0a95) (w 0x23b25b3c58d0baa 0x1ba41444b698cb2 0x234c1af4b6b84d6 0x284c2244b6d86b2))) (q (q (w 0x1dd25b7c46f08f2 0xcac17e477584d6 0xa195c2ab03c6 0x216c5504003817a) (w 0x13c44074aa191aa 0x2dce276882896e3 0x1f325bac455101e 0x2dd441980f11152)) (q (w 0x1ccc3da818b16eb 0x28125bbc84308b2 0x2de64218a0588aa 0x16625bdc4f30f35) (w 0x265c5b589e515be 0xa0c5bd882914aa 0xa142ba8455101e 0x210c39980f10f9a)))) (q (q (q (w 0xa0c477881c8507 0x11545b842839086 0xa0c41988ef8f36 0x14ec52642839086) (w 0x13cc498882914aa 0x1154407879b088e 0xa2256fc451103a 0x14b45b5c1ef04da)) (q (w 0x13cc414819114aa 0x11544078451103a 0x23bc4198adf0f36 0x29620980a491df) (w 0x78c0fd820707f9 0x2ddc14188ee87fb 0xa0e42187b508b2 0x125c42282c91541))) (q (q (w 0x23be23789fb0e9e 0x20ca56fc2c913ed 0x2dee5268b7789e2 0x111c0ce8197040e) (w 0x11544078277004e 0x2dec4074b7d8f36 0x25ba5bdc20708aa 0x20cc02088cf0226)) (q (w 0x1d3c399881d16e2 0x203c02887e113f6 0x13241c181370e66 0x80c1028b7b0886) (w 0x2df42288277032e 0x5d43f089fb0e9e 0x1ccc22a880f00a2 0x2cd45bb44c98f36))))))) (q (q (q (q (q (q (w 0x124421d84cb0a26 0x2cd61c2880f0892 0x3b438783c90ec5 0x125433980090dba) (w 0xb2459a88ef090a 0x27ec3a7881d0b36 0x1d8e399880f00a2 0x1d8c4228497156d)) (q (w 0x9dc264801f0046 0x27ec3a78b7d08a2 0x203c02881750fc2 0x19743cd873308aa) (w 0x8e3cd8455101e 0x7ec1fe88cf0a91 0x121424a85f3040e 0x30c16a89f687fb))) (q (q (w 0x66442283fd0e9e 0x14413b8175072e 0x1e6c3998455101e 0x51c5bb43fd8046) (w 0x235414082d5108a 0x9dc06181030c4e 0x1ad2264c73300a2 0x233c52a465d9542)) (q (w 0x121424a876396ee 0x5d41fe84c90e9e 0x11544078451103a 0x10ec3b143fd8f36) (w 0x1154407879b0892 0x4e40a9896e8ec7 0x1d8c5598203040a 0x132a102c733103a)))) (q (q (q (w 0x233e24887638a26 0x47a102c2050706 0x4dc09c844908d6 0x79410180070052) (w 0x8144d98199033a 0x9dc0ba84c90e9e 0x115440784510f36 0x210c1fe802316fa)) (q (w 0x8e16485c2800f 0x1e4218459000d 0x1cca08fc4591085 0x2dd4399419981e2) (w 0x210c1418007023e 0x1f3408f8198833b 0x1c0ce818710e2 0xbba003c8430506))) (q (q (w 0x1c4de419d95da 0x12140044007823e 0xb54140411f892a 0x2c0c2d042058186) (w 0x68e16181a28507 0xd1410a8adb0c99 0xa0406282ef8696 0x11ae424876a87fb)) (q (w 0x4e2264c89b141d 0xa022e1c1330d22 0x1f920fac1f503e6 0x18e625e86390ca2) (w 0x203441384ed1061 0x1a4628d8af68ca3 0x1d943a7c4ed0f51 0x2d2c3d58a510abe))))) (q (q (q (q (w 0x2c723d4c7b310e6 0x1407447b38856 0xd6e16d835a8fcb 0x2bf2439cb6306ad) (w 0x1c623a0c1630e82 0x116447e88ef81e2 0xb6a47ec7b10be6 0x28d24b7c94d048e)) (q (w 0x48445b49b3884a 0x26f62898a4c916f 0xfc3014a3591ce 0x63447d4ab3808e) (w 0x26fc01c83a0956f 0x2bde2bd89da95db 0x1ec257ec5151499 0x16ec2df4b0388aa))) (q (q (w 0x16fe2ea8a228b77 0x2c8a511c40f095d 0x11221cdc05b0736 0x2c761be843d01a2) (w 0x148c423843912a1 0x11b6242846c8873 0x2be2005c00b0fc9 0xb6c1aa47e5890a)) (q (w 0x239c28983ec95f3 0x282c11589049647 0x12ca482c58d0b96 0x17544824b35881e) (w 0x229646288a49697 0xa462c30b14fd 0x7f42004003818a 0xd40a241fd8556)))) (q (q (q (w 0xd613881110546 0x1bc41df83f916c9 0x15b44f2824313fe 0xaae2ba84550082) (w 0x28321fcc4ed10f5 0x22421ffc3a107fe 0xdd21cec57d073a 0x10f42b882af01a6)) (q (w 0xabe13584bd0afa 0x82c200c0d30519 0x6e40f78191099a 0x82e157826b097a) (w 0x15f4105826b053d 0x239c3b1800c8417 0xa8c15985710876 0x7bc13584dd0742))) (q (q (w 0x15f425e8689148a 0x6543fb42af8a56 0xf641b542b38376 0x1aec15944dd899e) (w 0x139c0dd84dd0a76 0x15f425e820b055e 0x6ec26e89c70996 0x82c25e82af09ce)) (q (w 0x65426e42af8afa 0x138c27081bb06da 0xace2be820b097a 0x132c29d86bb0fed) (w 0xabc1ce838106fa 0x82e10584bd0566 0x25da157c23303c1 0x6444a442b38afa)))))) (q (q (q (q (q (w 0xcf21b6c31d0dd2 0xcf6135895d0dce 0xf9a1c0c8e70995 0x9c446941e983d2) (w 0xf9e0698b3c873b 0x40a26ec37d15f9 0xf0c25444e18186 0x3bc30144e3877e)) (q (w 0x11c43bf46f1821a 0x1dfe1e984b10966 0x2246429821b143d 0x11fe23f84890db1) (w 0x2aaa469c5d912e1 0x135431c49718bc2 0xf9e06f83e68c73 0x25d206ac16101a9))) (q (q (w 0x39c4dc497582ba 0x26e62ea89d292ef 0xdb2236c43b08d9 0x17b427d436d8646) (w 0x274e2ea89ea89f7 0x13aa1e2c57b0789 0x54449e44eb89f2 0x27ae2f68ab4927b)) (q (w 0x87a4d1c5f51345 0x13442db421f94da 0x16de1678b6089a3 0x24aa0eec1dd0831) (w 0x77409144198afa 0x170c10181388247 0x13dc31e41dd861a 0xdee1bd89bc8c7b)))) (q (q (q (w 0x126e2ef85930935 0xef2495c2cd0529 0x3c439682690dae 0x77c51480ef01d6) (w 0x1cb41de84f709fa 0x251436985ba83bf 0x26ac457846084d3 0x20428d83ec88c3)) (q (w 0x13f616a886a8103 0x7ba06dc0db051d 0x2d0c46b851b94e2 0x15b4138851a8daf) (w 0xa7413886d68a37 0x12940a789908daf 0x20c4278880c90d7 0x2516277882691af))) (q (q (w 0x22ae45585691129 0xec60da83b10831 0x189431686bf0cc1 0x26461d08a168833) (w 0x172a4d5c5f31299 0x6fa2e5c593094a 0x295a113c227163e 0x296c13885970876)) (q (w 0x15f43448a6303de 0xdee1bd84dd097a 0x29fa4dec4591081 0x55c32949ff8cf6) (w 0x80617682008ca7 0x40a176c0511271 0x142c4aa49099212 0x147a285c237059a))))) (q (q (q (q (w 0x2b8a106c20d07d6 0x19ec46243eb84aa 0x27fc35f451f8df2 0x255623a8668918b) (w 0x230440483f50da9 0x19ec42d885910ca 0x160c35f86b50d66 0x8dc440880887eb)) (q (w 0x22bc44842cd859a 0x226c33048819182 0xada4ffc6710cf2 0xc2c1a2451f8a3e) (w 0x640d581c6941b 0x3c44848881138a 0x1e02000c0010c7e 0x1a7455980011152))) (q (q (w 0x103c1de866912a2 0x190c44d80eb0966 0x11c423a867b0c5a 0x287c50e86f90dee) (w 0x3c43ce80410a42 0x1eb40b787b50b06 0x1c643d287a90f42 0x23f43cf84510f4e)) (q (w 0x22a42d8400189aa 0x425e871909ae 0x1e92000c4590f4a 0x6ae00087ab0e9e) (w 0x11e436086290e75 0xa7c1c285ff0366 0x1b5c28d8a7d0602 0x11443d38ac910e2)))) (q (q (q (w 0x23dc3a987a90b06 0x13a43da80f10f3a 0x1eac22c87190f4a 0x23ba000c1ab0002) (w 0x42bb879d08b2 0x167a000c7b11606 0x6ae23a84af07aa 0x71e562851b0539)) (q (w 0x253a1eac10f0265 0x135e25e859714e2 0x1eec05483e30109 0xa1a122c1e3048a) (w 0x17ac46f4287917e 0x167e3b3800087c7 0x22d8c6e90001 0x34c4e6464385d2))) (q (q (w 0x13b422a880c8d83 0x291236bc831104e 0xc4c15446e9897a 0xa3a133c58b04ce) (w 0xe1a154c98b1552 0x4b2189c44908aa 0x1164393412d890a 0x4bc51d82da8e33)) (q (w 0xca416d412f82a2 0x1cee51a88888653 0x24ba370c6e10001 0x2b645ac474f92de) (w 0x14a431c475388aa 0x13f44ad84e08c73 0x1d4e3a9887a8ecf 0x200a1d4c4550751)))))))))) (q (q (q (q (q (q (w 0x175c275478189de 0x8165b482048f3b 0x5123cfc0191351 0xa72203c149080e) (w 0x94c34847a190e6 0x1e9601882988d23 0x1dea319c6330e45 0x27d4000477b8576)) (q (w 0x1dbc17482868f4f 0xb6c4c242878bda 0x91e0a9824713e6 0x36a174c9bd0e61) (w 0x11bc56e40db831e 0x1dbe1e9847c831f 0xc620f3c47503cd 0x132a18cc6450cd6))) (q (q (w 0x1efc020853b088e 0x19ae49884bd0be2 0x26543d4c4510f7d 0x1eb62ba8ad68f57) (w 0x295c000825f1515 0x11040ba818b09ae 0x132c26683810c22 0x287c295853b0df2)) (q (w 0x1eac3e585750f9a 0x12f43d480410a42 0x135e38f87ad0f6e 0x184433289ed04f5) (w 0x1ec650f86f90dea 0x24c23dac6390f99 0x16e431c44d789ae 0x1c0c0a881dc8c73)))) (q (q (q (w 0x1b743aa84cd08de 0x2bfc29d866b0b46 0x135c3c187b70592 0x1cf437c867b0b06) (w 0x287c379885b11da 0x425e80410a42 0x1eac3e586390f9a 0x135e49885f30f52)) (q (w 0x14840b78a1d0f99 0x18e625e87a90082 0x1f2c31c85830f69 0xbc45b546398f56) (w 0x1cf4072852d148a 0x1eac3e5863908f2 0x135c25e87a90082 0x1b24460864e89af))) (q (q (w 0x219433c8269127e 0x18ac20c841311aa 0x40c59f86270c4a 0x2a9436d463980a2) (w 0xf4c134466b9182 0x19e44ff88651136 0x1814303866b0ce2 0x3bc31c80c5017a)) (q (w 0x148426a88390ff2 0xdec406816f108a 0x82c00084bd0082 0x146c1d842698f32) (w 0x1164398826906f7 0x1a2402089310a82 0x15041bd4269897a 0xdee25e86890d76))))) (q (q (q (q (w 0xc041d8c1bb0531 0x97c1398023138e 0x146e0ba820b0002 0xa7418085bd14d1) (w 0x133400385830a36 0x14842ba853b0996 0x425e804102de 0x9a613489310416)) (q (w 0x12c228dc4590e61 0x265413445418cba 0x1fec1a9426989ae 0x1e415a81ee8b7b) (w 0x29ac2238139026a 0x242c52346398dbe 0x1c142de86390576 0x226c39f8a2b090a))) (q (q (w 0x1bcc37b860110b6 0x10ec2908575143e 0x4020852b0e76 0x1f844ca87df0b06) (w 0x116438e84bd02de 0xdec10586890fa2 0x2b6413484bd0082 0x1c72020c45509ae)) (q (w 0x1554514426988b2 0x18e625e87648b7b 0xad40dd80b706d5 0x1a240f78a3d04e2) (w 0x1af40a083b0856b 0x1d1431481dd026e 0x291c2d4817513f6 0xe1415a8515099a)))) (q (q (q (w 0x15d422384430882 0x1e3422a880100a2 0x5bc40e84610eb6 0x1f4c1648725097a) (w 0x2b6422c863905fe 0x4de228820b0002 0x5442e183c9023d 0x1d1433d86dd0e12)) (q (w 0x7c51489fb0dda 0x14540ba830d004e 0x29345438a6b0a0e 0x1184028875b026e) (w 0x207440082c90b06 0x11543c687d30e4a 0x82c000845908a2 0xbfc25e816f15b2))) (q (q (w 0x1964514411f8c72 0x10408f84d6826f 0x1041bd86348083 0x116438d404189ae) (w 0x50607586f0823f 0x15642a9813704f9 0x16f413e41dd8592 0xc36191899c856b)) (q (w 0xd2c11b82330efd 0xb1c12e43239396 0xdee44f890084bb 0x16ba100c3270401) (w 0xec6020881109e6 0x1efc1d888a90f19 0xfd447f43b188a2 0x11060208a0087eb)))))) (q (w 0xc1c13288a70efd 0x110e1648275061e 0xef43e389ff14d1 0x31405e86070c0a) (w 0x3bc2c185090886 0x110e1648a0308e2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1474612),(1,14499438108649850052614),(3,17047003262),(4,119860593524869),(5,810733705035423879),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(10,1033125766064871907334),(17,4611978786491584626724),(18,108313439240333),(22,4685909879624235917343),(26,4989982851225372839189438837006480),(27,113263121064079),(28,140203236565127),(32,136904701681718),(53,1117003217700716560),(55,563017030140919868),(62,9408947493956987871391),(64,8117504253867792375965),(68,9961593115210722435078),(70,5152286693895594611872494586568840),(72,74357461319985226751139983),(74,139103322087600),(80,53199193144132843315757192),(82,1585335794821341257),(83,7637744768021773295756),(87,1270064574955225115),(88,4612235510914415722556),(90,2582836933434120806408),(93,1002816059322052934992117514246),(96,1148541614802854033),(100,126113985115242500),(106,8117414155484079988869),(107,815247201072816281),(109,846776247359053957),(112,1139547610896007344),(130,1008912431551160473),(134,1261030437598470149),(139,623979815212817127169307402387),(141,15033639008),(143,136901411913752),(145,17614096561584327188257083269163991089),(146,10367484533577781297172),(149,100066832744473),(150,8080520668986331078804),(151,58337681410421618593898637),(155,11400650854583381794869),(159,1121479878420906008),(160,14647975838707683139609),(163,139103724535960),(182,71946615355846894865994104837058478084),(183,140204444541154),(184,1400648624526098452),(185,1153061709319733421),(190,11363649248705133297709),(192,51177306242105847302383458256748167174),(199,1031439776878854237),(204,139648178307127),(206,1153060609539448989),(209,170158797070203461017491916287379673071620),(211,11437445232199360462895),(212,10847144907794660253702),(213,14021110831815758454861),(225,1072075721353374567144484126761),(226,127008962322565),(227,9076829514695391502505),(228,140200014872745),(235,1116971875176751113),(237,124835685295695290594279551),(238,4612172452821238980628),(239,562209611018714179594845290240789352488964),(240,311992928758686608703401328670),(243,2576175538225075449395465035399212),(244,1144052860663316655),(245,436899745752383536),(246,188023401308233),(247,12483674284),(250,1387137825576951828),(252,11363685274753373192237),(254,12819341489),(256,9445881522745444327597),(258,38388006895661207014055961),(261,127008962437301),(262,138554371768461),(263,176480810377236),(267,210015244132399),(268,1148557008570138820),(270,9408965508355497320607),(271,218276009598980),(272,77380661420849018577494191),(274,210023566729343),(275,591804859687790478531419766951),(286,7748474781955536355475),(290,3914977999496187675971710406951044),(291,8117436684477735870612),(293,139103321989303),(296,1153027620096696465),(302,180758892735805324996622098452),(306,51177428023221085793878941840464576518),(307,15385156547615750807578),(308,136902083084312),(314,4685765762786892619796),(316,11363464595622852853780),(321,114856402490096806886588476),(323,1139531664957300917),(330,1441187618913361937),(331,10367385457136368853017),(332,12752183462),(336,436893145997934600),(340,125906699329700),(341,41875732776545441840859784664675754081),(343,20937491029981659904123799625613516830),(344,9445881518899099820187),(345,1040435979809603719),(346,940927521757171778295085572116),(347,1720444885033033783),(348,9408654724793481027741),(358,4612235513111626752041),(360,51177427936563469212387985891740778502),(365,106115557081245),(366,139101174472881),(368,139100905971886),(369,13023761630398553096200),(372,16912449560),(374,3579082721600297181204),(375,53171269930242354437326676645090836484),(376,103915996954781),(381,1135012671898681500),(383,138555176222816),(385,14905446628856175190060),(386,14610298723676822274079),(390,1040437629077045423),(393,75264044977215658114842756),(396,262462633466165444101101944862),(397,139104865722574),(398,106115691372716),(399,106115691282591),(400,140200686117036),(401,479170744280076426255279550720858522984479),(404,869299744127836317),(405,9408974489714014150812),(408,140200551833772),(409,140200551743647),(413,4685936905620382212137),(414,1107991073731813524),(422,1148557009912447198),(424,9445746397714998100125),(425,105563719991321),(429,77378373754329416970010781),(432,80273342496835),(433,84627611602420354080899078),(435,1387141674538803220),(436,3689794720588144123975),(437,108311694327940),(438,1031430430359216309),(439,116008275722372),(440,124804368744580),(442,103366375415956),(443,1459221259950268420),(445,4685909887870908629023),(447,990907380232790149),(448,1062975421309206734),(451,1026932878649892996),(458,32040334654432609967423492),(459,139103523373224),(461,8449545648294411444359),(462,860288146155643045),(463,74357461319989074437668999),(464,113263121064070),(465,77380661420849021262028934),(468,16710893640),(469,1387141674270367780),(470,1121488676393361432),(472,136904700592182),(473,1400652473018236964),(478,15053020595190753755202),(480,112709740839044),(482,140203236270263),(483,113809252466820),(484,623989487800123290906336002184),(485,15089914069593136472110),(486,120406322233476),(487,115457101795687043277791276),(489,23623114829),(490,66496823753066854013362316),(491,100617461989524),(492,125909249327237),(494,125909249695949),(496,1720563082667548763),(497,1139541562978214096),(498,520008283728186838159442624001553405067292),(499,99515802632216),(500,1148557008301383839),(501,12483698833),(506,11602063208964359454313772187816960636768731275305),(507,15680227902597896912910),(508,6913040408),(510,3568538477254556042967019261818200543430123538),(511,77078245480464937515466886),(512,846776247694688403),(515,932349587209052314),(516,62870046294216368882516103),(517,77077544328550300773507217),(524,154489907322959),(526,8043721778971679006760),(528,77379554490089513927573649),(531,628941246813422564798559821960),(534,1153052361591693488),(540,465527381693886843984203339903841622605828),(544,9187518980281736806441),(545,172884213733456389944065781877425563861017),(557,11363649245956354228265),(560,572025876515356703),(561,15827855904980976943130),(565,56826647010265992593040693969094557740),(566,1126021967331451037),(574,307041169708493860410606764060),(575,136354543149262),(579,1139540462795194525),(584,124809335308436),(589,140203236532443),(591,1153061707440578750),(597,123160269267102),(605,127006546518188),(607,15436906723),(612,235853633560605),(616,633901773380099974109601497269),(620,130857387352230),(621,68725987041350),(622,127008962584749),(623,1860056472005189694),(624,1261037034668236808),(625,139653010940109),(626,130857387475110),(628,2089209),(629,4095636594410358423596),(637,139102986444974),(638,11363757328498918924313),(639,28790497360),(640,1387177408666705956),(641,1720444884832018511),(642,32947139744644019507281964),(644,563017030409396301),(645,4612140932571649646633),(647,2150098845719631791801134055735300),(653,138555176222744),(655,4686035980413466648593),(659,1648378493358686254),(667,76472675441731484377055377),(668,1144045712428351662),(672,4612122918172804685860),(674,1396149973036736550),(685,1878068121400131634),(714,125906229543045),(716,136901949841589),(719,140200685862964),(723,8117414157133750182035),(725,11807303351597028188180),(728,106115557081140),(731,563003284097843229),(733,14094960859604891517006),(735,17114833101),(736,136354542166057),(737,5111711971772587458231506138464396),(741,9445881518898898518175),(742,1153061708313116862),(743,126456052301926),(745,1153060607593136285),(747,314470321470415540720478142508),(750,17114800321),(753,77077322904563873509220500),(755,1026904282823467032),(756,136354744303719),(759,140202430685341),(764,1751936540138848260),(765,1117016417612955807),(766,2150098845719447346883892655210500),(767,572024229395660862),(768,563017030140600349),(769,1787965337157812228),(770,1823994134176776196),(771,1842008532686258180),(772,12147966099),(773,801728155383660691),(774,1157563659410440256),(775,1139548709937668268),(776,3547445),(777,136352864862305),(781,3481873),(782,3547409),(783,1148544913673478303),(784,1992383481145001558020),(785,3252503),(788,100615985537171),(789,3514649),(790,3547417),(791,3318043),(792,3350811),(793,109961767223368),(795,421971238626495623837783361260723659489286),(797,589386673847065432263961205197901159317544),(798,14020390286112150470763),(799,3350823),(800,140200014946452),(801,139101174472756),(802,1769972931565568044),(803,262470492037476332790507159556),(804,1783483730447679532),(805,14499618272979467206722),(806,1819512527466643500),(807,1842030525603495980),(808,1135033565237018748),(809,716156463324733575),(811,1126035161940942995),(815,3383607),(816,1860180168674123855),(817,3137847),(818,3449175),(819,3547447),(820,14942340130748496445506),(821,122113314269300151913193513),(822,9408947493957323702462),(823,80273342496875),(829,3547457),(830,11437445230550093045801),(833,1139532766213562525),(834,756685010740740136),(837,945892580172179107348673470508),(838,15237560094622271291418),(839,1026900988382969956),(840,1153034218039156909),(841,900800198816596040),(842,864771401797632064),(843,1134987379439861884),(844,1143994578694602878),(845,626467483461876802519519363217),(846,32039854985043497655148548),(848,9224480046622017282231),(849,3514711),(850,122113314269300151913250860),(851,819735405523927094),(852,1035908187637710950),(853,122113314174702019414515753),(854,10604445751),(856,684627416702812184),(861,17181909175),(862,1008886589873487968),(864,1135006621899997308),(865,3416421),(866,990907380501389460),(869,269902968788186869195566759980),(871,9335160511064878538899),(874,63473212927219888730776961222961381420),(875,1135044010731929724),(876,136354073264332),(878,1441187618913329169),(880,9408969986661927780404),(882,548888),(883,140200014921900),(884,127008962420909),(887,76169411045732989051043988),(888,119996218070693340279676946),(894,725163654659670032),(895,9408979010358152175775),(899,900799093062967305),(906,140204712976574),(908,136904499298328),(911,17114800359),(912,1153060608666992797),(918,224854557270020),(922,139103590686889),(923,1040432131183337631),(928,9445881489758954430617),(935,1153027618217648285),(937,16711688264),(939,9335065933273747415185),(945,125909249663172),(947,4611924736697375596552),(948,1148557006153965749),(949,262470492037476332793191841836),(950,9150490364358582894632),(951,7139715221655244070559828821950492),(952,139104932593728),(953,77380661434360917910806687),(954,9408965501757622247605),(955,1153060607593193646),(956,14905446628855839596585),(957,851250156950790173),(958,2576128490155799620174094440783916),(960,1026930673116053545),(964,2398346974700297912356),(970,1711436585125765173),(974,2576140869556192473976843096408108),(975,1365194184838101508102),(976,9445840957363247874231),(977,1153061707238989983),(978,104465886683271),(979,106115154288692),(982,16711999681),(983,262474118076930293647676858374),(984,38388006954217349629517860),(985,1153060606586519697),(988,1491011),(995,14905541226988472623148),(999,103366241173637),(1004,1108012517295775942),(1005,218257487749124),(1010,8080394567646874599564),(1012,9445881522749001294014),(1014,572025878663102526),(1016,1153061706232332447),(1017,193520556793885),(1019,136349240836228),(1021,725166955476254736),(1023,9445881522749135503548),(1028,14020088513049668362285),(1035,15034032224),(1037,824255500174557319),(1041,1711436585125814331),(1046,11363487112520337170452),(1051,11363649248705133256724),(1053,140200686051506),(1055,11363464594523139940357),(1059,188023401234505),(1060,188023401234511),(1061,136905774383158),(1062,76473782579684604398510133),(1063,18858385500),(1064,135252682399925),(1065,210015244755006),(1066,15237582618666513997855),(1067,14094960859603549184078),(1068,3383639),(1069,3416445),(1070,119696643127111071534956573),(1071,563017030879158364),(1072,130857387319462),(1073,8191286718314249969809),(1074,3383679),(1075,4686035995257544867895),(1076,4686035998006122553373),(1077,9408825870374541697177),(1078,11363568183911840456729),(1079,140753461944496),(1082,136902083149888),(1083,12885491776),(1084,1253448),(1085,589848),(1086,2892061),(1087,1116981224716894238),(1088,572025876515250217),(1089,141295700901952),(1090,274854729019115366590001463342),(1091,140204712886460),(1092,981897982156210240),(1093,3137889),(1094,25703489616),(1095,9445881510652762488991),(1096,210015244754991),(1097,140200014823583),(1098,140200014921887),(1099,8523301086194899755143),(1100,105563384512576),(1101,3514721),(1102,2892097),(1103,21542740048),(1104,3579028674008131797040),(1105,7674633752569565028488),(1106,9408965499556988379308),(1108,136904701305001),(1109,1153061707440382111),(1110,139103590695076),(1111,3137857),(1112,571992890830938150),(1113,7010478906672380321934),(1114,11437553318590417379366),(1115,86321931657268),(1116,135802303979668),(1117,9335065917328211648672),(1118,756688860037414952),(1120,1441221704109383721),(1121,1153061709118496958),(1122,1589806406750773265),(1123,12617949331),(1124,1261037034399662085),(1125,126456051843097),(1126,9445881489758954447001),(1127,1031445274705821844),(1128,3137879),(1129,1148557007093506231),(1130,3416373),(1131,1135033563357347881),(1132,572025876515258399),(1133,4219238902654275056262650025615400),(1134,210015244476478),(1136,1035943925054242950),(1137,9335052421375286984858),(1138,1026926273056210985),(1139,125908712800453),(1140,106114214838408),(1141,9445872482559699689625),(1144,226503757905980),(1145,869298093920936096),(1146,4612235510912603635741),(1148,76775054583194764663054478),(1149,125909249630372),(1153,3449161),(1154,9445881522749001416924),(1155,4686022467965317169190),(1156,15090697696476712345620),(1158,1711437685778513980),(1159,12215107609),(1160,194068164886588),(1161,1261048029516038161),(1162,139650191573017),(1163,436899745752399932),(1164,53332488634438),(1165,2398355985748044693524),(1166,9445804942310728138925),(1167,1711436584052072507),(1168,9408947493956786569375),(1169,4612235516959917514800),(1170,4686035980413466746918),(1171,136901412061238),(1172,1153052360383717552),(1173,1441220604597739537),(1174,8191210140077953073297),(1176,17181909223),(1177,1144049557564727444),(1178,74357719596934551949320338),(1179,1139516821416157343),(1180,436899743067701256),(1181,9445868003702573760684),(1182,8191178622027521302673),(1184,130855843790957),(1185,138550679928857),(1186,1135032458745274409),(1187,614081131044552415654418989201),(1188,103366375415972),(1189,1153027620231045280),(1190,1153027620096704671),(1192,14610298737421724516418),(1193,7305658338148032249991),(1194,1002769214664167623753611198530),(1195,141303955308668),(1196,11363757328498919055401),(1198,99517749108884),(1199,756683907134595081),(1200,154487894016080),(1201,16644489241),(1202,16644644960),(1203,3449113),(1204,2629913),(1205,9224227824150620070042),(1206,9445881522749001547966),(1208,140201625657503),(1209,11437553313092724973609),(1210,1013423728363823249),(1211,15369412741),(1212,105565330604057),(1213,16980582631),(1214,11363649245956488470569),(1215,15385147558008749203476),(1216,1139516820878991505),(1217,210015244230715),(1219,1153060609606852796),(1220,9335065917328211574932),(1222,124806717800596),(1223,127005875388551),(1224,609136323133346012888542019718),(1225,1139542110049312935),(1227,1108016912255041711),(1228,135252212621487),(1229,4685968426419525902353),(1231,140200686051509),(1232,140203236270257),(1233,1013416031178457247),(1234,125909249663177),(1235,139101174472878),(1237,1121502422705111199),(1238,140203236565158),(1239,9298059818841827450941),(1240,9076694405056833142919),(1241,1153047412447191216),(1242,1139516820879220884),(1243,9445872482559699771552),(1244,140204712624301),(1245,62568921720526575439585416),(1246,16912687228),(1247,140203236565190),(1248,1148518522240204966),(1249,14094897809210108289103),(1251,108312969494662),(1252,136352864460841),(1255,136354743509033),(1256,139103590449316),(1257,1148557007093473463),(1258,9445881521098123124919),(1259,1117002668414541833),(1260,1153060608197492932),(1261,1148553159809441964),(1262,1148557005885464733),(1263,140204712566957),(1264,9445602263833748308143),(1265,572024227247931452),(1266,99517749117085),(1267,4686022469615054446621),(1268,136352864444457),(1269,1139536614571647144),(1271,194072326029374),(1272,9335115471767049961629),(1273,12953534641),(1275,2213847999418284015624),(1276,136354877710377),(1277,2398315440155648008200),(1278,136354073288905),(1279,176480139878479),(1281,572025878663102524),(1282,1144051203006308393),(1283,77380661402830224773333190),(1284,135804451586196),(1285,9445872513898734149806),(1286,1441221704109490231),(1287,193522435891229),(1288,9445881522748464226476),(1289,99515802632220),(1290,1711505855499567196),(1292,1035953271506206761),(1293,28790497372),(1294,572024230268117084),(1295,210015244755054),(1296,66498484090639526938181777),(1297,1585320401323024457),(1298,940927525594490895379565289492),(1299,7121289985950399848601),(1301,193520556646417),(1302,126458804101254),(1303,77078319199902630703136940),(1304,1139548160517742812),(1305,1153060609606852828),(1306,1040457422635385037),(1307,572025878662783005),(1308,563003285909954620),(1310,1040432130780610719),(1311,1148524019664019609),(1312,120960977502356),(1313,136900472274968),(1314,125909249466541),(1316,9408843892471176093750),(1317,720662262310903941),(1318,129757876101316),(1319,815243901531111464),(1320,16980582646),(1321,633901773380063927714825642046),(1322,1121527164602982497),(1324,1153061707239112879),(1325,1135026966690889852),(1326,27716632646),(1327,1035947774888738918),(1328,1026913080930017320),(1329,1108012517094449353),(1330,1148544913740783817),(1331,103366241173657),(1332,1441220604597878837),(1334,2801731),(1335,139104933044453),(1337,1031445275040972933),(1338,1153061706232479903),(1339,1139548160517439645),(1340,9445872513899807908013),(1341,127008962584740),(1342,125907236135081),(1344,1387141674270367764),(1345,981897982156013608),(1346,16980582629),(1348,1153061706366836926),(1350,572017632325795902),(1351,7563957791726800871560),(1352,14020088505352482988085),(1353,1153061706232570032),(1354,1010196854899879905402200621122),(1355,1153061706232357023),(1356,135252212498579),(1357,8449559153044570308740),(1358,1139536614907412668),(1359,140204712960220),(1360,15385147558008749203492),(1361,589385676195812714953657517110199597547526),(1362,14905446628856040955950),(1363,1148518522240155807),(1366,1585320400316342301),(1367,6198808639032118452264),(1368,1031427681043259561),(1369,14647043593583743614985),(1371,1031448572972048517),(1372,981897982155882520),(1373,105015642783903),(1374,4685909879623765975069),(1375,92369177731112),(1376,563017030140698653),(1377,16980582583),(1379,100617059352735),(1381,1261030437329993745),(1382,139103724937380),(1383,1139536614437535948),(1384,9335065932173363380383),(1385,1108010315655078054),(1386,77380661434362018496241847),(1387,16712122561),(1388,16711688375),(1389,1823994134646636548),(1390,1031445275041407124),(1391,37781330178397317089099784),(1392,1824030971037630470),(1394,1108012517094187174),(1395,1148554259388268703),(1396,1139548160047980764),(1397,815247201408360596),(1398,1148544913942102216),(1399,1117023562760503398),(1400,1148554260462125260),(1401,125907840344228),(1402,135805055565988),(1403,1148539963723669676),(1404,7121298993149788815517),(1405,1121496371229933622),(1407,4686035998006323879967),(1408,9408979010358151995549),(1410,1387212592636002324),(1411,1261037035473543173),(1412,1441187617906696221),(1413,851279296895164548),(1414,1365185175439622160390),(1415,837764099362381959),(1416,16644292663),(1417,136354743263273),(1418,1117022463114641508),(1419,1116998823279165494),(1420,16644292633),(1421,105563317338167),(1422,1031445274437066899),(1424,15089733919008555704326),(1425,69219120722229034256801932),(1426,1002816059063739968965534875654),(1427,27717591122),(1428,5030582337589516297595698359279764),(1429,633900261816956547207403921565),(1430,1153051260939264175),(1431,9150274191577006022788),(1432,8043730788922128744582),(1433,7748194942240954521428800699899948),(1434,193520556695625),(1435,762647537465770515498914979876),(1436,512560070679870683213390626860),(1437,77379554490089513994674321),(1439,3579028678404768735252),(1440,2150158270771006118239079124811820),(1441,15235268791),(1442,122406432757867286043369478),(1443,17249050688),(1444,900819987944882217),(1445,1148557009710989532),(1446,1035953265466482729),(1447,126459138613289),(1448,136354743509065),(1449,1026904284836995096),(1450,21103644591356310488466182758950354988),(1451,9371765736939972976680),(1452,109963377180697),(1453,210015244214327),(1454,15100739608),(1455,16644841496),(1459,140204712960188),(1462,9445602263833949544608),(1463,63475837468670134038831197),(1465,1144039658134233161),(1468,139646433271849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c50f89c31109 0x202437186eb10ca 0x1424238844303aa 0x1ee40eac2c91406) (w 0xaaa221c5830f8a 0x39457581e30a5a 0x4560873d0557 0x135457d85830886)) (q (w 0x1e0c02087c10b36 0x1edc1d8811f0882 0x1f2a220c9270f5a 0xa82220c44112f6) (w 0x1bcc3454443809a 0xe4c30244d78d6a 0x18f4326876b018a 0x235442d85010502))) (q (q (w 0x2204284847109ae 0xb24075806f059a 0xd94000817b0b06 0x15641dc83f486cb) (w 0x2354280845b09d6 0xb3428484f909ae 0x22040bd83650f62 0x160c164806f08e2)) (q (w 0x22bc50f43658002 0x220433488850cd6 0x2b4592866a8727 0x103c4ff8419167e) (w 0x208423a84710726 0xd9403780ef0fd6 0x1442c180010592 0xe4e5028828815b)))) (q (q (q (w 0x10449885f311c9 0xfd610d84ea8773 0x17cc1dc88a90f09 0x17cc43a84411262) (w 0x22a422043b99262 0x116c279879888b7 0x17940208827101a 0x7543c744d79262)) (q (w 0x116c3c385830f26 0x17cc02084d5015a 0x9dc26b83b91262 0x11642f340ad8762) (w 0x2b422d8a430082 0x75622c8722815b 0xd943c545a9815a 0x2b440185a908b6))) (q (q (w 0xec402084d504ee 0x135c1dc89310be6 0xcf44c78a12815b 0x2b40008ac104d6) (w 0xec42ba84d70b06 0xee449885f30882 0x22bc42940ad88aa 0x1041c9436594d2)) (q (w 0x10649885db015a 0x2b402088a90f35 0x10622089310bb6 0x102056c26f0801) (w 0x13320ccc4590332 0xb2454043938a76 0x246c00c87da8763 0x98414887b90046))))) (q (q (q (q (w 0x161405840238592 0xaac38840b188e2 0x66417485831582 0x1eb438e85db14a2) (w 0x1c9449885750982 0x62c1c942ab88a2 0xaac39384bd14aa 0xaae22887251262)) (q (w 0x2a8c1a182130c75 0x1be401780f50cf6 0x1c7418582b7124a 0x1cc438f85f30332) (w 0xaac000814704c2 0xa443dc84d51262 0xbe39581c10082 0x9ec13e80fb0f3d))) (q (q (w 0xb443486f90c22 0x643024213856e 0x9f40be830301f6 0x18442a280f504f6) (w 0x98414887b90cce 0xb2422c802e82fb 0x6c42b68ae48557 0x1c440728aeb0512)) (q (w 0x116401782bb059e 0xbe2ba82ab0002 0xaae49885e50e61 0x1c72017c02f08b2) (w 0xc0e22c89310be6 0x1164392402f805e 0x9840e1434388a2 0x70c37c82b68387)))) (q (q (q (w 0xb4c0d141c38592 0x17fa0d1c2910f72 0xe642054317862e 0xe6601783ac8727) (w 0x3e437d81510e25 0x23d438843ad8a3e 0xeb61858583075a 0x1c4c0968a351571)) (q (w 0x1c5c07283ad01f2 0x23d438882f10a56 0x5bc0cc830b0b06 0xc0c0178041097a) (w 0x41a18a550a5a 0x5bc0cc830b0386 0x1c5c1cc8727097a 0x1164181802f0082))) (q (q (w 0x5be3048000805f 0xaaa06fc0df0001 0x1e62017c459005e 0x2120ccc785155e) (w 0x21605480a303fe 0xbe02080f1005d 0x2cc2020c0e50001 0x27bc25840a3801a)) (q (w 0x140e289908387 0x1d4c3e841c5897a 0x54c2f9874e83ff 0xb4c0fc85a08557) (w 0xc0e2c1892283f3 0xe66130830b1235 0x1e6a173c2e70001 0x2afc3c143ad9406)))))) (q (q (q (q (q (w 0x2afa1dccad908b2 0x2dbc0004401917a 0x11063e780008817 0x218a22dc6c508b9) (w 0xb741ac44d7894e 0xbac04142dd86ba 0xf0c0a9812d0fca 0x148629089408107)) (q (w 0x10229dc4510f2d 0x1e142cd81990592 0x69e0d386488a8b 0x1e0a264c4c90cf1) (w 0xd1418085990802 0x151407287390992 0x100600083b90f0a 0x3c43c185770679))) (q (q (w 0x420085758772 0x290a2d4ca430f32 0xe0c53045af8aea 0x28922dec4350892) (w 0x5fc46a878f0706 0x31446489f70c4e 0xef44a8872d1566 0xb241e887930f0e)) (q (w 0x5fc2de884882ff 0x3ac24a83b90f0a 0xbc3c884550f16 0x1cb455988c88b7b) (w 0x226c59a83bd12a2 0x16f437686eb0c5a 0xf443c9878701d6 0x11543c5838d09b6)))) (q (q (q (w 0x5fa2dec02f0f22 0x216c3598b3501d6 0x136c2de869f10b2 0x1e4422a878b071a) (w 0x5fe1dc8785005e 0x25fc2dec6b5141d 0x182623c80c30bcf 0x10c380841d11b5)) (q (w 0x1e1c55986030f16 0x1ec0a88408883b 0x12cc20680990e02 0x102601e80ed0ea2) (w 0x156400b884903bd 0x25fc13e828108e2 0x19cc42c88d510b6 0x19220efc2c90ce2))) (q (q (w 0x184413e81f504c6 0x854204841d0d7e 0x77c534834b0462 0x1ce41e1802f0f22) (w 0xee43c282c90c12 0xac3c3879307a2 0xae076875101d6 0x1564131821508d5)) (q (w 0x16ac2388a690696 0x25fc42c867904fa 0x189c312862b11aa 0xac08141f58592) (w 0x38c068868503ea 0x182439c817f0172 0xbc3c887930f0e 0xee43c282c907a2))))) (q (q (q (q (w 0x5fe23c85e68057 0xac52144098592 0x1ce2015c7990b52 0x1e6445e80d90812) (w 0x102605c83b90f0a 0x172a20ec5990001 0x13241a283010bb6 0x15cc1dc85450f0a)) (q (w 0x3b43a885ef0e72 0x534094814a88d7 0x4a419c812a8253 0x38c06886850126) (w 0x4a625386090e72 0x53408e85db0561 0x24c26483450602 0x39452780d30e72))) (q (q (w 0x2a0c25381290002 0x1e14076875108d6 0x24e2b983b90a8a 0x189c0fa847512fd) (w 0x1e4c3c3840101cb 0x15143c2802f0f22 0x16aa08ec3b90172 0x1ec2094c1f7026e)) (q (w 0x79c3028391002e 0xd2c09487c70ed6 0xc3c238847503be 0x10041b28a03060e) (w 0x3ac049879b0b06 0x151408e810301de 0xbc3c887930f0e 0x1c5c1dc87850172)))) (q (q (q (w 0x24e01587990812 0x47653a85cb1505 0x2462094c26f0001 0x16bc000412b9472) (w 0x7d60fa8102826f 0x13b44818377075d 0xef42078b350d6e 0x17e4303867f03ef)) (q (w 0x3ac07781f5018a 0xe3426d812b08ea 0x10e43cd426f8592 0x1ae41fb84a510b2) (w 0x2cd40438a830d66 0x254410a83ef081e 0x2acc534834b0c32 0x11c08081df009a))) (q (q (w 0x3b43a880eb04de 0x136c09580ef08ea 0x11643c58717071a 0x1e443c9878708aa) (w 0xee43c282c9005e 0x16ac5a0827c810f 0x77e1a2834b042a 0xac62c2847100dd)) (q (w 0xac3cc8087026d 0x3b452140878126 0x8c3c143778ea2 0x14bc2e683010672) (w 0x2a0c1f789510bb6 0x1e143c987870bde 0x11d423883770772 0x23c21c8c4790e72))))))) (q (q (q (q (q (q (w 0x15640fc43f789be 0x216446a885b108e 0x1c020fcc6710ce6 0x7e41a58239127a) (w 0xfbc33487c703e2 0x11d423887930f0e 0xfdc2c184790e72 0xbc3c883b90f0a)) (q (w 0x9bc496895e83f3 0x2a0c08984590e2e 0xfdc1808b5703f2 0x1e4c3c383910f36) (w 0x1ce41bb83b90f0a 0xbc3c8878b08f2 0x24c043802b026e 0x4da043c4550f32))) (q (q (w 0xee43c280870592 0xeb2043c7990126 0x1e142f781370592 0x44e1bb8a830772) (w 0x2afa0fcc5db14e9 0xce40fc426f88b2 0x280c3cd826f0f06 0x44c1dc87850592)) (q (w 0x24c1bb80870056 0x15d400041138f32 0x24c22c87170226 0x8c32f81a68227) (w 0x7c433885550b0e 0xccc1a288f50f06 0x176c08e83010672 0xbc3c887930ae6)))) (q (q (q (w 0x4dc1d683b90f0a 0x44c0cc873906ee 0x1e640158093010e 0xce42e540238772) (w 0x296c16788888057 0x60c00040118022 0x24e1458000810f 0x2089c8510001)) (q (w 0xb64000411d8512 0x60e1728000826f 0x20ccc28d0001 0x9dc07441a7851e) (w 0x33e067800081d3 0x2065c0cb0001 0x39c00040d381a6 0x6260c4800081cf))) (q (q (w 0x2135c26b0001 0xb7c000426d84da 0x62e0c5800084df 0x20c8c1910001) (w 0x9dc0cb4195832a 0xa2613b82fa832f 0x2145c27705f1 0xbd40004285850a)) (q (w 0xa3e1798000851b 0x216cc9490001 0x267c00042df85e2 0xbc64ae800085cb) (w 0x2179c6ef0001 0x266400042e185c2 0xbe64c6800085eb 0x217dc9b50001))))) (q (q (q (q (w 0xdd4000433393be 0xdde4c9800086eb 0x21c8c9e50001 0x9dc54d43ad8ed2) (w 0xf5e1eb80008773 0x2200c8b90001 0x178c0004105820a 0x10e649980008813)) (q (w 0x2235c6ff0001 0x2ac400042b98572 0x151645d80008993 0x22bac9890001) (w 0x190400040d781ae 0x16a653380008b33 0x2268c4d10001 0x25dc00045af8eee))) (q (q (w 0x178e4d180008b9b 0x170a0a3c277028d 0x1dd400045c384ee 0x17e613b8b0a8bcf) (w 0x2303c8c70001 0xdb4000420b8416 0xcf619e800086db 0x2304ca450001)) (q (w 0x9dc00543e787ce 0x9de2ca80008017 0x2154c2a90001 0x36c00040ad815a) (w 0xdfe1bf800081b7 0x22cac6c10001 0x1ba40004287850e 0x186621580aa8003)))) (q (q (q (w 0x662026c04d09c1 0x1b62270c26d04de 0x5021efc46507be 0x1f1a0a0c67512ce) (w 0x25440a083451612 0x18d623b84730cd2 0x3bc31cc0eb0c05 0x230408683070c92)) (q (w 0x27fc20c83451612 0xf4c36a46358c6a 0x106443286bf0fe6 0x230458486250c5a) (w 0x13bc38a882e8833 0x209415d83450602 0x12c42378a9f110e 0x1afc4218a0f1082))) (q (q (w 0x504378862d0832 0x50607587f5106a 0xad220cc5531581 0xd4215ac8d510b6) (w 0xd3c2e8435182aa 0x59c2cf434f8b8e 0x180c1e989508ba3 0x1764100463b818a)) (q (w 0x18f62f682dc8403 0x2532320c18b09a5 0xb762f682dd126e 0xd144608b0916a9) (w 0x182e094860a8cb3 0x25fa2f1c15f0bc5 0x126232ec2d508f2 0xc740e3465f959e)))))) (q (q (q (q (q (w 0xe6a0e3c37d14fa 0x28c1dc836f0836 0x2b2a1cdc37d087a 0x1c2c3cb872f12c2) (w 0x2e40c7467f9032 0x197a0c7c2811542 0x28a32fc4970906 0x26ca342c43d0876)) (q (w 0xa8a344c2570bc2 0x134a345c3b70062 0x197a35cc5150322 0x175454f8547080a) (w 0xdf428885bf0432 0x157c3364219889e 0x10ec1cd4405894e 0x2294144896a8737))) (q (q (w 0x1214232846715ee 0x217a144c3310b26 0x119e2c18a1d0a42 0x2d0a253c9b10d15) (w 0x214c00345478602 0x2c622c9c3010662 0x21ec32fc4a71576 0xdf457a86b9074a)) (q (w 0x19b647d856d08aa 0x1a2e43d845512c5 0x19b44b146c1874a 0x19b622a83a510f6) (w 0x1694362ca1b0dd5 0x1fdc05686c98576 0x662056c56b0816 0x15b405680e70d92)))) (q (q (q (w 0x19b420584d30a0e 0xdf422784551032 0x44a056c8fb0ad6 0x1acc43288530602) (w 0xcc42e4466d8966 0x1b2433688428d93 0x103429e85430d82 0x23ec2698565015a)) (q (w 0x1154227881915ea 0x44a056c37d0d72 0x12cc35988650b26 0x2064206837d0d72) (w 0x157c22a80ad089e 0x1d2c23c867e8a7b 0x150e40c80b90082 0x216c2d282bb06e9))) (q (q (w 0x2b7423784b50d6a 0x14f426585070a86 0x10bc212841b0d0a 0x113c40c8457081a) (w 0x2b40c5837d08aa 0x12d62c1885e86eb 0x12d44218a150bcd 0x12c429ec6b510b6)) (q (w 0x113c40c846f087e 0x12c440c443f88aa 0x14f22a1c44f08aa 0x15ec25387f7087a) (w 0x12d443288430b26 0x141c13585430d66 0x2b40ca83750996 0x115440c837d0d72))))) (q (q (q (q (w 0x197c3fb453d889e 0x10456e8561087a 0x21ec29e84790e96 0x9ac2278819074a) (w 0xdd42658507087e 0x1ae4056819508aa 0xdb4089443f86fa 0x10fc2af811286db)) (q (w 0x154411888d88227 0x2aec42185f70ebe 0xdb443b81130662 0xdd421f855f098e) (w 0xdf435c844f074a 0x258c22a80ad0b36 0x2b622a83a510f6 0x44e0cf81a515dd))) (q (q (w 0x67e56e82850b69 0x6962d68b2d05c1 0x192418389830689 0x2d1c58481411182) (w 0x19ec43281a5130e 0x210c25886bf0d66 0x125c20d874b0432 0x1e5c0cf846f0636)) (q (w 0x132c32085650ad6 0x2b4420851113a2 0x20d41d2887b06fa 0x2b622a844f1032) (w 0x30c4c3882d168d 0x12c435f8611160a 0x5d43a585650186 0x14444e884970996)))) (q (q (q (w 0x20641d2887b06fa 0x11bc0568455089e 0x141c3628a90833f 0x17242328af0834b) (w 0x86619085e113b6 0x1f7410c84b51085 0x15942838515034a 0x2bd457988fb09a6)) (q (w 0x11bc227881906fa 0x2b422a819f1082 0x3bc0758ae08433 0x95c10d864d032e) (w 0x17fc50e82c305a6 0x20d43fa8a0308ce 0x119a1b6c9fd0b06 0x12144fe836d03f6))) (q (q (w 0x210c2c186010e96 0x27544b1437588de 0x1544549856507be 0xdf428a81fb0996) (w 0x210410c83750bc2 0x113c40c80ad033e 0xf7e22a83a510f6 0x27da144c28912c5)) (q (w 0x26cc3cb825b03ae 0x126416a80c30d12 0x10fe2f088410e96 0x125436c89711631) (w 0xdd41ef8289087e 0x113c40c83a510f6 0x11540cf8841015a 0x1502144c21902ea)))))))) (q (q (q (q (q (q (q (w 0xa2443b83758592 0x67c420821902ea 0x113c40c83a508de 0x1b2a0cfc0ad08aa) (w 0x1bb425988230822 0x140432d86111136 0x48c1a5421983b2 0x226c33984b30247)) (q (w 0x1cb2144c65b11aa 0xef41448281018a 0xa541fe42898592 0x12cc35f867b0c22) (w 0xb2410c82890822 0x2694342421981d6 0x67c1be8add0922 0x3444a38b188513))) (q (q (w 0x1455b88e087bf 0x15844d28a630736 0xf7c56e84910512 0x11c423a82190e16) (w 0x1fd41be84c106ea 0x206443d819f106a 0x21dc056844f08aa 0x13fc32d4219874a)) (q (w 0x106c14480b90502 0xe9443b82c9081a 0x2b422a844f1032 0x15542b5828286eb) (w 0x235442d827b031e 0x1d2a0c7c0ad06fa 0xd2c1188219141e 0x1b040c786730d6a)))) (q (q (q (w 0x21dc05682c906ea 0x113c22a8819074a 0x1f242a38344831f 0x2354078884d0ce6) (w 0x14442658b370aca 0xdf443b818f1082 0x2b422a83a510f6 0x276210cc175033e)) (q (w 0x72442142838bda 0xd74098874b040a 0x2b744b1831d06ae 0xe9443d89b30736) (w 0x21040ba844f1032 0x2b422a819f0506 0x95c0c6837d14fa 0x1db440d41318432))) (q (q (w 0x2c744b181c10fee 0x210c2c186010e96 0x63412b81310bc2 0x113c40c83a510f6) (w 0x8641418841015a 0x4c622a837d033e 0x19f20e4c3251631 0x7243e4826102e2)) (q (w 0x54c58841718602 0x17e414e83550f92 0x132c2b6855f03f6 0x137441781710a2a) (w 0xee456e80b9032e 0xdf40cf81310f2e 0x21ec05681750432 0x1f220e4c455074a))))) (q (q (q (q (w 0x2c0df80f10546 0x157c2b681710392 0x145405c882f0996 0x65c56e81e309ba) (w 0x5d41d2887b0772 0x115c1be819f0432 0x11540988797015a 0x11c423a869c8263)) (q (w 0x28b44ed884306da 0xfbc20d8a63076e 0x124414485610876 0x9c0c9801f15ba) (w 0x210409880050026 0x21ec1be82190506 0x206441a87f5074a 0x67c0568455089e))) (q (q (w 0x10bc0eb82a0800b 0x1f24253801f881a 0x14c4113413181e2 0x178419085c91382) (w 0x280c07888430f92 0x3443a5847905aa 0x210c2f083a282e3 0xb5400e8a03076e)) (q (w 0x1d2c00580e908f2 0x4c40788b168017 0x5c400580e30fee 0x21ec00f87970172) (w 0x2bd42278819074a 0x15944e8884114f6 0x2e426985150ada 0xdf400288fb0922)))) (q (q (q (w 0x1e5c0568457033e 0x24241de400b88aa 0x11d4072869f1092 0xb2415a81dd08e2) (w 0x1e5c0058877034a 0x20d43fa83a510f6 0x20bc056844f1032 0x11544e8884114f6)) (q (w 0x124405c84d30a0e 0x67c1be800511f6 0xef400b872c8017 0x11d434f884903ea) (w 0xb2415a81dd08e2 0x21ec43b818f034a 0x206441a87f5074a 0x29ec41780ad089e))) (q (q (w 0x141c22a89d11082 0x23ec24880b909a6 0x5e0cf837d000a 0xdf40028af5038d) (w 0x21ec00b89630016 0x1f22002c455074a 0x171456a400b912a 0x177c24f40178b1a)) (q (w 0x7e24a8a20803b 0x1c5c0788ac30f05 0x1e343cb802308b2 0x10c459d40238a76) (w 0x26604c834a815b 0x38e148815f121d 0x122c07c8ad10ebd 0x1082071c0e308a2)))))) (q (q (q (q (q (w 0x38c5ae41318942 0x114440540e388a6 0xbc52f4171889e 0x114c0a3418f8db2) (w 0x12040c74193905e 0x8c4f584f1091e 0x13b40c9418f8e6a 0x5c40c78451104a)) (q (w 0x37c2ba40e381c6 0xe5a0c7c0e302d2 0x113c0af8545153a 0x38e24580e30c86) (w 0x38e071818f0d59 0x57e22980f116b9 0x20620c7c5170a99 0x1a41cb419388a6))) (q (q (w 0x1814335406980ce 0x1543fb419f960e 0x1ca20d2c02300be 0x132401141bf87f2) (w 0x31402289f6838f 0x74e0e980228393 0x8a0ebc56d0239 0x4a4049418b8316)) (q (w 0x36a065c0cb03bb 0x108c36c40db8306 0xb9c3bd874a83f7 0x81642186431082) (w 0xcc01884e7105d 0x1fdc412810707f2 0x27cc51380db0322 0x3fc30385a904da)))) (q (q (q (w 0x75c20081a702b2 0x36e2b4811c8067 0xc840f7822106ad 0x88629489f88433) (w 0x12ac1fd84570865 0x8c110834f0a9a 0x6441038087104a 0x17442f089f30432)) (q (w 0x36c20080330b3e 0x16a413681a70812 0x26ac01940db88b2 0x1ef407c87588067) (w 0x64427885ce8323 0xd5419f88f315ca 0x10e4011826d13e6 0x75c20081050b52))) (q (q (w 0xc5a019c03301b6 0x1f243af874b08f2 0x2c443e440db8b06 0x16a4019815904d6) (w 0x16a2019c45708b2 0x5a42fa8b6d04da 0x10ca019c1a70066 0x21bc2a78a890512)) (q (w 0xc842e885311276 0xcc32181830b62 0xcc09b89f308a6 0x4de1028818820b) (w 0x5642d8831f1295 0x210a0b4c0330306 0x26f4173881901b6 0x41422980330c86))))) (q (q (q (q (w 0x4dc2f0845902d2 0x41622c803308a6 0xcc08282e5026d 0x8a019c45308b2) (w 0x37c019405980b2 0x4160e780228067 0x24a209bc8e90045 0x26fc2948aed1342)) (q (w 0x8dc32741698bc2 0xf2c1a2834b060e 0x146453c41919182 0x6600c80c8839f) (w 0x32608780cf0269 0x1a9a067c4590fed 0x33c3588ac301e2 0xf041e383cd0db2))) (q (q (w 0x3c05141d78d2e 0xae2bd802a8147 0x28d2102c1611495 0x5740984219877e) (w 0x88627b85048263 0x1b2a113c4f91109 0x8a4122428389ee 0x4be194812e8453)) (q (w 0xd2122c2c90569 0x9340114035865e 0x93e1278022849b 0x8a0c2c1850045) (w 0x8fc0114087810e 0x95e12b8022847f 0x8a12cc2590045 0x90401142438486)))) (q (q (q (w 0x19e03380228483 0x8a036c06d0045 0x17c011406380c6 0x15602a802280bf) (w 0x8a02dc05b0045 0x6b401141898312 0x6be0d78022835b 0x8a0d8c1b10045)) (q (w 0x6d401141b7836e 0x61e0c38022836b 0x8a0c6c18d0045 0x6cc011406580ca) (w 0x7360e680228367 0x8a0e5c1cb0045 0x7040de402383a2 0x66e0e0819a837b))) (q (q (w 0x3920cbc1c1032d 0x81c0cb40e58592 0x280a0e0c4cb099e 0x9ac1c8840b0022) (w 0xdbc0eb859b06d6 0x461e383cd0782 0x254405c8ab303e9 0x11bc23a85230892)) (q (w 0xb240758a030f62 0x15c20e8c38d09b6 0x744135801103d2 0x1a9c2bb84550d26) (w 0x2ae434a869901e2 0x11642f985db0d52 0xdac3378361005e 0x5d40eb859b06e2))))))) (q (q (q (q (q (q (w 0xf1c1e683c106de 0x88c0de40118d7a 0x7461678866837b 0xd720ebc1b50531) (w 0x24ac35241e984ae 0xa2622887f6840f 0x4426784ed0d1d 0x3c435385770afe)) (q (w 0xdc41b584550d26 0x1aa414480cf0d62 0x2512008c7f7005e 0x15f414f4289800a) (w 0xad60d980108547 0x15dc5a182990cae 0xcbe12c8618862f 0xcfe41a802f1055))) (q (q (w 0xd3e01784590e51 0xd86127824303dd 0x134a1b5c1b50045 0x15421b6c5130706) (w 0x8621b8c2570bea 0x8ac0a642198786 0x14e405984b7045a 0x304074854b0aa2)) (q (w 0x1d7c385807b04b2 0x196c31580ed1226 0xefc3ee82c90502 0xdc405c84290e5e) (w 0x15942488a311082 0x5d40c6818b0702 0x10a41b6851307da 0x202c10c882f09e2)))) (q (q (q (w 0x12241c183c3077e 0x2ce228844f08a6 0x6ec0f781150021 0x6d40ed40c18372) (w 0x74a074c8650afa 0x6341ec411584b2 0xa7c1ce8022829b 0x6b40f7418d8532)) (q (w 0xcc4138829903b7 0x93c0e942198dce 0x224c13982b48457 0x2c3c008422d912a) (w 0x5240a5810f0222 0xa060c583d68293 0x20ea1b8c067020d 0xb0c1b3437584e6))) (q (q (w 0x8861ed822086cf 0x7321bec18d0209 0x23aa1c0c29b03fa 0x6cc09b439784ae) (w 0x21c0e9439b80b6 0x6be0d7803103de 0xd6a1cec029032d 0x6bc0e6416582ca)) (q (w 0x340048010835f 0x2b4c0484009801e 0x59429681b9045e 0x1332006c3250afa) (w 0x42007c51d030e 0x59602c809180c6 0x6360c681850569 0xb62117c27302c9))))) (q (q (q (q (w 0xdc2147c28f010e 0x2440e942b58172 0x35c2708243035e 0x2460c580cb116e) (w 0x177c00e85cb0011 0x23e0478008803b 0x55c43584d70011 0x35e043822a8197)) (q (w 0x2421784a502d5 0x2964437854f085a 0x167c2d8832b0a62 0x190c01985e11526) (w 0x46c392416b85ce 0x14a40da84d885b3 0x1e412680aa85cf 0x15e450340ab82a2))) (q (q (w 0x90c0d88022849b 0x3de07b850e8657 0x223c12683611239 0x14a42bc84a300fa) (w 0x6f2126c5df0936 0x1c9a0dec9ad0072 0x221adc7d50066 0x43c00843a38906)) (q (w 0x1ec02a805f0266 0xee612c8a8f092a 0x1e52197c07b065d 0x33a0ecc1d90506) (w 0x17b41cb40cf81ba 0x2a3c04780a88507 0xe5e12c808f82a2 0x56416e43c180ce)))) (q (q (q (w 0x23c21180088787 0x269a047c259151e 0x58c1aa43c7835a 0x86e10d83188797) (w 0xa640f8827103b5 0x18442d541db853a 0x54404743cd8cf6 0x40c381803d011f)) (q (w 0x19e40ef43d79226 0x77e313862b11aa 0xf6e20785231519 0x103420b83c10e15) (w 0x1ac1cb870a8783 0xf74004406b93fa 0x15442a485650a66 0xe661638398872f))) (q (q (w 0x76e18081db0f8d 0x2aec0f782710539 0xf7e278882e87bb 0x132a1f6c005139d) (w 0x28cc2b288ad073a 0x1b721cec5e50a22 0xd121fdcacb12d2 0x6b41ee420f841e)) (q (w 0xff65a18299001e 0xcba02ac0550021 0x105c221432f80ce 0x28cc28883968803) (w 0x28612080a0872f 0x1f42120c4ef0f81 0x8fc4f0440989da 0x28cc2c783968837)))))) (q (q (q (q (q (w 0x103c4468502872f 0x169c09781328843 0x3460a980d1021e 0x38e071824b0f91) (w 0xd5a068c0d10021 0x22097c299078e 0x1b62125c495090a 0xb2450143c7814e)) (q (w 0x269c01382288847 0x18f41af81070396 0x95c0b38067136e 0x59e2f08740804f) (w 0x8a632982050fed 0x28321afc3df1015 0x13c43eb4429858e 0x20cc2118830885b))) (q (q (w 0x10ce27687c08847 0x3b442988910631 0x2cc589431990ca 0xefc20f8b2a887f) (w 0x96c4f98035077f 0x15f42fa800d091a 0x95c5a3812e801b 0x110e0a98af8825f)) (q (w 0x27cc08884070069 0xd60a9832504b6 0x42423781250099 0x25d420384b90e16) (w 0x1cbc061841f0942 0x52c1b685fa824b 0xacc39b8825012e 0x27dc12f817502f6)))) (q (q (q (w 0xb5439780c30ece 0x2b421f85fa812f 0xb54092847f012e 0x1441af800d0e96) (w 0x38c2fa884103d2 0x4ec309881910fe 0x3c43e483251016 0x1cba006c7dd0e5e)) (q (w 0x10bc4a3409792c6 0x6b40328136815b 0x1f74192812e80cb 0x1b64348821881c7) (w 0x210c4b8857b0b96 0x38c42084791406 0x95c19283570576 0x2102071c74b0fba))) (q (q (w 0x17842f68843146e 0x343ee874b01c6 0x19400840e3812e 0xc9407186290886) (w 0x343ee839b04ae 0x2b43854065812e 0x20bc1f6800c815b 0xc940eb406580ca)) (q (w 0xb0c169831881c7 0x5ec56589f70c4a 0x2ca40f7404b8096 0x8342a5852b0a5a) (w 0x4d409c89fd0222 0xc32092c005025a 0xb6c29681b910c2 0xb0c16983f4826f))))) (q (q (q (q (w 0x280c3f68a1d07de 0x2e4092846f0496 0x135414888350096 0x1441280e302a6) (w 0x160c300874b026e 0x51c42083c51086 0x25c032800d0e5e 0x1d2c31480ad0fba)) (q (w 0xf1442185830c02 0x21043ee8097001a 0x15f401a8065028e 0x210c2c186010e96) (w 0x1940a38841078a 0x344b287dd012e 0xd60b48b12801b 0x36397800d1631))) (q (q (w 0x211a025c0b316a1 0x189446a885910da 0x1f1c26f40658c4e 0x217435f86b3079a) (w 0x19408180bb1566 0x19607580ef0186 0x210c2ea85bf0ee5 0x2ee5738b008167)) (q (w 0x2c8402380e51191 0x3bc23a83bd0e5a 0xb242c18a030842 0x4960d2808e81c7) (w 0x24e209bc9dd110d 0x17ea0a9c0c308f2 0x1d5c4518539031e 0x574218813104b2)))) (q (q (q (w 0x134081870b007a 0x3c43e483e9052e 0x1cbc006874b0186 0xe3422e85eb0916) (w 0x202c4208147105e 0x17ec34186d8809b 0xefc12180950263 0x17ac245804d0ba6)) (q (w 0x1cbc58c884108ba 0x3405a874a809b 0x12c09840958e5e 0x2c642f5848b077e) (w 0xe340268051012a 0x202c4208147105e 0xa2a025c45d0e5e 0x1f9409685970412))) (q (q (w 0xd4400e404d88da 0x762ef857b0672 0x2e4314804d0249 0x25a026c00d0682) (w 0x7c41e7401d803a 0x187c1c58a3d1086 0x15544178095036a 0x219443684fd108e)) (q (w 0x189c31288d510b2 0x3c4081875f0f92 0x202c3a580c301da 0x34025845d0e5e) (w 0x16ac1328220812b 0x23544bf82450cf2 0xb2408186270c56 0x27c1f98088812f))))))))) (q (q (q (q (q (q (q (q (w 0x219430d8a1f0136 0x81c11c86710cee 0x278c183830f0c9a 0xee42fd40898b06) (w 0x1c4044870b009a 0x123432681f10b86 0x2f400186050c2e 0xc1c04b80b9018a)) (q (w 0x1fd407789e3061e 0xb242cd8341106a 0x117404a81550276 0x12c07887c90b06) (w 0x72026c00d0e5e 0x117402688430946 0x763978b19012a 0x5e4026c3070bf9))) (q (q (w 0x3ac07789e304ba 0x1fd43a580c313f6 0xb24397880b106a 0x12c0068583003a) (w 0x13c41dd85268113 0x2194550847b143e 0x19c433981770a1a 0x1de433587c70606)) (q (w 0x2c8430286cd0d5e 0x25c06280bd0006 0x3bc4f1830f060e 0x22409085830592) (w 0x1cbc40588350fea 0x74025845d095a 0x22ac3e44003801a 0x1cbc07680f10ebe)))) (q (q (q (w 0xc00ec8430bbe 0x148450f400388ba 0xf3437686f90b42 0x3ac4f186050f8e) (w 0x20d43fa874b0186 0x10c4023803f0592 0x1444eb825908ba 0x160c397880b0006)) (q (w 0x24f201fc04b001a 0xfc04780ab093a 0x1184078875f0f92 0xf4006804b0592) (w 0x275c218880b00a2 0x7422e872f0006 0x2064227800388ba 0x11d416481de803b))) (q (q (w 0x130c280403f909e 0x19843f98122808f 0x226c33984b307a6 0x99432a865b11aa) (w 0xb1c13a830f060e 0x1fd400288250166 0x30c00183a5106a 0x1d7c07887c901de)) (q (w 0x1cbc006874b01da 0x12c0bf88408097 0x1d2c061800d058e 0x1aa00ec01d0e5e) (w 0x67c04c847d08be 0x12cc1e984b10cc2 0x18ac44d86730206 0x99432a865b11aa))))) (q (q (q (q (w 0x9d4077875f061e 0x48441a87f5005a 0xc0028825003a 0x12e397800d01d6) (w 0x219435f83e50961 0x1054312862d10b2 0x22615081030822 0x1c2c04ac259128d)) (q (w 0xc1508089081a 0x484076875f0c52 0x1f2400e87f5106a 0x21040a3882f01e2) (w 0x14944cd40898e5e 0x180c30286490f8e 0x10bc04a409b8086 0x3bc04d870b012b))) (q (q (w 0xb1407580030112 0x1d7c314804b057a 0x743fa883501da 0x51c41780f10f92) (w 0x13bc397800d1082 0xc0028825105e 0x258a025c841028e 0x210c044c88713ba)) (q (w 0x210424b872f0096 0x12e0018965003a 0x287c33088090f39 0x1844432889b0dda) (w 0x142413286550cb6 0xd942c1830f060e 0xac441a87f51086 0x1441282c901de)))) (q (q (q (w 0xc397804b001a 0x40c208803e8137 0xfe16482b10542 0x1424338839514b9) (w 0xd9c2aa855905de 0xb2407582b104fa 0x19cc04c84b2813f 0x26632d88d51136)) (q (w 0x20dc021809f105d 0x1fd441a803f0132 0x1d7c04d85ef00d6 0x2094164801d01da) (w 0xc397804b000a 0x6d45534043801a 0x26413e804304be 0x20d43fa806b007e))) (q (q (w 0x17bc07887c90006 0x3b43af801d0136 0x1cbc006804b0592 0x9c41f58946807f) (w 0xfc1fd88950e16 0x18a404d85ef13fa 0x3c43e480ed0ebe 0xb2400e80030e5e)) (q (w 0xc4b2800d0096 0xd1414a87c6807f 0x226c1f0863a8087 0x19e44ff885910ca) (w 0x12e07780bd0ce2 0xd2c02182310159 0x1fd407786050096 0xc05e80c5106a)))))) (q (q (q (q (q (w 0x3c43e4801d0c52 0x344218147105e 0x1c2a021c72f007e 0x8441a48537046a) (w 0x180c30286490f8e 0xb1415e80ef0096 0x2e441a87f50086 0xfc24b80bd018a)) (q (w 0x210c0a3882f003a 0x1cbc58c872f001a 0xef44ff82068087 0x1c2c077872d0c0a) (w 0x31441a87f5012a 0x160c28482b1017a 0x18a40018005104a 0x7416484610ebe))) (q (q (w 0x10c42080f10f92 0x1cbc01f800d1086 0xb3456d87c68097 0x21042c183650096) (w 0x3441a87f50086 0x1441280bd018a 0x210c001872f007e 0x222021c00312ca)) (q (w 0x10c397801d092e 0x8742c085088097 0x1b641f7852f077a 0x22641a87f515ce) (w 0x85432480471045 0x216c534834b052a 0x1afc35a867b0c22 0xf441de84110966)))) (q (q (q (w 0x1cb43e486030112 0x1fd403580f101de 0xac405e80c5106a 0xb240018005104a) (w 0x17bc006804b1082 0x10c00e872f007e 0x92412a83dc807f 0x1f242bd8629128e)) (q (w 0x742f789fd01e2 0x7639780030086 0x1e24078825f0015 0x5ec00e870b0476) (w 0xc0028825007e 0x210439782c90086 0x1cbc58c800d0096 0xd62001c00312ca))) (q (q (w 0x564196823f134e 0xda005c5d9119a 0xa006c8f90806 0x58c06d401d88ae) (w 0x222c515403782b2 0x4cc1758024807f 0x43c21e85a70892 0x10e12b8166804b)) (q (w 0x11e22181b907bd 0x3e43e482010431 0x2e420800b0ebe 0xd641ae823f134d) (w 0x1ae0b281068097 0xc0407484df105d 0x1f24515812f0d66 0x1d7c01380f90e16))))) (q (q (q (q (w 0x210c5a383c30506 0xc3ee88410016 0x19c012400b9016 0x1d2c06c810702ca) (w 0xc0ac846f08f2 0x9f415a870a804b 0x184444d84af082e 0x160c2d186ed0dd6)) (q (w 0x98412b8a3f1086 0x2c01281591016 0x1d2a013c7dd0006 0x28fc2218843146e) (w 0xc9414c81ad04ae 0xc3ee80270f92 0x1cc04e40278016 0x87c448813d0ed6))) (q (q (w 0x216443284df03b2 0x2544276861d10b6 0x1afc35a86b308ea 0x28ac0588a030842) (w 0xf4033870b082e 0x1d2c0b180d9020e 0x20d43fa8583146e 0x74a039c82f0006)) (q (w 0x8643d081650406 0x17842bd832706ea 0x1f2400180731086 0x592039c25701f2) (w 0xdac0da857d1532 0x3e43e4825700e6 0x202c00580270ebe 0x21e2005c0030fba)))) (q (q (q (w 0x740054027874a 0x1ce04685368017 0x214c05782670de5 0xef43be876b0c62) (w 0x1bcc2dd408981f2 0xda4334855b0da2 0x1ec2046c38b0896 0x241c0bc8315044e)) (q (w 0x14ac4a881130fb6 0x98441a87f507de 0x71204ac82f0b06 0x239a04cc3851412) (w 0x12f404c81c10106 0x195443285ba8107 0x234334897d0da2 0x18da046c2610716))) (q (q (w 0x184443283ab16b6 0x168c37686e30cce 0x26406880828137 0x25427288250062) (w 0x3e43af829109e6 0x13c42c1808d105e 0x202c06c87f5106a 0x34221852d0006)) (q (w 0x11c425684f1105e 0x41c237824708ea 0x210423c874b01b2 0x564405884305ba) (w 0x20e00180f90ebe 0x2ca40d083ef0111 0xc7c194890703e2 0x1d2c06c80830602))))))) (q (q (q (q (q (q (w 0x11bc238847508f2 0x160c13088350fea 0xc0ac82dd1082 0x26c42180f90ebe) (w 0x20d43fa88430b06 0xb7442080fb01ea 0x3e43af800302b2 0x28fc4d083de8107)) (q (w 0xc07c875f0106 0x73c25d40839016 0x219411284f1105e 0x26043858a2b0d66) (w 0x210c3ee8841168e 0x91c02382988113 0x1c2a023c0d9064a 0xc0403c8853007e))) (q (q (w 0x94c17583550272 0x364278882f0976 0x11bc23c874b02c6 0x20c3e480891086) (w 0xc005880b0fba 0x7c41538644807f 0x12ec21b84630d9a 0x13c441782270a4e)) (q (w 0x22442578a230826 0x219444d8853143e 0xfc2d186e30dd6 0x1fd442180890b06) (w 0x1f244058003106a 0xfe3ee800b0106 0xc9c2b488c307bd 0x1f2401f85e11076)))) (q (q (q (w 0x2c3ee880b0106 0x1fc0a4400b803a 0xfbc2548b290db2 0x20d43fa83010efa) (w 0xeba01fc1391086 0x9fc1c5840f0036 0x240c3b5804902f2 0x1bd40d081a30c22)) (q (w 0x214c48380f50df2 0x11bc2388475007e 0x160c13088350fea 0x36409682d30586) (w 0xaec00182d50e96 0x12b407c875f1016 0x222c2dd401b9086 0xfe20b84f1095e))) (q (q (w 0x126448866312e5 0x1f7400183c31621 0xf0401284ae80ff 0xb543a580d9025a) (w 0xc0442986f71136 0xc148803706aa 0x2c15d87dd04ae 0x210c405807f1082)) (q (w 0x146452940259622 0x106c180831d09f6 0x95c4208b4706ae 0xdc438540378fba) (w 0x1bdc44d8a2b01b2 0x58c1e5830110a6 0x95c01b82d50e96 0x1f7400180250f92))))) (q (q (q (q (w 0x210c405800b0576 0x2ca41f7803e804b 0x91c1148a270e16 0xb7442085830b4e) (w 0xde40580d902b2 0x96c0538079144d 0x92c1f7803f0e16 0x1d2c32786d3006e)) (q (w 0xb0c169801b0092 0xb74420858305aa 0x20d407c875f02b2 0x2c15d87dd0006) (w 0x6e01288431016 0x202a01bc0891015 0xc741aa403f808e 0x214a023c25b00f2))) (q (q (w 0x1874432809d027a 0x105c51586bf0d66 0x1d7c023870b009e 0x36409c8071007e) (w 0x1260b1880b08de 0x1fb430e813d0139 0x13c20b8a2b0d7e 0x4e403880470e16)) (q (w 0x202c01f875f01b2 0xb543a5804902c6 0x9400d87c9006e 0x1f7400582bb1086) (w 0xfd43f6403f8006 0xfbc2c184f1143a 0x1d2c024803f0496 0xdc16a82c305a6)))) (q (q (q (w 0x210c012801b0f92 0x2c15d87dd0006 0x1fc3e4401b9016 0x210444187ff11a6) (w 0x16e400582bb0fba 0xd441740258036 0xb543a580431392 0xc405801b004a)) (q (w 0x2e00e800b0fba 0x191a00dc89f0851 0x27fc20980c70b12 0x10a400d839913c6) (w 0x3ec07a830b058e 0x964888a2a8037 0x1a1c13c8015075d 0xc2c1c684df0caa))) (q (q (w 0x9841d988b4802b 0x18fc36384f4806b 0x5d400a80350352 0xdcc1c384c10396) (w 0x1dc206843b0892 0x284451808f0446 0xcbc03380730422 0x9438582590a6e)) (q (w 0x3ec07a830b01fe 0x53c42080d9092e 0x20d4405801b0e96 0x12b407c875f0fea) (w 0x5600188430016 0xd2445a82350f5d 0x1acc33d866709be 0x23c3858a2b0d7e)))))) (q (q (q (q (q (w 0xaf42d3812d02ca 0xc2c00a82bb058a 0x210406c849701f6 0x202c00d874b029e) (w 0x3e43af87f5106a 0x5600188430016 0x1a40f181971599 0x41c24b8537040a)) (q (w 0x28aa012c14f01b2 0x20bc012870b118a 0x6c3a580150676 0x1fd440580f90ebe) (w 0x2c1858003106a 0xc22b88411086 0x541648212802b 0xc07f82610616))) (q (q (w 0xdf200ac8430016 0x15f40da829f045e 0xd606680ce804b 0x19c05481070116) (w 0x8c4385840d02ae 0x1acc1a38a2b0966 0x202c42184df0ce2 0x271c066823c806f)) (q (w 0x22b4265856303de 0x209428883fd001e 0x216442384ed086a 0xa640d681b31686) (w 0x19c01a8106801f 0x1acc515870b02ae 0xc0414c81b3001e 0x2104012882f006e)))) (q (q (q (w 0xb1c55e8a370ebe 0x1f2440588430016 0x1aa007c003002a 0xd606c814f0c52) (w 0xde385816106e1 0x1d7c42a86b31456 0x210c00580d9006a 0xc00a87c91016)) (q (w 0x20ba007c00f0e96 0x1f24001800f004a 0x7ec042400f802a 0x52c0a284e308d2) (w 0x33406e87f70116 0x13c4007402582ae 0x2cd41de40359016 0x1acc0c88aad0fe6))) (q (q (w 0x227436e403f8ce2 0x2fc07e40439456 0x11342aa838f04fa 0x19cc42b85bb11aa) (w 0x192c31186590d9a 0x2ab442e87f3166a 0x219442c8abd058e 0x18841684047807e)) (q (w 0x10d453988248093 0x1241c7844d09e6 0x216446086110026 0x26ec18d8121004a) (w 0xd2c11883450602 0xd402386bf0cf6 0x20d407f8015007e 0x10c38581570fea))))) (q (q (q (q (w 0x1d7c405800f058e 0x28dc4208003157a 0xfe42184ad0016 0x2c4a024c1bb12a5) (w 0x2dc224811911ce 0x124008843d04e6 0x944dd831b007e 0x20bc51b88410242)) (q (w 0xc04006834b0462 0x11c35f867b068a 0x1fd441a80ff006a 0x1c2c0ab80150f92) (w 0x202c00782c70086 0x210c0058abd0ebe 0x42012c4ad0006 0x12f43ec88e70d9e))) (q (q (w 0x1740298511149a 0xc04006802500d2 0x11c35f867b068a 0x15f4021870b02ae) (w 0x1d7c4208035105e 0x1fd41638abd146e 0x210c00180ff106a 0x12b440580150f92)) (q (w 0x2cba006c00b001e 0xf24125402580ba 0x95454783c6806b 0xc06c87e50b86) (w 0x11e19a8426807f 0xfa024c4970a6d 0x2c1a084ad006a 0x22c08888b2806b)))) (q (q (q (w 0x1e43fb8abb03de 0x11c024803500ee 0x1bf406c8629004a 0xb4021875f0e16) (w 0x543e488430006 0x2c00784ad1016 0xb8a016c00d0e96 0x13c20b8a2b0476)) (q (w 0x1a6c09c870b00e2 0x8ec1bd403f829e 0xe7c1b74049882e 0x1124248843d0d0a) (w 0x3045668069070e 0x4d409c8079032e 0x1c2c0b0801f01aa 0x15f401f875f0092))) (q (q (w 0x202c00a87c91086 0x36424b82bb001e 0x2c01682c91082 0xf7c001800d0e96) (w 0xc013880b001e 0x1b6415688e2801b 0x5cc2b08a7503de 0x16344438b4b1416)) (q (w 0x3e2ea87a30b7e 0x29d200ac87d024d 0x11bc18d89170602 0x17542df8ae7001e) (w 0x18440be8180801f 0x3d407d829303e6 0x245c0f585410d7e 0x3c4208479141e)))))))) (q (q (q (q (q (q (w 0xb1c00688350fea 0x7e00587c904c2 0x3d4184817902d9 0x245c2a085870d7e) (w 0x210423c8ac1141e 0x20d43e4801f001e 0x7e00582c7001a 0x18c0c2822b0431)) (q (w 0x2482013c22d0432 0x782016c02b0a7e 0x7ac2c38215046e 0x210423c8ac1122e) (w 0x7c1488027001e 0x16e400188350276 0x3e00582c7001a 0x7e23c84191231))) (q (q (w 0x2d2c2e3852f0635 0x17a2013c5d50b1a 0x26e4508403f953e 0xfc18d89d30a5e) (w 0xe3400f88410baa 0x202c00682e7105e 0x3c3af80f90f92 0x5e407b403f8016)) (q (w 0x7ac2a080f3046e 0x12616384790b6e 0x5cc25f86a103dd 0xc6c3428531153e) (w 0x15ec38a87e912da 0x13e2df85d50b1a 0xc0400b846f122d 0x124420804f004e)))) (q (q (q (w 0x3e43e4857b007e 0x1fd4163800f0ebe 0x3e005800d106a 0x125c2df80bb1621) (w 0x3d407d8b0c807f 0x1844024c3b10756 0x17bc1e084b30d7e 0x202c006800301fe)) (q (w 0x1d7c164800f0e96 0x122029c00b01f2 0xb24355867311aa 0x1ec1ea82288093) (w 0x53c1f786d90496 0x644bf405d81b2 0x2942a086b501f6 0x1c2c02e866908ea))) (q (q (w 0x17bc02480430562 0xc07f88350fea 0x3e43af82c91016 0x1d2c01f884100a6) (w 0x2c3e4800d001e 0xfe24b81368033 0x2c52024c18716a1 0xf41d7837309da)) (q (w 0x1684283804903a6 0x864226824f0aa6 0x1adc42d88591206 0x105c51586b50d66) (w 0x2c01f88410592 0x34173882f071a 0x64007874b1016 0x3c3a580d9006e))))) (q (q (q (q (w 0x1ec01a40378006 0x10c38580cb004a 0xc0a783390c52 0xfc42082c91016) (w 0x34007874b0032 0x87a012c00b006e 0x9ec4ac830502f2 0x19ec3088859068a)) (q (w 0xd616486bf0d66 0x216446a883f043d 0x2cd4338867312a2 0xac401a8323014a) (w 0xe9c22640358592 0xc8c259867110b2 0xe2c3b540438592 0xd2c2268233046e))) (q (q (w 0x1afc359867b10b2 0x98c03784750086 0xac401a85550ab2 0xb2401b80250ebe) (w 0x20d43fa803f1082 0x1d2c405800b001a 0x2e00e8019001e 0x5c4dc89d30635)) (q (w 0x15ec013804f0662 0xc0058192801b 0xbc465834e8007 0x12c49b82508017) (w 0x5e0bc81c8801f 0x13200cc4590e65 0x7648b81eb01de 0x963de84f10f85)))) (q (q (q (w 0x2012013c4510005 0x1dbc258403588aa 0xfe22c8712806f 0x7e400488e7119d) (w 0x10e2ed802b0672 0x1c0a007c15b001d 0x1edc487800f0802 0x3e07887cb0f7e)) (q (w 0x1f2c3db819d0e79 0x1aec00780c301e2 0x1794306400f8006 0x2452007c003001e) (w 0x12635d800309d2 0x3c025c75310ed 0x3e00184510006 0x180439e82ab121d))) (q (q (w 0x1aec2c180f10f7e 0xc35d89790006 0x124001404d801e 0x6341ee4049809a) (w 0x11e12c81d3008e 0x11e023805f00a9 0x1cfc31487050ff6 0xc5c5a1814c809b)) (q (w 0x137c11287d50602 0x28ac35984ed10ca 0xd4a027c02f0fae 0x1edc2bb804f009a) (w 0x160c300800301e2 0x17cc43a87d30fc2 0x3c00180490bb6 0x1f02007c00308a2)))))) (q (w 0x174c12184ed072e 0x1ee4032873d092e 0x3c3e2802f0f86 0xc49387bf0006) (w 0x93 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127008962355252),(1,2031669),(2,1876169),(3,17047003262),(4,14631420108),(5,16711598182),(6,140204713115831),(7,35187929186329),(8,9798992004),(10,13023815680191956729868),(11,270245117452034053),(12,139654687866904),(13,2576128492271235292022411834597405),(14,172881056634402422045825187721834712416260),(15,563003284433412125),(17,96768164429864),(18,1035937877672247337),(19,1843253),(21,1153061707037728927),(22,77078097784920105098338463),(23,2040039),(25,12953264180),(26,136904633532488),(27,871547268268462409306937507868),(28,140203236565127),(31,136899801104408),(32,10537312308),(33,77078208510426590473347220),(35,5152341173533450822191425027973160),(36,5192923323901267116198502393511961),(37,16710697024),(44,84121834545192),(45,110510113611816),(49,84121834528808),(50,21103644623548493796848774951978901529),(51,84122371432488),(52,1139536060319146121),(53,720660062952112168),(54,110511187370024),(62,9408947493956987871391),(64,8117504253867792375965),(67,95118829191208),(72,1031410636598706216),(73,97867541938228),(75,170158797070213365444500573038952633663494),(81,119860929085644),(100,66497856775239681491230772),(105,10000425012),(107,95116883034152),(111,10268876852),(112,1139547610896007344),(113,172884213733461341704850144222779237900313),(114,5699666615676275420150211790938132),(115,10000310324),(130,91270472073256),(134,1261030437598470149),(137,9150657026126594252839),(138,90169685377064),(139,623979815212817127169307402387),(141,15033639008),(142,103366039601204),(143,136901411913752),(148,12013690932),(149,563003285909848124),(159,1121479878420906008),(160,119995037618697406261731353),(169,4612122896730247340040),(175,1843255),(181,9408744807232529891380),(183,10335969332),(184,1843272),(193,106115557072948),(194,95118829854760),(196,90718635196456),(197,125905154768936),(202,125905155432500),(204,846774597487591476),(205,1026915284114505769),(211,103365100077108),(213,14021110831815758454861),(214,100617059360808),(215,6862981519123384008744),(216,127005338427432),(217,100616522227752),(218,127005875298344),(219,127004801294376),(222,9408879935012694573097),(223,126454038568984),(225,572017632325894206),(227,1031427681042202664),(229,792724804889280552),(230,96768164659240),(232,4686035995257544826909),(233,96768030212136),(234,136902620020760),(237,1000329907432573908221587611688),(238,90169886793780),(243,2576175538225075449395465035399212),(245,436899745752383536),(246,188023401308233),(247,12483674284),(250,170158797820741754382772532258128628187144),(251,4549793044062136929648817755679610385266180100),(252,1148554808070226079),(254,12819341489),(255,136902620020800),(261,127008962437172),(263,5054700644261083422740),(267,210015244132399),(269,274854727617041208801543684126),(276,74959267587871712539197585),(288,1026920777511256105),(289,11879702568),(293,14832746653),(294,1148544913673281576),(295,11879686184),(299,12953460776),(300,11879456808),(308,136902083084312),(309,12282388532),(310,12550823988),(311,103916399468596),(315,125906027847732),(320,1031424929914322984),(322,103914923008052),(323,1139531664957300788),(324,1135017615338299433),(326,139100905775156),(327,1139511322648936488),(332,12752183462),(337,127005875388582),(340,125906699190324),(341,136902150971549),(343,20937491029981659904123799625613516830),(344,68725987041340),(345,1040435979809603719),(347,1720444885033033783),(348,9408623198495705374772),(358,4612235513111626752041),(364,15033171992),(367,103915527053364),(368,139100905914420),(370,140200686051380),(371,140203236188200),(372,16912449560),(374,3579082721600297181204),(376,97868145918004),(377,76169411045731338307141684),(378,135252212572212),(380,124805576818740),(381,1139516820878950452),(383,138555176222816),(393,75264044977215658114842756),(395,9224493537627877703720),(400,140200686117036),(405,127005338173480),(409,140204712501300),(413,4685936905620382212137),(414,1107991073731543092),(415,876646),(417,16710893592),(422,1148557009912447198),(423,16710942744),(429,1026875694917255192),(432,12483698728),(433,84627611602420354080899078),(434,572025876515373109),(438,15369609380),(443,1139542110049198132),(447,990907380232396852),(448,74355911599816155940028456),(456,97868213100596),(457,9408879922918737567889),(458,32040334654432609967423492),(459,9445872502353861935279),(462,76473745600619275146928169),(464,113263121064070),(465,139103053660364),(468,16710893640),(469,1387141674270367780),(470,1148557006153965620),(478,15053020595190753755202),(489,23623114829),(491,46527401868423886509600200790663962644),(492,125909249327237),(493,4685936918815461417022),(494,1107986125325435039),(495,136354877481001),(497,1139541562978214096),(499,81922609283096),(507,4685936905620382269500),(508,6913040408),(511,77078245480464937515466886),(512,436889297707237393),(514,9408911459111648346271),(516,900825485503406144),(517,63475837256996001871011892),(526,136901949841460),(528,4686022490508124348489),(529,628949710769570595687635623989),(534,1035933472310951977),(537,1026920777511411766),(540,1144049557564457012),(544,103366039478324),(557,74961665948359411211894932),(560,572025876515356703),(565,9408979010358151995444),(579,1139540462795194525),(584,124809335308436),(607,15436906723),(616,633901773380099974109601497140),(621,68725987041350),(623,1860056472005189694),(626,130857387475110),(628,2089209),(629,4095636594410358423596),(641,1720444884832018511),(644,563017030409396301),(645,4612140932571649646633),(653,138555176222744),(655,4686035980413466648593),(714,1134989028707237940),(716,140200014676020),(724,103366039642164),(727,1153060607593136180),(734,228706807980061),(735,17114833101),(736,136354542166057),(742,15369019444),(745,1153060607593136285),(747,314470321470415540720478142508),(750,17114800321),(753,123708011438132),(759,140202430685341),(767,572024229395660862),(769,1787965337157812228),(770,1823994134176776196),(771,12617670708),(772,125909249400884),(773,716158662348005428),(775,1139548709937668268),(777,136352864862305),(788,100615985537171),(789,3514649),(790,3547417),(791,3318043),(793,109961767223368),(794,21103644608692004141345673642869235737),(796,1787965337627574276),(797,479135186863242091029519513687367696400390),(801,139101174472756),(804,1783483730447679532),(806,1819512527466643500),(807,1842030525603495980),(808,1135033565237018748),(811,1126035161940942995),(814,15385147560757058314260),(818,3449175),(820,14942340130748496445506),(821,122113314269300151913193513),(829,3547457),(837,13490372680),(838,15237560094622271291418),(849,3514711),(854,10604445751),(860,125907236134964),(861,17181909175),(865,3416421),(875,1135044010731929724),(876,136354073264332),(880,9408969986661927780404),(882,548888),(888,119996218070693340279676946),(899,900799093062967305),(908,136904499298328),(912,1153060608666992797),(918,224854557270020),(923,1040432131183337631),(937,16711688264),(945,125909249663172),(949,262470492037476332793191841836),(952,139104932593728),(960,1026930673116053545),(978,104465886683271),(979,106115154288692),(984,38388006954217349629517860),(985,1153060606586519697),(988,1491011),(995,14905541226988472623148),(1014,572025878663102526),(1016,1153061706232332447),(1019,136349240836228),(1035,15034032224),(1061,136905774383158),(1065,210015244755006),(1068,3383639),(1069,3416445),(1074,3383679),(1084,1253448),(1085,589848),(1088,572025876515250217),(1093,3137889),(1099,8523301086194899755143),(1100,105563384512576),(1101,3514721),(1104,3579028674008131797040),(1110,139103590695076),(1112,571992890830938150),(1115,86321931657268),(1120,1441221704109383721),(1125,126456051843097),(1128,3137879),(1131,1135033563357347881),(1134,210015244476478),(1139,125908712800453),(1154,9445881522749001416924),(1158,1711437685778513980),(1159,12215107609),(1162,139650191573017),(1163,436899745752399932),(1167,1711436584052072507),(1168,9408947493956786569375),(1171,136901412061238),(1178,74357719596934551949320338),(1181,9445868003702573760684),(1185,138550679928857),(1192,14610298737421724516418),(1194,1002769214664167623753611198530),(1195,141303955308668),(1203,3449113),(1227,1108016912255041711),(1239,9298059818841827450941),(1246,16912687228),(1247,140203236565190),(1255,136354743509033),(1265,572024227247931452),(1267,4686022469615054446621),(1268,136352864444457),(1272,9335115471767049961629),(1276,136354877710377),(1278,136354073288905),(1279,176480139878479),(1281,572025878663102524),(1286,1441221704109490231),(1287,193522435891229),(1292,1035953271506206761),(1294,572024230268117084),(1295,210015244755054),(1301,193520556646417),(1303,77078319199902630703136940),(1307,572025878662783005),(1312,120960977502356),(1316,9408843892471176093750),(1318,129757876101316),(1320,16980582646),(1329,1108012517094449353),(1330,1148544913740783817),(1334,2801731),(1335,139104933044453),(1339,1139548160517439645),(1346,16980582629),(1350,572017632325795902),(1354,1010196854899879905402200621122),(1355,1153061706232357023),(1359,140204712960220),(1362,14905446628856040955950),(1373,105015642783903),(1376,563017030140698653),(1379,100617059352735),(1382,139103724937380),(1387,16712122561),(1388,16711688375),(1391,37781330178397317089099784),(1396,1139548160047980764),(1407,4686035998006323879967),(1414,1365185175439622160390),(1416,16644292663),(1417,136354743263273),(1420,16644292633),(1421,105563317338167),(1424,15089733919008555704326),(1425,69219120722229034256801932),(1427,27717591122),(1433,7748194942240954521428800699899948),(1436,512560070679870683213390626860),(1442,122406432757867286043369478),(1444,900819987944882217),(1446,1035953265466482729),(1447,126459138613289),(1448,136354743509065),(1449,1026904284836995096),(1452,109963377180697),(1453,210015244214327),(1455,16644841496),(1459,140204712960188),(1465,1144039658134233161),(1468,139646433271849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd34482852f0745 0x243a026c5bf0ae6 0x1f342df804d1492 0x3c400187cb0092) (w 0xac407189268093 0x1f1401787c30f72 0x13600782c90006 0x1f143dc80e507ad)) (q (w 0x40434081f6809f 0x13c029c0c51642 0x11d439e890f0bde 0x136c09580ef003e) (w 0x1f3422a87bd071a 0x1f1402482c9009a 0x3c07887bf0f86 0x9c001802f0f72))) (q (q (w 0x232a013c0030d76 0x38a024c003005e 0x1efc493838d09b6 0x250c3dc80f10f8a) (w 0xc01385e50be2 0x176c48a8049001e 0x11a024c003004e 0x1c343b081510c52)) (q (w 0x11e3a6840101da 0x18ec10b88d103d9 0x19c43598aa50692 0x76c26f83db07ee) (w 0x3bc05e80c50c0a 0x11544068065008e 0xbfc41888390ff2 0x17942ed800f005e)))) (q (q (q (w 0x1242bb80270be2 0x4c18b40478006 0x76c14e86050ad2 0x3bc18080eb009b) (w 0xbc3f7882b06ca 0x29b4599404f8aee 0x19540f8885910ca 0x9c40d6827d03de)) (q (w 0x15614e829904be 0x7bc0c2802103a5 0x6b418b844906c2 0xa642b4856f04e2) (w 0xc0402a80b9053a 0x136c1b2846f08ea 0x160c16485771406 0x124023804f071a))) (q (q (w 0x25a010c003001e 0xc3c18381db168a 0xfda02ac2c907ee 0x154062860503b6) (w 0x1f9c40a80eb01de 0x9c2f8804f0042 0xb2400180490aee 0xd2010c047001e)) (q (w 0x3bc026404f805e 0x115440387e301d6 0xc02480210aee 0x3c02383650602) (w 0xf408a870e8043 0x20f43fe81f50802 0xe340958475000e 0x4ac23a80530592))))) (q (q (q (q (w 0x203c1c684db01de 0x20cc41e82c908aa 0x844ab87fd103a 0x3c01385db0be2) (w 0xa003c003005e 0x13c4003400b8016 0x204a005c00b001f 0x13c001402188a2)) (q (w 0x1ef40028240804f 0x1c005802701e2 0x13bc00288108017 0x1d8a013c4511002) (w 0x20a201ec00911ce 0x13a4023c80f000a 0x15dc56b87d68093 0x136001802f0016))) (q (q (w 0x30c163863505d9 0x78c1ce8b4c80a7 0x1d242f284970ba6 0x1fbc415804d00a6) (w 0x14e001802f000e 0xef430289ff0cd5 0x5c39680eb00ab 0x108c164847508e2)) (q (w 0x1c07780531062 0xbc41587ef0b72 0xbc010804d0006 0xc01780350006) (w 0x1c8417b839c806b 0x144400185e5092e 0x176007803480a7 0x143ea84ef000d)))) (q (q (q (w 0x1743a987d1006a 0x5c00e405f8006 0x7616380eb0c6a 0x115440180530e85) (w 0x1ec2029c003000e 0xe541de81770a46 0x11d439686050c9a 0x3ac077830f060e)) (q (w 0xd9450182b1002e 0x152032c80d0592 0x3ac07784750e5a 0xb2450182b1002e) (w 0xd42778052802f 0x1c02f801d00ba 0x741448064803b 0x17401a8007002e))) (q (q (w 0x13bc3f5401780be 0x201a00ec7e3000a 0x1c00e801708aa 0x9c001805d006a) (w 0xc003803500ba 0x1c278804c802f 0xd65918008803b 0x76001801d0095)) (q (w 0x1d2405c824b0921 0x20c40ba815315be 0xf447385bf06da 0xce40fc802b0012) (w 0x20cc2ed801d0016 0xc017881f002e 0xf4076875c807b 0xc017800700a2)))))) (q (q (q (q (q (w 0x1c278800709e6 0xc0178020807b 0x11a007c00f007a 0x3c027800709de) (w 0x16f200bc003002e 0x1e02010c0c30cba 0x92c02780b90086 0x203400380210e86)) (q (w 0xce40fc80090b7e 0x5c2ed84550056 0xf600780030016 0x10ac03d80350f01) (w 0x92c01e81f50e0e 0x16fc40680210e86 0xac0fc800907a2 0x7402780070672))) (q (q (w 0x176c22a87e3100e 0x3c001800b002e 0x3c07f84550c66 0x9c003400b8006) (w 0x2c001800f009e 0x2e001834f000f 0x146a007ca6f0afd 0xaac388800f146e)) (q (w 0x1c00184590e3a 0x5e2f98268801f 0x1c6200ec0070006 0x6400e800f09da) (w 0x3e003800b0006 0x98413e8b0d0755 0x90c1cb8b52803b 0x116438884970ba6)))) (q (q (q (w 0x72010c0070006 0x195401087310592 0x6c26f80f501f6 0x1ccc35d871b0616) (w 0xc37284590e56 0x6e003800f0016 0xc2f280070a35 0x3ec32a801c8043)) (q (w 0xb2418584df01ea 0x47c003838d003e 0xc00c80070006 0x2c007801b0042) (w 0x19a40ed401d800e 0x6ac281885308e2 0x216c35986f7121a 0x1b9434f88590d46))) (q (q (w 0x1c00185770592 0x25540ed40278b06 0x7b41fb8a030842 0x1cac39980270b06) (w 0xb2400e857708b2 0xc372801b0042 0x2e003800f0016 0x3e22c86bb0e35)) (q (w 0x1c01f80f9002e 0x1ab400740178006 0x3e001800708b2 0x11643898aff0e61) (w 0xc003800f0bca 0x2c00b80030032 0x13c41a7400b800e 0x2e00580070006))))) (q (q (q (q (w 0x2a007c4f10e51 0x1c9a005c00309d2 0x21ea00bc723000a 0x1c1a180070016) (w 0x6b414d40038006 0x2e24983a2800f 0x6653285350809 0x6e00c85ef0011)) (q (w 0x42a00ec4751529 0x10dc2c2868d01d6 0x9e229811a8043 0xc0c582f91159) (w 0xc1468a768057 0xc06f802a806b 0x157429689348057 0xa344f8814f0192))) (q (q (w 0xf60018035092e 0x1afc275867b1181 0x12c41f782cb057e 0x11bc00589170386) (w 0x44c2a98b26807f 0x22c44f1852d0ce2 0xc2c15d82e1141a 0xafc59c40438006)) (q (w 0x7bc23b84730596 0x16442ff89e30db2 0x10c2da85810b1e 0xe0c01e874b007e) (w 0x12f40008acd149a 0x3fc372882f0ebe 0xcfc07c830b0a22 0xc01588790676)))) (q (q (q (w 0xc10583de8003 0x21e422c80010f92 0x2a5c3af40018056 0x1f24170800b01f2) (w 0x16642ea8b67153e 0x406f84591086 0x1f72000c0270006 0xcc4de80010ee2)) (q (w 0x77400840018006 0x400286128057 0x107c29983e2807b 0x159c2c784d111ce) (w 0x14442f58ae90b5e 0x210401e88190916 0x6cc2ca403d8006 0x9ac0e382810702))) (q (q (w 0x250c001818b0aee 0x601e80010e62 0xf7401fc4470d71 0xbc00288d68087) (w 0xf2000c001007a 0xbf2000c001150a 0x9b400180910c12 0x37c17c81a70126)) (q (w 0xf60c580010b36 0x1cba023c72f0006 0xc023804b8066 0x136001860a808f) (w 0x1d2c00180df0452 0x1d7c385889b141e 0x3e415b851f0dee 0x11c01387dd0002))))))) (q (q (q (q (q (q (w 0x9e001804b0e5e 0x74c01883e70055 0x62c12b85cd039a 0xcc01e402b8006) (w 0x6541ec403d8006 0x13437040478006 0x15e41ff80470fee 0x12f44df8039037a)) (q (w 0x37c14884f1105e 0x1d7c421880b0066 0xf4001845701f2 0x1c72013c72f004e) (w 0x34c049402b8056 0x3c401340398252 0xe60018038804f 0x7342e680310021))) (q (q (w 0x7f43d2403183a6 0xf60d981cd020a 0x71c01c82770022 0x11e001826b0316) (w 0x62c01c82570061 0xf43fb40318006 0x62c0e3803904ee 0xc01387c904d6)) (q (w 0xc2f18b18807b 0x202c278803c8097 0x1f24105882f000a 0xfda013c003004e) (w 0x62c15482bb0616 0x1154391802f0e52 0xf6001802708b2 0x1c6c01e84e90e65)))) (q (q (q (w 0x6ba01ec02708b2 0xc16f826f0486 0xf6078803c80a3 0xe3400f80510e79) (w 0xf43e187bd0f7e 0xaa42e684510022 0x40c584550072 0xe60018027005e)) (q (w 0xbc22c800f10f5 0x3e0788039004e 0x1f0c01c80051691 0x3e013802f001e) (w 0x13c401384590055 0x3c1a7800503aa 0x7fa015c0f1004e 0x1f0c002803109e2))) (q (q (w 0xac01387b7005e 0x10419e400f801e 0xe3400f87110057 0x426080170e52) (w 0x15dc56c8459005e 0x5e001800f004e 0x1072015c0030055 0xac4d789e30602)) (q (w 0x166c26080490b06 0x3c2bb800515b2 0x13c40018001004e 0x1d72000c00f008e) (w 0x3b417a833d0086 0x2b6401780170002 0xc00780270aee 0x421681fe8003))))) (q (q (q (q (w 0xbc0028ad9008e 0x2aea000c027001e 0x1d6c20e833d007e 0x2b6422882d901da) (w 0x400780270aee 0x18400840018006 0xc049400580ae 0x5e001811c801f)) (q (w 0x662013c0030305 0xc0d3402b8006 0xe600180408063 0x39a01ec00301a5) (w 0xc094403f8006 0x10e001826a8083 0xa12023c00304d9 0xc32140498006))) (q (q (w 0x14e001828c80a3 0xbc202ac00305c9 0xc17940578006 0x17e00182e080bb) (w 0xbea030c0030dc1 0xc19940658006 0x1c6001837680df 0x1102039c0030721)) (q (w 0xc1d640778006 0x1ee001816e80f3 0x11aa03fc0030871 0xc15c40838006) (w 0x22600185a8810b 0x181a045c0030815 0xc1f3408d8006 0x246001837e811f)))) (q (q (q (w 0x1e9a049c003050d 0xc06f40958006 0x26600188b6812f 0x622019c0030065) (w 0xc043409b8006 0x276001816a810f 0x35a04fc003051d 0xc0d740a18006)) (q (w 0xe001835a814b 0x2102053c04703dd 0xb44fe40a985fe 0x42016c3390af6) (w 0x4203bc08d00ee 0x3a01ec03d007e 0x1da007c03f0136 0xa640d681b300be))) (q (q (w 0x1de021809f1576 0x27e259888b16b5 0x14412b85ed06ad 0xc604d803080a3) (w 0x23e046808f0022 0x234008803f0061 0xfe00088248063 0x2363a5847903a1)) (q (w 0x3c401fc3f9007d 0x7bc02380888137 0x22619580a100be 0x139427583ef0741) (w 0x8440d8852d0472 0x17c04f8a8d1142 0x23c40584170576 0x1a402c806d0e16)))))) (q (q (q (q (q (w 0x1f74417830b0112 0xba439780010136 0x284053807280bf 0x28ac38540698656) (w 0x234034806710f2 0x20bc15b86f71136 0x26c02f872f0fba 0x6d4151405f81e2)) (q (w 0x10c01f882f00cf 0x2b1a01fc05f0f92 0x6cc14c4069835a 0x1f2403b8b1880db) (w 0xfc02f884100ef 0x15841da808a8113 0x24ec011899700b6 0x6b402180570b36))) (q (q (w 0x280c22e80010486 0xe403980170576 0x1f24560874b0086 0x166c2c185f70fba) (w 0x17c01f80ff0112 0x1240e640238b72 0x1ecc070831300e2 0x103437d85b304b2)) (q (w 0x12c42598a2b08de 0x3c39484df0d66 0x158c22c830b10f6 0x17943b8855d0ac2) (w 0xba4000802f14a2 0x4fa01fc0f10046 0xbc36b404988b2 0x13b45ac405f8002)))) (q (q (q (w 0x15dc42584550f82 0x124000805f14a2 0x1c9a01fc023007e 0x1260178459037e) (w 0x102202fc0230002 0x1c63ea87d708aa 0x1ef202fc0f100bd 0x212c3e0808989da)) (q (w 0x1f02045c0010aee 0x401c85b900fe 0x1fc04487c2811b 0x22c04680390b72) (w 0x7a044c455005e 0x207c3a38803071a 0x13b43a4408b8002 0x2240458ac10e86))) (q (q (w 0x1c42c1802f08aa 0xfc0118001005e 0x115c4f4402380be 0x8c3978001104a) (w 0xdc3788950807f 0x44e7403787a6 0xb2c31a81ea80bf 0xc1c3244071846e)) (q (w 0x298c0514089861e 0xd42488a410a2e 0x66c30780290122 0x14c01584970afa) (w 0x22014c0010086 0x15942b38a6308b6 0xa428c8487006a 0xa62be8053092e))))) (q (q (q (q (w 0xda01ac58b13cd 0x21944b3889b11ba 0x19c433a867913fe 0x3ac01a86491182) (w 0x504038808900e2 0x20ba01ac8350fea 0xe407f805f0052 0x1f2422e80350e96)) (q (w 0x3c43ee80ff1082 0x1312014c023007e 0x1134022855706c6 0x12cc1f881750c06) (w 0xac32480ef01d6 0x1b0c332889b0ed6 0xaec160859d0c5a 0x1bcc37a86f708e2))) (q (q (w 0x214c3f689e30df2 0xae2c182cd0a12 0x79c25880210d65 0x4c31c40218bae) (w 0x20bc159801101de 0x14243fa8a1f0042 0x3c43e48043059a 0x42c188251582)) (q (w 0x4444b882e8043 0x104400984ef0e16 0x12c42598605003a 0x1bdc44d80ef01d6) (w 0x193c31786290042 0xc1c3e3875f0c92 0x1fd401583010622 0x1f2402182cd106a)))) (q (q (q (w 0x2b043a5803901e2 0x41d28583104a 0x4412888113d2 0xa4011803f0fba) (w 0x7600080490027 0x86000802f0ca1 0xbc2f286bb0049 0x7422a80f10042)) (q (w 0x92010c0130046 0x13c43a4402581e2 0xa62c18ac10e86 0x15dc014803900fd) (w 0x16e400e8455004a 0x84009802f0046 0x4c01780231432 0x3c439740138002))) (q (q (w 0x1114032401d8066 0x743e488410126 0xcc39740218026 0x7600e80128047) (w 0x3b415282d70435 0x11e45018a1d0fda 0x20d43e480950e96 0x842c1801d0046)) (q (w 0xd3a00ec0130682 0x1d4c1a0800309da 0x4c00e80f10002 0x15dc219884a8007) (w 0xc3a9800115ae 0xea2001c013003a 0xbc409881109da 0xc40c80010006)))))))) (q (q (q (q (q (w 0x1ca009c4530007 0xa00ec04300d2 0x86000882508a2 0x1cba011c04300cd) (w 0x57c03b40138026 0x9600184ad0152 0x1d2a014c0f10025 0xaec16780170072)) (q (w 0x15c08b807a802f 0x3c018803d0022 0x2e410781ca8057 0x2aec02e8087049e) (w 0xac0d9806d0602 0x5c230875f003a 0x166c01487c90086 0x5e00980250682))) (q (q (w 0x4c00b804b0fb9 0xc01085c10006 0x20a001c00308a2 0x1fc40058009094a) (w 0x2e2df85d500de 0x53c04c804d00d5 0x5e04d87c88027 0x7600880610cad)) (q (w 0x15ec0218337000d 0x15ec01e801c800f 0x740d9829e803b 0x15ec021800f00e6) (w 0x5c4218007800e 0xc1a084d5097e 0x104015400f8002 0x4603180590022)))) (q (q (q (w 0x1cbc3e480131621 0x50c0db803a8027 0x7c083802b0712 0x2840f7804700fa) (w 0x2c42080110656 0x14a439780970af2 0xd04007882f1086 0x2c4400180130e96)) (q (w 0x2e3e480f10f92 0x460058b5f1031 0x3c417824d1631 0x4400588191086) (w 0x1c419400b8006 0x8c0008003097e 0x2e0058341001e 0x3e0178b731065))) (q (q (w 0x203c00080030016 0x13a4001800b08aa 0xc421400b8016 0x2c6c00588988023) (w 0xc82009c00b0f6e 0x5e1ab805b0142 0xcc391809d011e 0xc200ec2570bc2)) (q (w 0x95c2f0809d002e 0x44009801d16b2 0x5e03c80508027 0xc200ec00116a1) (w 0x7940138087014a 0x5c00e882f145e 0x4400587dd04ae 0x1a009c0130002))))) (q (q (q (q (w 0x4c17384bf00aa 0x1f82003c0010022 0xc005800709d2 0x4622a80068017) (w 0x4001800f000d 0x17740018011101e 0x13bc003c00b000e 0x1c5bc88288017)) (q (w 0x202007c0010006 0x2141258379084a 0x10c39b80190036 0x3442040118672) (w 0x3b443d400d88aa 0x209400889f88027 0x1d7c000800708aa 0x4600784550026))) (q (q (w 0x4e003823b03d5 0xde41db8389003d 0x14a41c989210012 0x1d40848014802f) (w 0x141e8807b0962 0xe4c00b89210012 0x1c2c005882f0a52 0x3ac37886150026)) (q (w 0x3b43af850b0fea 0x11544128479059e 0x160008007021a 0x247c1a582af0689) (w 0x189c315885b0cf2 0x1d7c19c802d000a 0x11e4167850b01da 0x20d441280110e96)))) (q (q (w 0x21ec2bd829108aa 0xc003800f001a 0x1f72001c68b0002 0x205a002c45500aa) (w 0x3c34580050006 0x202c3c0804e8007 0x5c400080070006 0x45a780068007)) (w 0x2c4c0034005805e 0x180050002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  intro h11 h16 h28 h43 h44 h47 h52 h58 h59 h60 h64 h81 h92 h106 h107 h108 h120 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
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
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4105,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R u101 Z1996 101),Z3321⟩,⟨Z293,(R (R Z1314 u28 28) u58 58),Z2358,Z3641⟩,⟨(R u11 Z567 11),Z1553,(R u101 (R u85 Z2742 85) 101),Z3900⟩,⟨Z906,Z1754,Z3105,Z4017⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z2046,Z3424⟩,⟨Z400,(R (R Z1392 u75 75) u92 92),Z2417,Z3719⟩,⟨Z671,Z1583,Z2806,Z3927⟩,⟨Z941,(R Z1813 u107 107),(R (R Z3180 u58 58) u64 64),Z4036⟩⟩,⟨⟨⟨Z151,(R Z4165 u60 60),Z151,Z151⟩,Z1214,(R u108 (R u106 Z2145 106) 108),Z3510⟩,⟨Z470,Z1504,Z2541,Z3773⟩,⟨Z753,Z1606,(R u120 Z2894 120),Z3948⟩,⟨Z989,(R u101 Z1890 101),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4057⟩⟩,⟨⟨Z180,(R u57 Z1239 57),(R u37 Z2281 37),Z3574⟩,⟨Z502,Z1533,(R Z2641 u116 116),Z3868⟩,⟨Z814,Z1659,(R u121 Z2937 121),Z3979⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u120 Z3299 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4109,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R u101 Z2000 101),Z3328⟩,⟨(R Z326 u5 5),(R (R Z1337 u92 92) u122 122),(R u106 Z2366 106),Z3653⟩,⟨Z618,Z1558,Z2770,Z3909⟩,⟨Z923,Z1765,(R u57 Z3117 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R u120 Z2051 120),Z3434⟩,⟨Z404,Z1470,(R Z2429 u107 107),Z3739⟩,⟨Z698,Z1587,(R u120 Z2837 120),Z3933⟩,⟨Z959,(R u52 Z1828 52),Z3193,Z4042⟩⟩,⟨⟨Z157,(R u120 Z1218 120),(R (R u106 Z2168 106) u122 122),Z3521⟩,⟨(R Z481 u42 42),Z1513,Z2577,Z3810⟩,⟨(R Z773 u75 75),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 (R Z2907 u116 116) 120),Z3954⟩,⟨Z1016,(R u101 Z1895 101),Z3259,(R Z4062 u60 60)⟩⟩,⟨⟨Z185,Z1256,(R u101 Z2317 101),Z3591⟩,⟨Z506,Z1539,(R Z2645 u116 116),Z3876⟩,⟨Z822,(R u37 (R u1 Z1678 1) 37),(R u121 Z2941 121),Z3985⟩,⟨(R u85 Z1066 85),(R u101 Z1939 101),Z3303,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4133,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1129,Z2020,Z3339⟩,⟨Z343,Z1341,Z2370,Z3665⟩,⟨Z647,Z1563,(R u120 Z2790 120),Z3918⟩,⟨Z927,(R u43 Z1782 43),(R u121 Z3138 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4152,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u120 Z2057 120),Z3449⟩,⟨(R u11 (R u1 Z421 1) 11),(R u85 Z1487 85),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3756⟩,⟨Z709,Z1592,(R u120 Z2841 120),Z3938⟩,⟨Z969,(R u108 Z1853 108),(R Z3206 u122 122),(R Z4047 u60 60)⟩⟩,⟨⟨Z161,Z1222,(R u108 (R u106 Z2261 106) 108),Z3551⟩,⟨(R u106 Z492 106),Z1517,(R Z2592 u122 122),Z3824⟩,⟨Z805,Z1646,(R u120 (R Z2911 u116 116) 120),Z3963⟩,⟨(R (R Z1040 u92 92) u116 116),Z1905,Z3263,Z4067⟩⟩,⟨⟨Z247,(R u121 Z1274 121),Z2332,Z3614⟩,⟨(R u43 (R u11 Z522 11) 43),Z1543,(R u52 Z2657 52),Z3881⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R u121 Z2945 121) u122 122),Z3999⟩,⟨Z1076,(R u37 Z1959 37),(R u120 Z3307 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4138 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),(R Z2034 u56 56),Z3385⟩,⟨Z372,(R (R Z1388 u75 75) u92 92),Z2379,Z3684⟩,⟨Z657,Z1574,(R u120 Z2794 120),Z3923⟩,⟨(R Z931 u81 81),Z1797,Z3155,Z4032⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,(R u57 (R u43 Z2080 43) 57),Z3495⟩,⟨Z459,Z1496,Z2485,Z3761⟩,⟨Z723,Z1598,Z2858,Z3943⟩,⟨Z980,(R u37 Z1878 37),Z3211,Z4051⟩⟩,⟨⟨Z175,(R u120 Z1227 120),(R u108 (R u106 Z2265 106) 108),Z3566⟩,⟨(R u106 Z498 106),Z1527,(R Z2620 u59 59),Z3835⟩,⟨Z809,(R Z1655 u92 92),(R u57 Z2928 57),Z3969⟩,⟨(R u21 Z1046 21),(R u37 Z1911 37),Z3294,Z4073⟩⟩,⟨⟨Z287,(R Z1309 u28 28),Z2345,Z3618⟩,⟨(R u43 (R u11 Z531 11) 43),Z1548,(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨Z897,(R u106 Z1749 106),(R u121 Z3036 121),Z4006⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),Z3317,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4106,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),(R u101 Z1997 101),Z3322⟩,⟨(R Z296 u69 69),Z1319,(R u106 Z2361 106),Z3645⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1554,(R u101 (R u85 Z2745 85) 101),Z3902⟩,⟨Z920,(R u106 Z1755 106),(R u57 Z3106 57),Z4018⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u120 Z2047 120),Z3425⟩,⟨Z401,(R Z1393 u75 75),Z2418,Z3722⟩,⟨Z678,Z1584,Z2823,Z3928⟩,⟨Z944,(R Z1817 u107 107),(R (R Z3181 u58 58) u64 64),Z4037⟩⟩,⟨⟨⟨Z152,(R Z4166 u60 60),Z152,Z152⟩,(R u120 Z1215 120),(R u108 (R u106 Z2154 106) 108),Z3515⟩,⟨Z471,Z1507,(R u52 Z2554 52),Z3776⟩,⟨Z759,(R (R Z1628 u28 28) u64 64),(R u120 Z2899 120),Z3949⟩,⟨Z990,(R u101 Z1891 101),Z3241,Z4058⟩⟩,⟨⟨Z181,(R u57 Z1242 57),(R Z2299 u47 47),Z3575⟩,⟨(R u106 Z503 106),Z1536,(R Z2642 u116 116),Z3873⟩,⟨Z815,(R u37 (R u1 Z1666 1) 37),(R u121 Z2938 121),Z3980⟩,⟨(R u85 Z1060 85),(R u101 Z1935 101),Z3300,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4111 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),Z2009,Z3331⟩,⟨Z331,(R (R Z1338 u92 92) u122 122),(R u106 Z2367 106),Z3654⟩,⟨(R Z639 u5 5),Z1560,Z2771,(R Z3915 u60 60)⟩,⟨Z924,(R u43 Z1770 43),(R u57 Z3118 57),Z4022⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u85 Z1170 85),(R u120 Z2053 120),Z3437⟩,⟨Z405,(R u85 Z1475 85),(R Z2430 u107 107),Z3742⟩,⟨Z699,Z1588,(R u120 Z2838 120),Z3934⟩,⟨Z962,(R u52 Z1834 52),Z3198,Z4043⟩⟩,⟨⟨Z158,Z1219,(R u43 (R u11 Z2185 11) 43),Z3522⟩,⟨Z488,Z1514,(R (R Z2588 u116 116) u122 122),Z3816⟩,⟨(R Z775 u75 75),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u120 (R Z2908 u116 116) 120),(R Z3958 u60 60)⟩,⟨(R Z1036 u92 92),(R u101 Z1896 101),Z3260,Z4063⟩⟩,⟨⟨Z186,(R u121 Z1265 121),(R u101 Z2320 101),Z3608⟩,⟨(R u43 (R u11 Z516 11) 43),Z1540,Z2646,Z3878⟩,⟨Z825,(R u101 (R u65 Z1692 65) 101),(R u121 Z2942 121),Z3987⟩,⟨(R u85 Z1068 85),(R u101 Z1941 101),(R u120 Z3304 120),Z4087⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u21 Z1130 21),Z2022,Z3341⟩,⟨Z344,(R u11 Z1358 11),(R u106 Z2372 106),Z3666⟩,⟨Z648,Z1566,(R u120 Z2791 120),Z3919⟩,⟨Z928,(R u43 Z1783 43),(R u121 Z3143 121),Z4028⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,Z2059,Z3452⟩,⟨(R u65 Z437 65),(R u85 Z1488 85),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3758⟩,⟨Z719,Z1595,(R u120 Z2842 120),Z3939⟩,⟨Z970,(R u108 Z1855 108),(R Z3207 u122 122),Z4048⟩⟩,⟨⟨Z172,(R u120 Z1223 120),(R u108 (R u106 Z2262 106) 108),Z3560⟩,⟨(R u106 Z495 106),Z1518,(R (R Z2593 u116 116) u122 122),Z3825⟩,⟨Z806,Z1647,(R u57 Z2924 57),Z3964⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1907 37),Z3291,Z4070⟩⟩,⟨⟨Z259,(R u121 Z1277 121),Z2333,Z3615⟩,⟨(R u43 (R u11 Z525 11) 43),Z1544,(R u52 Z2663 52),Z3882⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R u121 Z3026 121),Z4001⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),(R u120 Z3308 120),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4139,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u120 Z2043 120),Z3395⟩,⟨(R Z374 u16 16),(R Z1389 u92 92),Z2411,Z3689⟩,⟨(R Z668 u69 69),Z1579,(R u120 Z2795 120),Z3924⟩,⟨(R Z932 u81 81),Z1798,Z3158,Z4033⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4159,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1199,(R u121 (R u106 Z2096 106) 121),Z3500⟩,⟨Z460,Z1500,Z2511,Z3762⟩,⟨Z724,Z1599,(R u120 Z2887 120),Z3944⟩,⟨Z982,(R u37 Z1879 37),(R (R (R Z3232 u47 47) u59 59) u64 64),Z4052⟩⟩,⟨⟨Z177,(R u120 Z1228 120),(R u108 Z2266 108),Z3569⟩,⟨Z499,Z1529,Z2636,Z3854⟩,⟨Z811,Z1656,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3972⟩,⟨(R u21 Z1049 21),(R u37 Z1913 37),(R u120 Z3295 120),Z4074⟩⟩,⟨⟨Z288,(R (R Z1310 u28 28) u58 58),(R Z2351 u42 42),Z3619⟩,⟨(R u43 (R u11 Z532 11) 43),Z1549,(R u37 (R u21 Z2719 21) 37),Z3895⟩,⟨Z898,Z1750,(R u121 Z3038 121),(R Z4011 u60 60)⟩,⟨(R u85 Z1103 85),(R u101 Z1986 101),Z3318,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u101 Z1998 101),Z3325⟩,⟨(R Z298 u69 69),Z1331,(R u106 Z2362 106),Z3649⟩,⟨(R u108 Z609 108),Z1556,(R u101 (R u85 Z2746 85) 101),Z3903⟩,⟨Z921,(R u106 Z1758 106),(R u57 Z3111 57),Z4019⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4145 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R u120 Z2049 120),Z3432⟩,⟨Z402,(R u21 Z1449 21),Z2424,Z3724⟩,⟨(R Z694 u16 16),Z1585,Z2824,Z3931⟩,⟨Z945,Z1818,(R (R Z3184 u58 58) u64 64),Z4038⟩⟩,⟨⟨⟨Z155,Z4167,Z155,Z155⟩,Z1216,(R u108 (R u106 Z2156 106) 108),Z3517⟩,⟨Z473,Z1511,(R Z2566 u58 58),Z3786⟩,⟨(R Z771 u75 75),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 Z2900 120),Z3952⟩,⟨(R u52 Z1008 52),(R u101 Z1892 101),Z3247,Z4059⟩⟩,⟨⟨Z183,(R u57 Z1245 57),(R u101 Z2304 101),Z3578⟩,⟨(R u106 Z504 106),Z1537,(R Z2643 u116 116),Z3874⟩,⟨Z819,(R u37 (R u1 Z1672 1) 37),(R u121 Z2939 121),Z3981⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),(R u120 Z3301 120),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),Z2011,Z3333⟩,⟨Z334,(R Z1339 u122 122),(R u106 Z2368 106),Z3661⟩,⟨(R Z640 u5 5),Z1561,Z2773,Z3916⟩,⟨Z925,(R u43 Z1773 43),(R u121 Z3132 121),Z4025⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4149,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u85 Z1171 85),(R u120 Z2054 120),Z3439⟩,⟨(R u11 (R u1 Z408 1) 11),(R u85 Z1481 85),Z2435,Z3746⟩,⟨Z701,Z1589,(R u120 Z2839 120),Z3935⟩,⟨Z967,(R u52 Z1837 52),Z3200,Z4044⟩⟩,⟨⟨Z159,Z1220,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3524⟩,⟨(R u106 Z489 106),Z1515,(R (R Z2589 u116 116) u122 122),Z3820⟩,⟨(R Z776 u75 75),Z1634,(R u120 Z2909 120),Z3959⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1898 101),Z3261,Z4064⟩⟩,⟨⟨Z187,(R u121 Z1268 121),Z2325,Z3610⟩,⟨(R u43 (R u11 Z519 11) 43),Z1541,(R u52 Z2650 52),Z3879⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R u121 Z2943 121),Z3989⟩,⟨(R u85 Z1073 85),Z1957,(R u120 Z3305 120),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4135,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1131 21),Z2026,Z3375⟩,⟨Z346,(R (R Z1363 u28 28) u59 59),(R u106 Z2373 106),Z3668⟩,⟨Z650,Z1571,(R u120 Z2792 120),Z3920⟩,⟨Z929,(R u43 Z1785 43),(R u121 Z3144 121),Z4029⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4156 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,Z2064,Z3460⟩,⟨(R u65 Z449 65),(R u85 Z1490 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3759⟩,⟨Z720,Z1596,Z2849,Z3940⟩,⟨Z971,(R u108 Z1859 108),(R Z3209 u122 122),Z4049⟩⟩,⟨⟨Z173,(R u120 Z1224 120),(R u108 (R u106 Z2263 106) 108),Z3563⟩,⟨Z496,Z1519,Z2594,Z3830⟩,⟨Z807,(R Z1653 u92 92),(R u57 Z2925 57),Z3965⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R u120 Z3292 120),Z4071⟩⟩,⟨⟨(R Z270 u5 5),(R Z1282 u81 81),Z2343,Z3616⟩,⟨(R u43 (R u11 Z528 11) 43),Z1545,(R (R (R u52 Z2669 52) u56 56) u60 60),Z3883⟩,⟨Z883,(R Z1734 u42 42),(R u121 Z3027 121),Z4003⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R u120 Z3310 120),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),Z2044,Z3399⟩,⟨(R Z375 u16 16),(R (R Z1390 u75 75) u92 92),Z2412,Z3716⟩,⟨(R Z669 u69 69),Z1580,Z2797,Z3925⟩,⟨(R Z933 u81 81),Z1801,Z3178,Z4034⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,(R Z1205 u56 56),(R u121 (R u106 Z2100 106) 121),Z3505⟩,⟨Z462,Z1501,(R u121 Z2516 121),Z3763⟩,⟨(R u11 Z741 11),Z1603,(R u120 Z2888 120),Z3945⟩,⟨(R Z983 u81 81),(R u37 (R Z1888 u5 5) 37),(R (R Z3233 u59 59) u64 64),Z4053⟩⟩,⟨⟨Z178,Z1229,(R u108 (R Z2274 u107 107) 108),Z3570⟩,⟨(R u106 Z500 106),Z1530,Z2639,Z3861⟩,⟨Z812,(R Z1657 u92 92),(R u121 Z2935 121),Z3974⟩,⟨(R u21 Z1052 21),(R u101 Z1932 101),Z3297,(R Z4076 u60 60)⟩⟩,⟨⟨Z290,(R (R Z1311 u28 28) u58 58),(R Z2354 u42 42),Z3620⟩,⟨(R u11 Z533 11),Z1550,(R u37 (R u21 Z2720 21) 37),Z3896⟩,⟨Z901,(R u106 Z1752 106),(R u121 Z3040 121),Z4013⟩,⟨(R u85 Z1104 85),(R u101 Z1987 101),Z3319,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u101 Z1999 101),Z3327⟩,⟨(R Z321 u5 5),(R (R Z1336 u92 92) u122 122),Z2365,Z3652⟩,⟨(R (R Z612 u75 75) u92 92),Z1557,Z2753,Z3906⟩,⟨Z922,Z1761,(R u57 Z3112 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),Z2050,Z3433⟩,⟨Z403,(R u21 Z1461 21),Z2428,Z3733⟩,⟨(R Z695 u16 16),Z1586,(R Z2829 u56 56),Z3932⟩,⟨Z954,(R u52 Z1824 52),Z3187,Z4041⟩⟩,⟨⟨Z156,(R u120 Z1217 120),(R u108 (R u106 Z2158 106) 108),Z3519⟩,⟨Z476,Z1512,Z2574,Z3800⟩,⟨(R Z772 u75 75),(R (R Z1630 u16 16) u64 64),(R u120 (R Z2906 u116 116) 120),Z3953⟩,⟨(R Z1010 u28 28),(R u101 Z1894 101),Z3258,Z4060⟩⟩,⟨⟨Z184,(R u57 Z1248 57),(R u101 Z2311 101),Z3579⟩,⟨(R u106 Z505 106),Z1538,(R Z2644 u116 116),Z3875⟩,⟨Z820,(R u37 (R u1 Z1677 1) 37),(R u121 Z2940 121),Z3983⟩,⟨(R u85 Z1064 85),(R u101 Z1938 101),Z3302,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,Z2016,Z3337⟩,⟨Z335,(R (R Z1340 u92 92) u122 122),Z2369,Z3663⟩,⟨Z645,Z1562,(R Z2776 u56 56),Z3917⟩,⟨Z926,(R u43 Z1774 43),(R u121 Z3137 121),Z4026⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),(R Z4151 u60 60),(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1180,(R u120 Z2056 120),Z3447⟩,⟨(R u11 (R u1 Z417 1) 11),(R u85 Z1482 85),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3749⟩,⟨Z705,Z1591,(R u120 Z2840 120),(R Z3937 u60 60)⟩,⟨Z968,(R Z1840 u44 44),(R Z3205 u122 122),Z4045⟩⟩,⟨⟨Z160,(R u120 Z1221 120),(R u108 (R u106 Z2260 106) 108),Z3525⟩,⟨Z491,Z1516,(R (R Z2591 u116 116) u122 122),Z3823⟩,⟨Z804,Z1642,(R u120 (R Z2910 u116 116) 120),Z3960⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 (R Z1904 u69 69) 101),Z3262,Z4066⟩⟩,⟨⟨Z191,(R u121 Z1271 121),Z2329,Z3613⟩,⟨(R u43 (R u11 Z521 11) 43),Z1542,(R u52 Z2651 52),Z3880⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),Z3993⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1958,Z3306,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4136,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),Z2029,Z3384⟩,⟨(R Z349 u69 69),Z1378,(R u106 Z2374 106),Z3670⟩,⟨Z656,Z1572,(R u120 Z2793 120),Z3922⟩,⟨(R Z930 u81 81),Z1788,(R u121 Z3150 121),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4157 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1193,(R u57 (R u43 Z2076 43) 57),Z3488⟩,⟨(R Z455 u75 75),(R u85 Z1493 85),(R u108 Z2467 108),Z3760⟩,⟨Z722,Z1597,Z2850,Z3941⟩,⟨Z972,(R Z1867 u116 116),(R Z3210 u122 122),Z4050⟩⟩,⟨⟨Z174,(R u120 Z1226 120),(R u108 (R u106 Z2264 106) 108),Z3564⟩,⟨Z497,Z1520,(R u52 Z2600 52),Z3833⟩,⟨Z808,(R Z1654 u92 92),(R u57 Z2926 57),Z3966⟩,⟨(R u21 Z1045 21),(R u37 Z1910 37),Z3293,Z4072⟩⟩,⟨⟨Z284,Z1288,Z2344,Z3617⟩,⟨(R u43 (R u11 Z530 11) 43),Z1546,(R u37 (R u21 Z2710 21) 37),Z3885⟩,⟨Z894,(R Z1737 u42 42),(R u121 Z3029 121),Z4005⟩,⟨(R u21 Z1080 21),(R Z1983 u47 47),Z3313,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u120 Z2045 120),Z3412⟩,⟨(R Z379 u16 16),(R (R Z1391 u75 75) u92 92),Z2416,Z3718⟩,⟨(R Z670 u69 69),Z1582,Z2804,Z3926⟩,⟨Z936,Z1810,(R (R Z3179 u58 58) u64 64),Z4035⟩⟩,⟨⟨⟨Z150,Z4161,Z150,Z150⟩,Z1213,(R u108 (R u106 Z2144 106) 108),Z3506⟩,⟨Z465,Z1503,(R Z2537 u81 81),Z3764⟩,⟨(R (R Z748 u16 16) u47 47),Z1605,(R u120 Z2893 120),Z3946⟩,⟨(R Z985 u81 81),(R u101 Z1889 101),(R (R (R Z3234 u47 47) u59 59) u64 64),Z4056⟩⟩,⟨⟨Z179,Z1235,Z2276,Z3572⟩,⟨(R u106 Z501 106),Z1532,Z2640,Z3866⟩,⟨Z813,(R Z1658 u92 92),(R u121 Z2936 121),(R Z3978 u60 60)⟩,⟨(R u21 Z1057 21),(R u101 Z1933 101),(R u120 Z3298 120),Z4077⟩⟩,⟨⟨Z291,(R (R Z1312 u28 28) u58 58),(R u106 Z2356 106),Z3632⟩,⟨Z565,Z1552,(R u101 (R u85 Z2736 85) 101),Z3897⟩,⟨Z903,(R u106 Z1753 106),(R (R (R Z3100 u92 92) u116 116) u122 122),Z4015⟩,⟨(R u85 Z1105 85),(R u101 Z1995 101),Z3320,Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
