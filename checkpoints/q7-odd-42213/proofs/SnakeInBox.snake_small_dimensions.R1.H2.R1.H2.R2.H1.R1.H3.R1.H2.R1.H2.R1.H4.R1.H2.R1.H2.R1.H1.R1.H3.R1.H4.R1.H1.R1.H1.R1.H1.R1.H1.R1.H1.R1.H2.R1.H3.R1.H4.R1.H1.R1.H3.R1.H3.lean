import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874339) (lf 57349) (lf 57349)) (lf 468400752277356552) (lf 15906513101) (lf 15906676909)) (node (node (lf 92368641532036) (lf 1925315) (lf 92368641532036) (lf 92368641532036)) (lf 8781505959783715618958) (lf 119311307415701) (lf 16712130775)) (node (lf 954862087049461892) (lf 1531963) (lf 15101305051) (lf 3293443)) (node (lf 12953329809) (lf 6778560517) (lf 9003074085041039229124) (lf 3227987))) (node (node (node (lf 2483101701) (lf 116559507521576) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 14966989007) (lf 17114718383)) (node (node (lf 11745222791) (lf 123159664394326) (lf 11745222791) (lf 11745222791)) (lf 11879686289) (lf 122610110881991) (lf 16980599003)) (node (lf 2147663892) (lf 1423205656064114732) (lf 69825498701911) (lf 3326235)) (node (lf 29140078370853) (lf 5839052807) (lf 128108608413863) (lf 3178861))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 6510223377) (lf 811091)) (node (node (lf 7674638256168252850312) (lf 15301697636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661834789) (lf 123159866687700) (lf 69827243532351)) (node (lf 14832607387) (lf 1564735) (lf 17114587351) (lf 3309867)) (node (lf 99517413499013) (lf 5436383241) (lf 7047274537) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 16644571256) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 14698586323) (lf 1859795)) (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 9002857885867424645268) (lf 16846151899) (lf 16980582625)) (node (lf 12819062927) (lf 7121298999747529801888) (lf 6913040483) (lf 3350935)) (node (lf 6912532487) (lf 1695939) (lf 1925227) (lf 12080021539)))) (node (node (node (node (lf 1106053) (lf 1335403) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 15906611405) (lf 130307497500845)) (node (node (lf 112709673787525) (lf 16913031292) (lf 112709673787525) (lf 112709673787525)) (lf 1369121227708629008) (lf 9003002018649834406036) (lf 2039929)) (node (lf 188423) (lf 4228341811) (lf 139103322218709) (lf 3195149)) (node (lf 15100813457) (lf 125908377247941) (lf 9003074083391570215076) (lf 3277149))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 876591) (lf 16040714439) (lf 9372022478413690945710)) (node (node (lf 1187857) (lf 15772336214) (lf 1187857) (lf 1187857)) (lf 12953460881) (lf 119311441649815) (lf 16846119099)) (node (lf 1269787) (lf 12685107381) (lf 12913153249393756520526) (lf 3195173)) (node (lf 55528088969221) (lf 127008023109831) (lf 9076870068535266394310) (lf 3342701))) (node (node (node (lf 1543626759) (lf 136351522422836) (lf 1543626759) (lf 1543626759)) (lf 3020201997) (lf 15101206733) (lf 2023669)) (node (node (lf 1812111379) (lf 139653278580836) (lf 1812111379) (lf 1812111379)) (lf 29140413874196) (lf 6376104027) (lf 69827176415294)) (node (lf 990895282853200012) (lf 12953575611) (lf 53332690051153) (lf 3244337)) (node (lf 8412526040113757855906) (lf 57179973926920) (lf 8121032745) (lf 13087408144))) (node (node (node (lf 73735) (lf 14228676692) (lf 73735) (lf 73735)) (lf 3154436111) (lf 14698569875) (lf 16980582645)) (node (lf 3556941829) (lf 4161159206) (lf 1810525) (lf 16980385985)) (node (lf 855771900466610318) (lf 680003) (lf 59930162520133) (lf 3162439)) (node (lf 127004935774343) (lf 1925339) (lf 1007723) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 128104447385737) (lf 1695823) (lf 69826438291503)) (node (node (lf 13758472325) (lf 123159530176596) (lf 13758472325) (lf 13758472325)) (lf 106114751783057) (lf 1761367) (lf 9187586568371679461560)) (node (lf 5838659591) (lf 12685107379) (lf 14832804045) (lf 3244303)) (node (lf 319523) (lf 954875284410613892) (lf 61029808365639) (lf 3277151))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 16040714383) (lf 1941713)) (node (node (lf 2951695233922430500872) (lf 125359358771296) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3557187603) (lf 9076798002144061571222) (lf 68726792364093)) (node (lf 1532059) (lf 12953559221) (lf 123710025162959) (lf 3162407)) (node (lf 88253503491431971867082756) (lf 963883583311200390) (lf 9076870068535266164902) (lf 3260783))) (node (node (node (lf 9597689991) (lf 1597632) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 5839167571) (lf 2007219)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 103916265447589) (lf 6376087635) (lf 2089213)) (node (lf 10805797007) (lf 17114325167) (lf 53332622934096) (lf 3195197)) (node (lf 1368103) (lf 876621) (lf 16712016103) (lf 126453501706256))) (node (node (node (lf 139273) (lf 15033983072) (lf 139273) (lf 139273)) (lf 4058562945784431820814) (lf 51132995510293) (lf 16980549861)) (node (lf 10182981059645083369476) (lf 106115288703145) (lf 53332555767885) (lf 1843393)) (node (lf 999903581619536014) (lf 1728707) (lf 486445941139456068) (lf 3342663)) (node (lf 1384489) (lf 6241787981) (lf 2056427) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 6375989319) (lf 17114718439)) (node (node (lf 1216014783430647814) (lf 15772319828) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 97318390276241) (lf 47834259308566) (lf 8389615675)) (node (lf 2214780949) (lf 1548349) (lf 1826911) (lf 3277077)) (node (lf 1368227) (lf 5839118407) (lf 495453140528414790) (lf 3195235))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 53331750412305) (lf 1071986469257216176)) (node (node (lf 6493974569610265067656) (lf 136354475212896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 123709622509781) (lf 68726725247036)) (node (lf 12550627475) (lf 12685058221) (lf 140202699612375) (lf 3162411)) (node (lf 125905692598437) (lf 7047012421) (lf 7047274597) (lf 3252619))) (node (node (node (lf 11208351879) (lf 15302393956) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 5839151123) (lf 2023603)) (node (node (lf 12013723795) (lf 16912449643) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759972) (lf 14967087323) (lf 2089185)) (node (lf 14966595727) (lf 12953559225) (lf 123709890961617) (lf 3326269)) (node (lf 6912548903) (lf 1695949) (lf 15638241449) (lf 138548129792016))) (node (node (node (lf 92918464454789) (lf 15436636262) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 50583239688212) (lf 16443547829)) (node (lf 12147925125) (lf 105565532881064) (lf 12839366271999406669900) (lf 3195139)) (node (lf 158336117121040) (lf 6778626117) (lf 128108474425509) (lf 3260747)) (node (lf 26940786647049) (lf 7315628109) (lf 13429720636300764741676) (lf 15033172003))))) (node (node (node (node (node (lf 155653) (lf 15436374118) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 14832738501) (lf 15906480301)) (node (node (lf 1207006484530069517) (lf 16643981379) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1450033) (lf 134705007206597) (lf 17114783975)) (node (lf 1237015) (lf 4228358203) (lf 14832853205) (lf 3326211)) (node (lf 15100813457) (lf 55531042086981) (lf 9003074085041039229092) (lf 3277139))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 876589) (lf 16040730831) (lf 16040714415)) (node (node (lf 13892706439) (lf 125358687682646) (lf 13892706439) (lf 13892706439)) (lf 106114751733905) (lf 135804653084887) (lf 16980598971)) (node (lf 1476558856) (lf 1423205656064065580) (lf 69825498701903) (lf 3211553)) (node (lf 55528357437477) (lf 6912794631) (lf 127008828350631) (lf 3195245))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 15101206735) (lf 811059)) (node (node (lf 7674638256168252833928) (lf 15772450916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 136354476007638) (lf 69826438225983)) (node (lf 846764701211852940) (lf 8523341883) (lf 17114587343) (lf 3326251)) (node (lf 125906229502117) (lf 57179973926980) (lf 8121032805) (lf 98965710602256))) (node (node (node (lf 7305658333200028598407) (lf 16913006716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 14295916691) (lf 1859763)) (node (node (lf 3556941843) (lf 139654620758136) (lf 3556941843) (lf 3556941843)) (lf 4228276247) (lf 14967070875) (lf 16980582593)) (node (lf 14966546575) (lf 1597507) (lf 106993846205060452603936802) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 1794255) (lf 893035) (lf 12080930868)))) (node (node (node (node (lf 1204357) (lf 1925283) (lf 1204357) (lf 1204357)) (lf 101716168335497) (lf 14832738445) (lf 9298226494919463764140)) (node (node (lf 11611021453) (lf 17046683715) (lf 11611021453) (lf 11611021453)) (lf 106114751783081) (lf 9002984002601856041108) (lf 16712016089)) (node (lf 5838659591) (lf 4228341787) (lf 15101305045) (lf 3244301)) (node (lf 15101075617) (lf 117111747289221) (lf 9003074085041038983332) (lf 3342685))) (node (node (node (lf 2508919334607006007301) (lf 11275165736) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 876603) (lf 13893165199) (lf 1958125)) (node (node (lf 44533509529617) (lf 136353804124246) (lf 44533509529617) (lf 44533509529617)) (lf 1466419) (lf 135804250415255) (lf 9372081034554964132026)) (node (lf 155037179535378) (lf 139100906021045) (lf 12913288357932669026382) (lf 3227941)) (node (lf 29140078338053) (lf 118211393151111) (lf 9076870068535266394278) (lf 3162479))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 14027432081) (lf 2056437)) (node (node (lf 5570207763) (lf 15435915366) (lf 5570207763) (lf 5570207763)) (lf 32988905898004) (lf 6241869907) (lf 69826371108926)) (node (lf 990895282450497676) (lf 12953575599) (lf 53332690051105) (lf 3260721)) (node (lf 8412490009117514285188) (lf 57179973910536) (lf 15638257893) (lf 116557896908816))) (node (node (node (lf 2751537157) (lf 14362001475) (lf 2751537157) (lf 2751537157)) (lf 7449468967) (lf 8043744303020015894674) (lf 16712114405)) (node (lf 5704425477) (lf 4161159190) (lf 53332555817045) (lf 2040033)) (node (lf 999887088542466190) (lf 811075) (lf 59930162520101) (lf 3211591)) (node (lf 127005338427527) (lf 1053962173398220994) (lf 1941739) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 128105521160329) (lf 5436465223) (lf 13503584176538450182222)) (node (node (lf 13758734477) (lf 125358553464916) (lf 13758734477) (lf 13758734477)) (lf 12953460911) (lf 52232641372183) (lf 2056315)) (node (lf 14429642899) (lf 12550824091) (lf 16980353237) (lf 3178773)) (node (lf 417827) (lf 1026932878448541828) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 10000375941) (lf 139649252048936) (lf 10000375941) (lf 10000375941)) (lf 1433763) (lf 8781650092566125265038) (lf 1941681)) (node (node (lf 2951695242168969035784) (lf 126458870415456) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 483379) (lf 9076770979996205891734) (lf 68727664902236)) (node (lf 1794203) (lf 139101174472885) (lf 140202833862871) (lf 3211559)) (node (lf 88255274378863047984037892) (lf 1035941177349128326) (lf 9076870067985174806694) (lf 3285391))) (node (node (node (lf 10134560903) (lf 14228652116) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 6107603027) (lf 2056439)) (node (node (lf 10403094675) (lf 139653412798566) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 8255168603) (lf 17114833121)) (node (lf 12819112091) (lf 1144019871287689390) (lf 53332622934048) (lf 3244349)) (node (lf 3154452519) (lf 745551) (lf 15638257833) (lf 9664552976))) (node (node (node (lf 2751602697) (lf 15301640259) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 50583239802948) (lf 16980549845)) (node (lf 12147925139) (lf 136902151184565) (lf 68725987057749) (lf 1144052860462039232)) (node (lf 999903581216882830) (lf 1859779) (lf 486445941139456036) (lf 3162443)) (node (lf 26940786663461) (lf 7315529805) (lf 1941613) (lf 14228414548)))) (node (node (node (node (lf 873787397950718084) (lf 12886278184) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 7449731143) (lf 16040911055)) (node (node (lf 9731956871) (lf 136353669906516) (lf 9731956871) (lf 9731956871)) (lf 11879686313) (lf 51682885550102) (lf 8523833435)) (node (lf 1543675913) (lf 68723570860085) (lf 53332690034775) (lf 3195163)) (node (lf 1466531) (lf 6912860231) (lf 495453140528414758) (lf 3228003))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 6510223437) (lf 1007715)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824083) (lf 136903762043093) (lf 16980598973)) (node (lf 10403094669) (lf 16980091061) (lf 14967070935) (lf 3195179)) (node (lf 99517145063557) (lf 4765294601) (lf 57731273498665) (lf 3187075))) (node (node (node (lf 13355835527) (lf 15436611686) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 6107586579) (lf 2056419)) (node (node (lf 12013756563) (lf 16913358972) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 14832853203) (lf 2089153)) (node (lf 10403111055) (lf 12953559217) (lf 15101305041) (lf 3211583)) (node (lf 56627600613383) (lf 1679555) (lf 136904835899561) (lf 139647641436176))) (node (node (node (lf 79174032212100) (lf 876611) (lf 79174032212100) (lf 79174032212100)) (lf 16040452263) (lf 121510599237829) (lf 16443416757)) (node (lf 14295408773) (lf 136352328261812) (lf 12839492374438441861196) (lf 3227907)) (node (lf 1319057) (lf 5167947781) (lf 125909316706469) (lf 3293515)) (node (lf 468400752277372964) (lf 6241755149) (lf 13429788191944845393964) (lf 15033720928))))) (node (node (node (node (node (lf 286739) (lf 876579) (lf 286739) (lf 286739)) (lf 101716168335525) (lf 15906480325) (lf 139104127590605)) (node (node (lf 1207006484530044932) (lf 16644595832) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 26941055115281) (lf 9003002018649834406084) (lf 17114783959)) (node (lf 188435) (lf 4094124083) (lf 16980353243) (lf 3350935)) (node (lf 15101075617) (lf 55531042021381) (lf 8707908163813707907236) (lf 3342675))) (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 385059) (lf 14027448463) (lf 140203773452495)) (node (node (lf 13892968591) (lf 126458199326806) (lf 13892968591) (lf 13892968591)) (lf 12953460905) (lf 122610110881943) (lf 17114816731)) (node (lf 2147663880) (lf 106115557187765) (lf 69825364451415) (lf 3293473)) (node (lf 29139809902597) (lf 56630687883271) (lf 131407143297191) (lf 3244397))) (node (node (node (lf 2617319431) (lf 12080472116) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 123709085573265) (lf 679987)) (node (node (lf 1204243) (lf 136354743648356) (lf 1204243) (lf 1204243)) (lf 32988906012708) (lf 136354476007636) (lf 69827176546398)) (node (lf 990879889287708812) (lf 8523341871) (lf 9371954918371161194702) (lf 3178801)) (node (lf 125906229436549) (lf 43985163288584) (lf 66527500738601) (lf 12886081552))) (node (node (node (lf 1122313) (lf 17047224446) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 14698602707) (lf 1728691)) (node (node (lf 5704425491) (lf 139654889193596) (lf 5704425491) (lf 5704425491)) (lf 3422871575) (lf 14698569883) (lf 2072801)) (node (lf 12819030159) (lf 565315) (lf 15504023779) (lf 3293509)) (node (lf 96218610196615) (lf 1925327) (lf 909419) (lf 1572899)))) (node (node (node (node (lf 1335429) (lf 16643981347) (lf 1335429) (lf 1335429)) (lf 101716705222821) (lf 15906480269) (lf 1957999)) (node (node (lf 13758505101) (lf 17047249022) (lf 13758505101) (lf 13758505101)) (lf 97318524493969) (lf 9003002017000365523092) (lf 16712016057)) (node (lf 712727) (lf 4501284810151336230938) (lf 15101305037) (lf 3260685)) (node (lf 1335331) (lf 125907840311429) (lf 1892455) (lf 3211615))) (node (node (node (lf 10000343173) (lf 15771959336) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 16040845519) (lf 1958097)) (node (node (lf 1771031555610981269512) (lf 138552827412566) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 434227) (lf 9076798002144061571270) (lf 2072701)) (node (lf 155037179789339) (lf 16980091067) (lf 12913288357382577635406) (lf 3309861)) (node (lf 55528894341157) (lf 127007486173319) (lf 8781695141208057757862) (lf 3211631))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 15101206673) (lf 2007267)) (node (node (lf 5570224147) (lf 15772467302) (lf 5570224147) (lf 5570224147)) (lf 101716973740197) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 990895282853150860) (lf 17114341567) (lf 53332689952801) (lf 3326257)) (node (lf 8412526037914533249156) (lf 647245) (lf 136904835916005) (lf 117657408552976))) (node (node (node (lf 73733) (lf 14362894422) (lf 73733) (lf 73733)) (lf 4228243471) (lf 1744981) (lf 16712114389)) (node (lf 5704687637) (lf 3355754518) (lf 68725987057755) (lf 2040001)) (node (lf 999903581619568790) (lf 1614019) (lf 55531981545509) (lf 3227975)) (node (lf 783718705347707014) (lf 1679437) (lf 1958123) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 17046683683) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 6376005711) (lf 13503516619794991923246)) (node (node (lf 918828891648401540) (lf 126458065109076) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702673) (lf 51682885648454) (lf 8523849851)) (node (lf 14429642887) (lf 16845856923) (lf 16980353229) (lf 3195157)) (node (lf 811043) (lf 1026937276495052932) (lf 56631493189671) (lf 3342687))) (node (node (node (lf 11074117765) (lf 12886376500) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 1712209) (lf 1908945)) (node (node (lf 114908697059469) (lf 15033262176) (lf 114908697059469) (lf 114908697059469)) (lf 417811) (lf 9076798002144061472918) (lf 68727664902204)) (node (lf 14698111123) (lf 12953559213) (lf 15101321431) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 1035945575395639430) (lf 1908841) (lf 3309935))) (node (node (node (lf 11208302727) (lf 14362869846) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 5704933395) (lf 2023651)) (node (node (lf 12013707411) (lf 16643981419) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 6376087579) (lf 17114833089)) (node (lf 14966595739) (lf 12953575613) (lf 53332622835744) (lf 3277117)) (node (lf 56628003282983) (lf 876635) (lf 136904835915945) (lf 15771762704))) (node (node (node (lf 335881) (lf 15302418532) (lf 335881) (lf 335881)) (lf 12819243183) (lf 50583239802900) (lf 16980549813)) (node (lf 14295408787) (lf 136901614280873) (lf 68725987057741) (lf 3162371)) (node (lf 1318945) (lf 1613893) (lf 468429893160960036) (lf 3195211)) (node (lf 22542605918217) (lf 6241755205) (lf 68726792429645) (lf 14362001443)))) (node (node (node (node (lf 1089541) (lf 11274838056) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 7449862223) (lf 16040911023)) (node (node (lf 11745239183) (lf 138552693194836) (lf 11745239183) (lf 11745239183)) (lf 106114751766673) (lf 423386199232135190) (lf 8523833403)) (node (lf 2214780937) (lf 68723570810925) (lf 69825498701915) (lf 3244315)) (node (lf 1859747) (lf 5302181895) (lf 468430992672604198) (lf 3309923))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 5436448785) (lf 1007699)) (node (node (lf 7674638247921714299016) (lf 139653010145376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 837768498751226002) (lf 136904298930391) (lf 9335178535360133824700)) (node (lf 12684845197) (lf 16980091053) (lf 17114587355) (lf 3244331)) (node (lf 125906229469349) (lf 5436399625) (lf 8121032807) (lf 3219847))) (node (node (node (lf 11208417415) (lf 1572971) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 2056403)) (node (node (lf 14161240211) (lf 17046683755) (lf 14161240211) (lf 14161240211)) (lf 9002839869819446395028) (lf 16846135515) (lf 17114603713)) (node (lf 12819062935) (lf 12953526449) (lf 8302034753247350751392) (lf 3277119)) (node (lf 3154436103) (lf 1794253) (lf 16712016041) (lf 11274616867))) (node (node (node (lf 92368171745412) (lf 1925187) (lf 92368171745412) (lf 92368171745412)) (lf 12819226767) (lf 134705007239381) (lf 17114800375)) (node (lf 14295670933) (lf 136351858458792) (lf 12839492372788973043788) (lf 3252619)) (node (lf 1581217) (lf 6778691653) (lf 128108474179749) (lf 3342667)) (node (lf 468396903785332744) (lf 14027432133) (lf 16980484325) (lf 15301640227))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 13758931085) (lf 139104127590573)) (node (node (lf 9731940485) (lf 16912449603) (lf 9731940485) (lf 9731940485)) (lf 1369121227842879504) (lf 8117540287063797563540) (lf 16577781975)) (node (lf 5838659603) (lf 8254890043) (lf 123709890928845) (lf 3178765)) (node (lf 12953329809) (lf 97926681115943859833552900) (lf 9003056068993060733092) (lf 3178845))) (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 483375) (lf 14966972615) (lf 140203773452463)) (node (node (lf 927837190414786694) (lf 14362173526) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 135804250415303) (lf 17114816699)) (node (lf 2147647496) (lf 12953559227) (lf 69825364418639) (lf 3178789)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 135805189808295) (lf 3309933))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 14027448465) (lf 67076786634802)) (node (node (lf 1543675923) (lf 138553766936676) (lf 1543675923) (lf 1543675923)) (lf 32988906012692) (lf 1794139) (lf 69827176546366)) (node (lf 990895282853200020) (lf 1432213954964701230) (lf 1843297) (lf 3211569)) (node (lf 6641602578041397330052) (lf 57179302821896) (lf 7047258153) (lf 9664225296))) (node (node (node (lf 2751537159) (lf 14227767363) (lf 2751537159) (lf 2751537159)) (lf 4228243495) (lf 14430134419) (lf 9224480056518695862450)) (node (lf 46732801122323) (lf 4228177943) (lf 9224371956933029675162) (lf 2072769)) (node (lf 14966513807) (lf 581699) (lf 1876069) (lf 3342661)) (node (lf 127005338443943) (lf 1794243) (lf 876643) (lf 1573027)))) (node (node (node (node (lf 1597573) (lf 16644333688) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 8707854109071898083468) (lf 69826438291535)) (node (node (lf 11610988677) (lf 117661971955796) (lf 11610988677) (lf 11610988677)) (lf 11879702697) (lf 9003002018649834291348) (lf 16711884985)) (node (lf 5838659603) (lf 12819341499) (lf 16980386013) (lf 3211535)) (node (lf 303139) (lf 125908377182341) (lf 57731273252903) (lf 3244383))) (node (node (node (lf 11074084997) (lf 136350717116456) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 14966972559) (lf 1941737)) (node (node (lf 2951623176328392572936) (lf 139652339056726) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3959857203) (lf 8191327264458147414166) (lf 68727732019293)) (node (lf 1269907) (lf 106115557138605) (lf 15101321435) (lf 3326245)) (node (lf 55528894275589) (lf 127008023044231) (lf 9076843046387410583718) (lf 3244399))) (node (node (node (lf 4765048839) (lf 1572931) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 1728595) (lf 2007251)) (node (node (lf 3025491222364862709779) (lf 136354877866086) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 103915996995749) (lf 6241869851) (lf 17114833145)) (node (lf 10805797015) (lf 17114325179) (lf 53332555735073) (lf 3178813)) (node (lf 8412526040113556504708) (lf 745549) (lf 128108608659625) (lf 125353990062096))) (node (node (node (lf 2751602697) (lf 15033172035) (lf 2751602697) (lf 2751602697)) (lf 7449600047) (lf 51132995624981) (lf 16712114357)) (node (lf 46732801122309) (lf 4161060886) (lf 68725718605909) (lf 16711950529)) (node (lf 999903581619568782) (lf 1630403) (lf 59930162274341) (lf 3293511)) (node (lf 1035923583015338118) (lf 5436448837) (lf 1925347) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 17046986878) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 7449747535) (lf 13503584176538449985582)) (node (node (lf 1216014781417381894) (lf 14227955796) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 106114751766697) (lf 51682885648406) (lf 8389615707)) (node (lf 117657878806662) (lf 9224227824150620029082) (lf 9298167940976811344076) (lf 3227925)) (node (lf 1351843) (lf 1630279) (lf 61029808136231) (lf 3162467))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 6510223439) (lf 1908913)) (node (node (lf 114908697059465) (lf 15772418144) (lf 114908697059465) (lf 114908697059465)) (lf 12550840499) (lf 9076798001593970114710) (lf 68727664771132)) (node (lf 14698373275) (lf 16980123837) (lf 15101321423) (lf 3326247)) (node (lf 99517413531813) (lf 5436399685) (lf 66527500755045) (lf 3342703))) (node (node (node (lf 13355786375) (lf 15033958496) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 6107619411) (lf 2023635)) (node (node (lf 10403111059) (lf 16644923512) (lf 10403111059) (lf 10403111059)) (lf 6936804533563976614036) (lf 4501428942933745877018) (lf 2089209)) (node (lf 12819112087) (lf 12953575609) (lf 53332488618016) (lf 3309885)) (node (lf 2751782919) (lf 12175328519692063703106) (lf 16712016101) (lf 136349106503696))) (node (node (node (lf 92918464454791) (lf 15435874371) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 46734747664404) (lf 16443547861)) (node (lf 117110136283283) (lf 136902151184553) (lf 68725718556749) (lf 3187075)) (node (lf 6509830161) (lf 5704884293) (lf 486445941139210276) (lf 3244363)) (node (lf 26940786663433) (lf 7315497029) (lf 68726792429613) (lf 14362632278)))) (node (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 14027448519) (lf 17114718415)) (node (node (lf 13892722831) (lf 139652204838996) (lf 13892722831) (lf 13892722831)) (lf 12953460909) (lf 119311441748167) (lf 8255135803)) (node (lf 2214764553) (lf 1423171021246464044) (lf 53332690001999) (lf 3277083)) (node (lf 1351717) (lf 6912925767) (lf 495453140528185382) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 53331750395921) (lf 1007667)) (node (node (lf 7674638256168252850316) (lf 126459138850916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 136904298930389) (lf 2089087)) (node (lf 14832328845) (lf 9298023808194401697964) (lf 14967038159) (lf 3260715)) (node (lf 125905424130181) (lf 7047012361) (lf 66527500754985) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 1925312) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 14430150867) (lf 2056371)) (node (node (lf 7748434236364146507923) (lf 17047576702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857884217955877012) (lf 14832853147) (lf 2072825)) (node (lf 14966546583) (lf 12953526433) (lf 1859683) (lf 3309887)) (node (lf 6912598055) (lf 1925325) (lf 1117020816129425576) (lf 11275624488))) (node (node (node (lf 92368641532038) (lf 1597547) (lf 92368641532038) (lf 92368641532038)) (lf 16040583343) (lf 121510599237781) (lf 16712130791)) (node (lf 117110136283269) (lf 136352328261800) (lf 123709890978005) (lf 3260675)) (node (lf 1843361) (lf 5704818693) (lf 130307497435301) (lf 3162451)) (node (lf 468400752277372936) (lf 14832771277) (lf 15906676941) (lf 15302156388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af2473c39f0929 0x3b409048e98a26 0xb5c32882e091d7 0x3e40e0833905af) (w 0x3e40dd82d685c3 0x23be34a86c891db 0x11ca478c451092d 0x1b22479c6b30c7a)) (q (w 0x3b416348f58c7a 0xbb247cc2ad11ef 0x126a47dc59d0c86 0x100c0a548fd873e) (w 0x19342c548ff880e 0x74c17445858b0a 0x1cf40d9822d068a 0x1bec37b86fd0e4e))) (q (q (w 0x16aa2c5c0070dea 0x482480c6590cc6 0x1c40924903821a 0x241e31f82ea920b) (w 0x6a484c645092d 0x1214244803b01ea 0x123c32784869217 0x123e15682ea890f)) (q (w 0x12c2486c45108e9 0x83c16d490f8d0a 0x195c25a491185be 0x17f442044af895e) (w 0x17f444944b59096 0xd2c11e4657913a 0x15842cc49138692 0x245e3de8774922b)))) (q (q (q (w 0x1b1248cc6410ae9 0x230c11e491b8c7a 0x24760cb81b7037a 0x1c6a48fc1e900c5) (w 0x196416d471b8f7a 0xa5e14b823c9243 0x9a6136826905d1 0x1dea136c2ad0591)) (q (w 0x8b41eb87410f26 0x17b4310823c9247 0x249e15c82da924b 0x6dc16b492981ee) (w 0x8b438287429257 0x24b622f84888e87 0x1222497c6430ae9 0xfaa498c5130ce6))) (q (q (w 0x6a499c5030a22 0x6a442c80f110a 0xa9410e4935825e 0x114423b4937837a) (w 0x24ee34d86c89273 0x11da49ec0d302d1 0x1d04116493f8c8a 0x2506099816a8e83)) (q (w 0x11a6234813509cd 0xb1a485c9331215 0x1bb442a4933855a 0x25162f986389287) (w 0x214a4a3c6950d6d 0x138c2a249498dda 0x138e0b88169084e 0x1ada2a2c6a90ccd))))) (q (q (q (q (w 0x148424a494b8c7e 0xf5c48b87ac929b 0x242a4a8c615129f 0x6641b783b108be) (w 0x1ee437d495380c2 0x255e003873d12ab 0x1dda4acc4e90919 0x25561eb800712aa)) (q (w 0xb124adc5f30d69 0x18ec2b9495d855a 0x258618c86b492bf 0x25324b1c37d08e5) (w 0x1414273496588a2 0xab417449678266 0xcb419e823c92d3 0xcf60d38574865b))) (q (q (w 0x37a381c7050e05 0x18cc10e47058572 0x18ce17a81bd0b06 0x1aca4b5c0e108f1) (w 0x19042b8496d8be6 0x3cc493496f88e6 0x25c60d381fa924f 0x251a4b9c63f05d1)) (q (w 0x67c164497589e6 0x69c2e3857492ef 0x25ee1be885892f3 0x11d24bec5ff0b01) (w 0x5ec060497f81da 0x9cc10481ec9303 0x260e353823c8413 0x14844c2c10d0935)))) (q (q (q (w 0x262629d84b0930f 0x7f24c5c1030249 0x69c03a898d8b8e 0x264621a8556931f) (w 0x160a4c9c6950d65 0x1bec003499592da 0x191423a46fb8dfa 0x265e33585808dfb)) (q (w 0x7b24ccc37d08f1 0x266442c499b8332 0x1bf637e82c8933b 0x267e07684f31331) (w 0x268603a85c7078d 0x161c2f9837511e5 0xdf41e349a38b06 0x269e03a85c7134b))) (q (q (w 0x15124d4c06f0249 0xdf4420454588ca 0x26b61cb89a09357 0x1aca4d7c7430f6d) (w 0x10d431c49b187ee 0x26d64b689969367 0x6a4dbc07503fd 0x26e616d88ed0572)) (q (w 0x20d24ddc1e70479 0x3b423c49bd8dda 0x5224e0c9bd137f 0x3b413649c38262) (w 0x13cc34a89b4938b 0xdd427989c0936b 0x255c11649b5936a 0x2676376899c92af)))))) (q (q (q (q (q (w 0x26d44de84f301da 0x7b24dac5a30b42 0xf7433386ab046a 0x6c1c884670572) (w 0xdbc4cb8583007a 0x7b633580610332 0x270634a84f312d9 0x6f41c883df03d9)) (q (w 0x27044cb8583007a 0x19fc1b786bf136a 0x1ab423685a30b42 0x1a4c35941ed8cd6) (w 0x168e22085568b43 0x1bb44e0c6d710c9 0x27263768864938f 0x272e0cf83750b0d))) (q (q (w 0x273635382bb0ccd 0x271a4e7c6d71099 0x26d44e341ed83da 0x1cf411649d1857e) (w 0x274e32182e88e7b 0x275623a863d0d65 0x15c24ebc63f0d65 0x13cc4ce49d98c76)) (q (w 0x1dde3bb83d6933b 0x26724edc3250479 0x268440d499d83da 0x1bb44bd8859072e) (w 0xce4194823c93bb 0x79c17a89b913bf 0x19bc376885f13ba 0x1840cc836f136a)))) (q (q (q (w 0x26d64ce80e103da 0x237a4eec85f13bd 0x26e44ef89e18dae 0x6641b781e705ea) (w 0x1ada4dcc66f00c2 0x279623989e38c7a 0x1b5c46489a71065 0x273c07083971372)) (q (w 0x7b44e8899d136a 0x267609984e683db 0x160a4d3c6a50a7a 0x24fc16449b58bfa) (w 0x273e017807c9373 0xb224e8c25305b5 0x36c15e49e781da 0x27ae15582de93d3))) (q (q (w 0x27b603a80710f81 0x1a4f7c4f108e5 0x218a37ac6f70dea 0x7b437bc6df0dda) (w 0x27c6086849883db 0x27c24f9c9df05b5 0x27c24fac451072e 0x17c44c149f788a2)) (q (w 0x63c0c989e69307 0x1a9429e86cc93f3 0x7b44fa89428d4b 0x27d6084812483db) (w 0x4824fdc18106c1 0x66410449fd81c2 0x27fe22884988413 0x266a1d8c36f0761))))) (q (q (q (q (w 0xab41764a0180c2 0x26360d3898c9407 0x281624c864505d9 0x492503c38f0b0d) (w 0x3a40934a0980ea 0x28360be83609417 0x242a0f6c1ed1291 0x6641b786ed10be)) (q (w 0x117c25d866d00c2 0x283e28c84b09217 0x242e0f683a91215 0x250a508c12f028d) (w 0x242e1cb890b130e 0x2fa509c0610761 0x252c1634a158116 0x284c25d89529297))) (q (q (w 0x28124a9c9e10cda 0x1b5c45789e1821a 0x7441cb89530752 0x24d20f6c90b03da) (w 0x11ec0a68147010e 0xa8405f490b8902 0x254e2208554926b 0x5c2509c075024d)) (q (w 0x3842464a178206 0x14844194a19858e 0xd3c3664a1b9046 0x287e0998146943b) (w 0xf22510c10305d9 0x13cc35b4a2380ca 0x289e22f84b0944b 0xc5618a83130ccd)))) (q (q (q (w 0x245e1eb89170f19 0x1a9c50e4a298a5a 0xcbe19789da943b 0x160a4edc5f30d71) (w 0x22f2515c587080a 0x28be0f68a2d8dd6 0x28ba518c45f0915 0x12ec3484a2f8dae)) (q (w 0x19042cc4a338cda 0x14c42564a358932 0xc9c19a823c946f 0x28e61ba8588864f) (w 0xb6251dc97b08ed 0x28f611882b70396 0x28fe30786111245 0x11ca520c6410b39))) (q (q (w 0x19ac3484a43876e 0x291e33f85cd148b 0x1262524c09d0501 0x4c418b4a4b9482) (w 0x289e25c8a26949b 0x293e016802f05ad 0x1262528c131028d 0xc42c34a53873e)) (q (w 0x193433182d894ab 0x193433182dc94af 0x1c0e381800694b3 0x16ba52dc6830b55) (w 0x29762b285cb0d0e 0x166a52fc09b0181 0x274416e4a618ac2 0x14ce299890e93a3))))))) (q (q (q (q (q (q (w 0x30a487c6e510c5 0xd40a64a63889a 0x299e2b0859c94cb 0x27c2194a69873e) (w 0x15402c80b894d7 0x29b61cf89fe80b3 0x1b1a537c5650b51 0xdf44634a718d2a)) (q (w 0xd412a81ca94e7 0x66c15e4a75832e 0x1aae2f886aa857b 0xeca314c5ed0c51) (w 0xdc423543b386de 0xe461b6839088d7 0xe521c9c36d0725 0x6640f7439586da))) (q (q (w 0xed61b783b483df 0x72a305c5eb0c15 0x65c0e341cb832e 0x7360cb81cc838f) (w 0x7220e7c197039d 0xc4c4f441c9832e 0x27a63408a328627 0x17e22fdc5e30bf5)) (q (w 0x6440f145f98bc6 0x11761b4845c83c7 0xe9a1c3c365070d 0x63c0d843a786ce) (w 0x185e2f286168363 0x1852309c5e50c25 0x179c2b146158bca 0x6ce0c781b28ac7)))) (q (q (q (w 0x27720dac18f0369 0x19dc50349dd8fce 0x28ce2dc8a68940f 0x28fa11cc2391479) (w 0x19bc3194a3d8bca 0x242e1b6890a8c67 0x1a2c5c18f0b15 0x1be400347018e02)) (q (w 0x1e37f80068df3 0x8b237fc7390459 0x1cfc11647398e76 0x1cee3b983d6845b) (w 0xf5a39fc77507ad 0x1dec1eb47738ef2 0xf5e3be83d68eeb 0x11723bcc78108b9))) (q (q (w 0x1e1422e477b8f06 0x11763bf845c8efb 0x158a3bfc79b0ac5 0x1e642b147818f3e) (w 0x1e163ce85628f07 0x1cc22b1c7970ac5 0x1eec3b447318f76 0x1e5e3dd87aa8ed3)) (q (w 0x1cea37fc7bb0dfd 0x1eec22e473b8f76 0x158e3dd856288bb 0x1c52384c7bd0e11) (w 0x1ef439447158f7a 0x1d463de87508e53 0x1be23ccc7bd0f45 0x1ef439c46f98f7a))))) (q (q (q (q (w 0x1cfe3de873e8e73 0x1c5a3c1c7bd0f05 0x1ee439547178f72 0x1db63dc876c8e57) (w 0x1dfa3bcc7b90ef1 0x1ecc3d8477f8f72 0x1c363d9870c8f37 0x1a3a5c7b30e95)) (q (w 0x1ecc11640078f66 0x1dce3d98772845b 0x1d92392c7930e49 0x1e4c3b747658f26) (w 0x1c063c987008edf 0x1cba3bac7930ee9 0x1d84390472f8ec2 0x1cde3b087368e43))) (q (q (w 0x1d323acc7610eb1 0x220400d474d8ec2 0xf861f0801a8ec3 0x6a1b8c3710035) (w 0x1fac00d436d86da 0x1e7643f801a8f27 0x6a1b1c3630035 0xdcc00d436f86de)) (q (w 0xf6e1ed801a86e7 0x6a1f3c3e70035 0x21d400d479f903e 0x1eae434801a8f47) (w 0x6a3d8c8510035 0x223400d47b39112 0x1eee436801a8f73 0x6a3dec8790035)))) (q (q (q (w 0x20e400d47eb90e2 0x6e3e4801a903f 0xfaa00cc01907d5 0x3c1f547c98fde) (w 0x5600a83ea801f 0x1d821f5c80b0f91 0x66c18947619016 0x1e4e0c687928627)) (q (w 0xd8a3cec8090f39 0x6741b943638fda 0x1e060ca878086e7 0x158a3c2c1950f09) (w 0x6543c14563832a 0x1dfe0ca877e8f07 0x1e8a3cfc7df0f3d 0x1fcc3d547a38ffe))) (q (q (w 0x1ec63f387b08f57 0x1ee23d9c8130f65 0x1fdc3dd47b9902e 0x1ef640187bc8f77) (w 0x207a3e4c7fb0fd5 0x1efc00d47eb8fc6 0x18ce2ed86328037 0xb123dfc17b1215)) (q (w 0x22123f7c1a7125e 0x235c00780150032 0x6f415c82dc8ff7 0x9141fb89229013) (w 0x202e2b985750bc6 0x126c22c83a10df5 0xdf4464481f892e 0x21460dd82dc9073)))))) (q (q (q (q (q (w 0x224a434c5c31191 0x170c420486d8b86 0x21d62e188c690e3 0x1b1a43cc3750919) (w 0xe416c487f8c1a 0x8e611c82b71103 0x1aca444ca750299 0x2552446c5730c76)) (q (w 0x15d2485c45508a6 0x190416b8a3f833e 0x29a623c847301c2 0x255a49fc93f058d) (w 0xb6a53bc1d503b6 0x8f211cc2b70472 0x30a14ec29d0522 0x67c53a820100ca))) (q (q (w 0x41437d4a7983e2 0x29f61a0836094f7 0x24ea53fc435017d 0x3cc3d5493b8a3a) (w 0x48c0fb82ee9503 0x2a160ec8a609507 0x7fa543c2b71499 0x2552544c12505ce)) (q (w 0xacc4ab4a8b820a 0x6440c781fa951b 0x14ec2328966951f 0x44c06f49678d42) (w 0xae4549c4671523 0x16254ac0f3025e 0xa743eb40598276 0xbaa09dc80f11ae)))) (q (q (q (w 0x2a6623a8a978232 0x11ca54dc3f708f1 0x4243814a9d9216 0x49c09280eb01ca) (w 0x4140728120953f 0x1ac03387029543 0x2a7e5508a9f1547 0x1c0c159810505d5)) (q (w 0x68c0eb81d30e86 0x2a9610081ff0352 0x2a9e08282b505d5 0x2a8e5538aa31549) (w 0x154a552c4eb08e5 0xbaa554c4eb0a3a 0x2ab623a8aab8c8a 0x3c408480070e31))) (q (q (w 0x8045538025155f 0x2ac65448127024a 0xe4a559c17b0f89 0x7642ce4ab5807a) (w 0x3dc07f8362956f 0x2aee07e84889573 0x1fea55ec0ff0911 0x1ec255fc53f0a76)) (q (w 0x2b0600780150032 0x7f2561c1030961 0x64c0c782ed023a 0xdf41e54ac58322) (w 0x75c1764ac780ea 0x3ac0eb8a8c9593 0x2a9c54182ef05d6 0x3c00a87b89507))))) (q (q (q (q (w 0x22c05c4a8d91be 0x1ff2566c09b1597 0x2b3e0c781950ae6 0xbb453dc10914f5) (w 0xad4078812295a3 0x7f40d48ad105c6 0x3844ac4ad18e2e 0x2b4e15c866692b3)) (q (w 0x236256ac4f30aad 0x2b5e2f185e90d6a 0x1bfc56cc74f063d 0x50a56ec30715b7) (w 0x1bea56fc0b902b6 0x1cf40eb80eb01ca 0x18f434c82ed08ea 0xc0c56d4ae18c7e))) (q (q (w 0x2b865418ae10d6e 0x7cc39e8ad105d1 0x18ec34c857303f2 0x8b43ae4ae38c7e) (w 0x2b723aec303068e 0x2b7635c86b30bd2 0x2b9620380370725 0x19ec07e814d091a)) (q (w 0x2ba62f486b295cf 0x251c35b86971451 0x2bb6159864695d7 0x1cb2577c6990d6d) (w 0x1b32578c1b50e02 0x140c3fd4af38d0a 0x44c08a888495eb 0x1d1c1a1873895ef)))) (q (q (q (w 0x9142f182871506 0x98c13286c69507 0xda41b2847295f3 0x98c13286ca95f7) (w 0x18fc31e8a9895fb 0x88c11482869533 0x2c06070812695ff 0x7f2581c2ff05ad)) (q (w 0x2c1603381250096 0xa1c2fd87990e8d 0x2c1e12283f30f33 0x2c1c584c37d12dd) (w 0x2c2e2a6817715fa 0x20e4177811908f1 0x2c1c36a826304c2 0x25bc36a8838961b))) (q (q (w 0x5dc5638b0b161a 0xcec17f8a689073 0x20e60f8883912f6 0x4643228ac91215) (w 0x10dc23c847301d6 0x20445398ac70876 0x20e657d883911b2 0x2c2e39d87a10bf5)) (q (w 0x2c362f1824507e6 0x2c34587c45312c5 0x155c2a9841515f6 0x2c2a41cc8391612) (w 0xcec5734b0b8bc6 0x1b9c429845f0a26 0x9145854b0d82ea 0x9844b98af89623)))))))) (q (q (q (q (q (q (q (w 0x13c1d3497384c6 0x90440581fd0ac2 0x1dac4b982870442 0x106428e873f0e8e) (w 0xf2c1e483791627 0x18543624b158a9a 0x202c31d8561162f 0x1eb414382210482)) (q (w 0x1d12405c73f0e8e 0x15da58cc2870dfe 0x1eb406486f9004e 0x190430a812309ae) (w 0x15cc0ec81d705ce 0xd0c58c824103fa 0x202c34d893b0d8a 0x154421d8437160e))) (q (q (w 0x1b6c4728973162a 0x2044443886300ea 0x20e40bb8b0d11b2 0xacc1a182e88193) (w 0x1bd438980f089af 0x4940fb82ec9017 0x2c560138126961b 0x90437a8745050d)) (q (w 0x15c42b983650702 0x1c0c1c089a09637 0x179c1b583d71626 0x49406381091636) (w 0x147420a8075024e 0x2c4e21d8973160e 0x2c6e4b98b07159e 0x6a43814b1d8882)))) (q (q (q (w 0x9843d4888b03fa 0x2c1c2fd86d5044a 0xd944d04b1f848a 0x1d2c57f4b2186ce) (w 0x1e462968a290f22 0x15cc323819f13d5 0x2bfe1c0880a93d7 0x6a41d387030ee1)) (q (w 0x158457f85771342 0x1e4426884d313d6 0x42458f8acf1642 0x49c09280e1018e) (w 0x19d420a82bf00ea 0x2c74220843b0666 0x15ca3c8c5530aae 0x1b4443249eb8bce))) (q (q (w 0x2c7e1c086f8963b 0x1e442208b1b1639 0x3242ab85531072 0x20442208b128f23) (w 0x2c6e30a86c69627 0x2682591c6430b39 0x42425b839715fe 0x49c09280c70206)) (q (w 0x2c4c472868500ea 0x2044443889d08be 0x155c2a985190f22 0x32615f88390192) (w 0x17d4143874d07ad 0x1acc57c82430bc6 0x1a544a3851d0a46 0x98c13082ee8f23))))) (q (q (q (q (w 0xa1a570cae11073 0x1be40fe874704c2 0x42423c83850ade 0x2b8408e8119020a) (w 0x2b7257fcafb048a 0x1acc1218a9904c6 0x178c57f4a998d72 0x5dc15f8ac51532)) (q (w 0x2c64182864695ff 0xda43f4887b06d6 0x251c3c88af90486 0xac37d487b8d2a) (w 0x15ac08e81190212 0x191c17580830ad2 0x1d1c3a483050e12 0x1d741438b19154e))) (q (q (w 0x6a40fe4b13848a 0x1d5408e8109000e 0x98418f8aa705de 0x1344589822704c6) (w 0x17d45148aeb0d2e 0xba2575cac5048a 0x2b8c0f98b2584c6 0x1acc44682430c7e)) (q (w 0x2a9c22e4ae38d72 0x1a6435b8b130eba 0x9141438b190e8a 0x1bec3a94b278bea) (w 0x7f435b81a9063e 0xba408e81090c7e 0x9845538b2985de 0xf4c593822704c6)))) (q (q (q (w 0x2b14571824515d6 0x2ba62f18ae895c7 0x213c575c6db1115 0x2bfc43d8ae3164f) (w 0x2b8e57482bf02ee 0x2bfe0c8818f03f9 0x21ee2ab844110f5 0x17dc595c2430d71)) (q (w 0x2ba45878a28965b 0x2c3e57d8557082a 0x2cbe2fa838312dd 0x1d457f4b0f961e) (w 0x268454283a695ff 0x31c07880010702 0x185c03a8127024a 0x1d1438a87690f2e))) (q (q (w 0x105459682870e8e 0x1d4418f47158aae 0x1dc41d389a08ea3 0x15bc0848a850e06) (w 0x4940fe81050352 0x28a434b86b300ea 0x155c593841515d2 0xfbc4ec86b28ed3)) (q (w 0x9843b449a18bea 0x268415f871504ca 0x1c5657f8ae30aae 0x227a3b4c56b0c8d) (w 0x110438a4a858db6 0x2b8c2ab887b161e 0x2b1458c47158192 0x251c4778afd0606)))))) (q (q (q (q (q (w 0x2bf62a0886495c7 0x9845538b271651 0x2c3e596822704c6 0x7cc0eb8b1f0ae9) (w 0x1d74320845b05d2 0x2c8435b8b130e7e 0x1d1c34c82b3086e 0x2c3c1438add1632)) (q (w 0x26840bb8b2d15d2 0x15440bb8ae3158a 0x2ba459687150aa6 0x1672064c2bf0192) (w 0x2c744314715809a 0x1ac0758126961f 0x2c762b085729627 0x2c7e20c841d0b31))) (q (q (w 0x284a593c3a70791 0x1ac58a4b299016 0x1c560258714962b 0x7e43218b070ae5) (w 0x2cb60928b0d1072 0x2b3a598c54111c9 0x15c2112c225160e 0xfe42bb4b338ac2)) (q (w 0x39427e4b3587ea 0x1ddc3b986fb0f12 0x2cde373884e8f13 0x32c22e4b39910e) (w 0x1e62237c46f0996 0x41437c4799848a 0x4943a38b3b8212 0x9040fc81a9050e)))) (q (q (q (w 0x2a2c5864b3d831e 0x15dc32185e7162a 0x2cd45888acf0ae6 0xfec0424a8b960a) (w 0x1c3c3838099015e 0x42408286f90dea 0x7e40d48b3d024a 0x148c545818f0482)) (q (w 0xfee2a585490992 0x190c2388a830ae1 0x48c17782ed15a2 0xa1c3a481f303f2) (w 0xa1c3a38b3b0482 0x2c9a383c2410352 0x1dbe30a87b50ede 0x75c3b7841b0791))) (q (q (w 0x7f2541c2ed03ee 0x1b14541811d05ce 0x15cc321863b0d92 0x1c1c59a8799163a) (w 0x25cc0bb854f158a 0x1ebc20b86148e0f 0x18ec58a86fb0d8a 0x15cc2bb8b05020a)) (q (w 0x89459e8b2d163a 0x15542208973160e 0x2ce44b983fb0e0e 0x1b12112c0c9057e) (w 0x23721fdc5e90bca 0x1c1e46c885d0daa 0x1b443ccc6e710c9 0x1d1c59d82ec9507))))) (q (q (q (q (w 0x2a2e58c82870566 0x2a0c43186db11c9 0xbb40fb812295a3 0x8961128ad083ef) (w 0x1c52583c3f90ae1 0x117c2464b118ac2 0x11bc0668122964f 0x1ad42b5864708ba)) (q (w 0x1d1458c83090606 0x152c14388ef07f6 0x2be427684f302ee 0x2c5a066c2410d2a) (w 0xa1c05785490872 0x1e5c386874b010a 0x12458887130e32 0x49c063880b01e2))) (q (q (w 0x7e40d480cd024a 0x2be427a84f30482 0x1d41e440498d2a 0x155420b86c4815f) (w 0x178c4f540cd8a46 0x17dc12186b48613 0x2c641a188ee8873 0x1a5457c81770a96)) (q (w 0x7641738b1a8ad7 0xa1c03781fd024a 0x1cec39f87450f5a 0x124184856b019a) (w 0x2be427684f5057e 0x2aba024c6950872 0x15ae0928127018e 0x19ec22f80fd10f1)))) (q (q (q (w 0x6543f885750e1b 0x1d4456b4713831e 0xa1c54587470456 0x1ad42b783ca8e33) (w 0x1c31f8755063e 0x20e455382e90212 0x153c38c822704c6 0x1c4c35682bf02ee)) (q (w 0x90427484f31642 0x7ce0d481f303f2 0x1ad238cc6af0ed1 0x7cc2b5474b93b2) (w 0x13cc5908713057e 0x7ce0d481f909d2 0xdb20fcc0c71015 0x1ac42bb456b807a))) (q (q (w 0x1da60828b288ea3 0xc343a3871b0255 0x9143588b19050e 0x98417282e70c76) (w 0x2c540fe85750aee 0x414184876900d6 0x1e5e22083ca8ed3 0x1bc09381f9162a)) (q (w 0xafc5828a090ed2 0x13cc3898b2109da 0x257c21c476989d2 0xe0401544398bee) (w 0x1d1c38486f90106 0x4240fe8261050e 0xae08e8119020a 0x191c35a85690795))))))) (q (q (q (q (q (q (w 0xbac237811f0eba 0x1a64159874503ee 0xac41c8b19050e 0x1da40bb854f0872) (w 0x1c4c02481f30612 0x89427984f51642 0x7f2015c0c909d2 0x941d3804983b2)) (q (w 0x1ddc02681f90eda 0x153c21b8125024e 0xdd403a83cb078e 0x224c33d80fd164e) (w 0xafc27984f509da 0xac43987fd1182 0x1b9c42c408389d2 0x7ce03389f48193))) (q (q (w 0xac04180c9118d 0xf1c58a83868107 0x12dc1cb80750876 0x7f2064c89308be) (w 0x6d458241f7804a 0x1d0439e87010e56 0xebc34384b6844b 0x2a540ec87a3117e)) (q (w 0x1ac093802503fa 0x21cc3fe8703003a 0x11be082810303e6 0x1474384c43b07ad) (w 0x1d9c06486851192 0x21cc460810308de 0x105428c889308be 0xad4035880a8193)))) (q (q (q (w 0x32458681250242 0xafc0f985530aae 0x1e8a064c8730ffa 0x11be0078019002a) (w 0x1d341e583f707ad 0xa1c2a685230a3a 0x251c359824315c6 0x25cc03a88c70d2a)) (q (w 0x5dc36d88c90dce 0x216443988c10192 0x1aca064c02b0106 0x10fc34c87138bf2) (w 0x2caa112c287044a 0x1b6c464443f848a 0x10fc112476992e6 0x20e637388c6844b))) (q (q (w 0x230415f8769044a 0x2a7c3d4855710b2 0x21cc55086f90e8e 0x89658981f30ffa) (w 0x1d3408c8a9b07ad 0xa1c57085230a3a 0xafc21f8a9915c6 0x23243b4883902ee)) (q (w 0x216406482250db6 0x23043fe88730106 0x1864366402b8056 0x3261ba8b268107) (w 0x8960d4806b0401 0x7e20fac1f505d9 0x7fc09281270096 0x3fc3d94747951e))))) (q (q (q (q (w 0x2c0c0cf82008e9b 0x218c429833b01fa 0x1d43a3476983e2 0x1d1e15f82251642) (w 0x1d1a4afc18114bd 0x10dc2aa47478056 0x179c186873c93b3 0xc8c2fd85710c76)) (q (w 0x68c0e982e50256 0x49c10081ff08e2 0x1e9403a8a89024a 0x1c37d871f0eaa) (w 0x2c4c5508a8f1672 0x13cc27884eb03e6 0xc8e01582bf0e8e 0x214c03a870d0795))) (q (q (w 0x1c7e07e848c8e1b 0x106c3b749eb88be 0x2a1444e86950d8a 0x27ac0e981d90dce) (w 0xf2402783cb06ea 0x1c3403a81ff0a96 0x1dbe01584e90a9e 0x57c09180e1028d)) (q (w 0xcc425984ad0206 0x1924327867b098a 0x1d41e483970ede 0x5d427485470e1a) (w 0x2c0a0afc3230a9e 0x2b1c0af470d9112 0x15aa0afc3230a9e 0x14642574323832e)))) (q (q (q (w 0x1dbe42f8ac08ad7 0x25ba444cac30249 0x15aa52fc3ef07e6 0x12c485456b872e) (w 0x7fc57d84730bc6 0x297c21b896f024a 0x63c09380eb0796 0x1d1c03a837d0402)) (q (w 0x1b323a3c15f0056 0x1a1431083510d26 0x251c4328afd0d6e 0x3f4386831913ba) (w 0x1d40f888530ed2 0x1d7435b462182ea 0x1cfc39c8aa30d3e 0x10dc1d3876b0ee2))) (q (q (w 0x15bc2fa83c70796 0x7640e981d715ba 0x8040d181ff151e 0xafc34fcae900ea) (w 0x185418189ae8ed3 0x1b2413785970ee3 0xf2c2a684370d8a 0x1a54359856f078e)) (q (w 0x2a3c5748769128e 0x1d410081a303fe 0x26be22f8ae68ed3 0x1ebc30a49dd913a) (w 0xcc437389dc950b 0x1884590876902ea 0x1886015815f0e8e 0x297c21b804f12a9)))))) (q (q (q (q (q (w 0x2b1c1e3845308aa 0xdf403a81ff08e6 0x277629186c892ab 0x1f6a544c30305d5) (w 0x178c4aa4a8b8552 0x25561be896f15f6 0x1d4100818f0352 0x18860af802b0c42)) (q (w 0x2a3e2f185e70ae1 0x2c3a54cc69d0d8d 0x1a7e42782bf0d3e 0x8f254dc95510a5) (w 0x2c0c53c824f052a 0x251c22383190472 0x140c28888630ede 0x7c433d851301fa))) (q (q (w 0xbfc54d885f0fce 0xac0f882250d3e 0x1f940ba862102be 0x8e63a381770f8a) (w 0x111c0b5813f017d 0x45404d80150a7e 0x27c22380be8d3f 0x186c1d4843294f3)) (q (w 0x2a6e29f809f088e 0x234434f87b3001e 0x14442898a9511b6 0x2a860ba82a90a06) (w 0x5dc55085130fb1 0x2abe373889c9543 0x7fc3b481d91542 0x89403a89551642)))) (q (q (q (w 0x18843a38239158a 0x21640afc02b02be 0xfbc1f988f2844b 0xafc03a8ab08473) (w 0x17e2310c8730ffa 0x9343a3c7750f4e 0x251c35982390ed3 0x1a5455484f30aae)) (q (w 0x230434a80cd0c42 0x188636d88c910e6 0x20e24aac7b70c29 0x1db43bb46218c42) (w 0xf2c1e48377074e 0x2a862a685230a3a 0x1b242a884170ee1 0x74c0eb8aa10d8a))) (q (q (w 0x91c03a81ff03b2 0x80434a84f3128e 0x1dc6449883900ea 0x21cc3fe88c1135e) (w 0x5d419886db1192 0x3c3d148398c42 0x230c28185110d3e 0x22fc41c8a9b0ee2)) (q (w 0x232403a81ff03b2 0x1f3c54a82a90db6 0x894310817502ee 0x57c46087fd10e6) (w 0x1ada015c5c90056 0xac42a415f8d2e 0x3c00a87ba844b 0x2b9a310c8a90032))))) (q (q (q (q (w 0x53453a82df0cca 0xcc407e817d0ee3 0x13a4279888f0cf6 0xd0c18f47cf83e2) (w 0xf5c3ab8aa31073 0x26842fb88bf8eea 0x251c359851d10f6 0x3343e785530aae)) (q (w 0x21ac3fa82bf0d2a 0x89436d88af114e 0x1f3e01588a30b8a 0x22b243dc1870181) (w 0x8943e789af8dce 0x3f43b842258056 0x13cc447867b0f9f 0x22fa550c17509d2))) (q (q (w 0x251c291851d0f22 0x171435985f70bea 0xd1456d47918d2a 0x17dc3c888ef0686) (w 0x1a5455089470d66 0x21ac3fa81f1057e 0xcc436d88af114e 0x26bc451885502ee)) (q (w 0xae015822510aa 0x50a112c43b0aad 0x1d41e5479181f2 0x26be0158860917f) (w 0x12da550c65b0d99 0x113c2394aa388be 0x226c262837d0962 0x1cec3c384fc9563)))) (q (q (q (w 0x2b0e22984729583 0x12ba562c6a30d79 0x2b9a56dcaf7157e 0x2b7619881870a22) (w 0xac570c6db11c5 0x5f45734ae3935e 0x13cc44d845f0662 0xe041e34b0389d2)) (q (w 0x2c362b08574960b 0x7444285030d3d 0xcc454a8add15ce 0x2a7c44d81f908be) (w 0x6040f98127024a 0x10ec3eb83d70552 0x147458185570882 0x235440682bf0a46))) (q (q (w 0x26bc455888311ae 0x2a7e571802b00ea 0x2b9c22081870fad 0x226c22f85550662) (w 0x2a7c2a984e909e6 0x2a7e01589af1156 0x2a7c571c6e711c1 0x1aca4d7c9af0056)) (q (w 0x18343624a9f87e6 0x2c561cb84ae961f 0x117c5738add15e9 0x21c05f4af58662) (w 0x27c22383e1162f 0x2bd456e85030d3e 0x235c407845f15ce 0x1a7e1548a950662))))))))) (q (q (q (q (q (q (q (q (w 0x56c28b83ff017d 0x21c0a1814d09be 0x2c0c5588af701f2 0xcc446285470d5a) (w 0xaa43438ae31563 0x25ac16f4add8d3e 0x2c0c55886490cb2 0x231444d837d0662)) (q (w 0x233c586819f15c6 0xdf42e382a915ba 0x1a7e462869f1136 0x26c0b1879100f9) (w 0x23422580bf0186 0xcc40f8869f157e 0x5dc43087d70552 0xac45589af02ea))) (q (q (w 0x122c20183928057 0x2c07b869f8912 0x26be30e85b08f23 0x2222558c375078d) (w 0x2226340845f0976 0xc8a563c5c7158d 0x3c1c94add802a 0x1224245840315c7)) (q (w 0x148c28e877495eb 0x148c28e87769607 0x2ca649d87769637 0x214a595c43b0795) (w 0x222603a802b1112 0xba2552c4531549 0x13c41124b2d8566 0x237c00c8a8c844b)))) (q (q (q (w 0x3ac0f98a9c951b 0xf2c09384370876 0x218a54ec5c709e6 0x213c3f28a9d0dbe) (w 0x22244bd885910ba 0x2bd2444c0750056 0x2a7629d853f1602 0x2c0622f84bb0911)) (q (w 0x117c25d885f1539 0x1d4015866f10a6 0x15044454a9d9112 0x2cf627985529677) (w 0x2cfe28c86df10c6 0x2d0629d853f0edd 0xac4448b3f1539 0xa7c149823c9113))) (q (q (w 0x66c0cb82d8953b 0xac3768888967f 0x2d0e1cb84b69113 0x107c05d4b458206) (w 0x12b40438031013e 0x140c5a083930ede 0x3f42458b010806 0x1a04337845f0976)) (q (w 0x113c4d684ac968f 0x13cc340868f08e6 0x27924d6c6df10c6 0x171c534ca690632) (w 0x20e43644b4989e6 0x17dc22983d70eb2 0x27944b7843708e6 0x14645a0855107da))))) (q (q (q (q (w 0x13cc34a8b49135a 0x1b7c36b886310ca 0x171c42e884f057e 0x1f145a3885312f6) (w 0x1bb40bb817510b2 0x2cfa41cc8890056 0x3dc1b748898662 0x2d1e34b86b2935b)) (q (w 0x16bc2d4827b1335 0x2d2e28c85549693 0x1aaa440c88105b5 0x119c1b84b4d89ba) (w 0x2d3e34a86c488cf 0x28a25a8c08d0299 0x27405f4b538876 0x27ca5abc29516ab))) (q (q (w 0x20e442a49f381fa 0x2d6e36f88ac96b3 0x2d625aec09b0171 0x1e5a015c02b0dda) (w 0x10642aa479780e2 0x6c25b0c3c316bf 0x10dc5b04b638e5e 0xde42fa857096c3)) (q (w 0x2d9e57d886696cb 0xe4a5b4c3970959 0xd941e14b6b880a 0x1a41d34b6d86ce) (w 0xe6c1e14b6f8786 0xf2a5b9c43716e3 0x2c7c2aa4b6f96de 0x17d41c188f296eb)))) (q (q (q (w 0x2dde0f082ec91e7 0x1d0439e870114f6 0x105c209859896f3 0x185a5bacb7516f7) (w 0x14e42564b7d8f5a 0x2e0612581b096ff 0x2e0e1c280eb08f1 0x1afc2d48a2f0b55)) (q (w 0x5dc4a9467d8cfa 0x5ac13e80a6945f 0x19b424540a782da 0x2e162ff858484fb) (w 0x5a25c3c5f30ae1 0x13cc4184b89813a 0x12c421383b29717 0xe6c2cc4b8d8966))) (q (q (w 0x2e462de8828971f 0x161a5c9c6e71035 0x11842464b9594b2 0x290652088e6972f) (w 0x2e6630081c30b05 0x2e6e2d481ed0b55 0x265a5cec5650b05 0x12ca5cfc5cd0aca)) (q (w 0x3cc3cf4ba188be 0x17342b28b9a9747 0x92c5854ba58cfe 0x2ea63958776974f) (w 0x15d25d5c3750909 0xa741b04bad86fa 0x12e44964baf8302 0x2e8e07c8ba2925b)))))) (q (q (q (q (q (w 0x2ec626484d108e9 0x2ece0c8819305d1 0xf145dac0710f8d 0xd941b38435089a) (w 0x2ed65da8124976f 0x2ee61b4836713e1 0xd941b480ed08ed 0x2ef6378886e9777)) (q (w 0x2d9c373888709e6 0x15943334bbf88da 0xec2444bc18cd6 0x2f163368bc3890a) (w 0x2bea5e3c1d905d9 0xae41914bc989e6 0x2f2e24682d705b6 0x219a5e6c0fd0662))) (q (q (w 0x2ee44354bcf88ee 0x21dc55b881c97a3 0xd9c2da85d10bba 0x2f244334bd386d6) (w 0x207449b887297ab 0x16d42e485c300ca 0xd941b383c3078a 0x2f5e4f8886a926f)) (q (w 0x34e06980fb06c5 0x2db25ecc1bd05bd 0x1a0c0414bdb8b7a 0x2f76225840e8107) (w 0x15d25efc0a502e1 0xd9c4a64be18b8a 0xc1c5764be386d2 0x2f961568646860f)))) (q (q (q (w 0x12625f3c36b06d2 0x2bea5f4c36906ce 0x207257dc86709d2 0x17241e34beb97c2) (w 0x2fbe1b2836717db 0x20725f8c6870965 0xd9c55b4bf38b92 0xbc416b4bf586d6)) (q (w 0xae41b14bf7837a 0x2fe616b82db038a 0x20745f7c07517dd 0xb5c5fec2f117f7) (w 0x6ec5f54bff8666 0xdac1b28c0186c6 0xbc45f54c03833e 0x21cc60180db05b6))) (q (q (w 0xccc33a836b06ca 0x14dc5ef4beb833e 0x2fac5fb8bfa8a6f 0x2fea5efc33317fe) (w 0xd945f04beb837a 0xcc416d4be186d6 0x2ef25ffc2f117f7 0x2ffc33d88671792)) (q (w 0x21cc06d8be1103a 0x67c5f588731802 0x2f7c443836b06ca 0xbc4590881c977b) (w 0x2f26439833105ae 0x9725eacbd510dd 0x8f400780930c12 0x1b34313862506ba))))) (q (q (q (q (w 0x222c59d8877069a 0xadc323869517ea 0x2fcc32c82ab0cbe 0x2fdc5fc82df103a) (w 0x21f43f683630662 0x19e4443836b06d2 0x4cc5ef8bbd1792 0x36c5fe82dc8fdb)) (q (w 0x2ef45e486790fda 0x2ae45e740db97a2 0xd941b480db01c2 0x1fb633988e881b7) (w 0xda4323869515d5 0xab459b888706d6 0x36e42780db106e 0x12ec22f85131785))) (q (q (w 0xd8c3348be310d6 0x1b8443786cf1116 0x20745dc8b588d9f 0x3e416f82f5038a) (w 0x23a6334833b1102 0x20dc575cbbb10cd 0x220c367836311d2 0x1c409346cf81b6)) (q (w 0x1b3c370886e91d3 0x2d9a367c0db1106 0x207259bc4e90a26 0x3e45fc88ed1072) (w 0x53c258483990d6 0x3c01b853f029a 0x20745ac86050b0e 0xb34347868d05ea)))) (q (q (q (w 0x21f45dc886b1072 0x1b8443780f90cc6 0x2cdc35e86590cca 0xc4c334865f0676) (w 0x36c44181330d9e 0x36c44186e306c6 0x1a0425d84b0829f 0x19a607689028c0b)) (q (w 0x1272346c1750299 0x4bc0a7449d821a 0x1224201848a829f 0x122c22f8bd68d9f) (w 0x1b86336836906ce 0x2c844f482f71039 0x21cc5dc886b17a6 0x34c42786e1071e))) (q (q (w 0x34e06d888306c6 0xd9c06984bb17ad 0x4bc06d888306d2 0x34e0a7888717aa) (w 0x53e1b483670939 0x14640a7853510d5 0x220c37580d2829f 0x17c25840d381b6)) (q (w 0xeac25740db895a 0x36a370c115093b 0x1b8e340845f0976 0x86241cc6ed109d) (w 0x2e92439c065054e 0x12da43fc69510fe 0x186433e4b21822a 0x5d40c18bb48cfb))))))) (q (q (q (q (q (q (w 0x2cee08682ea966f 0x11043e3807712bd 0x20dc1788937086a 0x222c34a8647055a) (w 0x207459c82a50db6 0x213c1b5836917de 0x24de5df88668f8f 0x34a4afc3ab096d)) (q (w 0x2d6641c88830f8e 0x2ed627284df0911 0x21ba5dec0a302e1 0x15725e4cb590dca) (w 0x141c21a82e5166e 0x543238b6d0b3a 0xeac34a88770b7a 0x36c257888b0d0e))) (q (q (w 0xd9c22f84b90a66 0x14d41b5836910fa 0x2f6c43b4533822a 0x12bc2ae83af086a) (w 0xebc0f48a5c966f 0x14cc57d8b3696db 0x2ee443581150a6a 0x2d9a0c2c1850266)) (q (w 0x213a299c4e90a16 0x21bc5e48887030a 0x20e444180d316b2 0x21ac25c893681a7) (w 0xcc45fb41859772 0x213c0c280d2910f 0x51a069cb5910de 0x213a0c5c18b0662)))) (q (q (q (w 0x1bc0934185830a 0x2edc0a7855c926f 0x12220a7c18502fe 0x14cc0a7418588c6) (w 0x14ce2b28586829f 0x139a57dc46501b5 0x17543484b378a02 0x2d9e24082dc96b3)) (q (w 0x112c5dbc08d0185 0x2efe5df884e9793 0x220c0a787c710dd 0xbc4428414f9072) (w 0x2a441b18bef103a 0xaac33d814f1572 0x1a545f38647106e 0x21ac22f86db1116))) (q (q (w 0xda44278b391772 0x20e444180d306d6 0x1612069cbbf10ce 0xecc256414f833e) (w 0x20e64cd85aa8f8f 0x2622428c4f308e5 0x1194258486b88ca 0x2a4631585829313)) (q (w 0x71a55cc4e90d79 0x16f42cc4bbf84aa 0x2f463008582979f 0xbb25e9c4810b0d) (w 0xd3c5434bd59212 0x8f44c189df150f 0x119a5ebc2a1052a 0x1a1c25784b1075e))))) (q (q (q (q (w 0xebc04d891e88cf 0x6f415b82d8923f 0xa5e145829697b7 0x2f7e0f3828f0435) (w 0xec25f0c6830b51 0x2f8e2d585ad0d0e 0x2fae1fc84c907ad 0x2fce30c86830b61)) (q (w 0x2fd61a183451245 0x15525fcc03d038d 0xb725fec3c9023a 0xcb45624bff81fa) (w 0x13cc4f24ac5847a 0x118c07b87049803 0x242648482ea8e0b 0x11945bf4c03821a))) (q (q (w 0xc7435b4b7f8d0a 0x18263048588980b 0xc74162824b0d71 0xbb40278498980f) (w 0xae43c94c098222 0x303608682ec9817 0x2eb2607c52111e1 0x125a5d6c195031e)) (q (w 0x199416e491b9236 0x64c0c882ec9823 0x5400c87929827 0x7141c84c15801e) (w 0x306608688f0982f 0x30360c981911819 0xf0a48fc077123d 0x1dcc3bd4c1b87ee)))) (q (q (q (w 0x307637387e48ee7 0x12da202c4050721 0x1f9260fc6cd0cba 0x14fc60a4c218dda) (w 0x1b1260ac8070a76 0x303a611c6950a42 0x30343fa4c0f821a 0x309e279890c984b)) (q (w 0x30a61be85c314d1 0x30ae1978bdb0479 0x85c2c181e70c02 0x19e42b282f1037a) (w 0x17243fe87dd054a 0x201c0c685b50b86 0x30b63f28c21101a 0x180410b81e71855))) (q (q (w 0xbc4403818d054a 0x19e40de85830fca 0x2bfc3ee85cf0aca 0x293c6054c2b985a) (w 0x7a40f3832f05b2 0x201c0c68217043a 0x1f92605c7e505e2 0x27403d4c2f941a)) (q (w 0x16c414080571863 0xcbc0f3861d17be 0x174c60581bb185e 0x2eb43f8867b054a) (w 0x1f741788c2b0ffa 0x30b45d98aff0682 0x1a1c3f28807031a 0x26be0f389ae9817)))))) (q (q (q (q (q (w 0x2f6a605cc0b1849 0xc961788679064a 0x24f25edc3b70aa1 0xb4093879302ea) (w 0x1e4a49ec06501c2 0x19e44048a5914aa 0x176410b821d00aa 0x201c0c68325052e)) (q (w 0x20260de87e505e2 0xb43c980d11279 0x7bc13b82791012 0x176410e821700aa) (w 0xbc40de8325052e 0x302c3f28807031a 0x1f742df8afe831b 0x2004610880d031a))) (q (q (w 0x132c3b9418d9816 0x205434a89470c8e 0xa9461783190db6 0xd043ee841b05e2) (w 0x2bfc5d6859b0b3a 0x64458e85f51766 0x6540c780050326 0x307440888050fd2)) (q (w 0x1ff42db8c0d0fca 0x30844068c0b1002 0x10a41d8418d831a 0x2bfa403c5ab0f27) (w 0x1b6c3f248098b92 0x29560df8584927b 0x2bfe0c689f90fc1 0xb225d6c4f308e9)))) (q (q (q (w 0x6343f0818f0326 0x14841cf89849817 0x104c31e894c930b 0x174433e494d819a) (w 0x3096279894a8cfb 0xe42511c3971445 0x19dc5724c2b807a 0x2b96244814d090e)) (q (w 0x1aae09986ab0ccd 0x3052189c3150626 0x5b40a181470816 0xd04081817d0626) (w 0x1bcc5d982ed182b 0x159433b893d183a 0x170c40087fd0d0e 0xb1418c81910b7a))) (q (q (w 0x1fc425c845f01c2 0xb2460687f513f2 0x63c0c98c21101a 0x2eca616c18d0fc2) (w 0x19dc2b28c13182a 0x3084379845f031a 0x30343fa86870972 0x14743bc8b1a9767)) (q (w 0x303440287e9000a 0x154430689b29827 0x17cc3588c130d8a 0x2ecc3fe8acf16ca) (w 0x38416283190ba6 0x30b43fc818f0592 0x1fc425c86f3054a 0x191c60687f513f2))))) (q (q (q (q (w 0x6540c988110d2a 0x6343f088090fba 0x26ce610880d102a 0x15d460986b117b5) (w 0x6540c78b65163a 0x47c1fb83ca959f 0x10d42a885571826 0x1a5435985f30c72)) (q (w 0x13d427687729767 0x2b3c3fe85d91766 0x16742cd841b0c1a 0xa9432389b31002) (w 0x64440886f30d2a 0x20143f48195000a 0x63c0c982c9058a 0x27e43f884b90ff2))) (q (q (w 0x6343f088090fba 0x20546168c0d0fea 0x24f460e8c21101a 0x155c21d8c12800b) (w 0xc6457284e90aa6 0x5f434a8647058a 0x1fc4373845f1022 0x6441768aff0232)) (q (w 0x1fd40ca818f0326 0x6343f08005181a 0x302c07086f10ff2 0x24f440a40058fca) (w 0xdac3c24005800a 0x63e1b5877e831b 0x158a0c8c36b0f01 0xdac3c1419386d6)))) (q (q (q (w 0xdae3368b00832b 0x27aa2b1c45f0c09 0x16dc53346058cf6 0x1e062db8b108eff) (w 0x2f023c1c67f1735 0x19ec55e47858cfe 0x1f8608a891e8fbb 0x2faa3f2c5d317bd)) (q (w 0x174c4d747e98bc6 0x1fd62db8b1c8fe3 0x23ca3c8c67b0f21 0x19ec4f947f989ee) (w 0x200633d8bca8ffb 0x2c32402c67b1799 0x90421c48098b76 0x1fc00480808873))) (q (q (w 0x16b432a85b080ff 0x16b623187908103 0x297a2d8c4f7165d 0xfc44d0479187e2) (w 0x8e627b8238901b 0x522408c1a704d9 0xf5a40ac403080e 0xcf2479c4eb09e2)) (q (w 0xc7458c433d8ac2 0x2b7248fc0050636 0x17245c8493d8032 0x31c38a89569343) (w 0xb2416282630606 0xab44b482ed03f6 0xb124abc00503b2 0xab44ab81fb0486)))))))) (q (q (q (q (q (q (q (w 0x7c164495783b2 0x7f406982ad12ae 0x15840ec85bb12af 0x6bc16449af834e) (w 0x27ae22889629367 0x76e0ed806703f9 0x28ca4f9c4350791 0x1d409149f983b2)) (q (w 0x100c6154a5f821a 0x1164083849894cf 0xc0c5bc4abd873e 0x1417682eb03be) (w 0xc0c18282e8959f 0x274e4e9859a95bb 0xe4a57fc26504c6 0x2c06367803d0afa))) (q (q (w 0x1584588c39f0b31 0xf0c2278878965f 0x4340914879892a 0x11be461846e9723) (w 0x20ca5cdc107092d 0x1e342954bb38b8a 0x3fc4d64bc18e7e 0x13dc4d88472935b)) (q (w 0x2f3612081b49797 0x3ac07680e515e1 0x7fc0fe81230482 0x2f52578c00500ea) (w 0x189c3664bdb821a 0x15c412585fa97bf 0x6a5f5c6410aea 0x1f5400a800f0032)))) (q (q (q (w 0x132c26885509817 0x304e268877a981b 0x30560298057095d 0x2c29a811308cd) (w 0x241c3634c1d802e 0x149429389229843 0x170c1e14c2b800a 0x1934330848c985b)) (q (w 0x15541f88552985f 0x28f60028a3c9867 0x1bd253bc00514ed 0x1400346f5800a) (w 0x1be600286f8800f 0x1c0a485c0051215 0x1437d4703800a 0x1c0600287008df7))) (q (q (w 0x1d0a3a0c0050e81 0x1439e4743800a 0x1bfe00286fe8e7b 0x8b239cc0050e71) (w 0x1440f422d800a 0x248e0028922903f 0x1e2258cc0051631 0x144054789800a)) (q (w 0x7e600281f89017 0x29ea3aec0050eb9 0x145bc4a7b800a 0x160028bf496f3) (w 0x78a5fac4371245 0x1d0261ac7010e6a 0x11043ec4c378e02 0x95c12786389873))))) (q (q (q (q (w 0x6cc380872c9877 0x3c00a87c8987b 0xf5a61fc8b70032 0xb0c4f14c418e06) (w 0x166a621c4f308f2 0x25a2622c2ed0c86 0x532623c1df068a 0xb220aac14b02aa)) (q (w 0xbc10b4c49834e 0x6644dd4c4b8436 0x13e2626c0811377 0x133c3c3c73b0f0e) (w 0xb1c0128c3c899f 0x9ac4b44c4f858a 0x13bc002892314e2 0x314618e831b09ee))) (q (q (w 0x170c23b82c30aed 0x6b41624c5386fa 0x7a41d785ae98ab 0x146c3bb4c578d0e) (w 0xddc6204c598a3e 0x31761568b3a98b7 0x25e262fc5d10f05 0x20b24bcc2c90c86)) (q (w 0x318e2e48c61854a 0xec2632c52111dd 0x172c2d54c6780ae 0x16ac03085a898d3) (w 0x31b61be847698d7 0xba2590c3af1641 0x7640ff4c6f83b2 0x31be1568c6e98e3)))) (q (q (q (w 0x3182237c1a708dd 0x5dc2ab4c618b7e 0xa0c0398c7098e7 0xf941548c0b105a) (w 0x235c63083df07d2 0x3b409140738dda 0x13cc62184729817 0x1b8c22f87c69887)) (q (w 0x7645ed47c78d02 0x25c60ec897098c3 0x24ca63ac6c305dd 0xa940394c778636) (w 0x1cc2e888cc80e7 0x1e0c37788b698f3 0x23342f785ed18f2 0xe5c04046ef80e6))) (q (q (w 0x22a42908bda98f3 0x2042d481d10d0e 0x255263dc5ef0bda 0x11bc42349558e86) (w 0x240432482d90b06 0x8040e8819f0b56 0xa94416807503fe 0x17ac2f6828318c6)) (q (w 0x235c1ae835b0bde 0xf7c1f283e90dde 0x1ce31b8073119a 0x160a1adc1a7108d) (w 0x2fe42c0435d833e 0x32c32343df8b06 0x1ce039885e87d3 0x20e2237c5c9136d)))))) (q (q (q (q (q (w 0x24742c14637875e 0x17ac11d82371186 0x2aac4f8423b8bde 0x2f0a41cc10d0ddf) (w 0x1426284867308be 0x8ee46186790475 0x15ca480c0250361 0x25c248ec247049a)) (q (w 0x19dc2c149718b76 0x29061cf8a40936f 0xe961d281111495 0x1aca525c72b0e79) (w 0xba25fcc69709de 0xb62591c1d91646 0x802631c6490cb2 0x1d0c3db4c7d80ea))) (q (q (w 0x1a5435a4c7f8c2e 0x320e2768a3c9903 0x217a642c1a70589 0x14842a84c878dda) (w 0x322e22884729913 0x15d2646c0ed127d 0xeca0d4c1a90702 0x3b46364c8f80b6)) (q (w 0x324e0368a7a9923 0xbac2cb8b1b0792 0x17844b48a7111ea 0x2de264ac2ad10fa) (w 0x1cf264bc0e901c6 0x117c5694c9994f6 0x1840dd83b10ec2 0x19ec10d821d0b4e)))) (q (q (q (w 0xdf41e4889900ca 0xbc411d8c2d0b86 0x1cc2f783e50be2 0xe5c64388d7086a) (w 0x67c4e288988b4f 0x17ac2c085850cee 0x91c39e45f18bde 0x46c53d826d058e)) (q (w 0xab443e85e100da 0xdd42f888c29133 0x22641e483c50b86 0x25a417683450686) (w 0xab462b8be303a2 0xf942f685a7108e 0x321c46b84350bde 0x22a43438637072e))) (q (q (w 0x8dc63d8397130e 0x17b403986390bde 0x8de36d88df0bd6 0x2c6c3bb84ed0aa1) (w 0xfa21f2c87d0bc2 0x29ec37d8123056a 0x8721f4c3cb0702 0xfa403283bb147e)) (q (w 0x21f41d1839b07ca 0x16dc5b2869500e6 0x169e64388d70ac2 0xf240e880650435) (w 0x8ec2db85a70efe 0x1cc31c843505e2 0x1b6c46f85eb0bda 0x321c46b8237119a))))) (q (q (q (q (w 0x169e08281208477 0x2e3a31bc31d18a9 0xd0c31b8923147a 0x191c5b28c0d192a) (w 0xab443e85e10ac2 0x235c2de8695188e 0x31dc44c4a3f990e 0xc7456748998236)) (q (w 0x9b41628acf81c6 0xbb40e88219033e 0xf2c032806d1132 0x28fc46185f106ea) (w 0x211c1568c470b7a 0x10d443e85e10476 0x17ac2f680730c72 0x8dc46686db11be))) (q (q (w 0xd6a11dcc8711ae 0x67c2c288c30056 0x1d41e581fd06ea 0x20b42df81d9130a) (w 0x237c11b88cd0476 0x10d464388d70db6 0x17ac2f680730c72 0x8ee2798c28846f)) (q (w 0x236c3788237116d 0x1df211bc85f0dce 0x38c276835b8e06 0x17b643e8933128e) (w 0x2de42f8c341154d 0x17b418c831b06c2 0xedc2ba8c43035e 0x1cc43e85e10746)))) (q (q (q (w 0x18dc6238a3f130a 0x158434a82ad0c8e 0x3a42f6489982fa 0x24ea2f6c8f91266) (w 0xc6c1b089230682 0x1dfc0f085ed0632 0x1cc43e85e11132 0x10dc623898516ca)) (q (w 0xab43238637147e 0x235c0be85610d2a 0x3a44d945ed990e 0x1464477834316f2) (w 0x314089812f02da 0x304043809b0ec2 0x17b410983570186 0x110431b817d0faa))) (q (q (w 0x28fc1568c471152 0x1cc43e85e1130a 0x17b646688df0b6a 0xeec2ba8b810ae1) (w 0xf9439583e900da 0x1a5443e83a30736 0x1d821f4c56116ca 0x1bec06080c50136)) (q (w 0x1f541f281bb0302 0x1b4038860f042a 0x16640e881e100ca 0x21f41f4877f0792) (w 0x15845b281f100e6 0x321c46b884705e2 0xacc48e892287cb 0x1de42a486470d6e))))))) (q (q (q (q (q (q (w 0x24ec47786110eee 0xd841a08aa714e2 0x11043ea81810662 0x8ec4c283e5086e) (w 0x2d942f6884705e2 0x176446688c30ac2 0x1cc43e85e10ba6 0x236c2da86350d2a)) (q (w 0x22dc36d88df0dce 0x1ce64388d70de2 0x162a1f2c0e31881 0x6840d28109020a) (w 0x7641a181fd05da 0x177c2b382ad18de 0x16d443e85e10b1a 0x1d464386db11be))) (q (q (w 0xfa64238073105a 0x2c642f6c2af0589 0x1db41d34637923e 0xde42908b1b009a) (w 0x28bc05780cd024a 0x18dc22081770f2e 0x69c1008af90872 0xfa446685cb1186)) (q (w 0x1a5443e85e1108e 0x237c37388db0b6a 0x1d437888b70db6 0x217c11b8073105a) (w 0x135e26b8b1887d3 0x9042c483750f2e 0x31c457f81fd033e 0x16342ef867903b2)))) (q (q (q (w 0x237c2f785eb0bc2 0x321c2da885f0db6 0x253a2f5c82d00ea 0x190422b861516ca) (w 0x4344c384970732 0x148461188ef04de 0x23342e588c30056 0x1cc41683e90bd6)) (q (w 0x8dc2da887d0bc2 0x1b6c46f86e711b6 0x1ce42f86f1116e 0x8de291860f0d89) (w 0xe1a1f4c02703f1 0x24fa2f0c7030ece 0x15722f5c0ed06fa 0x30da2f7c5350972))) (q (q (w 0x142c2f746378872 0x1d862778ac28bdf 0x1bfc3d047d586fa 0xf2c1fa8556905b) (w 0x2c1c2ab48478876 0x1bea42fc43b06f2 0x1aca43ec73d03ae 0x1c0a44cc6970992)) (q (w 0x1ad2083c1070216 0xbaa454c6990636 0x11450248b794f6 0x4b2461c10d008e) (w 0x1ce4399430b8616 0x2f2a46bc1e3119b 0x74417748db88a2 0x247e31d859a91bf))))) (q (q (q (q (w 0x166a1d2c1e10749 0x25e249fc26704de 0x11e24a7c1a706fa 0x15844ab497986fe) (w 0xdf448c4957834e 0xb0c2ba491992c6 0x28fe4b189990c82 0x7fa569c0ef0df5)) (q (w 0x2b0a5c0c047009e 0x2c1c2394ac38992 0x133432343838706 0x2c1e20d8b4e899b) (w 0x37a5c7c527092a 0x2e0424c40f381e6 0x57a5c0c1070e06 0x13243c4415f89de))) (q (q (w 0x258c1d08791151e 0x3ac2288ac706fa 0x1f541eb4c438832 0x17dc35a4c7b8e06) (w 0x32562288c6c990f 0x310c3c88a8f18f5 0x3ac20c8ac706fa 0x41c4794ac781ca)) (q (w 0x11d42a5851f0242 0x13c0fe4c4388a2 0x326e08580670932 0x30ac64ec75b068d) (w 0x68c13183830e72 0xbbc32182b303fe 0x75c60480671936 0x11444f88c95158e)))) (q (q (q (w 0x2362033c10d11e2 0xaac16f86750d66 0x191c0cf84710662 0x179c1848a8f10ba) (w 0x38403385e30bd2 0xe0e22880d3192a 0x2a9c15a830b019d 0x230c1eb87210e06)) (q (w 0x2e445d883f5070a 0x27c420c847508ee 0xc2e08688f108a2 0x1ba441286d51435) (w 0x247464343858922 0x20ca390c525000a 0xbbc3908ac78db6 0x3024027863f0c86))) (q (q (w 0x11444f8841918f6 0x3ac07283851062 0x23c440e882b0616 0xe1441885b1021a) (w 0xe0c40d810d11e2 0x1af434986c48617 0xe1637288bc8707 0x326a390c6990d69)) (q (w 0x1cbc5c08703179a 0x11c41f888be9703 0x21741eb4bb194be 0x2e0424c84191762) (w 0x3ac072810d17d2 0x114415f830b14be 0xf5a5d8cc190992 0x21742928c7b86ee)))))) (q (q (q (q (q (w 0xb6c31389de992b 0x191c0e882ab0b66 0x64457885650d06 0x134c1cf83a110b6) (w 0xbfc64a852b10ca 0x1a2442c87e70cf2 0x126420c839701c2 0x2fa45c087951832)) (q (w 0x297c07580e5021a 0x2ec423982bf0616 0x31ea64ac07308a2 0x2e0424c841910ba) (w 0x3ac072810d17d2 0x11cc15f830b14be 0x306428d84511762 0xc7c35a4bb1992a))) (q (q (w 0x13ec2f4822b0446 0xfc43ab878b07ae 0x1fa41d088bf0e02 0x126420c84710992) (w 0x3ac0728be91702 0x236227dc451057e 0x178c45a89930dd2 0x2c263dc52507ae)) (q (w 0x1d0414282010492 0xf5426986470566 0x74c04c8c7b0a56 0x2bc4387872302f2) (w 0x4940c886f90e02 0xe7c1bb83b70742 0x106427d847300ea 0x2fa45c087950932)))) (q (q (q (w 0x114415f80eb01ca 0x7f45e681fe8133 0x23cc27987068163 0xf5c36d88dc89f7) (w 0x146c27d847306ee 0x2e045d880990a42 0x4345f484990832 0x306452f80eb01ca)) (q (w 0x26618582bf08a2 0x13ee24c83bb0245 0x310c2a58023024d 0x1c3e228847708ea) (w 0x114423b810d09f5 0x2bc604c881a89f7 0xe843818c7b158d 0x394075881d08e2))) (q (q (w 0x23c422884990832 0x26427d8af1021a 0x4bc0e2879e9763 0x10460482ab05be) (w 0x13240c583d70e06 0x20745d8847309d2 0x106407280eb1056 0x43447884510932)) (q (w 0x19e427d80e10662 0x2094578830b104e 0xc2e1bb818b8132 0x11cc27b86e91061) (w 0x1144412818b0616 0x1bea0c5c09915e2 0xd1a185cc590742 0x1d6c3ab831f043e))))) (q (w 0x30243adc6f90e02 0x1ae431f8699120e 0x1b44418890791b6 0xc2c278847307ee) (w 0x12640c58a1b0a42 0x3ac072810d11e2 0x26440e882b09f6 0x2662288491057e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,314468809833471633322033012780),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,1026920227353051177),(36,468430988847120392),(44,53198897996225465208152199),(51,32040371597466401541472297),(57,235),(63,11275468937),(64,1071984270166769830),(65,1148555359436914878),(76,6678478025947689443413),(83,67102983767830900373586054),(87,57179973926953),(88,722988418703555085364703068164),(100,9003002018100078084165),(102,572024229395554336),(105,67),(109,9076798002144061571207),(121,7748447760357436604563),(131,1842020080779714564),(157,9150454357554480742416),(167,1062977070777794597),(170,1004423675800354956),(175,68725584339004),(194,9003002018649833898131),(198,222108194734179),(199,218259904036963),(200,224307217989731),(201,213861857525859),(202,216060880781411),(212,468429893160738821),(216,10773132750418941878276),(217,10773348923201055662084),(218,10773348927599370608644),(227,810742502202318980),(228,1026919682631073957),(229,1026915284316102788),(230,1026919682362613892),(231,1026919682631049348),(237,468430988847120391),(241,10847144907794660253702),(246,1121523314164293729),(247,126455515504774),(249,2751725575),(250,225202523840102409),(251,3837107435808439205893),(252,25389877416324768745963524),(260,101716705206406),(274,53332018831392),(278,1806001728584532012),(283,572024229798355023),(284,68725181653069),(285,55617265986644105547751509),(308,3355828239),(310,3557064724),(318,9187451443338951557268),(331,8633945523490613698722),(334,8633945523490613641361),(350,102266662445202),(363,846777897163456660),(368,101167217877125),(387,53881573187643),(388,58830852235300),(389,2150175607069896720340616199946244),(393,628949711360505988119847665819),(394,9076897086833086128283),(401,108312969494662),(402,1031430430090764457),(403,1053948428361777314),(406,1139539361270186146),(407,8633945525140149616802),(414,3837386693623106936873),(429,222855202075917003446466691076),(430,9003074085041039228965),(433,80273342496835),(437,1121517267924459668),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(449,626471413061253009550160543838),(450,139654956302432),(451,11953940565911115702276),(456,116561924366468),(457,125358017388676),(458,125358554259588),(466,57181517570055),(467,12027736550504854511622),(472,117661570228358),(473,126457663250566),(474,126458200121478),(491,15053020595190753755202),(493,923326993851793540),(495,604186074354943536044875022504),(496,932334193106534532),(498,2150158270771006118239077111218180),(499,986377388634980484),(500,25389988159855548839403526),(501,119860593524899),(509,8523702366),(514,130306356584580),(540,563007134804353069),(543,68725651152941),(558,14351972260597132320786),(563,69823657410009289765077124),(564,1126021967399051411),(565,981902380739747986),(567,66523675041830),(579,990910679573102740),(583,4161183766),(590,8191327264457945694343),(599,999917878962077846),(602,1067452076055625780),(614,441403896880578610),(615,262472305979644112343537303579),(619,38387305703209776183558160),(625,628941247698974383220416757902),(637,5839167508),(644,9335065929974877429893),(665,9003056070092773687460),(667,8301967182757513920662),(674,74357940935341591244529842),(689,1121518367436087446),(693,972895727079120967),(706,1062977070777794724),(709,172881056695185275556332245608118544809988),(720,137997098778716),(721,53332488224785),(723,2147647507),(726,1026939476591943827),(728,563007134804648013),(752,247613398103503846055725809668),(757,55531041947701),(758,32989308690468),(759,1013428127954239648),(760,1564691),(764,1639370194458083372),(765,1639378441399271468),(770,990910129817288885),(772,73752924623204367514050724),(773,1135037413527748780),(777,1648386740300070990),(778,1648378493358686254),(779,1648386740299874350),(784,981902380337037398),(788,1144045712428351662),(793,9187509997278986576008),(795,170158797841034064484128716721079984373764),(811,1067469668241670228),(820,47834460495904),(830,140204444541154),(838,990895282047778849),(847,73752887684684622807072900),(850,1148553160883396798),(853,5152356035465265054677792481231003),(871,9002984002601856114836),(880,999917878962151559),(881,1121518367436087431),(887,47833453936662),(890,1751936540138848260),(891,2039932),(892,1769950938648330244),(893,1787965337157812228),(894,414377898519330836),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,959366236768223379),(899,8456732779),(900,123314344747334449559617602),(902,5030602148861532873849428419805332),(903,32040113316027771843526676),(905,110016861820443818581393452),(906,468430992672219143),(907,3252501),(908,37782953708079925550268453),(909,3219739),(911,9003002017000365523125),(912,68726724984891),(914,3318049),(916,3219749),(917,3252517),(919,3350821),(920,3186983),(923,3350823),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(931,269902968788186869195566759980),(933,4612172464368527114300),(934,76170185763930494244798588),(936,37782769240639187515318308),(940,3350845),(941,2555747037188128566558409311174660),(942,4649056922774018572332),(944,68725584339012),(946,3318085),(948,269902968788186869195566759997),(950,3252551),(951,119860593524928),(952,4949472510447700955404735215829140),(953,2150158273189152981948456065581074),(954,14942340130748496445506),(955,14610298737421724516418),(956,14647120165776485146642),(957,14757800630218742456338),(958,15052948535398095282194),(959,544992186539229222),(960,544992186538844167),(961,9187550532977523703905),(962,9224493560170953719986),(963,262472305979671137239970709570),(964,20605184100368234123130393486312914948),(968,468429892288651341),(969,131406002446470),(971,57181114761233),(972,17047724158),(973,3285359),(974,80273342496875),(975,756685010740740136),(977,1026900988382969956),(981,954843394345042004),(984,105562915258500),(985,1134987379439861884),(988,1143994578694602878),(989,963850593599782998),(990,1035908187637710950),(991,65592084914381524554621062),(995,75264118773202451481403598),(996,1008886589873487968),(999,604183656060510370532804591776),(1002,68726255476821),(1006,8117540287063797440645),(1008,1040449722765156487),(1010,1040432680737775752),(1012,15053034108739421585474),(1013,810728206269186100),(1014,1139548160517644476),(1015,3837377668281373466665),(1016,1108012515215138985),(1018,544994935452770340),(1020,68726255427661),(1021,1117012568181407864),(1022,70730019589193056174588066),(1024,544758000333941088814342766726),(1026,66498779337642041847226502),(1027,609136625549358436973200851078),(1028,463926291520102436),(1029,25389877416323669033009156),(1030,563007134804615245),(1032,55528894308372),(1034,923346238124064922),(1039,14647138180723541983236),(1046,1643872141999194156),(1052,5839044670),(1059,468427692728123400),(1064,563003285440184388),(1071,3837377684776531107872),(1076,1144039658134380649),(1077,1108005919353659542),(1078,1026937271394050132),(1080,1026919679208005684),(1081,8560050449808729710601),(1082,1135032458745421929),(1084,4949452701289053749914950640992326),(1085,7674714826158011170952),(1086,2150098843603384418182525842767876),(1087,75264155698166861983916094),(1088,9002857885867424759941),(1090,1116972980930379896),(1091,1031430429688012948),(1092,1098984424299995299),(1094,4612172464368527310884),(1100,68726725271643),(1108,68726724976693),(1115,1787965340110962692),(1119,57179973910569),(1121,5838544903),(1126,1328620168083259436),(1131,262474118076930293647676858374),(1133,563017029469773901),(1135,11207688214),(1139,56631157776466),(1140,2147647505),(1141,46732801212438),(1142,846777897163497605),(1143,69827377741886),(1144,51682885672982),(1145,123314344747336099095494722),(1146,69825297276990),(1147,46733271146546),(1148,5704745013),(1149,468430990793293846),(1150,56631157776406),(1151,923346238124015764),(1152,10773132750418941878293),(1153,5838733332),(1154,2147663889),(1155,11510719337573039041377416898943232977658934607876),(1156,51682885484566),(1157,262468981064678267941168398340),(1158,50583374045204),(1159,15101067388),(1160,73751411787513494880026761),(1161,1053948428495978658),(1162,495453140528439366),(1163,12950091770787864870978),(1164,468429892758446116),(1165,572017632124526614),(1166,468429893160902701),(1167,554003234286264358),(1168,9113790554088039424148),(1169,262470492037476332793191841836),(1170,1148549309102653602),(1171,1098981675520925843),(1172,9002970478057333629075),(1173,6936804533563641110676),(1174,9003024538847128756372),(1175,468429891147554852),(1176,1139529467276443796),(1177,4026966036),(1178,7674624745369370738828),(1179,22542136016913),(1180,47834460618772),(1181,69825498669118),(1182,8634058124478226407589),(1183,468430992672546863),(1184,999919524538138766),(1185,16711860310),(1186,1071984268623085677),(1187,69827377725500),(1188,16711843924),(1189,563000534983155732),(1190,4685909891720273322016),(1191,454910295165706260),(1192,274854729019115366590001463342),(1193,53332622442513),(1194,33551602663459632861003820),(1195,32040371606481295229919270),(1196,9002970490152766119957),(1197,130300517498940),(1198,4026966052),(1199,74357129229057803783684231),(1200,103912238432364),(1201,55531511914578),(1202,572010484829167686),(1203,16980336855),(1204,4161183782),(1205,81919790981188),(1206,130300517498972),(1207,3984965149814021595204),(1208,463926290513526825),(1209,8523227183),(1210,572025878663045180),(1211,90713266470932),(1212,50583239294981),(1213,125357211164741),(1214,9003056068993060806852),(1215,50583239802933),(1216,936845489248256136),(1217,1148555905367113890),(1218,69825901371479),(1219,69825498636358),(1220,9076798003793396162710),(1221,10133700616),(1222,454892702174330888),(1223,55528894308390),(1224,114905475416096),(1225,69827377856604),(1226,604184865318429912086009036892),(1227,9187541525778134745284),(1228,55531511914516),(1229,95668787273862),(1230,1126021967399051474),(1231,563005485268770869),(1232,126455112474729),(1233,604184865318429912086008791125),(1234,468429892288561160),(1235,140202498285778),(1236,22542136033297),(1237,1026919676791791668),(1238,7859209291242790887558),(1239,477438192128532521),(1240,563017029805252677),(1241,454892702778163205),(1242,9335151507164830122148),(1243,8707908163813708046500),(1244,382843355278901268),(1245,8634116660276118233255),(1246,16711581748),(1247,50583239688245),(1248,16711680126),(1249,990895284665188492),(1250,5704687652),(1251,2039934),(1252,17047691390),(1253,9003056068993059692581),(1254,77078097897519442973646995),(1255,92370050818182),(1256,9002839869819446468756),(1257,495453140528119846),(1258,563009333223923732),(1259,68726725247027),(1260,53332622827552),(1261,130300517253180),(1262,572024229395554366),(1263,1053946228801650850),(1264,5839044646),(1265,68725651431484),(1266,563000536661000252),(1267,46732801359908),(1268,1121523864994226360),(1269,55531511930965),(1270,11275468809),(1271,436895898602676292),(1272,5839142982),(1273,114905944997896),(1274,2147549191),(1275,5839167558),(1276,56631627538473),(1277,7121298999747529801873),(1278,9999482902),(1279,47834460635158),(1280,109413085282471),(1281,3557081110),(1282,47833453740054),(1283,8560320698775009263749),(1284,2751725590),(1285,29139205685253),(1286,869299194305118384),(1287,9076770979996205498463),(1288,990895282853150867),(1289,2751725588),(1290,7674638263316085088398),(1291,999903581619470359),(1292,604181237950603217833564741682),(1293,9371909852130196578344),(1294,1148553160883421371),(1295,990912327162527892),(1296,10133848102),(1297,109410601730128),(1298,563017030140862524),(1299,9076811516241478590614),(1300,311992929939422362203222278210),(1301,9003056068993060806820),(1302,139654687866976),(1303,6510329873),(1304,9002984003701568995476),(1305,56631627538470),(1306,4058752127208035762198),(1307,74357239914028594649227462),(1308,9003074083391569952837),(1309,1026926273861664788),(1310,314470321470415540720478142508),(1311,31435797966661147397955637),(1312,468430992404308006),(1313,414377900465856583),(1314,9187586561774408368312),(1315,1121523316177961144),(1316,8781505959783715618961),(1317,1319612968828518444),(1318,1126004373065261234),(1319,846777897163235461),(1320,990895284665188500),(1321,56630687973398),(1322,8707908163811694420101),(1323,1022420481855627428),(1324,1022418282630906004),(1325,9408911461862038323366),(1326,1040457422433992870),(1327,5838807060),(1328,495453140528439334),(1329,8301827554674377588872),(1330,8117414159882596286597),(1331,121510263562405),(1332,455616642962511951453179519044),(1333,8781650092566125265041),(1334,56630687997974),(1335,9076870068535266418886),(1336,69827377872958),(1337,1135032458745126981),(1338,125355601207437),(1339,2150190453584585897409895756611588),(1340,932341890627543180),(1341,218257487486980),(1342,7121289990348714803263),(1343,6493974569610265067601),(1344,7822234720708013883476),(1345,2072702),(1346,1783486482179801134),(1347,1148555356550946997),(1348,33539064479766),(1349,1144020420103487504),(1350,1144034165945630846),(1351,58830852235332),(1352,9003087595839921340580),(1353,968371786755506323),(1354,14429888659),(1355,34088216174613),(1356,69826370846779),(1357,127008023109777),(1358,1053948428160475298),(1359,563017029805285453),(1360,9408947493957323702462),(1361,9076798001594171441302),(1362,53332421550148),(1363,507923),(1364,572010485097603104),(1365,5570543638),(1366,414377899123195924),(1367,116561185570900),(1368,108308875231240),(1369,12886220816),(1370,125358017388709),(1371,468430992672604201),(1372,9335178535360133562461),(1373,9003002018649834406069),(1374,6912925715),(1375,1117015317564457080),(1376,307041169708493863709275947074),(1377,52232909922372),(1378,626471413061316077540284399778),(1379,106114147401768),(1380,27490542338055),(1381,6494033124651959435400),(1382,6494033124651959386247),(1383,20771337624592895210740396998202138628),(1384,1032316),(1385,119989023840511190087385094),(1386,563003285440167968),(1387,16912310332),(1388,1747430194417139756),(1389,74961370777932934717407352),(1390,4094124070),(1391,465518653411004255550139629704),(1392,136352394887288),(1393,8634103167071704154309),(1394,66498890031626629103747220),(1395,68916889244808477129744544),(1396,8389484636),(1397,14227628085),(1398,67076786634811),(1399,68725651243067),(1401,9408965508355497582782),(1402,4949487368146208612756414021615764),(1403,1117010915222388856),(1404,69827176046639),(1405,9076798003793396162695),(1406,122609976475774),(1407,468430989384081446),(1408,604185167070210948325298184340),(1409,122408425186410819356295234),(1410,468429891281420293),(1411,572025878461669447),(1412,486445941139406933),(1413,37480722203628425615786028),(1414,468430992873914404),(1415,131400163344478),(1416,495453140528414807),(1417,46731995906053),(1418,999917878961684551),(1419,7674638256168252850309),(1420,3910970979345934680080),(1421,119688342092277903713206338),(1422,486445941273698340),(1423,468430992672809039),(1424,9076838537839242788999),(1425,468430990793490473),(1426,27491079413798),(1427,9003002018100078477460),(1428,980486898419940577872737484862),(1429,468427692728418312),(1430,4161232934),(1431,495453140528439383),(1432,1135029716073300092),(1433,486445941273698372),(1434,468429892825489444),(1435,9224385468831423414426),(1436,1015875),(1437,5838979122),(1438,563003286044188704),(1439,1098981675520925859),(1440,122609976574144),(1441,9076798001593969721415),(1442,9076798001593969074199),(1443,68726725247067),(1444,74357498236005667501834374),(1445,122602056712224),(1446,1144052860663341242),(1447,69827377872990),(1448,8117490733720645304465),(1449,2555846082668395386435645477601346),(1450,7674638264415596716172),(1451,936844940499099788),(1452,75264709168100248393285801),(1453,136903559970902),(1454,6493974569610130817159),(1455,436893149622231072),(1456,468427692862636064),(1457,15089670863666976956420),(1458,563007134804754509),(1459,604180331256179953477579325604),(1460,9076798002144061571143),(1461,130307430326404),(1462,1040457422433755271),(1463,98531291680774055686422596),(1464,468430991464718404),(1465,468430992605569092),(1466,3837386691975785865248),(1467,56628204453895),(1468,2150190453584585924434242635448324),(1469,468430992672694351),(1470,1765480330611507246),(1471,1148538315999994054),(1472,67958890902716908795147193889167917060),(1473,55531511914501),(1474,1044961021390258340),(1475,1067410293070250052),(1476,7010550965915685666961),(1477,9297915671219568025640),(1478,74357424381469331744276614),(1479,572025877991931983),(1480,5838635016),(1481,16979918888),(1482,604184865318294815096062640276),(1483,9003002020299101733012),(1484,9003056068993060610221),(1485,51682885648403),(1486,9003074085041173471396),(1487,1121526065091354820),(1488,9076770979996407218326),(1489,815243901531111464),(1490,1121527164602982497),(1491,37480722203628425615786021),(1492,10810269458237556883522),(1493,9003002018649834405957),(1494,563003285440184340),(1495,579414276066963901516975718545),(1497,9371702663459204046949),(1498,9002997515050206584980),(1499,7674768869354546274440),(1500,712771),(1501,5704802357),(1502,8191286718314249896071),(1503,810740302977540228),(1504,311992929976338370547801489474),(1505,9003002018649834406021),(1506,9187469459386929922181),(1507,56628204609558),(1508,923334691372802184),(1509,563017029335531597),(1510,10773348927599706152964),(1511,544996034964373574),(1512,9003056068993060544676),(1513,604184865318429941228973097109),(1514,51682885287958),(1515,9408893419422357930129),(1516,73752924452054386326446228),(1517,6308945958),(1518,8707854107422026244236),(1519,77078245480481981489201327),(1520,9408911461862038323398),(1521,71939646596776409689276550),(1522,67076786634805),(1523,8187830325),(1525,110016824845891427021455428),(1526,544974042382540808),(1527,8120721449),(1528,8523368657784919343254),(1529,1148545463832068262),(1530,2150175605558518084890695901233196),(1531,8449478083853298245780),(1532,68726725238869),(1533,9002880403865561612436),(1534,3837359668177857462295),(1535,9002970475858109022372),(1536,563003285440069692),(1537,6308945982),(1538,563017029805056045),(1539,563000534513369133),(1540,47834259144711),(1541,46732801130504),(1542,53332421533776),(1543,69825498636373),(1544,9002961468658854166676),(1545,14757823148216879308818),(1546,999917878961578119),(1547,8449563661043385147557),(1548,6308946005),(1549,490949539357368390),(1550,1040455223477985427),(1551,631423777755100336306609701014),(1552,69826370846742),(1553,572025879535558743),(1554,4612122914324513988628),(1555,563003285574426644),(1556,55617265986644105547710549),(1557,2576128491667288936085707345477676),(1558,544991085618315332),(1559,1022438075987951764),(1560,788208559066235012),(1561,53332622811168),(1562,252559716987521837668862312452),(1563,262463237744553761983627837444),(1564,1134986279256858705),(1565,1071984268623061157),(1566,247607956756593339174915981316),(1567,1008926177124515936),(1568,262470492037476332790507159556),(1570,495453140527923222),(1571,69825901010991),(1572,454892702778335252),(1573,8560118009301034123397),(1574,589330189420618157237992784041),(1575,2028404386586195586886435954900998),(1576,2576175536713549185944262510354485),(1577,36573990994972750910038069),(1578,454896551270432813),(1579,8560329705974398263431),(1581,2150158272886700103058918511525892),(1582,5838979125),(1583,1121527164602957921),(1584,56631157776425),(1585,1112492474403037348),(1586,572025878663061566),(1587,117661570228361),(1588,9076870067985376362662),(1589,9076870068535266394247),(1590,55531042127892),(1591,56629010014249),(1592,468430989316923400),(1593,53332488618001),(1594,572018181947047958),(1595,68723436593172),(1596,1071984270166507591),(1598,57177826205732),(1599,38085258972469627871150124),(1600,69827377856572),(1601,21104030009139818081447655068085469228),(1602,454896551270432809),(1603,563017030409093165),(1604,572010485164728400),(1605,50583374045252),(1606,46733808074805),(1607,126457663250575),(1608,55531042127925),(1609,218257487486985),(1611,2150190453584585937947240675246101),(1612,32038969451239472898433028),(1614,1765480327390117934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d520c5c6b10595 0x90c3aac321045a 0x211441b806695e3 0x236c1eb406781da) (w 0x2ec629285270d2a 0x2fa620c8415015d 0x13ec07680991069 0x149436e884c9887)) (q (w 0x2fa41eb4c59907e 0x14aa5f4c845106e 0x1e5462c8be9079a 0x310c374884b1762) (w 0x211441f80671702 0x13ec07680e5106e 0x19e60c809908a2 0x19c075806b1721))) (q (q (w 0x2e0636d883480cf 0x310e2908be9909a 0x316603380991832 0x3b423a854b0cd1) (w 0x11440338c1918b2 0x206407684fa80cf 0x1d0204cc09900ce 0xe6462046698566)) (q (w 0x7c0fb4c5986fe 0x7c012820083ef 0x17a42f3864698f7 0x326e1228200992b) (w 0x69c15681a10b15 0x327e04d80628b17 0x328634e83030d91 0x172c30c856517c1)))) (q (q (q (w 0x6363ba818c9947 0x329627b84ef0eed 0x17b2653c50f10ad 0x69413645ed8636) (w 0x9c439e40ef81de 0x32a615982e305ca 0x31661bb83a118b1 0x1b94655c6e710ad)) (q (w 0x2efe01a8bbe995b 0x215a657c6e91179 0x1b4e1c286d50da6 0x17e2067c10f019d) (w 0x31a2658c6b907ee 0x31a634185650c32 0x1602396c7650e59 0x31a442147658b96))) (q (q (w 0x1d92659c841109a 0x12d433887658aca 0x8f225ac8411086 0x1cc489423d80e6) (w 0xcb6039832c9227 0xcba4efc07313bd 0x1cc193432f80e6 0x3e039800e864f)) (q (w 0x5214ec0730539 0x1cc00c401580e6 0x2bd60398af48033 0x1ff2571c07315c5) (w 0x1cc54e47fd80e6 0x2ebe0398bae953b 0x2f5a14bc073052d 0x1cc5624bd780e6))))) (q (q (q (q (w 0x24f6039893c958b 0x26ea626c0731899 0x1b54426407380e6 0x236265ac8351377) (w 0x31a44014cb795d2 0x32e60cc87ff102e 0x2bb265dc24d0bf1 0x3c3f54aed8d32)) (q (w 0x9ac1338a70997b 0x2b6637f8ad8997f 0x1ad2660c0051781 0x7c40334cc38c7e) (w 0x2ace0be8ab280cf 0x20d2662c5d317e5 0x25fc4264cc792fe 0x30261568c089993))) (q (q (w 0x6f42ec86791729 0x2144613837501c2 0x114436d88e51192 0x214604c82f113d6) (w 0x1b7407088871161 0x221c46446dd8132 0x2644f586dd01c2 0x1b76228847510a2)) (q (w 0x1b7422886db1991 0x6400a8cbc8dbb 0x221e0dc8bd090a3 0x213c18583f7120d) (w 0x27c4239810d10c6 0x1b6442b430b88a2 0x3ac072830b120f 0x114466382bf10ca)))) (q (q (q (w 0xc2e22884750dba 0x4342398c590931 0x2e56374883e8dbb 0xd8236ac6d50615) (w 0x5f414bc913052e 0xb5c16d81b7056e 0x1c3c178881701c2 0x19d41998caf1116)) (q (w 0xc2c22886d51992 0x643cf46d58132 0x213c3874bd1801e 0x309c07286dc984f) (w 0x1b4c228884f0a36 0x8f2185c30b0daa 0x192449046d586a2 0xadc49286cc8dbb))) (q (q (w 0x18fc16249218cbe 0x309e20c89f0924b 0x14ca62cc6630b0d 0x15bc62745338b9e) (w 0x32f62ca81e2995f 0x1262492c9250d6d 0x65c16e4cc78742 0xd445ef4cc98336)) (q (w 0x44466343518d06 0x494461878897bf 0x34c08688c381d6 0x13c42a584f30992) (w 0x1c3a663c30b0a3e 0x2f02663ccc701a6 0x34c2648451184e 0x22ea613c30b09ee)))))) (q (q (q (q (q (w 0x331c3688c270db2 0x19e40de8532984f 0x13cc27b8bc08a67 0x27dc20c830b0992) (w 0x13c4461870e998f 0x106408684c90a96 0x27405c470f93ee 0x332e098823c9187)) (q (w 0xcb40a681470116 0x32f665e8646865b 0x331e613888b198d 0x222c185870f0709) (w 0xc2e6138cc711ca 0x29321c2c1770f89 0xc2c60c470f8ca2 0x309e282876e8617))) (q (q (w 0x331e29e85430edd 0x18e0f280a100c5 0x11ca666c6970c8d 0x545e84ccf994a) (w 0x334613381e297a3 0xf5a669c37f078d 0x2aa461981070826 0x148408c80eb0aaa)) (q (w 0x303c185410786ce 0xa5e098829686cf 0xc644ad4cd5828e 0x3ac1d0870292b7) (w 0x114427d89f101ca 0x2ec61858bb91762 0xd8420582a30129 0xa5c4898cd50286)))) (q (q (q (w 0x65c0db81bb052f 0x384198817d05ae 0x102c48788568817 0x2641b38bb109f6) (w 0x20d45ca884a8817 0x2ec41b3840b172b 0x25422280c08817 0x32f2106c1b7041a)) (q (w 0xbac17686c1068a 0xb7c488820c888b 0x5405184450556 0x1be41eb873307da) (w 0x34c3d880410e06 0xd040b8420d85e2 0x8f415580a505d6 0x23c08b82df001e))) (q (q (w 0x83400481bb0122 0x51c0988133025e 0xcec653817f029a 0x38407280eb0cea) (w 0x13ec42b87e710c6 0x1244178810d13ee 0x149428c806708a2 0x102c5ca830b0a4e)) (q (w 0x30641b380991762 0x11dc00f83c68133 0xdfc62d420d86fe 0x394075870286cf) (w 0x244613786148817 0x73a5cac3f10795 0x92c162425584aa 0x243e378890e9763))))) (q (q (q (q (w 0x315262dc2470365 0x1fa4323819118a6 0x99c36083430e72 0xbb417587330e6e) (w 0x1144249839f088a 0x111629380d3055a 0xf5c1f8c3f10785 0x834087870306ce)) (q (w 0x302403384450932 0x149404c80d308a2 0x25fc60c830b0a4e 0x217204cc09908a2) (w 0x148445a810f8de2 0x2642f285e90d8a 0xdf429988c0841b 0x179c2f28b111196))) (q (q (w 0xdd403380991056 0x230433c8bd88617 0x11160708471151e 0xc64222830b08ed) (w 0x21142f186b50d66 0x191c15580671056 0x2642f384510bd2 0x19e04c820d0e0e)) (q (w 0x179c2f4845117c9 0x3252033c0670132 0x201c2d74099855a 0x23c40838494841b) (w 0x93456c410788a2 0x1f9a222c26f0617 0x23c0a144939112 0x17741478c4a892b)))) (q (q (q (w 0x23b449582968bd3 0x18742d546c18662 0x8f44c18a868e0f 0x201e02a88848e6f) (w 0x29a2444c0771599 0x10142c148ed89e6 0x24ae21d8ba691e3 0x2d624bfc40b07ad)) (q (w 0xec2024a698cfe 0xb7401dc5870b06 0x1302202c6550cb2 0x6dc11e4a878dd6) (w 0x2b3616d82d7056e 0xa644444b5993be 0x222636b88e48533 0x2f66280850d0031))) (q (q (w 0xea5f2c3371069 0xf225fbcbf714ae 0x1cc3834c4b80e2 0x1a40914c53847a) (w 0x329e306808098ab 0xbb265ec6d71179 0x1bc44304cd583a2 0x3366376885699af)) (q (w 0x13bc4914cdb8dd6 0x176c5224cdd89ee 0x15b62b684768bb7 0x1d72522c31914f9) (w 0x33861768cdf84ce 0x11da416c82d0bf1 0x4cc0a24a7394e6 0x339618e8cde99c7))))))) (q (q (q (q (q (q (w 0x339e0cb8199042d 0x329a674c1e1186d 0x1b9c4304ca7872e 0x33b604f80c099d7) (w 0x1d52525ca4b0365 0x33c61818cef848e 0x522679c4410791 0x14546134cf5825e)) (q (w 0x24342a58902984f 0x162a481c0ed1832 0x69c2b9458b834a 0x1e4c5a4490d8ac2) (w 0x24de0bb89368f27 0x271267bc1771351 0xd744e24cf9834e 0xd9a67dc5fd06bb))) (q (q (w 0x1d4605436586ca 0x33f61cb83c686cf 0x16ba67fc0a10479 0x19c44da405d80ba) (w 0x2ece5d988c8936b 0x23e2313c6270b55 0x2fda680c9c518b6 0x189a5fbc2f1037a)) (q (w 0x189e341823d00e6 0x216a681c5c300cd 0x303c6564d058b7a 0x2a32683c6ad15a2) (w 0x139a684c6190c36 0x16ec4864d0b826e 0x2c762dd8b1c921b 0x329a158c2b10591)))) (q (q (q (w 0xd3c36a4ca783a2 0x1b562e58b9c869f 0x11aa5cec1a10589 0x1422235c0dd09ca) (w 0x16ec19e44e58972 0x14260bf85ee867b 0x31c21b4c3691215 0x12ec3e345ef8b7e)) (q (w 0x12d635684b48f8f 0x1cda067c2b5019d 0x33245ac473793be 0x2b3659f8acc9217) (w 0x1b02490c6591241 0x192420246c185e2 0x2cfe33c8bf6880b 0x2a6257fc1df15fd))) (q (q (w 0x5f414b4a998686 0x1d6e181875a852f 0x15fc400800916d5 0x197c35e8665091a) (w 0xb5c33a851305b6 0x2cba400c33b01fa 0x11640674b2f8b72 0xa660bd8298819f)) (q (w 0x1b02490c19b1241 0x69416446c182fa 0x17242e1882696b3 0x31c62e4883297ef) (w 0x234a664c3fd0721 0x210a686c8c90b6e 0x16dc4014d0f8b7a 0x186452d4d118ffe))))) (q (q (q (q (w 0x296e0cc819d102e 0x18743f28c671899 0x148465a4c67846a 0x345601c84869a27) (w 0x345e04380fb0299 0x30268cc09f02e1 0x346e04f81710842 0x2e213ac2750479)) (q (w 0x6fc5034d1d80f2 0xe044974d1f8aca 0xe4a497c1af1366 0x1c6c0964d2187fa) (w 0x31e441c412d89aa 0x237c0868c210c1a 0x1c6e2e984d5821a 0x91c0f1885d1199))) (q (q (w 0x24cc181826700d2 0x9b417582ed1722 0x163441a810d055a 0x4b424b48cd83e2) (w 0x78c22c80cf0e66 0x1a40368303186a 0xbb45c8893304ce 0x43406982ad18ba)) (q (w 0x4b622c8c34819f 0x20fc6898bd5092e 0x1b438d83450dd2 0x4340698b9100d2) (w 0x16340f880cf119a 0x7c42c680cf1376 0x329c48d471b919a 0x237e4c38bd5119b)))) (q (q (q (w 0x33a4ddc0f50fd5 0x434156826d03ea 0x7d452f881883eb 0x7d62c6871b1722) (w 0x4b238dc0f51421 0x300c5ea8497068a 0x237a096c10d01a6 0x174446fc521021a)) (q (w 0x31e6027849a9423 0xfac00a801906d9 0x1232653c38f0712 0x3c571801906e2) (w 0x2a12571c3eb002a 0x126c48d881f0836 0x2a161cb8432903f 0xf2a498c4c31261))) (q (q (w 0x4bc3d54d13823e 0x348e0a3814d010e 0x23d2692c3ef078d 0x207c48d849704de) (w 0x32b4290881e9a4f 0x4342c68c5d068a 0x202a40fc0e901a6 0x207c41a4d2983ae)) (q (w 0xa44196481f83ea 0x1b9c40f4d2b86c2 0x2f5463c812c903f 0x144c695412d821a) (w 0xdba63cc181066e 0x207c36943eb87d6 0x302422789308da7 0x2192498c5470922)))))) (q (q (q (q (q (w 0x33dc17e87db18f2 0x99c4988c3503e2 0xab462e82ed0682 0x3842c68817021a) (w 0x7d407180e9103e 0x7d636880d30da6 0x341c0fa86d1113d 0x32d20fac6df103e)) (q (w 0x2ea0fac1f5103e 0x1b4e1c980370062 0x1494498c457092d 0x116622c8b9a9813) (w 0x25a2196c17b0659 0x2ea5cdc34503a6 0x4445644c798136 0x28e62f98a389593))) (q (q (w 0x3212695c6710da9 0xab45e34c85855a 0x69c2e38200978f 0x34be03887d69a5b) (w 0x199c24680d50579 0x34c61308b18857b 0x27f2699c07119e5 0x171c0d449fd82ea)) (q (w 0x7641cf89e08353 0x255e0ec895693c3 0x255a69ac3430e81 0x9ac491495790ba) (w 0xa5614a823c9a6f 0x125a19dc33b17c9 0x2b045f2c457021a 0x30cc2a98555129a)))) (q (q (q (w 0x2b4442e85211a0e 0x253637386ad1672 0xcec41a80fd0e19 0x255c42d470d8a26) (w 0x5d438682bf103e 0x2b4442c85c5129a 0x2e4c34486ad0dce 0x1ae0358a0a8e1b)) (q (w 0x1b1240fc3fb11b9 0x18f447a89119222 0x113c5d583c6929b 0x237a473c8e7073e) (w 0x1484473885b0b96 0x144c33986ad15a2 0x130c373881b00ea 0x1c342a386890922))) (q (q (w 0x1b9c2e4881a8e1b 0x2cbc465470d8e1a 0x9ac5be48e78bca 0x239c5978a330e7e) (w 0xf0c011838691cf 0x196c2d949578792 0x3a407187028b67 0x1cfc0138b2a9467)) (q (w 0x78c03687331722 0x34c1cf8399186a 0x3f43604b2b809e 0x205c432884d165f) (w 0x99c22b8b2a9673 0x2f5422c849b092e 0x1c340f88c03103e 0x1e6222cc10d0da2))))) (q (q (q (q (w 0x116636884590a42 0x1162386c5c310b1 0xff42c047998b7a 0x1b9c42d44018802) (w 0x11642da88de9657 0x11663cc8b2b1506 0x163e5ea858f0935 0x216a3ccc5bd11a5)) (q (w 0x11646564b7d93c2 0x269e23089a688b3 0x2c12529caab14a5 0x9c1e34aab80da) (w 0x28d4173859e960b 0x28d4361849a9757 0xf1a69cc10d1072 0x1e3437c837b00da))) (q (q (w 0x179420e852b1782 0x34c51a849b08ae 0xe7c08683a513e2 0xa8c4fd437b957a) (w 0x14ae2e187fe874b 0x1e360e2838f0b11 0x7d23ffc6df19d5 0xd0c36441f5857e)) (q (w 0x137c28b4bc18d3a 0x23040d3830899d7 0x117c25c84ac9a77 0x17942df859a9a7b) (w 0xdf45474d3f8bce 0x29be30d8a6e951f 0x2f3a6a0c64f0959 0x1bea5e7c5e70bca)))) (q (q (q (w 0x74c43e4d4381d2 0x351637588ba90fb 0xbb26a3c2a10479 0x38c074887d14f6) (w 0x192c3874d49855a 0x16ac50085a88e1f 0x194c32c8a4c9403 0xdf42dc8b329a97)) (q (w 0x353e32484b09a9b 0x21526a8c0db0765 0xf226a9c85308b2 0xd4a6aac125168a) (w 0x341c41e435384fe 0x1c43e54d579076 0x263413082009ab3 0x2cca4c6c1a700ea))) (q (q (w 0x1940914d5b86fa 0x8560cc8197042a 0x5240a380330129 0x107c00a83b28067) (w 0x11262248850812b 0x269a6a0c6491a81 0xea45f049a78a06 0x7c0904be18c4a)) (q (w 0x17342d4401f824a 0x31a26aec67f0aca 0x2e726afcca300c2 0x19943674b9d863a) (w 0x29645034d618ca2 0x8c1b44d63838a 0x49c23c84750086 0x11c2ce40438242)))))))) (q (q (q (q (q (q (q (w 0x1e063c08125008a 0x24b633d80fd1259 0x359632c86650959 0x359e1b783710959) (w 0x13a427986050f55 0x35ae03388549ad3 0x17342c34d6d9aa6 0x341c22c88909adf)) (q (w 0xbc41978acc9ae3 0x35d630586389ae7 0x16ba6bbc02b1045 0x355a6bcc199033a) (w 0x339a6abc83d08b2 0x9140fd4ce7854a 0x34aa58ec1a3163a 0x4c1064d2b8bfa))) (q (q (w 0xfc2106c19d0332 0x245c29443f187ea 0x6740cb89b6922f 0x35ee17388fc936f) (w 0x248a5b8cb7b16e1 0x10c460f4b7b8832 0x10c60b886850856 0x167a569c0e715a5)) (q (w 0x11d26bec1e10746 0x39e0738d7f88aa 0x28aa6c0c41f0765 0x2ffa0cec19d032e) (w 0x2d1a515c1970336 0x38c61b4bff89da 0x24b6285892c9b07 0x361607280eb0e01)))) (q (q (q (w 0x361e25c86770915 0xc9a6c4c4bb04f9 0x19ec2424d8b813a 0x19ec274871e9b1b) (w 0x126631e84988e3f 0x363e09283e9024d 0x1be25cbc67b172d 0x13cc4724d9181c6)) (q (w 0x36564e488e29b27 0x155a6cbc9e111a5 0x29ba6ccc43b09ea 0x20244694d9b8752) (w 0x2c06580848a9013 0x2e268ac03d1a29 0x36760c380c3084a 0x2a324bec5d712f9))) (q (q (w 0x117c6c44d9f8a06 0x44c08a87b89b13 0x159462b88329b43 0x368e2da87990b92) (w 0x368c41981bf0f71 0x3d43dc4da38b92 0x369e07e889e9b4b 0x67c070826d1099)) (q (w 0x109c6534da79b4e 0x117c23384b309b2 0x366c6534da98d0e 0x36a406c866709ba) (w 0x205c3cc8da30d0e 0x15ec01e867708be 0x16a421684ac9b57 0xf46d04dad8d0e))))) (q (q (q (q (w 0x19dc6d3845f0916 0x2a2c3794daf913e 0x10b42574a8b8c72 0x111c5454db18852) (w 0x15ac2a84db38fb6 0x140c49e456b8786 0x15ac21a8a8b1b62 0x1a242a387970a26)) (q (w 0x13a42bf83750d9e 0x36bc6ca8b011b56 0x369c22f848b0912 0x22f22b5c89f0cee) (w 0x117c244856b0a16 0x15ae6d3889f0cee 0x3102545c0750091 0x10dc21d84c7018a))) (q (q (w 0x24f43dc806900da 0xea41d783c70786 0x237434384b7072e 0x31601e83751116) (w 0x9b44ae811b159d 0x20cc0de884d055a 0x222c46e807500da 0x2ffa567c8d3033e)) (q (w 0x1bec3d287770bf2 0x257407180e9063a 0x1244194bff84da 0xe8c5ff884d037a) (w 0xf2c1e384370876 0x222c46e88e5159e 0x234c1ba8567033e 0x12e445e8389018a)))) (q (q (q (w 0x2a0c44f845f0ad6 0xb3c162884c8093 0xc6435d86670556 0x30ec14a40c5833e) (w 0x329c21684210c72 0x31435e86a30d42 0x15ec33b845f102e 0x128c44f847b0afe)) (q (w 0x31f441940c58ad6 0x36ca167c283054e 0x14ec49e442d885a 0x1e5c2bf8689085a) (w 0x12406288bd06ea 0x22f46ca87970fb6 0x227c1c483750972 0xaec2a240498ad6))) (q (q (w 0x29742d480731a12 0x197c06f40c58d0e 0x24f4216c469026a 0x6e406284a10752) (w 0x1e646d185c91066 0x15ec1c4847b0092 0x36546d3867708be 0x367a024c89f0ad6)) (q (w 0x95c2ff80c50752 0x17242b287651066 0x31633b87991b46 0x1e5421d852d0aa1) (w 0x98412187431246 0x11a603a81fd18fa 0x27c318862b1509 0x5dc2a687db0792)))))) (q (q (q (q (q (w 0x155a250c519023e 0x222c46e84a116a6 0x244c0b844a18822 0x1f6c0ba853f013e) (w 0x21942508a2f0aa6 0x20cc0de884d0592 0x140c546841108d2 0x275c35c86970d32)) (q (w 0x95c2fe88e50d66 0x222c46e88170be6 0x3142748491033e 0x1246d38677164e) (w 0x36542b584b9117a 0x83c68d4469913e 0xa5c48982a9151a 0x5dc3ed88650a06))) (q (q (w 0x5a214bc81702ea 0x5044898a8d014a 0xa5c4328503064e 0x49214bc81702ea) (w 0x350a250c0690096 0x1ebc250826d01c6 0x16742cc826b0c2e 0x146458f84b7072e)) (q (w 0x6e442682970aa6 0x67c44581bd037e 0x20ca14bc4e908be 0x157c46982971516) (w 0x11a42c087650caa 0x19dc59380c5033e 0x12e445e80491b4e 0x144444f8d950ad6)))) (q (q (q (w 0x1246d38677164e 0x31bc4694049913e 0xc4c419884d0d0e 0xd0448981b90386) (w 0x14fc04f817102d6 0x144c2888503151a 0x5d40bb87db10ca 0x12e445e845f102e)) (q (w 0x15f459385790ad6 0x369c44f86770092 0x2a2c2ec8832818b 0x67c34388d30b6a) (w 0x31c2f042978092 0x76c1e38125004e 0x20cc1cb80751426 0x10ec28c85d9096e))) (q (q (w 0x67c44585570aa6 0x12e445e856708be 0x2c9c27485b50ad6 0x227c33b80490afa) (w 0x31614b80c51b4e 0x234a0edc0751aa9 0x12602485cb018a 0x6fc4268bc71065)) (q (w 0x1240818da1038a 0x16bc1568cd4818b 0x40c0de85cf109a 0x15ac02484a90956) (w 0xa5e06288d30aca 0x172c02ec05d1691 0x31446982970aca 0x15ac02484ab0952))))) (q (q (q (q (w 0x176343805c8093 0x14442818d9d001d 0x4940bb87db10ca 0xe41278c2f00ea) (w 0x7340e4802f007a 0x29d441984910056 0x140c00740c58206 0x73468a82978a22)) (q (w 0x17425483a90056 0x1764198491018a 0x31f44c6831b1631 0x13a4472892519ee) (w 0x12a45808d150ce6 0x232422f819f11ba 0x213402e81031766 0x72411f81cd0072))) (q (q (w 0x17624888330056 0x154c3ed81750171 0x14640b384e919ee 0x40c22f84ad1a2a) (w 0x5d456f40c5805e 0x5dc2208d5482cf 0x492189c07508be 0x1d418987db02ce)) (q (w 0x1740628167894a 0xbc01c824f04a6 0x124401581cd0392 0x40c5d98a751066) (w 0xea451b405d8d0e 0x13fc00740c58d0e 0x3684189cd150a0e 0x17445e84b9018a)))) (q (q (q (w 0x177c61d405d88be 0x35040e4841f0852 0xc4c24585310cf6 0x12e46d0803d0072) (w 0x17602e845f0d12 0x2a3467b8d9d0fb5 0x40c43285110a06 0x128e28988e488d3)) (q (w 0x20cc0e4824f08d1 0xbc02e88bd14ea 0x1296248802a88d3 0x94c68a84ab02cd) (w 0x12940e48469049e 0x2ecc53a802f0072 0x17445e88330206 0x11a601581cc82cf))) (q (q (w 0x124402e88bd02ce 0x1244234405d9066 0x2a320b3c0491066 0x12c426c84270a22) (w 0x345424586490966 0x109e01c803d08be 0x2f2234cbdd1519 0x14ec234842f0842)) (q (w 0x11a628c8a2f0fb6 0x10ac546815109cd 0x103c3ed80bd0186 0xe5c05784350882) (w 0x192c23e8469096e 0x168a234c45f0c92 0x263418d8b1902ee 0x13a446e892518fa))))))) (q (q (q (q (q (q (w 0x109c2348b270946 0x72411f824f04ae 0xf401c84a5109a 0x23240cf8167005e) (w 0x1745d98a751066 0x59e44f8d950092 0xc4c24585311a9d 0x93e25c845f0072)) (q (w 0x2a343dc85310939 0x122c28384ff01ee 0x93c0e6867b1b1a 0x20220e6c4b908be) (w 0x67c29a881708ce 0xdd425c88331192 0x59c45e81cd007a 0x227c0248d9500ba))) (q (q (w 0x234c6868b0c80bb 0x73c129815482cf 0x19ec24184070962 0x117c34f83930c92) (w 0x73601e8da1007a 0x60410d870505f5 0x2f406185a502a2 0x1942e982cf0c72)) (q (w 0x1e5c3ed8397078e 0x2f40ac80c282a3 0x84410385ae817b 0x54425b82a7017a) (w 0x234c34387e10f72 0x1e5c2af85610fb6 0x117c344819f0aea 0x368445e803d06ea)))) (q (q (q (w 0xe4c5b5840707fa 0x23240e684b910d2 0x59c4644151807a 0x12cc1d78da482b3) (w 0x117c0cf81590d0e 0x544240803d06ea 0x227c6ca804900ba 0x31fa0a8c03d1b42)) (q (w 0x15842ce891504d6 0x23741cb83a911a6 0x14fc6a041678822 0x14442818a8d02ce) (w 0x21342fb89250636 0x122c274867b111a 0x117c0cf8da7090e 0x124464815110d2))) (q (q (w 0x12120b3c89f1b2a 0x59c47286730a26 0x59e44f815108be 0x35520e6c4ed0bf5) (w 0x81e1dd83b71696 0x93e60984cb0aa5 0x16720e6c1cd0aa5 0xf041db812505ca)) (q (w 0x1fa426985570c8e 0x1c0c3bb824f039a 0x7365ba86fb000e 0x484129c0e31671) (w 0x217c1c081cd020a 0x15843fa878102b2 0x67c44588dd0b1a 0x59c25c88bd0922))))) (q (q (q (q (w 0x12402e88691192 0x5663d3889f1b2a 0x1d0433d825f1ae5 0xab415980e1109a) (w 0x237440b82ed0242 0x93e1278ccc839b 0x10dc32386af0aad 0x17ec12787770ef6)) (q (w 0x41453d82e3000e 0x222c46e8cd1039a 0x1e9c39a81f1113e 0xb3e03489f4839b) (w 0x213447286b112b9 0x13a4593867b0ce6 0x15cc2ba83c10aae 0x99c1298c348627))) (q (q (w 0xc4c321856105da 0x7c090812501c2 0x94e16781f11116 0x67c08d82c91671) (w 0x30c01a8254876f 0x83c1028be30c5a 0x1f6c62b83611536 0x21405685d3054a)) (q (w 0x5f413482630e16 0x282c18c875d14f6 0x211c59c82bf12ba 0x157c2b088d3076e) (w 0xd04432888b11ba 0x2324434825305c6 0x5640e64085833e 0x15d442f83810e02)))) (q (q (q (w 0x94c08280850ae6 0x22f4248819f1116 0x59c16788650972 0x227c02e815110d2) (w 0x2166ca80491192 0x184c2fd8ca9049d 0x11043bb80970512 0x1e943a48711086e)) (q (w 0x26b442640978f5e 0x1f6c13684b70fc2 0x1c408d83130a32 0x81c04b83c90aaa) (w 0x237440b85730aea 0x7c422f8491033e 0x29ec08184b9117a 0x5644698687000e))) (q (q (w 0xb3c0428aa70e02 0x1740a8886902ce 0x365402488c9113e 0xedc1e340979116) (w 0x16bc1cb86430ad2 0x2b62af86870ba6 0x86c13682f11099 0x22320e6c0650236)) (q (w 0x10dc3bb8ad109da 0xe5c05681cd0792 0x7442e982a50b5e 0x25c321855f05d2) (w 0x12e445e819f11ba 0x234c3438a7b10ca 0x214553870102b2 0x1744348167059e)))))) (q (q (q (q (q (w 0x365402488c9113e 0x14b461940979116 0x1e3c04b83cd079e 0x22f4248888b14f6) (w 0x25e44f81670972 0x25c0368a0b1671 0xc4a04bc89f00ba 0x484092864301c2)) (q (w 0x67c042809705d6 0x23240b384b9117a 0x3654024815110d2 0xcc44fd4085913e) (w 0x30d4071884d05e2 0xa8c17582ed0682 0xc4c3ed86430ac2 0x48409280e100e2))) (q (q (w 0xb3c0f8888b003e 0x239431d8c86812f 0xc6416a83330626 0x9b442682f1074a) (w 0x244c038811b0fb6 0x8fc0cf821f012e 0x144c0a64097902e 0xc6418e803511ca)) (q (w 0x1b040be895d039e 0x21940cf88171672 0x49c0708035847e 0x12e445e8085012e) (w 0x54443488c902ce 0x227c6ca804900ba 0xd466f408590ca 0x38408c82eb05da)))) (q (q (q (w 0x2ce413682ad12ba 0x1740cf88dd010a 0x50a01ac89f0092 0x2b32024c0d101ae) (w 0x80c0f2836113fa 0xa2c566405d85e2 0x4840ba836101fa 0x2c02042c2f10cf6)) (q (w 0x19410d86f10986 0xa2c1b08175024a 0x38416d8acd0cca 0x434344805d010a) (w 0x1ee46ca8035115e 0x227c178867b1252 0x6dc40b89130376 0x33944ae405d8662))) (q (q (w 0x43446e8c5d05da 0x67c22c88e5055a 0x22bc44f805d109a 0x21f202ecd95006a) (w 0x38c07480858636 0xbb4136895d173a 0x23744268097855a 0x1164472819f1116)) (q (w 0x202056c833021a 0xbb41cb81d10c56 0x17cc35989d70932 0x60406140d78eca) (w 0xcc4285877082a3 0x19ec4198cf7117a 0x2a34230848a82b3 0x1094226844b0986))))) (q (q (q (q (w 0x1a7a0b3c0b90186 0x112c2618a8d08c2 0x14405f8447089a 0x14653a802f139e) (w 0x30c0b3844b1569 0x29d40ac87db00a2 0xd5c18b40518cf6 0xcbc11e82db176a)) (q (w 0x342432986590986 0x18e42d786f10c3a 0x22fc1e38435072e 0x19ec1ba83890afe) (w 0x15942e581c300ea 0x121c27480d682b3 0x116447286890986 0x1bc42e588af021a))) (q (q (w 0x74402881590cf6 0x7f414180e102ea 0x31f452f88d3024a 0x67c40b89e100ea) (w 0x2b4419810d0d12 0x227c02e88af18e2 0xd64328d95006a 0xbaa028c5c918f9)) (q (w 0xfbc1c3405d99c2 0x19ac2b28d6e815b 0x56629d8ca681af 0x59e17882a5042d) (w 0x12220e6c5030911 0x73e33d846301ee 0x80e12182410595 0x81627982390aad)))) (q (q (q (w 0x136421083ff10a1 0x86e2258b56840f 0x119c08a81131acd 0x93e22184488473) (w 0xc52129c3a3078d 0xacc43e425588d6 0xb5637688488513 0xc4e1a1834515b1)) (q (w 0x5ba197c5f70009 0x4cc42843818266 0xede18a86aa874b 0x21321ddc5c900cd) (w 0x138433343cd8db6 0x35606880d50962 0x13746d480d90ccd 0x117c06a84890916))) (q (q (w 0x3562b286870cee 0x1d9206cc6871b35 0x110e65384278bfe 0x1fac06a80d910a2) (w 0x159440c8c571a3e 0x16d43f18d0f0b92 0x140c42844498cee 0x1126224887088cf)) (q (w 0x11ec653853b0859 0x1232216c45f0902 0x1a5435984e901ea 0x12d42c0884b0be6) (w 0x117c21684698cee 0x44c06c85bd0b86 0x16d462b8d1f0fd6 0x343c2b285c91032))))))))) (q (q (q (q (q (q (q (q (w 0x189a224c44910e2 0x1124426446b939a 0x347c3f5888708d6 0x159433b881918ae) (w 0x343c43885c90d0e 0x11262da845f0fc6 0x10b223dc00b01a9 0x159c234842d8226)) (q (w 0x11ac42680d90b1a 0x347c3f5845f0d0e 0x19dc2e5888718ae 0x11a223ec7e30aca) (w 0x159c23e80d5194e 0x11ac42680d90b1a 0x347c3f5845f0d0e 0x19dc2e5888718ae))) (q (q (w 0x11ea234c7e30aca 0x161c428842d885a 0x1f8c1ef81c70bfe 0x172c06c85650cee) (w 0x329a005c00b08d2 0x2c3008581085a 0x3642b286770fc6 0x272c1e3400b8b96)) (q (w 0x7441cb807503fa 0x159c4268cb31946 0xf7e2e585650b1a 0x71c27480390919) (w 0x212c2f986011326 0x159c25a87650b0e 0x172c2b2858d0cee 0x9044b9873c885b)))) (q (q (q (w 0x7fc0fe8a990eda 0x104c0e8860d074e 0xf1c45f8a5d0b52 0x1fac02083af00ea) (w 0x21142168375071e 0x1a1c2c6845f0922 0xf7c00585cb0aca 0x112433b84691032)) (q (w 0x2dfc57d83b28017 0x10b608987ea87bf 0xbb40fb82b51015 0x20dc081812303b2) (w 0xf1c1cb83a3095e 0x1d41ba844908da 0x1b403486fa88d3 0x11ee373883488d7))) (q (q (w 0x264223ec55b107d 0x5ba241c83f09d2 0x8e224ec3611b16 0x21c412e8687037e) (w 0x18c441e84c51a1e 0xd54045884d0a42 0x1f8c24e8913069a 0xd56151883f0d12)) (q (w 0x11d410c864519a9 0x50c08080e10072 0x27408183270092 0x5bc0b680b5016e) (w 0x1f8c151835506ae 0x1f0c41a85510b6a 0x137c241817502ee 0x20ec10383ff0a2e))))) (q (q (q (q (w 0x20fc23d84e9086a 0x1242e488188093 0x328c6af83b08093 0x93a05acd0f10e2) (w 0x93a024c0490a02 0xd5602480b789fe 0x4bc0be834902dd 0x31340f487eb106a)) (q (w 0x108c20f84250102 0x221c1ff820710a2 0x206468f85650cee 0x21c468780490b92) (w 0x322442644238b6a 0x10d421183e3016a 0x20f41aa883f09d2 0x312a024c0490892))) (q (q (w 0x20f434384ad072e 0x13fc26d883b00ce 0x1564226824f0f86 0x2d60248207086a) (w 0x26ac40c85cb14a9 0x2bc11c85f306ea 0x1b6c42689930786 0x1f8c2568397106a)) (q (w 0x20ec26d84c50d0e 0x13a4103884b0092 0xffc28b8689086a 0x1f0a127c0b508f6) (w 0x13a421a844718e6 0x93c23380b5107e 0x310c2a8424f87fe 0x13a421a824f107a)))) (q (q (q (w 0x20fa05ac0b5107e 0x26c0b540b7816e 0x2ab2127cd8100be 0x9340a1831301c2) (w 0x251c4c980870632 0x44c08a884d07ce 0x93c2578b7f0206 0x137c281883b098a)) (q (w 0x5dc3e1844710a2 0xffc10387e3108a 0x155c0ba85470d12 0x10d423d884b016a) (w 0x2da05ac47d09d2 0x20ec5c0884d1912 0x12405a883d00ce 0x20d2024c4e9086a))) (q (q (w 0x12b2024c04905aa 0x2d634084bb08be 0x145a05bc17b02dd 0xffc1f1841f016a) (w 0x93e38a8b76840f 0xb5629d853f10a1 0x11da1aacbeb08ed 0xffe0da837f004a)) (q (w 0x362211c37713dd 0x244436440d98b96 0x1b1420d83c2884b 0x1542233c523086e) (w 0x2d3a23ec523086e 0x251c18186b3088a 0x11ca222c69511de 0x1dca241c0eb06d2)))))) (q (q (q (q (q (w 0x18a2065c4d10196 0x2fc2251c6390db6 0xcec0a644a5875e 0x28bc3e1817b011a) (w 0x454257851905aa 0x17245b68818895b 0x25d225acd0f10e2 0x12b40a6884b0632)) (q (w 0x5ec00480110202 0x1f0c22f883b011a 0x12bc16a8519145e 0x11144254011822a) (w 0x211400884e90a2a 0x45425782d50a32 0x9044b98b188023 0x12944218a8b0bde))) (q (q (w 0x14645e08a2f0022 0x12d44228115095e 0x112c060401180ea 0x1dc41a82a30302) (w 0xb5451787c30136 0x206408a84af0a32 0xb544a040118022 0x604060844b10a2)) (q (w 0x244a256ca2f0f86 0x60405c81710116 0x34cc3e144dd8fc6 0x16c1cb851909ba) (w 0xa94256805f00ae 0x15c02d83ab096a 0x21ea256c83500be 0x10d422087c30552)))) (q (q (q (w 0x12b440c80750792 0x16c1cb84b5106a 0x33f425944ad80ae 0x1224243864906ea) (w 0x3ec4dd44b388be 0x158c068836e896b 0x1292068c0b50dc6 0x137622f84a5822a)) (q (w 0x10b226fc51105a9 0x4e4549442d822a 0x2f415388188273 0x10b4259806500ea) (w 0x101c1c587970f86 0x20fc243837507fa 0x91c2bb40bd8892 0x14d405e82d487fb))) (q (q (w 0x2f64de884909be 0xeca23dc47b1095 0x10b46d884af095a 0x212415385d90c72) (w 0x11ec4c985f3107e 0x11a43cb88190f86 0x1124005838f1086 0x13a41ba89bd1092)) (q (w 0x20d2005c83f0092 0xdc0bd80c30552 0x1e5c1c987c30062 0x124005846986ea) (w 0x212405e883f0892 0x10d4234400b937a 0x19dc6a083970786 0x117c1ba800b0912))))) (q (q (q (q (w 0x212405e883f0892 0xacc69b400b937a 0x1453882eb05de 0x148c234c4450a3a) (w 0x40c12685f5088a 0x212c42089471326 0x19cc33b84e90962 0x2c24584870c92)) (q (w 0x117c4228837107e 0x24fc363400b817a 0x137e285800a8967 0x10d43e181830ab9) (w 0xe5c1e383c300e2 0x12242438d4106ea 0x112422f800b09be 0x2e05e89bd1092))) (q (q (w 0x12c4243838b0859 0x2c36780bd0c92 0x2e005851108be 0x2c25a84ad0021) (w 0x2e41f89bd1092 0x2c008c6f11069 0x2f6281899c8017 0x29ec3bb418390a2)) (q (w 0x18c665816a895b 0x5ec08a809b0532 0x2741a5817080c7 0x2c9c3df8835064e) (w 0x2c3f184b70c92 0x12c625a817b08be 0x514151815b0171 0x12c42168087106a)))) (q (q (q (w 0x1f8c03184b502f6 0x21441518cec80c7 0x18c0248503106a 0x1943cb87c302f6) (w 0x20641e183970796 0x112425c883f117e 0x137e00584bb1092 0x18a270c50319c5)) (q (w 0x27c05d8049083e 0x5ec03284e110a2 0x18a296c0710f86 0x4bc09f87eb0756) (w 0x5ec032809f02d6 0x1c43e18087085a 0x2c9c32584e6827f 0x4fc42885030266))) (q (q (w 0x137c1ba845f0a5a 0xeac1d2816a827f 0x12d403181150136 0x1f0c0bd813f08fe) (w 0x4fe005806500e2 0xa640458d1d0fd5 0x5ac0b8812f1226 0x194c05e8851013e)) (q (w 0x20d43e184b70546 0x5d40bb8103072e 0x4fc09381230792 0x2124224845f0fc6) (w 0x2c25c883f0976 0xd04596873c827f 0x90457f817114f6 0x2a2c2f7809f0052))))))) (q (q (q (q (q (q (w 0x2f4421885103b2 0x40c25b86530d0e 0x48c1cb87c302ea 0x1d405789371426) (w 0x20dc26f813f1032 0x12e441f845f108a 0x2c25d88490892 0x244c0458a78827f)) (q (w 0x10cc0988353153a 0x12ac253816b02e2 0x2ea14cc09f02f6 0x10b4091808700ca) (w 0x351a05dc17b0206 0x21c58b835396ae 0x4bc09883ab0fd6 0xa6405d816b096e))) (q (q (w 0x1afc22f87e3013e 0x5aa23fc17b0016 0x138205dc17b0176 0x27425a823d0116) (w 0x2f435480bb0136 0x5ec23f88510266 0x1f0c21a845f0fc6 0x12e441f813f0882)) (q (w 0x367442840bb8016 0xa8c0c0808709c2 0x2ec216807901c2 0x4fe0bb8904817b) (w 0x11fe1778aa71a51 0x5bc098829d14f1 0x214404f847f0682 0x60440c808709c2)))) (q (q (q (w 0x20d409f87c3017a 0x20dc081842d003a 0x2ec070846d0fc6 0x2f600584b9107e) (w 0x5c40b6809f0749 0x58402480be82df 0x22c19a8143029a 0x5bc1a48913053a)) (q (w 0x1263f18175106a 0x20dc40585f102dd 0x7c092806908da 0x2f409f87c30092) (w 0x2c25c883f01c2 0x4fc3e1817b0176 0x7e00584b9107e 0x1e5c1e4804d1b1d))) (q (q (w 0xd0459440498882 0x1c5c0bd816f086e 0x402680f10792 0x31c08d8845106e) (w 0x194c14c81828003 0xf1c21a8397096e 0x1f0c0008d8f0796 0x46c08c88470092)) (q (w 0x20dc05d80bd003e 0x1afc22f846d0fc6 0x212425c883f0892 0x2fa000c00b0976) (w 0xc9c14e809d0896 0x5140a688350262 0x2343f1812502ea 0x1ad42f98bdc803f))))) (q (q (q (q (w 0x2c9c339884b0d2a 0x4bc18c87eb0716 0x14440bd8145029a 0x41d784b5011a) (w 0x5ec2258c788093 0xf6402483b300ae 0x2fa024c001011a 0x5ac098844b06a6)) (q (w 0x2343f181150136 0x18c40c40bb82f6 0x40c00f806500ea 0x144405d84b50962) (w 0x1e5a000c0490002 0x355427486490192 0x110409380e10aae 0x43e1817700e2))) (q (q (w 0x12e441f844908be 0x600584bb1092 0x2340aa8b57064d 0x7e0c087e3096a) (w 0x7c024c09b017d 0xaa40c0808d003f 0x1f0c21a883509d2 0x428c82d5145e)) (q (w 0x18e00584b9107e 0x2114031844508f5 0x7a031c0010a32 0x7e046844b0552) (w 0xa4414e83271385 0x13a400f88348177 0x18c2aa855102ea 0x146451787c305aa)))) (q (q (q (w 0x2c25c883f0002 0x19dc1c78b268003 0x2f14068836a8017 0xe4200fc45f0976) (w 0x3642031c037080e 0x94413a40bd81d2 0x8413640c9861e 0x239a078ca0b01d2)) (q (w 0x107c6ba41618b1a 0xa3c3f88c6707b2 0x27a43c186630ffa 0x5be33f82f50bba) (w 0x2261c58089081d 0x2e620c1c2d30075 0x1d45f642758cf2 0x19e40e186088523))) (q (q (w 0x19dc65385808533 0xb56181830a853b 0x17f43b28a671a55 0xc3e3228bde8617) (w 0x2fd21a9c5bd1971 0x30cc2a9855509da 0xbac66882ec874b 0x10b62418478881f)) (q (w 0xfc44c983f31835 0x11fe1378b4e8893 0x173c68f448391de 0x12c633d8a2a894f) (w 0x1e3209cc2bb0271 0x3fc6b142bb8cf2 0x137e2e58a6e896b 0x361a273c66b12f9)))))) (q (q (q (q (q (w 0x170c4d2452d88be 0x10c62a184308ab3 0x8e22adc3a91b59 0x108410342398d0e) (w 0xb562f182d4840f 0x2c72210c5e512a9 0x1704545456b8b76 0x2ee0c380ba8af3)) (q (w 0x348a158c0e30561 0x16f4468457b82f6 0xc9403981668afb 0x1ce2b28275037a) (w 0x18e42d582731401 0xc9637d8cce84e7 0x191a2bfc5f31901 0x23c20c6cc95031a))) (q (q (w 0x159433c8533037a 0x16962e488308b47 0x42e1d0810b13fd 0x48c205810f07ad) (w 0x43460c83bf0a4a 0x2e3c46d8bb913e2 0x42c03384510d2a 0x3ac0728324877f)) (q (w 0x27c427d83990772 0x11441df88dd1116 0x243c08586d900ce 0x3204125895c8217) (w 0x132435b4325863a 0x42420543bf8d2e 0x169a27dc127024a 0x1b403487030816)))) (q (q (q (w 0x42c42a44fb89f6 0x7ea2d3c86110a6 0xc1454445df964a 0x22844f088b2860b) (w 0xe3c07f8d8901ae 0xeb426f45e1838a 0x19fc2b284e7002a 0xc9c045814889bf)) (q (w 0x612273c34b1226 0x3324139418581ea 0x159434381c5037a 0x19e42e587650daa) (w 0x182617a8a688be3 0x184e68384591129 0x2d3a20cc419160d 0x2082313c417082a))) (q (q (w 0x167a314c83108b2 0xf1a316c26704de 0x3502056c3c9015a 0x278446846319aa2) (w 0x1aae0998b368d43 0x246a357c1770fb1 0x34e429086bb8b2e 0x42c47046c1821a)) (q (w 0x236408346cf8dd6 0x41e36788bb0a42 0x2592371c6bf15a1 0x238403389390772) (w 0x239408386cf1176 0x148444441078dc6 0x306408386cf1176 0x20402d8280820f))))) (q (q (q (q (w 0xd9202dc5cb03d6 0x11e423a845308aa 0x1b3e0e189128773 0x15c2382c5b71665) (w 0x1bc4450470b9616 0x33e441e85670056 0x17445a4471190aa 0x96c206860a8e2b)) (q (w 0x17dc48e8c8084b7 0x14842768444881b 0x120e29084828e2f 0x1cd62b08a3d0965) (w 0x1cfc2358d250791 0x185e30b87ad0f5e 0xf2a3a4c6410351 0x121a1bcc379101a))) (q (q (w 0xa8414a47718716 0xa863278630852b 0x322a318c4fb07ad 0x17e45fc464f89e6) (w 0x10923c0c7a907ae 0x1ada3c6c7750f6a 0xb5634a899305aa 0x2ba3cac6770da9)) (q (w 0x22c49a47bf8b92 0x251c65084208f87 0x1afc1e647e188fa 0x1fa6031825c8fc7) (w 0x15423f5c6510d79 0x12ba3fac4f5153e 0xddc45f47fd898a 0x1ddc53d84689013)))) (q (q (q (w 0x2114222851d106e 0x202621d880888d3 0x20dc3a38b8308d1 0x211422285230a3a) (w 0x2a5a234c83b09e6 0xfdc32284790626 0x13cc42282051796 0x11a4405c24d0d2a)) (q (w 0x1a5435b86b3049a 0x1b9c425883b09e6 0x1f8e41f87e3109a 0x19041768b450b39) (w 0x2b722cec645089e 0x1f8c41a480d83b2 0x318420c89508fc7 0x308c2418521130e))) (q (q (w 0x15ae0ec856a9083 0x1fd441b88451081 0x1a54000883d0a42 0x2114000883d0e2e) (w 0x1f8c41f8be91032 0x355c0008cb48e2f 0x212a40cc9bd1092 0x1c5e3f188190e2e)) (q (w 0x163e2c786c117a9 0x44c9824d08d1 0x20ec40586950d6e 0x434a86b71326) (w 0x18e2234c47b107e 0x13cc23d46c18bfe 0x441f84691076 0x11a66bd8a408003)))))))) (q (q (q (q (q (q (q (w 0x210c23dc5d311bd 0x212c47784690e2e 0x441e85211aae 0x11a64de8849107e) (w 0x11a42da88df1a1d 0x212441f8001107a 0x641a83cd137a 0xf2a1e6c05503dd)) (q (w 0x44000446980da 0x460848c548003 0x31d45ed47178772 0xda423b47e3821a) (w 0x10ae2158c8e9017 0x177a18bc6a9062d 0x1c4445145df83a6 0xcce19980008e23))) (q (q (w 0x2cba1fac3f51361 0x1d3240cc4591026 0x2744489474d81ee 0x20d607e88130cf6) (w 0x22ec16b86cf0055 0x1244198892d01fa 0x2cec45646cf9026 0x20d415583410d9e)) (q (w 0x14c45b446cf9062 0x13fc1ba800f078e 0x12e46b084890916 0x124401588bb00ea) (w 0x14c633286590cf6 0x2eba402c50b1009 0x1f6415b83311026 0x22b408688bb19ee)))) (q (q (q (w 0xae43d98531100a 0xaea298c74d0cca 0x1ecc29884b50c5e 0x1b3c5fd86630572) (w 0x19ec3a688310b4a 0x14c654e83608577 0x23440e883af14b9 0xb5c0cf857903fa)) (q (w 0x1d424888bb0056 0x20c449680fd0662 0x14c215dc2bb0b4a 0x26a43ec45319026) (w 0xadc2988175030e 0x43419880fd05b6 0x19ec36782bb115a 0x1a6c21242bb9062))) (q (q (w 0x15942e582748a63 0x1b3e30e8a488b4b 0x1a7415983430619 0xc3e1878ac8900b) (w 0x19ec52b8bd305ad 0xc9c05d88c2906b 0x20ee2818a1e906f 0x5ec09e8b89064d)) (q (w 0x20f61a58326827b 0x20fe33b84430edd 0x1ec2144c2b50511 0x210633d81cf1786) (w 0x210e45681071139 0x3092037c06f1631 0x2b74037484581da 0x7f42f182451736))))) (q (q (q (q (w 0x16ec4868971190a 0x7f2037c1d9034e 0x4242c5826d0236 0x25a45e38343020a) (w 0x14bc355424583b2 0x23bc3fa80048a5f 0x9c22ddc695064a 0x9a430881df15fe)) (q (w 0x3c453d4269868a 0x1aae18d8aee84e3 0x33ba04bc1a7012d 0xbb4175830504ce) (w 0x16ce2d986cc9093 0x123c176826719d1 0x14ec0b846cd855a 0x5b421781689097))) (q (q (w 0x213666e8474885f 0x1bf2305c4090c15 0xdd40a746fd81da 0x19dc593414f8be6) (w 0x2a741938a5090a3 0xaea149c17d0526 0xaee45688431032 0x20664778a45128d)) (q (w 0x2282309c6131149 0x13d464148719ae2 0x221e02f817090f7 0x313a1f2c0e907c9) (w 0x3a444c2c701c6 0x136c3c2438d871a 0x14fc25b44db8d52 0xac000488d8752)))) (q (q (q (w 0x1434280800e9187 0x5be30e816e91b7 0x202473c2971785 0x2a02478c61b0752) (w 0x32944f5490581f2 0x3941cc83a10df6 0x243652f89f101d6 0x160c12a88ff182d)) (q (w 0x18ac11e89df132e 0x19bc33f82750c3a 0x33ac0a142558aca 0x182633786089223) (w 0x168c29980310c65 0xb7a2d1c5cd0aca 0x24c2319c2b901ee 0x12ec242451b8a36))) (q (q (w 0x1dc2494c66d08be 0x52a3b8c00f052e 0x1444049814d02a6 0x4441d0849a8297) (w 0x54e0de88348223 0xbba1d0c5410471 0xa2606982eb0512 0x216069831d0109)) (q (w 0x14fc05a4835858a 0x69c48c40b58752 0x73623081cc9263 0x271a49ac37d1041) (w 0x261c52d493991be 0xe5c1b787c90f76 0x18ac4db802a927b 0x174410685ab0922)))))) (q (q (q (q (q (w 0x1e7c1b9836f03da 0x7b6304867f0f92 0x317c4a0c9f11141 0x198422f83b10852) (w 0xe5c0f687dd089e 0x198438a41ed839e 0x7b4304867f0fba 0x10a41b987148853)) (q (w 0x73c304867f03da 0x1a441798856839f 0x7b633785d10cfe 0x7b430489391aed) (w 0x7b60e784dd0ba2 0x1a4424482d31521 0xbce2b2867f0cde 0x10a630d8ca709bd))) (q (q (w 0x122624382d301ad 0x357417984610851 0x13760e785d103da 0x12265238ca70911) (w 0x12244a089f11aed 0x73c1d783ad08c2 0x182422784dd072e 0x173417985aa8913)) (q (w 0x18424481ed0aca 0x18633f81cf09ba 0x30420e7c3af0101 0x7b63ee80ff1a2a) (w 0x18600086eb00c1 0x136a179cd771141 0x1b5414e823d059a 0x19bc30e862b136e)))) (q (q (q (w 0xb362d285650ba2 0x182440d88df0055 0x122636b89c90ba2 0x107c117860b04e5) (w 0x9ce30d85a91402 0xb7c34f803d04f9 0xc6413986630cc2 0x12246a28c3f128e)) (q (w 0x182437686eb09d2 0x1b5c4e4867f0ba2 0x2d343c242738cde 0x1f2411a82b908c6) (w 0x30fc30d8c6b1402 0x174433f88250bc2 0x186c16642358aca 0x1a441398235174a))) (q (q (w 0x19bc33f85d10dae 0x140c28886eb0c12 0x4030851301fa 0x7141c680d680c3) (w 0xbcc46f8856846b 0x107448b42738002 0xb36015881a84fb 0x1bac139849110ae)) (q (w 0x272430485d10dda 0x8e2139c0010dae 0x18ac36a8197038a 0x215c28c866f174a) (w 0x2cf2179c6ed0dd6 0x18c42988630d1a 0xb4c16883910806 0x18ac5cf86d5038a))))) (q (q (q (q (w 0x1b7c1798cdb174a 0x19fc2e886ed0d22 0x237c42a42d18cde 0x174436b89c90dda) (w 0x184000827305a2 0x35740c1825485a7 0x228444889f7072e 0x1594168820d05a6)) (q (w 0x1744375869104e6 0x4337867f00c2 0x215a0c1ca8700c3 0x60e0308183097a) (w 0x215a12ac1d117e5 0x1840c18273897e 0x314c1888b668307 0x16940a98533037a))) (q (q (w 0x277c00041538aca 0x60e376818285a3 0x60c030868b1271 0xbce347880085a7) (w 0x834117815302dd 0x19fc2ea82f51216 0x130417980fd0cde 0x1840c185470922)) (q (w 0xc5418b41538002 0x277c11e8461056e 0x2e943c9861d0852 0x1fdc6bb85650b4a) (w 0x4337867f0976 0x5be2e8818300c2 0x3840bd89ed024d 0xc5440a88ff02ea)))) (q (q (q (w 0x36400a84df13be 0x8f433782b70a8a 0x2e9430e80010b4a 0x60c2a380610982) (w 0x2932106c5650cfe 0xadc4ef820d0cba 0x169411e82d302de 0x60c5d2861d0002)) (q (w 0xdbc18a80f2841b 0x8345a4849f0952 0x8f415b8545046a 0x15942e8866f0cfe) (w 0x130406c80010b4a 0x151c03082d302de 0x3ce0c18ba50c3a 0x65c0ce839101ad))) (q (q (w 0x433780f3001a 0xb34169816f0ba2 0xb4c37681830002 0xebc618828081af) (w 0xa3c30e87e50bd2 0x25ac48581e70fe2 0x168c429897b09e6 0x19bc42a88630976)) (q (w 0x1b7c16986ed00c2 0x35c00082f50cfe 0x7a40e740d78306 0x17a42ea878306e6) (w 0x25ac48581e704fe 0x1b7c4318a9509e6 0x12ec42985a312f6 0x60c030866f10aa))))))) (q (q (q (w 0x54c17a80d70dda 0x21fc43140618002 0x440d86df0056 0x1b5c4e483410306) (w 0xae37680d700c2 0x272401585211805 0x60c06b83410dae 0x18637388548057)) (q (w 0x30fa06bcb1b1781 0x20d417640f38a76 0x2d44734153855a 0x2d622f84bb0cda) (w 0x272434a89771329 0x19ac2b285cd0cfa 0xac27980ed055a 0x1453d848e82df))) (q (q (w 0x21644cf802a8307 0x1ec20b7c6f702de 0x19b434f80f5094a 0x67625d80b508be) (w 0x3540c285110edd 0x156c17c8b6d0f62 0x6742b285cd148e 0x19b425d845f016a)) (w 0xac15f88530fce 0x3842bd402b82de 0x16b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(2,314468809833471633322033012780),(3,1805979735667294212),(5,8449599695888791535749),(7,119860593524869),(8,163847),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,9187478468785342161058),(21,1121523315238240353),(25,66498447197157976790220944),(26,139649050722388),(29,73753035317191154599231637),(33,32039928803546090067722260),(36,7674638256168252833927),(40,66523675041828),(44,53198897996225465208152199),(45,71939609694261269792940167),(46,4649056921673768730646),(48,16980295766),(49,14228693133),(51,66527433515093),(53,29139809861637),(55,572013784303312937),(57,8560329707622189408425),(63,11275468937),(64,1071984270166769830),(65,1148555359436914878),(66,309517048606306346713332465668),(68,71334740884036637108084869),(74,1035947775090065607),(75,37782843027600637939752982),(76,7181320245),(83,67102983767830900373586054),(86,97926828761958441661038596),(87,57179973926953),(88,722988418703555085364703068164),(90,66498742345048310990667797),(91,999903581216841870),(93,8117436684477937098892),(94,1769950940997263366),(98,8523409190731657134287),(100,105016045478050),(101,2150170652589545835751205056823317),(102,572024229395554336),(103,459414994304696340),(104,75263823593770421912248452),(105,67),(107,119688342092277902438055995),(108,127008962699471),(109,9076798002144061571207),(115,50583239565331),(119,46732801286149),(120,3557031941),(121,8265145765950108827744),(131,138546787311701),(133,123703179010133),(135,1843307),(136,6308945927),(150,4685932413567103205380),(156,118210050556051),(157,9150454357554480742416),(158,58337681410423267391578253),(159,6509740049),(165,7859236318339858276500),(167,1044961014946766885),(168,7674714826158011154568),(169,309517048311104395588531273732),(170,1004423675800354956),(172,8449613206687674122437),(175,68725584339004),(176,311992023466418580665611681858),(179,8560158544446459527332),(193,65965515419316605992471599460181704708),(194,1098999269854716051),(197,4612176961917619044372),(198,2474706541639984282934696663859250),(199,218259904036963),(200,224307217989731),(201,213861857525859),(202,216060880781411),(212,55531914207237),(216,10773132750418941878276),(217,10773348923201055662084),(218,10773348927599370608644),(227,810742502202318980),(228,1026919682631073957),(229,1026915284316102788),(230,1098998720098902164),(237,609133602644441471966393999392),(241,10847144907794660253702),(246,73752592536779441709686917),(247,126455515504774),(249,2751725575),(250,139103723774005),(251,468396903785209861),(252,25389877416324768745963524),(257,29140346839060),(258,563003285440143392),(259,76171514123198172359172303),(260,101716705206406),(266,6789194545579203674132),(269,923334141616988300),(274,53332018831392),(278,1806001728584532012),(283,572024229798355023),(284,8523395679932774629508),(285,55617265986644105547751509),(286,102266259734690),(290,38387305950939093246844969),(295,468430992672440327),(297,468430990658830343),(298,1148545463832068135),(301,138554371768461),(308,572014334193319983),(310,3557064724),(312,1787965339506835479),(313,1121515618522628192),(314,1044961022799421613),(318,274854728797776962301364633666),(324,3910988990995329368068),(328,66525151658025),(329,990898032773185684),(330,102266460979345),(331,121510330744965),(332,8449626711987857039533),(334,71335183677961896652873934),(336,74357977846845786507894990),(344,3557064723),(349,76170222711481080994562169),(350,41543364945224170936768836971429052596),(359,262151),(360,103915527094324),(362,4686035995257410584622),(363,846777897163456660),(368,101167217877125),(386,4094124054),(387,53881573187643),(388,58830852235300),(389,9335151506615074267348),(391,5838807047),(393,4685950410921437724716),(401,108312969494662),(402,69827377405997),(403,106115557081250),(406,9335043388883439091857),(407,21104030004188964766231287831347085375),(409,139101174472756),(413,16980090932),(414,463926291520200745),(423,140200551743650),(424,1148555359436914863),(425,734156016614973540),(426,901257829137542571259274493972),(429,222855202075917003446466691076),(430,73753182904656193364074549),(433,80273342496835),(434,32039855016569794759639046),(435,46732801286166),(436,32039670540121858879045636),(437,1121517267924459668),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(444,563007134804582408),(445,567510734566326359),(448,999919526551486606),(449,626471413061253009550160543838),(450,105562780737569),(451,11953940565911115702276),(454,1031444175261311109),(457,125358017388676),(458,125358554259588),(464,9408879927867479441540),(466,2535563673064706714421764238442528),(467,12027736550504854511622),(472,117661570228358),(473,126457663250566),(474,126458200121478),(475,628949711360505988119847649435),(476,3911124121526621863942),(477,66526292647977),(479,68725852823612),(486,126455515504777),(491,15053020595190753755202),(493,923326993851793540),(495,631423777459952433327488295118),(496,932334193106534532),(498,262470492037476332792856092678),(499,986377388634980484),(500,25389988159855548839403526),(501,65894058146399393546289284),(504,57180846399558),(506,68727664648261),(509,8523702366),(510,3984965149812410785837),(511,88255274563533723457126437),(512,9003056068993060839629),(514,74659729681894428019957924),(517,1842018981268070406),(518,4686036001857030864941),(519,10847144909993683369990),(524,69827377619015),(528,4095636594410358423596),(529,53332018872397),(530,13503588686185123004494),(531,1099005318041018564),(533,15436669071),(534,32039928803546090068017158),(535,932349587209011350),(536,9408807865323961450646),(540,563007134804353069),(543,68725651152941),(545,73752998423698609201070285),(546,4686036002956072681524),(548,572025879132741702),(556,139102516093015),(558,14351972260597132320786),(563,4686022491057880162372),(564,57179973910533),(565,218257487446025),(567,66523675041830),(573,1040424431178752087),(574,69825498677327),(575,572025878461538351),(577,572025878663061551),(579,990910679573102740),(583,4161183766),(585,134152768102563),(586,6936754982421592703109),(588,67625804152854),(590,4503172834296600617139017358721169),(592,2617507847),(593,584377824726676274136057512110),(594,1040450275608510599),(595,1040457422299537541),(598,32039854985043497655132164),(599,999917878962077846),(600,117110337872035),(601,38387896273771601955930159),(602,8560320691626237665413),(614,441403896880578610),(615,262472305979644112343537303579),(618,1044962115666501694),(619,38387305703209776183558160),(624,986405427121127564),(625,628941247698974383220416757902),(626,1139534415213011077),(627,66498041382293656504058001),(637,224855832674336),(644,123709488275664),(653,53332421566486),(661,125355265302633),(662,8449622213886928781460),(663,137454054760658),(664,13503588675189469831246),(667,8301967182757513920662),(674,74357940935341591244529842),(684,544991085953859592),(689,1121518367436087446),(693,56631627194409),(694,3726688205987186515988),(700,6912548900),(702,1135033558257049705),(703,130300651741244),(706,1062977070777794724),(709,2576128482901506729126833940480006),(711,4685936918816468164630),(718,74357129228999522687541286),(720,137997098778716),(722,127008962420909),(723,1117016417009041600),(726,1026939476591943827),(728,563007134804648013),(729,631423777755140872551546732710),(733,2576175536713696800435846708215861),(749,9187586560124268249257),(751,468401852191678500),(757,55531041947701),(758,68723436593188),(759,544992182982221832),(760,71939794170730649237487797),(764,1639370194458083372),(765,1639378441399271468),(770,990910129817288885),(777,1139537163924217958),(778,1648378493358686254),(779,20937592543553154054227870507455594514),(784,981902380337037398),(787,69827377635407),(788,6198664521646495924264),(790,468430990793498671),(792,32039855016569795229794336),(793,9002970478057132163219),(795,170158797841034064484128716721079984373764),(807,563003285574426692),(811,1067469668241670228),(820,1819512526996881452),(847,73752887684684622807072900),(848,1135033558256771113),(850,1148553160883396798),(853,68725651234869),(855,1134986279256858657),(861,38387195225429858958237718),(864,8781695140107338227888),(870,2150190453584585937943940529537028),(871,8523251542751781896337),(873,68916446482411162749247630),(874,1099008066954502308),(878,1112492474403037332),(880,999917878962151559),(881,2089084),(887,47833453936662),(890,1751936540138848260),(891,2039932),(892,1769950938648330244),(893,1787965337157812228),(894,50583239565348),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,544994935452770372),(899,9076843046387410395302),(900,123314344747334449559617602),(901,20605143555358485742725729717542469676),(902,125357211459689),(903,134702926627003),(904,1026938368556703785),(905,110016861820443818581393452),(907,477432143741042708),(908,37782953708079925550268453),(909,990909028627644563),(911,959382182505652317),(912,68726724984891),(914,3318049),(916,3219749),(917,3252517),(918,2662693),(919,3350821),(920,3186983),(922,172883715232398104363020297572664717205548),(923,1148517422460141730),(924,1769972931565568044),(925,14352044320389790793794),(926,1783483730447679532),(927,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(931,269902968788186869195566759980),(932,55530907574277),(933,4612172464368527114300),(934,9298118379386046562428),(936,37782769240639187515318308),(938,4575269945379467411500),(940,3350845),(941,311980839500503972109145391108),(942,4649056922774018572332),(944,68725584339012),(946,1099008066954502340),(948,269902968788186869195566759997),(950,3252551),(951,119860593524928),(952,8043753310768690528389),(953,2150158273189152981948456065581074),(954,14942340130748496445506),(955,14610298737421724516418),(956,14647120165776485146642),(957,14757800630218742456338),(958,15052948535398095282194),(959,544992186539229222),(960,8275532635339926829490472726577196),(963,262472305979671137239970709570),(964,20605184100368234123130393486312914948),(966,2576168109073645555594934409068610),(968,468429892288651341),(970,1062976521022120100),(971,57181114761233),(972,1144040757646008425),(973,3285359),(974,80273342496875),(975,756685010740740136),(977,1026900988382969956),(981,954843394345042004),(984,105562915258500),(985,1134987379439861884),(988,1143994578694602878),(989,963850593599782998),(990,1035908187637710950),(991,66525822763049),(993,936843840987472014),(995,9187514498681872752846),(996,1008886589873487968),(999,604183656060510370532804591776),(1002,68726255476821),(1008,2576175538225038555907869116842028),(1009,69826438160422),(1012,71334445664062866655125668),(1013,9335178530961013309619),(1014,1139548160517644476),(1015,3837377668281373466665),(1018,563017030140936269),(1020,68726255427661),(1021,1117012568181407864),(1022,74961665957369359715844246),(1023,2072696),(1024,139102516609205),(1026,69823015378970),(1027,9150337241971252297848),(1028,468427693265362985),(1029,262468980880201815603684622340),(1030,56628942954537),(1032,55528894308372),(1036,477900472245833618766617624668),(1039,17046528094),(1046,32947139744644019507281964),(1051,544751954929962657785800917128),(1052,5839044670),(1053,986405429000274068),(1054,106115691421858),(1055,8523427206229543993536),(1056,66498890031626629372354694),(1057,138552828133500),(1058,563003285440004149),(1059,468427692728123400),(1060,4575269945378930466838),(1061,8080642282669011550350),(1062,20771337580031890126993015319470374932),(1064,8449599695888791928980),(1071,3837377684776531107872),(1076,1144039658134380649),(1077,1108005919353659542),(1078,1026937271394050132),(1080,1139533865389334624),(1081,8560050449808729710601),(1082,1135032458745421929),(1084,4949452701289053749914950640992326),(1085,2576175538225075449395465035399212),(1086,262463237744544753136515039236),(1088,9002857885867424759941),(1090,1116972980930379896),(1091,8191250689517230866567),(1092,247607957346947703477348139014),(1094,9076838533990616522902),(1100,68726725271643),(1108,68726724976693),(1115,1787965340110962692),(1119,57179973910569),(1121,1026874047126208553),(1126,574473998380395573308752715798),(1131,262474118076930293647676858374),(1133,123709890871429),(1135,1044962115666583639),(1140,2147647505),(1141,46732801212438),(1142,455616642962511951453515063364),(1143,69827377741886),(1144,1044962121573064870),(1145,123314344747336099095494722),(1146,69825297276990),(1147,46733271146546),(1148,5704745013),(1149,468430990793293846),(1150,56631157776406),(1152,10773132750418941878293),(1153,53332153114677),(1154,954862636805177428),(1155,17114333280),(1156,51682885484566),(1158,309517050082199019189569077289),(1159,1843324),(1160,5111721884058794669231065699352716),(1161,106115691282594),(1162,495453140528439366),(1163,262472306053458114634320543810),(1164,468429892758446116),(1165,572017632124526614),(1166,468429893160902701),(1167,554003234286264358),(1168,9408839381174900383916),(1169,262470492037476332793191841836),(1170,563000534983155748),(1171,1098981675520925843),(1172,1121517267924459716),(1173,307042076550432525621565866021),(1174,123709488275637),(1175,468429890140667909),(1176,3837377681477190721577),(1177,4026966036),(1178,954855486757838888),(1179,53329065574417),(1181,69825498669118),(1182,574474001959604417141375287428),(1183,468430992672546863),(1185,16711860310),(1186,1071984268623085677),(1187,69827377725500),(1188,16711843924),(1189,563000534983155732),(1190,13503588675189469765710),(1191,454910295165706260),(1192,274854729019115366590001463342),(1193,53332622442513),(1195,97926828761958442332684358),(1196,9002970490152766119957),(1197,130304812490874),(1198,4026966052),(1199,74357129229057803783684231),(1200,103912238432364),(1201,55531511914578),(1203,16980336855),(1204,4161183782),(1205,81919790981188),(1206,130300517498972),(1207,3984965149814021595204),(1212,50583239294981),(1213,125357211164741),(1215,262470492295739762522475110406),(1216,936845489248256136),(1217,1148555905367113890),(1218,69825901371479),(1219,69825498636358),(1220,9076798003793396162710),(1221,10133700616),(1222,468429890140889129),(1223,55528894308390),(1224,114905475416096),(1225,69827377856604),(1227,9187541525778134745284),(1228,55531511914516),(1229,95668787273862),(1231,563005485268770869),(1232,126455112474729),(1233,604184865318429912086008791125),(1235,17114554581),(1239,477438192128532521),(1241,454892702778163205),(1242,1139538264443338916),(1243,1062977070777933987),(1244,382843355278901268),(1247,50583239688245),(1248,16711680126),(1250,5704687652),(1252,17047691390),(1256,9002839869819446468756),(1257,495453140528119846),(1258,563009333223923732),(1259,68726725247027),(1260,53332622827552),(1261,130300517253180),(1262,572024229395554366),(1264,6912925737),(1265,68725651431484),(1266,563000536661000252),(1267,46732801359908),(1268,1121523864994226360),(1270,11275468809),(1272,5839142982),(1273,114905944997896),(1276,56631627538473),(1277,7121298999747529801873),(1279,47834460635158),(1280,74357719601440902301991080),(1281,3557081110),(1282,47833453740054),(1283,8560320698775009263749),(1284,2751725590),(1285,29139205685253),(1286,869299194305118384),(1287,9076770979996205498463),(1288,1121523309331882071),(1289,2751725588),(1290,7674638263316085088398),(1291,999903581619470359),(1292,604181237950603217833564741682),(1293,9371909852130196578344),(1294,1148553160883421371),(1295,990912327162527892),(1296,10133848102),(1297,109410601730128),(1298,563017030140862524),(1299,9076811516241478590614),(1300,311992929939422362203222278210),(1302,139654687866976),(1303,6510329873),(1304,9002984003701568995476),(1305,1842008535035191302),(1306,4058752127208035762198),(1308,9003042556540749717573),(1309,1026926273861664788),(1310,314470321470415540720478142508),(1311,31435797966661147397955637),(1313,414377900465856583),(1317,262473513614020486333089488900),(1318,1126004373065261234),(1319,846777897163235461),(1321,56630687809558),(1323,1022420481855627428),(1324,1022418282630906004),(1325,127558852305022),(1326,1040457422433992870),(1327,5838807060),(1328,495453140528439334),(1329,8301827554674377588872),(1330,8117414159882596286597),(1333,8781650092566125265041),(1334,56630687997974),(1336,69827377872958),(1337,9298185902040080334868),(1339,2150190453584585897409895756611588),(1340,932341890627543180),(1341,218257487486980),(1342,7121289990348714803263),(1343,6493974569610265067601),(1351,58830852235349),(1354,14429888659),(1355,34088216174613),(1356,8523726907),(1357,127008023109777),(1358,106115355779234),(1360,9408947493957323702462),(1361,9076798001594171441302),(1362,53332421550148),(1363,507923),(1364,572010485097603104),(1365,57181383213061),(1367,116561185570900),(1368,108308875231240),(1369,1318928),(1371,468430992672604201),(1372,9335178535360133562461),(1373,9003002018649834406069),(1374,6912925715),(1375,1117015317564457080),(1376,307041169708493863709275947074),(1377,52232909922372),(1378,76473561164703735578198178),(1379,106114147401768),(1381,6494033124651959435400),(1384,1032316),(1385,14647097636781151133702),(1386,563003285440167968),(1387,16912310332),(1388,3910984495093021786156),(1389,74961370777932934717407352),(1390,4094124070),(1392,136352394887288),(1393,604183656060532902276514807956),(1394,66498890031626629103747220),(1395,68916889244808477129744544),(1396,8389484636),(1397,14227628085),(1398,68726054076475),(1400,4575269945379467436078),(1401,9408965508355497582782),(1402,604183655986736918782690312340),(1403,1117010915222388856),(1404,69827176046639),(1406,122609976475774),(1407,57181517258799),(1409,122408425186410819356295234),(1410,468412845562855429),(1412,486445941139406933),(1413,37480722203628425615786028),(1414,468430992873914404),(1415,131400163344478),(1416,495453140528414807),(1417,46731995906053),(1418,999917878961684551),(1419,7674638256168252850309),(1420,3910970979345934680080),(1421,119688342092277903713206338),(1423,468430992672809039),(1424,9076838537839242788999),(1425,468430990793490473),(1427,9003002018100078477460),(1429,16980426854),(1432,1135029716073300092),(1433,486445941273698372),(1434,468429892825489444),(1438,563003286044188704),(1439,70126147101303487600173225),(1440,122609976574144),(1441,9076798001593969721415),(1443,68726725247067),(1447,69827377872990),(1448,8117490733720645304465),(1450,7674638264415596716172),(1451,936844940499099788),(1452,238718270792957957),(1453,136903559970902),(1454,6493974569610130817159),(1455,436893149622231072),(1456,468427692862636064),(1457,15089670863666976956420),(1458,563007134804754509),(1463,98531291680774055686422596),(1464,468430992672677956),(1465,468430992605569092),(1466,3837386691975785865248),(1468,2150190453584585924434242635448324),(1469,2150170653798176453410861072367660),(1470,126456722808873),(1473,55531511914501),(1474,1044961021390258340),(1475,1067410293070250052),(1477,9297915671219568025640),(1478,74357424381469331744276614),(1479,572025877991931983),(1480,5838635016),(1481,16979918888),(1482,468425493705162760),(1483,8117553797861740028052),(1485,69822545518633),(1486,562979093835259945),(1488,9076770979996407218326),(1489,815243901531111464),(1491,37480722203628425615786021),(1492,10810269458237556883522),(1493,4058752127208035762239),(1494,563003285440184340),(1496,490925348289396781),(1499,7674768869354546274440),(1500,712771),(1501,5704802357),(1502,8191286718314249896071),(1503,98967322140813),(1504,8523595835),(1506,9187469459386929922181),(1507,56628405936150),(1508,923334691372802184),(1509,563017029335531597),(1510,10773348927599706152964),(1511,66527634972742),(1512,981897982156013608),(1514,51682885287958),(1515,1148517422661386385),(1516,123709890871443),(1517,6308945958),(1520,9408884439714182652111),(1521,71939646596776409689276550),(1522,6308978775),(1523,8187830325),(1527,8120721449),(1531,125355600846953),(1534,3837359668177857462295),(1536,563003285440069692),(1538,563017029805056045),(1539,563000534513369133),(1540,69825095983126),(1541,46732801130504),(1542,53332421533776),(1543,69825498636373),(1545,14757823148216879308818),(1546,999917878961578119),(1548,6308946005),(1550,1040455223477985427),(1551,631423777755100336306609701014),(1552,69826370846742),(1553,572025879535558743),(1555,139103053660352),(1556,55617265986644105547710549),(1557,2576128491667288936085707345477676),(1558,544991085618315332),(1562,252559716987521837668862312452),(1563,262463237744553761983627837444),(1564,1134986279256858705),(1566,247607956756593339174915981316),(1570,495453140527923222),(1571,69825901010991),(1572,454892702778335252),(1576,2576175536713549185944262510354485),(1580,9003056068991047327908),(1581,10773348932546904498180),(1582,5838979125),(1585,1112492474403037348),(1586,572025878663061566),(1588,140203236565158),(1589,9076870068535266394247),(1590,55531042127892),(1591,56629010014249),(1595,68723436593172),(1596,7674566190327542120583),(1597,468400752277233669),(1598,57177826205732),(1600,69827377856572),(1602,55529364168745),(1606,46733808074805),(1608,55531042127925),(1609,218257487486985),(1610,7181320242),(1611,2150190453584585937947240675246101),(1612,32038969451239472898433028),(1613,4021858607171692167176),(1614,1765480327390117934),(1615,7305658333200229924999),(1617,140203236565190),(1618,119688268305299409180672066),(1619,1031444175731146949),(1621,16980377696),(1622,2072672),(1623,148374577907780417635271600271236178001926),(1624,110016861721360227189096492),(1627,16912310364),(1628,89618654216292),(1629,1639370194458083389),(1630,136904231075936),(1631,69827377356839),(1632,2150173131189928839054456693186604),(1633,68726724984883),(1634,1148544911861424294),(1635,140202699489472),(1637,95669055668379),(1641,468421095188398085),(1642,11207589910),(1643,16644841592),(1644,16711942240),(1645,2039904),(1646,2535563671855448907461402672087084),(1647,4649056922774018555943),(1651,1044941228771451043),(1655,4575269945379467411493),(1656,4575269946479180365861),(1657,468427692258238472),(1658,990895282853142668),(1660,55531041890345),(1661,76473561146694288359989301),(1663,837764099563708551),(1664,10773348945741916471300),(1665,66527232188501),(1666,126456723087465),(1667,16979255381),(1668,1076487319165960318),(1669,9224371956933029675195),(1672,1035953269560516713),(1673,468418346275315733),(1675,8117526762517664243845),(1676,8191286718314249896081),(1680,125358352932996),(1683,38387158331941711203450884),(1685,139103724937380),(1686,454892702644117512),(1687,136349106503689),(1688,3910970979345800421392),(1689,57181114777617),(1690,14905541226988338266156),(1692,572014334193623110),(1693,1026879545892315177),(1694,9076811516241478590662),(1695,544994385696464934),(1700,982956430162043181591093911573),(1701,135802438254779),(1702,59380540940373),(1705,1139528366354800724),(1706,609133602644441471966393925640),(1708,116557896908809),(1709,486445941273698389),(1711,140203236565127),(1714,999917878962077875),(1715,609133602681357510002217107588),(1716,4361203391989789400602839052197981),(1717,963875881494577237),(1718,1139528366354800744),(1720,1139533859148005463),(1724,1108013067185733795),(1726,60480119693319),(1727,50583239294995),(1728,126457864577158),(1729,2150098843603642681608405090615300),(1730,1824004582758588422),(1732,1121514519011033236),(1737,9372080965826292457557),(1739,1144040757645729833),(1740,68725986926624),(1742,7637821338010592051336),(1744,1144032512986611838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c66d86ed0055 0x1cf46a48a5e8057 0x43417681d301a6 0x284401540d5855a) (w 0xc745d886b48057 0xab45ce80d482df 0x27240158cda81ab 0xbd4000402b8dae)) (q (w 0x44c08a87b0833b 0x1f044f68cf2839f 0x119429d8d0a841b 0x8d61988000845f) (w 0xe7c08689ff1041 0xadc1a48a4c84ff 0x144449442cd8662 0x61c1548bb685a7))) (q (q (w 0xcc447c800085e7 0x1c7c00042f58632 0xc56097842e8623 0x48a18bc8810001) (w 0x1e7a198c06d01d2 0x2c0c3ab43498226 0xe46189831f11de 0x279a20ec00511dd)) (q (w 0x3b432186410ada 0x49c6498120883f 0x10a6415881d1636 0x10be4d080d917ed) (w 0x11860608b1700f9 0x285405c80571b01 0x118205cc42b0116 0x5a2230c42b1b02)))) (q (q (q (w 0x112c04a89130266 0x118402b805f0182 0x83415481870172 0x17e1cb87df0856) (w 0x25641080671045 0x112451287691325 0x148c28e869509e6 0x1226373883088c3)) (q (w 0x2b1c415881d08c2 0x10ec2a4842c893f 0xdf42ac83c300d2 0x2b1c4158523093e) (w 0x1e2224fc6ed105e 0xda42168c6d09e6 0xf0c03484370876 0xdf45558559154a))) (q (q (w 0x12f65c98b8a8953 0x2d3c4c9860d1289 0x154421a86e71062 0x12a441385cb097a) (w 0x20ac40e82a9093e 0xe5c563805f041a 0x1f8224fc6ed105e 0x147449d8b4f04de)) (q (w 0x20ac40e80048953 0xc7a25fcac7097b 0x2544113826b12d2 0xf5c3ac84bf14e2) (w 0x2074415858d0952 0x11244c98947049a 0x17c1cb8ac708fa 0x12fe5c988308953))))) (q (q (q (q (w 0x189c5fe44a98952 0x308c241849b12a2 0x20ac40e88231436 0x15243c644db8d7e) (w 0x1c6c3cf44dd886e 0xd2409e44df9a2e 0x137c41b883d010e 0xf2403281870fbe)) (q (w 0x13b426d83af09ba 0x13a41f884890d2a 0x83424f88210952 0x2074563805f0b1a) (w 0x30a02fc3971056 0x1384571420d8896 0x10a1a4c00b0716 0xd2459343f181da))) (q (q (w 0xa5e0bd8297010e 0x21a4c05f1035 0x3f4000449f925a 0x12a6376881a81fb) (w 0xf7a26dc53b17a1 0x2f421efc3e30a72 0x136626c83e38a7e 0x154a15cc2b90001)) (q (w 0x26c3cf44e189da 0x94412c8a150112 0x4bc0988327067e 0x1f7c0a2814d065a) (w 0x3240b44089811a 0x14c14a81310292 0x1e7c04d8c79017e 0x2d5c04480fb01ea)))) (q (q (q (w 0x402044c08d0fbe 0x32628588db17b2 0x224a080c6770885 0x16342e58d270352) (w 0xe7c2de8d388353 0x96619c800084a3 0x20e0c1c10001 0xb6400041b7836e)) (q (w 0xb7616e800085b3 0x2170c2e10001 0xb7c00042db85b6 0xb5e16b800085bf) (w 0x207cc0f90001 0x3fc00040f781ee 0xce633a800081ff 0x219fc67b0001))) (q (q (w 0xbc400044438cf2 0x6ee0dd800085e3 0x215bc2b70001 0xcac00043298652) (w 0x6f60de80008657 0x20e1c1c30001 0xafc17e41c5838a 0xbe615f82f885fb)) (q (w 0x71a17dc2bf05f5 0xafc0e441c7857e 0x14ce52780008393 0x22adc9d10001) (w 0x2964000456d94ae 0x168e54a80008af7 0x22e6c6050001 0x16b400045d195ce)))))) (q (q (q (q (q (w 0x17565d180008b5b 0x22f0cbd70001 0x318c00045e99852 0x8ee11d80008c0b) (w 0x2304c9210001 0x124c000460b8e6e 0x197636e80008927 0x2202c4050001)) (q (w 0x2004000466f924e 0x19e659f80008ceb 0x215ec2bf0579 0x12d4000467b8f9e) (w 0x19f66b48000896b 0x2258c4b10001 0xafc5df416782ce 0x1a2e5cb80008cff))) (q (q (w 0x2039c0730001 0x9d400042998532 0x17c62f8800084eb 0x2346c8410001) (w 0x18cc00042bb8576 0x1a3e3a680008c67 0x2348c9050001 0x23b400045a58b4a)) (q (w 0x7b60f680008dbb 0x238acabb0001 0xafc0444001859a 0x32615f80c88113) (w 0x8601180211371 0x8e44d802b1129 0x23ba15fc1f105f9 0x9f634a86c704fa)))) (q (q (q (w 0x19143c780eb116d 0xfd45e5852908f2 0x10641e442cd879e 0x29ec09143cf8c4e) (w 0xbb45cd8c988a53 0xd0c2c5471f855a 0x1cde0748b588b17 0x6844b483430e3d)) (q (w 0x341c45241a5834a 0xadc333471f8046 0x15ec2c346678d4e 0x1a9e3428aa28af7) (w 0x22523a6c6f110a5 0x1b6c44f825108f6 0x11ee410888f10a6 0x190444a81a911bd))) (q (q (w 0x219c5ea849703b2 0x11ec4478521021a 0x2f54466849a8353 0x7643f18c4488f7) (w 0x6a43a688908eaf 0x1d660028a708353 0x241a083cd07020d 0x1f9c11c47838a8e)) (q (w 0x1a44f947858972 0xd141a188d70a12 0xc942e1848f1406 0x1394253886310b2) (w 0x7c42c6885d0f0a 0x34f41cb8a270206 0x219401588610d0e 0x20fc42c44a78f06))))) (q (q (q (q (w 0x139601588610b86 0x13fe28384ff0edd 0x5d42ae84350f7d 0x129c40d8075024a) (w 0x40c1cb84ff0d1a 0x14d45138d3d01b6 0x1a1c22f84b9018a 0xb72062c02b10c2)) (q (w 0x2b2a06dc6490cb2 0x4ee11887d70276 0x2462253c1a11935 0x17e227fc37d0ea2) (w 0x2c0c1d2450787f2 0x142615582dc874b 0x9be135826f12d1 0x1a544c987690d6d))) (q (q (w 0x22a40d385068abb 0x3242283c2210bda 0x1b6c42a468d86d2 0x18040e185848ea3) (w 0x7ae0f587068ed3 0x246c20c859712a1 0x13b45ed898707f6 0x31944c9834509ea)) (q (w 0x1e0e086852101a6 0x2c6c2a580f10305 0x4b20c1c0d30a46 0x4345ed89870d76) (w 0x1aee074812d8a42 0x1d5e08685bf0ead 0x16123c2c6551541 0x148448d478993b6)))) (q (q (q (w 0x1e3e07186fa8f1b 0x2f42314c1070c51 0x26845fb842f0202 0xa8632482a08f27) (w 0x25423e7c6f11035 0x20ac1cf87dd97ca 0x1fd42418c23103a 0x18a420c85210d2a)) (q (w 0x20944c387cf104a 0x2b1c40d46298f9e 0xb7a314c6290fc3 0xb7a0e0c2590382) (w 0x21c53c47e38386 0x112c04447e58bc2 0x13d425e40898a22 0x60c47744bd89da))) (q (q (w 0x33427a8183897a 0xc9441584ed0d2a 0x1f3c41286950d6e 0x20ac0c144bd8fc2) (w 0x60e18e8695019a 0x20a40448a9b17a1 0x1cd43e080e11076 0x1104214817d0b86)) (q (w 0x264c2ab85530bf2 0x1cec49187a10306 0x18a4411881d1056 0x1f3c4128695019a) (w 0x13820c1c31d0632 0x36640c144298a3a 0x1f8440d84bd0852 0x5220c1c7cf104a))))))) (q (q (q (q (q (q (w 0x1e5428181330cfe 0x18a441189a10f26 0xbf453e848e897b 0xaa425e83cb023a) (w 0x264c2f985f5104e 0x1a2427a843b07ea 0x5d43f0881b0d2a 0x1f3c41281770f82)) (q (w 0x2c0c23f893a897b 0x1e843d387470dfe 0x11fe35885f908fa 0xd0420884db02e1) (w 0x23bc20e81150136 0x13a4276854b09be 0x1f3c412881d1056 0xc640ba86291046))) (q (q (w 0x1a2417e8818883b 0x5dc3e082a902ea 0x1b1a26dc7cf104a 0x248c00284df84de) (w 0x107423e84db0a3a 0x1a5440e882b0112 0xc740bb87c102ea 0xc6425e87cf104a)) (q (w 0x10760c187e11036 0x10ca1f1c53b07c5 0x1e4c04f844700be 0xf8c3e7882517a2) (w 0x127202fc6291046 0x17c09982fd85fa 0xd0404482a907c6 0x152c5a788ef0c1a)))) (q (q (q (w 0x5dc3e0841d0d6e 0x1a243ef818302ea 0x206c34a86291046 0x60e3e788250fc2) (w 0xbf60be84e705f9 0xf8c17e81291009 0x18a441186890112 0x5f43ef8301153a)) (q (w 0x1f8418d8a2f0f82 0x6ca044c7cf104a 0x2c6c065872b0e32 0x13d407480890a46) (w 0x17b435b82c709d2 0x88418d8721055e 0x2074415881b0306 0x18a43e7882508da))) (q (q (w 0x1852044c7e10d2a 0x89c56e8aed0b26 0x2c0c1c887790f6a 0x20742ab83f31636) (w 0x24ec5388aa708fa 0x20ac126831311de 0x2d42065c6950d6e 0x1f0402f81298a22)) (q (w 0x29c430680cb02ee 0x264c35b824d0626 0x1a54314846d1056 0x8d4563817d1076) (w 0x2243e7882501fa 0x19643f1891280bf 0xeac05184b702e2 0x329c3cf83e3022a))))) (q (q (q (q (w 0x173433d8037080e 0x20ec02f84e9029a 0x3f411a817d0b46 0x18a4411845f0fbe) (w 0xde40d8089067e 0x12fa02fc6d11061 0x12a44174037806e 0x23dc19d4037806e)) (q (w 0x1b141c1863f0632 0xc0c126847e8113 0x289427989930fea 0x1224051c69511de) (w 0x20ac40d87cf104a 0x159c01b8821103a 0x3e40a640cb8fc2 0x28840b84183810e))) (q (q (w 0x81421181750c8a 0xd2c13c8add1246 0x93440e882b04be 0x13cc4c98695144a) (w 0x74401b8821158e 0x9e62b285ab1402 0x3640708a1f17a1 0x8141bb817508f2)) (q (w 0x1834538800507da 0x289418c824d04f2 0x1a5428e85231326 0x20c4279881b158e) (w 0x32c28c881d1056 0x9e601b88210d0e 0xf42a384c50471 0xdc2fe85811a56)))) (q (q (q (w 0x9e433885650056 0x9e63ef80cb0a32 0x62e076818b0df9 0x9e417ec7cf1049) (w 0xe0e51c847884f3 0x9e21c8c76b16dd 0x10ec1e142798b96 0x344c11243ab86ee)) (q (w 0xee43a383770876 0x11844c983a3049a 0x147429184f3144a 0x20c417e86950b7a) (w 0x20ac254882f1726 0x159c01b8821103a 0x9e613c88290196 0x98657c8261123d))) (q (q (w 0x1f8213cc2790fc1 0x32c08588250a42 0xdc41082791046 0x20a401b827e8197) (w 0x208c065882f0056 0x1041dc40cb84f2 0x208441580e10baa 0xddc5d44279806e)) (q (w 0x11e401481b308a6 0x9fe07686fd08ea 0xc1417781dd15b1 0xb343c041dd8212) (w 0x1b2438b81dd0816 0x2074415827f0626 0x1a5435b824d0ace 0x2b1c06584e91326)))))) (q (q (q (q (q (w 0xb3640d80371042 0xf8e4b4804b091d 0x1bb4417810b0599 0x20c45e884111036) (w 0x151c287850d0a02 0xb3606580371042 0x107603184031221 0x10b43228a970409)) (q (w 0x77449d836508e6 0x20ac38b831301ca 0x11f44c98947049a 0x11f413f80371042) (w 0x20ac4a38993049a 0x20842748567103a 0xb3441280370196 0x17e02f827f8fc2))) (q (q (w 0xf8c1b2cad30771 0x104440e882b1636 0x20c4282851517a2 0x32c274855104fe) (w 0xb3441280371042 0x25a2211c05f1066 0x1b0c21183ab0b2e 0x20bc21784e90aa2)) (q (w 0x17c41982cd104a 0x14545e880d91052 0x208c41880cb0a0a 0xdc410827f020e) (w 0x20ac2a683f08847 0x10ec20880371042 0x27c1a4843287e3 0x10d422087c10a7e)))) (q (q (q (w 0x208c217860d0846 0x141428a8bd1020e 0x20bc13f88310196 0xdc41082cd104a) (w 0x18f452185988847 0x20841f886c50c76 0x3b41dc43f1806e 0x2f44208882b0746)) (q (w 0x208427485050a2a 0x1141b24453806e 0xeac1e4859f1636 0x108c1f8855108a6) (w 0x2074415882f085e 0x1044166882509d2 0x14545e880d91052 0x208c41880cb0a0a))) (q (q (w 0xdc410827f020e 0x20c436f805f1066 0xea44d043f184fe 0x71416f8d650692) (w 0x168c26c86e10f3e 0x19c40838823098a 0x11f41f882790676 0x20841668825105e)) (q (w 0x13a402f8833006e 0x32c282851517a2 0x20c436f827f1062 0xfbc021405f84fe) (w 0x25ac16f40cb88f2 0x9fe07082de84f3 0x1dda166c73f0721 0x1afc3f0434988ce))))) (q (q (q (q (w 0x941618b628723 0x2464552847907ae 0x11f45fb85f50bee 0x13cc4178993128e) (w 0x207441588310952 0x208402f8827126a 0x11c37a43ef806e 0x1e441d587270796)) (q (w 0x9422a8b0b0362 0x24644b1824d008f 0xeae552896f08fa 0x2c2c39789010aed) (w 0x1af21f8c4f111e6 0x108e349863b170e 0xd521fec24d07f9 0x119c39d83f10f42))) (q (q (w 0x1ab427484f10846 0xce41fe8319154a 0xd541d5847886ab 0x18ec23343558d5a) (w 0xeae2bb85751616 0x18f432084670e15 0x13c41d582c308ee 0x1ab41fe8355147e)) (q (w 0x13745b74355954a 0x356c2b8876b0c76 0xeae2788b0b0e7e 0xe742fd8ad30f49) (w 0x10dc31d83c30ae2 0xe7627883ab08ce 0xf0e01b8c8d1041 0x11f423c804712c5)))) (q (q (q (w 0x119a023caa512de 0x11c27483ab0846 0x11e19c8aa50d5a 0xb3623384dd0599) (w 0x15c4584863b09e2 0x11a1d5caa51ab6 0x18ec16640478496 0x15d45868919166a)) (q (w 0xf0c19d83ab008e 0x20ac5fb8aa506aa 0x209c49a8491103a 0xfbc01b882100be) (w 0xfba023c3911066 0x20cc023882f0dbe 0x1ac423c40478722 0x11e02382fc859b))) (q (q (w 0x12a44178bf70129 0xde01b805f008e 0x2302023c8fd1155 0x19e4436405f951e) (w 0x2562e480370b6a 0xbf60cd819705bd 0xd56022804f0ab1 0xa5a1c8c34509bd)) (q (w 0xb4518429781f6 0xf0e27989d48757 0xfbe08281090de9 0x280c6058045081d) (w 0x3404393873107de 0xd141928d3487e3 0x227c68388ae885f 0x53620e814c88a7)))))))) (q (q (q (q (q (q (q (w 0xe36007838d1709 0x15e21f8c2ad07e1 0x1d444574473833e 0x87610e80368913) (w 0x1ef401b80730f45 0x16d42de85c90b86 0x127611a82d680e7 0xda254c2a5006d)) (q (w 0xae416e41bd837a 0x12fe3278106897b 0x1e8c3d585c500cd 0x136e2ed803689b3) (w 0x137e293862710f1 0x2812273c5dd006d 0x16a42d5839703a2 0xe5c12a4501821a))) (q (q (w 0x1e141a0883905de 0x1a0c30c810d0a02 0x3ce29f80f284ab 0x1c1214fc29f04b9) (w 0x1d82282c5f507ea 0xe6426f450d86ea 0xcf619e88c289bf 0x1ec2287c23505fd)) (q (w 0x1b9c3f345158de2 0x15d61b685599026 0xa4401b8873078d 0x16bc3cb83970036) (w 0x664191837506e6 0x164e28a87c906da 0x17b44c6824d1631 0x69c3f780510aee)))) (q (q (q (w 0x174c01b88c30f2e 0xdd43ce86870b26 0x1f242ba87a30f76 0x15de1b6852b0a2a) (w 0x120410a81031719 0x12da10ac45f01c2 0x8540a2816302b6 0xbcc0c38213017e)) (q (w 0x101c201845f06da 0x56e15383d90766 0x1c0a0c3c3bf09c1 0x49c1eb8105004a) (w 0x206210ac429024a 0xe8c10a854f0a9a 0x19410983c70796 0x1a143dc81810186))) (q (q (w 0xd8c3ce87b102b6 0x2ccc2fa8b0d072a 0x101c2b08b711a42 0x1e5c00d82a70726) (w 0x1f243d187bd06ea 0x1ec20adc0370a2a 0x6c153815b0946 0xe4c690879707b2)) (q (w 0x17cc01b836d0466 0xdd428a87c91666 0x1ef419e87a30f7a 0xdd42ba852b0aee) (w 0x1e8c28a87c906da 0x1bb43f3415b8f76 0x56c407821586da 0xaa40a8415b86da))))) (q (q (q (q (w 0x101c3cb801b0fce 0x7c41c98d2100fa 0x14543e4836d06ea 0x174c46f87b882a3) (w 0xf1c1cf8803198a 0x6640c080c300ca 0x54401b82a506da 0x1e5c00d84071a42)) (q (w 0xec428a87c906ea 0x56c248839307b2 0x1ef20a8c36d0fce 0x1e8c52d82338b72) (w 0xac119433d8b6a 0x3442119c1510f46 0xcf4119888511be 0xdb40ad81510b6a))) (q (q (w 0x248a0a8c5150f92 0x1941c883c50832 0xa94454831d0432 0x320426e87b100e6) (w 0xdc4c984f509da 0xd8c3ce85bd0b92 0x14543e4819906ea 0xc8c4da87b30d2a)) (q (w 0xdb44db85f306e6 0x339a039c5b502a2 0x170401b87e705ee 0x1cc407802b0f7a) (w 0x110a039c5b506da 0x160c0adc47901da 0x1eac27989930be6 0x14543e4837500e6)))) (q (q (q (w 0x5442da89b50f66 0xd4a039c3730646 0xdb403981510ace 0x8cc36b880e8467) (w 0x1ce1b68073102e 0x2794119c31904f1 0x13cc1198c00854b 0x66c27989bf0467)) (q (w 0x1eac2ba84f302b6 0x14543e4832306ea 0x1eea0adc36d02a2 0x164c2f986870f06) (w 0xc8c2e5879514b6 0x5441b6815b00e6 0x85444285150f92 0x11ac1298702867b))) (q (q (w 0x1ddc16f80e301d2 0x13d4276831907ae 0x1a5411b89931902 0x1b6c3d8425381c2) (w 0x17cc129881706a7 0x56c33b833d0f7a 0x14543e4807302a2 0xd8c1ba83230336)) (q (w 0x143a129c36d0f3a 0xc8c16e82df042a 0x5441b686770336 0x3014389419b82b6) (w 0x1ea41eb84ed0d2e 0x66c07180e90e06 0x22fc1cd83a30876 0x26dc2ec80370522)))))) (q (q (q (q (q (w 0x38419e87bd04a6 0x56c1ba83630f3a 0x85444285150f92 0x1cc1b681510ace) (w 0x176445f8036842b 0x17cc23f89b707e6 0xd4c18d87b91326 0xd8c3ce894b063a)) (q (w 0x5441b6815b0ace 0x14543e4837500e6 0x22fc2a78a1284a7 0x49c2a783ca867b) (w 0x1764153821900ca 0xc8c129833d006e 0xdb43cb801b0332 0x1f241ba807302a2))) (q (q (w 0x59c3f340738a2a 0x66a0b3c1990bb2 0xc8c039816701fa 0x8540a8836d02b6) (w 0x1eca039c36d0ab2 0xf042aa41518dce 0x5460a887b082b7 0x59e34285411acd)) (q (w 0x1a420cdc33f0c65 0x1aa4117421581fa 0x94e29f86e0845f 0x3ca191c6130e3d) (w 0xac3e340f38a6a 0xdb607d8770867b 0x1c52080c3d90201 0x1a141ef4393867e)))) (q (q (q (w 0x7b619f81ec872b 0x2632179c44b05e5 0x19c418543b18b8e 0x16e30e805a8617) (w 0x15ea1dfc5e31059 0x1cc33e43df8886 0x11fe2e18b088853 0x1d1a240c5e512a1)) (q (w 0x20f409e44dd8bc6 0x9861328260827b 0x1f92132c181106d 0x170c1bc44e1801a) (w 0x86075802086f3 0xda075c29b006d 0xa2c01b41b7836e 0xa6e15180368517))) (q (q (w 0xda151c5d9006d 0x174c01b450f8b9e 0xbde17b80368a57 0xda178c2f1006d) (w 0xa3c01b42a7854e 0xa361468036851f 0xda03cc079006d 0x6ec01b407780ee)) (q (w 0x84e10980368377 0xda0f2c1e5006d 0x7a401b41e783ce 0x6e60dc803683d3) (w 0xda0dfc1bf006d 0x84401b420b8416 0x83e10780368423 0xda0cec19d006d))))) (q (q (q (q (w 0x86401b4217842e 0x8660f8899a806f 0x71a0e5c1f10395 0x7c40e441c783e2) (w 0x1fe0f8807e8393 0x1f217fc1f105fd 0x7c417c407d83e2 0xbe62f2861683e3)) (q (w 0x156628c80a301e5 0x8d4091819f04fd 0x1ec412280750af2 0xa842578d650206) (w 0x1e740b387b90ab2 0xf841ed836f06c6 0x1ee20b3c7bd02a2 0xa86274827f9326))) (q (q (w 0x67c2acc62f0b11 0x1bc426245758af2 0x159c15181670f62 0x175c3d585b50b96) (w 0x12e4064848482cf 0x3202064c6770a5a 0x15d2242c31d094e 0x172c3de81670cee)) (q (w 0x59e03983730546 0x23e4122875d12d1 0x161c33b84430f56 0x17bc0cf824115fe) (w 0xd8c3ce81d90af2 0x59c03a807306e6 0x16a413d82188a5b 0xdbc1b986870b5e)))) (q (q (q (w 0x14b43de427b82ce 0x6f42c3427b84f6 0x1b6c3dc452d8886 0x15de2f989930aeb) (w 0xdcc03981510b02 0x164e0cf86fc8af7 0x1ec42c985770b09 0xdcc039852d09e6)) (q (w 0x384136457782a2 0x15ec2c9c4e9091a 0x19dc2c3819f06e2 0x15dc3d580730a5a) (w 0x15ee3d8816706e6 0x15ec2e7c5150f91 0xcc41f8427b84f6 0x32425b87ab0206))) (q (q (w 0x17243de852d0d0e 0xd8c3e480f30b7a 0xdc41b7807306e6 0x59c2b383e107b6) (w 0xf6e0b385768193 0x328c3dc85931325 0x17cc0cf85bd0f7a 0x1eac33b829d0b0e)) (q (w 0xf9c1b8836f07b6 0x14b40a880c907c2 0x17241b9807302ce 0x1bb43d840c984f6) (w 0x32413dc88502cf 0x71e12b81c68193 0x95e33589970b0e 0x71e2c381c70b01))))))) (q (q (q (q (q (q (w 0x2de214ec6110965 0xc6c160864708b6 0xa743ba84ed128e 0x19dc2c3429d8d2a) (w 0x130c24542c18546 0xdc419f846d042a 0x65c1edc49100e6 0xc644898a0c87cf)) (q (w 0x1bcc4a382f10952 0xd4c0a886ad0f72 0x1eec06488c3036e 0xdc4039831107ce) (w 0xb2a188c7c9032e 0x28621a9c92512b2 0x1ae435a84e90c7e 0xd4c0cf85890be6))) (q (q (w 0x9dc10c43538cee 0xf9e151852c84ef 0x266213fcca304fd 0x13cc48c8c010586) (w 0x9142ba44b386fa 0x1e741b188850b7e 0x175c12b45778f62 0x1cc67c87a30aee)) (q (w 0x15fc2c2425786e6 0x3242e581971972 0x1ef403981510ace 0x314420a87be8aef) (w 0x17cc3068993169e 0x35e42c28be3072e 0x15dc0cb81991972 0x1e8c06485cb01b2)))) (q (q (q (w 0xac343888519f2 0x1e741b182570f7a 0x6660a8837300e6 0x1ec427986f10f91) (w 0x16142f980ed13aa 0xa8c03980c9032e 0x1e8a0ccc1510332 0xdbc2d442578b86)) (q (w 0x1ee41b9861914b6 0x353416685ea8aef 0x32322bdc0ed06fa 0x3b40c5856f059a) (w 0x62c1be85708317 0x1e8c0a88257083e 0x15ec0a8418b8332 0x6643d1802b0f7a))) (q (q (w 0x18da0c5c18b110a 0xec469685ed0096 0x12e03a81a7131e 0x172c0fe8a770f79) (w 0x71c18e831b0586 0x12c3d1867706a6 0x1d45098a0901c6 0xdcc039879d06c6)) (q (w 0x1eac2e4806b08be 0x59c44281510316 0x1e741b184ac8333 0x10dc5af83c8859b) (w 0x211c1618187059a 0x5442e18127024a 0xd4e0d78167110a 0x10dc2aa85230ae9))))) (q (q (q (q (w 0x11ac0c38777083f 0x1e741b180e30586 0x2c6c2ba418782a2 0xd8c082857188d6) (w 0x13b4166457b8f3a 0x544090857b0aa6 0x6bc0c3841f0af7 0x1ac42b9418786a6)) (q (w 0xb2e16482cb0c86 0x2c9c32485711aa9 0x146416580e101c6 0xd8c2ab855509d2) (w 0x1eac22f80730f3a 0x170c6cc81870316 0xd4e0a88167110a 0x38c23582cd0249))) (q (q (w 0xb2c166c77701d2 0x61c3ce836309da 0x59c44285c31b32 0x61e1a9843702a2) (w 0xb32165c51d0ae9 0x15ea166c79d06c6 0xb2c1668127125e 0xd4c21b81870aa6)) (q (w 0x22140a885c31b32 0x65c064418782ce 0x6640c387a30582 0x62c3d5837300e6) (w 0x65c2ac8586830f 0x1cc3d186770192 0x6660c587ab06e6 0x8040fe84391a61)))) (q (q (q (w 0x69c2f680750403 0x22140a8879d0b92 0x6640c3817702ce 0x8dc14e42cb8f62) (w 0x1a5446b85050ac2 0x337c022831b0e82 0x123c501893304ce 0x6bc3ce8363023a)) (q (w 0x95c0a8826d035a 0xb2c2b38167110a 0x1163d88199030e 0x9bc3dc842f14e1) (w 0x1c0418d873d0db6 0x424082893314f6 0x6b40d7879d06c6 0x664022812304da))) (q (q (w 0x2d3a022c1510f62 0x16ac4a3860d0a96 0x54429586870aee 0x132c3bd425786e6) (w 0x1a6457680070d6e 0x1ef42b086cd03c2 0xd8c4ae81ad04ae 0x3a40c584910f3a)) (q (w 0x46450181d101c6 0x6641658187008a 0x16ba003c1510f62 0x14ac34388f107d6) (w 0x20ec09486cd0f7a 0x1c18c831d0636 0x38c08c8a0303a2 0xb2c02280e101d2)))))) (q (q (q (q (q (w 0x61c0ba81770036 0xdcc3ce83630f62 0x1e0a8818b0f56 0x173a00dc52b0aed) (w 0x19dc2c44007800e 0x1cf46a4826c808b 0x1b6c3dc8483064a 0x17b41b1879d0f62)) (q (w 0x1f2400387bb02a2 0x1aec13641878a2a 0x1ec436d87b9030e 0x1c3dd85150f92) (w 0x1e8c0d7812c830f 0x1ee41b980730582 0x1f2400387bb0db6 0x112096c19f0a2a))) (q (q (w 0x1e8c33b81c70c5e 0x61c0cf812d034e 0x1163d8837300e6 0x1f2200dc6830035) (w 0x1c3dd810b1206 0x1e13d80450f56 0x162416b88c305e1 0x1ee44c985f30622)) (q (w 0x1cc10a82350db6 0x10a4248868906e6 0xcfc28a87c902a2 0x1ec413d80070f56) (w 0x3842f983c2808b 0x8d40cb82fd0b12 0x230c17f84430192 0x1a24003837300e6)))) (q (q (q (w 0x54428a87c90922 0x1ec2096c04504f6 0x4b6003812d05e2 0x1c21485e90f45) (w 0x9ec28a87c9008a 0x322022c12d02a2 0x4b402284430926 0xdbc13f4045800e)) (q (w 0x16fc0cb85f30f7a 0x110c1f385870b02 0x16d4003837300e6 0x42c3e484f300ce) (w 0x54402287bb04f6 0x6e00d87b88193 0x13642db87bd181e 0x42c3e480c90f46))) (q (q (w 0x1eec13d846d00ce 0x170c13d40c9808a 0x6c46f85ce825b 0x6e02287bb0a56) (w 0x1b0c22b8b1f02c1 0x43437789f10936 0x2d942b08b11073e 0x6c3de856106c6)) (q (w 0x1143dd8151025a 0xbfc25883da8037 0x1a2400386d90db6 0x1eac02287bb04f6) (w 0x1f720b0c01b0192 0x308c4c387f50836 0x61e34a85210906 0x190c0c5cb650901))))) (q (q (q (q (w 0xbac293852504d6 0xd8c4848c2105de 0x1d5c0868151025a 0x1143dd81610f72) (w 0x62a0ccc01b04f6 0x125c1cc864108ae 0x5441b186c30936 0xd1402287bb021a)) (q (w 0x32041fe8ad88317 0x6be34a85f507ea 0x30ac21c81a300a1 0xd0c0c58b4f035e) (w 0x1ee43ab8199068a 0xd8c096801b02c2 0x1eec0a880070f3a 0x6e3d1827b008a))) (q (q (w 0xdbc2468ca30541 0x17cc2c3819706e2 0x1ef407087650b96 0x6c1f389e114be) (w 0x1eec06487ab067e 0x1cc1b98007008a 0x1b9c6b6401b82a2 0xbc415d40458922)) (q (w 0x1ce0c48a6280a3 0xcc461a412d854e 0xda0a8c04f073e 0x334a0b0c0eb0372) (w 0xfbc424418b8042 0x66619f82de832f 0x7020d7c2a70419 0x70632f864b01f2)))) (q (q (q (w 0xd3c0ae82590929 0x1c020abc0f902ae 0x18e20aecd851afe 0xac465420d8546) (w 0x27405b425791aa 0x3ac147823c816f 0x17fc1c4858484d7 0x2ee05d804884ff)) (q (w 0x1272146c28d16a9 0x1654501428f81fa 0xa76320810d13e2 0xc8a016c02d00f9) (w 0x7d624881f508b2 0x6ca150c4ed0b75 0xabc2f682c7004a 0xb2e39487390636))) (q (q (w 0x215a166c0c510b5 0x3ec06842fd8db6 0x14441c4848681a3 0x15940df8a068623) (w 0xe3c51843238a1e 0xd8e02b8ba086a7 0xd8a1b7c0310755 0x33fc13d436380a6)) (q (w 0x5b40b8812f0262 0xa4013826c86e3 0xdce39c8c9c804f 0x2dea1c4c07716b9) (w 0x1b1c48a8b4f127e 0xe6634a8561147a 0x22ca1d5c2fd1179 0x1a9c3fe43db8b7a))))))))) (q (q (q (q (q (q (q (q (w 0x2dc45d343eb8766 0x107e2b08d4d161a 0x872214c37f1879 0x79402a823d036e) (w 0x14ac0f387068873 0x121e0ec89d28907 0x1612249c6e910a5 0x1dfa24ac2a3037a)) (q (w 0x2dc421683550746 0x25ec42c85610b62 0x85a216c5bd10ba 0x3c00d44398872) (w 0x1e52007c019002a 0x1ea00ac1b90c02 0x87410b803103d2 0x14ac2b281bd07ce))) (q (q (w 0x181c0dc85828033 0x35ac429407b8ce2 0x34040cb8726893b 0x12c605c834e832f) (w 0x196c1a7862b15e5 0x150429684950ed2 0x3840a644958546 0x18c60084790632)) (q (w 0x13320a6c4f306ea 0x2c5467944cb8996 0x4fc03885190206 0x12400d44cd945e) (w 0x29e4007838d0896 0xa8c0de849500c6 0x53c23c438d854e 0x13cc07686fd0786)))) (q (q (q (w 0x168c559838c829f 0xa8c0a784cd0f8a 0x13cc2628395085a 0x16f424e86d110c6) (w 0x1a243f3885310b6 0xe3636888ba829f 0x3a0a7c14f10ad 0x85416b4395813e)) (q (w 0x53e36c814e842b 0x53a216c1d1042d 0x34c0cb414f8db6 0x65e4e288f9055a) (w 0x34c138c2710241 0xdd43318278892b 0x9e622185850b06 0x4c06444cd8be6))) (q (q (w 0x1e22064c017001a 0x133226cc9e506ea 0xc7452544cd8632 0x1456499826d18ee) (w 0x1b52064c0c90fe5 0x192c4c181b90c02 0xba41a08afd15e6 0x31a424181d1055a)) (q (w 0x1a0c06486bf0aca 0x1b8a292c14f0c32 0x149442c85c30966 0x1b4442144b390ae) (w 0x215c48188548a4b 0xf0a259c6d90966 0x1b6c259452d81da 0x6f422189a28967))))) (q (q (q (q (w 0xadc16c45598aca 0x156628785588ae3 0x1a0c241865b06a1 0x26241d4800e86a3) (w 0x20c3018157095e 0x3ac04781c104ba 0x182c1d082d1036e 0x1a24262854106a2)) (q (w 0x3240a786830966 0x1c320abc525011f 0x55c279849d0ab2 0x55e04784b3029e) (w 0x9521d0c5650a01 0x55c4508c190a32 0x1b6c0a7808f0a56 0x1dc08a8c9e811f))) (q (q (w 0x23a0a7c3af03d2 0x1b6c429408f8db2 0x2892047c08f02af 0x12ce18d849d8d32) (w 0x39c37d86ab0e79 0x199c11e45599776 0x13cc1c183c28ae7 0x3e453282de8707)) (q (w 0x110c12c87e28aeb 0x151615b854484b3 0x2c22bbcc7b12f1 0x7dc1f7811b0e4e) (w 0xbb4159837283ef 0x1724047457b85de 0x100620086c08aff 0x30022c0c6db10b5)))) (q (q (q (w 0x230a2c9c4f31962 0x21f423745958ace 0xab425980e7173a 0x13cc65b80d301de) (w 0xffc2ef446f8d5a 0x1e843d486ff0e5e 0x164c4f1863f0d32 0x1ab42798cb70d6e)) (q (w 0x1cac3a9831e87ff 0x32dc66f81fb036a 0xffc18186ad09e6 0x13cc2bb846f0b2a) (w 0xd1c0ae875e836b 0x1ae412581fb03ae 0x884279857701a6 0x3943ad415d843e))) (q (q (w 0x9340fd83c303ae 0x15dc069815d048e 0x172423781b509e6 0x23c35f849101cb) (w 0xeec3a8415d8dc6 0x1b6417e808f02ba 0xe5c0818c1e82bb 0x121c59182ef0c1a)) (q (w 0x21f20dac68503b2 0x34c4b484b301ce 0x7ee35684f3196e 0x25ec27f819f0465) (w 0x1acc2f985f110b2 0x192c32f86930d6e 0x160430c86db0106 0xeac279857703f6)))))) (q (q (q (q (q (w 0x1b8c04786bf036a 0x7ec1d541b582ba 0x15040da421f81de 0x8ce045829e836b) (w 0x9de6348d5f04ed 0xc0e368834d10c5 0x216a1a3c2771185 0x16745d643ff869a)) (q (w 0x46e2f781d90236 0x19c08d834707fd 0x46e04783030d0a 0xa2408d834d15f9) (w 0x13cc10f8cb70aee 0x57435f83030d5a 0x1d4417e808f036a 0xab45ce411b80ce))) (q (q (w 0x1adc12686b2836b 0x9360418580843f 0x7641a787510a82 0x87c31f869305d2) (w 0x57406486e309e6 0x23c033811b047e 0xefa064c6d905fa 0x32208dc9d71796)) (q (w 0x98c1b940c98afe 0x32dc07784b303f6 0x576279843f0d5a 0x18fc32282b30235) (w 0xdcc3ae849c8237 0x76457f811b05d2 0x13cc21f86ad196e 0x1afc0ae85810b2a)))) (q (q (q (w 0xbf4033808f0192 0x46e04785c90dc6 0x20c007864b0801 0x3643688b310d4a) (w 0x1afc2e5856504ee 0x1a0c0648283011e 0x230a131c11b0c32 0x98c36888c719f2)) (q (w 0xe34292808f00ce 0x3c21a86c084c7 0xbf628c85390aa2 0xbf42f985a10499) (w 0x172c06c82770be2 0x46c30c858d0506 0x1afc0ae875109e6 0x19c04780c904c6))) (q (q (w 0x23c35f815d1186 0x32613180670192 0xeaa08dc5290e79 0x23c2e486bf0192) (w 0x257a047c1570db2 0x262c35340c9822a 0x1a0abc397077a 0x1dc03c8145025e)) (q (w 0xa9c5e48511011a 0x6c0468388849b 0xda131c297001e 0x2c1213bc1bd0546) (w 0x49c6aa81f902ae 0x117c342846d024a 0x4c00d4157811e 0xeca006c017001a))))) (q (q (q (q (w 0x16ca009c42b110e 0x123c501834103a2 0x18941d484b70206 0x5e047845f0d0a) (w 0x1f14559808d035d 0xe5c02b8d33035f 0x32408a800f096e 0x23c4d3845f0d0a)) (q (w 0x6bc208800e83f3 0x13b403280711452 0x12442ab8d550aaa 0x1e40d742839b32) (w 0x1f141f5800f039e 0x73c1a7843085fb 0xbf404f8b17142a 0x11043e28ab3054e))) (q (q (w 0x302181c00d086a 0x187c04f84331446 0x1f1417e82a7088e 0xc0c141817502ee) (w 0x1a2443189a703f2 0x34c22f86850d7e 0x23c368885710ba 0x1b4443141f98db6)) (q (w 0x112c1c2828285fb 0x3c3018639086a 0x2874135845f0d7e 0x34047885d0d0a) (w 0x34c17e8017134e 0x8f404786db0a56 0xd4430c8685143a 0x280a141c00d03f2)))) (q (q (q (w 0xa0c1d542fd94f6 0x52c00742838d7e 0x704331808317c2 0x269c168801b0332) (w 0x1a1422f8b210b46 0x8f40db80fd001a 0x14ac041c351143a 0x1a1414181f90c32)) (q (w 0x34140a5c00d011e 0x269c27241c18db6 0x7040a586db002e 0x79c2b941f9811e) (w 0x3463485650b4a 0x18640fc80828507 0x1a140a585b50382 0x2a041c00d011e))) (q (q (w 0x1374454414b81f6 0x1b6404141c18442 0x1e9428386aa8107 0x41453d8aff16f2) (w 0x88633b835283f3 0x216c5e381f90bdd 0x1cdc0da885d01a6 0xac402541f9855a)) (q (w 0x20fc42c81a7012e 0x269c39b81f9002e 0x172403a885d055a 0x1b6c0698083011e) (w 0x7cc0ab40178dc6 0x15ca04bc08300ea 0x329c00785650532 0x5c4218842b013a))))))) (q (q (q (q (q (q (w 0xcfc22f8685096e 0x138414b4157801a 0x12c20fcc17b067e 0x6c0ab84b71642) (w 0x7e42d189a7039e 0x5d40bb87c50bc2 0x23c22f8685012e 0x124446185c901a6)) (q (w 0x5c36d800d0106 0x5e36c86db10ae 0x5a041cca710a1 0x316c15840178a82) (w 0x2c6c346872b08d6 0x8603480210a46 0x155421b83c11015 0x9b46778932812f))) (q (q (w 0x3061ca80c082af 0x3c56a896711c9 0x56a0fcc411086e 0xda427584771452) (w 0x5ec5e481f90086 0x124446e87db054e 0x8940768bbb002e 0x1a4038806d00ca)) (q (w 0x2f3c54783f08087 0x12bc49983970042 0x40c1128bbb0a32 0x3b4093806d11d6) (w 0x8440f80968043 0x49c03680690086 0x8600b80ed044a 0x27c22382a71301)))) (q (q (q (w 0x211c00780651ab2 0x2274560896707da 0x1252021c867112e 0x25e16780f10f1e) (w 0x225c6cc815b9636 0x8400b889f10ce 0x5ec5e480c083f3 0x4945058a7a8183)) (q (w 0x2c6c15380c100ca 0x10d4220843b0f96 0x227402189670aae 0x225c291851d03f2) (w 0x1314010889f10ce 0x10e00b85470d12 0x214c37382a11139 0x10c2aa8553086e))) (q (q (w 0x8444f889710ce 0x151c00b8689098a 0x304223800e8043 0x1b2a021c2a71792) (w 0x65a0fcc34504de 0x4741e5837f06fa 0xab42a784f31092 0x10a20cbc9c511f2)) (q (w 0x2eec07384791332 0x152c40f81968533 0x271400882470532 0x3b4010801711f2) (w 0x2f040fc8156832f 0x2d2150c54b09e6 0x225c44e8157066e 0x1dc02140b590a6))))) (q (q (q (q (w 0x2d644e80b512ce 0xf2453d8069081d 0x119c20d8733004e 0x21ec2dd87390e7a) (w 0x1a542768325169e 0x152c5e081f9016a 0x219c44b84e90a9e 0x1f2c1568017113e)) (q (w 0x145205ac17502ee 0x17d41e5806d023e 0xc941c8892307ea 0x227434a89930d56) (w 0x225c2a6851d0dce 0x2d423e885310ce 0x10a0fcc017113e 0x183426386390426))) (q (q (w 0x20645a785bb0be6 0x10d4373889d1326 0x2d423e81f90aa2 0x5dc42987cb0536) (w 0x65c44f889710ce 0x860108175002e 0x6e414f80630b09 0x1ec56240b58c02)) (q (w 0x309c33885fd00f7 0x364c14c4197801a 0x1e6443480111a56 0x279c123819f01da) (w 0x1d520fcc8f9055a 0x18f440f8bc10722 0x11e423b854b09e6 0x91c076802701e2)))) (q (q (q (w 0xc0e47c82ad13ce 0x170c06985bd07e1 0x8400b81f90606 0xc2c338807a83f3) (w 0x342b2889d0cae 0x1c070813880f7 0x1e0cf81bf04da 0x161c01d841d028d)) (q (w 0x191c22784a5000e 0x4c43a184c50322 0x8f448983010e1e 0x214c19380b502fa) (w 0x1ab434a83250722 0x227c44b868900f6 0x1a1c2b28483002e 0x170c00682ad112a))) (q (q (w 0x16d40fc886d0b7a 0x1fba003c5470042 0xdf44a7839d07fa 0x632010c4eb09e6) (w 0x33463783e306d2 0x55c150869d0686 0x13ac27980ef055a 0x840768b9b09e2)) (q (w 0x217437388d88043 0x13cc568802100f7 0x860038bef0922 0x2d643286e711c9) (w 0x6d40ae80e503f5 0x3bc00b8491016a 0xee40eb8adc816b 0x280a072c93302ae)))))) (q (q (q (q (q (w 0x11842ac8085009a 0x2164a383250146 0x2e6c23e80ed01c9 0x39c0778085016a) (w 0x21605a8b9b1262 0x21465b86e710b9 0x860038bef0042 0x2161638cf10591)) (q (w 0x194051c17b0085 0x39632f87ea816b 0x1daa073c9530fad 0x160a077c3a7017a) (w 0x1fa42c2415d8a1e 0x3ae07586010372 0x63606c81010ff5 0x33ea0acc53f02b1))) (q (q (w 0x6a0c8c5650b96 0x5dc47441bf80ee 0x216462481af03f3 0x215c15681591682) (w 0x59c376868106c6 0x2f14336818501c2 0x13a422f892906d6 0x13cc43141679292)) (q (w 0x59c376818590ae 0x61442941678dbe 0x7ee3ff86ed035f 0xb220b3c1670976) (w 0xa860ec82ad034a 0xab40ec81a513cd 0x59c00f81fa834b 0x22520b3c00d09d2)))) (q (q (q (w 0x248a0fdc8d109e6 0xc0e4998c77063a 0xf92185cd93113d 0x39a19bc39b0746) (w 0x20f40b640e782ee 0x5f4089812f0e36 0xc8c00d4347801a 0xd3622f86871642)) (q (w 0x220c46a854b02b5 0x25c3bb415b89ea 0x1e4132409793b2 0x340be8d17010e) (w 0x1c6c09e814484cb 0x340be80f5025e 0x244c55f838086a3 0x1dc09d82f30086))) (q (q (w 0x2bdc1a8801b0136 0x25c0bb87d704ca 0x3444188d502fa 0x13a40ad88b91136) (w 0x13cc27684f510c2 0x2c821a9c8b911c2 0xd0c6c143638d0e 0x1b240da82a10e6e)) (q (w 0x6d61568695188e 0x117c0c6853b06c5 0x112c04680ba8543 0x1f5a05dc00d02fa) (w 0x233a073c0bb01ce 0x235402082a1036a 0x56442841b59106 0x6d413d80f5068e))))) (q (q (q (q (w 0x20f436741b58296 0x1f5c0e88d17064e 0x233c04b8177131e 0x5f444188d500de) (w 0x3ec14981b5118a 0x1bc4674097801a 0x117c04b801b06c6 0x226c0ad81b5118a)) (q (w 0x218427a84ed09e6 0x86c03f409789d2 0xc9c19a81c9007e 0x3ec048838b02aa) (w 0x6a01fc00d02fa 0x25c55f803f01ce 0x226c1a9815b036a 0x21843ff88e109e6))) (q (q (w 0xfe0b384e91172 0x198c55f84070579 0x51432c865f0ca2 0x4bc09c80df068e) (w 0x5f401f80f50226 0x226c22f886109d2 0x22e43ff88e109e6 0x17b4100403f82ce)) (q (w 0x1941798d2e80ff 0x218401f8ae08123 0x10ac25b403f82ce 0x14bc099865302d6) (w 0xdfc234409788ca 0x2184378803e81bf 0x367201fc03f0dd6 0x5c457b808700f2)))) (q (q (q (w 0x39e14d817d013e 0x3ee57b83510035 0x140c007412f84ca 0x51609781398a22) (w 0x1d042a98d991605 0x556499831b063a 0x12bc03c81650275 0x244c0be8abf15b6)) (q (w 0x49a09dc00d0fae 0x26c097415b9a5e 0x39c00783810a06 0x4ba0b2c17d157e) (w 0x9c205dc5110176 0x140c09741679106 0x22c53c8389001e 0x1f5c05d81651226))) (q (q (w 0x5f4254816702ee 0x244093412f801a 0x311c44181548123 0x238c46a803f119e) (w 0x18d401b41558db6 0x50c0f780c30072 0x4540438079013a 0x12bc56d83810266)) (q (w 0x2afc0738013001e 0x33d2009c17d0952 0xa34251801b0812 0x112c109807700f2) (w 0x4c1ec82f3011a 0x4e0be84a906c2 0x180c251821104b9 0x29e409d82f30896)))))))) (q (q (q (q (q (q (w 0xd2c48980b90116 0x5540bb87d70026 0x5f4254812f098a 0x311c18e873d0632) (w 0x238c499831b119e 0x1ffc47088b90db6 0xca009c00d11aa 0x592019c00d1996)) (q (w 0x264406140e78176 0x2afc11c808700f2 0x12a42628091001a 0xfc45c815b02fa) (w 0x2a6c0a781450026 0xda048c01302b6 0x50c081803919aa 0x4cc4c4808700f2))) (q (q (w 0x12a455f800f0472 0x2a6c295868702fa 0x2c3c31c4039801a 0x14640b181490812) (w 0x23405f80790472 0x131401c844b05e6 0x1f5c54d814f028a 0xab4254809102ee)) (q (w 0x1a54499831902fa 0x238445c86db11c6 0x34009852b0ffe 0xc6c18e873c8027) (w 0x155c21d8b1a8073 0x21e16786fb0aa6 0x24644188d5007e 0x1fea05fc6db11c6)))) (q (q (q (w 0x244c41d808b14f2 0x1f5c05d80e7107a 0x38c44d80bf02ee 0x4c07080ed01d2) (w 0x340be84a91172 0xfc35b401390c2 0x2ee36d88e30d2a 0xb24489819f0465)) (q (w 0x5f415f82ad06c2 0x1acc2f9800d0552 0x1b6c4718695007e 0x5dc3eb80bb0632) (w 0x4c37388e11426 0x3ea05dc8611172 0x63415082970a06 0x24205fca9b0cee))) (q (q (w 0x1b6c47180e301d2 0x69c0a9409190c2 0x2f1c46780bf118a 0x218437388e111aa) (w 0x2440bb81190fae 0x2ec45c80e301d2 0x3b450940918026 0x4c414f823c8177)) (q (w 0xb403e8143005e 0x2342ff804916ae 0x3415482f30896 0x1a1c435800e805b) (w 0x244c04580b914f2 0x2afc25782bf06c2 0xc641b38103005a 0xaa43ff88e1108a))))) (q (q (q (q (w 0x2ec0ba81770fae 0x4c2628cf9118a 0x2184048889b1172 0x3411e4013801a) (w 0x1260068912805f 0xc9a046c00d05a1 0x341f04091801a 0x2ee0068ac48173)) (q (w 0xcb205fc00d0c15 0x3411c40c3801a 0x3ee006834e81cf 0xa5200fc00d003d) (w 0x3409e412f801a 0x4f600683708277 0x9aa068c00d01a1 0x3421c4143801a))) (q (q (w 0x21843788012801b 0x51635583728027 0x5260ea826103fd 0xd9205cc2530171) (w 0x3b442280390022 0x311c42e884f10a6 0x158a0aac695046e 0x8846c481cf02b2)) (q (w 0xb4c5a0415b8976 0x5540ad80d102b2 0x1bb442d86df10c6 0x215c37688650056) (w 0x216a0aac6eb0dda 0x58e015815b8dda 0x1f120b2c6ed10b1 0xdbc0ba81770086)))) (q (q (q (w 0x3a434f81cd010e 0x217406980e101c6 0x125401c404388be 0x3622043cc471266) (w 0x344103809f0da6 0x7e5a0833d003e 0xf7412680f504c5 0x1f14153801f07b2)) (q (w 0x10c043817502ee 0x267c42984bb0cda 0xfc17b885d10ca 0x7e00981630a8e) (w 0x27a4376899f10a5 0x59436f84e7003e 0x4c01f81550dee 0x87200fc01319b6))) (q (q (w 0x7a01fc217079a 0x69200fc0130dae 0x1bb4009404381a6 0x21940378858810f) (w 0x21c00f802b10b6 0x7c44f4406f8026 0x7c009806f0bae 0x10c429406f810e)) (q (w 0x219400f885d00de 0x4c015808710b6 0xba009c0130dae 0x19dc0ae401f816e) (w 0x148402340438aca 0x11e00988ab119e 0x11c037c6f11171 0x218436d88e310c2)))))) (q (q (q (q (q (w 0x297c295847a808f 0x3a469340878a42 0x2b842c68521010e 0x218400988ab1106) (w 0x434430806f008e 0x2d3a023c0131156 0x2e74210406f8902 0xd0c3c6849b0836)) (q (w 0x21e15688ef068a 0x250a05bc0490279 0x216a068c0470026 0x4f642b80f5930a) (w 0x21940aac5210b1d 0x58e376804682bb 0x11c068802b027a 0x48c05a87c4827b))) (q (q (w 0x43443289a7027e 0x1c405187c4816b 0x111c535416580ca 0x331c00783b50c3e) (w 0x1f14051824d00ee 0xac009817502ee 0x59409289a7008e 0x3840868865134e)) (q (w 0x58c42b80d1016a 0x4e09e80471292 0x4a05ac079037d 0x11d2009c0470dd6) (w 0x3b437586ed030a 0x11c0098d0708a2 0x28c3ec401381a2 0x6a09ec06500e2)))) (q (q (q (w 0x27845954163803a 0x1484086808682cf 0xac06881670d42 0x4c4f08013008e) (w 0x1bac459408781a2 0x11c015808702cf 0x21e068801313c2 0x11c01586d711a5)) (q (w 0x4c06889e1010e 0x15bc3bc83488027 0x1a5427a84ed0e32 0x34c15689471902) (w 0x274017404792ba 0x1aec067408782e2 0x89c0f18adc81a3 0x1d3c37c83210e66))) (q (q (w 0x34c42483ef020a 0x235c17e4185848e 0xc6c1c88039031b 0x26cc12381850d2a) (w 0x34c15680110592 0x34c0c6873c834b 0x1c720dac2cf031b 0x1474247812b14f6)) (q (w 0x1a745e08343061a 0x38c4ae802501a6 0x1172012c2ad058e 0x1c9c0c98647181a) (w 0x14646aa412b8366 0xf220d9ca2f0327 0x227a0dfc3a300d2 0x14c20e4c0130042))))) (q (q (w 0x154c2aa84fd086e 0x29ec3c587b71636 0xb3c42380ed1466 0x1d42e48a131412) (w 0x4c156873717de 0x104c02680ee83ab 0x2c9c1ba8291117e 0x3b444886730a26)) (w 0x1724509812501c2 0x21c46b8807517de 0x4d8026 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,137451907014708),(2,314468809833471633322033012780),(3,7933054781343073214504),(5,8449599695888791535749),(6,574460400068223070638363279400),(7,14631420108),(8,163847),(9,983093),(10,1040457422299570216),(11,17114521721),(12,69823915520289691937439784),(13,9798992004),(15,8191210154922366681233),(16,64987584768766307017072693),(17,116556286443604),(18,572010483017015349),(19,4630945797),(21,2040039),(22,69218567207305834082213929),(23,12483674284),(25,66498447197159077107204240),(26,139649050722388),(27,8560081975006121230376),(28,14610384314609596538926),(29,73753035317191154599231637),(31,70126183868681498664402984),(33,8707903660213207859240),(34,139096341938263),(35,172884213733463818794112847571680569499666),(36,12953575596),(37,20771337627079353574700221342639341572),(38,76472822691390259286319136),(40,76170222711448091618607144),(44,53198897996225465208152199),(45,8523427190833897922695),(46,4649056921673768730646),(47,125351507066965),(48,16980295766),(49,14228693133),(51,66527433515093),(53,29139809861637),(55,2576175535504660282335779562733614),(57,1013406682913538184),(59,79723788034088),(60,79723788017704),(61,1015915),(62,75325540171817),(63,2535563675180585094608255551930376),(64,1071984270166769830),(65,69219120722232883017269396),(66,37480611401553047779131412),(67,67102393589124028255355025),(68,626471413061252976013914914901),(70,12685000756),(71,17114497145),(72,12953559214),(74,64080189729531055592603700),(75,69521536662593875073040534),(76,7181320245),(81,119856499327016),(83,67102983767830900373586054),(86,97926828761958441661038596),(87,57179973926953),(88,722988418703555085364703068164),(90,80274080735272),(91,67102504206531477988475000),(92,972895730904744068),(93,9335151509363248971948),(94,1769950940997263366),(95,140199410892852),(96,981899079788404872),(97,1139531663681945745),(98,1040455223410860224),(100,9076798001593970188423),(101,32039928803547739469381652),(102,572024229395554336),(103,459414994304696340),(104,4685932415216370753576),(105,67),(106,4612163447820537733161),(107,119688342092277902438055995),(108,127008962699471),(109,1112490274037334068),(111,57180309553157),(114,1139540462862303411),(115,1040453574210543748),(117,8560320691076750221352),(120,3557031941),(121,122609976574048),(122,1035933475935101015),(123,117107988783156),(124,10000310324),(125,17114325164),(126,14295408692),(127,117107988668468),(128,1040457422635442381),(131,8322211925),(133,123703179010133),(135,1843307),(136,6308945927),(141,262463237744553761983762071556),(148,7859236316688711581841),(149,11145087458782325215402816682407229950603907186692),(150,1013389640147730472),(151,12483698833),(156,14832804046),(157,869298641998848141),(158,1135026961186619401),(159,6509740049),(161,12483698728),(162,311998672742902895866605322284),(164,4685941425711475925000),(165,1031445275377049733),(166,623989487468036862131703652437),(167,1040449721154461736),(168,1764745442952505436583216841670674),(169,309517048311104395588531273732),(170,572013784035155990),(171,4575269943729864425492),(172,1031446924644491461),(173,16711991398),(174,9371810737204266459158),(175,68725584339004),(176,8560320669634796781608),(177,9798991877),(178,119859652657161),(179,136904633532512),(183,563017027187785773),(193,8117414157132810461236),(194,2515281264970994761339748378263556),(195,38388006936220545789386818),(197,468421095188766725),(198,2150187975286471228988199102627844),(199,218259904036963),(200,9335151506615073153077),(201,609131486839312319119939076104),(202,216060880781411),(203,626467786025566780128434176040),(204,7859159749997756579892),(205,959370085729984564),(206,136901613223976),(210,314468810276297065635281960980),(212,963886877013647444),(215,1135030265628328029),(216,10773132750418941878276),(217,4990005140187646527237740166258696),(218,2150187975286471228988199102840836),(219,95118829191208),(220,125905692565544),(221,90718635196456),(222,125905154768936),(223,57181517512711),(224,309515236287600690278674423861),(225,125905692565556),(226,125905155432500),(227,604184865318429929678664278057),(228,76774722600313044916248629),(229,1026915284114505769),(230,1098998720098902164),(231,118210386124932),(234,314474250590063807447081230368),(237,609133602644441471966393999392),(238,3910989000341916581895),(242,96218475716648),(243,127005338427432),(244,127004801294376),(245,9076843046387410395271),(246,8117540287062052216884),(249,2751725575),(250,1139477233024032821),(251,257521753752053890361208266773),(252,6509723665),(253,9298194957618987671645),(257,29140346839060),(258,563003285440143392),(260,101716705206406),(261,101716033871912),(262,8781713154505847472168),(263,101715899654184),(266,6936804524215174332468),(267,8560118009300832780328),(268,95668719894569),(270,8560118009300698333224),(271,68727664771117),(272,8449581681490282053765),(274,53332018831392),(278,1806001728584532012),(279,120960977658043),(282,12953559092),(285,55615199933282456183676980),(290,38387305950939093246844969),(294,64382863780206538440220712),(295,468430992672440327),(296,69827109380183),(297,118761685901447),(298,1148545463832264791),(299,8053940326),(300,1031422182813761588),(301,138554371768461),(306,8117526765265436581928),(308,572014334193319983),(310,3557064724),(311,7449518127),(313,1121515618522628192),(314,1044961022799355956),(315,8449401510561984184360),(316,584377824689692690899568074804),(318,2576175536713659888931101622157374),(319,1044961021927202980),(321,631423777976501805285156225064),(324,3910988990995329368068),(325,106114751782952),(327,959372835851370548),(328,66525151658025),(332,227806658857729833640933883910),(334,56631493320757),(335,8707732500884695056524),(337,15638241320),(338,604168542421333481862440976436),(339,11879456808),(344,3557064723),(347,12550823988),(348,12013690932),(349,76170222711481077169332276),(352,8449626716385903411240),(357,973058653721331985961728704552),(358,1013428127954108518),(359,262151),(362,4686035995257410584622),(363,846777896022474804),(364,9002857885867223318580),(365,9002857885867223187508),(366,9002839868169239298100),(367,9002857882567748780084),(368,101166680678452),(376,106115287646248),(378,12953559125),(380,2555858464184223903071265800699922),(381,136352328261685),(383,136352328261673),(385,2535563670948496279326199267049492),(386,4094124054),(387,53881573187643),(388,58830852235300),(389,9372081013107238641757),(391,5838807047),(392,1031443076219510932),(393,4685950410921437724716),(394,932349587208978579),(395,9002857885867223064628),(401,1040457422299242536),(402,69827377405997),(404,12685107252),(405,139100906020916),(407,21104030004188964766231287831347085375),(408,3556950021),(409,139101174472756),(411,262474421489111940856354873365),(412,16980549684),(413,16980090932),(415,16443416628),(419,8191345278856858181779),(422,69823915691447922885541928),(426,544991085953605639),(429,222855202075917003446466691076),(430,73753182904656193364074549),(433,1040453574143393927),(436,32039670540121858879045636),(438,981903480318443653),(441,4649056922773817245740),(444,563016480653418504),(445,567510734566326359),(448,999919526551486606),(449,604183958513105492052617633812),(451,11953940565911115702276),(456,69827176079407),(457,990910679573217332),(460,172884213733463819398723349341585698930732),(464,9076870068535266418775),(466,551278538441917069414191843611657147613216),(467,12027736550504854511622),(472,55528894357545),(475,628949711360505988119847649435),(477,66526292647977),(479,4021840609816753848364),(481,563009333559468052),(487,572025879132758024),(491,15053020595190753755202),(493,1035951067718557792),(495,70126147029240944149037108),(499,1031448572635545640),(500,25389988159855548839403526),(503,213859440975876),(504,30831298131830041632636932),(506,68727664648261),(509,8523702366),(514,74659729681894428019818548),(517,1842018981268070406),(518,4686036001857030864941),(524,69827377619015),(527,2515276313514544994416929563770946),(529,626471412470813048267707555908),(530,13503588686185123004494),(531,1099005318041018564),(534,8560118009300697546791),(535,14905541237436584550453),(545,16443547700),(546,4686036002956072681524),(548,572025879132741702),(553,1144053407936053374),(556,139102516093015),(563,4686022491057880162372),(565,218257487446025),(569,11073806377),(574,69825498677327),(575,544994935318478933),(576,33551455035463848864268334),(577,1108012517094187048),(578,38388006927186405009727496),(580,14362329174),(583,4161183766),(585,139103322144852),(586,218256615145492),(588,67625804152854),(591,123709488275508),(592,2617507847),(595,4021858611570007154696),(596,12953460776),(598,32039854985043497655132164),(602,8560320691626237272116),(606,9002839860471584153652),(607,53332153114692),(613,53882311630898),(614,574473395282612384192801513524),(615,262472305979644112343537303579),(618,1044962115666501694),(619,38387305703209776183558160),(620,70126146885093315647807548),(621,9187586560124268249128),(622,32946918338680239438708780),(623,4949452701289053853514785641652303),(625,628941247698974383220416757902),(627,16712015912),(637,224855832674336),(640,9076870068535266394199),(642,4612235524109293625421),(643,13429792686745225437225),(644,9002839860471583375411),(646,108310284689493),(650,309517050045152387211523686404),(653,53332421566486),(661,15638257704),(662,563009333559468085),(665,846777894210412596),(667,8301967182757513920662),(674,74357940935341591244529716),(685,9002839868169843277876),(686,2576175536713807471893089710866498),(693,56631627194409),(694,1022420481855488052),(696,9002857887516893413428),(698,73752592410659409078820916),(700,6912548900),(701,4649056913427028819990),(702,1135033558257049705),(704,17114644582),(706,1062977070777794724),(709,2576128482901691196567571035996166),(718,74357129228999522687541286),(721,14429610036),(722,127008962355252),(723,1117016417009041600),(726,1026939476591665204),(742,990910129817288756),(744,68916889244808477129572404),(758,68723436593188),(759,544992182982221832),(760,71939794170730649237487668),(764,1639370194458083372),(770,1112492474402897972),(772,9408839381174766108724),(778,1648378493358686254),(784,981902380337037398),(787,69827377635407),(790,468430990793498671),(792,32039855016569795229794336),(814,1112492474402766900),(820,1819512526996881452),(823,1098981675520647220),(826,139102516609076),(837,8117553797861739757620),(839,9298118361792853803060),(847,73752887684684622807072900),(848,1135033558256771113),(853,68725651234869),(855,1134986279256858657),(870,2150190453584585937943940529537028),(873,68916446482411162749247630),(874,1099008066954502308),(878,455599717226260582550557196340),(890,1751936540138848260),(891,2039932),(893,1787965337157812228),(896,1823994134176776196),(899,9076843046387410395302),(900,123314344747334449559617602),(902,125357211459689),(903,134702926627003),(904,1026938368556703785),(908,37782953708079925550268453),(909,990909028627644563),(914,3318049),(918,2662693),(919,3350821),(923,29140413915141),(924,1769972931565568044),(926,1783483730447679532),(928,1819512527466643500),(929,1842030525603495980),(932,55530907574277),(933,4612172464368527114300),(934,15101231188),(938,4575269945379467411500),(939,572023680042459177),(940,2576175537922954643422806941384748),(946,1099008066954502340),(950,3252551),(951,119860593524928),(953,2150158273189152981948456065581074),(954,14942340130748496445506),(955,14610298737421724516418),(956,14647120165776485146642),(958,15052948535398095282194),(960,8275532635339926829490472726577196),(963,262472305979671137239970709570),(971,57181114761233),(973,3285359),(974,80273342496875),(993,936843840987472014),(1002,68726255476821),(1014,1139548160517644476),(1020,68726255427661),(1023,2072696),(1026,69823015378970),(1027,9150337241971252297848),(1028,468427693265362985),(1030,56628942954537),(1032,55528894308372),(1053,986405429000274068),(1055,8523427206229543993536),(1057,138552828133500),(1059,468427692728123400),(1061,8080642282669011550350),(1062,20771337580031890126993015319470374932),(1071,3837377684776531107872),(1076,1144039658134380649),(1077,1108005919353659542),(1080,1139533865389334624),(1082,1135032458745421929),(1092,247607957346947703477348139014),(1094,9076838533990616522902),(1100,68726725271643),(1108,68726724976693),(1119,57179973910569),(1121,1026874047126208553),(1131,262474118076930293647676858374),(1135,1044962115666583639),(1143,69827377741886),(1145,123314344747336099095494722),(1146,69825297276990),(1148,5704745013),(1149,468430990793293846),(1150,56631157776406),(1155,17114333280),(1158,309517050082199019189569077289),(1159,1843324),(1163,262472306053458114634320543810),(1164,468429892758446116),(1166,468429893160902701),(1167,554003234286264358),(1173,307042076550432525621565866021),(1175,468429890140667909),(1177,4026966036),(1179,53329065574417),(1181,69825498669118),(1182,574474001959604417141375287428),(1185,16711860310),(1187,69827377725500),(1190,13503588675189469765710),(1195,97926828761958442332684358),(1197,130304812490874),(1198,4026966052),(1200,103912238432364),(1201,55531511914578),(1203,16980336855),(1204,4161183782),(1206,130300517498972),(1213,125357211164741),(1215,262470492295739762522475110406),(1223,55528894308390),(1225,69827377856604),(1239,477438192128532521),(1241,454892702778163205),(1242,1139538264443338916),(1248,16711680126),(1250,5704687652),(1262,572024229395554366),(1264,6912925737),(1268,1121523864994226360),(1272,5839142982),(1276,56631627538473),(1277,7121298999747529801873),(1281,3557081110),(1283,8560320698775009263749),(1284,2751725590),(1287,9076770979996205498463),(1289,2751725588),(1291,999903581619470359),(1298,563017030140862524),(1302,139654687866976),(1303,6510329873),(1305,1842008535035191302),(1306,4058752127208035762198),(1309,1026926273861664788),(1321,56630687809558),(1326,1040457422433992870),(1327,5838807060),(1328,495453140528439334),(1334,56630687997974),(1336,69827377872958),(1337,9298185902040080334868),(1341,218257487486980),(1342,7121289990348714803263),(1343,6493974569610265067601),(1355,34088216174613),(1356,8523726907),(1357,127008023109777),(1362,53332421550148),(1363,507923),(1364,572010485097603104),(1367,116561185570900),(1368,108308875231240),(1369,1318928),(1371,468430992672604201),(1372,9335178535360133562461),(1374,6912925715),(1375,1117015317564457080),(1377,52232909922372),(1384,1032316),(1387,16912310332),(1388,3910984495093021786156),(1390,4094124070),(1392,136352394887288),(1394,66498890031626629103747220),(1396,8389484636),(1397,14227628085),(1398,68726054076475),(1400,4575269945379467436078),(1402,604183655986736918782690312340),(1403,1117010915222388856),(1404,69827176046639),(1407,57181517258799),(1409,122408425186410819356295234),(1417,46731995906053),(1419,7674638256168252850309),(1420,3910970979345934680080),(1421,119688342092277903713206338),(1423,468430992672809039),(1424,9076838537839242788999),(1425,468430990793490473),(1427,9003002018100078477460),(1429,16980426854),(1434,468429892825489444),(1438,563003286044188704),(1441,9076798001593969721415),(1443,68726725247067),(1447,69827377872990),(1453,136903559970902),(1456,468427692862636064),(1458,563007134804754509),(1465,468430992605569092),(1466,3837386691975785865248),(1468,2150190453584585924434242635448324),(1470,126456722808873),(1473,55531511914501),(1479,572025877991931983),(1480,5838635016),(1482,468425493705162760),(1485,69822545518633),(1493,4058752127208035762239),(1494,563003285440184340),(1500,712771),(1502,8191286718314249896071),(1504,8523595835),(1507,56628405936150),(1508,923334691372802184),(1509,563017029335531597),(1510,10773348927599706152964),(1523,8187830325),(1527,8120721449),(1539,563000534513369133),(1540,69825095983126),(1543,69825498636373),(1545,14757823148216879308818),(1546,999917878961578119),(1550,1040455223477985427),(1553,572025879535558743),(1555,139103053660352),(1558,544991085618315332),(1562,252559716987521837668862312452),(1563,262463237744553761983627837444),(1564,1134986279256858705),(1570,495453140527923222),(1580,9003056068991047327908),(1582,5838979125),(1588,140203236565158),(1589,9076870068535266394247),(1591,56629010014249),(1595,68723436593172),(1598,57177826205732),(1600,69827377856572),(1602,55529364168745),(1610,7181320242),(1611,2150190453584585937947240675246101),(1614,1765480327390117934),(1617,140203236565190),(1618,119688268305299409180672066),(1619,1031444175731146949),(1621,16980377696),(1622,2072672),(1623,148374577907780417635271600271236178001926),(1627,16912310364),(1629,1639370194458083389),(1630,136904231075936),(1631,69827377356839),(1632,2150173131189928839054456693186604),(1633,68726724984883),(1641,468421095188398085),(1643,16644841592),(1644,16711942240),(1646,2535563671855448907461402672087084),(1665,66527232188501),(1666,126456723087465),(1668,1076487319165960318),(1676,8191286718314249896081),(1683,38387158331941711203450884),(1685,139103724937380),(1686,454892702644117512),(1693,1026879545892315177),(1695,544994385696464934),(1701,135802438254779),(1705,1139528366354800724),(1711,140203236565127),(1720,1139533859148005463),(1726,60480119693319),(1739,1144040757645729833),(1740,68725986926624),(1744,1144032512986611838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12642a5816f0289 0x30d40a881110942 0xbb407480e304ce 0xab4067810d18ba) (w 0x44628f82f881df 0x6320a2c6e910a9 0x78e4998011063a 0x162a08dcc770235)) (q (w 0x280c175815303ae 0x1cdc08d80e30232 0x124c44e4153855a 0x5160a288ac83df) (w 0xf441ea84f915d1 0x8061b1801a83e3 0xf120a9cb9b02a5 0x81e1fa8179087a))) (q (q (w 0x1ea428342118e4a 0xc3c06a8a330d56 0x2cac46840d594be 0x22ec69588b08427) (w 0x49c0c281771366 0x4449982ad00e2 0x1f62093c26d033e 0x1c6c00d421b8dce)) (q (w 0x6040c28139003a 0x1b9c4568a9b029e 0x4418c81270436 0x616156893304da) (w 0x6ce0bb84410365 0x64a113c45f0d0e 0x1abc517845f0d0e 0x2a445d88ad1872)))) (q (q (q (w 0xd1a0c9c6e700e2 0x994007801b0a76 0x53c0c08139049a 0x86c37388ad1536) (w 0x84c0c280e10326 0x2b741a287548303 0xa9c10b81d112d2 0x91c0cf81270f8a)) (q (w 0x49e295893304da 0x1c442b822710a9 0x259c126800e830b 0x21544318a9b1566) (w 0x49c07081850f8a 0x1a24109818105f6 0x1c45241278026 0x223a0c0c0131166))) (q (q (w 0x6160098891000e 0x6944568d2b1145 0x22ea0c9c013000e 0x6040c98213995a) (w 0x27140cf818501da 0x49e093818511f2 0x49a0c9c6f10599 0x5c4524127921e)) (q (w 0x1b94472421b91a6 0x2b42113c145002e 0x15f2093c07b024e 0x65a119c0131656) (w 0x1c3406c85650906 0x1a1c2da80130dce 0x3a0cbc1270466 0x4e4017822f0202))))) (q (q (q (q (w 0x3642b280150906 0x4c0cb88750203 0x65e09382330d0e 0x65c117c0611159) (w 0x6463388190832f 0x228a11bc8bb1162 0x8dc00388ad0322 0x4c2e18197030a)) (q (w 0xd320c8c1270466 0x21d425c8535183a 0x65e00986e5115a 0xbc1c883010ea9) (w 0xc6423b80eb0c7a 0x23e44e280270356 0x2bac2e185b507e2 0x159424180ed0026))) (q (q (w 0x22b444e88750d0e 0x8cc0c881970dca 0x34aa0c8c1270026 0x65e3688869006a) (w 0x6ae47280171159 0x23c22980071179 0x4c0d5819708da 0x65e009821b044e)) (q (w 0x49c0cb807b0321 0x64648788ba824f 0x4c09381f501a2 0xe5c52e412795a2) (w 0xdd40fe829103a2 0x17f46958765033e 0x65e03a85c90ce2 0x89e08c830515e1)))) (q (q (q (w 0x21644088c851a5a 0x2e6c03a81d50dce 0x8ce00985c91a76 0x4641828243186d) (w 0x34b40eb82b101d2 0x69c40883b1190a 0x8cc02688b1131e 0x172469d807517de)) (q (w 0x49c0cb81270026 0x1b940308b2b0026 0x4c010889c809b 0xe9c02082188043) (w 0x29742d4876d0c3a 0xe5c209843b0eee 0x329c14888bf098e 0x4e40a581c706ea))) (q (q (w 0x3642b285cb0cee 0x234434388d917de 0x13445688bb0042 0x8600981270b92) (w 0x9b40ea82271909 0x34b41d881a711b2 0x84463812700ea 0x2b44487804d1176)) (q (w 0x43439b8d268043 0x1060098bef055a 0x102026c3311a4d 0x7d409381910a42) (w 0x8656880210026 0x109430a851d0eb1 0x10634a8d99019a 0x3a4071854f0255)))))) (q (q (q (q (q (w 0x1a54499895d128e 0x2532030c325055a 0x49e3bc8c1307a6 0x49c00180e303c5) (w 0xe4116818f0c8e 0x1eb402080610636 0xe4419282ad0596 0x2f424a40038d2a)) (q (w 0x10416787ad0f5e 0xe634a8391064a 0x41408c81a5008d 0x1092020c0130b86) (w 0x11241e48b030c4e 0x6343db811f009e 0xd0c217874303c6 0x104198848f1406))) (q (q (w 0xc2e180418072 0x60423683250722 0x4c34a88cb1166 0xd1c00d404781a6) (w 0xc8c28c8b2100c3 0xfec343845f09d2 0x229c42e8ae91182 0x1f4a001c46d0006)) (q (w 0xd1c0fc879d04ca 0x13a428c82c31642 0xfec184844f0d0e 0x229c42e8ae915ae) (w 0x4c2e186ad0132 0x11b400185c30082 0x1a540098391064a 0x13cc00882988007)))) (q (q (q (w 0xc0c280ed138a 0xe192804701a6 0x9f2020c6870201 0xd0c5e085f50992) (w 0x6d2080c8a90d56 0x24bc0f1412b81e2 0x10920c0c0130b86 0x189c4c983d70992)) (q (w 0x11241e483c70ad2 0x49c501804f0c8e 0x3a40718119031a 0x4ac0bc80710302) (w 0x8b439e87b70e46 0x170c08087430e72 0x11c23680411162 0xe440698325055a))) (q (q (w 0xc45088b50d2a 0x1c3c1ae404f8026 0x3cc241802f0bfe 0x39c2b280eb0682) (w 0x235c00e88b112d2 0x31dc00881e30302 0x13140c280ed05ea 0x228442b8687009e)) (q (w 0xc941c88003116a 0x14ac00986950d12 0x1c62001c021008e 0x99400d40478ee6) (w 0xe60a98038809f 0x1d42428bef1196 0xe2093c0130b92 0x172403a848517de))))) (q (q (q (q (w 0x113c0ed40398026 0x1a1c28c854b0a92 0x229c57483fb192a 0x4c2e482ad0072) (w 0x5641b180608073 0x19dc09c814b038e 0x117c06c85650b96 0x8401c812680c3)) (q (w 0x18445840398006 0x3b407188910096 0x284c035812510ae 0x22d445988a102a6) (w 0x1d42428bef0072 0x4c00185c90042 0x2be465f81fe8007 0x1bc442d40398d2a))) (q (q (w 0x62c31383a68097 0x3b41f8801101be 0xc94165876b0e9a 0x8400186950722) (w 0x604076874c8023 0xe442a380110202 0x4601080030d2a 0x113c0988363014d)) (q (w 0x5e423b802f0152 0x9c24180eb039e 0x159418c801d01e2 0x3b447c83f101b2) (w 0x1bc429a885310b2 0x170c165872302fe 0x151c34381930022 0x14ac34a8391064a)))) (q (q (q (w 0x8400180130096 0x12e37888548023 0xc025810f0021 0x2ac42c2401181a6) (w 0x5840dc860100ca 0x214c076811a80d7 0xab439b86f110ba 0x12c01c84850326)) (q (w 0x2fbc2e480030042 0xe00880750026 0x33043928069040d 0x1c0425081510a4e) (w 0x3024501804d085e 0xe4445a80e901c6 0x33c192810d18ba 0xc010869501a2))) (q (q (w 0x844660401181a6 0x43c1928695085e 0x54429380690942 0x3024501804d186a) (w 0x31741c880e901c6 0x151c34a80cf021a 0xc01080d30022 0x179461188b48023)) (q (w 0x4c5f780d50073 0x28cc3c581f0809b 0x2fbc18780d514be 0x151c00985c900ce) (w 0xc0108011009a 0x4e438d804e8007 0x22bc3ed814f1536 0x5c42a40118db6))))))) (q (q (q (q (q (q (w 0x1c40d9404d90ca 0xd640f38216809f 0x21a402780110122 0x117c01a817d0082) (w 0x12a429580170d0e 0x134244800708da 0x1bc445e40118026 0x5c0268011014f)) (q (w 0x1fa008c0130912 0x18402788c9034e 0x1a1c02681c908be 0x1724244801711ba) (w 0x29c009801100ea 0x840268489002e 0x4600980030436 0x18645080171179))) (q (q (w 0x29c46e888b01dd 0x3bc459407f90ca 0x2bd2054c8cb10ee 0x14f432686610aca) (w 0x95428080e10a86 0x14ac009808f019e 0x130c05486190d06 0xc01080130d12)) (q (w 0x1fc36c80110922 0x1fe00880030042 0x2f411582291939 0xc3c06a8a5f18ba) (w 0xc008801317de 0x35a001c02100fe 0x460698157092a 0xf5c58d84cb0aa5)))) (q (q (q (w 0x440718a330df6 0x9a40788b7510be 0xab42b0824f01a6 0xc1a008c0130b7a) (w 0x24bc553893b06b6 0xab40ab8085058e 0xd5c043402181a6 0x40c0e8806b042e)) (q (w 0xba43ec85970a32 0xc0454c8bc105d6 0x55c04281f9033e 0xab42de826904da) (w 0x5f425480130006 0x2ca035c2a30dce 0x155203fc0710882 0x40c58d813b14fe))) (q (q (w 0x2740be8125108e 0x14ec1c040858122 0x1f6404e8085027a 0x34c16786fb00fe) (w 0x216048817d0952 0x49404f853f142d 0x20ec3ec813d001e 0x9fc024808500fe)) (q (w 0x67c11f82410492 0x34c2de895d1112 0x159c00386e702fa 0x4c15682cf0546) (w 0x132c2c886c480ff 0x2c6c19b85530d36 0x20ec09e8847015a 0x1bec3b3807f0632))))) (q (q (q (q (w 0xab42de82cf1466 0x1b9c0be846d01a6 0x3842b38013000e 0xc5203fc0e301d2) (w 0x20ec00d800f0226 0xdc1ac807700f2 0x28a01bc17d042e 0xc6441d8361041e)) (q (w 0x74401b819f12ba 0x9342478a030682 0x38403f86af0232 0x12a400182a300d6) (w 0x4c00386e702fa 0x6b448e895c806f 0x464247834316f2 0x93c01080e901c6))) (q (q (w 0x16f413485610022 0x460698013055a 0x863738037118d 0x2b740cf81430859) (w 0x55c163826d0602 0x188c1064037855a 0x1f1421a82a70186 0x20c1ba87970796)) (q (w 0x59401b80e1091a 0x19cc28982a30bfa 0x218c17d885912ce 0x11b422f80110042) (w 0x16f41348689000e 0x8bc0098003055a 0x46487807b0426 0x6ac010c6e70099)))) (q (q (q (w 0x92008c0130022 0xab464b40258636 0x191c22d8398806f 0x1b3428a856116ca) (w 0x1a545f380370662 0xab42de8269064a 0xefc4c9406b8026 0x26cc1e5843b0a9e)) (q (w 0x1ac53d811d004e 0x9a439e8037092a 0x2f9c19282ad0b7a 0x9600980250d2a) (w 0x38c519852d0ef9 0x166c2a582e70242 0xfec04c8a711afa 0xf542f285e715d2))) (q (q (w 0x2f9c2de80250bc6 0x132a012c0130d2a 0x22644c98b4f0b22 0xe6c21e8775077e) (w 0x9c4d983c70796 0x125453d811d02f2 0x1d0439e806b0e4a 0xab42de826918ee)) (q (w 0x4c34a8be7064a 0xfe430784ce80d7 0x22a43558a99100a 0x1ac07680370636) (w 0x2f9c01288b5006f 0x16f41568269064a 0x702035c6950026 0x22a435584ed008e)))))) (q (q (q (q (q (w 0xa023c2af0bda 0x1ae378801100d6 0x9a41928025006d 0x213c00985bd055a) (w 0x44001806b10ba 0xc0c2fc8b46804b 0x2dcc1e5843b0a9e 0x9c03689b30f52)) (q (w 0x16f45bc874301e2 0x9b412382ad18ee 0x12da013c0131266 0x18040ac802f1a96) (w 0xa8c33b85830582 0xd041cb88c90abe 0x25a42cf8a610b36 0x9c12f81df04de))) (q (q (w 0x117c02e8103020a 0x237444585bd000e 0x67c2448017055a 0x24cc18c826d048e) (w 0x5c02680a70026 0x1aca003c0130912 0x1e9419b85f909da 0x247c2cf8a611b32)) (q (w 0x77c137811914f6 0x4c2de8b790d9a 0x9e15680e301d2 0x10dc5b981bf195d) (w 0x22a435583f9008e 0x16f4013831b0bda 0xab407180ed0026 0xf5c20b8956804f)))) (q (q (q (w 0xcdc51985990ece 0x1a5c27a81ad049e 0x5bc603895d0c76 0x4c2de8027063a) (w 0x1bc445e82ad01da 0x5c44588dd000e 0x44012804d0912 0x2372003c0130006)) (q (w 0x22ea008c8a7002e 0x94400940259ae2 0xde6a98862804f 0x18b422b8b1f05f1) (w 0xa744f888fd146a 0xe7c2de810d18ba 0x2ee40138013157a 0x912003c003000e))) (q (q (w 0x9e00981d91a7e 0x11e0d0820318f9 0x4c2de8bef004d 0x860108012804f) (w 0x31bc2f78aff06e5 0x4402380750026 0x16f401081ab18ee 0x1c0018013004e)) (q (w 0x11e60986468043 0x211c14383870f2d 0x46457f87450ec6 0x2f1c4d785ef07de) (w 0x1d40098bef0b7a 0x1bc445e80e901da 0x44244804d002e 0xb1202ec013004e))))) (q (q (q (q (w 0x31f41218ad11986 0x9c02e81a1094e 0x4c00185bd0042 0x1c4f0800700ea) (w 0x51445040038006 0x4e29f8d18800f 0x2c0ac80c90035 0x7ba005c45f194e)) (q (w 0x21c4003810b08b2 0x86047889e800f 0x30b2013c04b1141 0x1882025c4190c4e) (w 0x20ec09480c1088e 0x20ec094800e80bb 0xc19d87ec80d7 0x1e6001854480db))) (q (q (w 0xc8c14184631279 0x328c34184430546 0x10203dc0031abe 0x6a03fc57d0b92) (w 0x87402a868f097a 0xa8c25484b5042e 0xc17881bd0886 0xd0c58c408590c6)) (q (w 0x1964155804f05d2 0x236411a80fd0332 0x5240ec845f10c6 0x17bc2bc8241033e) (w 0x21e0c8800300ea 0x1f640be80fd00d5 0xc22f804f046a 0x234434380d90322)))) (q (q (q (w 0x22b4431807f010e 0x642027c0850356 0x172c36d88e511be 0x218c24880510d42) (w 0x1b2027c003009e 0x17f415189b50cb6 0x1b6001804f037a 0x80203fc2ff0ce9)) (q (w 0x21622f838f02b2 0x1b9c001868900fd 0x284c0fb8a0880ff 0x21e00185c917de) (w 0x13e027807f00d9 0x21414881131685 0x1a1c22f837502b2 0xc0ce84da80db))) (q (q (w 0x13c37688e080ff 0x3fc110408590c6 0x266343888c8123 0x13e042804f0ffd) (w 0x5c400d80a1005d 0x194c02481c50002 0xaac25b82590332 0xba428c83970206)) (q (w 0x117c4778b2305de 0x5f411a80fd009e 0x600181d90b46 0x56400d84ab1779) (w 0x52c0058ae50106 0xd1416a84e90b9a 0x168c22f804f0682 0x2e00180fd1076)))))))) (q (q (q (q (q (q (q (w 0x216001823500d5 0x27600181c5140d 0xbbc17581d30cd1 0x2a6178828e814f) (w 0x2b602786ad0de5 0x3dc16e40b38d7e 0x79400d80bd8572 0x12a425a8217007e)) (q (w 0x110c15180b305e2 0xfe2c68003037a 0x216a059c0a910a9 0xfc0de80410152) (w 0xc0de80b30006 0x2a400b80ac807f 0x7e2020c003037a 0xc3cb813f07d2))) (q (q (w 0xfc0208488815b 0x10600180a8807f 0x4340698155030d 0xc644fd80188153) (w 0x12464082f10952 0x10c00a85f310ae 0xe405482511166 0x66001804f037a)) (q (w 0x23f45d5862d0221 0x216c1cf8abd14a6 0x34c432807b1a0a 0x64086851b0922) (w 0xbb407085088167 0x85c03281d11722 0x110c15184a9043a 0xc178810d037a)))) (q (q (q (w 0x2ce01f80b30187 0x1ec1ed837b1165 0x124400c80b3117a 0x3f40cc4019807e) (w 0x151c24f8026807f 0x24203dc0030032 0x16c01740918006 0xadc01f405b8286)) (q (w 0xc640cd801b00b6 0x13542f983411902 0x216c0218323002a 0xa8c0de804f04a2) (w 0x1b6443240158006 0x6403d80c3002a 0x6600180bc802b 0x12d410e8807042d))) (q (q (w 0xbc400c82a30952 0x21840018443037a 0x18641d04015802a 0xfe2e588bd0d06) (w 0x8d40be800b0001 0xfcc26e40018006 0x1e6c0ca80468087 0x29c447786150f5a)) (q (w 0x86c023c695079e 0xb9c17281d903a6 0x284c09280c703ee 0xc03a85c901a6) (w 0x34fc12084d680b7 0x7642bc85ef0292 0x10ca03dc0750b92 0x29c4306801b00ae))))) (q (q (q (q (w 0x13c2d1800b0a7e 0x2c5c06088a50006 0x21441d809f088e 0x1f4407e82350552) (w 0x5d40bb807b10b6 0x159c236804f00b6 0x442b400b8006 0x62e488a11166)) (q (w 0xfd4058872d070d 0x1ec05588bf0052 0x17240ec85790bde 0x15e001869500ea) (w 0x402b849f1149 0x11b4027805b0016 0x4a000c0030ace 0xba408180850682))) (q (q (w 0x5dc155857b0fb6 0x1840cc824115fe 0x7642bc85ef006a 0x5c37880fd046a) (w 0x44244804d0436 0x5d403a85c90002 0x159c236804f00b6 0x1b42c340018006)) (q (w 0x11c244800b806a 0x74c17382e518d2 0x49406381f703a2 0x11b422185671426) (w 0x1d42e4804f01a6 0x42e585650b1a 0x4e434540118006 0x36441f806d01fa)))) (q (q (q (w 0x7ac00d406d8006 0x51c03c8135005e 0x3f411a81390106 0x172c04e85a50886) (w 0xc34380d90aca 0x1b60ba806d0107 0x14c02a84e30101 0x17430d809f00fa)) (q (w 0x3f411a82a9010a 0x1b442a87cd0092 0x2742d2854702ee 0x1afc0ba85650b96) (w 0x31442b40538006 0x5d402980270106 0x122400b800a804f 0x15942e58011004e))) (q (q (w 0xc23684430002 0x2e02b805a8003 0x74c17382e5008d 0x284c09280c703ee) (w 0xc03a85c901a6 0x600080148023 0x9e2a380390151 0xe642d86f11165)) (q (w 0x11e3c383f51729 0x172c26a834505aa 0x1a54069846d10ba 0x22fa029c003009e) (w 0x87c26e83f307ea 0x16e2e486951326 0x16c02386f11169 0xf3c013803900a6)))))) (q (q (q (q (q (w 0x11b42b385c900ea 0x30243ab869501a6 0x400a804f021a 0x14e2c088d2809f) (w 0xd443282350331 0x342428086590d06 0x11b42218311039a 0x14c00185cb0aca)) (q (w 0x278424885470986 0x540278a5f01c2 0x1bc443240538002 0xe401f86d900bb) (w 0x400a805313c2 0x34c0fb4001809e 0xe600185c103b2 0x111c00987c30091))) (q (q (w 0x5dc3eb8085013e 0x3f408180391426 0xc24f88b902fa 0x2c5c57b80b68073) (w 0x2afc04f84470f86 0x1f5c1548129010a 0x3f40be8039027e 0xc11a849f1172)) (q (w 0x233c0be80828073 0x542b388610072 0xe600088ab0002 0x1f402a83ad0101) (w 0xaa422380c0807f 0x434430813f0fae 0x172c30d809d007e 0x544f088cf0aca)))) (q (q (q (w 0xc4422181cd001e 0xe424885470986 0x5600180fd0002 0x400a8cd71171) (w 0x111428e805a8003 0xc2e48075079e 0x12d402a801a802b 0xa8c254821d042e)) (q (w 0xc22181bd0032 0x168c05c81388033 0x244001845f0726 0x36a01cc0010976) (w 0x6f40ce807f01fa 0x250a01fc0030002 0x59a01cc0010072 0x57442d404f93c2))) (q (q (w 0xac0ce80190dae 0xc0008039021a 0x14c4f0815a80a7 0x14e01c80010056) (w 0x67400c8273007d 0xac02780030002 0x601c80530002 0xc2218ab904f1)) (q (w 0xe626689928033 0x289201fc00309b2 0x196c00c40398072 0x6f42fe89b50676) (w 0x85200cc0030546 0x87402a8003046a 0xa8c17884a9042e 0x42027c003037a))))) (q (q (q (q (w 0x13c2b3808703b2 0x46000808f113e 0x1d402b83cf0901 0x23bc5a78345012a) (w 0x13b411a80110a96 0x227c2b3889d09ea 0x4429804f011e 0x442986e70006)) (q (w 0x155c28e80428023 0x52021c0cd0aa6 0x23c44f88970ace 0x2a4008804f0002) (w 0x225c42986e7113a 0x46000808f113e 0xd842b682750091 0xbc4254823502fa))) (q (q (w 0xc15181bd10c6 0x4427980198032 0x1a5401c404f81a6 0xa8c02780190006) (w 0xc0698011037a 0x23cc2388b608033 0x23642e484fb1426 0x1a1c435403989e6)) (q (w 0x94c03d800f03f6 0x6c262802d022a 0xe40bb86af0306 0x210c11a817d0b46) (w 0x13a40008547035e 0x48201cc00309e6 0x13e58980cd095a 0xd04140805902d1)))) (q (q (q (w 0x152c04486c90c1a 0x1f14559812f009e 0x6c05d89370142 0x168c0e180e1039e) (w 0xbfc16c82db062e 0x1a8c373885d10aa 0xcec35e80e50d26 0x13ac27880390bfa)) (q (w 0x44607844309d2 0xe6001801901a6 0x32dc2b3801510c5 0x32c2058708802b) (w 0x154c2ab81f30a46 0x1e400f404f9552 0x3c024853b0266 0x159434380d90b4a))) (q (q (w 0x1abc016807b11a2 0x8d40be804f02ee 0x4465b84431086 0x400c8039002a) (w 0x2a5a00ac00301a6 0xfdc5e584790c8a 0x10c49d89dd09ba 0x289410f89930626)) (q (w 0x159c65b80150d2a 0xc01c80d30022 0x6c0648c26802b 0x19740e2866501ca) (w 0x32c07082d705b6 0x154c2ab85190a46 0xc2d1885d0886 0x65c03d885a803f))))))) (q (q (q (q (q (q (w 0xbfc19d801f02ee 0x34c0088c0f10aa 0x542fe80390032 0x5600a86e70006) (w 0x6600086e70615 0xb5c2b680e10705 0xc22181bd05e2 0x1e04269821e803f)) (q (w 0x1054065840b07ae 0x2cf42ab81f3040a 0x18bc62c82de8073 0x110c2f983c301c2) (w 0x1cbc3c040438006 0x9045e6839b06ee 0x17bc55b82a50052 0x86c331855f0af2))) (q (q (w 0x172402187650b12 0x159c248814d00ea 0x5f400c85470886 0x237411a88e5003e) (w 0xa60018001011e 0x16d41ba804304f1 0xa44578067097e 0x23c4728019046a)) (q (w 0x3a014c0030002 0x4c016809b1096 0x8d42d18da10036 0x22ba009c00302fa) (w 0x71402480130776 0x5dc3ed80290386 0x159c472801f0072 0x23c46e8019046a)))) (q (q (q (w 0x219437380030002 0x23c0698011002a 0x14cc00d40118002 0x15400182350cde) (w 0xbc42548217043a 0xc22181bd0546 0x5655486308027 0xc64001896d04f1)) (q (w 0x7e00988608033 0x226c27987ff11c1 0x32ec35b40298002 0x366400a40398d66) (w 0x1e9c01c404388fa 0x30540c1807c8073 0x157426380c10a2e 0x159c2a884350876))) (q (q (w 0xc23e85470002 0x1b5401e80e6809f 0xf600184430eca 0xf446785c11011) (w 0x444d86b30be6 0x2c0c01c403d8d2a 0xb455f804f007a 0x10c0bb87d70552)) (q (w 0x5f460788ab098a 0x23542a385670d2a 0x218411a8029003e 0xc000889b11c2) (w 0x34c008886115c2 0x4600888610dce 0x7e00183290ae1 0x6c07c803107bd))))) (q (q (q (q (w 0x7c0a1800d043a 0xc0de84430b46 0xa637b8010803f 0x101403f801f0981) (w 0x1f12016c1bd033a 0x175c0164031854e 0xc00085470022 0x11cc34a8018805b)) (q (w 0x151c0d786950d6e 0x270400088530d5a 0xa4015885b005a 0x4600885d70dda) (w 0xb72014c10716b5 0xc170402d8006 0xf600182da8073 0xb5a021c00305bd))) (q (q (w 0xc07e404f8006 0x156001831e80a7 0xce202bc0030361 0xc19f40598006) (w 0x1b6001844280b7 0xcaa03ec003056d 0xc199407f8006 0x20e001833a8103)) (q (w 0x156a042c0030119 0xc2d140878006 0x23600185d08113 0x8d2048c0030b59) (w 0xc461409d8006 0x2a600186048143 0x1822055c0030475 0xc05f40b18006)))) (q (q (q (w 0x2de0018ad88167 0xc4a05cc003093d 0xc22240bb8006 0x2fe00185f0817b) (w 0xaea060c00305a9 0xc2d240c58006 0x32e0018674818f 0x7b2067c0030db9)) (q (w 0xc07c40d18006 0x35e00181dc81ab 0x6f206dc0030339 0xc17840e38006) (w 0x256001809481cb 0x6da074c0030375 0xc02840eb8006 0x36001800c80a3))) (q (q (w 0x15d2076c00307cd 0xc0fb40ef8006 0xe001827681e3 0x31c05f861d005d) (w 0x67c02140f78002 0x6c06e83b681f3 0x21403e80ef028e 0x297438383af005e)) (q (w 0x172c063856500da 0x256c02140dd8d0e 0x3fe0088caa81fb 0x191415980f11099) (w 0x302078c2e905de 0xa14078834319ba 0xf3c03d85ef0292 0x76403dc5bf00ea)))))) (q (q (q (q (q (w 0x3fc45d88570026 0x22f445a80d30ace 0x40088891011e 0x1af4201800e81e3) (w 0x3dc03f86a300f2 0x17f406c86870eca 0x1b408388bb1142 0x159400080111122)) (q (w 0x2b7412380b680ff 0x86464081fd04be 0x31ac2d585f303a2 0x172c2b28001017e) (w 0x3bc07340b78d0e 0x14640be807d09d2 0x2d3c01783450182 0x2dc306861d14e2))) (q (q (w 0x1314063806d013a 0x4c2e480750d12 0x22f403f88b510ae 0x22cc0088001011e) (w 0x30a03fc01101e2 0x228403388570b92 0x44000889100fe 0x1fc66c88b880ff)) (q (w 0xec07e407f8022 0x1b432a86590b06 0x11ac669403b8002 0x1d0439e839b0e02) (w 0x35400d40bf99ba 0x30e52e80dd075e 0x218a06ac0010e99 0x640af40dd8de2)))) (q (q (q (w 0x179413e401989de 0x25fc09140e794e2 0xc400140ef879e 0xb9c077806500e2) (w 0x1a5400c81d103c2 0x38c151803f09ee 0x17fc3b7400390ba 0x157c01785830a6e)) (q (w 0x2fc3238131047e 0x424171816d012e 0x38c0368103020a 0xd0429a858d0546) (w 0xc6009885d02fe 0xad4652846b01dd 0x23ec176860f0746 0xc2ce8031188a))) (q (q (w 0xec009885d1a0a 0xfc27b86950032 0x37406a80e30546 0xd0c29a858d0dca) (w 0x4406980e7068a 0x13dc34a80190922 0x35407182a3007e 0xe03f86e501ba)) (q (w 0x214019806300e5 0x82c10480ed0bfe 0x31c36a848303d2 0x5fc42d80c30aca) (w 0x1b4009801f0112 0x1b9415180e30002 0xec01f84e90006 0x35415180e30d2a))))) (q (q (q (q (w 0x1b94000808f01ba 0x4c026400380fe 0x1bac66b84910006 0x243c03f400380fe) (w 0x16342b3800a8027 0x76469f807a8017 0x124406985670016 0x1fa005c0130006)) (q (w 0x143448b401981aa 0x1e43b783ed084e 0x183430e8b4f005e 0x1d42e483cf016e) (w 0x159406380d90d0e 0x34c036885b10ba 0x6437884910022 0xc009807f0016))) (q (q (w 0xc378804c8007 0x1bac66b849100fe 0x1bac2d3400380fe 0x1fc00186f10002) (w 0x13bc48b806e8003 0x27401e400389ee 0x113c50788f48017 0x4e010889a8023)) (q (w 0x28a00cc0611171 0x26c03b816b0266 0x1d0200fc17b022a 0x232018cd99074a) (w 0x20c05685131566 0xb3c000870d10a6 0x58a019c85308be 0x1ddc28c86fb003e)))) (q (q (q (w 0x224553893b11de 0x17dc4b0808c8077 0xd14060803109d2 0x1f14559803b0686) (w 0x1c341678d99015a 0x334429845f10ba 0x216401988630d2a 0x232018c8610002)) (q (w 0xce00080830a26 0x251c2fa80d70075 0x27742a5821f1326 0x1d2a01dc69511de) (w 0xdd418c804b065e 0x13d42768b27011a 0xec1a280c109d2 0x1f14386803310c6))) (q (q (w 0xc40ba817700a6 0x2154050805b08be 0x2164429885d10c2 0xc642b800101a6) (w 0x9f2019c0b50145 0x109201dc7d50ff2 0x16404187b50846 0x13cc0d78775083e)) (q (w 0x8942a98b6109d2 0x216442b885d08da 0x35c37d403f8002 0x1fe410f80bb1636) (w 0x1365c18695128e 0x87c02680bb154d 0x28ea026c695128e 0x47c034846706d2))))))))) (q (q (q (q (q (q (w 0x20c06f83cb0846 0x6bc278854f00b2 0x217442c846d09d2 0x166000897b10ae) (w 0x246423e80bd1255 0xfc02c855108fe 0x25ec552870d10ba 0xfe000885910ae)) (q (w 0x148c278854b0029 0x1bd41aa82ec802b 0x191422a872707de 0x24644b1824b00ae) (w 0xfc00a8b8308fe 0x218442b80a10e1a 0xc4069885910ba 0x189c05740158002))) (q (q (w 0x1241b040318832 0xa2c01fc09d02fa 0x3ac01e807d005e 0x3940298041013a) (w 0x2abc00a804980b6 0x7e43e54057802a 0x1b240708519003e 0xe41a0804f0036)) (q (w 0x22401f836101d6 0x12a4072809d02fa 0x5402b86950092 0x16c029800a803f) (w 0x7c02488908017 0xd7c046401f802a 0x27422f80cb0a26 0x28400f40578002)))) (q (q (q (w 0x3e42bc40598002 0xd8c06488b30cb2 0x15440688b280c3 0x1bd4081874f0132) (w 0x18400d801d0512 0x3cc05d80d7154e 0x4e434a8947043e 0x23445d84e90a22)) (q (w 0x14c04e80570112 0x16c45a886f02fa 0x54448800108be 0x23ba00ec01f00b2) (w 0x2894026821f0176 0x7e069869509e6 0x4540088bad14e5 0x13c054801b01c2))) (q (q (w 0xd8407580390682 0x5f404484a9007e 0x11b426280e5013a 0x5400e86e70002) (w 0x12a453e803a8023 0x21bc458809d02fa 0x5400e80e5116a 0x1b9c00080111176)) (q (w 0x40504011802a 0x33742b58002809b 0x39c1a183450062 0x22ec3fc85c509de) (w 0x4458886f116a 0x1d4c57680548063 0x13445618a7b0ad2 0x2ec477827d0512))))) (q (q (q (q (w 0x251c5c186b3043e 0x22ec01887f90d2a 0x134458886f116a 0x4400a86e70002) (w 0x2840244011803a 0x400a80111142 0x7c3738842803b 0x229c451801d111e)) (q (w 0x400a80111142 0x3c049829e8023 0x2bdc129886b0c5e 0xe400d80a9001a) (w 0x224262823101d6 0x39404e8049007e 0x22ac45c80a10952 0x3600080150022))) (q (q (w 0x33a008c00110b1 0x218c429897b0b72 0x27a4015801110b6 0x400684e701b6) (w 0x3436f885710aa 0x54376800c802b 0x1bb442b80010142 0x124401b400d801a)) (q (w 0x344308027020e 0xac07a800c802b 0x11644314015802a 0x21c0e5401b90c2) (w 0x1b9c02888e0803b 0x1d5c468401f8922 0x554467403191c2 0xc6086803108b2)))) (q (q (q (w 0x231c24b87491a4d 0x4069810d0a42 0xc6018858d0dce 0x7a01bc0c511c1) (w 0x7e00680150062 0x32018c6650d3d 0xc200fc01f004e 0x104029800b01d2)) (q (w 0x130c00080e500b6 0x41c04a80448017 0x226c24888430102 0x7c0068015020e) (w 0x54376800d004e 0x9436f88b8802b 0x7e00a88bb001a 0x124012c01510ad))) (q (q (w 0x1600280a6804f 0xde40238775043e 0x9c2e28075079e 0x21bc006810d1812) (w 0x7c34a846d116a 0x400a88b91162 0x22c200fc0250dda 0x3400f88911a06)) (q (w 0x22ca012c001002a 0x9445c802b14da 0x5400f8891021a 0x1bc442c400d801a) (w 0x3200ac001001a 0x243c006401f8de2 0x39c1a18398804b 0x1414069800d0a8e)))))) (q (q (q (q (q (w 0x9e2b0840d0d2a 0x3437880b910a5 0x9c00180c0807f 0xdf43ea83450096) (w 0x34c00685470076 0xfc000801500be 0x215400a85c3004a 0x51a001c00d0de2)) (q (w 0x214017800f026e 0x22c31c861d0c36 0x14ac0968bc904b6 0x40c482a7089a) (w 0x7e00f8860801f 0xe00686eb0006 0x194038800f0f89 0x13541a280c1008e))) (q (q (w 0x94426f885b0a56 0x21742a380530a16 0x3408584911aa6 0x434604869500b6) (w 0x342d3801b001f 0x39406980030922 0x9600080e50e1a 0x7bc00380370035)) (q (w 0x1e08584910a8e 0x1bc4427800f0005 0x34378870d001a 0x94003874d0002) (w 0x335c001800d0216 0x1bc400d4007801a 0xc006810b03de 0xde43ba8004801f)))) (q (q (q (w 0x142c029807509be 0x34c02d800d10ba 0x542e2810d1812 0x1600686f10006) (w 0x2cd43c38641171d 0x88c0d1821f081a 0x340858547000a 0x43460480d30d2a)) (q (w 0x6a400180150b8a 0x1244006810b001e 0xe00f80070006 0x16000801d0059) (w 0xe00686eb0005 0x219400980350081 0x1b9c0d540078006 0x39443480670156))) (q (q (w 0x400188651192 0x1e00188e3000e 0x1c45e800300b9 0x1b6c43040078006) (w 0x4fc01987c4801b 0x130c0868091039a 0x12242a3805b00a6 0xc0008007002e)) (q (w 0x151c00380170016 0xc0098007001a 0x3e48380068017 0x2c00786db000d) (w 0x11b4047800c8017 0x2704003c0070016 0x1bb4003400b8006 0x2e02680078016))))) (q (q (q (q (w 0x27c33286d30915 0x1ac0948043088e 0x5dc029809d0fb6 0xac261812502ea) (w 0x284248810d1b2e 0xd402d886500ea 0x1c0018001117a 0x16c0188004801f)) (q (w 0x5ca002c0070002 0x2cc01e80a50282 0x45c2a180fb0162 0x24068836d0072) (w 0x16c02981cd000a 0x130c17f80010122 0x5c34486db000e 0x1b6c5be8006800b))) (q (q (w 0x14005800d0056 0x2465e88b88013 0x16001800f000a 0x400389e10141) (w 0xc01080230013 0x3624880a08017 0x16002800b1121 0x1436c800300ba)) (q (w 0x22f400488d2800b 0x28400c40098006 0x2e00380010006 0x2192007c46d0009) (w 0x12fc00540138006 0x23c45c88c506fa 0x400780050026 0x1a005c0130db2)))) (q (q (w 0xc5168001001a 0x1b5c005400d8016 0x1c388800d801a 0x1a007c001000a) (w 0x4e007801113f2 0x34228890d0051 0x1a2412b801101a6 0x1c007800b0026)) (q (w 0x19c471400b800a 0x242e380a10056 0x1400188c9117a 0x2c36d8001000e) (w 0xb0de2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  intro h12 h15 h27 h28 h32 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4003,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1934 101),(R u120 Z2792 120)⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4094,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1180,Z2158,(R u121 Z3028 121)⟩,⟨(R Z509 u76 76),Z1447,(R u78 Z2359 78),Z3325⟩,⟨(R u79 Z811 79),(R u36 Z1728 36),Z2588,Z3701⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),(R u101 Z1986 101),(R u120 Z2841 120)⟩,⟨⟨(R u79 Z343 79),Z4124,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1224 120),Z2201,(R u121 Z3137 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u32 32),Z2388,Z3449⟩,⟨Z894,(R u36 Z1774 36),Z2630,Z3810⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u21 Z1077 21),(R u36 Z2029 36),(R u57 Z2926 57)⟩,⟨⟨Z404,Z4142,Z404,Z404⟩,Z1293,(R (R Z2271 u76 76) u100 100),Z3227⟩,⟨(R u78 Z707 78),Z1553,(R u79 Z2427 79),Z3524⟩,⟨Z926,(R u36 Z1831 36),(R u36 Z2657 36),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨Z459,Z4165,Z459,Z459⟩,Z1340,(R u101 Z2316 101),(R u128 Z3302 128)⟩,⟨(R u79 Z764 79),Z1653,(R u57 Z2490 57),Z3613⟩,⟨(R u27 Z956 27),(R u101 Z1894 101),Z2700,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u101 Z1939 101),Z2798⟩,⟨⟨Z286,Z4100,Z286,Z286⟩,(R (R Z1208 u32 32) u56 56),Z2166,Z3052⟩,⟨(R u27 (R u12 Z520 12) 27),(R u21 Z1458 21),Z2367,Z3373⟩,⟨(R u78 Z818 78),Z1755,Z2592,Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1052 21),(R u101 Z1996 101),Z2858⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,(R u120 Z1228 120),Z2205,(R u121 Z3150 121)⟩,⟨Z618,(R u78 Z1532 78),(R Z2404 u15 15),Z3489⟩,⟨Z899,Z1808,Z2641,Z3817⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1082 21),(R u120 Z2051 120),(R u121 Z2930 121)⟩,⟨⟨(R u1 Z411 1),Z4147,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z721 78),(R u79 Z1582 79),Z2437,Z3547⟩,⟨Z931,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u36 Z2667 36),Z3905⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4082,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u21 Z1141 21),(R u121 Z2109 121),(R u121 Z2973 121)⟩,⟨(R u12 Z473 12),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2329,(R u128 Z3306 128)⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1677 1) 37),Z2547,Z3642⟩,⟨Z972,(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1031,Z1958,Z2824⟩,⟨⟨(R u78 Z291 78),Z4115,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1216,Z2170,Z3102⟩,⟨(R u27 Z532 27),(R u85 Z1478 85),(R u78 Z2373 78),Z3385⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1760 u100 100),Z2606,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R Z376 u136 136),Z4133,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u57 Z1245 57),Z2219,Z3178⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1538 78),Z2413,Z3498⟩,⟨Z904,(R Z1813 u100 100),Z2645,Z3822⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4066 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R u57 Z2067 57),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1325,(R u37 Z2287 37),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u79 Z752 79),(R u79 Z1599 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3599⟩,⟨Z936,(R u37 Z1876 37),(R u120 Z2678 120),Z3911⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4086,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R Z1154 u151 151),Z2135,(R u121 Z2977 121)⟩,⟨(R Z484 u14 14),Z1431,Z2340,(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2562 u58 58) u178 178),Z3651⟩,⟨Z989,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u37 Z1969 37),(R u120 Z2837 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4119,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1220,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R u12 Z566 12),Z1500,Z2382,Z3417⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1770 36),(R (R Z2615 u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),Z2020,(R u120 Z2908 120)⟩,⟨⟨Z400,Z4138,Z400,Z400⟩,(R u121 Z1271 121),Z2250,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z656 79),(R u78 Z1543 78),Z2420,Z3517⟩,⟨Z922,(R u36 Z1821 36),(R u36 Z2650 36),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4071 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1336,(R u101 Z2304 101),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u79 Z759 79),(R u128 Z1645 128),Z2472,Z3604⟩,⟨(R u27 Z945 27),(R u101 Z1889 101),(R u120 Z2686 120),Z3916⟩⟩,⟨⟨⟨Z179,Z4090,Z179,Z179⟩,(R u85 Z1167 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨(R u78 Z502 78),(R (R Z1441 u76 76) u91 91),(R Z2351 u14 14),Z3319⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1724 36),Z2571,Z3666⟩,⟨Z1001,(R u37 Z1913 37),(R Z2776 u56 56),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4004,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,(R u101 Z1936 101),(R u120 Z2795 120)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4097,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1182,Z2160,(R u121 Z3036 121)⟩,⟨Z512,(R u21 Z1449 21),(R u78 Z2362 78),Z3327⟩,⟨(R u79 Z812 79),Z1729,Z2589,Z3703⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1048 21),(R u101 Z1987 101),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z344 79),Z4125,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1225,Z2202,(R u121 Z3138 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1526 u14 14) u32 32),Z2390,Z3470⟩,⟨Z896,(R u36 Z1775 36),Z2636,Z3811⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u120 Z2045 120),(R u57 Z2927 57)⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,Z1305,(R (R Z2274 u76 76) u100 100),Z3231⟩,⟨(R u78 Z718 78),(R u27 Z1566 27),(R u79 Z2428 79),Z3525⟩,⟨Z927,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u36 Z2661 36),Z3901⟩⟩,⟨⟨⟨Z139,(R Z4077 u32 32),Z139,Z139⟩,(R u21 Z1131 21),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z462 12),Z4166,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u27 Z1353 27),(R u101 Z2317 101),(R u128 Z3303 128)⟩,⟨(R u79 Z765 79),Z1659,Z2511,Z3632⟩,⟨Z959,(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R u101 Z1940 101),Z2804⟩,⟨⟨(R u78 Z287 78),Z4101,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1213,Z2167,(R u128 Z3095 128)⟩,⟨(R u12 Z521 12),(R u21 Z1461 21),(R u78 Z2368 78),Z3375⟩,⟨(R u78 Z819 78),Z1756,Z2593,Z3749⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4028,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1057 21),(R u101 Z1997 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z373,Z4130,Z373,Z373⟩,Z1235,Z2206,Z3155⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1533,(R Z2406 u15 15),Z3491⟩,⟨Z900,Z1809,Z2642,Z3818⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R u120 Z2053 120),(R u121 Z2931 121)⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z722 78),(R u79 Z1587 79),Z2439,Z3548⟩,⟨Z932,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2674 120),Z3907⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4083,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1142 21),Z2112,(R u121 Z2974 121)⟩,⟨(R u12 Z474 12),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2330,(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1678 1) 37),Z2548,Z3644⟩,⟨Z981,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R u37 Z1959 37),(R Z2827 u56 56)⟩,⟨⟨(R u78 Z293 78),Z4116,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u120 Z1217 120),Z2188,Z3105⟩,⟨(R u79 Z551 79),(R u85 Z1490 85),(R u78 Z2374 78),Z3412⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1761 u100 100),Z2607,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4033,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1065 85),Z2009,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R Z379 u136 136),Z4134,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u57 (R u27 Z1248 27) 57),Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1539,Z2414,Z3500⟩,⟨Z906,(R Z1814 u100 100),Z2646,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4068 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1328,(R u37 Z2290 37),(R u128 Z3293 128)⟩,⟨(R u79 Z753 79),(R Z1601 u91 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩,⟨(R u27 Z941 27),(R u37 Z1879 37),(R u120 Z2680 120),Z3912⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4087,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2978 121)⟩,⟨(R u78 Z491 78),Z1433,Z2341,(R u128 Z3313 128)⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2563 u58 58) u178 178),Z3661⟩,⟨Z990,(R u37 Z1908 37),Z2753,Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4019 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1040,(R u37 Z1970 37),(R u120 Z2838 120)⟩,⟨⟨(R u79 Z331 79),Z4121,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1221 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u12 Z567 12),Z1507,Z2383,Z3443⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1771 36),(R (R Z2616 u59 59) u179 179),Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),(R u36 Z2022 36),(R u57 Z2923 57)⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R u121 Z1280 121),Z2252,(R u128 Z3188 128)⟩,⟨(R u78 Z702 78),(R u78 Z1545 78),(R u79 Z2421 79),Z3519⟩,⟨Z923,(R u36 Z1822 36),Z2651,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4072 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R u57 Z2083 57),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,(R u101 Z2307 101),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u79 Z761 79),(R u128 Z1647 128),(R u128 Z2475 128),Z3608⟩,⟨Z946,(R u101 Z1890 101),Z2688,Z3917⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4091,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u85 Z1168 85),Z2154,(R u121 Z2982 121)⟩,⟨(R u78 Z503 78),(R (R Z1443 u76 76) u91 91),(R Z2353 u14 14),Z3321⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1725 36),Z2577,Z3668⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1914 37),(R Z2777 u56 56),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1017,(R u101 Z1937 101),Z2796⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4098,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1194,Z2164,(R u121 Z3037 121)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u21 Z1452 21),(R u78 Z2365 78),Z3328⟩,⟨(R u79 Z813 79),Z1732,Z2590,Z3706⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1049 21),(R u101 Z1988 101),Z2849⟩,⟨⟨(R u79 Z346 79),Z4126,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1226 120),Z2203,(R u121 Z3143 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1527,Z2394,Z3473⟩,⟨Z897,Z1785,Z2639,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),Z2046,(R u57 Z2928 57)⟩,⟨⟨Z406,Z4145,Z406,Z406⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2275 u76 76) u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z719 78),(R u27 Z1571 27),Z2429,Z3545⟩,⟨Z929,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2662,(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z4078 u32 32),Z141,Z141⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z463 12),Z4167,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u27 Z1355 27),(R u101 Z2320 101),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u79 Z767 79),(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3639⟩,⟨Z968,(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37),(R Z3987 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1026,(R u101 Z1941 101),Z2806⟩,⟨⟨(R u78 Z288 78),Z4102,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1214,Z2168,(R u128 Z3096 128)⟩,⟨(R u27 (R u12 Z522 12) 27),(R Z1470 u157 157),(R u78 Z2370 78),Z3376⟩,⟨Z830,Z1757,Z2594,Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R Z374 u136 136),Z4131,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u57 (R u27 Z1239 27) 57),Z2217,Z3158⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1536 78),(R Z2408 u15 15),Z3495⟩,⟨Z901,Z1810,Z2643,Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),(R u120 Z2057 120),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z421 1),Z4149,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1316,(R u37 Z2284 37),Z3263⟩,⟨(R u78 Z723 78),(R u79 Z1589 79),Z2444,Z3551⟩,⟨Z933,(R u37 Z1873 37),Z2675,Z3908⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4084,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u21 Z1143 21),Z2117,(R u121 Z2975 121)⟩,⟨(R u12 Z475 12),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2332,(R u128 (R u120 Z3308 120) 128)⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1692 65) 101),Z2551,Z3645⟩,⟨(R Z983 u91 91),Z1905,(R u101 (R u85 Z2742 85) 101),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1036,(R u37 Z1960 37),(R Z2829 u56 56)⟩,⟨⟨(R Z296 u69 69),Z4117,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1218 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R u79 Z556 79),(R u85 Z1493 85),(R u78 Z2375 78),Z3413⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1762 u100 100),Z2610,Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4035 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),Z2011,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z383,Z4135,Z383,Z383⟩,(R u57 (R u27 Z1251 27) 57),Z2221,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z651 78),(R u78 Z1540 78),(R u79 Z2415 79),Z3505⟩,⟨Z908,(R Z1815 u100 100),Z2647,Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4069 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1331,(R u37 Z2291 37),(R u128 Z3294 128)⟩,⟨(R u79 Z754 79),(R u128 Z1636 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩,⟨Z943,(R u37 Z1885 37),Z2682,Z3913⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4088,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨(R u78 Z492 78),Z1435,Z2343,Z3317⟩,⟨Z777,Z1712,(R (R Z2565 u58 58) u178 178),Z3663⟩,⟨Z992,(R u37 Z1910 37),Z2770,Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,Z4020,Z35,Z35⟩,Z1041,(R u37 Z1972 37),(R u120 Z2839 120)⟩,⟨⟨(R u79 Z334 79),Z4122,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1222,(R (R Z2196 u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u12 Z570 12),Z1518,Z2385,Z3445⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1772 36),(R (R Z2618 u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2024 36),(R u57 Z2924 57)⟩,⟨⟨Z402,Z4140,Z402,Z402⟩,(R Z1282 u91 91),Z2255,Z3209⟩,⟨(R u78 Z705 78),(R u78 Z1546 78),(R u79 Z2424 79),Z3521⟩,⟨Z924,(R u36 Z1825 36),(R u36 Z2655 36),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4073 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,Z2086,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1338,(R u101 Z2310 101),(R u128 Z3300 128)⟩,⟨(R u79 Z762 79),(R u128 Z1650 128),Z2483,Z3610⟩,⟨(R u27 Z953 27),(R u101 Z1891 101),(R u120 Z2691 120),Z3981⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4092,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u85 Z1169 85),Z2155,(R u121 Z3026 121)⟩,⟨(R u78 Z504 78),(R (R Z1444 u76 76) u91 91),(R Z2354 u14 14),Z3322⟩,⟨(R u79 (R u78 Z806 78) 79),(R u36 Z1726 36),Z2583,Z3670⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1932 101),(R u120 Z2790 120),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,(R u101 Z1938 101),Z2797⟩,⟨⟨(R u78 Z284 78),Z4099,(R u78 Z284 78),(R u78 Z284 78)⟩,(R (R Z1206 u32 32) u56 56),Z2165,(R u121 Z3039 121)⟩,⟨(R u12 Z516 12),(R u21 Z1456 21),Z2366,Z3372⟩,⟨(R u78 Z817 78),Z1737,Z2591,Z3742⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1050 21),(R u101 Z1995 101),Z2850⟩,⟨⟨(R Z349 u69 69),Z4127,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1227 120),Z2204,(R u121 Z3144 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z1529 78),Z2399,Z3488⟩,⟨Z898,Z1791,Z2640,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R u120 Z2047 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z408 1),Z4146,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z720 78),(R (R Z1577 u15 15) u32 32),Z2435,Z3546⟩,⟨Z930,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u36 Z2663 36),Z3904⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4081,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R u121 Z2945 121)⟩,⟨Z469,(R u27 Z1358 27),Z2325,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u79 Z768 79),(R u37 (R u1 Z1672 1) 37),Z2541,Z3641⟩,⟨Z969,(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37),(R Z3988 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1029,Z1957,Z2823⟩,⟨⟨(R u78 Z290 78),Z4114,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u120 Z1215 120),Z2169,(R u128 Z3097 128)⟩,⟨(R u27 Z528 27),(R u85 Z1475 85),(R u78 Z2371 78),Z3384⟩,⟨(R u21 (R u1 Z836 1) 21),Z1758,Z2604,Z3753⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1999 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R Z375 u136 136),Z4132,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 Z1242 57),Z2218,Z3166⟩,⟨(R u79 (R u78 Z645 78) 79),Z1537,(R u79 Z2412 79),Z3496⟩,⟨Z903,Z1811,Z2644,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4065 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),Z2064,(R u121 Z2933 121)⟩,⟨⟨(R Z429 u137 137),Z4151,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1319,(R u37 Z2285 37),(R u128 Z3291 128)⟩,⟨(R u79 Z751 79),(R u79 Z1595 79),Z2450,Z3598⟩,⟨Z934,(R u37 Z1875 37),Z2677,Z3910⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4085,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1144 21),Z2124,(R u121 Z2976 121)⟩,⟨Z479,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2335,(R u128 Z3309 128)⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1698 65) 101),Z2560,Z3649⟩,⟨(R Z988 u91 91),(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R u37 Z1961 37),(R Z2830 u56 56)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4118,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1219,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R (R Z562 u76 76) u91 91),Z1496,Z2376,Z3415⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,Z2613,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u36 Z2016 36),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z386,Z4136,Z386,Z386⟩,(R u121 Z1268 121),Z2222,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z654 78),(R u78 Z1542 78),(R u79 Z2417 79),Z3506⟩,⟨Z920,(R u36 Z1819 36),Z2649,Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4070 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1335,(R Z2299 u173 173),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u79 Z756 79),(R u128 Z1639 128),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3603⟩,⟨(R u27 Z944 27),(R u37 (R Z1888 u5 5) 37),(R u120 Z2684 120),Z3915⟩⟩,⟨⟨⟨Z173,Z4089,Z173,Z173⟩,(R u85 Z1166 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨Z495,Z1438,Z2346,Z3318⟩,⟨(R u12 Z795 12),(R u36 Z1723 36),(R (R Z2567 u58 58) u178 178),Z3665⟩,⟨Z995,(R u37 Z1911 37),Z2771,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4021,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u101 Z1985 101),(R u120 Z2840 120)⟩,⟨⟨(R u79 Z335 79),Z4123,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1223 120),Z2198,(R u57 Z3124 57)⟩,⟨(R u12 Z576 12),(R (R Z1521 u14 14) u32 32),Z2387,Z3446⟩,⟨Z883,(R u36 Z1773 36),(R (R Z2619 u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,Z1076,Z2026,(R u57 Z2925 57)⟩,⟨⟨Z403,Z4141,Z403,Z403⟩,Z1288,Z2261,Z3211⟩,⟨(R u78 Z706 78),Z1548,(R u79 Z2426 79),Z3522⟩,⟨Z925,(R u36 Z1828 36),Z2656,Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4074 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,Z1339,(R u101 Z2311 101),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u79 Z763 79),(R u128 Z1651 128),Z2488,Z3611⟩,⟨(R u27 Z954 27),(R u101 Z1892 101),(R Z2697 u100 100),Z3982⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4093,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u85 Z1170 85),Z2156,(R u121 Z3027 121)⟩,⟨Z505,(R (R Z1445 u76 76) u91 91),Z2356,Z3323⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 Z1727 36),Z2586,Z3697⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1933 101),(R u120 Z2791 120),Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
