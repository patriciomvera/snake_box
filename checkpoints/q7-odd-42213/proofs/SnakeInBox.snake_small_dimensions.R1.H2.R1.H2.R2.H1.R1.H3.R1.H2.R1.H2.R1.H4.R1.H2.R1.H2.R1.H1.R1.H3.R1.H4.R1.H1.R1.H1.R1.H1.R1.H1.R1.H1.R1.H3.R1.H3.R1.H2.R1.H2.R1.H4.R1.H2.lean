import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 16980549813)) (node (lf 112709673787525) (lf 12953460911) (lf 122609976533143) (lf 3326245)) (node (lf 14564139159) (lf 33539064504349) (lf 123709958062288) (lf 10469269532)) (node (lf 1335331) (lf 106115691323553) (lf 1925347) (lf 13087801408))) (node (node (lf 1089541) (lf 1417261) (lf 6375989319) (lf 17114816699)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 16846119067) (lf 3211591)) (node (lf 102814874558611) (lf 103916399665309) (lf 468429893160960036) (lf 11275624488)) (node (lf 55528894275589) (lf 1859779) (lf 1957999) (lf 15436636262))) (node (node (lf 1105927) (lf 8707709976289488437388) (lf 6510223377) (lf 69827176546398)) (node (lf 29139004465171) (lf 9002839869819446395028) (lf 1826911) (lf 3309923)) (node (lf 846764701413228692) (lf 1564735) (lf 495453140528185382) (lf 15436374118)) (node (lf 2751782919) (lf 6912794631) (lf 15906709713) (lf 125359358771296))) (node (node (lf 13356032135) (lf 11745419407) (lf 981902380672499858) (lf 3260675)) (node (lf 1237015) (lf 4094124083) (lf 8523604047) (lf 3342715)) (node (lf 6509830173) (lf 140200686117051) (lf 860261) (lf 11275165736)) (node (lf 26940786647049) (lf 57179973926920) (lf 2056437) (lf 16913358972)))) (node (node (node (lf 548883) (lf 483375) (lf 630853) (lf 16577781975)) (node (lf 918828891648401540) (lf 12953460909) (lf 9076770979996205891734) (lf 3162411)) (node (lf 14563942537) (lf 68723839311925) (lf 1013431976446263456) (lf 105563585773596)) (node (lf 811043) (lf 869299194305118368) (lf 68726792429613) (lf 126456722931776))) (node (node (lf 2483200005) (lf 4094009381) (lf 14027448519) (lf 8389615677)) (node (lf 1204243) (lf 1482805) (lf 6510305309) (lf 3195211)) (node (lf 119857237680274) (lf 106115557138589) (lf 9003074085041039229092) (lf 12886237248)) (node (lf 99517413531813) (lf 827461) (lf 13503584176538449985582) (lf 1925315))) (node (node (lf 1543626759) (lf 3288719375) (lf 15101206733) (lf 140203773386943)) (node (lf 1946329093) (lf 4228177943) (lf 53332690001999) (lf 3309933)) (node (lf 2214813719) (lf 4362592303) (lf 9076870068535266394278) (lf 16912449571)) (node (lf 6912532487) (lf 118211393151111) (lf 1071986469257216176) (lf 138553498501216))) (node (node (lf 22541129293829) (lf 16040452239) (lf 1761367) (lf 3211529)) (node (lf 188423) (lf 12819341499) (lf 140202833862871) (lf 92368640737296)) (node (lf 35736342732817) (lf 1581121) (lf 15638257893) (lf 105565196386356)) (node (lf 468396903785332744) (lf 647235) (lf 2056439) (lf 468396903785332744)))) (node (node (node (lf 1335429) (lf 1532077) (lf 14027432077) (lf 8389615675)) (node (lf 95667176464518) (lf 12953460881) (lf 15034163414) (lf 3309867)) (node (lf 972878685320429716) (lf 33538661785629) (lf 106993846205060452603936802) (lf 123155772080156)) (node (lf 1859747) (lf 1597507) (lf 15906676941) (lf 139650862661696))) (node (node (lf 10000343173) (lf 12685025453) (lf 16040714439) (lf 1139548161054703804)) (node (lf 3422740499) (lf 32988906012692) (lf 1024097) (lf 3342667)) (node (lf 1946378253) (lf 139101174472861) (lf 9003074085041038983332) (lf 1597603)) (node (lf 125905424130181) (lf 112163408068740) (lf 17114718415) (lf 17047249022))) (node (node (lf 9597689991) (lf 7449468967) (lf 1008921229322190992) (lf 1148555359906676926)) (node (lf 10537312403) (lf 4161060886) (lf 6510338127) (lf 3285391)) (node (lf 6375858203) (lf 69823350956079) (lf 9076870067985174806694) (lf 98967321215016)) (node (lf 127004935774343) (lf 1035941177349128326) (lf 1007715) (lf 15772450916))) (node (node (lf 9740061023700435124228) (lf 35737416605737) (lf 47834259308566) (lf 3293461)) (node (lf 14429642899) (lf 12819325083) (lf 1008928926708973774) (lf 13087408144)) (node (lf 10805813393) (lf 292768064666468384) (lf 128108541542568) (lf 123157382692916)) (node (lf 101716705222823) (lf 1695949) (lf 2056419) (lf 101716705222823)))) (node (node (node (lf 1597575) (lf 1925295) (lf 1695823) (lf 17114833147)) (node (lf 44532435656713) (lf 3959857203) (lf 1007707) (lf 3326257)) (node (lf 1269787) (lf 95509714816837451367415836) (lf 59930162520101) (lf 15771861020)) (node (lf 29139809902597) (lf 811075) (lf 15906480301) (lf 15033983072))) (node (node (lf 13221601413) (lf 15906218149) (lf 1712209) (lf 139104597409980)) (node (lf 12013723795) (lf 101716973625493) (lf 1024077) (lf 3277149)) (node (lf 4093878293) (lf 139100905906333) (lf 61029808136231) (lf 15033720928)) (node (lf 8412490009117514285188) (lf 6912860231) (lf 16040960209) (lf 14362173526))) (node (node (lf 10134610055) (lf 11879702695) (lf 679955) (lf 3187075)) (node (lf 12147990677) (lf 12953526441) (lf 8523604059) (lf 3187075)) (node (lf 423372451980951566) (lf 8523341883) (lf 57731273498665) (lf 117659019165736)) (node (lf 1384489) (lf 57179973926980) (lf 811059) (lf 15772467302))) (node (node (lf 11342520453) (lf 11215841098488869093392) (lf 122610110881991) (lf 3178789)) (node (lf 10134659209) (lf 1548349) (lf 6510338081) (lf 126453501706256)) (node (lf 123708011454621) (lf 35738289045536) (lf 876643) (lf 15772057652)) (node (lf 128104447385737) (lf 1794255) (lf 1859763) (lf 128104447385737))))) (node (node (node (node (lf 548869) (lf 8560118005452542083208) (lf 1679437) (lf 16443547829)) (node (lf 95118293082253) (lf 11879702673) (lf 9076798002144061571270) (lf 3211559)) (node (lf 14563942549) (lf 68723570860085) (lf 1013431976446263456) (lf 10940022812)) (node (lf 303139) (lf 106115557105825) (lf 2056427) (lf 117660629778496))) (node (node (lf 1409359877) (lf 3288703013) (lf 7449731143) (lf 16846119099)) (node (lf 7674638256168252850316) (lf 12148170899) (lf 1126021967331868826) (lf 3227975)) (node (lf 120407060603027) (lf 139100906021045) (lf 486444291670442020) (lf 12080021539)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 69826438291535) (lf 876611))) (node (node (lf 1543577607) (lf 1433647) (lf 12396644407632502292496) (lf 69827176546366)) (node (lf 1946329107) (lf 9002857884217955877012) (lf 53332690034775) (lf 3342691)) (node (lf 846764701413228684) (lf 4362592315) (lf 131407277777095) (lf 1925155)) (node (lf 6912548903) (lf 56630687883271) (lf 15638077617) (lf 126458870415456))) (node (node (lf 7305658333200028598407) (lf 16040452263) (lf 679957) (lf 3293443)) (node (lf 188435) (lf 8254890043) (lf 123710025195735) (lf 85771570872336)) (node (lf 4362346513) (lf 140200686117039) (lf 7047258153) (lf 15771959336)) (node (lf 57727649128485) (lf 57179973910536) (lf 2007267) (lf 17046683755)))) (node (node (node (lf 9518817198302440767492) (lf 10994736881380318609442) (lf 893005) (lf 139654554501334)) (node (lf 1171471) (lf 11879686289) (lf 9076798002144061472918) (lf 3195179)) (node (lf 14564139145) (lf 35738221912093) (lf 123709555343520) (lf 10469531676)) (node (lf 1351843) (lf 869299194305052832) (lf 13429720636300764741676) (lf 12885778496))) (node (node (lf 4630683653) (lf 7315234853) (lf 14966989007) (lf 8389500989)) (node (lf 1543675923) (lf 29140480991253) (lf 1024091) (lf 3244363)) (node (lf 119859250954395) (lf 139101174472885) (lf 8707908163813707907236) (lf 548899)) (node (lf 125905692598437) (lf 565253) (lf 17114718439) (lf 16912449603))) (node (node (lf 2617434119) (lf 7449485359) (lf 123709085556881) (lf 1148555360443678942)) (node (lf 3557007381) (lf 4161159206) (lf 69825498701911) (lf 3342701)) (node (lf 4228128791) (lf 532543) (lf 8781695141208057757862) (lf 16912769148)) (node (lf 88859811084653856798556166) (lf 127007486173319) (lf 130857723101360) (lf 139653010145376))) (node (node (lf 1140924421) (lf 1450033) (lf 52232641372183) (lf 3211535)) (node (lf 5838659591) (lf 12685107355) (lf 140202833862863) (lf 98965710602256)) (node (lf 53328528777233) (lf 35738356260913) (lf 128108608659625) (lf 12080144436)) (node (lf 468400752277372936) (lf 745551) (lf 2023651) (lf 468400752277372936)))) (node (node (node (lf 1597573) (lf 1925293) (lf 15906480325) (lf 8523833435)) (node (lf 113261375783055) (lf 7084346957107568115856) (lf 1794139) (lf 3326251)) (node (lf 972878684649324680) (lf 68723570810925) (lf 15504023779) (lf 125354795368476)) (node (lf 1351717) (lf 565315) (lf 15906676909) (lf 14362001475))) (node (node (lf 11074084997) (lf 15906250925) (lf 16040845519) (lf 139105000128700)) (node (lf 3025491222364862709779) (lf 29140413874196) (lf 794653) (lf 3178833)) (node (lf 4093878299) (lf 103915996946589) (lf 1892455) (lf 14362001443)) (node (lf 125906229502117) (lf 125357547602052) (lf 17114718383) (lf 123159664394326))) (node (node (lf 10134560903) (lf 4228243471) (lf 1728595) (lf 1148553160883421374)) (node (lf 12147925139) (lf 106115288703145) (lf 8523620447) (lf 3309935)) (node (lf 6375858199) (lf 8523358271) (lf 1908841) (lf 105564391079976)) (node (lf 127005338427527) (lf 1035945575395639430) (lf 1007699) (lf 138553766936676))) (node (node (lf 9731907719) (lf 26941055115281) (lf 51682885550102) (lf 3326229)) (node (lf 14429642887) (lf 12550824091) (lf 1144037465621479630) (lf 117657408552976)) (node (lf 12953329821) (lf 35738289143856) (lf 1925227) (lf 125356405981236)) (node (lf 128104984289447) (lf 1679555) (lf 2056403) (lf 128104984289447)))) (node (node (node (lf 1335443) (lf 1532067) (lf 5436465223) (lf 16980599003)) (node (lf 44533509398537) (lf 3557187603) (lf 8255168603) (lf 3277117)) (node (lf 1946378259) (lf 106115557187765) (lf 55531981545509) (lf 138548935098396)) (node (lf 55528894308389) (lf 1614019) (lf 139104127590605) (lf 15301640259))) (node (node (lf 11074183301) (lf 12684992653) (lf 6510223439) (lf 2089087)) (node (lf 12013756563) (lf 6936804533563976614036) (lf 630813) (lf 3342685)) (node (lf 88521223397517) (lf 7084401006900703232156) (lf 495453140528414790) (lf 15301640227)) (node (lf 8412526040113556504708) (lf 5302181895) (lf 16040960177) (lf 15772336214))) (node (node (lf 11208351879) (lf 12819243183) (lf 14698602707) (lf 3195139)) (node (lf 12147925125) (lf 105565532881064) (lf 69825364418639) (lf 3219847)) (node (lf 1318945) (lf 516143) (lf 860263) (lf 123156577386536)) (node (lf 26940786663461) (lf 43985163288584) (lf 679987) (lf 138553901154406))) (node (node (lf 11342585993) (lf 11215908654132681342992) (lf 122610110881943) (lf 3195173)) (node (lf 12416376981) (lf 35738222026805) (lf 6510223393) (lf 15771762704)) (node (lf 12953329809) (lf 35738154827808) (lf 1007723) (lf 138550545711156)) (node (lf 128105521225897) (lf 1925327) (lf 1728691) (lf 128105521225897))))) (node (node (node (node (lf 155655) (lf 8560118009301034123400) (lf 663629) (lf 17114783975)) (node (lf 112710479126669) (lf 106114751766697) (lf 8191327264458147414166) (lf 3309863)) (node (lf 14563844233) (lf 35738221977645) (lf 123709958062240) (lf 92369446043676)) (node (lf 319523) (lf 7121298999747529801888) (lf 1941613) (lf 123158187999296))) (node (node (lf 2483101701) (lf 4094042157) (lf 5302181903) (lf 2072701)) (node (lf 7674638256168252850312) (lf 12550824083) (lf 794715) (lf 3342663)) (node (lf 120409073885339) (lf 139100906021021) (lf 486445941139210276) (lf 12080930868)) (node (lf 88255274378863047984037892) (lf 630853) (lf 69826438291503) (lf 1925187))) (node (node (lf 2617319431) (lf 3288719399) (lf 15101206735) (lf 69827176415294)) (node (lf 3556941843) (lf 9002857885867424645268) (lf 69825498701915) (lf 3178861)) (node (lf 846763051944411276) (lf 4362592315) (lf 135805324288199) (lf 1335403)) (node (lf 56627600613383) (lf 98531217821735768159698950) (lf 130857723298000) (lf 15033262176))) (node (node (lf 1122313) (lf 12819226767) (lf 565269) (lf 3326211)) (node (lf 5838659603) (lf 8254906427) (lf 140202833862875) (lf 9663963152)) (node (lf 6509830161) (lf 105565935583406) (lf 7047258153) (lf 138549740404776)) (node (lf 216195324652584968) (lf 647245) (lf 2007251) (lf 17047576702)))) (node (node (node (lf 1106053) (lf 1433773) (lf 14027432133) (lf 2056315)) (node (lf 5301739535) (lf 12953460905) (lf 9076798001593970114710) (lf 3244331)) (node (lf 828750302433935496) (lf 68723839311917) (lf 1859683) (lf 13087506460)) (node (lf 1368227) (lf 869299194036617376) (lf 13429788191944845393964) (lf 15772155968))) (node (node (lf 4630814725) (lf 7315365933) (lf 16040730831) (lf 68727664902204)) (node (lf 3422724115) (lf 33538661720085) (lf 745501) (lf 3260747)) (node (lf 119859250946194) (lf 106115557073053) (lf 9003056068993060733092) (lf 1597475)) (node (lf 99517145063557) (lf 6778560517) (lf 16040911055) (lf 16913031292))) (node (node (lf 4764917767) (lf 4228243495) (lf 14027432081) (lf 1148555360443678910)) (node (lf 3556941829) (lf 4161159190) (lf 6510338135) (lf 3211631)) (node (lf 6375612439) (lf 8523358271) (lf 9076843046387410583718) (lf 17046683683)) (node (lf 96218610196615) (lf 127008023044231) (lf 130857454665904) (lf 126459138850916))) (node (node (lf 2751537157) (lf 35737416622121) (lf 51682885648454) (lf 3178773)) (node (lf 712727) (lf 16845873339) (lf 140202699612375) (lf 105562780467216)) (node (lf 53330676293661) (lf 35738356162593) (lf 15638257833) (lf 13087703092)) (node (lf 468400752277356552) (lf 745539) (lf 2023635) (lf 468400752277356552)))) (node (node (node (lf 1204359) (lf 1433763) (lf 13758931085) (lf 8523833403)) (node (lf 113261375774854) (lf 1466419) (lf 778331) (lf 3178801)) (node (lf 972878685320429704) (lf 68723570810909) (lf 8634112179769926238370) (lf 126454307012636)) (node (lf 29140078370853) (lf 581699) (lf 16980484301) (lf 14362894422))) (node (node (lf 13221568645) (lf 12684992677) (lf 16040714383) (lf 139105000063164)) (node (lf 14161191059) (lf 32988905898004) (lf 6510190621) (lf 3211601)) (node (lf 2214830101) (lf 139100905971885) (lf 61029808365607) (lf 14362632278)) (node (lf 125906229436549) (lf 1630279) (lf 140203773452495) (lf 125358687682646))) (node (node (lf 11208302727) (lf 7449600047) (lf 712787) (lf 9408965512754617893054)) (node (lf 99516339626131) (lf 12953526453) (lf 69825364451415) (lf 3342703)) (node (lf 423372451980984342) (lf 516155) (lf 7047274597) (lf 11274838056)) (node (lf 783718705347707014) (lf 7047012421) (lf 1007667) (lf 139653278580836))) (node (node (lf 11342520455) (lf 35737416605713) (lf 423386199232135190) (lf 3293467)) (node (lf 117657878806662) (lf 16845856923) (lf 1843297) (lf 123154966773776)) (node (lf 15100813469) (lf 35738289143840) (lf 893035) (lf 126455917625396)) (node (lf 97318121808009) (lf 1925325) (lf 2056371) (lf 97318121808009)))) (node (node (node (lf 1597587) (lf 1925307) (lf 6376005711) (lf 16980598971)) (node (lf 2951623176328392572936) (lf 483379) (lf 14967070875) (lf 3326269)) (node (lf 3959660571) (lf 106115557187741) (lf 486445941139456068) (lf 139648446742556)) (node (lf 55528088969221) (lf 1630403) (lf 139104127590573) (lf 15302418532))) (node (node (lf 13221666949) (lf 15906349229) (lf 5436465169) (lf 69827243663423)) (node (lf 7748434236364146507923) (lf 9002857885867424759972) (lf 1024029) (lf 3318163)) (node (lf 103914654638235) (lf 9298023808194401697964) (lf 495453140528414758) (lf 15302156388)) (node (lf 1368103) (lf 6912925767) (lf 16040927409) (lf 138552827412566))) (node (node (lf 11208417415) (lf 16040468655) (lf 14430134419) (lf 3227907)) (node (lf 99516339626117) (lf 1531963) (lf 6376054863) (lf 3277179)) (node (lf 2214830097) (lf 8523341871) (lf 7047274537) (lf 125355600674856)) (node (lf 22542605918217) (lf 468418346409820168) (lf 67076786634802) (lf 139653412798566))) (node (node (lf 756683911430455428) (lf 106114751783081) (lf 119311441649815) (lf 3227941)) (node (lf 10805764233) (lf 35738222026781) (lf 53332622835744) (lf 138548129792016)) (node (lf 15100813457) (lf 106115691421873) (lf 1941739) (lf 139650057355316)) (node (lf 6789194545579406164104) (lf 1794243) (lf 9224480056518695862450) (lf 6789194545579406164104))))) (node (node (node (node (lf 548871) (lf 8560118009301034107016) (lf 7315529805) (lf 17114783959)) (node (lf 112710479093893) (lf 11879686313) (lf 9076798002144061571222) (lf 3326247)) (node (lf 14564139157) (lf 35738221977629) (lf 123709957996704) (lf 98966515908636)) (node (lf 417827) (lf 869299194305118384) (lf 68726792429645) (lf 125357211287616))) (node (node (lf 4630585349) (lf 7315267629) (lf 7449862223) (lf 8389615725)) (node (lf 7674638256168252833928) (lf 837768498751226002) (lf 8389402715) (lf 3162443)) (node (lf 102265051635858) (lf 106115557138605) (lf 9003074085041039229124) (lf 12885426211)) (node (lf 88255274414894044026257412) (lf 6778626117) (lf 13503516619794991923246) (lf 1597547))) (node (node (lf 4764803079) (lf 4228259887) (lf 14027448465) (lf 69826371108926)) (node (lf 29139004465157) (lf 4228276247) (lf 6510338139) (lf 3244397)) (node (lf 846764701413179532) (lf 69823350956091) (lf 9076870068535266394310) (lf 1925283)) (node (lf 6912598055) (lf 127008023109831) (lf 130857723297968) (lf 15772418144))) (node (node (lf 2751537159) (lf 16040583343) (lf 5503483924) (lf 3350935)) (node (lf 5838659603) (lf 4501284810151336230938) (lf 123710025162959) (lf 10939924496)) (node (lf 6510092321) (lf 139650796044462) (lf 860201) (lf 139649252048936)) (node (lf 468400752277372964) (lf 630851) (lf 2007219) (lf 139654889193596)))) (node (node (node (lf 1204357) (lf 1417379) (lf 15906513101) (lf 8523849851)) (node (lf 9961593105863934074886) (lf 11879653521) (lf 15101272279) (lf 3260715)) (node (lf 972865490509791368) (lf 68723839311901) (lf 6913040483) (lf 117658213859356)) (node (lf 1466531) (lf 869298094524989600) (lf 16980484325) (lf 138551351017536))) (node (node (lf 9463472261) (lf 11879686309) (lf 14966972615) (lf 139105000128748)) (node (lf 1812127763) (lf 32988906012708) (lf 794701) (lf 3293515)) (node (lf 1286173) (lf 139101174472877) (lf 9003074083391570215076) (lf 1335363)) (node (lf 125906229469349) (lf 125907840311429) (lf 16040911023) (lf 17046683715))) (node (node (lf 4765048839) (lf 3154436111) (lf 15101206673) (lf 1148555360443547838)) (node (lf 10182836931262867980292) (lf 3355754518) (lf 69825498701903) (lf 3244399)) (node (lf 6375858209) (lf 4362592303) (lf 9076870068535266164902) (lf 17046986878)) (node (lf 127005338443943) (lf 963883583311200390) (lf 129757943038128) (lf 15301697636))) (node (node (lf 2751602697) (lf 35737416622097) (lf 51682885648406) (lf 3227925)) (node (lf 5838659591) (lf 12819325107) (lf 140202699579599) (lf 9664225296)) (node (lf 53330676293649) (lf 35738221944865) (lf 15638241449) (lf 117659824472116)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 2023603) (lf 97318121824421)))) (node (node (node (lf 1335431) (lf 1532079) (lf 15906480269) (lf 114248139091603012690067514)) (node (lf 44533509398543) (lf 434227) (lf 745555) (lf 3244337)) (node (lf 972878685320413320) (lf 95509714830349899919622172) (lf 1876069) (lf 10469859356)) (node (lf 55528357437477) (lf 680003) (lf 16980484269) (lf 15033172035))) (node (node (lf 11074117765) (lf 11611185293) (lf 8781650092566125265038) (lf 1139548161054703804)) (node (lf 10403111059) (lf 103916265447589) (lf 8389402653) (lf 3178845)) (node (lf 4093911069) (lf 139100905971869) (lf 56631493189671) (lf 15033172003)) (node (lf 6641602578041397330052) (lf 5839118407) (lf 140203773452463) (lf 126458199326806))) (node (node (lf 13355786375) (lf 4058562945784431820814) (lf 745555) (lf 3162371)) (node (lf 10537312389) (lf 12416622761) (lf 6376087639) (lf 3252619)) (node (lf 423372451980984334) (lf 8523341883) (lf 7047274597) (lf 13087604776)) (node (lf 1035923583015338118) (lf 4765294601) (lf 811091) (lf 15435915366))) (node (node (lf 9731907717) (lf 35737416572945) (lf 119311441748167) (lf 3326235)) (node (lf 10805764245) (lf 9224227824150620029082) (lf 6510338129) (lf 125353990062096)) (node (lf 123705863938193) (lf 292768064666468384) (lf 909419) (lf 12080472116)) (node (lf 128104984289445) (lf 1695939) (lf 1859795) (lf 128104984289445)))) (node (node (node (lf 873787397950718084) (lf 1053944579064430754) (lf 7449747535) (lf 17114816731)) (node (lf 7674566190327676371080) (lf 417811) (lf 14698569883) (lf 3350935)) (node (lf 10404369013426366930962) (lf 139101174472891) (lf 486445941139456036) (lf 11274616867)) (node (lf 55528894341157) (lf 1728707) (lf 9298226494919463764140) (lf 15435874371))) (node (node (lf 13221798021) (lf 15906218125) (lf 6510223437) (lf 69827243532351)) (node (lf 1220629) (lf 9002857885867424759956) (lf 12839492374438240419868) (lf 3228003)) (node (lf 720662262378037388) (lf 9298023808194401632412) (lf 468430992672604198) (lf 15435874339)) (node (lf 3154452519) (lf 5839052807) (lf 16040730801) (lf 139652339056726))) (node (node (lf 13355901063) (lf 12819226791) (lf 14698569875) (lf 3252619)) (node (lf 810733704834072708) (lf 4228358203) (lf 8523604055) (lf 3309947)) (node (lf 4362346525) (lf 1040447) (lf 7047274537) (lf 126455112319016)) (node (lf 26940786663433) (lf 57179302821896) (lf 2023669) (lf 16912449643))) (node (node (lf 86321394720901) (lf 11879702697) (lf 122609976631495) (lf 3309861)) (node (lf 12416458903) (lf 68723839311931) (lf 123710025179297) (lf 139647641436176)) (node (lf 15101075617) (lf 106115691389105) (lf 1958123) (lf 12885450816)) (node (lf 8560118009301034123428) (lf 1925339) (lf 16980549861) (lf 8560118009301034123428))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd230bc57b0c2d 0x1fae0af87e98696 0xb123f6c3bd08d9 0x191215dc2bb0bce) (w 0x1fc61af87ef8c1e 0x87a3f9c45508dd 0x19123fac36106c6 0x105404447f78ba6)) (q (w 0x18e42f086348ff3 0xca416a82be8c6b 0x14fc2ec82ce8c73 0x1ff626987f08ff7) (w 0x14ae29585e30a61 0x82c1ae81bf0595 0x197c33c868d034a 0x2c32b865d0cb2))) (q (q (w 0x17b42f9864a8a63 0x51c175812c8fff 0x17541664801827e 0x11ba402c6451007) (w 0xa5c16648078bb6 0x121a405c0ed1013 0x3b4238480d8c0e 0x3b426f846e901f)) (q (w 0x17b4245481188aa 0x163c3b94485890a 0x17a4317448b8ef6 0xb5c16a87529027) (w 0x205e287853a902b 0x1aa240cc6190c65 0x180440c481b8db6 0x148240fc32b103b)))) (q (q (q (w 0x163c29348218bae 0x209630c86309047 0x1f02413c34d0c89 0x17bc15f48298aaa) (w 0x20b6142821e9057 0x20be38482d90e09 0x93e129824f0595 0xaca129c28d071d)) (q (w 0x161431b4831852e 0x20d62c786349067 0x20de2f385f50c61 0x20543b482d90ea1) (w 0x1a4435e86ae902b 0xafa41cc20b07de 0xa341c3483b8546 0x18041958632907b))) (q (q (w 0x82c3338692907f 0x21062f284888d27 0x1482421c7f708d9 0x180431948458bb2) (w 0x187410f4847866e 0x212e1a083789093 0x18d2426c22f043d 0x1864423484f8b2a)) (q (w 0x1dc40bf876890a3 0x1ecc0bf878290a7 0x5d40b9878490ab 0x62c0c6820290af) (w 0x216e2c2863490b3 0x191242ec45508cd 0x163c2e2485f8c26 0x218e30d84a290c3))))) (q (q (q (q (w 0x82a432c5db08cd 0x179c31746918d22 0x117c09184a290cf 0x5cc198838e88bf) (w 0x21ae1a682d090d3 0xdca436c34b0595 0xd34165486f8696 0x97c12c838490e3)) (q (w 0x21d606b811690e7 0x11b2311c6230bf9 0x206c3664877899a 0x21e62d3881b87de) (w 0x59c43dc35306f1 0x21fe30c864a90fb 0x1a34440c6d70cb9 0xcd410f48838016))) (q (q (w 0xd4c3f748858646 0x2c44086aa910f 0xa5c157488187de 0x222e2e8851e9113) (w 0xb2a446c59b0a51 0xce410f488f852e 0x199c3324325864a 0x199615180bc8673)) (q (w 0x752333c5d70a39 0x224e0308891831a 0x79a41dc0d51075 0x130444348958336) (w 0x22661a6888e912f 0xb2a44dc61b0bf9 0x191244ec29706be 0x1594290489f86be)))) (q (q (q (w 0xea43c348a18336 0xf3e1ce83ce9147 0x1002452c45508d9 0x17342e384290b32) (w 0x8cc2e248a7873a 0x17142cf88a98b9a 0x22b6310821e9157 0x197632f865d0015)) (q (w 0x188a32fc0e105a1 0xea43b9462388b6 0x22c60e7821e915f 0x82a441c8830415) (w 0x1764165468d8d1a 0x22d62e8851c9167 0x87a355c6ab07dd 0xc8410f48b78636))) (q (q (w 0x8441b243338666 0x22ee2c785289173 0x1c1a45ec235057d 0x2ec15348bf8966) (w 0x23062ea8826854f 0x14a2461c07f028d 0x175432248c58b3a 0x196432b800a918f)) (q (w 0x1966259871a8caf 0xb42456c5831159 0x186432648c98696 0x233614b82ce9197) (w 0x233e07084c1090d 0x43204fc077013d 0x38416748d181c2 0x235603283e091a7)))))) (q (q (q (q (q (w 0x228246bc34b111d 0x1fc04f48d98752 0x236e18a8708813f 0x140a45bc327116d) (w 0x56c1ba48dd8852 0x238626f882691bf 0x238e2e6840f0b8d 0x14ea472c2610129)) (q (w 0xaf2473c4710bae 0x8cc31885f5045e 0x23ae140838c91d3 0x87a476c2910719) (w 0x208423348ef8b6e 0x8bc15d48218752 0x13fc244422f871e 0x1f8445b44ff891a))) (q (q (w 0xcb410f48f18656 0xe8c297431d863a 0x23d6144838e91e7 0x84415081b90579) (w 0x168c2d2883891ef 0x23ee2eb853e91f3 0xb0247ec0550229 0x23fe06d81170066)) (q (w 0x23d2480c4df0fe1 0x139c28448f5864e 0x11242854903888a 0x241e2718504920b) (w 0x1f9a484c4390a15 0x442485c7bd09be 0xaea486c1150062 0x9641c6490f81b2)))) (q (q (q (w 0x244e2fa82be9223 0x245623380bf0c66 0xaea419c8330a49 0x75248bc0310066) (w 0x18c20eac25f00ba 0x18c43f049198b1e 0x24761de84709237 0x1532426c25b1099)) (q (w 0xa84426491f80ae 0xb161c782bf058a 0x18142a885f10c99 0x23ae3fa88ea9243) (w 0x248e2f185f90579 0xb02492c5ab0c95 0x1542493c5e30bf2 0x103c28549298c12))) (q (q (w 0xce619c800a9257 0x1212496c6050a91 0x13a4242492f89c6 0x15a4304854c9263) (w 0x1bc1f149338a26 0x180c0da82c0926b 0x24e6287853c926f 0x203245ec8bd0581)) (q (w 0x163c297493b89d2 0x3c00680f4927b 0x250622780a6927f 0xef44a1c50f0a7d) (w 0x251e3068636928b 0x19324a4c2390c69 0x1304282494b915a 0xcbc18f821e929b))))) (q (q (q (q (w 0x25462898546929f 0x23824a9c60f0c85 0x16cc45648e18c1e 0x10024aac6530c9e) (w 0x17c430f85510f42 0x1c524abc64b0b06 0x14ba4acc7db061e 0x18c24adc62f0be2)) (q (w 0xafc16285f50afa 0x194a162c32b0712 0x1f4a328c6510bd2 0xa8c07a46538752) (w 0xdc11b81b892bb 0x1fe601c87f8846f 0x752472c05b11c9 0x62c11b41d5831a))) (q (q (w 0xf461ce83d0846f 0x118228ac3a10a29 0xe6c1d84461873e 0xece1cd83b28763) (w 0xf4a0ebc18d03ad 0x15f42cf43d3873a 0x6e60c581b88b3f 0x6ea0dbc18b036d)) (q (w 0xbcc15341bb8316 0xbce0c5884c854f 0x163231cc0d90c71 0x15d42c5458d8aea) (w 0x72e0c281ca8b17 0x68a1e2c3950789 0x15dc2d441a38306 0x169e2bb85a68b53)))) (q (q (q (w 0x692288c5790a21 0x60c0d341a58306 0x21362ff888c834f 0x27a446c5ff1189) (w 0x155c4a2409f82e2 0x232607688c8918b 0x23a24a2c5ff12b5 0x84c45348e9866a)) (q (w 0x23de10d88f6914f 0x245247cc57711f1 0x60c29849158c02 0x198e331800a8a63) (w 0x2a32dc65b0015 0x1a24105400b8cc2 0x1a26345820a8cc3 0xfba105c68f0415))) (q (q (w 0x1aa41f7468b8d4e 0x1a9e35683ee8d1f 0xfba354c6af07dd 0x1afc28843ef8d62) (w 0x1abe36185108d5b 0x185a288c6c10a21 0x1b8430b46b18dba 0x185e36f86168d7f)) (q (w 0x1a2a330c6d90cc1 0x1b6c33d468b8db2 0x196e36d865a8cf7 0x1a3a344c6db0d11) (w 0x1b5c337468f8db6 0x19f636b867c8cdf 0x1ab2351c6d70d45 0x1b4400546ad8dae))))))) (q (q (q (q (q (q (w 0x82e368820a8017 0x19c2353c6d10d4d 0x1af433a46718d7a 0x198e35e86628ceb) (w 0x1a02354c6bd0d51 0x1a7c33b46818d3e 0x1a1e34f86868cef 0x1a72339c69f0ce5)) (q (w 0x1a7c34c469d8d3e 0x1a7e3d4801e8d33 0x7a1fbc3f7003d 0xe6c00f439f873e) (w 0x1af6396801e8737 0x7a360c7a7003d 0xe7400f43918722 0xe861d0801e873b))) (q (q (w 0x7a1f9c3f3003d 0x1d5c00f43fd87fa 0x1b463ce801e8d87 0x7a36bc781003d) (w 0x1ec400f46d98f5a 0x1b763ca801e8db7 0x7a36fc7a1003d 0x1db400f46e18f32)) (q (w 0x1bc6378801e8e5b 0x100200fc70d003d 0x1cc4200401d803a 0x4e00984008e1b) (w 0x1c3200cc0190801 0x1d1c34f44018e8e 0x14560c885148d3f 0x1af2153c18f054d)))) (q (q (q (w 0x1d1436046bd8302 0xe4639783908d83 0x1aba1d0c1910741 0x62428846af8312) (w 0x1ab60c486ac8a23 0x1b42361c7210d85 0x1ca436b46d18e7a 0x1b663a586d88daf)) (q (w 0x1b7236dc74f0db5 0x1d0436f46dd8e6a 0x1b8639c86e08dbf 0x1bc2386c7250e59) (w 0x1c0c00f46e78dce 0x1bc630088e8803f 0x1492396c5d90565 0x211415747318336))) (q (q (w 0x1c6a3b6c19b0eaf 0x220a3c0c3070612 0x6643cac29b0532 0xb323ccc2b50562) (w 0x1e861a5879d81da 0x173c30e82870675 0x17fc2c786350c5e 0x164c19f433b8ade)) (q (w 0xaec16085290542 0x15bc0d78603124e 0x164422485c48f4f 0x1eb61af880a8f53) (w 0x188445e833f057d 0xa5c15847b18bea 0x6bc15182c0908b 0x23a61a98374917b))))) (q (q (q (q (w 0x23a24adc30706f5 0xef43ba495f860e 0x15b42d585c692c3 0x2596133836492c7) (w 0x259e30c887f0c9e 0x25a626e84d70d51 0x1f524b5c3a90fa9 0x17843d8496d8ac2)) (q (w 0xc2418787068f63 0x25c6222850092df 0x15843b9497389d6 0x25de2b087d292eb) (w 0x1faa4bcc34b1015 0x73c456497b861e 0x258c32685490b26 0x15bc28986050b56))) (q (q (w 0x25fe01d82bc92fb 0x87c47bc8f70542 0xe3c1c486f104b6 0x8dc0a346f1858a) (w 0x115c44049818576 0x2194158488188b2 0x18cc11988489307 0x186432742338c6a)) (q (w 0xcac30086f09093 0xec11c81b88de3 0x18cc2fa82bd057e 0x23dc15f49858c6a) (w 0x131442f48f78542 0x261e2f9848890bf 0x79a4c4c1c31271 0xfba4c5c1850306)))) (q (q (q (w 0xa7c166498d894a 0x264605f8466931f 0x18ca4c9c6071091 0x82c34d49958c3a) (w 0x70c29f49978632 0x266e26986469333 0x384402499d86be 0x267e24184890982)) (q (w 0x4c00c801d0dad 0x268e2ea82ca9343 0x1b6a4d2c1c1059d 0x269e3f280130032) (w 0x1f7a1acc3590c89 0x26a62ba857b0c5a 0x17724d5c3410715 0x181c32a49ad853a))) (q (q (w 0x91c1258642935f 0x91c12586469363 0x1a2c362858c9367 0x26de11389b58aea) (w 0x91c12289a31361 0x26e633086949347 0xac292427b84f6 0x26f634586b29377)) (q (w 0x21fa4dfc2270b19 0x15e428f49c18b56 0x27162ec853e9387 0x271e123824505a1) (w 0x7a24e4c2470595 0x17724e5c1850306 0x13429f49cd8a32 0x92c1228938939f)))))) (q (q (q (q (q (w 0x19442d587da93a3 0x1084213853a93a7 0xcac194871a93ab 0x273e02589ce93af) (w 0x26fa4ecc65d0d2d 0xd0416549db880e 0x277e2d585cc93bb 0x26ea4f0c50f0a39)) (q (w 0x102c29249bb833a 0x17d431949e38812 0x102c4db49e58586 0x26fc34986ca93cf) (w 0x15dc32049bf8aea 0x174432049e98af6 0xd1c30a864493d7 0x1e2c40f87e293db))) (q (q (w 0x102c28e49ef8fbe 0x279630089e493e3 0x273a4f9c5ab0ca1 0x162429249f58a1e) (w 0x270e2ba89c293ef 0x27e62c482250c59 0x27324fdc34706e9 0x22d431649fd8c4e)) (q (w 0x27fe01f839a916b 0xdd2500c62b0a49 0x27e21a2c2ff068a 0x7a2445c5891116) (w 0x118c2ee49f98386 0x281601481e89407 0x4c00e80190da1 0x28262d58654940f)))) (q (q (q (w 0xde2505c34f06f1 0x134c3f74a0d8696 0xcac3a588f0941f 0x284626087ee91e3) (w 0x4b2509c43b09f9 0x8dc0dc8145001e 0x27fe0c589fe846f 0x268250ac4c10909)) (q (w 0xed450a49a18f1a 0x15d42bc851c942b 0x286630a8642942f 0x209250dc5b110fd) (w 0x209630083350b2e 0x287635486c90b15 0x1aaa36ac6d50b4d 0x173a50fc3c50d46))) (q (q (w 0xbfc4fd4a218b0a 0x9b4138869093f7 0x4c00c86dc9447 0x20e2512c7bb003a) (w 0x16543174a2793da 0x28ae30e86369453 0x2552460c8c10599 0x1fd44a54a2d8fea)) (q (w 0xf7a4a5c2890502 0x108c29f4a2f8752 0x70c28785591312 0x3841da84849463) (w 0x28d600a80949467 0x153a51bc4d30fcd 0x644ff4a398b5e 0x133c26286a893ff))))) (q (q (q (q (w 0x28ee19b89e4898b 0x269e3f2801d134d 0x191a51ec4b10f1d 0xa0410f4a3f8b42) (w 0x192c3f242898512 0x62c15e4a418b06 0x15fc5204a43831e 0x291625887e09483)) (q (w 0xb02412c8250fe9 0xa241c34a478bea 0x12342fb854c9493 0x293614886fa9497) (w 0x293e38183291485 0x1452460c34d1181 0x25fc15f45158b02 0x29460e181e692ff))) (q (q (w 0xe7a529c65f0909 0x183c3204a5588ba 0x22ae2d888aa94af 0x292252cc085028d) (w 0x108427e4a4991ee 0x282a52dc43b07b2 0x27441bc426f84de 0x161c28e49d18692)) (q (w 0x134427e4587874e 0x275427e4a0b8876 0x26e64dc827893ab 0xb2a52ec1d70401) (w 0xb3a52fc349038e 0x106c29d4a618392 0x27564ea8a63883e 0x29961ca839307b1)))) (q (q (q (w 0xbe052802f0145 0x68a533c4ed0905 0xc243164a698456 0x29b621883d094d7) (w 0x12041e745438a86 0x13f2240c05f085e 0x36415f4a6f8882 0x29ce04580a494e3)) (q (w 0x8be3fa8327045d 0x18ba162c6010589 0x29de2ff8a758b1e 0x29e630285ab1295) (w 0x1f253dc05707a1 0x113c22480190026 0x247e02a891e94fb 0x18d253fc5850a39))) (q (q (w 0x1fd41c44a818b2e 0x3b43f94a8391ea 0x2a1e2ad875e950b 0x2a260888053022d) (w 0x1fb2545c3310e09 0x6cc29447ed91f6 0x144c29448fb8b26 0x2a3e21c85ca951b)) (q (w 0x1d92548c22b1369 0x199c2334a93903e 0x6140c382ca8ccf 0x2a5e1698252952b) (w 0xe3c1c482f105e5 0x2a66259879685e7 0x141254dc4b30e15 0x5d42824a9d82fe)))))))) (q (q (q (q (q (q (q (w 0x141c21c83da953f 0x2a8621c850687b7 0x203a23ac4df08e9 0x2a6a407c397072a) (w 0x12843198aa38662 0xe5c2334aa58f56 0x66c3aa4aa78726 0xa241c7852305b2)) (q (w 0xe641c986350b0a 0xcc439787a50f36 0x32c3858173024a 0x17fc300876b154e) (w 0x2a9625887ab154a 0x123c553c80f0f25 0x1e5c0bf85051553 0x1e6a552c49d154a))) (q (q (w 0x148a555c5ff0ac2 0x89417d82ad137e 0x235c1bc8375048a 0x1dac233834b02ce) (w 0xe5c2ff86010f36 0xf9c1cc83930e56 0x82c3584aad8f56 0x2ac62b0851c955f)) (q (w 0xe4c2c2858f0f36 0x2ad63178ab38732 0x2ade3d584a1155a 0x128431982f90fd1) (w 0x113c2834ab98f56 0x56c0b186ef1577 0x2adc3cb849d1572 0x38424784869573)))) (q (q (q (w 0xd2c3d082cd0f26 0xa5c3bf849f157b 0x177c300876b093a 0x1eac55b87971572) (w 0x259255bcaa50efe 0x1284327864b05e2 0x183c3d785df093a 0xe5c1cc82970bba)) (q (w 0x2992250caa5156e 0x2aa428184390ac2 0x12f4385817512cb 0x1dac301879b093a) (w 0x1bba250cab70942 0x288c1bc8163089e 0x23fc33882d70eaa 0x119c55480cf0a06))) (q (q (w 0xa5414e82970ed6 0x48c0ba8abd0722 0x1cac1cb897b0e16 0xe4c00480030f46) (w 0x2adc1a5849d093e 0x48e2508aa50efe 0x18243cf855b14c9 0x140c21c880f0f26)) (q (w 0x12f438581751552 0x12f438544a1893a 0x128409148ff82ea 0x12c43cb4123956e) (w 0x48e55b81230943 0xaea504c6051411 0x2492552c2d7035e 0xbf438549258c0a))))) (q (q (q (q (w 0x28405286890276 0x1bbc047807b0cd6 0xfa427e8439012e 0x9ac00387a30e56) (w 0x9240458375044a 0xd2c1bc811902ae 0xb8c4d6409782ce 0x23c33586890143)) (q (w 0x92404b875504ee 0xdd41bc8157044a 0x1e8c395839707d2 0xd2c08c8399000e) (w 0x914557400782ce 0xa5c44782fb0bba 0x12c43d5881d0ed6 0xde41ba82f9044a))) (q (q (w 0x59c00384d30f5e 0x1e8c39583970696 0x1dfc3cb83ed0732 0xe641cb80a0800f) (w 0x25e11289be811f 0x130427487ef0f5d 0x4ee2f48ab48143 0x130453284390a05)) (q (w 0xd3447f855b0fde 0x4ec3d7879f0f56 0x123c2ef86070c12 0x92627388dc8277) (w 0x4a400980871001 0x1e6a043c7a50722 0x18342b085fd0a26 0x1304032864507be)))) (q (q (q (w 0x2dc05d8487021e 0x267c12483d1010e 0x2ee2478393072a 0x120c05b8249010d) (w 0xf7a1f4c4e91276 0x28403287ab1556 0x21c05b8487021e 0x1ebc4cf80bb0492)) (q (w 0x123c1c9839507d2 0x1daa050c13b0696 0x1ebc319895f0c02 0xbd405b87ab1276) (w 0x4ac094897b05d6 0x2840ad81750e16 0x5d409440a1891e 0x2ec48180868177))) (q (q (w 0x264424780a108ba 0x11d2050c393072e 0x9260768397072a 0xc3c3b5881d0f55) (w 0xfa61a587eb1016 0x11d61cb839508e1 0xf7c335c5670ea9 0xe4c1ca806500f2)) (q (w 0x1c0508aa69003 0x1522003c1230efe 0x13ac32840a183de 0x4c1c848dd8b62) (w 0x24624cfc445003a 0x32c15849198bfe 0x2aae0b98128954f 0xe445558801021d)))))) (q (q (q (q (q (w 0xe542b383de9557 0x18242444aaf8726 0xe641c988a0956f 0x11b426085069143) (w 0xe5c1ca87930922 0x2af619886349573 0x12cc3d5870b1566 0x123c3cb8abf8962)) (q (w 0x1bc377817b1572 0x159c1ec83df0872 0xf6a55cc393072a 0x384260810d00ca) (w 0x1244238846d02fe 0xe4c1cb83950f26 0x1c2c146886887b7 0x1e5c25884b30f56))) (q (q (w 0x119c05f83db091e 0x1d5416c8393072e 0x2a6c3cb43db9572 0xe4255cc17f02e6) (w 0x44408b80b71002 0x1ebc2da85509583 0x1824043835f078e 0x11c43c94087816e)) (q (w 0x70c3cf8513010e 0x38416682cf037a 0x2662043c397072a 0x1412561c399072a) (w 0xcc43194ac589d2 0x12cc3d5870b0bfe 0x183456287970962 0x17f422e8aaa958f)))) (q (q (q (w 0x1ebc30787ab0bfe 0x1e7c2898609158e 0x203c3c9866b1586 0x17743cd860d010e) (w 0xa9c3aa82971142 0x2b0416a82d90ed6 0x2ae41ed8399072e 0xe5c4c880070246)) (q (w 0x11244cf40078726 0x48e17982ba810f 0xa9e0d782d30575 0x17fc30c832f0c61) (w 0x23c04b42f38b3a 0x1cac1bc83750a46 0x25e1f383990726 0x268c0478225132d))) (q (q (w 0x18342ee408f86ea 0x442291c399072e 0x10bc279466b82fe 0x432279c4870912) (w 0x157c56148a180f6 0xbd4178864e8abf 0x267e13b837885eb 0x1e4a043c7a5010d)) (q (w 0x1eba555c4e912f2 0x2aae2608aab110e 0x141a55cc2970bb9 0x17c2434ac182f2) (w 0x111400c4ac38906 0xf242424ac78892 0x2b2e0b383789593 0x213c1d84acd8696))))) (q (q (q (q (w 0x2b461d8852c959f 0x112400c484d909a 0x1414285849d0856 0x1d416c820495a7) (w 0xe5c4c8810e95ab 0xc541584ad78726 0x148c556862e95b3 0x18d419b876b052e)) (q (w 0x1eac259870b1566 0x2ab655f877f0962 0x292559c2d50589 0xbac0934abf82f6) (w 0x9243d74adb802a 0x1dac3008adb1032 0xe4c42e870b0196 0x13044b24249800e))) (q (q (w 0xe542ff879b08da 0x1e5c1248175072e 0x148c55a4965955a 0x1aec33980cf052e) (w 0x24001885d097e 0x18941f683e70726 0x2ab4124812f12ca 0x1cac04783788013)) (q (w 0x2b0a047c34d0f46 0x18d2124c5e90be6 0x2ec56943ed9256 0x543d2849d1257) (w 0x1e944954965891e 0x2ad6247892b802a 0x2b0c54e813b0efd 0x123c4b28ab5093e)))) (q (q (q (w 0x1e5c00380090f26 0x4ec5614009955a 0x23843d5413b891e 0x2ad624e850492cb) (w 0x49c38582eb07d1 0x25943d78ab502ea 0x5409d87931552 0x24ca09dc49d093e)) (q (w 0x1e4a1f4c3cd03a2 0x11d607080f308ea 0x19403a8aaf0ea9 0x25962248502893f) (w 0x2ec3d28ac70a0d 0xe5423684c1002a 0x4ec495848f0f26 0x2ab43cb80070012))) (q (q (w 0xf6c56b4009872e 0x2ee24f817f08ea 0x37a09dc29715b1 0xe5608a810f05aa) (w 0x1dfa1edc4c10fe1 0x2ab43cb80090176 0xcac54b4007800e 0x2ee0d782c08013)) (q (w 0x163c3d380db0761 0x6bc294852d0826 0x5fc0ba860305ae 0x1bbc0378aae88eb) (w 0x11d424fc75502fa 0x21e00c808688eb 0x142c30d8449088a 0x24ae3d2858f0c5e))))))) (q (q (q (q (q (q (w 0x13943c989010f5d 0x1124222808709c6 0x1eac3d2850b0a0a 0x2aa423a86031256) (w 0x142c21c8a64810f 0x6bc4c882c088eb 0x156c23a849f05ae 0x180c5548393072e)) (q (w 0x21c289879f0bf2 0x1bbc0be850a810f 0x2abc532806f0872 0x1e7c2af875488eb) (w 0x21e04385690ade 0x34c151845d0179 0x13a4280449f81e2 0x1b2c47f858c8abf))) (q (q (w 0x68a1f3c3e70d02 0x10e428583e708ea 0x148428e8a650456 0xc043879b0ac2) (w 0xaa455483990726 0x21e30e82888007 0x172a1f3c58f1455 0x3cc564447584b6)) (q (w 0x43a3cfc4e70ddf 0x144c29648ff81c2 0x2ab627188629257 0x384557c065021d) (w 0xe4c1cb8990956b 0x141455587aa9323 0x14ac16c858f0efe 0x20043cd8755022e)))) (q (q (q (w 0x15842a98567006e 0x113c53287f90112 0x142c0a0823b0872 0x1c2c0ba813f120a) (w 0xe4c1cb84670196 0xc4c8876b000e 0xd341b940039552 0x139430f84a2806f)) (q (w 0x10ac2168650827f 0x1fe61a682cc885b 0xaba400c45b1585 0x186448c49918612) (w 0x113404280a694cb 0x2aae19b88349553 0x2462563c4b10f56 0x26e2564c619066e))) (q (q (w 0x2112395c7a30e56 0x7642b847a3817e 0x2b4e2d885cc9373 0x50256bc3d10905) (w 0x128256cc17301b2 0x2ac2250c7ab0006 0x2ac62c283990726 0xd0456dc16706e9)) (q (w 0xc943bf85b30c9a 0xbe4259870b0662 0x1cbc30c86070c6a 0x128400187970f4a) (w 0x25a407c80f0f26 0x22642338251055a 0x134c0b3864711d2 0xc3cb8393072e))))) (q (q (q (q (w 0x1ebc1a684a10c4a 0x18d204bcab1101e 0x1e5c04b877f1546 0x25e55884a10006) (w 0x56c40e808f0f5d 0x4bc19b80d90282 0x1dac2508625000e 0xc54c408f812e)) (q (w 0x23c56c877e901f 0x1dac2508007066e 0xc3cb8a9b012e 0x2b1c38540078f36) (w 0x1c0018797101e 0xa5c291862e8007 0x163c2ff80030ed6 0x121a001c4a1000e))) (q (q (w 0x5d4088400788b6 0x25e2c9852a811f 0x29d2250c5ff1045 0x1772291c5ff0c32) (w 0x57c4af470b8556 0x6bc06982c0901f 0x13a432548238c06 0x286e2758a1a92bf)) (q (w 0x22aa53ac30906e9 0xb3a455c3f1088a 0xf3452a4a99900e 0x29563048485090e) (w 0x2a6e0d782a10579 0x171a416c27d1059 0x18d419285af04fe 0x73c13f82049547)))) (q (q (q (w 0x2b1e22a84709563 0xf3a56ec6050a8d 0x2b7e2a4854b0c12 0x2b86205849507dd) (w 0x2b8e2d586050a9d 0xd5e1ab835d1071 0x1c22572c03f036d 0xc945154ae7866e)) (q (w 0x33419c4ae9843e 0x116c5564aeb818a 0x8f4174821e955b 0x2b82576c6330c5e) (w 0xac431680290672 0xc40fe4aef855e 0x1e5415840318076 0x181c22d8a668077))) (q (q (w 0x11040b284fc8f2b 0x2bc6247848494cf 0x19f407789a50349 0x2696348868d0cc6) (w 0x3bc167804f08e1 0x1fce26687f295e7 0x1d403c88bd0d79 0x2bd636685a6917b)) (q (w 0xdd257bc4551239 0x148257cc30f02be 0x6240c18afb8752 0x34c06d86bc8313) (w 0x1954260846e95fb 0x113c0be80a488df 0x2c062b3871e95ff 0x2c0e30384e91091)))))) (q (q (q (q (q (w 0x142a582c5fb0581 0x2c260be8b07889e 0x232a585c0ed059d 0x2a52586c5ab0c0a) (w 0xb543938b0f8696 0x24641468a489623 0x1d0c0c0832b070e 0x1c9a524cb110c02)) (q (w 0x18641a08a490696 0x21c2589ca950e9a 0xe1a58ac187030a 0x1d0c0c08a49010e) (w 0x2a52043c32b1622 0x1c9c0438a498682 0x1cfa043cb13162a 0x13043284b118aba))) (q (q (w 0x12c43a44b138b42 0xec258ac737010e 0x17cc2464b178826 0xe3258dc6551633) (w 0x6145854b1d82fe 0x12c439b4b1f830e 0x2c8e2c5862c9643 0x45c07880790d79)) (q (w 0x2c84247817f0222 0x1c9c16a80870e92 0x1af61e68afd161e 0x1bc086817b0dc9) (w 0xb3c4e580e100ca 0x1c9c16a8187030a 0x1c7c58086e5961e 0x1af61e68afd0d7a)))) (q (q (q (w 0x3644e5c4bd0e01 0x21c3a485670dca 0x13a43f8874c8dcb 0x1d2424784830982) (w 0x1af43048b15010e 0x22f657e88bc8d7b 0x17942fd86391395 0x1c9c04387490d7a)) (q (w 0x73c51c4087961e 0x272e070848c8d7b 0x21e0438b1f0e65 0x28e62a5842915bd) (w 0xb4c301831b1535 0x180c03a88bc95fb 0x81c587872705a6 0x6bc57e882d0ade))) (q (q (w 0x1c9c3a1818105a6 0x1b9438f48bd961e 0x23ac45b46e5917a 0x62245eca8311ea) (w 0x1cfc372873b0aaa 0x10c41e74087810e 0x15b410246e58a92 0x15840c4473f851a)) (q (w 0x23ae17c885a8313 0x1c8c0c181870565 0x16cc4a74a83810e 0x10ae215850a9603) (w 0x45a524ca490715 0x2c8616c8b1580f2 0x234e0c3818511a5 0xe2a592c03f0761))))) (q (q (q (q (w 0x9ac1b5872702e6 0x18d21b5c34105f2 0x163c1578b2785f2 0x60c0c381890e76) (w 0x173a0c4c0870e46 0x142239dc5950892 0x1d22594c17d089e 0xcc442741898312)) (q (w 0x7941b58a948e93 0x44403282d90e3e 0x614469848f021e 0x5e458f87330306) (w 0x1c8c0c483150e02 0xabc5878727010e 0x21c39181870306 0x1c9c1468a48830b))) (q (q (w 0x1ff439b41e5961e 0x62454180bf030a 0x1c7c588898a830b 0xe2c0f2826b14f2) (w 0x2a54157834105f2 0x60c3a18181030e 0x2c3c39380870e46 0xaba0c0c1850e9a)) (q (w 0x6040b98701062a 0x21c3918183030e 0x21e58787270312 0x1ab20c0c3990a21) (w 0xe6435741838732 0x61e2aa8942830b 0x27d20c4c5551271 0x17fc1f341e58aaa)))) (q (q (q (w 0xdae2b68ab0862b 0x2b821ccc32915b1 0x180c54d43e78aea 0x1ab616b88228a23) (w 0x1ec2357c56d0d79 0x58c13746bd8c32 0x1c061fd88aa84df 0x261238fc44514f9)) (q (w 0x88c44547238c02 0x1cce2b68aa28e4f 0x152e2a585eb0a9d 0x26222a7c2a30d59) (w 0x158c3e646ad8ab2 0x66c41847378aba 0x19c575898c8e87 0xf641ef843f0876))) (q (q (w 0x12bc1f7474d810e 0x744ff47b1894a 0x222e2b38a869047 0x2204309870b08cd) (w 0x8ac0128045136a 0x61c1ec83df080e 0x1554287851d0a42 0x23ac398470b810e)) (q (w 0x220a455c5610eda 0x91c16f80ab139e 0xb3c0f382b3055e 0x21c0e18297111e) (w 0x79c11282ae9107 0x220e0e182971106 0xa5c44180230565 0x1ab42bb88838006))))))))) (q (q (q (q (q (q (q (q (w 0x143c0e1855903d2 0x23ae0d082b291a7 0x211a49cc1c3059d 0x104c31a49438c36) (w 0x9e439589d88827 0xb84165472b810e 0x22cc29e498585be 0x262612582471167)) (q (w 0x143c4c5c3bd0a75 0x27663e88a06931b 0xcd62cb83350c69 0x27d6274848f1651) (w 0x1b6a4ffc2d714e1 0x1d9a503c0f301e2 0x3406f4a498ac6 0x116c2464a71802a))) (q (q (w 0xa7c1674a7d8c0e 0x19b40674a8381ce 0x69a543c0870cae 0x9cc2214a958446) (w 0x3c4069811084e7 0x2a8e14681fc9537 0x2ac626984cd0f7d 0x2b660b081650dc5)) (q (w 0x18142a8857f11dd 0x1474115858c91df 0x1b9a570c5d70a42 0x1bec00c8013003a) (w 0x10ae2158504961f 0x2c4607380ef150d 0x2c7e30384e90919 0x1212595c4490a0d)))) (q (q (q (w 0x1212596c05d00c2 0x190a597c05300ae 0x136c41c4b319006 0xf62599c08709aa) (w 0x101427e4b358ac2 0x23e604388f8966f 0x195a3ccc0870f31 0x21c0054657810e)) (q (w 0x196e043865a8017 0xce2440c0871101 0x21c32e4339810e 0x198e04386628cbb) (w 0x1a4a348c0870d21 0x21c3464693810e 0x198604386608d1b 0x82a344c0870d11))) (q (q (w 0x21c513420b810e 0x20e60438838944f 0x9ea511c0871445 0x21c4cb427b810e) (w 0x26fe04389be932f 0xea1abc08706ad 0x21c577403b810e 0x2bae0438aea95df)) (q (w 0x20e2043c0871349 0x1a140e549a58876 0x1240ab46858cc6 0x1974367404982aa) (w 0x66c3ac46cf8b4e 0x110437e4b398f6a 0x2cf657583ee9677 0x2cfe0d286630cfd))))) (q (q (q (q (w 0x7400980190dc1 0xce41f74b418f8e 0xdec1a18a229687 0x176429e4b4586ea) (w 0xd044054b47859e 0x71c1ae888e9693 0x2d360cd82b29697 0x7fa580cb011195)) (q (w 0x219a5a7c2050066 0x123c28548678bea 0x6344584b5182fe 0x43a5a9c54b1163) (w 0x12125aac0f3165e 0x2cfa5abca5507a2 0x2cfe15782b10052 0x2d6626d83b708d9))) (q (q (w 0xef41df8aeb0309 0x2d760558a8696b7 0x2d7e26484c30d55 0x140a5b0c24b0b4d) (w 0xc1c5534b63881e 0x269c3038a40954f 0xe945a14b658026 0x7b40378a4c96cf)) (q (w 0x2da60cd856104d6 0x2da45b5c28d0ec5 0x2db6448855096d3 0x15fc2a481bd03d5) (w 0x2c942944b6f8b02 0x2dbc2ef8b718a4e 0xa343b1856700de 0xfd41358b0f0ad2)))) (q (q (q (w 0x16042be83ff07f6 0x2dc25b4cb690fa2 0x2dbe2c0857d07ea 0x15225b4c29116d1) (w 0x159c5b54b71837a 0x2dd631a87e096e7 0x29325bbc57d0962 0x15c1e74a4d8882)) (q (w 0x2dee05f883096f3 0x1f445bec5690a91 0x2e060cd81ec96ff 0x16042bf81f70141) (w 0x152403085468143 0x2e0e2c0857f03ef 0x119a5c2c1bd0595 0x2fc4ec8b878752))) (q (q (w 0x64c15e82bb0c06 0x1d8c16581e70bb6 0xfd413581bd03e6 0x154c3bc83ff07f6) (w 0x1c6425e87e09713 0x4342fe80d90c02 0xf3402b805f08c2 0x545c18b890aa2)) (q (w 0x16041ff857f0b06 0xf6202fc7790682 0xea425887c71542 0x180c30089d90fc2) (w 0xf3c23c84770bfa 0xffc1fd83f50b06 0x11861da85530b02 0x12c43e3890907b1)))))) (q (q (q (q (q (w 0x27641d486010fc2 0xfec1fa83ff0c06 0x1a7a23bc553076a 0x25fc15f85fd016a) (w 0x224205ac5810b06 0x15fc23b855103e6 0x224223bc5810432 0x11dc2a48479851a)) (q (w 0xe042c082190afe 0x154223bcb690ef2 0x16042bf854908c2 0x2d410c847708f2) (w 0xdfc1be838100be 0xd9a02fcb690ef2 0x87410c805f0c0a 0x2d625e871880bf))) (q (q (w 0x87410c863b06cd 0xf345c2855088c3 0x1eea23bc5810afe 0x130423b8479950a) (w 0xa541a084611482 0x2db2230c05f0bde 0x43408b80a108fa 0x8642bf80db0576)) (q (w 0xdf42f789170b02 0x17c15184610d3e 0xdfc1c08b690ef2 0x22441e7855088ef) (w 0x11dc06d82bb0142 0x17bc15184610d3e 0x15fc5b4877900be 0xdfc2c083fb0432)))) (q (q (q (w 0x17bc4bf405f86fa 0x192c1b340a18bbe 0x28457b8a2508f6 0x36c086811701c2) (w 0x8642bf8583122e 0xffc1fd83f5043a 0x11861be8b768143 0x160c23bc6010c61)) (q (w 0x11845a0447b8afa 0xffc1fd83f5091e 0x17bc31c80b488c3 0x2d606c80b488fb) (w 0xb2a4bfc4c11509 0x183c2ee86430a6a 0x14d44bf8a408a6b 0xafc14a84550682))) (q (q (w 0x1f641bf847d016a 0x1f8423087bb00be 0xb2a23ec37d08f6 0x7d446845358386) (w 0x2d415d81b915ee 0x11843dd847d0c06 0x17c3ec80a10426 0x11ec3f0837f0702)) (q (w 0x7d40dc446186fa 0x84c05a82bb022e 0x1f6423d87e10142 0xe041be846100be) (w 0x2e434f41f586fe 0x2d45448111057e 0x1f8405081f50c06 0xe041be846108f6))))) (q (q (q (q (w 0x28602f87d906fe 0x14d205ac1c303d5 0x2dac1a080b9852e 0x2843bc805f0fb2) (w 0x286070880880bf 0x12320fac55d16d5 0x134c5a0437d8bca 0x1fbc26c88f88703)) (q (w 0x64c47944618c86 0x16042be81ed07c6 0x9ac03780b488fb 0xfec1488b0f0ec6) (w 0x7d60fa83f507fe 0x194430384c108f1 0x11e62bf85830c9a 0x70c468c35f05a1))) (q (q (w 0x12c45a048f381c2 0x1f84478847a9543 0xa340fa4b698432 0x2dae302864c83eb) (w 0x224236ac6930da9 0x1bc5c04b6d9706 0xfd42a9856913b2 0x14a25bbc3ff07f6)) (q (w 0x66c2a487d10bbe 0x7ac0f681bd0326 0x15f41358b7300de 0xa343b18291161e) (w 0xffc2c081f50fb2 0x2e062bf83f507f6 0x2e0e2948ae50a4d 0x2c3a5b6cb6d0a91)))) (q (q (q (w 0xfd4135829116ee 0x7d43ec83ff07f6 0x2e061468b810ec6 0x160c4088b6b0fc9) (w 0x36c34f4b858afe 0x2e143dd4b8981a6 0x7d43ec805f80be 0x24342408504970b)) (q (w 0x123c0bf8a9b073a 0x1de416a8b850e8e 0x15a45b74b859702 0xf641d487d10c06) (w 0xed45c287c7149a 0x1f645b98b810ef2 0xf3402f4a4d83ea 0x17e0fa87d9149a))) (q (q (w 0x246a478c4bd11e1 0x18e438c88f1097a 0x8642c185df0bde 0xea43e848f18afa) (w 0x1c6425e8b689237 0x2e043bc80d9149b 0x4341c182ba96e7 0x1d8c0f3819316e6)) (q (w 0x224402e80550aa6 0x15442a381bd03e6 0x2e043bc82d511e2 0x9ac2c082190afe) (w 0x17e02f81f50fb2 0x21ea0fac05d11f9 0xbe4161438382be 0x113c2e248f186e6))))))) (q (q (q (q (q (q (w 0x182440887ba91fb 0x15fc47e4b738fca 0x84c14988fd8afa 0x1f925c0c05f0432) (w 0x2e043e3826b10fa 0x2db25c0c05f0f1a 0x16042bf8b810c0a 0x11ec3f04b6d8432)) (q (w 0x256c17c830f0ef2 0x17c3c6826b06f6 0x256e02f878d02be 0x101424a841d1685) (w 0x11b423883d90156 0x15cc22a83a908ce 0x2b44fe4b818f4a 0x12b425d86aa970b))) (q (q (w 0x1e942b9865d150e 0x23bc1a687e49717 0x39c14f81bd059a 0x8743a382131506) (w 0xc243f04b8d8b02 0x2e2c5c7c76d1156 0x2e0423383b7171a 0x1b403383a908aa)) (q (w 0x123c25887c69717 0x364423810f0fc2 0x160c4ad871902e2 0x86402f82130526) (w 0x1740cd8779171b 0x15440de889103ce 0x1945c587bb0c12 0x154c13585810afe)))) (q (q (q (w 0x2db42b487d10f1a 0x2e2e3b1821900be 0x119c1a680bf11e1 0x22042ef85ef0fca) (w 0x10142a888ef0ef2 0x64c0ce819b0836 0xf7c1f181bd0382 0x15fc5c581eb03da)) (q (w 0x16042b9821d0e8e 0x1e342a9826b0f4a 0x15a43e883a90ec6 0x23be02f821316da) (w 0x120414f87f91481 0x256c5c68a8716ba 0x15143c687a508ce 0x1b45c087bb00ca))) (q (q (w 0x1d8c1d483df00ce 0x15a43e888ef076a 0x1de45b6855300be 0x21c44fa87e48903) (w 0x148421d81dd0f8e 0x15cc2ed85d71102 0x1b403383a90f4a 0x15145c784808a8b)) (q (w 0x1b42028b810f76 0xed41ef83d900ce 0x154c14983a911de 0x2db42b487d10f1a) (w 0x1d8c10c805f0426 0x1bea2a2c56d0903 0xb2a477c16f051e 0x35434f48f1918e))))) (q (q (q (q (w 0xc3c15d871901ba 0x1f841a0837305f2 0x160c302887f0caa 0x17c3c6826b0afe) (w 0x12040f781f103a2 0xde40a682d081ab 0x3543f2834d11e2 0x17c3c6826b037a)) (q (w 0x15243028b7281ab 0x3562c0857f01aa 0x1f842a485df0c6d 0x223c17c8309037a) (w 0x15f42bf858306e6 0x17c3c6826b0b02 0x1f94302865481bb 0x15fc2c18341069a))) (q (q (w 0x35406e877892b7 0x15b402f878d12b6 0xd3442140d58902 0x15142a486050fca) (w 0x15fc03083cd0f76 0x130402f878d0b02 0x1f1a06ec3b501aa 0x35413584e9159a)) (q (w 0x23c2421c05f0f1a 0x210c4adc7e5069a 0x354260805f0f1a 0x15fc2c08549037a) (w 0x3741e785450c12 0x15142a540dd87f6 0x2b744ad45458afe 0x15fc2a281bd03e6)))) (q (q (q (w 0x120402f878d0b02 0x35606e80d50982 0x37602f83530f19 0xd0406e864d0fc9) (w 0x2dd206ec57f0b06 0x3741b982f90612 0x17c3c6826b0afa 0x7ce477837881bb)) (q (w 0x1e32072c0e50671 0x151602f848191c2 0x11ba235c46b05a1 0x15fc2c1836501da) (w 0x1f9402f821d0432 0x180422a87e10a8a 0xa40d1446f8ef2 0x8a4116851e8a8b))) (q (q (w 0xa3c0b186fa9087 0x1e34135834b06f2 0x2a6c34f48ef80be 0x181c4af495b80ea) (w 0x1a4a4afc57f0b06 0x80a5b6c2fb060a 0x2b5a5b9c079035a 0x27144384b759586)) (q (w 0xd045654b8b8386 0x2e3602f878d04d6 0x2b323f6c3bd0fd9 0xa4c47e87c704d6) (w 0x1e3410c821311de 0x70c3f6429380be 0x194430384c10f76 0x2e342bf85830c9a)))))) (q (q (q (q (q (w 0xa4c2a980d50fb2 0x1eec1de88a48fdb 0x193432886070982 0x3543ec857f0b06) (w 0x22941a081f2914b 0x1d8c02f878d04d6 0x34434f41f38fda 0x229618787188fdb)) (q (w 0xb2a477c56f0525 0x1f6447ec1c3138a 0x17c3c6834b01aa 0x1f644af87bb077a) (w 0x154c477876301aa 0x23be0f987c70526 0x2e024e2c0d50ae1 0x247402583df00d6))) (q (q (w 0x1bec1de88c50752 0x154c4e28455051e 0x1f1c4af87bb0526 0x1f4406a87d903e6) (w 0x56c1bc406b91de 0x23be26088f083e7 0x13044e2c1c311e1 0xa3c24785090ec6)) (q (w 0x58c3e386fb0b86 0x9ac1bc887d02b6 0xd3406a87d90526 0x17c3c6806b0fca) (w 0x122453d810e8b87 0x36409b871894f7 0xde41b982f9057e 0x11bc02f878d04d6)))) (q (q (q (w 0xa4c0fd80dd0ef2 0x3542e1860b0f76 0x1e3403587e5069a 0x11ac47840dd80be) (w 0x1d8c0e1834d1716 0xa4c2a980dd03f7 0x17c3c680d50fb2 0x170c3dd806b0fca)) (q (w 0xa4c2a981fa81bb 0x17c3c680d50fb2 0x170c3dd806b0fca 0x11ae0b1837a83f7) (w 0x1bec02f878d04d6 0x221a237c1fb051e 0x1f8417f85871666 0x11bc17c88430c62))) (q (q (w 0x1f44287898d0b4a 0x15f42b985830ade 0x1eec06a87d90f4a 0x7ec06e85e70b86) (w 0x17c3c682930aa6 0x1f8202fc06b0fca 0x183c316406b88ee 0x15f42bf85c681ab)) (q (w 0x64c15a40dd80be 0x160c2be862e83f7 0x11be19487188527 0xaba23bc4d30fc9) (w 0xbe415845c38336 0x1484534851c8bcf 0x18c614c82ae8c17 0x1b124c6c29d0595))))) (q (q (q (q (w 0x198c5114a698cc2 0x26f64de84429667 0x2e060ce83ad0a41 0xf0e0e283c3030d) (w 0x28621d3c3a713e1 0xcdc31b49f1868e 0x28662be85830c02 0x19725c6c4b30e31)) (q (w 0xb3c5c7c68d0382 0x2e4e02783389723 0x2e560e586890d05 0x2e5e1a883470d21) (w 0xbe437d816906e9 0x15fc2e5847b089e 0x286438c805f0afa 0x2da43f0878d06a6))) (q (q (w 0xf7a240c48102d3 0x19448dc5691236 0x36c448810f0a92 0x1f643048a55079a) (w 0x1d1c2bf81d91716 0x12141da85810432 0x123c3c688870982 0x1d1e0b484810f76)) (q (w 0xb5c08a890d12b5 0x1eec24787470ec6 0x70436747478902 0xb3414f87a511e6) (w 0xd3407082d104a2 0x3cc078869f0042 0x1d8c16b8b148d9f 0x3c45c4869f0d9e)))) (q (q (q (w 0x221c213874701e6 0x183c3c6834d0c86 0x12043dd848f02d2 0x5d445288e88903) (w 0x5a43c6848102b6 0xb541b3838c82d3 0x87410c816902fe 0x1f620b4c63b00be)) (q (w 0x1bc5bb83e1077a 0x10e422786fb04ee 0x15f42bf85c70b96 0x14e4385448180be) (w 0x2d641d4898b118a 0x1f4422a87d90a1e 0x171c3b1856f0ada 0x15f42b9857f0902))) (q (q (w 0x5a43bc805f0f4a 0x11f2240c7c70f1a 0x2ddc03785710bfe 0x1e8a23ec76304ee) (w 0x177c2f28a7b05f2 0x5d4149856d0c6a 0x1bec553871908fa 0x171c2e58439089e)) (q (w 0xa5c1a682cd01c2 0x1f8424087bb091e 0x17c2be83fb0afe 0x1f1c0b487790f1a) (w 0x11f604481468527 0x109c1f3804b15d5 0x221c42282cd0c86 0x18b414b834d1132)))))))) (q (q (q (q (q (q (q (w 0x1e34149860f0612 0x1f1c0b487790f4a 0x5a442287788527 0xbe41b3838a8903) (w 0x2af438c80cb0902 0x17c2be821d0432 0x5fc0b487790c76 0x5a448087e082d3)) (q (w 0x1b3e2478a9c8903 0x1b3a385c35f0171 0x1f8424087bb07b6 0x5a63e3829302d2) (w 0x87410c836508f1 0xea454783e28527 0x1e434f854f0fa2 0x15f42bf806500ea))) (q (q (w 0xa4c3f2447980be 0xca4526429382d2 0x5fc02f82d5071e 0x1e32149c7c70526) (w 0x1206149877912f2 0x2dac3ec81c31615 0xa5c2bf85831692 0xb645a4838c8e8f)) (q (w 0x12040bf87470ec6 0x1f1c02f82930ef2 0x1eea149c1690fca 0x5a43f2829312be) (w 0x88c15741698f8e 0x3762a980dc8527 0x174429e416982d2 0x1d1e20f88388903)))) (q (q (q (w 0x133407688070f41 0x1f1e07687f28f47 0x76c44747e182d2 0x59c0b447f386e6) (w 0x201e3c6834b06ea 0xfd408680350761 0x5ac2378384914b 0xb540b4805f02b6)) (q (w 0x11be54784fc82d7 0x17c2be857f02d6 0xca45c6416b82d2 0x5ac37d817b070a) (w 0xb540b5c16900be 0xd6c0a58b90918b 0x1e942b980c506aa 0x23ce3bc8763052e))) (q (q (w 0x17c2be857f0b95 0x5a447984fd0872 0x6640ca8341118a 0x1de414b8845055e) (w 0x1d8c4038341118a 0xb641a0816a918b 0x1bea0b5c807118a 0x434479c07b14ce)) (q (w 0x2fc0b4815b12b7 0x1bec0bd88a092bf 0x5a44af84fd0882 0x7f2450c0bf05b2) (w 0xb3c34f81bd00f2 0x17c07080f301e2 0x211415781931142 0xb643f087bb052e))))) (q (q (q (q (w 0x5ac3bc8807118a 0x15241da891a82d7 0x70c3ec86090aa2 0x1eec2c0857f037a) (w 0x12c45b448a18fc2 0x2e32462c80702d2 0x2dfa48dc16902e6 0x6f43ec819b0c12)) (q (w 0xa5c44780b9055e 0x1f843dd85810afe 0x23143bc876302d6 0x64c47981fc92bf) (w 0xa5c44782af037a 0x1de40b5816900be 0x201c4af82d9118a 0x160c258806a82d7))) (q (q (w 0x5ac17c81690afa 0x6ea403c77900d7 0x91441c48c58ade 0x2cdc1bc84a50876) (w 0x5a43d2857309fa 0xc141a5888f02ce 0x201c0b4816b05f6 0x17c4d548078f1a)) (q (w 0x201c48d816b05f2 0xed4232874c91e7 0x77430485511062 0x2e40de88a10fb2) (w 0x15cc2bf88f3111e 0x1f843dd87a50b02 0x15ce035877902d2 0x66c287888303d1)))) (q (q (q (w 0x15ce2b987628e9b 0x1d434f80d11719 0xc4418819303fa 0x256c0b4805f017e) (w 0xe141a0888f037a 0x5a416c805f1236 0x1ac3bc816b05f2 0xe123d2c8070ae6)) (q (w 0x17c16683411236 0x15cc16c816b05f2 0x1e9414b80e1100e 0x11da035c06b0ef2) (w 0x117415185fd0c0e 0x1eec0b485810b06 0x1de20b5c06b0fc2 0x11ee0b48a4508f6))) (q (q (w 0x1ac17c84f906e9 0x4322b9c34b02d2 0x228403281df03e6 0x15cc23d47a58696) (w 0x35c3f6447b8f1a 0x1fb60b7899e8ae7 0x15cc30483cd0aa1 0x2e40de87a50fb2)) (q (w 0x1c6416d834b111e 0x1e3423d82a90966 0x1f843dd85810afe 0x123223dc1690ec6) (w 0x17bc2fd869f00ae 0x6e430182bf02d6 0x36408682bb122e 0x1eec10981730652)))))) (q (q (q (q (q (w 0xb5403584c10fc2 0x15fc2c189ae82d7 0x1ac26087e10f76 0x1ac0b484770427) (w 0x5ac5c6816888ef 0x134c520416b88f6 0xd0405c87d90c12 0x1ac26087e10f76)) (q (w 0x1de43b1847702d2 0xd94109416b82d6 0x87410c84d30fca 0x432109c16900d6) (w 0xb640b980d908f2 0x223a10cc16b0426 0xe140fe8341037a 0xac441882f90326))) (q (q (w 0x2fc2b98075052e 0x17e0b982d900be 0x177c5b781f90a5d 0xed41d4848d0fa2) (w 0x110422e83e107c6 0x1ec03a86fb0d3e 0x2294086806500f2 0x5cc10c877900be)) (q (w 0x1f843dd85810afa 0xb640b4806b0982 0x5a45c6816b0426 0x1a7c2608b6480bf) (w 0xfd41fd80f301e2 0x5a403584d307fe 0x17e3f087bb00be 0x17a035c0cd0cb9)))) (q (q (q (w 0xf9c28e405f81ba 0x5a619b863281bb 0x295a0b5c4990bb9 0x136c23681f98846) (w 0x1a9c35c84be8427 0x8761f584be8433 0x18b21f3c4ab07dd 0x15dc5a143f58b12)) (q (w 0xfee0e186ad1506 0x1a2a1ffc32b15cd 0x13c0f444778842 0x11ee195872288f3) (w 0x1f522b9c6b7097d 0x1844591457d9556 0x12ac34588390d8a 0x1606308862c8aff))) (q (q (w 0x15ce345857f0ae5 0x1e422c1c34d0c85 0x1e1c384878f1592 0x185e30b85dc8d3f) (w 0x7a2353c4b907dd 0x1ae60e180b5152a 0x1bee3f3857d0e39 0x1c660f48a9503d5)) (q (w 0x15d42bd8a6b0f15 0xc5c105869a8ec7 0x1a6e365858c8417 0x1a9a3bccabb0dd5) (w 0x2af226ac4d509b6 0xc341fa46a78b1e 0x39607283ee87eb 0xb5406c83291301))))) (q (q (q (q (w 0x152e51f854a8f1b 0x1dec3be85230ee5 0x20e417f85728f4b 0xbfc2c045738956) (w 0xeac1db8b428b03 0x1f46195838e8f77 0x1c4a3ecc2e30bb9 0x1f8630c8523108e)) (q (w 0x1c723c6c1730f19 0x1f963c6871b103e 0x2d0a403c78d0e25 0x220e06484ad0976) (w 0x7b2450c0231409 0xf8a452c0230052 0x1e1428388f38872 0x256e4de83e29237))) (q (q (w 0x15e42ee495f876e 0x5fc3e849818af6 0xc1415a47d185aa 0x18541ac49ab832a) (w 0x22ae1d488aa86b3 0x66c14b81950a61 0x185416f86448a63 0x16ac2898adc940b)) (q (w 0x17fc49e4a198ad2 0x1adc1db868a927b 0x60251fc409097e 0xedc1de8a418d52) (w 0x28fc31485dd148b 0x1aa430b4a4d8812 0x1aaa30bc3b7148a 0x18c253dc4b90956)))) (q (q (q (w 0xf9410e46318606 0x52c0a482e6843b 0x1eec0c0816a8293 0x20c4233819b0812) (w 0xef422a82971302 0x223c0ee83e2951f 0x126417186be952b 0x3340cc883085c7)) (q (w 0x10141728a949593 0x119424c84bf0d7e 0xaba54ac0cb0d76 0x29ec14b8a9505c6) (w 0xa5c4c08b5b0bba 0x1f22171c3b708aa 0xede3e58771103e 0xb9616582e50bb9))) (q (q (w 0x1e1a4f7c9ef0eed 0xac254ac78f0a46 0x1eec14d86170fb2 0xaea14dc455148a) (w 0xefc14d461785aa 0xbe40fd89448537 0x1eea0fdc58f106a 0x11e23ecc3a5077e)) (q (w 0x11e60758471008e 0x7aa075c0eb08e1 0x39c32b4a4580ca 0x12fc51f86b708e2) (w 0x39c05946b78812 0x109c2a081808167 0x2a3c1f781bf0bba 0xce429880870d62))))))) (q (q (q (q (q (q (w 0x4cc059800b0cc6 0x2bcc4c08ac90602 0x102414b82b1092a 0x20c40ca845508ce) (w 0xa6c07384708017 0x1adc2658b5f0cba 0x119c24a84090016 0xa5c57989811592)) (q (w 0xb8c238400b88aa 0x1974575845501da 0x2a1400584df018a 0x115414b8af31592) (w 0x16ac5b5400b8006 0x2a14266800a810f 0x278c24a84be8017 0x2bac35d80cb0336))) (q (q (w 0x13243d8429b8006 0x66c4188aeb0536 0xa5c4c08af30016 0x2e542800308aa) (w 0x6142a081dd07c1 0x144c2d58b7c8537 0x19c1ef42e38c0a 0x9b42bf44bf877e)) (q (w 0x53c1bd457f8972 0x15fe2bf814f86e6 0x107421383390535 0x177423880e501ce) (w 0x12c425c8629149a 0x119c41884950562 0x2bcc4c08ac9097a 0x1502072c455052e)))) (q (q (q (w 0x137453d429b8386 0x31432e89810d63 0x115414b8af301ca 0x2c5428ac90006) (w 0x2254123888e81cb 0xc4c3318691037e 0x20c415780c50606 0x260457980e50336)) (q (w 0x115400582971592 0x46c059400b8006 0x3ae1df80ea81cb 0x1074238804307c1) (w 0x12c238411b8842 0x19fc1df80670e32 0x46e000811b0d52 0x86406184bf1105))) (q (q (w 0x46c5a144bf88ca 0x149a35bc4d709ba 0x30c4414a3f8be2 0x11c414f87ba8187) (w 0x1eee22a80ed0f42 0x39635b829f01c9 0x1f8a31fc63f0bb9 0x29363eb87cf05c6)) (q (w 0x6f40e081c30f76 0x119c20484951192 0x392547c4df08aa 0x2a3c4f782190756) (w 0x102424a84df09ba 0x21fa072c45508ce 0x27be44286050b6e 0x263a573c5690a4d))))) (q (q (q (q (w 0x27bc3c4498f81ce 0x180440f88190e52 0x18fc4c7472980be 0xeac19c463f853e) (w 0x18fe22a81810c7e 0xce4016802703d1 0xc07240279506 0x1df4171877481cb)) (q (w 0x1f8437d49ef8ee6 0x70c4f78a4d0186 0xc46481bd0382 0x12ec19887068df7) (w 0x17fc30c84bf0c66 0x1ddc3b9877d0ed2 0x5fc5594a4d8006 0x2ace3a787cb0f22))) (q (q (w 0xb540bf822f0711 0x17bc4244b0b80be 0xcac16a87f5057e 0x1f0439c878505e6) (w 0x2c2a58ac05f0c02 0x2c8e3a2878b0656 0x12fc40f84bb0d3d 0x29345598b151646)) (q (w 0x2fc26080030df6 0x135c26e84df01ca 0x70c17187da8d3f 0x293646486fb837a) (w 0x12ec4eb8a4f1615 0x29343c782d5097e 0x1f4c3e4890b0c06 0x135c34f87df0ef6)))) (q (q (q (w 0x2fc001846909ba 0x4d41ba44bf81ca 0x2c25f469f8272 0x2acc3be490b950a) (w 0x270630289c0949b 0x17fc559c51315cd 0x122e3b987750916 0x87a3fac05f0fe9)) (q (w 0x17c192421f80be 0xcce02f8332864b 0xc7245bc05f116d 0x17c4a7431d80be) (w 0x221602f8884929f 0x1bc2009c05f0025 0x17c11946f180be 0x6602f80188467))) (q (q (w 0x252a00ec05f0039 0x17c516494b80be 0x8be02f822e945b 0xa2238fc05f0e3d) (w 0x17c45e428980be 0x209602f8824917b 0x48a53cc05f14f1 0x17c576412380be)) (q (w 0x20b602f882c95cf 0x2ba2399c05f0e65 0x17c4114ae980be 0x2bb602f8b529047) (w 0x2c02458c05f1161 0x1894485405f80be 0xb9614e82e49603 0x2c5654188a1019d)))))) (q (q (q (q (q (w 0x2c0654284cd1601 0x27063f189c10fad 0x1cf43a782e30e81 0xb8c3c44b23831a) (w 0x2d4e3c387911687 0x1f045acc2e30f85 0xe3412e88b696b7 0x194416a817f1616)) (q (w 0xe225b2cb5b16bf 0x1c7416a817f0652 0xd045918b650f96 0x26b25b2c0bf131e) (w 0x9cc1f149ad8c22 0x2d4a139c023114a 0x9cc06789ef16ca 0x6f40df89ad0d22))) (q (q (w 0x19bc0c186b3162a 0x12e453d89690d16 0x137c26e84bf097a 0x1f1c26080030016) (w 0x2a1422a8465092a 0x12f431c87168307 0x1f7c3c582950c06 0x60c3bb89810f9e)) (q (w 0x60e580800b08aa 0x9ce0b9817f0e21 0x9cc25fc22f16bd 0x1154076891c8d67) (w 0x4320c1c183123b 0x70c5a148d591aa 0x13741f78027037a 0x12e408d87870f22)))) (q (q (q (w 0x119c3c58b010f1e 0x2a140058183092a 0x18fa4f7c4550006 0x135435480270386) (w 0x12e408d89ef09b6 0x1e2c3c78467092a 0xc0058a8508aa 0x263a26ac1831602)) (q (w 0x54614f80b302a2 0x1aca31fc0030fb1 0x1f143f1871701b2 0x3b423881510c7e) (w 0xb544038603149e 0x119c25884d50982 0x12f40ec8a85092a 0x1c3226ac18308aa))) (q (q (w 0x54435b463f8026 0x12e426a87770756 0xc005845508ce 0x3920a8c183150a) (w 0x2c5428151099a 0x180c31c40e58306 0x2a1426f80e482a3 0x15fc138814e81cb)) (q (w 0x79c29b8180829f 0x18a451181a70bba 0x19f40a782ff061a 0x11c42108a7b0d52) (w 0x11545438b5d015a 0x125407280030016 0x15ca0a7c4b9150a 0x2294136827109ba))))) (q (q (q (q (w 0x60e4bd80e48303 0x3940a781c11191 0x60c25c81810306 0x1f1c0728003150a) (w 0x2cac55d847c829f 0x1c5c0d981b502ea 0x180c25e82f90586 0x1f3c3e289a9052a)) (q (w 0x11540a787771302 0x2c0454284c10016 0x1a420a7c7c7017e 0x53c54741818692) (w 0x3960728a850006 0x53e07284b31215 0x1f9c0c1c6fb0fa5 0x119c08d8026834f))) (q (q (w 0x1ec433981a7162a 0x132c261814f095e 0x3943ef890b0992 0x2c54284551602) (w 0x1e3438840278006 0x1de2072c7710f0a 0xd5441c411b90a6 0x53c0cb89f6829f)) (q (w 0x11c40df84210752 0x11540738a83131e 0x125401384b90006 0x197435840e7950a) (w 0xc22a8479034f 0x9c1d680e7150a 0x2a1400181a688fb 0x69e01383ad01ce)))) (q (q (q (w 0xb44210835b029d 0x69c07781c108e2 0xc22a847d032e 0x2a1424a80270972) (w 0xc0a7879c81df 0x22840df84dd0972 0x11e42c485d9150e 0xc00585250a42)) (q (w 0x119c0738a85092a 0x69e013845501de 0x33c23884770cd9 0x119c0d380291622) (w 0x115424a80e701de 0x12e4001800b150a 0x17643d040e7897a 0x69e1d48a1681df))) (q (w 0x1bc2073c02701ce 0x11de19586011486 0x119a1dbc3b70f09 0x11c432983bf0186) (w 0xb5423d80ed09ba 0x145c00184550fca 0x7640738027150a 0x8f3)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,9076798003793396162710),(4,1139516820744904864),(5,57180443549737),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,57181316243497),(23,7674638256168252850309),(24,6789194545579406041221),(27,69823350931504),(29,2150098844208105591415719610859524),(36,423372451980984327),(47,77078356160925530878091426),(53,14647012061239258005510),(67,140204511649982),(71,8302007711854417330324),(75,1044961020786090148),(79,936835043887792261),(80,10133946421),(89,3210102791484442050579),(90,468430989316923400),(92,56629010014249),(93,73752924434039987816964244),(97,3911061060683189886982),(106,69827377856572),(110,1010190507854863992561076830274),(114,68917036616036403089145884),(115,68726456770601),(117,5839142919),(119,6644490305),(141,68010268518392331898355728),(145,58337607600939420448153748),(157,68723033743380),(159,1148541614736162970),(164,4501275802401721557015),(167,262470492037476332793527386156),(168,1031430429688086685),(180,1139548161054253213),(181,53882177339442),(192,14905446628856175214636),(193,9408974452874400833575),(194,224307217989731),(195,56631627399206),(196,60480052568102),(209,10773132750418941878276),(210,10773348923201055662084),(211,7181500517),(219,810742502202318980),(220,1026915284316102788),(221,1026919682631049348),(229,10847144907794660253702),(234,105014636109975),(235,126455515504774),(242,56631627014151),(249,88515048620080),(250,972878685790273671),(251,9076870068535266394247),(252,572025878461669447),(253,1139536612959887380),(261,307041168638452088749129302044),(265,572025877991931983),(268,307041169819174324852864073756),(270,1567320846488952860),(271,102266259734690),(279,631407757753825344061393076372),(281,9335151482972084224162),(283,4624929188316085767854326434472084),(292,1130525566757953671),(295,3355828239),(297,869298094524932256),(311,4362461201),(313,106113677393948),(317,32038895664264827462058000),(324,106115355779234),(329,270245118056210477),(333,495453140528185385),(339,8449478083853298245780),(349,846777897163456660),(354,76471679362599595298521236),(369,140203236565158),(370,53881573171238),(377,1148557008569901229),(378,1148553159809392795),(394,139103590383803),(398,869298643609600157),(402,1139514621251829917),(409,851279847053607069),(410,16980025517),(412,1842008532686258180),(413,76473007636265341965115548),(418,68723839295520),(427,314468809833471633322033012780),(428,8523595835),(437,1040432680737775752),(446,9076901588234025877654),(448,8265123243004034801759),(449,69823350833181),(456,80273342496835),(458,534848433545741432216198643844),(460,106115020071066),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(467,57181383442509),(472,13691822212),(473,15302434948),(475,8264708866751091703860),(481,463926292795170823),(482,12027736550504854511622),(487,117661570228358),(488,126457663250566),(489,126458200121478),(493,14966317181),(499,15053106172379766816834),(500,1040457422433755271),(502,9335065929974206136480),(503,15053020595190753755202),(505,923326993851793540),(506,563017030409134125),(507,932334193106534532),(509,17115859191956264768328787596886982660),(510,986377388634980484),(511,1139514621720789020),(512,119860593524899),(521,139101979844796),(533,123709555335328),(534,140201759989950),(559,1126021967331434643),(560,2576175541549621358745259415650348),(565,35738154827793),(567,8781713125361339580448),(570,1071986467646464175),(571,76472970675218802156044448),(572,58337349085272374682247209),(576,554003234286264358),(578,999917878962077846),(581,76471790025018298937933876),(591,118209647952019),(592,1139538264443338948),(607,5172571589051358639816472878383252),(610,122408425186410819356295234),(633,628947897160002727845331353750),(639,74357239909522245437104278),(648,8449455565305607004329),(650,15436906723),(657,17114833125),(661,1062977070777794724),(664,21103644531929143125007023640412209156),(666,56629009989673),(673,131407277514886),(674,10773132750418941878293),(677,70126220825214540153864254),(679,125906229469331),(687,1148541614534877392),(702,9372085499666516394084),(704,68726725025851),(705,69827176546369),(707,563007134804754509),(709,1639370194458083372),(710,1639378441399271468),(719,1135037413527748780),(723,1648378493358686254),(724,1648386740299874350),(737,454896551270432809),(755,103907406004244),(773,722988418740655753939327975428),(779,869298094323564692),(785,74357940935341591244529842),(792,68723436593188),(794,16980476092),(796,1098984424098644125),(799,65894058146388948185825332),(808,140203706269886),(809,138553766936645),(811,1751936540138848260),(812,138548935098465),(813,1769950938648330244),(814,1787965337157812228),(815,10133946406),(816,1751958533056086060),(817,1823994134176776196),(818,7748447747163028619411),(819,486445941139210260),(821,8302007716804031594644),(823,3252501),(824,3318037),(826,3318043),(827,3350811),(829,3219749),(830,3252517),(832,3350821),(834,252559716987521837668862312452),(835,3350823),(836,1769972931565568044),(837,14352044320389790793794),(838,1783483730447679532),(839,14499618272979467206722),(840,1819512527466643500),(841,1842030525603495980),(844,3350833),(845,1837536825003573292),(846,3350845),(847,35738288889877),(849,3252551),(851,139103590424733),(852,14942340130748496445506),(853,14610298737421724516418),(854,60480052568105),(855,1108012515215138985),(860,722988418814451728636589441028),(862,77078282130749907755303060),(863,15053110685878018850874),(864,80273342496875),(865,756685010740740136),(871,123709958054081),(872,1026900988382969956),(874,33551602663459632861003820),(875,864771401797632064),(876,1134987379439861884),(877,1143994578694602878),(878,963850593599782998),(879,1035908187637710950),(880,1008886589873487968),(882,609136625549358436973200851078),(883,657604719426961424),(887,999917878962151559),(893,9408974510600371904551),(896,9408974512256620175567),(901,69825901010985),(902,810728206269186100),(908,722988418703555085364703068164),(911,1013429776952918153),(913,9335079425378516115624),(915,563007134804353069),(916,9408979010355534282816),(917,1176501089039917271056484411686916),(918,54429382639636),(920,3984965149812410720297),(921,9335115477814028288157),(923,126459138875433),(925,1139538264174731440),(927,8523265057948307865736),(929,55528894308372),(931,2251609936497483573855380341899308),(932,139101979811997),(934,32040371606481295229919270),(939,3837377668281373466660),(945,105561505751093),(950,3837377668281373466665),(960,1134992872366907445),(970,1148538315999994054),(972,2150098844208105591415721020260358),(974,5838979122),(975,1013428677844263047),(976,5839003698),(977,6510272577),(978,810717210481557556),(979,623990997887383082222459519124),(980,1071984270032773325),(982,8523538485),(984,1837526928593633346),(989,262470492369517727769768239110),(995,794711),(1000,1139534413736353968),(1004,32039855025573145724076050),(1008,1148557005347913756),(1012,4362567712),(1013,4362567709),(1014,436884902143926289),(1015,69827377741886),(1016,8523849822),(1017,2398355985748044619813),(1018,1148524020670759074),(1019,69825297276990),(1020,69823350849558),(1021,468430990793293846),(1022,8523849825),(1023,140203706269907),(1024,9076798003793396162695),(1025,8254898198),(1026,69825297104918),(1028,4161183766),(1029,5838979125),(1030,9408839395470833500310),(1031,69823350874141),(1032,1040471),(1033,139104798802156),(1034,101709120962600),(1035,495453140528439366),(1036,140204713083068),(1037,13540387581146570522690),(1038,140204712624309),(1039,140204712665269),(1040,57181382934548),(1041,981897982156251301),(1042,9408978994413287415970),(1043,69827176415297),(1044,1026943867390058592),(1045,9113790554088039424148),(1046,869296994543542434),(1047,833251697265803292),(1048,3557064724),(1049,626473226744986175303966031908),(1050,16980418748),(1051,139104060145843),(1052,262470492037476332793191841836),(1053,9002857885867424587923),(1054,869299194305118377),(1055,139104999710901),(1056,9076901584935490994326),(1057,468429893160902701),(1058,4026966036),(1059,139104999612573),(1060,1148557009710989502),(1061,105007722922016),(1062,76473561146694288360636548),(1063,16980222140),(1064,140204712566941),(1065,810736450055700532),(1066,963858837386477632),(1067,88521222914112),(1068,1044936279962443912),(1069,16980082797),(1070,5839028244),(1071,69825498669118),(1072,1139541563179573456),(1073,1139532766213980314),(1074,4563820564),(1075,16980476083),(1076,1139516820946288797),(1077,69823350751254),(1078,4362485798),(1079,4362567728),(1080,69823350849574),(1081,7121289990348647751840),(1082,7969822190145429897349),(1083,53332153090118),(1084,274854729019115366590001463342),(1085,69823350833184),(1086,69825498456112),(1087,1148557009711120606),(1088,32039596730626465721270276),(1089,32039412209116691554254854),(1090,1139514621721690274),(1091,69827377741889),(1092,4026966052),(1093,15436415081),(1094,9335097462319832473764),(1095,4161183782),(1096,95668787273862),(1097,109413085282471),(1098,3837377660034230853670),(1099,122604070346817),(1100,69823350874150),(1101,76473634987712128990462130),(1102,8523259942),(1103,8523825246),(1104,468396903785209861),(1105,125357211033664),(1107,8781695134059420057773),(1108,130857454665901),(1109,139094999343145),(1110,1148555905367113890),(1111,125356405727284),(1112,1040433780048076967),(1113,495453140528119846),(1114,4612172464368527114300),(1115,869298644079460514),(1116,105565935485101),(1117,9335151507164830122148),(1118,9408708773487171616928),(1119,98966516277300),(1120,69825297129494),(1121,6936696433976766767237),(1122,8596993480850920480900),(1123,69825297104947),(1124,5839003686),(1125,1148557009711120574),(1126,3557081110),(1127,9076770979996205047831),(1128,8523137046),(1129,463926290513469476),(1130,55616491335997844039008326),(1131,4362510374),(1132,55531914305577),(1133,7084252354570109820981),(1134,140202833731774),(1135,88515048620092),(1136,69827377684545),(1137,130857454641328),(1138,13825794191),(1139,4058752127208035762198),(1140,69823350931488),(1141,454892702778163205),(1142,869299194036486289),(1143,122604069830694),(1144,69825297104934),(1145,114905944981512),(1146,869295895300382880),(1147,73752887558569537844977832),(1148,314470321470415540720478142508),(1149,9003056068993060610221),(1150,468430990793490473),(1151,972865490375475223),(1152,8523849815),(1153,1013428677844263072),(1154,123709555318944),(1155,1013430327178879136),(1156,123709554950225),(1158,972878685320429701),(1159,846777897163456669),(1160,7121298997547902492832),(1161,9261364506677715837076),(1162,9334899279194195902532),(1163,846777897163235461),(1164,139105000005820),(1165,549703411785476874985022160904),(1166,843863),(1167,9076843046387410083975),(1168,9408911461310067622054),(1169,1022420481855627428),(1170,140204511650014),(1171,1022418282630906004),(1172,8781690634858913120422),(1173,9003056070092773687460),(1174,9408911461862038323366),(1175,8302021240249378193558),(1176,9408852906269715513494),(1177,1040457422433992870),(1178,468418346275381265),(1179,8449437547608159715461),(1180,56628204609558),(1181,9408852906269715611798),(1182,1139536614974324900),(1183,14362534021),(1184,8301827554674377588872),(1185,139102919237789),(1186,1139540463466348708),(1187,1139544861982556283),(1188,139100838797477),(1189,9408947493955041632418),(1190,123709554950239),(1191,1139516821281816738),(1192,9076870068535266418886),(1193,69827377872958),(1194,9408947485158747242658),(1195,5172623587369781914494649096257638),(1196,9298194926832661831741),(1197,17614380552460606341468262458105921544),(1198,963869838073323654),(1199,144297005485757289869391113701621101625352),(1200,1035926876180766772),(1201,1148547662855143593),(1202,1013431976446238880),(1203,9408979023552426016954),(1204,14942340133497879494722),(1205,139653278580805),(1206,139653278580841),(1207,810733703222796349),(1208,123709958062287),(1209,140202833805519),(1210,125356406022196),(1211,138553766936681),(1212,5839003701),(1213,8389140509),(1214,77077544427623443785392290),(1215,1826903),(1216,7181320242),(1217,37387422310420),(1218,4094124070),(1219,9261373529272213880982),(1220,468430989384081446),(1221,495453140528414807),(1222,4161232934),(1223,5838979091),(1224,562985691106394148),(1225,1148557008100319422),(1226,139104597016763),(1227,307041168527758110209454997532),(1228,468430992672604201),(1229,69826371133502),(1230,8523726945),(1231,292768063391268881),(1232,981897982156210240),(1233,8523227183),(1234,2150175605558518084890695901233196),(1235,1144034165945630846),(1236,16912310332),(1237,292763115857453076),(1238,68726054076475),(1239,9408965508355497582782),(1240,69827176046639),(1241,69825296998447),(1242,37480722203628425615786028),(1243,37480722203628425615786033),(1244,128108541542441),(1245,3984965149810598518789),(1246,262472305868950137102397882384),(1247,37480722140567033904218156),(1248,1139532759972012134),(1249,58830852235300),(1250,572013783833624617),(1251,3288719382),(1252,27491079413798),(1253,9076798001593970114583),(1254,4501496501875354517541),(1255,468430992672219143),(1256,3837386693622905561120),(1257,9408974506756511072358),(1258,3837386691975785865248),(1259,869298644079050780),(1260,1026940575633997924),(1261,1639378441399312433),(1262,12818202662),(1263,1148545463832150192),(1264,486445941273698372),(1265,57181383270436),(1266,1139514071965794452),(1267,4575283472122610466865),(1268,8523702366),(1269,69826371149918),(1270,69825297129531),(1272,69826370871355),(1273,140203236507838),(1274,140202833797265),(1276,468430988847120392),(1277,572025876515348512),(1278,4612176966317611827237),(1279,9002857884217955917981),(1280,4612154448318535540772),(1281,67076786372629),(1282,69825297096763),(1283,1144032512986611838),(1284,1148555359436914878),(1285,6510207008),(1286,4362469408),(1287,69827377766462),(1288,122604070346814),(1289,53332622827552),(1290,972895727079120967),(1291,58830852235332),(1292,140203236565190),(1293,1148557009711014095),(1294,269902968788186869195566759980),(1295,2150187984959095415146879673450502),(1296,127557308907629),(1297,14905446628855839596585),(1298,981902380337037398),(1299,21103644601263457654040081686669410348),(1300,139105000128717),(1301,1139544861982556347),(1302,9408947485158948569250),(1303,57181383213064),(1304,56631627472937),(1305,999917878961037335),(1306,113261375807631),(1307,1144052852139499615),(1308,71939646596776409890603142),(1309,1139510222534189204),(1310,138551350796352),(1311,9261364533069216522436),(1312,262474119626695511910847709250),(1313,1098981675520925859),(1314,617050326775963686),(1315,9261364504478491115668),(1316,1144006672785416293),(1317,609136625549340423124380074134),(1318,76776124264632270153318452),(1320,468430989316923428),(1321,8191327264457340993574),(1322,69823657410009289765077124),(1323,69827377872990),(1324,7564011834922329342097),(1325,468427692862636064),(1326,574473697957081921931403395206),(1327,56629211316271),(1328,56628204453895),(1329,468430992672694351),(1330,140204712960188),(1331,6510329873),(1332,1643872141999194156),(1333,563017030878896181),(1334,131407076188294),(1335,53332622442513),(1336,98966516703367),(1337,7674638256168252801039),(1338,562985691710398496),(1339,16980590821),(1340,1148544911525945506),(1341,1783494179029631042),(1342,9408839397120100843670),(1343,1067410293070250052),(1344,16980082861),(1346,770135),(1347,19949194611137382822494212),(1348,972878685320413319),(1349,9334921799940239065116),(1350,9003074085041173471396),(1352,37480722203628425615786021),(1353,9408708771837031448616),(1354,1148523466418061376),(1355,869298094323605664),(1356,51682885287958),(1357,7969961814929628725395),(1358,123709958062273),(1359,123709958062237),(1360,1008926177124515965),(1361,7121271967703197057160),(1362,1031427680908943508),(1363,35737685082141),(1364,7563957791726800871560),(1365,139103590326429),(1366,1139534415481462938),(1367,972865490509791241),(1368,139652338819167),(1369,1099008066954502340),(1370,972865490374549513),(1371,8523368657784919343254),(1372,67076786634805),(1373,123709957603473),(1374,139104060186781),(1375,7674714826158011170952),(1376,1013431975909269661),(1377,9076798002144061571207),(1378,1148541614534877344),(1379,5839044630),(1380,3557105669),(1381,53330676531248),(1382,6510092336),(1383,139101442900100),(1384,73753035317191154062360708),(1385,1148545462288638128),(1386,8560158541697680457863),(1387,609136020754362200886062203014),(1388,85771571437601),(1389,53330676531260),(1390,9408911461862038323398),(1391,71939646596776409689276550),(1392,110016824845891427021455428),(1393,1148545463832068262),(1394,887308094182588581),(1395,9335178535357113548962),(1396,76473561164678446676459677),(1397,1842008535035191302),(1398,71939646596761015184359593),(1399,170161456337575601869779096912309474443270),(1400,1013431976379072662),(1401,47834259144711),(1402,1765472083670319150),(1403,6912925718),(1404,68723839320093),(1405,57181383442468),(1406,1031430430090764457),(1407,1013406682913554568),(1409,1148557008301646014),(1410,9002961468658854166676),(1411,123709554950289),(1412,15101264017),(1413,77077322904563873509294228),(1414,140204712976574),(1415,981897982155816976),(1417,140200484135007),(1419,15906414724),(1420,9261373532570748764310),(1421,631423777755100336306609701014),(1422,1013416031782633648),(1423,9408852905719624155286),(1424,7969862727490079981701),(1425,89618654216292),(1426,13691822245),(1427,16980475965),(1428,123709958062225),(1429,123709957972128),(1430,999917878961823879),(1431,999917878961578119),(1432,69826370846742),(1433,2150098845719447346883892655210500),(1434,55530706485316),(1435,53332622811168),(1436,8412679160296561352741),(1437,1134986279256858705),(1438,262470492037476332792856092678),(1439,2028404386586195586886435954900998),(1440,1008926177124515936),(1442,14905446628855973748768),(1443,495453140527923222),(1444,12818505781),(1445,69825901010991),(1446,454892702778335252),(1447,8560118009301034123397),(1448,123709488234689),(1450,8191327264454791561351),(1451,549710667369995814319500083332),(1452,9408870925062982385760),(1453,9408848375174713344096),(1456,1648378493358686257),(1457,8744770122914773704864),(1459,262470492037444807593115566084),(1461,1148555359906750654),(1462,15089914069593136472110),(1464,9076870068535266394151),(1465,8560118012049813192837),(1466,74357424408491479600349390),(1468,117661570228361),(1469,9999654948),(1472,468429893160738821),(1473,604186074354943536044875022504),(1474,37782953708073875216179219),(1475,6778667028),(1477,4685941425713019625513),(1479,2150098843603384418182525842767876),(1481,15089756444154457636868),(1482,262474118076930293647676858374),(1483,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e445789350235 0x13040bf84790a0e 0xedc0138517150a 0x46e00580e70f8e) (w 0xf0c1d38b8107f5 0x9c001850f1462 0x1e3c39487908787 0x1304005811b0ed2)) (q (w 0x2a1424a83c301ce 0x1b62005ca8509be 0x3bc1d3411b803a 0x9c001821901df) (w 0x12543e3800b01ce 0x6436f43c3950a 0x119a1fdc013003a 0x70425d88830f76))) (q (q (w 0xd2c46483c3131e 0x2c001845509ba 0x2702005ca85092a 0x9c54284c10d5a) (w 0x39c00587df0aee 0x2a5a005ca8509be 0x1d6a013c32902f2 0x2bca073c721097e)) (q (w 0x10741ec43c3852e 0xf0c57544798842 0xe3c19387f488f7 0x1fd41c4447d871a) (w 0x11f413e8285116e 0xe3c19687f488fb 0x130e14684bf871a 0x6431f44c98e72)))) (q (q (q (w 0xa143fa44cb803a 0x9ca142c389071e 0x6ac04b44d58196 0x16cc32540978ade) (w 0xb0419985ef0bea 0x6bc3018aa50f4e 0x290c412883c8ae7 0x1b0a2bfc6010656)) (q (w 0xe32314c013003a 0xcbc18f87f5105a 0xbc44164285850a 0xcc443483890282) (w 0x2fc52680cb0e3a 0x1f2c0bf82d90e9e 0x19ce287851e8c7f 0x1ac62f782a112cd))) (q (q (w 0x11ea359c5df1055 0x2e4c238447b88aa 0xd2c07688c9131e 0x137426b86b787de) (w 0x1bc62b5892a89af 0x46e00980190235 0xabc59f822306e5 0x14de29b81ca8ef3)) (q (w 0x1e3617d83050d21 0x1eee2b7858f0a55 0x1faa3f2c50f0a41 0x1684328480785f2) (w 0x20b64bc877c9057 0x1d4a441c07b022d 0xca409140e781ce 0x2352452c0d90732))))) (q (q (q (q (w 0x1d4a46ac47101c2 0xc34348490b9526 0x12e44b4837504de 0x24ac42887c89257) (w 0xd2c37a87a1053a 0x25a60ad885702e2 0x132638882d70991 0x45a495c1631255)) (q (w 0x1bd403d89c18922 0xd2c3d0829d1256 0x21443e484c90f0a 0x11a438880d912d2) (w 0x2c3ad82d70006 0x3243ec84668993 0xd2c26b898f08e2 0x12f425d83b70fb3))) (q (q (w 0x125422a80ed0992 0x1ba21dbc003099a 0x1e8414e892b1576 0x132600584c10696) (w 0x5d4264881501cd 0x1304005870501b2 0xbfc1ba40e7897a 0x1b8c1a5892b0993)) (q (w 0x5fc0ba817d0e12 0x1bc24b4c4bd02b6 0x228c378c603035e 0x17436b49ef8746) (w 0x16ac49f80a912ae 0x4345438b2b088a 0x119c48d80650046 0xef43c4860513de)))) (q (q (q (w 0x11a446a83b5077e 0x141c21c800308aa 0x12f416b88a501b2 0x2174011895e877f) (w 0x2b1c25c84950756 0x135c46ac29d1256 0xefc48dc34b0f42 0x133407380ed08aa)) (q (w 0xedc26084b912d2 0x246c38443bf8006 0x25a41df870308fa 0x12e407680e705ae) (w 0xc2668455097a 0xeb43ae40e7876e 0x135c06184670a46 0x232423884bb009e))) (q (q (w 0x242c30c88470e0a 0x137400584550eca 0x3bc3f043bf81da 0x3be10c87090e36) (w 0x135e3c78af70e51 0x3bc25d87d902fe 0x130422a817f02ea 0xc07684dd092a)) (q (w 0x2294428878e81df 0x207c384472985ae 0xf8a394c7290e36 0x11c40278a870046) (w 0xd2c464898f08ce 0x86420284090e52 0x1ca6076800308aa 0x135c40f874b08f9)))))) (q (q (q (q (q (w 0x1ca425d87d905ae 0x39c07683bf01de 0x115400184dd076e 0x39e26684950982) (w 0x1adc1a588d50f41 0x125422a84710842 0x3be07684b90962 0x130c3b483b78ed6)) (q (w 0x5d4392800b0ea2 0x12c43b884bd0e0e 0xedc40a43bf81ce 0xede07383bf0016) (w 0x3b4492896108e1 0xeac23343bf88aa 0x125435b80c308fb 0x30e25d845501d6))) (q (q (w 0xedc3bd8619077d 0x53a073c0e70982 0x202c422835b0626 0x12540a7c3ef08f6) (w 0x39c25887970972 0x9fc143821e876f 0xede26e83b6877f 0x215c142c2d90509)) (q (w 0x1ce438887a10f0a 0x1aaa26bc2970f92 0x4cc059865d09ba 0x20c41588467005a) (w 0xa5c26b80cb0976 0xc266875b0786 0x12540058455076e 0x19e40d243b781ce)))) (q (q (q (w 0x5fc0ba870889af 0x125426e814e8d6f 0x39c0a7c4b90006 0x1a0c29b85dc8e53) (w 0x31423d865b0d7e 0xd542048467019a 0x864167847106b6 0x1ca426e80ed1016)) (q (w 0xedc27a84950016 0xc14b84550786 0x146c0d243b781ce 0x195c35f86790bba) (w 0x4cc18880b30672 0xac4233802d0602 0xedc06584bd1062 0x39c1e182970006))) (q (q (w 0x2ce24a800b08aa 0x1e44013814f0ef9 0x12c43e5800b0ece 0x39e05984bd0e3a) (w 0x39c05987af01dd 0x1c7426e80c281cf 0x1ebc0bf81750f22 0x3be05984cd0f96)) (q (w 0xcdc4ff85f502d1 0x243c841338c02 0x1c743d780c2829f 0x1f9c077814f0266) (w 0x2cc005876701ce 0x179c1c440c389ba 0xd043c882d90c7e 0x1df414b880b0f42))))) (q (q (q (q (w 0x1f9c26680ef0186 0x2c059876701ce 0x10c432540b3950a 0x7400c801e8187) (w 0x1ec08740e78026 0x4ce135884a81df 0x53e182819f055d 0x5a60ba817d0dc5)) (q (w 0x1c721dbc0190c51 0x9340e544718966 0xcac489883e849b 0x1d40fe447b8c02) (w 0x231410244cd839a 0xeac5b344dd83fa 0x14de12a85a68a37 0x2ca2d3c50f074d))) (q (q (w 0x2d841b940b39022 0x111428345e78c86 0x18fe4d883728c53 0x2b9a35fc65d14f5) (w 0x17fc51f46af8d5e 0x1ca653b856f0b1e 0xf623ecc8f90c8d 0x89414947e1880a)) (q (w 0x207e144838a8527 0x1f5c1d486f10f9d 0x1d842bc85771316 0x212e1d1800b0166) (w 0x119c3e780bf0175 0x180c3e740bb942e 0xa544258a170176 0x1d842bc857b0bba)))) (q (q (q (w 0x2cc3bb84550016 0x2c3b0877705ae 0x115455c400b8166 0x2c05985790af6) (w 0x2ce372854c8017 0x223205dc4090431 0x16bc2a446e58356 0x21460bb8b069097)) (q (w 0x14a2452c337121d 0x87a462c58f0ade 0x22142888923111a 0x1446101820704b2) (w 0x223603c80750db1 0xaea46acb170a51 0x1f22485c0d90666 0x16842a4490f8966))) (q (q (w 0x216428849138c86 0xe844264511835e 0x1446288807900ea 0x14b4294803d162d) (w 0x17ac2f782c1109b 0x1c1c19887689237 0x24fe12886429257 0x2b9a4abc1771575)) (q (w 0x15bc288495f84ce 0x2132288c1af0a9e 0x18fa4b0c2a71246 0xed4236463f86a2) (w 0x262e016898292d3 0x263e2ef85eb0a59 0x27be1ef80450a7d 0x20e24fbc25903ad))))))) (q (q (q (q (q (q (w 0x162a4ffc4b90956 0x11145bc458b94d2 0x285e1b58aed0b9a 0x1c42526c1790985) (w 0xc741c74a4f897a 0x6340ff4a6982e6 0x5cc2614a838316 0x1b962f886e48987)) (q (w 0x1fe2547c0bb08cd 0x165c10f4a93852e 0x2aee57587b09573 0x23120c0c3430301) (w 0x2bce2ff8a770be2 0x208a57bc2f9028d 0x1ca430d84450892 0xcee53b8af30676))) (q (q (w 0xf8a394c2290415 0x62c462482380e2 0x192c4af864e95e7 0x14c60cc853092bf) (w 0x141a119c25b0465 0x2462580c42f0852 0xbe441a4b118be2 0x2c5e2208934962b)) (q (w 0x1c2259fc5bd1295 0x2d4e1928b438966 0x1fd228dc3930a35 0x8d40db4b5d8b2e) (w 0x2d865a48b0c96bf 0x2b941d8832f0825 0x15a42938529007e 0x2d9628985ff0b1e)))) (q (q (q (w 0xcac3e882330711 0x2c345ae85c68467 0x2b3a5aeca790b56 0x158c3e04b67836a) (w 0x17fc45d4b698eb6 0x1c842b1873d1177 0x2dbe2a9818b0322 0x1522524ca490fa9)) (q (w 0xb6454145b78b6e 0x149c1958b6696ef 0x144c2c78b650a52 0x154c445875d0bfe) (w 0x6c4567852696cf 0x17fc28988c50b1e 0x2c8c2a98b5d12da 0x20d43e648c59022))) (q (q (w 0x159c2b08b67118a 0x10a456a83ce918b 0x253c2d785cd15da 0xcbc458828d16ee) (w 0x1f7218fc469063e 0x163c2e385b31022 0x1d043e6828d129e 0x15845b388c5063e)) (q (w 0xc7e00585530ace 0x23162348ab11509 0x15fa18fc91d063d 0x16bc4a7457f85a6) (w 0xc541444a858b8e 0xb4c0d789609563 0x1e445b0876892c3 0x2a52567c31f1022))))) (q (q (q (q (w 0x189456787890aaa 0xc7c00588110f22 0x87c45885b6952b 0x158400545b78c0a) (w 0x2b562ad8788959f 0x1d4c0d785290a26 0x2b3c3c3858f0ace 0x180418f800b0aa6)) (q (w 0x494251431f952a 0x171a54ac5e50bc2 0x15643394acf84b2 0x98e1318ace8ce7) (w 0x1e32546c5691519 0x166c3174acf8cc6 0x2bb614c88388b37 0x2a9a5b0c3ab0cc5))) (q (q (w 0x5c40864b67852e 0x2de60ca82ae96ef 0x4b2461c0d71185 0x19c0f5412d893a) (w 0x29f62768a7c96fb 0x2bca5b9c2d716e5 0x17fc2cd4af38322 0xe5e1cb88808b37)) (q (w 0x2a1a440c227137d 0x157405a49bf8006 0x292e3048a4a816b 0x130a245c6250915) (w 0xb5c28844c385b2 0x2ee1c980ba8a23 0x25821c9c5df1235 0x71c4c4491b8c06)))) (q (q (q (w 0x234e0cd88d292c3 0x20ea2b9c2d70ae5 0x2bca41dc601066e 0x17fc28849898bfe) (w 0x1c522b9c5730a23 0x187455c4a878966 0xc94579c6330c6a 0xe8c51f863696ff)) (q (w 0x17142d78884947f 0x6d41d884490826 0x15a42898a8d0a4e 0xdca209c58f0c02) (w 0xb8a5c4c379026e 0x1dc0874b8d84be 0x187411c82369723 0xcdc4a1863513ca))) (q (q (w 0x32c3894237908e 0xb5423b49e58ee6 0xd34323447782fe 0x1d742aa875e9727) (w 0x28fc42e47378e6e 0x1d7251fc00b0aa6 0x24925ccc5670ac2 0x2c39b861912fe)) (q (w 0x1cdc4088a488e6f 0x10341d847378016 0x13044b48adc9493 0x29dc2f4884a92d3) (w 0x144c41a888504c6 0x8d45c142638b1e 0xda11ac513151a 0x8d44454b8384d6)))))) (q (q (q (q (q (w 0x2e6e2c785ff0aa6 0x20d45cd82631115 0x2c5b785530e6e 0x1cde4b6800a84c7) (w 0x16de1df88a70b6d 0x18642d589691249 0x2c2a984550e6e 0x11b41da86ae914f)) (q (w 0x1cdc58689250982 0x17ac2f885e30322 0x1abe1318455114e 0x229e3b985550ee9) (w 0x229a414c8290f85 0xc7c00586af12f2 0x148c46248a79022 0xb8c0f7896292d3))) (q (q (w 0x2e6e2c785ff151a 0x229c5cd89690f95 0x1cca4b4c81104c6 0x25a419d89890b1e) (w 0x229c131831f06d2 0x1cce0668ace8677 0x1eea4b4c2f91111 0xbe41d182b50326)) (q (w 0x98c22a8a3f08ce 0x1f723ddc58f0bfe 0x229c005855b0a46 0xf0c3bc4a3f8676) (w 0x20d417c834d052e 0x28fc00187bb018a 0x98c0ec831f08aa 0x1dd21e1c8a70a2e)))) (q (q (q (w 0xcec1e187bb8ab6 0x1e8c414433b8016 0x204418f800b0d5e 0xc7c288833a863f) (w 0x265410f431f84c6 0x1d021e1c601110a 0x1f32357c73d0aaa 0x24b2414c5610ab6)) (q (w 0x6340c8874f0b56 0x24b62b0873c914f 0x85c13f85af142d 0x154c23483350786) (w 0xcec16b892d063e 0x2c414800b04c6 0x98e131833b0a22 0xc7e2f885e30c65))) (q (q (w 0x7fc5a782390375 0x144612d821e8677 0x26562f8819115cd 0x285e17e830b0d21) (w 0xc4618083110d21 0xc1415a822306f5 0x2b9e2018838947f 0x17a42f8860d1225)) (q (w 0x117e22f801c9227 0x2d3e1ae81bf111d 0xf2c2a8843500c5 0x137c07688c08797) (w 0x304063866289bf 0x17fc54640c18622 0x2e6e14b85c2818f 0x10b62e6842d08a1))))) (q (q (q (q (w 0xe1a228c5610f0d 0x8d25cec28d05b2 0x2e7e2c782358ad2 0xb642e3858f0675) (w 0xd9a19dc56d1162 0x17a108c20d0422 0x22e202fc32f0fea 0x10cc2e548b9841a)) (q (w 0x24925d0c4450c52 0x253c5794ba389ca 0x2e962b087c095e7 0x29125d3c4490a01) (w 0xcd41e14a4584d6 0x104e2098b64866b 0x2d123a6c1c30e99 0x9b41bc4b45942e))) (q (q (w 0x2d165a2834916cb 0x76c0c44ba98d52 0xd445b241898ce6 0x2eae0b0871c96cb) (w 0x24aa141c283043d 0x290c39243ff87fe 0x290e0e18b469257 0xdea5d6c9e90fc5)) (q (w 0x19025d7c30b04e2 0x4d442245378a6e 0x9944a74135826e 0x5ec052838f071a) (w 0x21ec4d98a16826f 0x1a224f4c9e911d2 0x10342934bb18686 0x15843894bb3881e)))) (q (q (q (w 0x2ede2ad87dc976b 0xb2647382c90a81 0x151c2a48061079d 0xd1c17e837491cf) (w 0x2ee61a88372868f 0xf0e44289490785 0x252610d82170669 0x1a5613c86610d29)) (q (w 0x68434482fb055d 0x53c0e586850d06 0x15dc2ae853c9777 0x16b44a845798af2) (w 0x2ef62f2848292a3 0x2efe1c382f70511 0x29aa5c7c1bf171d 0xc35f4bc18b0a))) (q (q (w 0x47608e82e68d7f 0xb9e2a488930a8d 0x49a449c25f1221 0x244605b82eb027a) (w 0x49c242801507a1 0xf425e1c2eb1222 0x177c5ba4bc59586 0xf625bacbc30c66)) (q (w 0x25d2435c86b1146 0x235c3be4bc3919a 0x6f45e1886b0f22 0x25242e085b91472) (w 0xed4093831f0c6a 0x2b0c07080b71222 0x182449280070906 0x10e422d8aad16ea)))))))) (q (q (q (q (q (q (q (w 0x141453b8175153a 0x2de30d83f90a02 0xc7e06583071305 0x1ed449289e10f6d) (w 0x1804317858514ee 0x170447487be8b83 0x1dbc300863305f2 0x1ed42b083a9063e)) (q (w 0x29dc05b87830e1e 0x56c30d8a9d02ea 0x17f205bc2630a0a 0x2a022e0c18f0322) (w 0x98c3b74633865e 0x2446273862890d7 0x7ea4a4c3a913c1 0x104c44541fb8746))) (q (q (w 0x158c3da441396de 0x98c5124a398eb2 0x120c2fb8550953b 0x181c43f4ac38c12) (w 0x10a400c83d096eb 0x10344a289e49787 0x1c1407385c3081e 0x211415780cb0326)) (q (w 0x39e17c8331052e 0x163c49a83a913b1 0x18d41f683b7161e 0x39e21c842b01ce) (w 0x2d4407384131731 0x5fc247850509c6 0x104e22484ca81cf 0x141421584e301ce)))) (q (q (q (w 0x112c247817f16a2 0x138c2158b510996 0x112e0bf848f0a0a 0x5fc2258b0701cd) (w 0x24ac55840e7891e 0x1f4423b82d50656 0x39e07382a90c02 0x3e41e8892f0039)) (q (w 0x137419d8a7101be 0x85c1068009091e 0xe3413388691126 0x5fc07382d904fa) (w 0x3e62ef881281bf 0x37c10bc44916a1 0x3c4404870c81bf 0x37c0888a8901c2))) (q (q (w 0xe341a08009091e 0x5fc07382d904fa 0x240188b208013 0x123c0bf827d1126) (w 0x2da004c0e705b2 0x253c129403189c6 0xc400482170802 0x123c073817f05b2)) (q (w 0x37e2ef8bbc8013 0x123c0bf89030011 0x39e2f489868013 0x39c07c88410c5d) (w 0x16d41e38adc84fb 0x112e005876e8677 0x6c429680350401 0x286403082e28403))))) (q (q (q (q (w 0x13761898b7888ef 0x120a3e8c9c706f1 0x140a409c39d073e 0x27d422786db1422) (w 0x210625886e1091e 0x16842d586430db5 0x25163f586d69127 0x14aa4c3c00b0f05)) (q (w 0xac40c985d51782 0x132a4e3c309056a 0x2a0a4f2c4ef09da 0xb943444a11851a) (w 0x19cc11381e685cb 0x6344944673832e 0x163c06349298322 0x2bec0ee8a2e818f))) (q (q (w 0x224c2ea85d110e2 0x5c008801b069a 0x18242a683b50a92 0x1b0c5b78191031a) (w 0x1b7406386d10e9e 0x4400d818b04c6 0x1945174a71802e 0x13dc10c485990b2)) (q (w 0xea41d38b3508f2 0x216416b870d154e 0x224c24d85d50ba2 0x29c4496834d0c8e) (w 0x62c3a780c70da2 0x15341da87450e5e 0x1b7430485490b42 0x6c008874b04c6)))) (q (q (q (w 0xe9e0c68191002e 0xe9a23cc48f0a11 0x1b7430485490b56 0x6440c6874b04c6) (w 0xe9e00d80170022 0x229a24dc34d114d 0x18242a485a112a6 0xe9c24d818d0322)) (q (w 0x5c05943a78e82 0x1d3a059c191031a 0x1cd4059860509be 0x443a086d7074e) (w 0x1f82059c01b002e 0x154c00543a78812 0x1b5a204c7350166 0x6c00b80110696))) (q (q (w 0x2d941128a268937 0x13ec27b837506f2 0x10ec202856d0d86 0x15a436883a907b2) (w 0x5c008801b10be 0x137e2a987450e5e 0x1c0c284c48f153d 0x1ff44bd84c10e72)) (q (w 0x4400d86d70fde 0x2b9c20047e1802e 0x2ab41a389a3044a 0x49c0af83830fd6) (w 0x138426c8a9f003e 0x5c008801b0982 0xf1c3a2872f0436 0x32423e4347891e)))))) (q (q (q (q (q (w 0x21660af89e90cc6 0x1c3436888d91775 0x11fc2e086010bfe 0x38c42c8703153e) (w 0x18342e882510096 0x1fdc46388f11182 0x123c1a386450c8e 0x1f843a584df0e72)) (q (w 0xed436b87450e5e 0x10243a086091252 0x6c00b80110166 0x13a45ba43478936) (w 0x213c276840088ff 0x1ce456d82f9124a 0x24a41e3861908fe 0x1706274850889bf))) (q (q (w 0x137c3a584b10e72 0x1f86187837489bf 0x11fc42cc4b30e71 0x7c0af87e10e96) (w 0x5c008801b09be 0x102424d83470db6 0x5c00887410dae 0x13045c943478036)) (q (w 0x126e1a68b308813 0x123c204848501c2 0x10244cd87388813 0x168405985430e9e) (w 0x4400d86d7068e 0x1b5c3a7834d002e 0x16ac00d80170022 0x1d3a059c741068e)))) (q (q (q (w 0x98c3a585ab11c2 0x1b5c1a380b30e6a 0x1d0400b80110036 0xf621a3c91d0167) (w 0x2e2a204ca630772 0x1fac00f44df8aba 0x5c00886d70a87 0x2b123f0c2f90036)) (q (w 0x4436e8893891e 0x20e246cc0170036 0x12e41368271053a 0x21c44a98427092a) (w 0x1d3c1a68887006e 0x12c439c817511b2 0x70c3f083370e96 0xb0417c82d70d86))) (q (q (w 0x1cbc0c5818f0586 0xd1c36b80b30e8a 0x6c00b80110e4a 0xd945818858831f) (w 0x1d2c36e821b042a 0x4400d86d712f6 0x4400d801f002e 0x28544784215802e)) (q (w 0x137e0e1834d09be 0x3ec26f82150db5 0x2cc3f0892b020e 0x5c00886d70dba) (w 0x3ee39280d90036 0x5c008801b1289 0x1c8416b892b05f2 0x1c9406c801f01f6))))) (q (q (q (q (w 0x3ee008801b002e 0x7c300897b0e95 0x1c9436b80d901f6 0x3ee00d80170022) (w 0x21041ba81630dcd 0x1ce435481750302 0x12c42c385890812 0xcfc4a484ab0752)) (q (w 0x62c10782bb05f2 0x143c3a2872f0436 0x1b5c059855b0e96 0x41e00b80110036) (w 0x6045c380ad0595 0x1aac35483970cba 0x1cbc25585870782 0x2b60c3850f0e8a))) (q (q (w 0x2b20c3c34b0cbd 0x70c5c08a310ce6 0x143c08382d70d86 0x1804301874b0da2) (w 0x1b5c36e80fb031e 0xd1c00b80110036 0x2b605987250ab6 0x3ee0c8818b1279)) (q (w 0x1b0c083c1c311ad 0x5c00886d70166 0x213c3a5418f8036 0x21140c8c2f90612) (w 0x7240f282ce842b 0x1a3433e865d034a 0x9e20f2c7450e5e 0x137e0b1821b8d2e)))) (q (q (q (w 0x223c1ba81c90cba 0x1cbc11181e50686 0x644444818f03b2 0x297c10a80c5019a) (w 0x2b436b80b3052e 0x21bc00d80170022 0x5c00886d70322 0x29f20c7c0ad0036)) (q (w 0x64600b840107a2 0xb3439080e101dd 0x123c42280bf0172 0x59c0b187390dce) (w 0x2cc1a5837502b6 0xd1c14b86d70dba 0x2b400d80170022 0x123c018840081df))) (q (q (w 0x169a10ac1751222 0x1c844c486d10d5e 0xd3442f80b91072 0xbec18285330e5e) (w 0x1c0c10a873914be 0x2cc184874b060e 0x63c0778745052e 0x6c36b83470dba)) (q (w 0x100605680170022 0x2672035c0c500d5 0x6443a784010b46 0x14cc1a5880901c2) (w 0xc1c38182150e72 0x2b407783090e96 0xd1c36e818f0166 0x5c008801b0dae))))))) (q (q (q (q (q (q (w 0x1a4c39787b08803 0x297c20084190e8a 0x1d2c38182150e72 0xc2418382fb060a) (w 0x2b414b818f01de 0x1b5c05983470dba 0x2b600b80110036 0x3be0e483c10a81)) (q (w 0x12c43d8869d062d 0xacc16f82290966 0xa5c3a2872f108a 0x8562ad83e0831f) (w 0x2a8a183c4b10e95 0x12321a3c18d0316 0x19442f985b107a2 0x63a200c6070c9e))) (q (q (w 0x100427487391576 0x1d1439780e101d2 0x1b6c1a0853306d2 0x4400b801b06be) (w 0x2114065801e831f 0x2e741c682f902e6 0x70c39082d9051a 0x2b41a0818f059e)) (q (w 0x4448e86dd052e 0x16320c7c0170036 0x198c1cb86c9135a 0x101c0cf81a103ca) (w 0xea44a48afb07c6 0x7f436880650a1e 0xb64508828d0ade 0x1c8407180e9038e)))) (q (q (q (w 0x63c05c82cd111e 0x1d14397818d0316 0x442ad8297015a 0xf420c7c0170036) (w 0x130436741e58852 0x1b743fe87f10e72 0x5c00880ad123a 0x5fc56244018036)) (q (w 0x169e0568407891e 0x1d2c2d384b10e71 0x1b743a584010db6 0x5c00d8011123a) (w 0xcac300892a8803 0xb5420085a78e4a 0x63e056818f0e4a 0x1b9c1a0817b11d9))) (q (q (w 0xd1c361806f0172 0x4400d821500ca 0x63c1dc843b002e 0x247439a4215815a) (w 0x2b42d38306868f 0x10844f54215842a 0x168c0e1829b0a7a 0x5fc4498346860f)) (q (w 0xd1e05682150e72 0x136c200ca570e95 0x138420044db84c6 0x168c26d86dd0012) (w 0x85439c83470e9e 0x2b400b80110036 0xc1c0c74215831e 0x85416c86c30aba))))) (q (q (q (q (w 0x5c00d8011015a 0x11342c885ca860f 0x1b7437381910522 0x175c1f0846d00de) (w 0x1cf42d0841f084e 0x28c42a0853f01c2 0xc1c36d83b9059e 0x1c340e1855d052e)) (q (w 0x85416c82d50d86 0x6c299818f0832 0x63e05680170022 0x169a0c8c4e908f1) (w 0xf3a10ac72505aa 0x216c28e43079602 0x123c1c043478bae 0xfcc1fb83fd1026))) (q (q (w 0x149415688b48703 0x2b72200c3a9170e 0x17c430f86210b6e 0x106649285ab0ada) (w 0x11b615880cd0349 0x11e617d8299055e 0x136e06980db0db9 0x14fe03b80730db9)) (q (w 0x169e03a80790db9 0x11aa2dbc0ab0599 0x12f43f3446b84ee 0x19ce1e389508cbf) (w 0x121234bc1c31199 0x172a218c4310866 0xc0c5c74433881a 0x1b0e14b89908d5f)))) (q (q (q (w 0x119a367c8f70511 0x138c00341fb83f6 0xb4c14681fe8e07 0x1cf60b1899e8e5f) (w 0x1d162c8856f0b9d 0x2d5a3a7c0f10911 0x10a424247e18982 0x139c215850101fe)) (q (w 0x10ae13480948853 0x1c321b3c2e906cd 0x1dba386c0f301e2 0x2b845c348419022) (w 0x240c48284ca90b3 0x1114209485b8062 0x1fba46cc5010827 0x1bc05a48ed829a))) (q (q (w 0x16144a448f78dd6 0x2bea488c5a10b8e 0x14404a492b8326 0x172c05180a70b62) (w 0x1fd41b1823d0476 0xa440bd838f071a 0x8ee258877080a3 0x12fa11ec29d171d)) (q (w 0x159c00544bf82e6 0x1dc44298190925b 0x23dc3ba493d86d2 0x1c941358a790522) (w 0xe542d98a3491ef 0x20420b870d0b96 0x113405380a5010a 0x19403786eb02f6)))))) (q (q (q (q (q (w 0x2061f8892d0ede 0xe5614e83550595 0x2c5c1d483ab0e31 0xe54346827b0cfa) (w 0x2d40f489610446 0x159c1b487770386 0xe56258877a84f7 0xf8c21c85cb0b2a)) (q (w 0x16ac4718569115e 0x23dc040827b0eea 0x112449e40818ace 0x12c43d2427b8ee2) (w 0x11343758b170752 0x1a043d8470d8ace 0x1dac1d583d70e32 0xee40e185670eee))) (q (q (w 0x2284055865c8e33 0x1c6425284670d56 0x150407785d70772 0x1dd40e1853d168e) (w 0x16442e585a10b56 0x159c3bb876b0ee6 0x16ac2b840ef8806 0x29c20b85cb0b9e)) (q (w 0x1bac0bd80510216 0x3bc28b83a9162e 0x1c9413d80810e1a 0x23dc496876f03b2) (w 0x1ab2028c77d0ace 0x7643ba85711222 0x21fc1ca40818a2e 0x3be2b380810b56)))) (q (q (q (w 0x9ee2d585690b8d 0x187c5e189cb05a1 0x192c3ff85cb0682 0x29f22b8c6070ca2) (w 0x150426580e1076a 0x15c42d085b1168e 0x164c13d87750386 0x104a13dc9e50ace)) (q (w 0x24943b8893d0c3e 0x9ec3b9808101de 0x23dc02889e5145a 0x1df430387250ace) (w 0x2ac2028c92d0ede 0x2f2040c281129e 0x182433940ef854a 0x1e5440083d084f7))) (q (q (w 0x10ae21a842a854b 0xf3a21ac48f0895 0x1faa1e7ca1908ee 0x12e447c457192de) (w 0x29da339c60f0b06 0xd7c322870d8c1a 0x273c53047198ef6 0x23de2698b928f4b)) (q (w 0x23a229dc3b50a75 0x2a5455c4911964e 0x213c2658b7f0c6a 0x2dd2496c725064a) (w 0x1f6249ec5b109de 0x15a413d47d993da 0x1da41a8869284f7 0x191c3208abd0c2a))))) (q (q (q (q (w 0xf6425984230e0e 0x1634267843b0d96 0x18943bb876b136a 0x147411584af0b0a) (w 0xd462b084a515f6 0x13dc29bc5370c89 0x33c00283c507b2 0x1a3c33686a30d9a)) (q (w 0xf62336c68b0d56 0x10ec32089458846 0xf141ef4641899e 0x19b435180010046) (w 0x2e1c25986410d56 0x17442eb850f095e 0x1dac45784a506a2 0x158443584690eee))) (q (q (w 0x165448843518ee6 0x216c3b484cb02b6 0x1dc421a80090062 0x21ac3b9856106a2) (w 0x2de05b88d88997 0x10d6435843509d2 0x1da4336c34b15b5 0x165431a82f900be)) (q (w 0x16cc49688be915f 0x279245fc86b16ea 0x181c39288bf115e 0x1df421a877110d6) (w 0x132e3b985610996 0xf641f180470789 0x22be3038a2c8ee7 0x1c1a45fc3cd156d)))) (q (q (q (w 0xa4405348d98ae2 0x8a429240a782f6 0x24b626089649223 0x192a4a7c22506f1) (w 0x18644af49518bc2 0x2596178851092bf 0xe601c84150761 0x17343258621077d)) (q (w 0xc2c13a8376877f 0x8c428842758fb2 0x62c063430b85d2 0x180c47d43778e96) (w 0x144622d889a882b 0x180c0da83af0a5d 0x18861318758875f 0xabc3c088db0f1d))) (q (q (w 0x1f660b186f48f03 0x1ef444dc4bd0e1d 0x109c24a887891b7 0xdcc32286430496) (w 0x29ac20586251352 0x21c2125c3090c1e 0x73c19948fb8baa 0xe4c55287a70a92)) (q (w 0x144c30181af109a 0x206a3d3c56d05ae 0x183c31685e70816 0x254c3f78427092a) (w 0x1b9c1488abe8bcf 0xf64032806f0872 0x1c8404a83a9145e 0x154c2b683b5078e))))))))) (q (q (q (q (q (q (q (q (w 0x2c8c45385ab1252 0x6c31d818f0e82 0x2561b180170022 0x154c453855b0e81) (w 0x25439a800b1037 0x255a04ac7f50c76 0x96c45647f589d2 0x2692494c9df124a)) (q (w 0x262659b84fd094e 0x936166824d059d 0xc341b982270c59 0x230e0b888c29323) (w 0xf0a4cac5e31329 0x5fc0c843c38316 0x1d3e22e874e8323 0x28ba4cdc5ff173d))) (q (q (w 0x123c214499f8ac2 0x1b562bb86d48853 0xe023e8c3490fa1 0x15643a643818982) (w 0x11f6066847c8ab3 0x1cba3a6c55b0fb5 0x10540d78afd1162 0xe7450c472f8a26)) (q (w 0x269c00e80190026 0x152412c82e69163 0x187c5d145c98b92 0x269e4bd871c934b) (w 0x26a63e985630ec9 0x17c445682590a91 0x15844ec42598c0a 0x22a422284491162)))) (q (q (q (w 0x18ec2a985ab134a 0xd452e420f841e 0x173c22483b1001a 0xa1c2c980970356) (w 0x834107888b1052 0x2e3445640978aa6 0x106449286511732 0x83e31d881b0b56)) (q (w 0x2b4220cc445086d 0x17142e6859103de 0x112409f801883df 0x177c2f5841903de) (w 0x18402d82f10c96 0x75c10f88ad001a 0x75e32887ff04be 0x20c405f8175028d))) (q (q (w 0x4fc178833d024e 0x263c0c981af0f76 0xec4044861f0c96 0x1114224844f0032) (w 0x20a4445855304c6 0x194404a87ff041e 0x54005809712fe 0x5d43c04127801a)) (q (w 0x6bc3dd82970a0e 0x17ac1d8852d0326 0x17141df85910bbe 0x154c131800d024e) (w 0x25410788291116 0x18ec40d897f0ca2 0xfea093c00b012e 0xa3c04841ef8ab6))))) (q (q (q (q (w 0x111421b85cd04ca 0xa5c1318780867b 0x6c43dd83fd08be 0x20a44458193035e) (w 0x4fa1dfc00b03de 0x14b41d8820112ca 0x192c2ef85eb077e 0x1ea419e81ef0c3e)) (q (w 0x2540eb812707a6 0x154c23486510ffe 0x20a4445863b1036 0x2c04b897f041e) (w 0x75e2ad8714824f 0x75c4bc84bd0f1d 0x512100c2630016 0x17dc426852d0072))) (q (q (w 0xba41788a95027e 0x21342fb813e828b 0x8043dd86030586 0x7bc4148553028a) (w 0x2544bf820f0b62 0x87c17782e905e2 0x206c04b81270b66 0x50a0a2c00b0c76)) (q (w 0x8044ab808902ea 0x5140d781b10f76 0x222c04a82f105d2 0x206c2d9821f1052) (w 0x25fc10781270c76 0x802044c00b012e 0x4fc092850702fe 0x1eec1d885270b72)))) (q (q (q (w 0x222c2a981af0362 0x7bc2d9821f1052 0x177c10781270b62 0x2244aa85ed0bd6) (w 0x18ec40d897f012e 0x3452e41458016 0x14a41d880350b76 0x177c2f58145131e)) (q (w 0x206c2a9808912aa 0x83c414888b0c76 0x16cc005809712fe 0x8043dd400d824e) (w 0x1404081857302ea 0xa3431d881b0a0e 0x3441484490e8a 0x25c4bf820f1116))) (q (q (w 0x29042ee400d8016 0x6bc46a40899302 0x25e28986030de2 0x1afa093c5670ec9) (w 0x1e1a0a2c0cd018a 0x12f4389802711c2 0x84c5cc814512ea 0x98c4bb800d12da)) (q (w 0x2c2b087cf08aa 0x224058851a804f 0x21741ea84ab158e 0x2c2b084b908aa) (w 0x15843e7879b004e 0x25dc30784550426 0x14cc005896d04c6 0x9e22a80eb001a)))))) (q (q (q (q (q (w 0xa341c68b490ef9 0x2260bf82d90e5e 0x14a401a85bb040d 0x1bc40d780970f4e) (w 0x20b401ac5130c06 0x1d9c40d855304c6 0x25e3c8800b0ace 0x1e4404b82d71059)) (q (w 0x9c2a987670112 0x24040058567001a 0xb5c3978034804f 0x22640887e6806b) (w 0x9e1318027001a 0x2edc13189010e99 0x36006800b004e 0xc4c06a822b1111))) (q (q (w 0x112422289d8804f 0x2c613187b4812f 0x1e0a075c2230a3d 0x27240f34145801a) (w 0x98c25e87c88363 0xb7c16641ef8e22 0x29242e4420185c2 0x18240da81af041f)) (q (w 0x15a45598a8d0a26 0x123c42842138c06 0x1eda170c2630f6e 0x139c4b842ef84c6) (w 0x2b5a1d8c3fb067b 0x17cc2f483f10492 0x1e240b188e8877f 0x1f7442782f90662)))) (q (q (q (w 0xbbc17086f909d2 0xbbc01883b1174e 0x7e2170c2ef091e 0x107452b41f98842) (w 0x58c1ba43b1883e 0x343de43d38612 0x112408d43d5891e 0xfee5e280de87e3)) (q (w 0xf8a20ec17d1105 0xed41ef441f8ca6 0x193443d87e68843 0xbb416085bd0bbe) (w 0x8c4185833f0542 0x1d2c5b981fd04d6 0xda406d81ad0576 0x8c40de82d08463))) (q (q (w 0xdc2118c78f0696 0xcfe1a582bb05f2 0x192c3ed85a10d59 0x1af430384e9124a) (w 0x6d43e983830fce 0x8c43b28277067e 0x56c070800d0f7a 0x5fc3c7817d0dfa)) (q (w 0x36c08b81750e36 0xb641c6423187aa 0x34c36c433f851a 0x1e8c3e4437181b6) (w 0x25221bc78f001a 0xa344b1897d0b26 0x22421b874d0e96 0x10de00589770016))))) (q (q (q (q (w 0x1f6c50c83b510ed 0x10dc3b289a90aba 0x1f2422a800b0112 0x36432c4089801a) (w 0x11560b98658886f 0x20c21eac3d50cd5 0x1b6222fc8890182 0x1b6228fc07700e6)) (q (w 0x14d22b9c0f301e2 0xd43a645358bb6 0xd63a5855312ee 0x64c07487e50395) (w 0xaec1048201130a 0x1a1c34e80d90632 0x296c25987b10e36 0x1eac3ef87d30ca6))) (q (q (w 0xbe401a81d90552 0x72c21b8aa48397 0xde41ba822505f2 0xdea0e5c1670696) (w 0x296c4f3420982b6 0x1eac3e986530a4a 0x70c23b87da8633 0xa5415182cb0db2)) (q (w 0xc6430181b5057e 0xde417c82bb0326 0x59c1a584a50cda 0x1e3c0e581270eca) (w 0x12cc4cb4319886e 0x9c4136866d13da 0x1f7c0e5887b0eca 0x134c3c781670552)))) (q (q (q (w 0x5020e5c3190fce 0x1c6c59d80d902e2 0x265a2ddc4b309fa 0xdd410085bd844a) (w 0xd2c0b383790fa2 0xb3414f8b8e8403 0x1fac5d782fd05a2 0xd2c3d587df0eca)) (q (w 0xb5c0e545c982be 0x17b62f08a468bd7 0x4aa335c5e51609 0x4f42ef8487093a) (w 0xa8c33282c105d6 0x2243de8113111a 0x4ae16b866b0576 0x1f242f584b313ad))) (q (q (w 0x15cc07e8231027b 0xaec04487bd0256 0x2a6c446412b85ae 0x2243de812b022e) (w 0x153c20f412b85ae 0x19403d888d1676 0x123c09e42eb806a 0x2243de82bb0256)) (q (w 0x11540e5412b85ae 0xbac086413d85ae 0x1ef42b982d7027a 0x72e09581ad0112) (w 0xbf429284bb1101 0x1c6c3f5887b04de 0x1bf43f3815b02ea 0x107449d81110f1e))))))) (q (q (q (q (q (q (w 0x72c3e4848f07aa 0x1b643e9865308ba 0x64c0d681af0ae6 0xb5c04487bd0256) (w 0x4f40864035806a 0x1d4089848f0f92 0x1ef416b803501e6 0x4ae21b80358112)) (q (w 0x1aa42d28a170fd5 0x190c45f84e10fb6 0x1f7c2e984530fee 0x80a09ec3530f56) (w 0x9d42608b2d0ade 0x1f4c0d783e90fb6 0x1eac1a9813d170e 0x2243de8573017e))) (q (q (w 0x34c36c815b111a 0x1e3c16b810301b6 0x1f240be86fd02fe 0x1c6c25684bb0256) (w 0x46a0e5c03501b2 0x13a438183c9174e 0x72c3f386071262 0x15cc081812b0f92)) (q (w 0x34c36c80890f7a 0xc62095c03501b6 0x243a0e5c74b117a 0x22340958115091e) (w 0x36c069871b0ae6 0x1ef416b803501b2 0x243c38d40358112 0x45406c848f0257)))) (q (q (q (w 0x9d604487bd021a 0xbae1dc89330fb5 0x1a8c18cc6b90789 0xbac3d886ab0d02) (w 0xf8432983a90756 0x12942578b3b162e 0x2243de87ab0fbe 0xeac18c42eb8dfa)) (q (w 0x1a8c49a83e10752 0x55a18cc6ab0cfa 0xc64212809d0262 0x12b40ae890907c2) (w 0x13041af871b0976 0x123c0888b2f01b2 0x15437e82eb0f92 0x9d4032851f00ae))) (q (q (w 0x1d9415487ab0fbe 0x543f38035024e 0x2243de80f30082 0x2d140718b60813b) (w 0x4f40af88c108ce 0x2fc06c871b09c2 0x1eac3ef848f021e 0x1bf428f80f30082)) (q (w 0xd43b2834d0e7a 0xf9400a80890f7a 0x24cc329413187d6 0x108c3ed83d9079a) (w 0x23c432381bd0386 0x4c43e484cf0876 0xd343b280890f7a 0x21f2098c035024e))))) (q (q (q (q (w 0x6fc257883904e2 0x1eac3ef89ed11e2 0x1f24269834d10be 0x1e3c09880350eca) (w 0x4f63f3809d05aa 0x12ec256815f1751 0x123c08780d90e36 0x1bf428f8131027a)) (q (w 0x1d943d587df0e7a 0x2243de80f3002a 0xd416a878f069a 0xeba00ac09d0fce) (w 0x1944cf87d30b22 0x36c2fb811b021e 0x29541e38487000e 0xed45c587db0c12))) (q (q (w 0x2243de874b090a 0x1e01a81270eca 0x1944cf85690fa5 0x152428987d2813b) (w 0x18242d0809d133e 0x27603280890f7a 0xed42a885f70911 0x1f6c304810f013a)) (q (w 0x191c0de81c30b42 0x1ef400384c111e2 0x1d9400a83710112 0x1e3f3834d006a) (w 0x4c633685bd10f9 0x28dc4f688f1037e 0x1c24787c90966 0x2243de82a90fbe)))) (q (q (q (w 0x1f9c1a680350eca 0x17244df8a8e800f 0x176c14f81c109b2 0xb440108427146e) (w 0x15cc24d88c1059a 0x1f7c1a6800701c2 0x2243de82a90f56 0x1e01a87650fce)) (q (w 0x146c19c80dd0fa5 0x176414f81c1126e 0x136416682d1052a 0x15cc010835f09c2) (w 0x28dc3e483d501c2 0x2243de87ab0fbe 0x1f9c093801506e2 0x1e3c16a80350eca))) (q (q (w 0xd7c40240dd800e 0x287a0aec0e1027b 0x12bc3ed809d0846 0x23c40de81c30382) (w 0x1f7c1af899d10be 0x4343e480890f56 0xb5406e815d07aa 0xdc43f380070f1e)) (q (w 0x1e01a8765002a 0x1b41f140158396 0x3a4355851b0cba 0x80426384d101c6) (w 0x12cc3d587df09ee 0x1d9400a82d50f1e 0xd409384af0552 0x10e45398156813b)))))) (q (q (q (q (q (w 0x16ec27e826b0232 0x19b40b382f906f2 0xd43b287ed0dfa 0xb543c7809d01bb) (w 0x12428d409d802a 0xf7c0b384a50876 0x4641da84c107c2 0x1174332874f101a)) (q (w 0x194085851f0152 0x1fb437e8437013a 0x1f7c00a82d50f1e 0x1d9404487bd0c0e) (w 0x5601a8127000e 0x1e3c024c2d51179 0x1bf403b80dd013b 0x1ef42b9874b14ce))) (q (q (w 0x1de00380150112 0x1dc26384d10d55 0x70414f865d095e 0x15cc16882cd0042) (w 0x1eac3ef801501c2 0xd43b280890f7a 0x1d2c1a5809c802b 0x563e48015000e)) (q (w 0x123c078845d1275 0x1bf417c88c280ef 0x172439e83730e36 0x288c1a580210eca) (w 0x70414f829d0cc6 0x1e3c1a582d1059a 0x843b287ab0fbe 0x1d2c07085730092)))) (q (q (q (w 0x2243de8007006a 0x13a4218864a813b 0x123c04e893b0be6 0x1ef400380150c0e) (w 0xebc3e940dd8112 0x19428f807d133e 0x1dc01a810f16aa 0x24c41da893b0bee)) (q (w 0x1c0c06e811b16c6 0x1c2748607013a 0x5404487bd091e 0x9d415c852e80ef) (w 0x119c02b87d30746 0x1dc05f8371170e 0x17dc22985e51262 0x37408d8b631276))) (q (q (w 0x13a4303809d0e06 0x2243de848f000e 0x3f41184007802a 0x1c04487bd0ae6) (w 0x5f40b8812a802b 0x1f9c43d82770dfa 0x168414d405782b6 0xed449287ff0fb6)) (q (w 0x13a449d89310be6 0x1d94003812700ae 0x1e3c04487bd006a 0x1bf40b8865880af) (w 0x1c3b2834b0fda 0x1cf201ac0350f1e 0x3fc00a40778696 0x1ef42478057000e))))) (q (q (q (q (w 0x5601a87c90112 0x540bf81730255 0x15544f04007800e 0xd6259870e802b) (w 0x15e5c3840b072d 0xe3a04ec9b50a39 0x12e44de40dd8512 0x105c2cf40fd8956)) (q (w 0x5d446c410b847e 0x1dc4274886b0ef6 0x22a4494412790a6 0x16ac4d286510826) (w 0x4ae2a987bb0e4a 0xfea0aec28b0505 0x1b4c29b41cb8bca 0x27c441c42018d52))) (q (q (w 0x8fe4cd86368463 0x296c11088790461 0x122c06383a315ca 0x1ddc5b284af094a) (w 0x145c0ec85330ed6 0x14631d80508463 0x132a01cc0390481 0x130444b877b0e32)) (q (w 0x906274877d09ce 0x9d649e85230995 0x29ba141c0d71721 0x134c4e2416f82de) (w 0x20d44cd877506be 0x1d44028877d06a2 0xa2c3fe877a8517 0x1dc43a880510efa)))) (q (q (q (w 0x1d442b3844a80a3 0xae61a486608517 0x1dd44cb81c31309 0xde41ba823104e2) (w 0x159c259834d16ca 0x1dd2118c7770ef6 0x209c4e2860d047e 0x17fc2c7823109f2)) (q (w 0x1d443bd834d06a2 0xbe448c84ca8463 0x1df430c893d0cda 0xa2c258877b0462) (w 0x1463b880510ed2 0x1ddc26983590261 0x1c1c55e87690486 0x1dc4258877b0966))) (q (q (w 0x2ba437286368263 0x1c942ff8131064a 0x1c1c258877b00a2 0x1dec1a887710966) (w 0xd42098c7710962 0x8c6258877b0b1e 0x8c4098856f06a1 0x1dc402884b10ef6)) (q (w 0x11a4435839480a3 0x9d43bd41318ee2 0x1df4098876f0476 0x15b44ef405180a2) (w 0x224c3b74131851a 0x1dea118c051001a 0x5d409588d9086a 0x14427a8231024e)))))))) (q (q (q (q (q (q (q (w 0x15c405b877a824f 0x123c120870700a2 0x2de02881750ed2 0x21ac3bd896f11d1) (w 0x1440ad8175016e 0x2de3b481270efa 0x144435848f10b5 0x230426c86728257)) (q (w 0x13244a987d10daa 0xed4497423b869a 0x20e4070855b074e 0x9bc11d89fb0daa) (w 0x109c307899102c6 0x124c1a689530fde 0x140c22784130dd6 0x1443b58777112e))) (q (q (w 0x49c3be812b0ef6 0x2dc093877d1082 0x343b740b78ed2 0x2dc093c051091e) (w 0x8ee4cd8834816f 0x15745c58a3305a1 0x141211fc34d0386 0x4ac3bd812707b6)) (q (w 0xda442982310efa 0x14602884f5016e 0x1b3a05bc0350f65 0x180411941278102) (w 0x1a095c17f05aa 0x1c3c39a812b097a 0x1804093423181b2 0x1c8a093c28d0656)))) (q (q (q (w 0x21a401a4233906a 0x1cd409581270f66 0x12dc387412b85aa 0xda454b817310aa) (w 0x226a120c12b000e 0x4ac00382410652 0x21ec4d889fe8483 0x183c4c8814d13f6)) (q (w 0x9d61a987ef09c2 0xa7412884b91071 0x254c13a82cd05a2 0x1364270860f1322) (w 0x1d1a13ac3530fde 0xd6459b84fd044a 0x23a447b89b310be 0xa2e1a9816706f2))) (q (q (w 0x21120d8c1bf0361 0x12402842eb8196 0xc6627586288093 0xb9a09dc0cb0275) (w 0x18142d585130ad2 0xd4645b805085cf 0x1ed21b8c0cb0e1d 0xdc442243958ac2)) (q (w 0x20d41d7c2f90662 0x16141d487308793 0x28e45a68371157a 0xa5c3ac83c90f6a) (w 0xa3416c838e86e3 0x1421b8c371075e 0x13ac51243af8656 0x23ec32143c989ca))))) (q (q (q (q (w 0x10521eac34d0386 0x22221f0c5130ad2 0x3c438143e98fe6 0x8f614f823c87d7) (w 0xe3a1fdc0890f79 0x95a093c32b024e 0x93c2d281c712c2 0x343df41c786ba)) (q (w 0x95e006870e849f 0x1eda195c00d1449 0x98c3d94413801a 0x105e1868692882b) (w 0x22220ec2630e1d 0x12c43e5441f8962 0x10c61848844884b 0x1cca21ac4b107f5))) (q (q (w 0x2a4c15782b301d2 0x292a21bc2970006 0x2a4c44c80e1037a 0xb3411e82d08897) (w 0x11244d0423d8006 0xf761da83dc88ab 0x12f4245c6b70a09 0xc18986ae893b)) (q (w 0x12de06280cd0627 0x1c3a263c0b10fa5 0x1e0a265c783061e 0x13bc43f44cf84c6) (w 0x12c43b244e58b6a 0x147e25886588a07 0x2e522b8c2451729 0x30c0e5459f85f6)))) (q (q (q (w 0xac2061c5e101be 0x271a06fc8b508ca 0xd0c15c41cb8746 0x98c25e80888573) (w 0x16d627183b68747 0xeda194c32900a1 0xa744ff45bb89da 0x172648283b68b7b)) (q (w 0x17ae2598a8b0c69 0x165c2ca85bb1459 0xcc43908635127a 0x1c1428186210c0e) (w 0x1e522cbc7670966 0xedc4d2880103ca 0x5fc0c889030892 0x1d642748607091e))) (q (q (w 0x1d9c2cb875b001a 0x7961af88088323 0x1d622cbc031076d 0x13dc10045bb8016) (w 0x134c14542018876 0x172648185c88517 0x11d62d984750c99 0xa9206cc0d900a1)) (q (w 0x142152c3f909da 0x2bb415842a38546 0xdd41bd8247147e 0xb5616a8050848f) (w 0x1421fcc56b1235 0x18e402841a98352 0xaf615e80508c53 0x142160c2c100a1)))))) (q (q (q (q (q (w 0xc6c02842bf857e 0xc9e19380508637 0x142161c2c300a1 0x34c02842bb8576) (w 0x36e06d805081a7 0x142300c60100a1 0xb4c02846038c06 0xb5e16b805085a7)) (q (w 0x1420d6c1ad00a1 0xc8402842a18542 0xc8e19180508643 0x1420d7c1af00a1) (w 0x6d402841b38366 0xb6e15482da836b 0x6ea0dbc2a9036d 0xadc02841bb8552))) (q (q (w 0xcde19b8050856f 0x14231cc84700a1 0x23d402843338666 0x199648b80508cb3) (w 0x142335c91500a1 0x248c0284673910a 0x1a4e49380508d0f 0x142162c2c500a1)) (q (w 0x207402846ab92ba 0x8be11780508d5f 0x14235cc72300a1 0x209402846bd917a) (w 0xa9e15380508d7f 0x142367caa500a1 0x20fc02841238246 0x127e24f80508dcb)))) (q (q (q (w 0x1421ccc39900a1 0x2aac028454f8a9e 0x1bc64a180508dd7 0x142383ca9b00a1) (w 0x28ec028457d8afa 0x1c8e58580508e33 0x142358c6b100a1 0x11ec028415182a2)) (q (w 0x1ace359805088f7 0x1422bfc57f00a1 0xe4c02847259216 0x1cbe45280508727) (w 0x14211bc23700a1 0xaa411a47339076 0xf0e1e18050846b 0x14219ac33500a1))) (q (q (w 0xaa45af46178c2e 0x8ee154823a8e8b 0x142109c21300a1 0x17b40284007800e) (w 0x8c611880508553 0x142093c12700a1 0x136c028412b8256 0x906120805089b7)) (q (w 0x142119c23300a1 0xfe402843e187c2 0xeb443288ea80a3 0xa9624782a4875b) (w 0x20c407181990625 0xfe6404888f108a 0x4aa2f6c2e70f6d 0x2bba1b8c17f06e2))))) (q (q (q (q (w 0xbe407180e9084e 0xe3c40486430fde 0x183c19f828d0682 0xa5c46d8a4d049e) (w 0x1cd43dc82d90482 0x5fc1b883fb0f26 0xe6416a81228483 0x11941fc83290462)) (q (w 0x113c3798567126a 0x1fbc2608ac10872 0x1ee425e825706be 0x1d640bf837107f6) (w 0x12dc1fc42318482 0xfe606c87228733 0x93c39a87b90732 0x12f412b82f90462))) (q (q (w 0x9043ac837107f6 0xe6444783f88733 0x1cd417c84bd04ae 0x8c4127837107f6) (w 0x5fc39a80488733 0x26b225bc231049e 0xce45c7818508c6 0x31426e8b9b0382)) (q (w 0x223c05c8845019a 0xca41fc4747852e 0xe643a384bd04ae 0xfec3c987350f72) (w 0x93c120875906e2 0x29e43db43998462 0x280a1fcc7350386 0x70c3088aeb030a)))) (q (q (q (w 0x2e6c1678b8f0382 0x211406680c509ba 0x1e4c3dc84b7052e 0x9043ac837107f6) (w 0x9041fc87588c23 0xd0430882f90716 0x8c4127817f0732 0xb3c14b82d487f3)) (q (w 0x184417c838907f2 0xfe61cc834102fe 0x95a308c2d50711 0x29140864747897a) (w 0xd6c348474b871a 0xfe23a7c66306aa 0x2b243a7475181c6 0x12dc26e80e90ea2))) (q (q (w 0x1d641cc83f9058e 0xfec3c987b90482 0x262c15a424186e2 0x103429542b5819a) (w 0xb0a163c5910b9e 0x105a190c2a10642 0x2df4331437185fe 0x183c2304399971e)) (q (w 0x3ae11380ea87f3 0x192a113c17b0091 0x1036303861f09da 0x294a044c2630111) (w 0xb0220bc3b50a72 0x1d3a230c5df0bde 0x176c22c82cb0f4a 0xd04415829a896f))))))) (q (q (q (w 0x3a4167464b91fa 0x6740f647518382 0x28023b4c56500da 0x3441f9476b8752) (w 0x18d43de476f81ae 0x135a3b8c2f90612 0x33456d88890572 0x232c18585c68573)) (q (w 0x1d6414a893889af 0x1dde0c982c08eeb 0x1dee19b80d9057d 0x3761b0873501b9) (w 0x20c414282f31671 0x1c3c39a80cb11b6 0x15742f68a38850b 0xcb414242f38eb2))) (w 0x2541b180dd06a2 0xdd8e6a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,16912449588),(4,139103322169537),(5,852055),(6,1843287),(9,119860593524869),(10,59380540940356),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,69827377405997),(23,7674638256168252850309),(24,1139534415481471191),(26,117658213949526),(27,69823350931504),(28,8707750515283405938852),(29,2150098844208105591415719610859524),(36,1148524018724503604),(40,8523427192483970621492),(43,32947139749148716095815684),(47,9408979023550479835298),(53,1787965339506745350),(59,4362412049),(64,1139536612759576738),(67,140204511649982),(68,1015895),(71,8302007711854417330324),(74,140200686117036),(75,1026944424730042468),(78,20605143555358485742725729717542469676),(79,936835043887792261),(80,10133946421),(83,936854835097075848),(86,1573027),(88,139103523487844),(89,12886237286),(90,56628070391816),(91,123159664885846),(92,56629010014249),(93,37480611550192178326708252),(96,262463237855265752723526688774),(97,77078097902025242429817047),(99,139103724937380),(105,10000425012),(106,69827377856572),(108,10537312308),(109,10000310324),(110,77076917076195901367910486),(111,37782916828106973583417394),(114,68917036616036403089145884),(115,1130522268155822230),(117,468429893160804397),(119,7748474768760792842387),(124,16980566252),(125,139103590449315),(126,37782843005090887818035216),(131,56629211340841),(133,138554371768461),(141,1135026966690889852),(142,4501284810151336230941),(145,58337607600927875240460340),(147,9334921797191058325556),(149,1139528366421622836),(150,122608030015634),(152,1148544912532709545),(153,105015239254048),(154,3557040157),(155,626460531142294351367260741768),(157,8389042205),(158,8523595798),(159,1148541614736162970),(162,123709420994624),(164,4501275802401721557015),(167,454899300049502253),(168,1031430429486587956),(174,102266460979345),(180,123705862881296),(181,53882177339442),(183,53332622712849),(192,1819512527936544812),(193,9408974452874400833575),(194,224307217989731),(195,10133970982),(196,4058770141607484596265),(199,1335399),(200,106114147401768),(209,10773132750418941878276),(210,10773348923201055662084),(211,7181500517),(212,95119098552372),(214,92919806599220),(215,125905424130100),(216,468401852191678500),(217,125905692565556),(218,125905155432500),(219,774711505958502453),(220,1026915284316102788),(221,1026915284114505781),(227,572014334193319983),(229,70126146709422142042578964),(234,105014636109975),(235,126454307037212),(242,8523259926),(247,123155772080215),(249,88515048620080),(250,972878685790273671),(251,9076870068535266394247),(252,69827377619015),(253,1139536605309476884),(256,2576168109073645569105733492506690),(260,88515048603696),(261,307041168638452088749129302044),(263,4990062093292194452270970297450628),(264,17047216301),(265,8781713155606768705588),(266,139101174259764),(267,123709488210113),(268,307041169819174324852864073756),(269,14610042008051426590736),(270,1567320846488952860),(271,102266259734690),(275,1148524018724380724),(279,631407757753825333615898296372),(280,1013427576855584854),(281,1139514072167153716),(282,73753182900152591254356021),(283,9335079414381587628084),(285,1139537714687049781),(286,3910988990995329368068),(287,67103352950395507508256809),(288,123709421002838),(291,17614096554156082120668584334258864148),(292,1130525566757953671),(293,38388006918186353922916405),(294,10847144909993683369990),(295,139653077975166),(297,869298094524932256),(299,123709420699676),(300,631425288912419899384035377314),(305,2072663),(311,4362461201),(313,106113677393948),(314,572025879266869313),(317,127008962699471),(318,9335115469570778382486),(321,7969714102104635875461),(324,106115355779234),(325,572015433302425665),(329,29140413980717),(333,495453140528185385),(336,12550823988),(337,12013690932),(338,9408947489559142949079),(339,8449478083852492767284),(340,1130504672546816052),(346,4026966021),(347,103916265316404),(348,2150183035313783613622845842980885),(349,846777896022474804),(350,9002857885867223318580),(351,9002857885867223187508),(352,9002839868169239298100),(353,9002857882567748780084),(354,76471679362589149803741236),(355,1044961021390094500),(356,4058752127208035762239),(361,106115288604724),(362,12953526324),(363,12416524340),(365,105565532782645),(368,1139537164662710374),(369,140203236565158),(370,118780872928278789386240038),(371,1148544913941840040),(373,4026966045),(375,139103657705574),(377,9408803343580915376214),(378,1148553159809392795),(387,1013427577258508422),(389,105016045478050),(392,14905446626656480772125),(393,309517048606306346713332465668),(394,139103590383803),(396,140202833731744),(397,106115557187636),(398,869298643609600157),(399,37387757854749),(400,9002853371271070253108),(401,139100906020916),(402,1139514621251829917),(403,106115557072948),(404,106115556941876),(405,1013429777288773836),(409,851275997957562420),(410,139099899183156),(411,139100905775156),(412,1842008532686258180),(413,9408884439714182652111),(414,123709555400911),(415,106115624149152),(418,68723839295520),(419,9334899235208362090564),(424,869298643609600052),(427,314468809833471633322033012780),(428,8523595835),(435,139650796069038),(437,1040432680737775752),(440,15089999660526313381934),(443,127008962273404),(446,9076901588234025877654),(448,609131485068614060672138862687),(449,69823350833181),(456,80273342496835),(457,9113736533432499208244),(458,125358687723606),(459,3911083585281550499844),(460,67294317479540830730241418920158445572),(461,887298196832829572),(462,896305396087570564),(463,950348591616016516),(464,124804368744580),(465,712733),(467,6979952710),(470,55528894136325),(471,139101174472756),(472,69827377635407),(473,15302434948),(475,981897982156013608),(479,9261301474976778084557),(481,139099899207732),(482,12027736550504854511622),(484,9408852910117939150934),(485,609136323133350497794323972231),(487,1148544913942167758),(488,126457663250566),(489,562985691710398481),(490,572017632728326185),(493,14966317181),(494,896273505820639240),(496,127008962355252),(499,15053106172379766816834),(500,292768064666509353),(501,9076811514592278274195),(502,9335065929974206136480),(503,15053020595190753755202),(504,9298172442926567243900),(505,923326993851793540),(506,563017030409134125),(507,932334193106534532),(508,314474552710721136029979852844),(509,16913186940),(510,986377388634980484),(511,1139514613868953628),(512,4612172464368527228981),(515,140202833797313),(516,468430992672677956),(518,140203706245335),(521,126458938441830),(522,139103255052384),(523,67103352950386711415283774),(524,8781663611061588770958),(526,139102583488540),(527,16912228439),(528,109408386842632),(530,139653010145405),(532,123709488226489),(533,16040190086),(534,631421359682109179315149471888),(536,68723839246356),(537,1071986467445186736),(538,16913186913),(539,38387305775271218646384658),(549,574474001885821943895133003829),(552,125357211328576),(554,8302016732800856096832),(559,32038969428721474224758790),(560,1112490274037334068),(565,35738154770449),(566,722987208302000453386596843557),(567,8781713125361339580448),(568,139648446742625),(570,9408965512754483560623),(571,140203236565127),(572,88255274473449086593105960),(573,1139516820946059316),(574,5503361029),(575,1148557009174143191),(576,554003234286264358),(578,999917878962077846),(581,1013431976445083676),(589,69826370871318),(590,1013431976445583424),(591,118207835955252),(592,1139538264443338948),(603,2150192940648704214785791883526148),(607,9408708773486836072605),(609,1148524019194282141),(610,122408425186410819356295234),(611,125358687879268),(612,562985691710447648),(613,7896071240446439505981),(614,6789194548878142374023),(615,139102583783488),(618,869283245211426837),(619,631425893670504636228209975458),(621,963852242866847796),(622,562979093835259945),(623,119686054439279543999332385),(626,9408979023553030185167),(633,628947897160002727845331353750),(639,74357239909522245437104278),(641,138549740183592),(644,123709958054045),(648,76473634987712128990503090),(650,15436906723),(653,3911115110478472429574),(655,16912711777),(657,17114833125),(661,1062977070777794724),(664,2576128482901506729126833940480006),(666,56630419374121),(667,13503588686185123004494),(669,896276805966422114),(671,963850594338021462),(673,5756041750219114160188),(674,10773132750418941878293),(677,70126220825214540153864254),(679,125905423982644),(684,477438192128532521),(687,1148541614534877392),(696,262474118076943804446558969862),(697,1135025313731870844),(700,58830784634918),(702,9372085486470296272948),(703,1148557006153785396),(704,68726725025851),(705,69827176546369),(707,563007134804754509),(709,32947139744644019507281964),(710,1639378441399271468),(715,626465669925717569015834279976),(717,139105000005837),(719,17614339910880350967769306588158156806),(723,963863238788849750),(724,1648386740299874350),(730,68010305569566948811145256),(731,34088216076307),(733,117659019313192),(734,37782842924017846376054828),(736,140202833797277),(737,454896551270432809),(740,68010121106634756729339944),(755,314474552821518694062750154812),(757,9335115456923239718952),(768,16980549684),(769,16443547700),(773,722988418740655753939327975428),(776,869299194304921652),(779,869298093182582836),(784,139102583586856),(785,74357940935341591244529842),(788,1098984423897145396),(792,68723436593188),(793,16980123821),(794,16980476092),(796,139104999415860),(799,572024227247915055),(800,4686022491057880162372),(805,9408839333890665005097),(808,140203706269886),(809,138553766936645),(811,1751936540138848260),(812,869295894763405364),(813,1769950938648330244),(814,1787965337157812228),(815,139654889193501),(816,1751958533056086060),(817,1823994134176776196),(818,846777894210412596),(819,486445941139210260),(821,9334899279187552010292),(822,6510092348),(823,3252501),(824,3318037),(825,1139514621251829812),(826,3318043),(827,3350811),(829,3219749),(830,3252517),(832,3350821),(834,252559716987521837668862312452),(835,1022420481855488052),(836,1769972931565568044),(837,14352044320389790793794),(838,1783483730447679532),(839,14499618272979467206722),(840,1819512527466643500),(841,1022418281489924148),(842,32038674262801896899411984),(843,56628405936150),(844,3350833),(845,1837536825003573292),(846,3350845),(847,35738288889877),(849,3252551),(851,139103590424733),(852,14942340130748496445506),(853,963868736682508340),(854,60480052568105),(855,140204712624180),(856,9408979010356273111092),(857,1112492474402766900),(859,123705863176220),(860,9335079425378516009012),(862,9408708773485896532020),(863,9408978994413287260212),(864,80273342496875),(865,68723839246372),(871,1031427680103465012),(872,1026900988382969956),(874,4095636594410358423596),(875,864771401797632064),(876,1134987379439861884),(877,1143994578694602878),(878,963850593599782998),(879,1035908187637710950),(880,1008886589873487968),(882,139104999710772),(883,657604719426961424),(885,139103590129716),(887,999917878962151559),(888,139102919041076),(893,9408974510600371904551),(896,9408974512256620175567),(897,9076811514592278274198),(899,7969961814928219332660),(901,69825901010985),(902,16980418683),(908,1139500876215517236),(911,1013429776952918153),(913,77077322904563872234111028),(914,6789185535631103860788),(915,563007134804353069),(916,307041168638452088749129244700),(917,1176501089039917271056484411686916),(918,54429382639636),(919,1139511871801630772),(920,3984965149812410720297),(921,1139511871331786804),(923,139653278580823),(925,1139538264174731440),(926,35738288988177),(927,8523265057948307865736),(929,55528894308372),(930,851272699623800885),(931,123709420699773),(932,139101979811997),(933,3914975526336192172324125204095014),(934,138553901154409),(935,32038969473756369778688004),(936,3355779079),(939,3837377668281373466660),(945,105561505751093),(948,55528558764037),(949,563007134804451364),(950,3837377668281373466665),(951,923326994590113926),(952,8707827020394528219189),(953,98531291680774055686422596),(954,7896012700246877061142),(955,9002839868168164769829),(956,16616688747296235092697038377055305734),(957,9335151480773127938100),(966,14905446628856040955950),(972,2150098844208105591415721020260358),(974,5838979122),(975,1013428677844263047),(976,5839003698),(978,468430992672440327),(980,1071984270032773325),(982,8523538485),(984,1837526928593633346),(995,794711),(1004,1008885487811174433),(1008,534855084334876789054897160287),(1010,468430992873914404),(1012,4362567712),(1013,4362567709),(1015,69827377741886),(1016,8523849822),(1017,2398355985748044619813),(1018,1148541614467293329),(1020,69823350849558),(1021,468430990793293846),(1022,8523849825),(1023,140203706269907),(1025,8254898198),(1027,12684107805),(1028,4161183766),(1029,5838979125),(1031,69823350874141),(1032,1040471),(1033,609133602681357510002217107588),(1034,101709120962600),(1035,495453140528439366),(1036,140204713083068),(1037,10939777129),(1039,7121298999747663904928),(1040,57181382934548),(1041,653663775765776084064775749636),(1043,69827176415297),(1044,15436906601),(1047,833251697265803292),(1048,3557064724),(1049,626473226744986175303966031908),(1050,16980418748),(1051,139104060145843),(1052,262470492037476332793191841836),(1054,869299194305118377),(1057,468429893160902701),(1058,4026966036),(1060,1148557009710989502),(1061,9076843046387410395302),(1062,9003056068993060470933),(1063,16980222140),(1066,963858837386477632),(1067,88521222914112),(1068,110016824845891426551627796),(1071,69825498669118),(1072,1139541563179573456),(1073,1139532766213980314),(1074,4563820564),(1075,16980476083),(1076,1139516820946288797),(1078,4362485798),(1079,4362567728),(1080,69823350849574),(1081,7121289990348647751840),(1082,7969822190145429897349),(1084,274854729019115366590001463342),(1085,69823350833184),(1087,1148557009711120606),(1088,4575283464424686755886),(1091,69827377741889),(1092,4026966052),(1093,15436415081),(1095,4161183782),(1096,95668787273862),(1098,3837377660034230853670),(1100,69823350874150),(1102,8523259942),(1103,8523825246),(1104,468396903785209861),(1105,125357211033664),(1107,127558852305022),(1108,130857454665901),(1109,139094999343145),(1110,1148555905367113890),(1111,9408839394919600980130),(1113,495453140528119846),(1114,4612172464368527114300),(1116,12886466733),(1117,1139538264443338916),(1121,103364630290565),(1122,17046446167),(1123,69825297104947),(1124,5839003686),(1125,1148557009711120574),(1126,3557081110),(1127,9076770979996205047831),(1128,8523137046),(1129,56631627259945),(1131,4362510374),(1133,138552827674710),(1134,140202833731774),(1135,88515048620092),(1137,130857454641328),(1138,13825794191),(1139,74357719601440902302318798),(1140,69823350931488),(1141,454892702778163205),(1142,572025876313808919),(1143,122604069830694),(1144,69825297104934),(1145,114905944981512),(1148,314470321470415540720478142508),(1150,468430990793490473),(1151,972865490375475223),(1152,8523849815),(1153,1013428677844263072),(1155,1013430327178879136),(1158,972878685320429701),(1160,3984965149812410785837),(1161,9261310487120478986302),(1164,139105000005820),(1166,843863),(1167,9076843046387410083975),(1168,9408911461310067622054),(1170,140204511650014),(1173,90716689440866),(1174,1013428677172789343),(1182,140204712845519),(1183,572024227046481959),(1184,8301827554674377588872),(1186,499956738612125764),(1187,1139544861982556283),(1188,59380608065637),(1189,9408947493955041632418),(1190,123709554950239),(1191,292768064733552672),(1192,1148553161353314526),(1193,69827377872958),(1194,9408947485158747242658),(1196,9298194926832661831741),(1197,17614380552460606341468262458105921544),(1199,9408979023553902657698),(1200,57181517258799),(1201,1148547662855143593),(1203,9408979023552426016954),(1204,12684009508),(1205,139653278580805),(1206,139653278580841),(1208,123709958062287),(1209,140202833805519),(1211,138553766936681),(1213,8389140509),(1217,37387422310420),(1219,117660629925952),(1220,2535563673064706714421764238442528),(1222,4161232934),(1224,563017027993190445),(1225,1148557008100319422),(1226,139103456190638),(1228,468430992672604201),(1230,8523726945),(1231,6778568712),(1232,981897982156210240),(1233,8523227183),(1234,140203236532443),(1235,1144000075715813441),(1237,292763115857453076),(1239,9408965508355497582782),(1240,69827176046639),(1241,69825296998447),(1242,37480722203628425615786028),(1243,37480722203628425615786033),(1244,128108541542441),(1245,3984965149810598518789),(1246,262472305868950137102397882384),(1248,8265105216507944796296),(1249,58830852235300),(1254,4501496501875354517541),(1256,3837386693622905561120),(1257,9408974506756511072358),(1258,3837386691975785865248),(1260,1026940575633997924),(1261,1639378441399312433),(1262,12818202662),(1263,1148545463832150192),(1265,57181383270436),(1267,4575283472122610466865),(1271,3837386691973973835783),(1272,69826370871355),(1273,140203236507838),(1274,140202833797265),(1275,126455716831366),(1276,468430988847120392),(1277,572025876515348512),(1278,4612176966317611827237),(1279,37782842924017846845816876),(1281,67076786372629),(1282,69825297096763),(1283,1144032512986611838),(1284,1148555359436914878),(1285,6510207008),(1286,4362469408),(1287,69827377766462),(1288,1044941228771451043),(1289,53332622827552),(1292,140203236565190),(1293,1148557009711014095),(1294,269902968788186869195566759980),(1296,127557308907629),(1297,14905446628855839596585),(1298,981902380337037398),(1299,21103644601263457654040081686669410348),(1300,139105000128717),(1301,1139544861982556347),(1304,56631627472937),(1310,138551350796352),(1311,292763115857379348),(1313,495453140527947798),(1316,14027366532),(1319,123155772317792),(1320,468430989316923428),(1322,69823657410009289765077124),(1323,69827377872990),(1324,7564011834922329342097),(1325,468427692862636064),(1327,56629211316271),(1330,140204712960188),(1332,7121271971552024608925),(1334,131407076188294),(1338,562985691710398496),(1339,16980590821),(1340,1148544911525945506),(1341,1783494179029631042),(1342,1148538315932745878),(1343,1067410293070250052),(1344,16980082861),(1346,626468995062089370050976153762),(1347,126454307012705),(1348,972878685320413319),(1350,1099008066954502308),(1352,37480722203628425615786021),(1353,69823350874134),(1354,1103503969194827933),(1356,51682885287958),(1358,1139530566855147724),(1360,1008926177124515965),(1363,35737685082141),(1364,7563957791726800871560),(1366,1139534415481462938),(1367,972865490509791241),(1369,1099008066954502340),(1370,972865490374549513),(1373,32040113239455031158284294),(1377,71939609662750368669941926),(1380,3557105669),(1381,53330676531248),(1382,6510092336),(1383,2150098845719558045365482201071620),(1385,1148545462288638128),(1386,126456722956352),(1388,85771571437601),(1390,9408911461862038323398),(1391,71939646596776409689276550),(1392,110016824845891427021455428),(1393,1148545463832068262),(1396,76473561164678446676459677),(1397,1842008535035191302),(1399,170161456337575601869779096912309474443270),(1400,1013431976379072662),(1401,1139544859096760482),(1402,1765472083670319150),(1403,720662261975318589),(1404,68723839320093),(1405,57181383442468),(1407,1013406682913554568),(1409,1148557008301646014),(1411,123709554950289),(1412,15101264017),(1414,140204712976574),(1415,981897982155816976),(1416,139103590703292),(1417,140200484135007),(1418,16980418621),(1420,9261373532570748764310),(1421,631423777755100336306609701014),(1422,1013416031782633648),(1423,9408852905719624155286),(1424,7969862727490079981701),(1426,13691822245),(1428,123709958062225),(1429,123709957972128),(1431,999917878961578119),(1432,69826370846742),(1433,2150098845719447346883892655210500),(1434,55530706485316),(1436,8412679160296561352741),(1438,262470492037476332792856092678),(1439,9408947491206262562978),(1440,1008926177124515936),(1441,105563586043968),(1442,14905446628854698606621),(1445,69825901010991),(1446,454892702778335252),(1447,69822545518633),(1448,123709488234689),(1449,76471642491625597725057088),(1450,8191327264454791561351),(1452,9408870925062982385760),(1453,9408848375174713344096),(1454,9408979015856448610466),(1458,571992889958408224),(1459,4362510365),(1460,1026943871617933408),(1461,1148555359906750654),(1462,15089914069593136472110),(1464,9076870068535266394151),(1466,1148557009174118615),(1467,6789108966739917545608),(1469,9999654948),(1472,468429893160738821),(1473,97315302416444),(1474,37782953708073875216179219),(1475,6778667028),(1476,35738289045533),(1479,262463237744544753136515039236),(1482,262474118076930293647676858374),(1483,14905541226988472623148),(1484,15302197353),(1485,55529364168745),(1488,1062973221010538656),(1490,125359358812256),(1491,123709958062285),(1493,1144000075715584033),(1494,17046528094),(1496,14499618259234564980780),(1497,9003056068993060839629),(1498,125354795409436),(1499,139653412798569),(1500,571992890830880815),(1503,619028357324096069213833412762),(1505,1035947775090065607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9561288255111d 0xa163df80dd067d 0x2fc46680e10e95 0xbcc3db88450386) (w 0xe241408a7905f2 0x1d6406e8735071a 0x1cd435e82850f7e 0x5f424840dd8f7e)) (q (w 0x384039810d0226 0xd2c03b82cd0de6 0x6d414a82a30dba 0x1b3c15d82bf0eb2) (w 0x20d43de42858c06 0xda414280d90996 0xa2c3d9428585f2 0xcfe15182be865b))) (q (q (w 0x1c3a1b0c0d9022d 0x56c0af810d01b2 0x153c2d382850fd2 0x7f4135886e8bdb) (w 0x169c2f680f500ba 0x3d614281af0a9e 0x9ac0b38aff0f65 0x11ac1b983750de6)) (q (w 0x14e02c80530696 0xd340de82e30f7d 0x1dd416682cf0f6e 0x136c160829501c2) (w 0xa1407a875900a6 0x9d43df40598c06 0x1c3c19b82e30f7a 0xafc3c987b90fd6)))) (q (q (q (w 0x1640da86dd0546 0xa1402984db0c06 0x1d640e187b7037a 0xd2c07082d101ea) (w 0x7a4151877680a7 0x16608680650a7e 0x1ef2235c2850fd1 0x1efc2f3891314ee)) (q (w 0x1edc1b6856905c6 0x64c0de81c303da 0xa8c2b382c100b2 0x1ee408680650a7e) (w 0x3d43ac86030f26 0x14e029815b050a 0x14c06c815f0e1d 0x58c379405388d6))) (q (q (w 0x14e235805300b3 0x6d436e84911511 0x18a419482a30c2e 0x1e0c120860301b2) (w 0x1e0c12080b700a6 0x5cc01a40f580a6 0x9043d980f5006b 0x1d3a029c0530f06)) (q (w 0x211415788a1032a 0x1a43a740f5852e 0x1ef405a86f309ba 0xe2c532826b0522) (w 0x38c3da80f505f2 0x2e4466875111a6 0x1e4c3dc81c30aba 0x161411a4069852e))))) (q (q (q (q (w 0xbe4157862d1672 0xe2c3de85e10c1a 0x29e42d58b0d16d6 0xa5c39a80690f6e) (w 0xf742a840698eb2 0x14842e5850d0872 0x8c4dd802b0b0a 0xc4c31987bc81eb)) (q (w 0x181407a42358f72 0x2ce45cd8b4d046a 0x6f42d582e70f6a 0xb3416587b701c6) (w 0xdfc1b182f30172 0x1d640348341012a 0x12406e829705b2 0x2152034c63b0e6a))) (q (q (w 0xd63c18069006a 0x2322034c0951079 0x74c42540dd837a 0x74e3f8876481eb) (w 0xd6211ac0470671 0x1d84145428589a6 0x56c47442918eaa 0x123c01882f90b92)) (q (w 0x1d64148875b106a 0xa4644380890eca 0x16d2173c5030eb5 0x2d4428289030892) (w 0x74a179c17f091e 0x14cc44585bb0012 0x17aa0e9c2910ea6 0x1d4c25887650b1e)))) (q (q (q (w 0xa440e9875b0627 0x1d9c291850283a7 0x257a1b6c1d30523 0x17fc1bfc60709d2) (w 0x14021eec7210c42 0x11ae2748449091e 0x123c1528973076d 0x11ae23585330c0e)) (q (w 0xdb43ad81d30ece 0x136e006875883a7 0x74e1b6875b03a6 0x218411d825d0669) (w 0x144c2b48bb30e76 0x1ea41db423b8bfe 0x9ec2b485ab134a 0x1d4a12ec00d0eb2))) (q (q (w 0x343ac82f3110e 0x1d9411d859685e7 0x1d6413d848f05e6 0x74c3af8721001a) (w 0x1d6c14583128477 0x8ee3aa87610476 0x1d9c291825d05cd 0x74e0e9875f0476)) (q (w 0x1d9a11dc2231111 0x134c0e942f38b56 0xc4c29187668627 0x21e44a9436d8a06) (w 0x90c282c4e106be 0xedc24984b91122 0x9742c887650ece 0x74c3aa87610b1e)))))) (q (q (q (q (q (w 0x7dc1b6875b0a66 0x144c2a48547078e 0xfc107425d8c12 0x144c12e85270a52) (w 0x22743b3403f8c12 0x180c448825f0caa 0x15240de803f0bc2 0x144c0e984c103ee)) (q (w 0xd7c4a9403f8c12 0x1424382420f8b42 0x9760e984c1097a 0xf743b3870d0b05) (w 0xf74004875287bb 0xfc2d0836d0eb6 0x1d94107803e86db 0xfe01f82f306da))) (q (q (w 0xfa107c6a10ee5 0xbe446f403f8ad2 0xe9421f83d885e7 0xe964a7837486db) (w 0x32c55385db03f5 0x14041df8bc283f7 0x186c24785f30906 0xc4c3ad8a7701f2)) (q (w 0xfc0e984c10b1e 0x3e412e876481f3 0x162c21389f083a7 0x74c3ad425d943a) (w 0x3e607c87650962 0x74e26c84e107dd 0x1d6a148c0f90521 0x3e43b3829108d6)))) (q (q (q (w 0x1d6a01fc03f0ebe 0xfc310850309b6 0x223c0258808807f 0x218c09289668097) (w 0x1a3c10740f989da 0x83e06683ac824b 0x2064148c2f90cd9 0xc4e31d81910ea6)) (q (w 0x18ec0c882910ea5 0x213c07c83b68523 0x24f418985e50522 0x140c31d81910c0e) (w 0x1a042a2852481f3 0xa4625787b1136a 0x18342e88a7f0c6d 0x8b611689108627))) (q (q (w 0x1a2c14886c510b1 0x189425783130c82 0x180411682f9094a 0x26d42e886408523) (w 0x2721d6c5250a42 0x119c2e985d70c82 0xa4425783ad055a 0x2762528625045a)) (q (w 0x1a842e882010ee5 0x26d434789490a3a 0x1ac3634291895e 0x14741dd83ad8b1a) (w 0x190421d85d107b2 0x1d5c0cf84af0522 0x11a43aa87611306 0x67e01f875d094a))))) (q (q (q (q (w 0x189414883130c81 0x492148c601094a 0x12bc100c6410402 0x12944a4851d0ba2) (w 0xa4611582908777 0x1f944f185d10401 0xcdc1dd82910a42 0x2e64252809d033e)) (q (w 0xea423487550ec2 0x140c312803f0eba 0x172204ec0f90ece 0x5d424780f98062) (w 0x1a945758b86833f 0x147402387730bae 0x10141ec83e31292 0xea423487550816))) (q (q (w 0x11e1f2803f0eba 0x1bc435c8429076d 0xfc25c8765066e 0x11c201809d0eb6) (w 0x80601f8b98808f 0x115c4da4047808e 0xa464c184670612 0x27f42ee84991369)) (q (w 0x8ac14882ab08c6 0x18ac0b187e88523 0x182c01283e30886 0xfbc34786810d6a) (w 0x36438c87650956 0x1f9420481930522 0x1d543b0850f002a 0x27401f875d0752)))) (q (q (q (w 0x267a1dbc0470402 0x182c0008025078a 0xfbc34786810d42 0xeee2eb8afb08ae) (w 0xefe1f1841b133d 0x195c0218045059d 0xefc01281a30cf2 0x2bec28e822b0776)) (q (w 0x1d842ed85d708b2 0x1d741d484690eaa 0x8041db8047007e 0x19c45c280ce8087) (w 0x4bc28e860b0cfe 0x1c643b280290752 0x1d745c380bf0326 0x33a115c201007e))) (q (q (w 0x198433883490b6e 0x16040d186790cfe 0x17642e8851907ea 0xa409787610456) (w 0x2fc0c987190eca 0xfc3ae8043170e 0xf1400280ce8347 0x33e53d866f0d46)) (q (w 0xdea115c3370c69 0xf1204cc0990136 0x2644cf80cf0002 0x1a8c35a87730886) (w 0x62558a7b0d1e 0x19442a881d5163d 0x1d9c27485ab0ffe 0x26630483b503f2))))))) (q (q (q (q (q (q (w 0xec437487f50ecd 0x404c8b35087a 0x161411587650ed6 0x68c29085250a1a) (w 0x1d543b08043170e 0x1d741d48469025e 0x11c04e875b007e 0x10e10083b70ebe)) (q (w 0x146431382ab1405 0xc2445a87571306 0x80401f875d0752 0x67c3b240438086) (w 0x10e04e875b0086 0x1d6c0bc89070b91 0x10c3a9848f013a 0x136c021c09d0eb6))) (q (q (w 0x10e021862105ce 0x11e02183a30e09 0x257a04cc4b30eb5 0x27627486070c02) (w 0xc7c04e84bd0ec9 0x1c843b381910ea6 0x11c3ac80430e0a 0x27601f875d0752)) (q (w 0x1d9402380090eb1 0x33e0218705097a 0x90c34f88810ccd 0xe0c17e84bb066a) (w 0x3e40ad835311d2 0x33c3a9831f091e 0x80404e84bd0eca 0xfc3ae87210752)))) (q (q (q (w 0x11c3ac80430e0a 0xfe02187050132 0xfa021c2630481 0x24021404785b2) (w 0x26625d88388087 0xaea04ec1a70f9d 0x1a42067c2d3035a 0x19aa07cc0030732)) (q (w 0xb5c0bcc3a9068e 0x1c3a0c8c0b10ac2 0xcdc17c87830fd6 0x64613181910086) (w 0x208a0cfc7b900ad 0xdd41b9816313b6 0x1a3432d83430cd2 0x2bac03580c50d96))) (q (q (w 0x10240d0819f055a 0x1e941d480150fca 0x1894001850f14be 0x64414b814f03b2) (w 0x2c40218561130e 0x13c4cf419f8f72 0x1c44cf4045808a 0x8741bc83c502c6)) (q (w 0x1aec1a482450cd2 0x2bac342865b0d4a 0x83c06288d7008a 0x189427a800316ce) (w 0x1160218561130e 0x202434183491761 0xa5c00280ab049a 0x1160ec8044800b))))) (q (q (q (q (w 0x175c28e85850ee1 0xea402282b1170e 0x15844c38191052e 0x1e840cf80b10086) (w 0xa5c0588561130e 0x8da022c0430322 0x220407c404f81b2 0x6c406282fb13c6)) (q (w 0x53c5cd820f0e62 0xfc14b8b390e86 0x1faa038c3a90f72 0xfc2b389870272) (w 0x3e20c8c043008a 0x67e5c483490686 0x67c4f381e1077d 0x2e0457d851d032e))) (q (q (w 0x2e1c2eb845908ae 0x1c4027870f0322 0xc13187b90752 0x159c4c380b10c4a) (w 0x1160218045007e 0x13e00182970ef1 0x1c624181010919 0x4061ae893f111d)) (q (w 0x25220c8c76b0ed9 0x8c11a41978aae 0x92a0cfc3e307b2 0x98c3df41a3869a) (w 0x756247848a834f 0x806247817f1641 0x8ae270808d02ad 0x1efc53b860d104d)))) (q (q (q (w 0x130402187830a46 0x2e84135887a846b 0x1efc2c780430f06 0x8d428342378a46) (w 0x8dc51282358892 0x16211bca770c36 0x8d45128ba102ba 0x1cd453b861b0c3a)) (q (w 0x8dc2c780430f06 0x56c17c88e880b3 0x1efc021878300b2 0x11402cc8350a46) (w 0x8d601a87be808b 0x1ef211bc3690ffa 0x1eca095c2370256 0xda411a812b0462))) (q (q (w 0x8c625e80068257 0x81c01f4235875e 0xca45278006840f 0xca45274237875e) (w 0x93625e82728497 0x1f045b483a91065 0x33c2fa8193036a 0x18041d782bf0c2e)) (q (w 0x392155c0db05aa 0x185c06781b5097a 0x1c12580db06d2 0x8bc32740cf8556) (w 0x70c28240e589d2 0x1c5c38e88d10fe2 0xfc25c84ab097a 0x19941a882430652)))))) (q (q (q (q (q (w 0xcc154846101ca 0x45c00380e10022 0x5fc162848f0222 0x4406d80cf0402) (w 0x33e09582d50006 0x3960bf894d0fdd 0x80619484bd003d 0x8041c4834101c9)) (q (w 0x5fc3838009000e 0x1b7a072c48f05aa 0x12404a89f3031e 0x5fc383865909d2) (w 0x1b6a100c48f05aa 0x123c383820101ca 0xafa072c2d502fe 0x127a100c601075e))) (q (q (w 0x39437080d30246 0x92c16a812b019e 0x34c1518201000e 0x33c07282d50dc2) (w 0x804003824d0256 0xb5437080d30546 0x33e09580cf01ca 0x156c41a81790f81)) (q (w 0x48e07386e481cb 0x48c1e680e50f85 0xb541268007075e 0x156c47e40e581e6) (w 0x4ac07280ce8247 0x8be1d487e481cb 0x92e01f806f13f1 0x74401f806f03d1)))) (q (q (q (w 0x1443e0424d837a 0x159c2b087c3007e 0x156c11740518ab6 0x8be16a82bb0326) (w 0x8bc3e081af0495 0x156c16a82bb0326 0x1bd413987c3046a 0x8d4139422f82f6)) (q (w 0x178c2fc82be846b 0x154413480928497 0x92c12680630796 0xb5411a82bb0326) (w 0xd42049c17b0dea 0x159c028803f06d6 0x8bc30483cd0126 0xb5407281030212))) (q (q (w 0x4ac06780f3002e 0x39630082308127 0xfa084c2370c21 0xb54129422f851a) (w 0x119c1eb81e88463 0xafc15e80bf0326 0x24ac3e0423581ca 0x8d438881510e4a)) (q (w 0xb2c14a85d90bb6 0x8c401f81c30246 0x5461a082d5002e 0x1940f6826b14d1) (w 0x364392810d0326 0x7b6079801705aa 0x1c4425e83c3000d 0x15a4426423183da))))) (q (q (q (q (w 0xefa11ac6870c06 0x12ec165839703ba 0x2e1c41085db033a 0x2fc11a87c10752) (w 0x7b438882310c2e 0x1f0c1a087c50082 0x42416a805102a2 0x1d40e8873e83bb)) (q (w 0x5443e181dd007e 0x54616a80510212 0x17dc12581050911 0x18241e6855100c6) (w 0x27e401f410581e6 0xfa0e8c06500ea 0x48c3e081af835e 0x18c05f83b51042))) (q (q (w 0x18e0c981d1021a 0x39416582950579 0x36401f87110386 0x1f0c0318617099a) (w 0x99c132825b020a 0xd04079815110e6 0x24c16a80510212 0x14611b812b019e)) (q (w 0x2cbc271871f0a15 0x123c079811500ea 0x33c02882d502fe 0x5cc02440518256) (w 0x18e0c787408093 0xb02049c4b100a1 0x8ca067c0d30546 0x24c00383af05aa)))) (q (q (q (w 0x39627681288127 0x15fc082c4b1000d 0x13ca049c0510126 0x3dc2f485f30c36) (w 0xb5423d86e50206 0x41416a8215024e 0x24c02884f50256 0x24e069833e80a3)) (q (w 0x3de36885630015 0x40e2f085f5057d 0x12630b818b0091 0x2c5b481a900d1) (w 0x12402882d50a3e 0x80430b818b0e46 0x12616a82bf0c06 0xe1c1a082950f39))) (q (q (w 0x12416a82a10512 0x12602886170316 0x1242034c00d00a1 0x1b82084c05108d2) (w 0x24044b641298962 0x546301812b8016 0x42454481290126 0x49c003804900a2)) (q (w 0x185c019818b05aa 0xb5402884691382 0x1aac07a821e8213 0xa9c0d985531116) (w 0x1244095800b0226 0x92c359805108d2 0x12430b818b05aa 0x3d602880890542)))))))) (q (q (q (q (q (q (q (w 0x80415f8151000d 0x14402482d501ea 0x154c48f888a81eb 0x144153807d0016) (w 0x5ec16a824b0d66 0x185c07a80330212 0xce02880490256 0x1440198263000d)) (q (w 0x238c216403380d2 0x154c11382890b66 0x2c04a881b06a2 0xcc18d832700a2) (w 0x1092024c63b00d2 0xcc1d780071202 0xce028804900d2 0xcc06c87c703dd))) (q (q (w 0xfa019c05100d2 0x80c01f404980ea 0x15a44718b4080d3 0x66c3b5407584f6) (w 0x18cc04a407d9736 0x3d62d586071196 0x249203ec56700f9 0x426277833b0be2)) (q (w 0x4c42b6840f1682 0x103439c8a7912c6 0x1f402841138b56 0x3d43e48469007e) (w 0x44c53c80750f82 0x14639c85ab081a 0x1ecc1a0880b0065 0x3b454c407580a2)))) (q (q (q (w 0x13042178921037a 0x1ecc2d5807513e6 0x187c4f984f100a2 0x16ac30280750c9a) (w 0x914342407580a2 0x3d623189fc80fb 0x44e326813311c5 0x1b52093c8ab007d)) (q (w 0x4c62c1812b884e 0x1f62099c5d5118e 0x34379415182ce 0x7460b386e082f7) (w 0x1ec441c868108f1 0x12820eec4a5095e 0xe4414541ed8ade 0x49c36841ef8d82))) (q (q (w 0x5fc524850a8403 0x80e1cd80ad091e 0x80e101800d0db9 0x2b42b682d91421) (w 0xddc031421580c6 0x1b84258839b0766 0x15c0cb42038406 0xcc10a812680af)) (q (w 0x2b410180fb0da2 0x7b436840fb8db2 0xe842b38561007e 0x2bcc36b41278406) (w 0x3ec1c886c10516 0x1b6c10686d90bfe 0x14bc3a281b714ca 0xe840f685ff0b1e))))) (q (q (q (q (w 0x1b620f6c6d90406 0x7a100c1ed0402 0xa3443482158966 0x1b640f786d705b2) (w 0x130c10a41ef8402 0xab4233421581f6 0x6042928ae106ea 0x296c35489b50d92)) (q (w 0x53c1d484a5095e 0x1b5c0e88227852e 0x8040f786db042a 0xe4436081ed0da2) (w 0x74627a86d9024e 0x181c274848f1025 0xfdc1f983fd153a 0x1b640e886e101f6))) (q (q (w 0x16140cb86de83db 0x29dc13e86090da2 0x2a4c070848901ce 0x1b5c0f686db091e) (w 0xe740e886e10086 0x1b641fe8a9d073e 0x74607d83f707e6 0x19b436d82f90d5d)) (q (w 0x1b641c886c10516 0x3ea0f6c6e103a2 0x13a41e440fb8036 0x80626a803283df) (w 0x139210ac1710505 0x18043bd42318c0a 0x8d630382a48467 0x30a11bc57710f1)))) (q (q (q (w 0x12c407e40c38bbe 0x936307863e81fb 0x1d3a129c561077d 0xf6c0e8425b8006) (w 0x99e143803e84cb 0xfa0d4c1a9007d 0x15ac01f42698ade 0xa0e2b6803e84fb)) (q (w 0xfa143c28f007d 0x7c401f427f84fe 0x1ee03d803e83e3 0xfa03cc079007d) (w 0x73401f41ad835a 0x73e0e7803e839b 0xfa0d5c1ab007d 0x7fc01f428985ae))) (q (q (w 0x7f60fe803e83ff 0x224201fc205007d 0x7640dc420583b2 0x6de0ec81b68373) (w 0x150a0ecc1d905b5 0x74436c82f9066e 0x1dc58486e6851b 0x123c14681790512)) (q (w 0xfcc1fb83fd153a 0xcc36b86d101f6 0x49e36c812703a2 0x74401981ed0dad) (w 0x7440194127824e 0x38c14e8b3282f3 0x7b61a582d10596 0x79c0f4806d00ce)))))) (q (q (q (q (q (w 0x64c1c886c10386 0x9a40bc86d70a5e 0x149c2a98ab30dbe 0x18041d082030b1e) (w 0x49e09381d10db2 0x234436d41798962 0x122440980e103de 0x11a41f9839f073a)) (q (w 0x1fc407087e083a3 0x5e45a0428d91a2 0xa3436d860703a2 0xfdc1fe83f3024e) (w 0x26220e8c6df0386 0x52c1aa815306b6 0xa5c05c88cd09ba 0x123c55041538386))) (q (q (w 0x49c1fb83fd07e6 0xa36134856903a2 0xa3e30181af0a59 0x181c0f7848f0905) (w 0x9d436d42a588d2 0x5e437082a5054f 0xe7409383910d82 0x1b5a155c3f3073e)) (q (w 0x6da155c2ab0066 0x54c5a041b78472 0xe4436081d1091e 0xfdc1fe83f3024e) (w 0x149a0a9c2ab0a66 0x295a0dbc52d036e 0x151c36d85a10702 0x177c0a986df1432)))) (q (q (q (w 0x80c1d082ab036e 0x54e146839d024e 0x130440480e115e1 0xd7c50787ef0dc2) (w 0x80c146828f073a 0x54e0a981270742 0x1b6a0dbc047097d 0xe7c1ce8153054a)) (q (w 0x54e0bc86e107e6 0x1b5c13a855f0db5 0x49c1c886c10066 0x11c14181fe83a3) (w 0x6340c780b300c6 0x102414840b38316 0x6de11781b6831f 0x2ce056822f0165))) (q (q (w 0xa3a11cc25f0409 0x194479427584d2 0xea42b0811703a2 0xcac06c8175091e) (w 0x12c425e86e1003e 0x80c14482750da2 0xff41f981270742 0x7e01980ad07ee)) (q (w 0x1dc58789f5054d 0xfcc09386c10722 0x1b5c05683f707fa 0x145c07b86dd0066) (w 0x7e0938129003e 0x1b440a9832b0251 0xfcc1fe83f7003e 0x7e0938033015a))))) (q (q (q (q (w 0x14ac56f85b90a15 0x2b42b4827b02fe 0x123c0c5818d00c6 0x1b8400686dd02a6) (w 0xe8410186d102f2 0x49c1d4819080c7 0x18c00f819b0ac6 0x99427486da80c7)) (q (w 0x3840f286da815b 0x2b440984850c0e 0x5e4370832b091e 0xe741f983fd07ee) (w 0x7e00f80630166 0x16ac453839d0a8d 0x181414186db0742 0x2b64d8869480c7))) (q (q (w 0xb4414e82510265 0x18c36d40f7859a 0x160c1fa80f680c7 0x250207bc60f069a) (w 0xee402b411782ee 0x1544102828280af 0x24942d585f10a8e 0x4a61338206824f)) (q (w 0x4ce133827f043d 0x15941d48af70ed9 0xa64236863082a7 0x5de33d86890606) (w 0x13042e8853b0909 0x1ec08a418b81c2 0x6460668684831b 0x26ba077c12101dd)))) (q (q (q (w 0x26642d085d913ba 0x5420e8c1c30536 0x38c56741e5850e 0x36c0d682ba8407) (w 0x81c4fb806881b7 0x204403a87ca84cb 0xb4015883084eb 0xb245898472805b)) (q (w 0x20443e582cd0682 0x1f0c1de8033052e 0x1f0c2ad80ed04ea 0x15845ad40ed84ea) (w 0x2c40887cb0ab6 0x376076878501ba 0xdd2076c1511419 0x10842a84275829a))) (q (q (w 0x8c0de85210a1a 0x8e0ce88a10056 0x9c451181811319 0x6f40e18b588057) (w 0x1e1402887c2851b 0x156c3e140518f96 0x165426b8634851f 0x16ac2768b410523)) (q (w 0x18643028739124a 0x11c43442318462 0x181c02f4299845e 0x2e43a8825a854b) (w 0xd8c1c6804709ba 0x314388831d0502 0xabc01480cb0402 0x1ce43e28297108a))))))) (q (q (q (q (q (q (w 0xcc17c80750f86 0x228441842018f92 0x2e426e825b0332 0x38c07482970386) (w 0x1f0c39c87c5036e 0x4ec38841b780ea 0x11c1c341b7836e 0x202434b8341045e)) (q (w 0xcc03a87c3036e 0x28a20dbc7c90402 0x1452100c6010c32 0x14444c982e9062a) (w 0x13b449286b112ce 0x186430082011682 0x1f2420a8607127a 0xd0405c87c28503))) (q (q (w 0x10542768993124a 0x2e6c3e042a78c32 0x2d04427859b05f2 0x24f430c8281054e) (w 0x8c2140c7c9082a 0x2a544af42318506 0xa9e30384ed12ce 0x1ac363858d032d)) (q (w 0x100c42782f9108a 0x1e940a782a71682 0x1ce43cb8711052e 0x1f0c2878785127a) (w 0x1f2420a82810462 0x8c63c287c116ce 0x135c38885b30649 0x163c53281fb04d2)))) (q (q (q (w 0x181c3c287390462 0x7ee3e484150502 0x20c2118ca650a29 0x5c07d42ab8326) (w 0x3c453e40fb8022 0xaee29982b187a2 0xa0c20682911341 0xa4649e86070b56)) (q (w 0xfba15ec5b316a5 0x3a42528aeb0812 0x2f408c81551306 0x59425987090ede) (w 0xc2c2e5844d0dda 0x130415e88cb0682 0xf4445180f1091a 0x80431a886705f2))) (q (q (w 0x24f430384030b2a 0x1e2c3bf801f08ba 0xa443c4850f0aaa 0xbd41b240bd8f0e) (w 0x264c25181198b66 0x2f44d084ed081a 0x117449e86070c32 0x2f607d8523003e)) (q (w 0x13b449282bb0f11 0x2e6a0aac93d0c32 0x2684100884f05f2 0x24f43c380bd02aa) (w 0x213a05ec01f0a46 0x2f605e80fb054a 0x7427689250561 0x24f430c801f017a))))) (q (q (q (q (w 0xbdc07f881e817b 0x1d2441b80e5177e 0x16544c98619054a 0x102455d805681cb) (w 0x228c28788170392 0x3943c587870f12 0x232c27685a10026 0xb3446683411326)) (q (w 0x24f430380fb1052 0xa5c0018021001e 0x38c12d400f81c2 0x290c0f3804d032a) (w 0x173c2d0826b0536 0x13605c81c30b8a 0x65c3f284091521 0xbe42e140578a1e))) (q (q (w 0x1e1c14b884f0522 0x2e43e640e58402 0x1644219852e81ff 0x87c0d4820682ab) (w 0xeb202ac1cd00aa 0x14943b6822d0ea2 0x1f4c329819b0e86 0x100c47185670ad2)) (q (w 0x1eac4f984ef0236 0x103407d8a79052e 0x1a6a0b2c3fb0b56 0x70419c85250816) (w 0x1d0c44780cd018a 0x1f4c32989770336 0xd8c110820505c6 0x1eac0b28341012a)))) (q (q (q (w 0x1bc37e41cd8066 0x172c0c9844d03d2 0x13bc08d859102aa 0x193432885e10be2) (w 0x181c07d894b081a 0x16fc23e804c82ab 0xc742c8838b167e 0x29f438d811b02e6)) (q (w 0x15042eb83b50966 0x16842d985b10a7a 0xd0434b80e102aa 0x70c2ac888f0fa6) (w 0xcc0e687db0aba 0xfec30387df01f6 0x73615581fc809b 0x7f61978211070d))) (q (q (w 0xfc0ff80790375 0x2a1441a41bb837a 0xbac38e42118b1e 0x842148c2f90662) (w 0x212a040c0810ad2 0x22ca108c283039e 0x1cec592429b8386 0x17c409985271176)) (q (w 0x3ec41a8a7705da 0x9a42ff858f0c4a 0x1bc13b80b481f7 0x143453f85c6816b) (w 0xa0c2d7821104fe 0x2b0c13080908557 0x10642478b290dde 0xa6a048c4e7078e)))))) (q (q (q (q (q (w 0x9861af88fd082e 0x84a158cb111175 0x25cc1f842bb8b1e 0xaf624782350abe) (w 0x8d42af897308a9 0x6bc29542bf891e 0x177c4a842c584d2 0x46c0ba8b2a8593)) (q (w 0x32c24789710e36 0x22a412c411b87f6 0xe3a12cc5ab13be 0x2c72169c04702fe) (w 0x1ffc58f42d5808e 0xb441da85a101c2 0x13a40e1864b0536 0x15602a81fe85af))) (q (q (w 0x7400c8013003d 0x277c47184450027 0x16ac4d28283045e 0x154402e8b1e803b) (w 0x16ac3ff8605024e 0x49e27489250be2 0x4c22485990b95 0x7a093c127078e)) (q (w 0x4600d8011002e 0x4a00bc9030025 0x5fc4818907042e 0x16740d585288037) (w 0x1e400f41ff8bfe 0x1eca16cc049042f 0x11940cf42db81ba 0xd6c105419f818a)))) (q (q (q (w 0x275441c420b86aa 0x924536848285cf 0x181c32786510be6 0x17f419182308493) (w 0x13b422d86b112ce 0x24f430082010026 0x15a118c6070c32 0x282c41c42ed894a)) (q (w 0xe941bc824505f6 0xd0404e888f06ea 0x130424a88490a46 0xbd6257800302de) (w 0x1ec0b88aa90025 0x1c4c37b82a7050e 0xc059809d044e 0x148c17a893d0c4a))) (q (q (w 0x1ed2153c60716ce 0x2c00182a7044e 0xa9e291809d0c4a 0x1ed425783a905d9) (w 0x148c15382310f6e 0xa9e00580030c4a 0x21141bd82230571 0x69439642b99112)) (q (w 0x296c4ea83ab08ca 0xbec346867d03ba 0x89c52f82b9060a 0xa5c25887df0fb6) (w 0x59c15381050006 0x7762918828834b 0x6940ee84b10e99 0x7761008012834b))))) (q (q (q (q (w 0x81a0b5c49702d5 0xc8413f8055042e 0x33c13480d90e4a 0x89e0d782890c06) (w 0xdec1ba80eb0301 0x3ae1f786a906e2 0x3cc118800f0179 0xdb44d083b514fa)) (q (w 0x1e1c25280570806 0x189449e85231146 0x1e242ad89870efe 0x3e0d28a3d034a) (w 0x13a02bc4bd0e11 0x13e46b834b0392 0x10c406283090a2e 0x143c0c78196817b))) (q (q (w 0x2f43e083a90972 0x1e143cb81fb0d86 0x89c52740bd8ab6 0x1024075418f8e72) (w 0x12e4255850f13a2 0x1e5c0c787c10752 0x1c42075c55b0f8a 0x63e39c822712f6)) (q (w 0x90c1b9816304f1 0x1aa439286990302 0x16240c9862b07de 0x65c57d87110812) (w 0xea425c84ab0a1e 0x3ac0c787c1097a 0x2f41448231000e 0x1e1439c87c50f2e)))) (q (q (q (w 0x1f0c2ad800b0f66 0xb8438a400f801e 0x14e1448052817b 0x8d4061895f0235) (w 0x181c2748011091e 0xfea061c00f108a 0x3406180eb808a 0xbc455640c3801e)) (q (w 0x2a042d98013043e 0x2c0c23f893d109e 0x30c17c82bd0237 0x34075800f0022) (w 0xd041e940c3801e 0x27d42e082490dc6 0x60625e84e9091e 0x88c03583d30435))) (q (q (w 0x3a0d2c3730096 0x6920c0c0c30302 0x297c1a586c30612 0x1e4c1848297108a) (w 0x30c0c08413001a 0x11242af40c3801e 0x123c11a89710026 0x696007818189d2)) (q (w 0x116c2068119027d 0x2b4a08cc60709d2 0x6bc1638013088a 0xc64009413f84d2) (w 0x11d401288f28437 0x1c9423082a90c16 0x29ec0c980d90cfa 0x1f94204858504ae))))))))) (q (q (q (q (q (q (q (q (w 0xea42878197097a 0x14c02287b507f6 0x1e4c3dc87350512 0x694209800d0ab6) (w 0x512061c00f0186 0x3e061800f057e 0xf0407481c90ff5 0x1c6c29187128187)) (q (w 0x282c4da81970966 0x56c11084a5095e 0x6961c3838f012a 0xbe415282eb0e35) (w 0x69654381a50393 0x2540d286330f91 0xc01981c9070e 0x8bc0598047097e))) (q (q (w 0x69625880b3801e 0x6943e1855b036d 0x2ce00780b30c4a 0x46e00882a50235) (w 0x2ce00784070165 0x120a0d2c5a1135d 0x5cc43a41c98be6 0x2c3e3828e8463)) (q (w 0x2cc0078369006a 0x8d40068240846b 0x1442007c0b3001e 0x6a409440b38d62) (w 0x6a60ba83608253 0x186034806104c9 0x10aa11ac4ed0025 0x23942a4854d079a)))) (q (q (q (w 0x12c1d2859e84af 0xd2c566866d048a 0x235a13cc8d702ce 0xa3e00782e3037a) (w 0x4c47181e50225 0x79630c893d081a 0x7943e487df04f1 0xa0c2d586050a66)) (q (w 0x3d445a41e5801e 0x12c43e083a90ac2 0xc2414b86c30862 0x28f20f2c28f03ca) (w 0x10344d042798a46 0x16ac3c7893d01ca 0x1e1413c84b101cb 0x796007801103ca))) (q (q (w 0x1734223899511cd 0xaac0b786f3050e 0x13043da83a90ac2 0x1ecc586887f0a46) (w 0x16ac302808907f6 0xb6a0b7c00f0506 0x7940b782798962 0x1e142678a3c851f)) (q (w 0x4a0f2c1e5051e 0x96419d828f8892 0x269427489250be2 0x11dc1838a18854b) (w 0x158407a80de854f 0x10c40ba82a70f6a 0x236c1fd83090d86 0x44152800d008a))))) (q (q (q (q (w 0x3c14181e5052e 0xa0c0f282a5028a 0x4a06fc00f0022 0x10d42d5840d0212) (w 0xa0c03a88e316ba 0x3c008822f0b56 0x3c06f801d01be 0x804206801281bf)) (q (w 0xa8416040f5927a 0x180c108884d043e 0x4428983e1035e 0x3d400341098506) (w 0x12c4153c5ab03cb 0x1f22154c00f01be 0x37c2d580f5031e 0xccc125418f801e))) (q (q (w 0x16ac5718add039e 0x73c01f424b8506 0x127a01fc28304fe 0x87c0d680630242) (w 0x194094803f0e4a 0x92c1da83cd133e 0xa2425e871101b2 0x3d43e482830c76)) (q (w 0x37c0c787c10b56 0xaa43c28011001e 0x2240b78782807f 0xfc16d84b1007e) (w 0x77201fc0df0066 0x7c408440639436 0x269430282e3027e 0x56c0a187468243)))) (q (q (q (w 0xbc417481450226 0x171409980870216 0x4c22488e304b2 0x18c1fd81210e02) (w 0x16ac14189a5054a 0x37c00786050022 0x3c01f801d007e 0xed458c864e803b)) (q (w 0x1a5c325834101c2 0x74201fc6070172 0x121c24285f3076a 0x2962031c0e10c0e) (w 0x1ac01d408782e2 0x54c05f87428077 0x202410183e881bf 0x1d4446b834b037e))) (q (q (w 0xd040d24113852e 0x4860e182d11486 0x4b2094c37d0585 0x188a096c2a10546) (w 0x18c090413f8542 0xed40e440638aba 0x1574303864b00c6 0xb2c21185bc80c7)) (q (w 0x117a090c29b11fa 0x1aa20a1c2970362 0x54e25284af1416 0x5be3e48b0d0f85) (w 0x2e3a0c7c5670039 0x80411a41a5818a 0x1a320d6c993127a 0xd6c1aa87510076)))))) (q (q (q (q (q (w 0x1f3a01dc2970006 0xea0d8c7df0a46 0xee0d8801d1592 0x6c401d84b30415) (w 0xb7c4e181a48077 0x2e6c0cd8743112a 0xd2c0c780030076 0x60a0cdc01d1592)) (q (w 0x8b20c1c01d109e 0xbe400981830752 0x22240f384ef09da 0x66c110819512aa) (w 0x63c303801d0022 0xd041a58089006a 0x6560d680068307 0xd0404480350306))) (q (q (w 0x2ac16741838696 0x12c40c140ab853e 0x1f0402f8a648307 0x15742ac860703f6) (w 0x1f240b787b3035a 0x1f1400e80110112 0x5be1a5878480bf 0x17c312818f036e)) (q (w 0x1a0c1c3410306 0x66e3ed803f807e 0x19442d5848f0491 0x696006803509d2) (w 0x60e1a081830696 0x2c6a0d8cacd00bd 0xb442d083b501c2 0x181c0e1829b11fa)))) (q (q (q (w 0x1dac14687c08393 0x36416141cf83ce 0x17d40e781d18326 0x7243e18a090bc2) (w 0xc2417c8acd0e22 0x741b981b1061e 0x36404341cf8306 0x4c5668711010f)) (q (w 0x73c27784ed02a2 0xbe40d88309061e 0x5460c1837906e6 0x6c64c981c913a5) (w 0x1f6c3c48749150d 0x2c340b2878e8393 0x4c00e80b90392 0x6c40ca84ed09de))) (q (q (w 0x1e120d8c01d00be 0x6c431284b1036e 0x8e20a8c18302a2 0x4a20e7c2e308ee) (w 0xed407082950326 0x23f416882cb03ce 0x38c11e41298386 0x87c121876901f2)) (q (w 0x1f1417c814105e2 0x4a43e181cf0f82 0x181c00888b901b2 0xbe41bc815b02a2) (w 0xc3c38882ff0612 0x741b983690502 0x4a07ccacd0306 0x13bc27680ed010e))))) (q (q (q (q (w 0xc24187871101f2 0xdcc17c8acd0502 0x3b600e818306d2 0x1f6c29188ab01fd) (w 0x13207cc01d0172 0x1ffc072848d079a 0x3e42d581cf10fe 0x74008880901c2)) (q (w 0x168414d404d8c0e 0xcc003878916ea 0x13602682a7003a 0x18cc0ad80df0fa5) (w 0x113420884fd15b2 0x252c2cc85cb0872 0x7240e780e5012a 0x7430380110172))) (q (q (w 0x13b4324801303ca 0x13602684c109de 0x3b40a881830962 0x39605c86be81bf) (w 0x37c3c28051036e 0x4431d815101da 0x1eca06fc183003a 0x60c06f80351596)) (q (w 0x59c14040df8016 0xda41bc8373061a 0x3b606f8183003a 0x2c01a804d0361) (w 0x3b40c184b1009b 0x25405c81ac81f3 0x3e43c28051036e 0x37c11080ed006a)))) (q (q (q (w 0x2c0c1801d0c76 0x3b6184837281bf 0x2374327861f0025 0x13a459584e90c0e) (w 0x2cac08c821a81f3 0x56c07c84e906d2 0x3e60c180df06f2 0x16842d5829b0825)) (q (w 0xa540e840ff803a 0x4660e182cb03ce 0x104c4d283190655 0x56c59582c90232) (w 0x1141fd84cb01da 0x2c1b9837905f2 0x7407c80ff06d2 0x5ea08cc18301be))) (q (q (w 0x4640f78077010e 0x1141fd84cb01da 0x37c1b980f905f2 0xda40058183003a) (w 0x46c49282be810f 0x75207cc4e90c32 0xcc3ed813b09d2 0x127208cc0f90f12)) (q (w 0x13a407c878f091e 0x2c04380350237 0xd8c093412981be 0x2694094809514f2) (w 0xb5c0d281190b56 0x2c06f8087006a 0x63c0c1801d0022 0x4c32480b2810f))))))) (q (q (q (q (q (q (w 0x6b4300820101ea 0x7204ac007127a 0x1f5c08940b3820e 0x740018ac90166) (w 0x3d42d986728167 0x2cc00380df94ca 0xc08940b38022 0x46600e81079592)) (q (w 0x15dc3e781890fad 0x21c08c81298aea 0x145404a8119803a 0x2561b486070166) (w 0x2e0436684b705c9 0x28c4356850f0b52 0xfec0e185230f6a 0x9c404a87b70f72))) (q (q (w 0xc043863b04da 0xea04ac00b003a 0x1c01dc0870526 0x5542d0853d0bb2) (w 0x148c3ed86fb0f1e 0x2c01a801d0a2e 0x2ce04a804d0682 0x2e6c25982250415)) (q (w 0x7404382970076 0xd040598129032a 0xd400e8087009a 0x39201dc00b012a) (w 0xa0402f87c90682 0x74008803b0f86 0xc0b781208077 0x9c44b081c30f8a)))) (q (q (q (w 0x12c43e181b70f0a 0x74043803b0c4a 0x29944b480de8077 0x17e04487db0f6e) (w 0x11ba01dc18f0075 0x4c1f4859506de 0x2dd420683410982 0x9ac49e8b0d01ea)) (q (w 0x41c00340958b56 0xec04380950fbe 0x18e405b4095803a 0x1ee41fd8619020e) (w 0x25600e800b012a 0x2c343c78165000d 0xec04a804d0682 0x1d4140404d803a))) (q (q (w 0x13601d801d009a 0x13203ac0330f0d 0x5bc3f940958962 0x18940db86c30612) (w 0x14cc31d8051009a 0x7400587b30076 0x13b450440b3812a 0x84c2c880130c3e)) (q (w 0x2de2d5827b039e 0x78401582530d51 0xb2a072c3a903b6 0x77c03380ab04b6) (w 0x1764011800104a6 0x3943b585211042 0x1e5c00585330752 0x12ac25c82710f8a))))) (q (q (q (q (w 0x21c2d58605097a 0x1f04299863b00a2 0x2c3d980b3016e 0x25400e803b009a) (w 0x2882000c01d0ace 0x8e28b81971372 0xdfc29181190c01 0x13a40cd80010022)) (q (w 0x1bf201dc01d0002 0xec2d5847f13ea 0x4043801d04ee 0xa9402f87cc8077) (w 0x154c2ae856303c6 0x7400080110076 0x400680eb010e 0x13a407c803e8077))) (q (q (w 0x4006803b006a 0x2694093403f803a 0xfa026c20d0b56 0x22bc02687db0aba) (w 0xd427480f90f1e 0x9ac00e80110076 0xee000800d010e 0x27d424780630df1)) (q (w 0x7413b84e9003a 0x141a01fc001010e 0x4c22484bd02d2 0x22b412f8551078e) (w 0x249402686510be2 0x4401f85ab134a 0x7413b803b04d6 0x42748607010e)))) (q (q (q (w 0xd2c07f85ca807f 0x1ed428381ef0b22 0x113c006826b0046 0x74043827702f6) (w 0x5f401f80010826 0x21c00e827702f6 0x94a011c03f0002 0x12e41d4883900ca)) (q (w 0x1d1c2558581022e 0x15a42c2810b0f6a 0x8c2d589df0b96 0x9b401d862504d6) (w 0x343c987b904e2 0x9dc01f817b089e 0x8e0008087003a 0x154c2ae89df0825))) (q (q (w 0xfc0bd844f0046 0x21c135801d04ee 0x60401a401d8002 0x8e000800d003a) (w 0x46c274804d115d 0xd4043826b0022 0x8c000800d003a 0x76057811e8003)) (q (w 0x344077402382ae 0x223a01ac45d01e2 0x1e341a78379048a 0x43f186a9048e) (w 0xfe14c87908077 0x1ec43f3819f0076 0x43f184b1095e 0x12a026c49509a2)))))) (q (q (q (q (q (w 0x13dc02640518696 0xec0288aea809b 0xfe01f87e68077 0x3f425287b10076) (w 0x13427e84410876 0xc00087e3095e 0xde2026c4d30077 0x1aa45138b971366)) (q (w 0x14dc1e089ee80a3 0x88c15785d50bb2 0x28fc1bd8aeb08ca 0x1b4c1f78051060a) (w 0x129427e843b0d52 0x1ca44224051895e 0x8c09e405f9062 0xa1c052808b06be))) (q (q (w 0x4bc376807b02e2 0x16c0e64023850a 0x43405f80d102f2 0x29c052807f0ae6) (w 0x5cc14c86fd00f6 0x12940118047045e 0x19dc02884fd0872 0x110421d80fd07de)) (q (w 0x12bc0268bad09fa 0xec0018001094a 0xee00084708047 0x4da026c02309a6) (w 0x20bc38d807b050e 0x10ec07e86e30e12 0x12cc02884390882 0xec0268bad09fa)))) (q (q (q (w 0x4401180010006 0xfe258803e8047 0x160a026c00102ce 0x8a028c57b0aee) (w 0x8a418b405b82ce 0x1a740cf88451062 0xd7412a864680c7 0x38c0c8805e80f7)) (q (w 0x9542d188f10096 0xd644ce835f027a 0x18e1ac80630f62 0x13ec27c84b1175a) (w 0x134001812f0002 0x2cf2026c05b0046 0xd7c02f885f0096 0x45d5407f8962))) (q (q (w 0x12c438b8062810f 0xc09a84fb09f2 0x8c026808700b6 0x7fc1088ae88047) (w 0x2ba2026c5ff0b1e 0x17fc2c7805b83fe 0x144c02687e680c7 0x2edc4b684b10c12)) (q (w 0x4401185530002 0x21e028828a809b 0xfa026c003009a 0x44031403f8002) (w 0x18c3fe878e80c7 0x2b5428986090422 0x13401f855308a2 0x2dc447840638046))))) (q (q (q (q (w 0x134c4ce835f0b42 0xa643fe874c8117 0x22e289808a812b 0x1ff42a9829912ee) (w 0xfc03180950c12 0xec01fc04d0046 0x13625981d68077 0x154c04584b31769)) (q (w 0x134304803b009a 0x7a2011c023007e 0x44a01dc067038a 0xc000803f8fc6) (w 0xc04380231592 0x119421d8944809b 0x2674142805f00fe 0x1f5202fc4af0962))) (q (q (w 0x1e444558291106a 0x2d3c02f40638fce 0x1e2c35387de80bf 0x134031805f013a) (w 0x8c00180010962 0x12c567404d825e 0x18e5a7834d07d2 0x17c2598717020d)) (q (w 0x423884b30e2e 0x13602680230006 0x56202fc05100c5 0x144c02d401d803a) (w 0x16e00882830b1e 0x14aa031c0e30cb9 0x99c2c981ab0072 0x1fe0e188988073)))) (q (q (q (w 0x4a045c2e10f85 0x2565d38031067a 0x1e1204ec17d0319 0x123c00d40a5947a) (w 0x29e008821e8037 0xc72055c0110649 0x4433940af8022 0x2de0088a548167)) (q (w 0x1dba072c01102b9 0x4411340ef8022 0x3e6008813281eb 0x96202ac01100a9) (w 0x4404040fd8022 0x4600880de8103 0xb62048c5ad0121 0x37e08a811101a2))) (q (q (w 0x1e7a031c0e900c5 0x30415940e9891e 0x17c445d40c1855e 0x9343cc40ff94ee) (w 0xc240e58982820f 0x1ef402187828217 0x45e0a588ec821b 0x1f7208cc80f0f11)) (q (w 0x43f3411b8002 0x4860008790823f 0xac2093c0010f95 0x43f1412984d2) (w 0x131450986a8825f 0x4ce0b684b50952 0x209a09ac0030345 0x4de1a68a9304ea)))))))) (q (q (q (q (q (q (w 0xde182823b006d 0x4ee184860f026d 0x22e3ed808b0e29 0x1eca09ec9cd055d) (w 0x10c3e5410d821a 0x1f520a5c11f0002 0x13042a541518002 0xd3444c844b037a)) (q (w 0x55e001828a82ab 0x69a0acc0890f71 0x52c090415d8002 0x596000871c8297) (w 0x41a0b7c2410f05 0x213c00941078612 0x2ae01880ab067a 0x5e63df81a302dd))) (q (q (w 0x1142075c0eb05b5 0x25b4001801b0346 0x9ac0f9417b8002 0x4c224873b0a16) (w 0x1144018834d0122 0x123c0bd89770012 0xe54000896d0aa6 0x24920bdc829174a)) (q (w 0x40bc40fd81fa 0x5e600182db01d6 0x8bc16a836705a5 0x5dc2708af48303) (w 0xd7c0bbc7f112a6 0x4d43c580270202 0x182410881810c1e 0x12c3bc41838002)))) (q (q (q (w 0x42c0c4c0c50696 0x6040c181210612 0x154c0018211052e 0x182400085130a2e) (w 0x12c5ca888e8217 0xe14053834105ba 0x1c4413980af0072 0x1e14023822f097a)) (q (w 0x9c10881a30202 0x42c09387c50c1e 0x5ec28985530006 0x191a01cc1790c12) (w 0x5d42d08013125a 0x38438d85490e06 0x22645498aa7037a 0x1e3c08f834d052e))) (q (q (w 0x9ec108818101f6 0x123c30480010a26 0x222417c8636815f 0x31c05381930c3a) (w 0x8442ff858f03fe 0x182401c80af0f92 0x5ec2a9851302f2 0x3ee00d87888073)) (q (w 0x462085c0030346 0x42c3ed808b0012 0xe43e1811b0f6e 0xb64118801e8073) (w 0x37e06f80f101e6 0x2e0a085c0010f7d 0x466427873b05f2 0x267c0ba80ef155d))))) (q (q (q (q (w 0x203c08c87d30e36 0xf1c1e687030026 0x2a4c0aa80e1076a 0xa0c304848f026a) (w 0x12c03e837281df 0x140d0834b11ae 0xc18484311112 0x822002c297029e)) (q (w 0x1cec28582f904d6 0x2440098449109e 0x544002811f0062 0xa0c24780ef025e) (w 0x1fc44678808800b 0x4f203ec48f06be 0x1f422984010c56 0x183c00d8787052e))) (q (q (w 0x6c3c7407d8c12 0xbe4175870881df 0x4c155884f0156 0x2401887871146) (w 0x1824247809101de 0x1f400d81208157 0x5e401c80050156 0x4ec407808a800b)) (q (w 0x12f438a40398236 0xe601c80fa80fb 0x1ea002c179000a 0x38c342833903a6) (w 0xea459a820f080a 0x2a4c0aa804b076a 0x1f14001834d1132 0x1ee3e181270506)))) (q (q (q (w 0x2ae0fc83b11669 0x2ac1ab823712a5 0x40425c84ab0752 0x1f14001860f004e) (w 0x6ec44740ab824e 0x2ac3e481fd06be 0x1ec3c28047045e 0x49c3e187c10506)) (q (w 0x160bc8001000a 0x3f203dc04701bd 0x1efc1e7844509d6 0x3ac13e816f0346) (w 0x2ae00280030f6e 0x37e28985170305 0x9c307810102ed 0x37c05740ef86be))) (q (q (w 0x37e055800504fa 0x10c201cc0390155 0x6c3c883090312 0x9f406f80af052e) (w 0xc05580010072 0x16a01cc0050a2e 0x1c440de85ff1096 0x4ec40788990f92)) (q (w 0x1824093851304fa 0xe400282db0f86 0x20407787c880b7 0x1f0c3e281270a2e) (w 0xe402d8785000a 0x1400680dc800b 0x16e29987fd0073 0x8da03dc17300f5)))))) (q (q (q (w 0x217c25a8a0b04a2 0xd7c4ce8161111e 0x107a055c0390006 0x4d43c140af8c4a) (w 0xe400080af0f7e 0xa2c0d340af8a66 0x2bc1fd8159099e 0x14cc01c80010006)) (q (w 0x2be29980390046 0x406ec7c70f7d 0x16c06fc5330072 0xa64055841c80b7) (w 0x14cc057805b07f6 0x14cc01c802301be 0x16e3dc81568073 0x3c12788c505b5))) (q (q (w 0x2a4a055c8110072 0x168c4ff8a750292 0xa5c001802712a6 0xd34184860f1696) (w 0x3c3df87b70f72 0x9e2057c0ab0072 0x2be05580af02de 0x3c055805b0f7d)) (q (w 0x2ac05780eb0072 0x12cc14c841c801f 0x2bc08683fb099e 0x8c007c0ab001e) (w 0x174c29c85828047 0xb4012846707be 0xc3c682ad0cc6 0xb7)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,255),(1,67),(2,459419944321720360),(3,16912449588),(4,139103322169537),(5,852055),(6,1843287),(7,14361731112),(8,1148557008570081332),(9,14631420108),(10,59380540940356),(11,8302016736649750872224),(12,119860593524871),(13,15101255873),(14,5719872268160275309865474766102542),(15,9798992004),(17,6509994024),(19,69827377405997),(21,14905446628855235551270),(22,4630945797),(23,7674638256168252850309),(24,1139534415481471191),(25,1581108),(26,118210050629779),(27,69823350874157),(28,15502581800),(29,468430988847120391),(31,76771438422308840492310532),(33,16980385985),(34,139103322161238),(35,12953526312),(36,9195020328),(37,4161183751),(38,118204480102453),(39,31133529496658407844020242),(40,8523702337),(41,1031441968183803944),(42,574460400068223070638363279400),(43,105563586273344),(44,1139536614907363414),(45,1416241617112322241739752232360498046710202374),(47,38385830035745321546563588),(48,70126183936239890450153512),(49,218257487486980),(52,8560118003803140194344),(53,1787965339506745350),(56,9076798001593970114745),(58,125351036977204),(59,4362412049),(60,9195003944),(61,972895729965309992),(62,126454307201126),(63,572013781887393833),(64,139103724937409),(67,69825498464321),(68,1015895),(69,1035896090862026780),(71,8302007711854417330324),(72,127008694264015),(73,1098981675520647220),(74,1139534415682797783),(75,1026944424730042468),(76,262470492037431292398066303005),(78,8302007711853947527208),(79,936835043887792261),(80,10133946421),(82,138553499058240),(83,12483674284),(86,314473646126955815360006520848),(88,139103523487844),(89,139100905914420),(90,56629211242513),(91,8523395679932774531204),(92,56629010014249),(93,37480611550192178326708252),(94,1139537164662259740),(96,262463237560104336745761579014),(97,6980165639),(99,139103724937380),(103,1098979475155214388),(105,10000425012),(106,69827377856572),(108,10537312308),(109,846777893941313576),(110,139652339056737),(114,12483698833),(115,1130522268155822230),(116,123709488226439),(117,117656066457686),(118,562985691710398512),(122,125904617898024),(123,4686036000757518966806),(124,12483698728),(127,139103792046244),(129,1130506872912248884),(130,16912228404),(131,21104029996749233943990634702857994246),(132,9076838541685451817000),(133,14362329174),(137,3911007016939516403716),(139,69827377242135),(141,15436071014),(142,4501284810151336230941),(143,16912466044),(144,12885934144),(145,56629546958889),(146,17614380567315887108058750832987373634),(147,15033417824),(148,1139536612423925800),(149,4095636603756207259692),(150,122607560253492),(151,1032299),(152,314473645979548504753575411756),(153,122408425186410817410048029),(155,572024227247915061),(157,69827377504309),(159,74357940935341591244529716),(161,262474722835019529689472671750),(162,123709420994624),(165,69277554835520),(168,15301853284),(169,1824016129711423520),(172,14362312811),(174,16980295806),(178,10470015004),(180,123705862881296),(181,6577414194),(183,123709420126272),(194,224307217989731),(195,10133970982),(197,534855081272483060347640209431),(211,139654957023358),(212,8302007711854417215540),(215,125905154768936),(217,125905692565556),(218,125905155432500),(220,1026915284114505769),(227,572014334193319983),(233,15053115179580162408514),(236,105565531840553),(246,262463238002821688166518407172),(250,972878685790273671),(251,9076870068535266394247),(252,69827377619015),(258,95668719894569),(259,8560118009300698333224),(263,6778429445),(265,8781713155606768705588),(266,972863841242325125),(267,80273543839784),(268,307041169819174324852864073756),(270,1567320846488952860),(277,4685828813179796537361),(278,468429891147636781),(279,12953460776),(281,1139511872741154868),(283,33551455035463848864268334),(286,3910988990995329368068),(287,67103352950395507508256809),(295,139653077975166),(297,55530639360008),(299,74357498236005668642996367),(302,172881555277462343628405728030493577166892),(304,67103352950395507575676969),(305,2072663),(306,70126183868674899044253736),(308,15638241320),(311,4362461201),(317,127008962699471),(319,11879702568),(322,8523620411),(324,12415565864),(325,572015433302425665),(327,123709689569486),(332,139101174210600),(336,12550823988),(346,4026966021),(347,103916265316404),(349,9335124485017309995060),(352,9002839868169239298100),(353,9002857882567748780084),(354,1062975419294580776),(365,15034138720),(371,1182081070102560498961714816132588662172254240),(373,4026966045),(375,139103657705574),(377,103914653884478),(392,14905446626656480772125),(393,76473560948477622452265028),(394,139103590383803),(401,139100906020916),(406,67707741676898214035865665),(411,139100905775156),(412,1842008532686258180),(414,123709555400911),(418,68723839295520),(440,15089999660526313381934),(449,69823350833181),(457,9113736533432499208244),(466,35738289020960),(467,6979952710),(490,572017632728326185),(493,14966317181),(496,127008962355252),(499,15053106172379766816834),(500,292768064666509353),(501,9076811514592278274195),(502,9335065929974206136480),(506,563017030409134125),(508,314474552710721136029979852844),(509,16913186940),(511,1139514613868953628),(536,68723839246356),(539,38387305775271218646384658),(552,125357211328576),(559,32038969428721474224758790),(568,139648446742625),(576,554003234286264358),(589,69826370871318),(611,125358687879268),(612,562985691710447648),(613,7896071240446439505981),(615,139102583783488),(623,119686054439279543999332385),(639,74357239909522245437104278),(653,3911115110478472429574),(664,2576128482901506729126833940480006),(666,56630419374121),(696,262474118076943804446558969862),(700,58830784634918),(702,9372085486470296272948),(704,68726725025851),(707,563007134804754509),(755,314474552821518694062750154812),(768,16980549684),(769,16443547700),(796,139104999415860),(815,139654889193501),(816,1751958533056086060),(817,1823994134176776196),(826,3318043),(835,1022420481855488052),(838,1783483730447679532),(840,1819512527466643500),(841,1022418281489924148),(847,35738288889877),(852,14942340130748496445506),(859,123705863176220),(874,4095636594410358423596),(885,139103590129716),(897,9076811514592278274198),(899,7969961814928219332660),(901,69825901010985),(915,563007134804353069),(917,1176501089039917271056484411686916),(919,1139511871801630772),(921,1139511871331786804),(923,139653278580823),(926,35738288988177),(929,55528894308372),(931,123709420699773),(936,3355779079),(945,105561505751093),(972,2150098844208105591415721020260358),(982,8523538485),(995,794711),(1013,4362567709),(1015,69827377741886),(1016,8523849822),(1020,69823350849558),(1022,8523849825),(1025,8254898198),(1027,12684107805),(1028,4161183766),(1031,69823350874141),(1032,1040471),(1034,101709120962600),(1040,57181382934548),(1043,69827176415297),(1044,15436906601),(1048,3557064724),(1049,626473226744986175303966031908),(1050,16980418748),(1057,468429893160902701),(1058,4026966036),(1062,9003056068993060470933),(1063,16980222140),(1067,88521222914112),(1068,110016824845891426551627796),(1074,4563820564),(1078,4362485798),(1080,69823350849574),(1085,69823350833184),(1091,69827377741889),(1092,4026966052),(1095,4161183782),(1100,69823350874150),(1103,8523825246),(1104,468396903785209861),(1105,125357211033664),(1109,139094999343145),(1117,1139538264443338916),(1121,103364630290565),(1128,8523137046),(1140,69823350931488),(1141,454892702778163205),(1143,122604069830694),(1144,69825297104934),(1148,314470321470415540720478142508),(1151,972865490375475223),(1153,1013428677844263072),(1158,972878685320429701),(1164,139105000005820),(1166,843863),(1167,9076843046387410083975),(1187,1139544861982556283),(1193,69827377872958),(1196,9298194926832661831741),(1197,17614380552460606341468262458105921544),(1200,57181517258799),(1205,139653278580805),(1206,139653278580841),(1213,8389140509),(1224,563017027993190445),(1233,8523227183),(1235,1144000075715813441),(1237,292763115857453076),(1240,69827176046639),(1242,37480722203628425615786028),(1243,37480722203628425615786033),(1246,262472305868950137102397882384),(1258,3837386691975785865248),(1260,1026940575633997924),(1277,572025876515348512),(1279,37782842924017846845816876),(1282,69825297096763),(1283,1144032512986611838),(1285,6510207008),(1301,1139544861982556347),(1310,138551350796352),(1319,123155772317792),(1320,468430989316923428),(1327,56629211316271),(1338,562985691710398496),(1341,1783494179029631042),(1348,972878685320413319),(1350,1099008066954502308),(1353,69823350874134),(1370,972865490374549513),(1380,3557105669),(1382,6510092336),(1386,126456722956352),(1399,170161456337575601869779096912309474443270),(1404,68723839320093),(1407,1013406682913554568),(1411,123709554950289),(1412,15101264017),(1418,16980418621),(1431,999917878961578119),(1432,69826370846742),(1441,105563586043968),(1442,14905446628854698606621),(1445,69825901010991),(1447,69822545518633),(1450,8191327264454791561351),(1458,571992889958408224),(1459,4362510365),(1462,15089914069593136472110),(1467,6789108966739917545608),(1469,9999654948),(1476,35738289045533),(1479,262463237744544753136515039236),(1499,139653412798569),(1500,571992890830880815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xdcc30a81630e55 0x16c09b82b511d2 0x226401b8051086e 0x11a40028297038e) (w 0x2a4c071834d0096 0x142a02dc023001e 0x1adc055c903051e 0x2be3c2848f0062)) (q (w 0x4a4331820f0f0d 0x117c17c83110326 0x12c07180af05d6 0x1e2c001835f059a) (w 0x1414b81c70f1e 0x8c02d800f08d2 0x5d401880aa80b7 0x2d9c24781650157))) (q (q (w 0x16c090811f024e 0x27fa02dc00f0046 0x13840718aef0606 0xd7c3f882cd0096) (w 0x9c14b87630006 0x8c002860f1696 0x2be007805b08d2 0x3b4393806309bd)) (q (w 0xd2c02782cd14ea 0xa5c52f83090006 0x48421880cd018a 0x8c002805b015e) (w 0x21a027c00f08d2 0x156c002405b8006 0x13c007846900b6 0x2edc027803915aa)))) (q (q (q (w 0xe60008039009e 0x1c6a027c07b001d 0xe3a03dc7110012 0x11c3e4817f045e) (w 0x4a447587c0808f 0x243e283110cc6 0xbe41598193008e 0x12c07182eb0196)) (q (w 0x71c001835f059a 0x1ec2348005052e 0x1c42023c00f009e 0x11c24787c90532) (w 0x106c354407b801e 0xf8c1ef84ad0976 0xc44331802d004a 0x38c03d80c105d6))) (q (q (w 0xc1af80c3059a 0x1f140028297038e 0x3c2348047091e 0xc0c25c83f8804b) (w 0x13842bb80e315de 0x1fc44a982cd0096 0x183c14b800306be 0x11a40028025004e)) (q (w 0x11a4002855b001e 0x12f40b24005801e 0x52c093848f009e 0xda40078023000a) (w 0x5ac05d40058072 0x11640c28467043a 0x2b24035805f0e86 0xbec5b6868d0d76))))) (q (q (q (q (w 0x4ec40781c107d2 0x22645a7807f069a 0x1e143e28297006e 0x1340028003024e) (w 0x141368bb8801f 0x144d580030f32 0x84549803e8047 0x2a2407080f1003e)) (q (w 0x1400181d90222 0x3c0ba848f0002 0x1403b86fc8043 0x2cbc271801907da) (w 0x123c0ec811500e6 0xbe407980e902ea 0xc02881070046 0x144d5801f0082))) (q (q (w 0x8405f80d101ae 0x1cc37f4019801e 0x140ec811500ee 0x3c0ba848f0002) (w 0x34406b801f01e6 0x44200cc0190042 0x44c0b4819916f6 0xc40783530e7a)) (q (w 0x7641a980a1000a 0x3c247800500a2 0x845b381648043 0x281429840198032) (w 0x2dc42288310982 0x1e24088890d017e 0xb3405c80e101c6 0x76414b835f0ea2)))) (q (q (q (w 0x1e2c007848f0006 0x1400080190f22 0x3c00c84f510ae 0x1854180811c801f) (w 0xb340a180e30a62 0xc14b835f0ea2 0x43c8878b000a 0x3e00c800f0e12)) (q (w 0x3e00785670009 0x14093870b0f85 0x66007804d0036 0x1f02010c01b0f91) (w 0x3a004c0090102 0x22ac00440218042 0x13400c8005001e 0x29ea004c04d0042))) (q (q (w 0x1fc440484e100c6 0x1f2c3e28ac906be 0x3a00cc0050006 0x13400480190036) (w 0x2600285670002 0x2e3c05888431111 0x38c2e880810a62 0x223c404864505de)) (q (w 0x134c56484cf0172 0x1d44145835f050a 0xb6c14b80050006 0x241fd81a702b2) (w 0x1ff406e400f8002 0xb6c00780010012 0x24075400f8012 0x3c27a83fb04c6)))))) (q (q (q (q (q (w 0x4ec0b740198012 0x24000800f049e 0x3c12787ad0032 0x7a004c0090002) (w 0x159c004400f80e6 0x130411f4005800a 0x66002813e8013 0x140d7826901fd)) (q (w 0x1419183148037 0x8e00280528043 0x2d944fd8131110d 0x1414440258c1e) (w 0x154069801e804f 0x2cc191803d04fe 0x22ec16286870d26 0x1413481af0b1e))) (q (q (w 0x7c03c8264805b 0x9c0168104806f 0x243f7402d800a 0x15745284009869a) (w 0xf600281048073 0xd340e188ef047d 0x5b40998b44807f 0xb0c14a886c808f)) (q (w 0x1430180d9066e 0x5b40a98b448097 0x70c3f1804b0e3a 0x7a403681ec8097) (w 0x12c0c980390076 0xee2b387e30386 0xadc026ca2b014d 0xaec06383e10b5e)))) (q (q (q (w 0x13e002858f0c06 0x13c043803b0235 0xee016803d0006 0x1401d80110209) (w 0x1f5c145811a8077 0x1462bc828a809f 0x12e00081c30096 0x1f5c08d80470e29)) (q (w 0x180c546872f0096 0x1bfa023c0050b1e 0x7c43880f316ee 0x3641198733052a) (w 0x70c028404b800a 0x9dc032804b08e2 0x40e1803903d2 0x13201cc04f0ace))) (q (q (w 0xe415d85af0166 0x11c0c981b3036a 0xc301803d0b1e 0xb6016803b000a) (w 0x1ee4000828b0f7d 0x28f2016c003005a 0x20d201cc0050066 0xee00284b307fe)) (q (w 0x1754240863d0595 0xe601d8038807b 0xee00280330f05 0xb63e3802d0071) (w 0x16bc15d82630089 0xf840038021014e 0x141604039800a 0x11e00282c2808b))))) (q (q (q (q (w 0x180a025c0050c01 0x14150404d800a 0x1460028336809f 0x2ca029c0051029) (w 0x143754055800a 0x1ae002870680bf 0xca039c0050af9 0x1431c4033800a)) (q (w 0x1fe002839280f7 0x84a040c0050e5d 0x140034087800a 0x28600283e0800f) (w 0x8ca057c00501b1 0x140d740b1800a 0x24e00280928167 0x33a05bc0050205))) (q (q (w 0x1407a40b9800a 0x2fe00282ba8177 0x6a2060c00501b5 0x1400840c5800a) (w 0x1d600280748023 0x4b2063c0050211 0x6c0034005800a 0x17e02f80068197)) (q (w 0x169413882fd0131 0xee41c187eb09b2 0x1c4409183d511e2 0x2661a681c30f8a) (w 0x33648c83b501cd 0xc04c848f007d 0xb404480eb00be 0x23bc130405f8196)))) (q (q (q (w 0x1e142ae848f06be 0xb401980eb00be 0x17e06581c30112 0x48c17c80e10199) (w 0x5941a587eb05a2 0x1f2c3c88073091e 0x22428b80eb0022 0x1c00d81c3005a)) (q (w 0x13fa008c05f0066 0x7d403f884d0bee 0x1a402e8061091e 0x13405c80370092) (w 0x293c3a380b3004e 0x81c07c804f008a 0x2ec05c80370092 0x14cc016804d004e))) (q (q (w 0x8aa00dc2690166 0x74c33a808d003a 0x58c1b8869113fe 0x12e418682ff04de) (w 0x6c008401d8956 0x26441a289fe8037 0x16942d188d1022e 0xde1ea860f069a)) (q (w 0x1e143e281c3024e 0x6c008802d0006 0x85400740458066 0x2192007c0af021e) (w 0x198c16583ab0052 0x7a4015834b0186 0x3c03280a903d6 0x61c2bc80af021e))))))) (q (q (q (q (q (q (w 0x5f44d381c30aba 0x123c01f80b50dfe 0x15741ed82608053 0x401481210093) (w 0xa6001848f0066 0x15e412780370289 0xcc01bc1c30002 0x6c02280290006)) (q (w 0x228423340118022 0x13640e9851b0672 0xf042ed829f0972 0x48c3f782cb03f2) (w 0x97200dc55d0386 0xf9c1b880d50956 0x190c02a89468053 0x163c05f85a10b5e))) (q (q (w 0x90c0534045809a 0x160400986d50032 0x109c04385850b22 0x254c44389910b42) (w 0xd3402280070c1e 0x9ec3048785024e 0xb6c28980a10066 0x44016804d0f86)) (q (w 0x22c58a87ea8033 0x29a01cc0070072 0x11605080870b5e 0x8402280390f11) (w 0x2242c7804300b2 0x1f2010c02d000e 0x9c05d807f018e 0x4aa016c0b304d2)))) (q (q (q (w 0x1fbc4a982ff061a 0x2ad416840398bce 0x6fc0ba80af03d6 0x179c01c895904da) (w 0xd3431287d70ace 0xe41218204808b 0x16842bb854903ee 0x4a027c00312a6)) (q (w 0x247c042801f07d6 0x123c57f80a3005e 0xbe22781750c12 0x144c2b48609009d) (w 0x123c001834d008a 0x4400c8021005a 0x281c01a800e808b 0x113c017809f01ca))) (q (q (w 0x1dc0b286ff02d2 0x182412b834b15f2 0x46c289856904f6 0x44010802d008a) (w 0x3e00c848f0002 0x4c16880e10e05 0x21c2a48591037a 0x18241af89530b42)) (q (w 0x1e24289856904f6 0x84247800f0242 0x3e00c80330022 0xbe40f38193008d) (w 0xe42f3826d037e 0x17bc26580af069a 0xd342b3804f0bce 0x5143dc85130ad2))))) (q (q (q (q (w 0x3c01187b7049e 0xc0268001001a 0xcc00880190042 0x3e031823c801b) (w 0x4630984950c89 0xd3424d899111f1 0x12e401440198c1e 0x254c3f789910b46)) (q (w 0x62c59840218c1e 0x2e22011c6470c86 0x5741fd40298696 0xd1400e80ac805b) (w 0x76307887b06ea 0x1fe407b829d0031 0xfd425c801d029a 0x183c4bd87f10956))) (q (q (w 0x64c4194019869a 0x2bc0288081016e 0x1a7c42c401d8096 0xbf433086c50976) (w 0xe0c3f589a3044a 0x64003801d0e22 0x1f143e080270752 0x3da017c00d069a)) (q (w 0x6c012c025029a 0xd3430787f107ea 0x17ec1da80708037 0x86402383a70bde) (w 0x20c26084e10372 0xc4c4618147104e 0x2bc025834d0022 0x74006817100a2)))) (q (q (q (w 0x1cf437a87c50e22 0x1c3e083a9069a 0x6744104011801a 0xbf4346800f0192) (w 0xe0c3f589a304e2 0xc017801b0022 0x341a687c50f82 0x16c00687c10ac2)) (q (w 0x12c400e8006801f 0x1e1402984511146 0x227a008c00d0f0e 0x294028804b0626) (w 0x1e1c00885631146 0x3c3c284d3001a 0x3e00787851686 0x1e0c3c987b90659))) (q (q (w 0x3e4088033001e 0x1bda008c00d098d 0xf641ef83830136 0x14e4389809d0a36) (w 0xf403d80e101c6 0x1f3c30686131006 0x30c2d18027069a 0x3400780430f0e)) (q (w 0x209c26080948037 0x123c01f80230036 0x3c0218787069a 0x20a400687b5001a) (w 0x213a00dc00d0a66 0x276404b850b05e6 0x3424780910062 0x1e1c1a6801b0f9a)))))) (q (q (q (q (q (w 0x343da800f0086 0x4200dc00d0fa6 0x82008c01b08d2 0x1f3c3cd89530b4a) (w 0x3403a8011069a 0x1ac54482168037 0x1c4c0ba80af018a 0x3c2478027097a)) (q (w 0x2bc47f4021801a 0x1c4c0ad806505a2 0x6fc187837903d6 0x159c01c85e704da) (w 0xd34247801b0042 0x1f3c3cd800f00ea 0x204400687b50022 0x25400281408023))) (q (q (w 0x14405880af02ea 0x7a002c48f004e 0x304049801301d2 0xc4013804b109e) (w 0x2c1c371401b891e 0x1fac1ba815b02c6 0x14247801b05f2 0x6e007834d000b)) (q (w 0x1a00bc031002d 0x123c055401b8036 0xbe41f680168043 0x2f437c87eb02fa) (w 0x201c3714017891e 0x2440098b09109e 0x123c018873d002e 0x123c01f80178042)))) (q (q (q (w 0x1c00d834d001e 0x6e00784f501d6 0x3145aa806b042d 0x123c01380af02ea) (w 0x15dc00c80108047 0x6c001834d12a6 0x9601288868033 0x6c30783f50012)) (q (w 0x64007848f0022 0x3c01b80248013 0x183c1fa83690006 0x2400880190036) (w 0x66057808e8013 0x19142ca860d0c5d 0x25419e84c10026 0x3c24780310096))) (q (q (w 0x15a009c00706be 0xd7c3f784c10046 0x6e009800f0066 0x6fc4d8806f03d5) (w 0x12e40928237137a 0x254c27084d91146 0x13d41af87f10092 0x1e2c007848f0006)) (q (w 0x6c2b180130c1e 0x44004803b0066 0x119a004c811001a 0x340a8400f8272) (w 0x25ac00a40118012 0x27541d284a5136a 0x140938167095e 0xb4003850f0006))))) (q (q (q (q (w 0xd2c00885550002 0xb9a002c00d0012 0x129c26483a512c2 0x161c1a58acd02ce) (w 0x4bc002850f0006 0xe00480110aaa 0x31400c8079140d 0x12f4003c48f02ca)) (q (w 0xc09380010216 0x24740048027000a 0xb2c02085708007 0x3c04985db003e) (w 0xa41d282f905fa 0x161a5815f0fd6 0x1fac00282f90181 0x25b44b5801d02ca))) (q (q (w 0x1f5400187e30096 0xe0068009004e 0x12c425e8007024d 0x9c3df80030fce) (w 0x2439b40038012 0xe0008003001a 0x2400180330f21 0x76c29240038002)) (q (w 0x282c257802b136e 0xc0b38153159a 0x12943d787e30962 0x1f542b1879112d6) (w 0x49c00680030012 0x94c4ad40058012 0x1e00183a90ac6 0x4600181df03d9)))) (q (q (w 0x3841b9822d0479 0x19c036810f0022 0xd2c03b800700ca 0xea42b187af0fc6) (w 0x2400680030faa 0x5d43f384b90956 0x123c27a80af0042 0x14d400740078012)) (q (w 0xc1a587eb002e 0xea400381650cbe 0x42c00680090faa 0x243ea85630016) (w 0x143c8800d0006 0x1980010012 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h42 h44 h46 h58 h59 h60 h64 h76 h91 h100 h106 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1038,(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121)⟩,⟨Z286,(R u120 Z1217 120),Z2214,Z3496⟩,⟨(R u76 Z601 76),Z1506,(R (R Z2482 u110 110) u128 128),Z3941⟩,⟨Z830,Z1640,(R u101 (R u85 Z2745 85) 101),Z4066⟩⟩,⟨⟨Z35,Z1076,(R u37 Z1969 37),(R u121 Z3144 121)⟩,⟨Z402,(R u121 Z1268 121),(R u101 Z2322 101),Z3644⟩,⟨Z650,Z1532,(R (R Z2565 u58 58) u178 178),Z3982⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),Z2806,Z4090⟩⟩,⟨⟨Z88,Z1128,(R u36 Z2029 36),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z465,Z1338,Z2382,Z3773⟩,⟨(R Z720 u110 110),Z1553,(R (R Z2619 u59 59) u179 179),Z4004⟩,⟨(R u27 Z944 27),(R u36 Z1775 36),(R u120 Z2897 120),Z4133⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),(R Z2112 u106 106),Z3323⟩,⟨Z512,(R u21 Z1452 21),(R u15 Z2402 15),Z3872⟩,⟨(R u15 Z781 15),Z1583,(R u60 (R u36 Z2661 36) 60),Z4028⟩,⟨Z1001,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2931 121),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1050 21),(R u46 (R u37 Z1910 37) 46),(R u121 Z3039 121)⟩,⟨(R Z296 u69 69),(R u120 Z1223 120),Z2220,Z3517⟩,⟨(R u76 Z609 76),Z1513,(R Z2486 u128 128),Z3946⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1655 u128 128),Z2771,Z4072⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1081 21),(R u101 Z1985 101),(R u46 Z3168 46)⟩,⟨Z406,Z1288,(R u46 Z2333 46),Z3663⟩,⟨(R (R Z666 u69 69) u79 79),Z1538,Z2589,Z3988⟩,⟨Z920,(R u42 (R u36 Z1726 36) 42),(R Z2830 u56 56),Z4094⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1132 21),(R u120 Z2051 120),Z3257⟩,⟨(R u42 Z477 42),(R u27 Z1358 27),Z2387,Z3816⟩,⟨(R u15 Z725 15),(R u27 Z1558 27),Z2642,Z4013⟩,⟨(R u27 Z956 27),Z1809,(R u120 Z2908 120),Z4139⟩⟩,⟨⟨Z153,(R u85 Z1171 85),Z2170,Z3352⟩,⟨(R u27 (R u15 Z529 15) 27),(R u85 Z1475 85),Z2414,Z3900⟩,⟨Z791,Z1606,(R u120 Z2674 120),Z4035⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1878 37),(R u121 Z2935 121),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1062 85),(R u101 Z1935 101),(R u57 Z3112 57)⟩,⟨(R (R Z347 u69 69) u79 79),(R u120 Z1228 120),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3524⟩,⟨(R u76 Z614 76),Z1517,Z2511,Z3952⟩,⟨(R u85 (R u65 Z875 65) 85),Z1659,(R u120 Z2791 120),Z4078⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1104 85),(R u101 Z1996 101),(R Z3206 u128 128)⟩,⟨(R u1 Z420 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u46 (R u42 Z2341 42) 46),Z3670⟩,⟨(R u46 Z680 46),Z1542,Z2593,Z3992⟩,⟨Z925,(R (R Z1760 u100 100) u106 106),(R u120 Z2840 120),Z4102⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1142 21),(R Z2059 u100 100),(R Z3261 u128 128)⟩,⟨(R u76 Z486 76),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u15 Z2391 15),Z3823⟩,⟨(R u15 Z740 15),Z1562,Z2646,Z4017⟩,⟨Z972,(R Z1814 u100 100),(R u57 Z2923 57),Z4143⟩⟩,⟨⟨(R Z162 u12 12),Z1193,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3418⟩,⟨(R u76 Z542 76),(R u85 Z1487 85),(R Z2430 u79 79),Z3905⟩,⟨(R u76 Z814 76),(R (R Z1627 u28 28) u160 160),(R (R Z2697 u100 100) u124 124),Z4041⟩,⟨Z1020,(R u101 Z1889 101),(R u121 Z2939 121),Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1068 85),Z1958,(R u121 Z3132 121)⟩,⟨Z371,(R u57 Z1242 57),(R u46 (R u37 Z2284 37) 46),Z3551⟩,⟨Z618,Z1525,Z2548,Z3956⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),(R u120 Z2795 120),Z4086⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1109 85),Z2011,(R (R Z3210 u110 110) u128 128)⟩,⟨(R u65 Z446 65),Z1328,(R u46 (R u42 Z2346 42) 46),Z3746⟩,⟨(R u46 Z690 46),Z1546,Z2613,Z4000⟩,⟨Z932,(R u36 Z1771 36),(R u120 Z2888 120),Z4127⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1156 85),(R u57 (R u42 Z2074 42) 57),Z3318⟩,⟨(R u76 Z497 76),(R u76 Z1437 76),(R u15 Z2398 15),Z3866⟩,⟨(R (R u15 Z749 15) u143 143),(R u15 Z1569 15),Z2651,Z4024⟩,⟨Z989,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2927 57),Z4149⟩⟩,⟨⟨(R u76 Z181 76),(R Z1205 u56 56),Z2201,Z3488⟩,⟨(R u76 Z593 76),Z1500,(R u46 Z2439 46),Z3911⟩,⟨Z819,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z4045⟩,⟨Z1031,(R u101 Z1895 101),(R u121 Z2943 121),Z1031⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1039,Z1905,(R u121 Z2981 121)⟩,⟨Z287,(R u120 Z1218 120),Z2217,Z3500⟩,⟨(R u76 Z604 76),Z1507,(R Z2483 u110 110),Z3942⟩,⟨(R u21 (R u1 Z836 1) 21),Z1646,(R u101 (R u85 Z2746 85) 101),Z4069⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1077 21),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨Z403,(R u121 Z1271 121),(R Z2325 u110 110),Z3645⟩,⟨Z651,Z1533,(R (R Z2566 u58 58) u178 178),Z3983⟩,⟨Z904,Z1712,Z2823,Z4091⟩⟩,⟨⟨(R u1 Z90 1),Z1129,(R Z2035 u56 56),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u42 Z466 42),Z1339,Z2383,Z3774⟩,⟨(R Z721 u110 110),(R u27 Z1554 27),Z2626,Z4006⟩,⟨(R u27 Z945 27),Z1785,(R u120 Z2904 120),Z4134⟩⟩,⟨⟨Z139,(R u85 Z1168 85),(R u46 (R u42 Z2124 42) 46),Z3325⟩,⟨(R u27 (R u15 Z524 15) 27),(R u21 Z1456 21),Z2409,Z3896⟩,⟨(R u15 Z785 15),Z1588,(R u60 Z2662 60),Z4029⟩,⟨Z1002,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2932 121),Z4160⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 (R Z1059 u5 5) 21),(R u46 (R u37 Z1913 37) 46),(R (R Z3050 u91 91) u124 124)⟩,⟨Z300,(R u120 Z1224 120),Z2221,Z3519⟩,⟨(R u76 Z611 76),Z1514,(R (R Z2487 u110 110) u128 128),Z3947⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1656 u128 128),(R Z2776 u56 56),Z4073⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1083 21),(R u101 Z1986 101),(R u46 Z3178 46)⟩,⟨(R u1 Z408 1),Z1296,(R u46 (R u42 Z2335 42) 46),Z3665⟩,⟨(R (R Z668 u69 69) u79 79),Z1539,Z2590,Z3989⟩,⟨Z922,(R u42 (R u36 Z1727 36) 42),(R u120 Z2837 120),Z4099⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1133 21),Z2052,(R Z3258 u128 128)⟩,⟨(R u42 Z478 42),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2388,Z3817⟩,⟨(R u15 Z730 15),(R u27 (R u15 Z1559 15) 27),Z2643,Z4014⟩,⟨Z959,Z1810,(R (R u120 Z2909 120) u128 128),Z4140⟩⟩,⟨⟨(R u36 Z154 36),Z1182,Z2188,Z3384⟩,⟨(R u15 Z530 15),(R u85 Z1481 85),Z2416,Z3901⟩,⟨Z792,Z1608,Z2677,Z4036⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1879 37),(R u121 Z2936 121),(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1064 85),(R u101 Z1937 101),(R u57 Z3117 57)⟩,⟨(R (R Z350 u69 69) u79 79),Z1229,Z2276,Z3525⟩,⟨(R u76 Z615 76),Z1518,(R u121 Z2516 121),Z3953⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120),Z4083⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1106 85),(R u101 Z1998 101),(R (R Z3207 u110 110) u128 128)⟩,⟨(R Z429 u137 137),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u46 (R u42 Z2342 42) 46),Z3689⟩,⟨(R u46 Z681 46),Z1543,Z2594,Z3997⟩,⟨Z927,(R (R Z1762 u100 100) u106 106),(R u120 Z2841 120),Z4124⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1143 21),Z2064,(R Z3262 u128 128)⟩,⟨(R u76 Z488 76),Z1431,(R u15 Z2392 15),Z3824⟩,⟨(R u15 Z743 15),(R u15 Z1563 15),Z2647,Z4019⟩,⟨Z981,(R Z1815 u100 100),(R u57 Z2924 57),Z4146⟩⟩,⟨⟨(R u76 Z172 76),Z1194,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3420⟩,⟨(R u76 Z547 76),(R u85 Z1490 85),(R Z2432 u79 79),Z3908⟩,⟨(R u76 Z815 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2700,Z4042⟩,⟨Z1022,(R u101 Z1890 101),(R u121 Z2940 121),Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1069 85),(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨Z372,(R u57 Z1245 57),(R u37 Z2290 37),Z3602⟩,⟨(R u15 Z619 15),Z1527,Z2551,Z3959⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),Z2796,Z4087⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1110 85),(R u36 Z2016 36),Z3211⟩,⟨(R u65 Z449 65),Z1335,(R u46 (R u42 Z2347 42) 46),Z3749⟩,⟨Z699,Z1547,(R (R Z2615 u59 59) u179 179),Z4001⟩,⟨Z934,(R u36 Z1772 36),(R u120 Z2889 120),Z4128⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1157 85),(R u121 Z2102 121),Z3319⟩,⟨(R u76 Z499 76),(R (R Z1442 u91 91) u124 124),Z2399,Z3868⟩,⟨Z777,(R u27 (R u15 Z1570 15) 27),(R u60 (R u36 Z2655 36) 60),Z4025⟩,⟨Z990,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2928 57),Z4152⟩⟩,⟨⟨(R u76 Z184 76),(R Z1206 u56 56),Z2203,Z3489⟩,⟨(R u76 Z594 76),Z1501,(R u46 Z2450 46),Z3913⟩,⟨(R u76 Z820 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z4048⟩,⟨Z1033,(R u101 Z1896 101),(R u121 Z2944 121),Z1033⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1040,(R u46 (R u37 Z1907 37) 46),(R u121 Z3036 121)⟩,⟨Z288,Z1219,Z2218,Z3505⟩,⟨(R u76 Z606 76),Z1511,(R (R Z2484 u110 110) u128 128),Z3943⟩,⟨(R u21 (R u1 Z842 1) 21),Z1653,Z2753,Z4070⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1078 21),(R u37 Z1971 37),Z3158⟩,⟨Z404,(R u121 Z1280 121),(R u46 (R u42 Z2330 42) 46),Z3651⟩,⟨Z654,Z1536,(R (R Z2567 u58 58) u178 178),Z3984⟩,⟨Z906,(R u42 (R u36 Z1723 36) 42),Z2824,Z4092⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1130 21),(R u120 Z2045 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u42 Z469 42),Z1340,Z2385,Z3810⟩,⟨(R Z722 u110 110),(R u15 Z1556 15),Z2628,Z4007⟩,⟨Z946,Z1791,(R (R u120 Z2906 120) u128 128),Z4135⟩⟩,⟨⟨Z141,(R u85 Z1169 85),(R u46 (R u42 Z2135 42) 46),Z3327⟩,⟨(R u15 Z525 15),(R u21 Z1462 21),Z2411,Z3898⟩,⟨(R u15 Z786 15),(R (R Z1600 u79 79) u91 91),(R u36 Z2663 36),Z4032⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1873 37),(R u121 Z2933 121),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1060 85),(R u101 Z1932 101),Z3105⟩,⟨(R u15 Z309 15),(R u120 Z1226 120),Z2222,Z3521⟩,⟨(R u76 Z612 76),Z1515,Z2488,Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1657 u128 128),(R Z2777 u56 56),Z4074⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1085 21),(R u101 Z1987 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),Z1305,(R u46 (R u42 Z2336 42) 46),Z3666⟩,⟨(R (R Z670 u69 69) u79 79),Z1540,Z2591,Z3990⟩,⟨Z923,(R u42 Z1732 42),(R u120 Z2838 120),Z4100⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1140 21),(R u120 Z2053 120),(R Z3259 u128 128)⟩,⟨(R u42 Z479 42),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u15 Z2389 15),Z3820⟩,⟨(R u15 Z731 15),(R u27 Z1560 27),Z2644,Z4015⟩,⟨Z968,Z1811,(R (R u120 Z2910 120) u128 128),Z4141⟩⟩,⟨⟨(R u36 Z157 36),Z1187,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3412⟩,⟨(R u27 (R u15 Z531 15) 27),(R u85 Z1482 85),Z2420,Z3903⟩,⟨Z793,Z1614,(R u120 Z2680 120),Z4037⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1882 37),(R u121 Z2937 121),(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1065 85),(R u101 Z1938 101),(R u57 Z3118 57)⟩,⟨(R (R Z352 u69 69) u79 79),Z1235,(R u46 (R u37 Z2278 37) 46),Z3545⟩,⟨(R u76 Z616 76),Z1519,Z2537,Z3954⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R u120 Z2793 120),Z4084⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1107 85),(R u101 Z2000 101),(R (R Z3208 u110 110) u128 128)⟩,⟨(R u65 Z441 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u46 Z2344 46),Z3690⟩,⟨(R u46 Z684 46),Z1544,Z2607,Z3998⟩,⟨Z929,Z1765,Z2849,Z4125⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),(R u57 (R u42 Z2067 42) 57),Z3263⟩,⟨Z491,(R u76 Z1432 76),Z2394,Z3825⟩,⟨(R (R u15 Z747 15) u143 143),(R u27 (R u15 Z1565 15) 27),(R u60 Z2649 60),Z4020⟩,⟨(R Z983 u91 91),(R u36 Z1821 36),(R u57 Z2925 57),Z4147⟩⟩,⟨⟨(R u76 Z175 76),Z1196,(R (R Z2196 u59 59) u171 171),Z3447⟩,⟨(R (R Z564 u79 79) u91 91),(R u85 Z1493 85),Z2435,Z3909⟩,⟨(R u76 Z816 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4043⟩,⟨Z1027,(R u101 Z1892 101),(R u121 Z2941 121),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1073 85),(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨(R Z375 u136 136),(R u57 (R u27 Z1248 27) 57),(R u101 Z2317 101),Z3604⟩,⟨(R u15 Z621 15),Z1529,(R (R Z2562 u58 58) u178 178),Z3960⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),Z2797,Z4088⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1111 85),(R u36 Z2018 36),Z3226⟩,⟨Z455,Z1336,(R u46 (R u42 Z2348 42) 46),Z3756⟩,⟨Z700,Z1548,(R (R Z2616 u59 59) u179 179),Z4002⟩,⟨Z936,(R u36 Z1773 36),(R u120 Z2892 120),Z4131⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1159 85),(R u121 Z2106 121),Z3321⟩,⟨Z502,Z1447,(R u15 Z2400 15),Z3870⟩,⟨(R u15 Z779 15),(R u27 Z1571 27),(R u60 Z2656 60),Z4026⟩,⟨Z992,(R (R u36 Z1841 36) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4153⟩⟩,⟨⟨(R Z190 u100 100),Z1213,Z2205,Z3491⟩,⟨(R u76 Z596 76),Z1503,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3916⟩,⟨(R u76 Z821 76),Z1634,(R u101 (R u85 Z2736 85) 101),Z4049⟩,⟨Z1036,(R u101 Z1898 101),(R u121 Z2945 121),Z1036⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1041,(R u37 Z1908 37),(R u121 Z3037 121)⟩,⟨Z291,(R u120 Z1221 120),Z2219,Z3506⟩,⟨(R u76 Z607 76),Z1512,(R (R Z2485 u110 110) u128 128),Z3944⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1654 u128 128),Z2770,Z4071⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1080 21),(R u37 Z1972 37),(R u46 Z3166 46)⟩,⟨Z405,(R Z1282 u91 91),(R u46 Z2332 46),Z3661⟩,⟨(R (R Z665 u69 69) u79 79),Z1537,Z2588,Z3987⟩,⟨Z908,(R u36 Z1724 36),(R Z2829 u56 56),Z4093⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1131 21),(R u120 Z2047 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z476,(R u27 Z1353 27),(R u15 Z2386 15),Z3813⟩,⟨(R Z723 u110 110),Z1557,Z2641,Z4008⟩,⟨(R u27 Z954 27),Z1808,(R (R u120 Z2907 120) u128 128),Z4136⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1170 85),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3328⟩,⟨(R u27 Z528 27),(R Z1470 u157 157),Z2413,Z3899⟩,⟨(R u15 Z787 15),(R (R Z1605 u79 79) u91 91),(R u60 (R u36 Z2667 36) 60),Z4033⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1874 37),(R u121 Z2934 121),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1061 85),(R u101 Z1934 101),(R u57 Z3106 57)⟩,⟨(R Z323 u5 5),(R u120 Z1227 120),(R u76 Z2256 76),Z3522⟩,⟨(R u76 Z613 76),Z1516,(R u57 Z2490 57),Z3951⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1658 u128 128),(R u120 Z2790 120),Z4077⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1103 85),(R u101 Z1995 101),(R (R Z3205 u110 110) u128 128)⟩,⟨(R u1 Z417 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u46 (R u42 Z2340 42) 46),Z3668⟩,⟨Z671,Z1541,Z2592,Z3991⟩,⟨Z924,Z1757,(R u120 Z2839 120),Z4101⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1141 21),(R u120 Z2057 120),(R Z3260 u128 128)⟩,⟨(R Z480 u12 12),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2390,Z3821⟩,⟨(R u15 Z734 15),(R u15 Z1561 15),Z2645,Z4016⟩,⟨Z969,(R Z1813 u100 100),(R (R u120 Z2911 120) u128 128),Z4142⟩⟩,⟨⟨(R u36 Z160 36),Z1190,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3415⟩,⟨(R u27 Z532 27),(R u85 Z1484 85),Z2425,Z3904⟩,⟨Z797,Z1620,(R u120 Z2686 120),Z4040⟩,⟨Z1016,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1066 85),(R u101 Z1941 101),Z3129⟩,⟨Z363,(R u57 (R u27 Z1239 27) 57),(R u46 (R u37 Z2281 37) 46),Z3547⟩,⟨(R u76 Z617 76),Z1524,Z2541,Z3955⟩,⟨Z896,(R u37 (R u1 Z1677 1) 37),(R u120 Z2794 120),Z4085⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1108 85),Z2009,(R Z3209 u110 110)⟩,⟨(R u65 Z443 65),Z1325,(R u46 Z2345 46),Z3742⟩,⟨(R u46 Z687 46),Z1545,Z2610,Z3999⟩,⟨Z930,(R u36 Z1770 36),Z2850,Z4126⟩⟩,⟨⟨(R u65 Z118 65),(R Z1154 u151 151),(R u57 (R u42 Z2070 42) 57),Z3317⟩,⟨(R u76 Z496 76),(R u76 Z1434 76),(R u15 Z2395 15),Z3854⟩,⟨(R (R u15 Z748 15) u143 143),(R u27 Z1566 27),(R u36 Z2650 36),Z4021⟩,⟨(R Z988 u91 91),(R u36 Z1822 36),(R u57 Z2926 57),Z4148⟩⟩,⟨⟨(R u76 Z178 76),Z1199,Z2198,Z3449⟩,⟨(R u76 Z592 76),Z1496,(R u46 Z2437 46),Z3910⟩,⟨Z818,(R (R Z1630 u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨Z1028,(R u101 Z1894 101),(R u121 Z2942 121),Z1028⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u121 Z3143 121)⟩,⟨Z401,(R u57 (R u27 Z1251 27) 57),(R u101 Z2320 101),Z3613⟩,⟨(R Z643 u5 5),Z1530,(R (R Z2563 u58 58) u178 178),Z3981⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),Z2804,Z4089⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1112 85),(R u36 Z2022 36),Z3227⟩,⟨Z459,Z1337,(R u46 Z2353 46),Z3769⟩,⟨(R Z719 u110 110),Z1550,(R (R Z2618 u59 59) u179 179),Z4003⟩,⟨(R u27 Z941 27),(R u36 Z1774 36),(R u120 Z2895 120),Z4132⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),(R u121 Z2109 121),Z3322⟩,⟨(R Z510 u106 106),(R u21 Z1449 21),(R u15 Z2401 15),Z3871⟩,⟨(R u15 Z780 15),(R u27 (R u15 Z1572 15) 27),(R u36 Z2657 36),Z4027⟩,⟨Z995,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2930 121),Z4158⟩⟩,⟨⟨Z284,(R u120 Z1215 120),Z2207,Z3495⟩,⟨(R u76 Z597 76),Z1504,Z2468,Z3917⟩,⟨(R u76 Z822 76),Z1637,(R u101 (R u85 Z2742 85) 101),Z4065⟩,⟨Z1037,(R u101 Z1901 101),(R u121 Z2977 121),Z1037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
