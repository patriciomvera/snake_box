import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2693847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033679968) (lf 57349) (lf 57349)) (lf 385069) (lf 14027448465) (lf 16712130791)) (node (node (lf 13758505101) (lf 14227767363) (lf 13758505101) (lf 13758505101)) (lf 97318390276241) (lf 53332555817045) (lf 3449251)) (node (lf 1253401) (lf 16845856923) (lf 1612349146651181094) (lf 3522881)) (node (lf 1368227) (lf 13893165191) (lf 7584210991) (lf 3441009))) (node (node (node (lf 4630585349) (lf 14362632278) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 14295916691) (lf 16980598971)) (node (node (lf 44533509398537) (lf 16912449603) (lf 44533509398537) (lf 44533509398537)) (lf 12148170899) (lf 15101305037) (lf 3490073)) (node (lf 12550627475) (lf 532543) (lf 16712016103) (lf 3424597)) (node (lf 99517145063557) (lf 647245) (lf 1657386792662171696) (lf 3441021))) (node (node (node (lf 9597689991) (lf 117659019165736) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 22951944274) (lf 1153060609606975708)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (lf 1098979476296319124) (lf 193520556703776) (lf 3424553)) (node (lf 105014031999119) (lf 141300197695649) (lf 1007723) (lf 3342685)) (node (lf 6912598055) (lf 7315529805) (lf 1007699) (lf 13087408144))) (node (node (node (lf 9740061023700435124228) (lf 15772057652) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 26941055115281) (lf 1843353) (lf 141303956250817)) (node (node (lf 10268876933) (lf 16644882534) (lf 10268876933) (lf 10268876933)) (lf 106115288604825) (lf 1603340847750594628) (lf 3522869)) (node (lf 15100813471) (lf 55531042021381) (lf 132507057823949) (lf 3539301)) (node (lf 10920688686960707141640) (lf 16040730831) (lf 2056403) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 16107421808) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 132505178579089) (lf 17249018103)) (node (node (lf 918828891648401540) (lf 15033172035) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751733905) (lf 68725987057749) (lf 3178761)) (node (lf 153933305774088) (lf 68723570860085) (lf 131407143297191) (lf 3293509)) (node (lf 29140078370853) (lf 127008023109831) (lf 132507192058063) (lf 3539313))) (node (node (node (lf 4630814725) (lf 1335403) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 1744981) (lf 68726792364093)) (node (node (lf 6493974569610265067656) (lf 125358553464916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661834789) (lf 16980353237) (lf 3277083)) (node (lf 14832378011) (lf 106115691405471) (lf 16175145189) (lf 3359063)) (node (lf 125906229502117) (lf 1695949) (lf 141303419363565) (lf 3359103))) (node (node (node (lf 11208351879) (lf 131952670539816) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 1761493) (lf 8255299647)) (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 4228276263) (lf 17248821457) (lf 3162411)) (node (lf 8191210140627843104910) (lf 1153027620231053472) (lf 2056427) (lf 3440993)) (node (lf 127005338443943) (lf 15906513101) (lf 679987) (lf 126453501706256))) (node (node (node (lf 10268778631) (lf 12885450816) (lf 10268778631) (lf 10268778631)) (lf 62126769446953) (lf 1794139) (lf 1157563658807279808)) (node (node (lf 14295408773) (lf 2031851) (lf 14295408773) (lf 14295408773)) (lf 864792845361676440) (lf 1603340847750348836) (lf 3473719)) (node (lf 123708011454623) (lf 15369674949) (lf 132507057627309) (lf 3457383)) (node (lf 97318121824421) (lf 14966972559) (lf 1728691) (lf 10201423896)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 1728595) (lf 2056315)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827497320592) (lf 12839492374438441861196) (lf 3522833)) (node (lf 12416393367) (lf 68723570810925) (lf 9076843046387410583718) (lf 3244363)) (node (lf 55528088969221) (lf 1712325) (lf 1080995317913796814) (lf 3539315))) (node (node (node (lf 13221601413) (lf 2031779) (lf 13221601413) (lf 13221601413)) (lf 1062946280693858444) (lf 1531274456545771540) (lf 14020088513050138345532)) (node (node (lf 7674638256168252850312) (lf 131955623329876) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136125460) (lf 122610245099679) (lf 3178789)) (node (lf 14832279693) (lf 1441187619047702576) (lf 15638241449) (lf 3490135)) (node (lf 8412490009117514285188) (lf 1695939) (lf 141303419347121) (lf 3506559))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 1761433) (lf 25636487230)) (node (node (lf 46730922074117) (lf 16644833376) (lf 46730922074117) (lf 46730922074117)) (lf 20804255782) (lf 106993846205060452603936802) (lf 3309867)) (node (lf 53328528744465) (lf 680003) (lf 62129722662957) (lf 3539297)) (node (lf 1035923583082487970) (lf 14832738445) (lf 2007267) (lf 10604445720))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (lf 91882494582086001678942224) (lf 14967087323) (lf 3195139)) (node (node (lf 87421443301523) (lf 138554572243056) (lf 87421443301523) (lf 87421443301523)) (lf 4228358203) (lf 9003074085041039229092) (lf 3309885)) (node (lf 106113677861009) (lf 8412670172895966150788) (lf 8855504637150434525356) (lf 3244397)) (node (lf 128104984289445) (lf 62128917192783) (lf 16712114389) (lf 138548666662936)))) (node (node (node (node (lf 873787397950718084) (lf 1597603) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 6107619411) (lf 1007707)) (node (node (lf 96217938911367) (lf 16107044931) (lf 96217938911367) (lf 96217938911367)) (lf 3557187603) (lf 14832853205) (lf 3375385)) (node (lf 155037179789339) (lf 1564735) (lf 15638257893) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 1908945) (lf 62129856946257) (lf 3219847))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 14832803989) (lf 141304224653533)) (node (node (lf 5570207763) (lf 125358687682646) (lf 5570207763) (lf 5570207763)) (lf 99517816152213) (lf 53332555735073) (lf 3309863)) (node (lf 120956615032972) (lf 106115691389105) (lf 16712016041) (lf 3490139)) (node (lf 56628003282983) (lf 1925339) (lf 9445818464107209818288) (lf 10939924496))) (node (node (node (lf 22541666164743) (lf 123157382692916) (lf 22541666164743) (lf 22541666164743)) (lf 26941189333009) (lf 2040021) (lf 141304224751809)) (node (node (lf 10268876947) (lf 16644866148) (lf 10268876947) (lf 10268876947)) (lf 136902151184565) (lf 59930162520133) (lf 3391797)) (node (lf 1297089473536073744) (lf 1728707) (lf 68726792429613) (lf 3375461)) (node (lf 22542605918217) (lf 5436465223) (lf 2023651) (lf 105563317338136))) (node (node (node (lf 11342651529) (lf 15772155968) (lf 11342651529) (lf 11342651529)) (lf 106114751783057) (lf 14698569883) (lf 3293443)) (node (lf 963857191877664914) (lf 4228341787) (lf 9003074085041038983332) (lf 3408193)) (node (lf 319523) (lf 12027664488512300269574) (lf 7584211047) (lf 3285391)) (node (lf 8560081976655523119240) (lf 53331750395921) (lf 16980549813) (lf 12886196288))))) (node (node (node (node (node (lf 155653) (lf 15302115428) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 132505178595473) (lf 16712130775)) (node (node (lf 112711552868493) (lf 14228676692) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833321) (lf 68725987057755) (lf 3514795)) (node (lf 18143619751945) (lf 1126004372998078618) (lf 1612345298024710182) (lf 3547567)) (node (lf 1466531) (lf 15503909063) (lf 7449927759) (lf 3457393))) (node (node (node (lf 1409392645) (lf 15033720928) (lf 1409392645) (lf 1409392645)) (lf 7315234853) (lf 14698602707) (lf 16846119099)) (node (node (lf 82209907429036952849072136) (lf 16913031292) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550824083) (lf 16980386013) (lf 3522841)) (node (lf 102815008776339) (lf 4362592303) (lf 136904835915945) (lf 3473749)) (node (lf 125906229469349) (lf 745549) (lf 13577312605488510795824) (lf 3473789))) (node (node (node (lf 11208302727) (lf 123156577386536) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 188022327492678) (lf 1153060609606910172)) (node (node (lf 14161240211) (lf 16644751446) (lf 14161240211) (lf 14161240211)) (lf 9002839869819446395028) (lf 1585320401323032608) (lf 3457321)) (node (lf 122608365592719) (lf 869299194036617376) (lf 1941739) (lf 3318163)) (node (lf 6912532487) (lf 6241755205) (lf 1007667) (lf 116557896908816))) (node (node (node (lf 92918464454791) (lf 131953475846196) (lf 92918464454791) (lf 92918464454791)) (lf 62125695672361) (lf 16711950489) (lf 141303956119745)) (node (node (lf 12147957909) (lf 138553901154406) (lf 12147957909) (lf 12147957909)) (lf 136902151184553) (lf 1603340847750594596) (lf 3359031)) (node (lf 106113677910169) (lf 11953868503918561476612) (lf 132507057823917) (lf 3359079)) (node (lf 1333088032240467976) (lf 14966972615) (lf 2056371) (lf 123155503644696)))) (node (node (node (node (lf 1335429) (lf 2031774) (lf 1335429) (lf 1335429)) (lf 1925293) (lf 16175079633) (lf 16712130745)) (node (node (lf 1216014783430647814) (lf 15033983072) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132504104607913) (lf 68725987057741) (lf 3227913)) (node (lf 153933775577096) (lf 35738221977645) (lf 9076870068535266394310) (lf 3293511)) (node (lf 55528357437477) (lf 1630405) (lf 132507192058031) (lf 3359091))) (node (node (node (lf 10000343173) (lf 1925283) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 51132995510293) (lf 1711436586065690716)) (node (node (lf 7674566190327676371080) (lf 126458065109076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661834773) (lf 16980353229) (lf 3211553)) (node (lf 14832328845) (lf 106115691307167) (lf 132506789388457) (lf 3408215)) (node (lf 125905692565637) (lf 1679555) (lf 132507192107185) (lf 3383707))) (node (node (node (lf 13355835527) (lf 16644374568) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 1843415) (lf 25636585582)) (node (node (lf 46730922074131) (lf 15033262176) (lf 46730922074131) (lf 46730922074131)) (lf 170428463464486) (lf 9445746397716005126304) (lf 3195179)) (node (lf 8191210140627843072142) (lf 1153027619828400288) (lf 1941613) (lf 3473761)) (node (lf 127004935774343) (lf 15906480325) (lf 1666398938913718322) (lf 15771762704))) (node (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (lf 62125695639569) (lf 6241869907) (lf 1157561459784024256)) (node (node (lf 14295670933) (lf 16912449643) (lf 14295670933) (lf 14295670933)) (lf 1116994424494424216) (lf 130307497681061) (lf 3506487)) (node (lf 12953329817) (lf 14295801989) (lf 139104127590605) (lf 3506535)) (node (lf 101716168335525) (lf 16040714383) (lf 9224480056518695862450) (lf 15771828248)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 5839167571) (lf 1024123)) (node (node (lf 96217938927759) (lf 15436636262) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 12839492372788973043788) (lf 3358995)) (node (lf 12416393365) (lf 11658630518499585720364) (lf 9076870068535266164902) (lf 3260747)) (node (lf 29140078338053) (lf 15638077637) (lf 1080995317913600174) (lf 3252619))) (node (node (node (lf 11074183301) (lf 16912449571) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 1531270608053633044) (lf 14020088513050138345532)) (node (node (lf 7674638256168252833928) (lf 16644735060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387137825643986964) (lf 122609976598687) (lf 3227941)) (node (lf 87971266199692) (lf 1441187619047702560) (lf 16712081641) (lf 3539287)) (node (lf 8412526040113556504708) (lf 1794255) (lf 9445818464107210014928) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 13087703092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 16711868569) (lf 210014909087806)) (node (node (lf 46732801155093) (lf 138553498501216) (lf 46732801155093) (lf 46732801155093)) (lf 170428463464486) (lf 15504023779) (lf 3326251)) (node (lf 53330676293657) (lf 811075) (lf 68727060930637) (lf 3228003)) (node (lf 1035923583015338118) (lf 15906480269) (lf 2007251) (lf 10939990040))) (node (node (node (lf 10268778629) (lf 125357211287616) (lf 10268778629) (lf 10268778629)) (lf 106114751783081) (lf 14967070931) (lf 3227907)) (node (node (lf 87421443301511) (lf 16913465468) (lf 87421443301511) (lf 87421443301511)) (lf 4094124083) (lf 8707908163813707907236) (lf 3326269)) (node (lf 123708011454617) (lf 1630279) (lf 9298240007368015970476) (lf 3309933)) (node (lf 128105521160357) (lf 53331750412305) (lf 16712114357) (lf 1335454)))) (node (node (node (node (lf 1089541) (lf 14227767331) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 5839151123) (lf 1007675)) (node (node (lf 113811198828687) (lf 16107724912) (lf 113811198828687) (lf 113811198828687)) (lf 483379) (lf 16980353243) (lf 3408153)) (node (lf 10671579283) (lf 4362592315) (lf 128108608659625) (lf 3342673)) (node (lf 88255274414894044026257412) (lf 1712265) (lf 62129856946225) (lf 3375485))) (node (node (node (lf 2617319431) (lf 11274838056) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 9003002017000365523092) (lf 139104664527069)) (node (node (lf 10109185075051814354963) (lf 126458199326806) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 101716973625493) (lf 193520556802128) (lf 3326247)) (node (lf 120957017686156) (lf 141300197744825) (lf 893035) (lf 3178845)) (node (lf 2751782919) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 92368640737296))) (node (node (node (lf 22541666164741) (lf 125356405981236) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 1745049) (lf 141304224686305)) (node (node (lf 12147925139) (lf 138553766936676) (lf 12147925139) (lf 12147925139)) (lf 101716973658265) (lf 59930162520101) (lf 3424565)) (node (lf 10805829785) (lf 1859779) (lf 110016382146554406048989228) (lf 3391845)) (node (lf 26940786647049) (lf 7449747535) (lf 2023635) (lf 10201096216))) (node (node (node (lf 1155085) (lf 131954281152576) (lf 1155085) (lf 1155085)) (lf 132504104607919) (lf 16846119067) (lf 3326211)) (node (lf 963853893275631750) (lf 8254906427) (lf 1892455) (lf 3440961)) (node (lf 417827) (lf 12027736546106338197510) (lf 62129856897103) (lf 3342703)) (node (lf 8560118005452542083208) (lf 62128917192721) (lf 16443547861) (lf 1597598))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436333158) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 16174948557) (lf 16577781975)) (node (node (lf 13758472325) (lf 14362001475) (lf 13758472325) (lf 13758472325)) (lf 106114751766673) (lf 68725718605909) (lf 3547567)) (node (lf 1261025489527668744) (lf 35738222026805) (lf 128108608413863) (lf 3178821)) (node (lf 1859747) (lf 14430036103) (lf 7449927727) (lf 3482023))) (node (node (node (lf 2483200005) (lf 15302156388) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 14430134419) (lf 1135045110511911098)) (node (node (lf 82209907429036952849055752) (lf 117661971955796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 837768498751226002) (lf 139103053717709) (lf 3162395)) (node (lf 120409073901723) (lf 516155) (lf 15638257833) (lf 3490133)) (node (lf 125905424130181) (lf 745551) (lf 1657386792661942320) (lf 3506557))) (node (node (node (lf 13355786375) (lf 126455112319016) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 22951944262) (lf 1139548161054703836)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1098977826827436180) (lf 141302345490653) (lf 3506473)) (node (lf 7010483411371519295630) (lf 1153027620231119024) (lf 1958123) (lf 3375457)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 811091) (lf 117657408552976))) (node (node (node (lf 9731907719) (lf 16644472884) (lf 9731907719) (lf 9731907719)) (lf 62126769446957) (lf 2039961) (lf 141303419248833)) (node (node (lf 99516071190661) (lf 16108052592) (lf 99516071190661) (lf 99516071190661)) (lf 136902151184537) (lf 1603336999258325028) (lf 3408183)) (node (lf 106113677910161) (lf 11953940561512599404548) (lf 139104396091597) (lf 3408231)) (node (lf 1333091880732508168) (lf 16040714439) (lf 1859795) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 16912728188) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 15101206673) (lf 17249018041)) (node (node (lf 87420906365063) (lf 15301640259) (lf 87420906365063) (lf 87420906365063)) (lf 132503030800529) (lf 68725718556749) (lf 3211535)) (node (lf 1261025489527668744) (lf 68723839311925) (lf 9076870068535266394278) (lf 3342663)) (node (lf 29139809902597) (lf 1712327) (lf 132507191861423) (lf 3391859))) (node (node (node (lf 11074084997) (lf 16107462768) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 1531274456545771588) (lf 1711436586065690684)) (node (node (lf 7674638247921714299016) (lf 14227955796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661720085) (lf 123710025195679) (lf 3244321)) (node (lf 10805747853) (lf 1581121) (lf 16712016101) (lf 3424599)) (node (lf 125906229436549) (lf 1794253) (lf 141303419363537) (lf 3408255))) (node (node (node (lf 11208417415) (lf 138549740404776) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 16711950551) (lf 210014909087806)) (node (node (lf 46732801122323) (lf 15772418144) (lf 46732801122323) (lf 46732801122323)) (lf 20804255794) (lf 1859683) (lf 3244331)) (node (lf 1318945) (lf 565315) (lf 68727060930661) (lf 3490145)) (node (lf 127005338427527) (lf 13758931085) (lf 2023669) (lf 16644177936))) (node (node (node (lf 92918464454789) (lf 116561118134336) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446929) (lf 6241869851) (lf 3162371)) (node (node (lf 117110136283269) (lf 16913358972) (lf 117110136283269) (lf 117110136283269)) (lf 1116998273120665752) (lf 130307497435301) (lf 3522871)) (node (lf 12953329809) (lf 15369543813) (lf 139104127590573) (lf 3539303)) (node (lf 101716705222823) (lf 8781650092566125265038) (lf 16980582645) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (lf 1925307) (lf 6107603027) (lf 8389615707)) (node (node (lf 113810124972175) (lf 1925187) (lf 113810124972175) (lf 113810124972175)) (lf 434227) (lf 15101305051) (lf 3522835)) (node (lf 6789122479188201341064) (lf 11658900736126696767532) (lf 132506789404901) (lf 3293515)) (node (lf 55528894341157) (lf 1908933) (lf 1076488969238724782) (lf 3449251))) (node (node (node (lf 13221666949) (lf 16912769148) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 1531274456545656852) (lf 1711436585126035516)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 1008928926708973774) (lf 3309861)) (node (lf 120957017735316) (lf 1441187619047604256) (lf 136905372803241) (lf 3359067)) (node (lf 1368103) (lf 1925327) (lf 9445818464107210014896) (lf 83572547584016))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 1843413) (lf 141304224751857)) (node (node (lf 46732801122309) (lf 126459138850916) (lf 46732801122309) (lf 46732801122309)) (lf 106115288703145) (lf 8634112179769926238370) (lf 3326257)) (node (lf 53330676293649) (lf 1614019) (lf 68727060930605) (lf 3309923)) (node (lf 1384489) (lf 8707854109071898083468) (lf 2007219) (lf 92369177608216))) (node (node (node (lf 11342520453) (lf 126456722931776) (lf 11342520453) (lf 11342520453)) (lf 97318524493969) (lf 16846151899) (lf 3252619)) (node (lf 118208171532435) (lf 4094124059) (lf 9003056068993060733092) (lf 3350935)) (node (lf 123708011454609) (lf 56630687948871) (lf 9298226494919463764140) (lf 3342701)) (node (lf 6789194545579406164104) (lf 62127843434513) (lf 16980549861) (lf 11275583528)))) (node (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (lf 4094042157) (lf 6107586579) (lf 8255135803)) (node (node (lf 927837190414786694) (lf 2031683) (lf 927837190414786694) (lf 927837190414786694)) (lf 417811) (lf 139103322218709) (lf 3424537)) (node (lf 12550660251) (lf 4362592315) (lf 136905372803303) (lf 3375445)) (node (lf 99517413531813) (lf 1908873) (lf 62129856716849) (lf 3391869))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 1761367) (lf 9445872513900345131228)) (node (node (lf 10134659219) (lf 14362173526) (lf 10134659219) (lf 10134659219)) (lf 828761849185206420) (lf 1585320401323032608) (lf 3375401)) (node (lf 105014032031895) (lf 141300197744817) (lf 909419) (lf 3277149)) (node (lf 6912548903) (lf 5436448837) (lf 9445818463007429755056) (lf 98965710602256))) (node (node (node (lf 22541666230281) (lf 126455917625396) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446959) (lf 16711852185) (lf 141304224686273)) (node (node (lf 14295408787) (lf 15772467302) (lf 14295408787) (lf 14295408787)) (lf 136901614280873) (lf 55531981545509) (lf 3473717)) (node (lf 10805829777) (lf 1613893) (lf 110016824881924623630434348) (lf 3424613)) (node (lf 10920688686960707141640) (lf 7449731143) (lf 2023603) (lf 13087473688))) (node (node (node (lf 9731940485) (lf 16644571200) (lf 9731940485) (lf 9731940485)) (lf 132503030849681) (lf 9224371956933029675162) (lf 3350935)) (node (lf 963857191877664902) (lf 12819325083) (lf 61029808136231) (lf 3473729)) (node (lf 811043) (lf 14430101703) (lf 62129856897071) (lf 3375473)) (node (lf 8560118009301034123400) (lf 12396716465226540220432) (lf 16443547829) (lf 14228373588))))) (node (node (node (node (node (lf 1106053) (lf 1925278) (lf 1106053) (lf 1106053)) (lf 1417379) (lf 14027432081) (lf 136356019618006)) (node (node (lf 13758734477) (lf 14362894422) (lf 13758734477) (lf 13758734477)) (lf 132504104607917) (lf 53332555767885) (lf 3383707)) (node (lf 153933775577108) (lf 68723839311931) (lf 127008828350631) (lf 3227973)) (node (lf 1351717) (lf 15503777927) (lf 110620845065368920025317422) (lf 3506545))) (node (node (node (lf 4630683653) (lf 15436374118) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 97316510998665) (lf 123159530176596) (lf 97316510998665) (lf 97316510998665)) (lf 1482805) (lf 14832804045) (lf 3244315)) (node (lf 981886983952621714) (lf 516143) (lf 136905372803301) (lf 3539285)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 1657386792527724592) (lf 3539325))) (node (node (node (lf 10134610055) (lf 15771959336) (lf 10134610055) (lf 10134610055)) (lf 12819226791) (lf 9076798001593970114710) (lf 1153060609204256988)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 1098979476296204436) (lf 17248821471) (lf 3522857)) (node (lf 8191210140627843104918) (lf 1153027620231119008) (lf 1925347) (lf 3408225)) (node (lf 96218610196615) (lf 7315628109) (lf 811059) (lf 123154966773776))) (node (node (node (lf 92919001325703) (lf 138550545711156) (lf 92919001325703) (lf 92919001325703)) (lf 35737416572945) (lf 1117015867253227672) (lf 1157563659344281824)) (node (node (lf 12147925125) (lf 2031723) (lf 12147925125) (lf 12147925125)) (lf 136901614182553) (lf 13134568224772871192612) (lf 3424567)) (node (lf 123705863954577) (lf 15369609413) (lf 139104396091565) (lf 3424615)) (node (lf 1333091880732491784) (lf 16040845519) (lf 1859763) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 11275624488) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 16174948497) (lf 9445854497302812360888)) (node (node (lf 96216999387271) (lf 15302418532) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607889) (lf 12839366271999406669900) (lf 3440913)) (node (lf 101715094462613) (lf 68723839311917) (lf 8781695141208057757862) (lf 3162443)) (node (lf 55528894308389) (lf 1630345) (lf 131407143362735) (lf 3506547))) (node (node (node (lf 11074117765) (lf 2031651) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 12544200348022960848916) (lf 1711436586065559612)) (node (node (lf 7674638256168252850316) (lf 15772319828) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136125476) (lf 123710025097375) (lf 3293473)) (node (lf 14832378005) (lf 35738356260897) (lf 136904835899561) (lf 3473751)) (node (lf 6641602578041397330052) (lf 1925325) (lf 141303419363505) (lf 3441023))) (node (node (node (lf 13355901063) (lf 105565196386356) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 2040023) (lf 25636585534)) (node (node (lf 29138736029701) (lf 131956428636256) (lf 29138736029701) (lf 29138736029701)) (lf 20804157478) (lf 6913040483) (lf 3260715)) (node (lf 35736342700049) (lf 581699) (lf 62129722662989) (lf 3514795)) (node (lf 783718705347707014) (lf 15906611405) (lf 2056437) (lf 138548129792016))) (node (node (node (lf 9731907717) (lf 117660629778496) (lf 9731907717) (lf 9731907717)) (lf 91880723694654925561987088) (lf 12765696388745191374874) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 16644964464) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1531963) (lf 9003074085041039229124) (lf 3178813)) (node (lf 15101075617) (lf 125908377182341) (lf 139104127393965) (lf 3178861)) (node (lf 101716705222821) (lf 1712209) (lf 16712114405) (lf 16644243480)))) (node (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 1053944579064430754) (lf 5704933395) (lf 8389615675)) (node (node (lf 113811198713999) (lf 1597547) (lf 113811198713999) (lf 113811198713999)) (lf 3959857203) (lf 139103053766869) (lf 3277077)) (node (lf 155035032051730) (lf 11658900734477227950124) (lf 136904835916005) (lf 3342667)) (node (lf 55528894275589) (lf 1613961) (lf 1974385) (lf 3187075))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 14295916693) (lf 139105067180253)) (node (node (lf 1812111379) (lf 123159664394326) (lf 1812111379) (lf 1812111379)) (lf 101716973740197) (lf 1843297) (lf 3211559)) (node (lf 120957017735308) (lf 1441187618913386528) (lf 16175145129) (lf 3391835)) (node (lf 3154452519) (lf 1794243) (lf 8892402629997261095088) (lf 10604380176))) (node (node (node (lf 13745036271623) (lf 117659824472116) (lf 13745036271623) (lf 13745036271623)) (lf 35737416622121) (lf 16711950549) (lf 141304224751841)) (node (node (lf 10182981059645083369476) (lf 15772450916) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 106115288703129) (lf 1876069) (lf 3375413)) (node (lf 1297071879269580816) (lf 1630403) (lf 68726792429645) (lf 3342691)) (node (lf 26940786663461) (lf 1695823) (lf 2056439) (lf 98966247473176))) (node (node (node (lf 11342585993) (lf 12885778496) (lf 11342585993) (lf 11342585993)) (lf 132503030849705) (lf 14967070875) (lf 3260675)) (node (lf 118208171532423) (lf 8254890043) (lf 9003074083391570215076) (lf 3375425)) (node (lf 303139) (lf 56630687883271) (lf 1957999) (lf 3162479)) (node (lf 8560118009301034123428) (lf 62128917192781) (lf 16980549845) (lf 12080889908)))) (node (node (node (node (lf 2483101701) (lf 14362001443) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 14698586323) (lf 16980599003)) (node (node (lf 1187857) (lf 2031811) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 139103322218701) (lf 3473689)) (node (lf 14698143899) (lf 4362592303) (lf 16175145191) (lf 3391829)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 1657386792662171728) (lf 3416479))) (node (node (node (lf 4765048839) (lf 116559507521576) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 188022327492678) (lf 1153060609606975724)) (node (node (lf 10403111059) (lf 15772336214) (lf 10403111059) (lf 10403111059)) (lf 1098979476296319140) (lf 193520556802080) (lf 3408169)) (node (lf 105014032031887) (lf 141300197695665) (lf 876643) (lf 3293533)) (node (lf 56627600613383) (lf 6241787981) (lf 1007715) (lf 105562780467216))) (node (node (node (lf 9739988966106397196292) (lf 12080472116) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35737416605737) (lf 2040033) (lf 141304224555201)) (node (node (lf 117110136283283) (lf 131956831289446) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280857) (lf 59930162274341) (lf 3506485)) (node (lf 12953329823) (lf 55531042086981) (lf 139104396091621) (lf 3457381)) (node (lf 1333091880732508196) (lf 14966989007) (lf 2056419) (lf 116558433779736))) (node (node (node (lf 11611021453) (lf 138551351017536) (lf 11611021453) (lf 11611021453)) (lf 106114751766697) (lf 1810525) (lf 3416479)) (node (lf 963857191810515078) (lf 12550824091) (lf 1612349146651181126) (lf 3506497)) (node (lf 1351843) (lf 15503843527) (lf 7584211023) (lf 3408241)) (node (lf 8560118009301034107016) (lf 16174948559) (lf 16443416757) (lf 14362591318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191247ac375087d 0x1e543a448f78952 0x12fc47dc69d11f3 0x34c244810711fb) (w 0xaf42ea82c691ff 0x240607381a7057b 0x240e07381a10579 0x1102482c6130c9d)) (q (w 0x170432749078826 0x242e292839e9213 0x1dfc486c79f0eb5 0x191c2e78642921f) (w 0x191e06982b08c87 0xb5c1604911852a 0x24563d587289227 0x1a6448bc7ab0dc5))) (q (q (w 0x246e08382cd1233 0x247e069891d852a 0x1d1c490c79f0f39 0x12fc492c62b1247) (w 0x24a62ab848b124f 0x24ae02c805b0009 0x13ce27985d109f1 0x80c19381b70595)) (q (w 0x19d435886cd0332 0x1433686730cde 0x17742f3850c89f3 0x24be2bc864c925b) (w 0xb32498c9150d31 0x1bac499c64f0b86 0x1cc434086830f5e 0x172422049358e5a)))) (q (q (q (w 0x24e614a82cc926f 0x1ea249dc4130861 0x24fe3cd893d8f56 0x250608d80db0265) (w 0x250e43e82e71071 0x25162f985f911e5 0x251e32c865710e1 0x251c469866310fd)) (q (w 0xb6c16b88389293 0xca4195821685b7 0x253622c88549297 0x1164436494f90ca) (w 0x116c459495190fa 0x11643ef495388ca 0x255e4a987ef12ab 0x11944acc46111a1))) (q (q (w 0x1fbc22f87e292b7 0x1eac38e495d92b6 0x5a443e495f8e52 0x1be24b0c8d11016) (w 0xb944a149638f3e 0x2594170884a92cb 0x1eac3a249439286 0x13044b3c7a912cb)) (q (w 0x9fc0ce81f492d3 0x1a1c3c585ca92d7 0x25b63ca86da8f17 0x1da44b7c7850e5d) (w 0x25ce3cf871e92e3 0x259439449758e8e 0x1d324bbc43f12cb 0x25e637f874d8e9e))))) (q (q (q (q (w 0x258c36c497b8982 0x19fc36c82b292fb 0x1f6417187ee92ff 0x192a4c0c9430faa) (w 0x1e5439049838c26 0x261e2e0864a930b 0x1ec24c4c7970ddd 0xb543ec498b8d06)) (q (w 0x193216dc2db0faa 0x104c217498d8c26 0x68c46b8216885f 0x193a4c7c17f033a) (w 0x264e30989918642 0xcd24cac7ab0ded 0x265e3d486870dee 0xb2c4ccc9170ded))) (q (q (w 0x26760ad81449337 0x85a4cfc5dd0581 0x119443249a184fe 0x269619083349347) (w 0x19124d3c28b0695 0x1b8c16549a987a6 0x26b614a82b29357 0x1df24d7c5c30c95)) (q (w 0x17b443349b18f56 0x157c32149b38be6 0x17542f1863e936b 0x17b42fb88b2936f) (w 0x26ee3cf877e9373 0xe9c36887430e29 0x17b443249bd8406 0xa8416049bf8bf2)))) (q (q (q (w 0xd124e1c0df1383 0xe1400c49c58516 0x27260ce82bc938f 0x1b4a4e5c5f90c81) (w 0x10fa369c2030cfa 0x188410b49cd9212 0x27462bc8650939f 0x1b624e9c227042d)) (q (w 0x227c00c49d58f3e 0x174c320489f9062 0x12ac2b2864293af 0x1c943a786de93b3) (w 0x114423288c293b7 0x1d7c3c2872293bb 0x2786272843313bf 0x1ea24f1c54d0fc9))) (q (q (w 0x265c3284995932a 0x27963a78724932f 0x271a4f3c2dd0c1d 0xa2c0ff49c786ae) (w 0x5fc0c081fa93d3 0x27b62a5864293d7 0x1d643b1c7ab0ec5 0x27c630c864e93df)) (q (w 0xeea4f9c5c30c9d 0x172421949f58936 0x1b46368820293ef 0x16943d4c9b10f51) (w 0x27e63d4864c9363 0x27ee29281cb03f9 0x16524fec4a31395 0x6740ff49ff87ca)))))) (q (q (q (q (q (w 0x24242204a0184fe 0x1fcc3fd80189407 0x14dc14581fc8fe7 0x28160b5834a8ff7) (w 0xcca503c32105a1 0x25b43d04a099332 0x282e190833292db 0x18ba506c5b70cd1)) (q (w 0xc841654a0f8c26 0x284e34386e31423 0x2856123823f0685 0x285e1908a090595) (w 0x1afa4b1c9630f39 0x28660ef86d90f3e 0x12d250dc3cb0ae5 0x52c0a283e308ee))) (q (q (w 0x269450986f688ef 0x28761b484f49427 0x287e3438729087d 0x1a0c3d787311399) (w 0xb2c37386eb0d02 0x1e5439649cd8642 0x10fc511c7af1443 0x170c2e48991144b)) (q (w 0x1e5437349cd939a 0x193c16586e78f5e 0x28a63c98672944f 0x278a515c0050d9a) (w 0x8b42b949e389de 0x7fa516c4ef09ea 0x28be2b98229045a 0x1e04518c7950d81)))) (q (q (q (w 0x1451487109467 0x1e6c3154a29874e 0x249649284ba946b 0x28de33f879d0c5d) (w 0xaba491c9230c5d 0x1e4c3884a39852a 0x287e50f871c9477 0x26aa23ec49b08f9)) (q (w 0x47c23e49ab8d0e 0x28f62b584ee88fb 0x27d251fc2950595 0x259c32749f58956) (w 0x19ee33e867a9483 0x13d411485b11435 0xb740d184f103fe 0x10b42e284e08b63))) (q (q (w 0x19f633f871f0eb6 0x12ea3adc32d0cd1 0x290e3d88a1b8e9a 0x10b4522c35d09dd) (w 0x292648a879a948f 0x12ec31585990c95 0x1a043a2879b0f5e 0x10fc394872d0d0e)) (q (w 0x19643f886130912 0x152c4f14a4b8826 0x29363a7873093c7 0x2fc07d4a4f8dd6) (w 0x294e06d89c094a3 0x273252ac9030032 0x18443274a5786e6 0x292c52b87d894b3))))) (q (q (q (q (w 0xe0c3f081b50fda 0x292e1b984590fbe 0x12fc317832f1209 0x1a043a2879b0f5e) (w 0x10fc394872d0d0e 0x1fc4309848914b7 0x292c33086550fb2 0xdcc1c187e10826)) (q (w 0x296a525c4590fbe 0x296e24486130826 0x297621880b7022d 0x18aa52fc3830fc1) (w 0x15bc10b4a618c26 0x190430f86210776 0x1f422b7c9f50c86 0xba41a489f582be))) (q (q (w 0x15bc123823f0392 0xba615387eb0302 0x152c4f185b30fd9 0x1fc424486130c56) (w 0xdfc1c5838d05d2 0x141430083570c1e 0x1e6c52585070a12 0xdcc21f87290d0e)) (q (w 0xba622c87df0826 0x10b415584d90b95 0x184c317862b0862 0x17bc3f887e50912) (w 0x1e6c38e82e90bda 0x19fc3c687290d0e 0x104c1b9843f0e56 0x1f62174c4590fbe)))) (q (q (q (w 0x17cc30782d9139a 0x18041b982e90fae 0xba65258505036a 0x297a26cc18f09d1) (w 0x25dc25f42e985d2 0x54405887be8adf 0x1a1c3a284bf029a 0x21bc209843f0e52)) (q (w 0x104c21f49778912 0xac44be833293c7 0x34c14a8153061a 0x28fa4bec85b10e6) (w 0x292e3cd86870dc6 0x292e525838310ad 0x152c2a684f112f9 0x25f62448a4b0c56))) (q (q (w 0x16ca52fc923097d 0x12fa531c5bb0452 0x9a419a4a6592ca 0x8fc0f681ce94cf) (w 0xcdc4b1862c94d3 0xc3450b4a6b861a 0x21bc50bc29502a6 0x73c16e82e310ae)) (q (w 0x2292536c1b50302 0x293c1674a6f88b2 0x29c614a8445149f 0xb644a78a7386e6) (w 0x27344a84a75836a 0x11da53bc1b506e6 0x29e625b87f9029a 0x29d65378a7514ed))))))) (q (q (q (q (q (q (w 0x1a8a53bca71109d 0xe0c53a46a38d0a 0x29ee1c685b294eb 0xd2a53ec1b5142d) (w 0x252c1a34a7f82be 0x57c53f8a8184fe 0x22bc0c087fd1507 0x2a1e1c188a4950b)) (q (w 0x604544c23f039d 0xfec2604a8b80a2 0x2a2c53f87fc951b 0x215453e886d150a) (w 0x180430785f10be6 0x29d61748a750a0a 0x269253ec15f1501 0x1fdc53e884f02a6))) (q (q (w 0x21843ce867f0df2 0x29ec4314a7d84aa 0x29f4315854b0a9a 0x218a53dc6130912) (w 0x29f62a5854d0b6a 0x213c4e683211495 0x29f431587f714fe 0x6d40c0837314f6)) (q (w 0x17cc24485090a0a 0xe0c5364a4b8c26 0x292c171884f139a 0x72402881b506e6) (w 0xfbc2614a4b8be6 0x19fc2dd874714f7 0x18ac4be879d10c6 0x54c4e6832112fb)))) (q (q (q (w 0x7b44278a7d0c26 0x183c16e82e303d6 0x6d430083731496 0x122428385090a0a) (w 0xc842a5897c9497 0x213c2788153139a 0x183c17181eb03da 0xdcc42d86130bde)) (q (w 0x142428281b50c02 0x25f652584890a0e 0x1e824f3c5f313cd 0x18ac21a8a4b930a) (w 0x13c427a854b06ba 0x1a1c37182ce94fb 0x2a160da879b1503 0x152c2a685b510f5))) (q (q (w 0x29f44398a850c56 0x14240da8613142e 0x141406984890a0e 0x17042184a85852a) (w 0x1a0c3d087250c5e 0x2a2e36d86df0d02 0xb8c4f38a8512f9 0x180430781ed03d6)) (q (w 0x172416741ed8a0a 0x1b8c3908431150b 0x1e6c3d086870d02 0x57c1a34a8f81a6) (w 0xe0c536886f0ffe 0x1a1c37182cb0632 0x14426f82b30dae 0x10d40da82950392))))) (q (q (q (q (w 0x122406984310826 0x235c1718a8294db 0x12541c8731006 0x1c72548c6750ce6) (w 0xa545418a6d1502 0x2a3c3158a170302 0x17bc3098489036a 0x18044f3897d03da)) (q (w 0x17bc53e41ed8a0a 0x1a04390843092fb 0x18bc15887a10b92 0x17bc2774a179516) (w 0x60454485b494db 0x10fc45c4a8380a2 0x152c2a6818709e6 0x1e8436f862b0566))) (q (q (w 0x1a1c34086830e52 0x10c438e87210e4a 0x22e2390c6130912 0x2a262a5854d14da) (w 0x61c0c7897d1171 0x1a0436d82b312fb 0x104c544862b0f42 0x1c8630984890e42)) (q (w 0x287e2098a1f0861 0xd7454187211181 0x1c9431584350a96 0x1b7c34086830f42) (w 0xa544be82b30db6 0x141c28485050706 0x12243098373143e 0x91c11f83448db7)))) (q (q (q (w 0x1c962e484308e43 0x25f6123823f0691 0xba406981ed0db5 0xe0c42046db94ea) (w 0xdcc0698a1f0db6 0xba453a81ed0912 0x16ec1e485748db7 0x137c0f14a838b6a)) (q (w 0x10b425f862b0206 0x1af438e87450f36 0x287c21f87290d0e 0xe0c30988570826) (w 0x17cc2f7883710b6 0x2a4e24481b506e6 0x1fdc0af897d039d 0xe0c42b8a5b109e))) (q (q (w 0x2a56028818106e6 0x25da54bca891181 0xe3c1c68a97139a 0x6d41c183730716) (w 0x2a0c12482d90a0e 0x73c1028211047e 0x1b6c549860f152a 0xba453a81ed0c02)) (q (w 0x142431380510302 0xc845334a998a0a 0x299c4204a9b82a6 0x299e0a989cd0642) (w 0x25dc54ec153097d 0x1d1c1c1838f071a 0x2a64315879d0cfe 0xb640e78249047e)))))) (q (q (q (q (q (w 0x6041b98613152a 0x2a4c307848900a2 0xba453a81ed0db6 0x42a54cc5050c02) (w 0x1d1c25f4a9f80ba 0x18ac0a9879d0cfe 0xe34277854b12ee 0x12241b9838b071e)) (q (w 0x92411f83830c26 0x2a6454a82d9039e 0x7b436d8a930c1e 0x1440c0860114ea) (w 0x7b617485070a0a 0x1b6e069830d142d 0x16da4bbc6d30ef5 0x18ac1f78a758a96))) (q (q (w 0x12243a2879b0986 0x2a561e2862a9527 0x1bdc54982550669 0x1b0647c86c09527) (w 0x1bb2363c6850d8d 0x23e616586ed8d0a 0xb0448182a10031 0x2a860e482169533)) (q (w 0x213c2a6866110c5 0x47409b4aa390b6 0x26b606989ac954b 0x80a342c6850dc1) (w 0x2a2c1584a2b9456 0xc340698a8b8b86 0x1b3410146db8db6 0x18ac5258430954f)))) (q (q (q (w 0x10c42e0862a9553 0x2aa2555c71d0f36 0xe9a556c5c30b92 0xb7454c4aaf8e22) (w 0x2ac64b186349533 0x1e7421685c10c5d 0x1e0a559c67f0e3e 0x169c3a587838f0a)) (q (w 0x178c1624ab58986 0x1e7c34d4ab79396 0x243435f4ab98db2 0x2af606982b29577) (w 0x17b432c82e30c1d 0x30606082a4957f 0xcd2560c5c31321 0x15b42784ac38df6))) (q (q (w 0x13d41ae8432958b 0xb4448c810a958f 0x2b264b9869a9233 0x19b40024acb8866) (w 0xb7452a466d8cde 0x19fc38f84308cdf 0xb6443f471f8d36 0x54c14982c3159b)) (q (w 0x42408582cf018e 0x1a1c34186990dd6 0xdcc22187290e62 0x231420982e9036a) (w 0xe2c27a4acf8706 0x1b34101818b11b6 0xa7449586730cea 0x1a0c37582cf0536))))) (q (q (q (q (w 0x73c11984430e62 0x1440da818106e6 0x104c450883311d6 0x141c282884d030e) (w 0xb3c14982be95a3 0x110c39886830dd6 0x61c5678ad105ba 0x104c17481b506e6)) (q (w 0x73a567c383118a 0x54c43f8a55142a 0xb0252ac181029a 0x2954568c107018e) (w 0x80c12f81de95a7 0x24ac33986750d9a 0xb7443f884d063e 0xa6c14e8ad305b2))) (q (q (w 0x1bac16882cf0526 0x1a1c34186990d7a 0xd5c22187290e62 0x23ac02881b506e6) (w 0x20ce20988a11066 0x42c0a98acd14a9 0x110c39486870d32 0xdcc1ab8acf1066)) (q (w 0x231420982e900a2 0x245436b48338706 0x1b0e3c286c294ab 0x24c42214acd8d3e) (w 0x29c2567c413020e 0x262c3254ad3836a 0x2b4c433498b8e62 0xe0c46283731066)))) (q (q (q (w 0x2b4e52784429067 0x104c41989b3052a 0xe0c0da8373118a 0x12240698a1e9067) (w 0x2a3e547862a9367 0x198446086130a9a 0x215c45c86db10de 0x17bc2f98489036a)) (q (w 0x18ac4e68aa295ab 0x1e6c37582cf0b86 0x1ca439886870d06 0x2b5420989b30886) (w 0x6d41b985f30bde 0x2b240834aa38912 0x26243bb4ad58862 0xf6c2cc85870626))) (q (q (w 0x894178853b047a 0x18bc31589050c96 0x1d143cd87af0976 0x1ca439686870d02) (w 0xdcc3098a5b087e 0x26cc209848909f6 0x2a5c547477786e6 0x21bc33086130716)) (q (w 0x141c28281b50db6 0xe0c0f687770912 0x245c549498985d2 0x12dc33483211422) (w 0x26ce437815310de 0x2b52547c69b020d 0x2a4e0a984890b92 0x21bc54986131365)))))))) (q (q (q (q (q (q (q (w 0x2aac5568a809367 0x1984460838b1512 0x142428281b51366 0x7b43bb84890a0e) (w 0x141e17483831066 0x26ce0c08a99039d 0x2a260a882671425 0x2854549c15f0ffd)) (q (w 0x2b43e28a8910de 0xa4c1508019005e 0x6d40c082c1057a 0x283a544c23f0492) (w 0x1be433f8a978f3a 0xe3c5444a999416 0x2a260288357071a 0x19cc49588fd0215))) (q (q (w 0xc1c10186cd0cea 0x22142448a97061e 0x2a5e0a988bd103e 0x19d4339892b0215) (w 0xc3c18382030d9a 0x19fc34d86f91416 0xb644378153152e 0x8cc0e488411512)) (q (w 0x141c06380cb1366 0x207c45e898910ae 0xd5c5518777110a 0x7b41c182e900a2) (w 0x5941a141ed9066 0x10c406389b28a0f 0x110c39486870e3a 0x104c028837306ae)))) (q (q (q (w 0x79441c46cd8be6 0x12ec08181c90b3a 0x1af450f84bf0d9a 0x29dc39486870e8a) (w 0x6d416785c30c96 0x1ebc39886830dd6 0x104c21f872d0d02 0x294409a46cd86e6)) (q (w 0x42c063814d14f2 0x19cc124892b0212 0x19bc33a81cf1072 0x121c24083a70e22) (w 0x192c2bf86cd08fe 0xb3c18c85c3053a 0x6041ab8a77126a 0xba42f68051036a))) (q (q (w 0x21ec43b88691026 0x1ca434386990caa 0x1bac39686810f5e 0x104c21f87310d06) (w 0x7b432c838310de 0xc8448f467386e6 0x41a340c1530ceb 0x1e5434e47118d32)) (q (w 0x41c3bbc6fb0d3b 0x273442b4813866a 0x295a419c1b506e6 0xb4248fc673036a) (w 0x299c37b86870dc6 0x247c460866f0642 0x195433986811066 0x6d40c0837306ae))))) (q (q (q (q (w 0xe0c0f685ed00a2 0x604534467385d2 0x1b8c0da8a069067 0x299c16e8856923f) (w 0x54c4e688c10cea 0x1a1c37b88330b76 0x1440da8373123e 0xe3430782e90a12)) (q (w 0x18040f685ed0ce6 0x25f233ac3830a0a 0x29c43fb891f82be 0x247c3ff492b836a) (w 0x2afc16c81cf1256 0x247e2f6860f0302 0x13840a8842b020d 0xf4c43980ad0f7e))) (q (q (w 0x190c1dd854b0ad6 0x9244e585c70c3e 0x1d6437581cf059e 0x1a0c4f3847f0d32) (w 0x1cc453b86cd0d0e 0x21e443d89e30e52 0x20cc2dd891f10de 0xe341c7837f0cea)) (q (w 0x7b42f686730c1e 0x18041b983570706 0x141402881b50302 0x29ba0f6c2e90a12) (w 0x14260f685058706 0x19ce0868ab90565 0x2a1a33ac295059d 0x1b360da8373139a)))) (q (q (q (w 0x1302419c0550215 0x2a14221491f8b3a 0x26261b784f49257 0x24ae37187291255) (w 0x19be2f981810cdd 0x1b3622c81ed0d99 0x5340a880b10f85 0x1bac167829315a2)) (q (w 0xe341c787310d06 0x1a642828373088a 0x21b42f982d9036a 0x116411f82490d9a) (w 0x1422124c2e903da 0xdcc12486871256 0x19bc0e74249836a 0x924028818106ae))) (q (q (w 0xba62f784f08493 0x29ca282c0cf0219 0x7b41248855036a 0x14260af87fc8493) (w 0x7b60f68249150d 0x2ba124c11b0269 0x170c317466f80fe 0x19fc36c879d0562)) (q (w 0x1a0e3cb86a48cff 0x1a1e22289650981 0x7b2352c745097d 0x184c31841ed88b2) (w 0x1b364bc84c28c63 0x1fe20f6c46503d9 0x1eac35e46d982b6 0x19542dd46e38dc6)))))) (q (q (q (q (q (w 0x25e608f81349257 0x26ce27189df0861 0x52a4e6c54d0c55 0x5f44bb415b82b6) (w 0xf6c11e85cb0b0e 0x8942cc83090556 0x12ec32589050a76 0x1ebc3c7862b0c5e)) (q (w 0x1e543a7879b0e8a 0x1ca439687310f56 0x184c20989e3143e 0xbfc2f542ab8912) (w 0xc4431643018602 0x1ea42d047298aaa 0x160412d872d8c96 0x1e3e1e584f08e63))) (q (q (w 0x292c216497789ea 0x282e2e384e2940f 0x1b843ae8a1f8566 0x1e9c3d087030f2a) (w 0x171c21582b28dc3 0x1d6431584e309d2 0x15340c7879b0dae 0x13a64fc85a08857)) (q (w 0xafa4fcc5c509fd 0x8a431f85e3044e 0x294604980b09497 0x192a52bc5790c95) (w 0x1e543d749b19362 0x145c269851094cf 0x1b1c0f04a698c02 0x29ce2df862a83c3)))) (q (q (q (w 0x29de483895f0861 0xafa082c71f0209 0x1c7e104829f0362 0x164a53cc16f0695) (w 0x16144de4a8587ca 0x1e543c04a878b06 0x153428087670b42 0x1682544c4cf0af2)) (q (w 0x15e427f4a97921e 0x2ab62bc85a09547 0x1d7255fc5bf09fd 0x14cc472475d8f2a) (w 0x277e4ef84e095a3 0x26c2533ca670ecd 0xa1c4a549b18c26 0x1da256bc3470696))) (q (q (w 0x15343164ad98f0a 0x1d7e3c2875e95b7 0xd1c1a582851295 0x2b762f182c08f0b) (w 0x2b7e0da83730a21 0x1902570c4110885 0x4741814ae38946 0x2b9e08e813495cb)) (q (w 0x27f2574c55f0c7d 0x9044e94aeb8cbe 0x116022851093a7 0xb04163829f13a5) (w 0x179c15f42c78696 0x179c1614aed8ba2 0x19ec0024aef8ba2 0x2bc618c83468cf7))))) (q (q (q (q (w 0xb0a579c08d0161 0x140257ac5fd035a 0x1c07f4af7899e 0x26ec2d040ff8012) (w 0x1c0c380479d8f3a 0x26ee017813a8e03 0x2be63da826b0fd9 0x241a57dc09507d9)) (q (w 0x3e23b4c76912de 0x194207cc0fd001e 0x1e543b340fd94ce 0x1e56269850a8ecf) (w 0x1c1a4b7c41314ed 0x28ee1b283a71476 0x13da53bc2870695 0x150c31f4afd8bbe))) (q (q (w 0xd1c16082c70bc6 0xbc11581b0858f 0x6040e84aff82fe 0xa960c182a483a3) (w 0x1652312c5490c49 0x15142c845958a8a 0x13561ad84d48b23 0xdc2213c359084d)) (q (w 0x6040e7437186aa 0x74e0c081d2839f 0x15c22c9c5450b25 0x150c2b945718a86) (w 0x15d62a185748ae7 0x6ba0d8c17f0361 0x5fc0d941af82fe 0x27fe2a289fe8367)))) (q (q (q (w 0x274a060c2ff0181 0x151454242ff82fe 0x244e071891293a7 0x156a2aec53b0ab9) (w 0x5e40e2455b8a76 0xd961a68364838b 0xdea1bcc34f06f1 0xd341b1437b869e)) (q (w 0x161e29e858686c7 0x662268c53f09a1 0x5dc0cd419982ee 0x27ee03589fa8337) (w 0x2872500c2d51401 0x17d45624a1d8bf6 0x26262fd8988950b 0x1c7a517c543145d))) (q (q (w 0x5943c242138426 0x1e1629e8a868e3f 0x13e22d8c5f30b61 0x19e400244f982ee) (w 0x19c633880048cf3 0x2ea002c6770009 0x1a5405d46778d26 0x1a4e36482028177)) (q (w 0x80a34ac6cb0405 0x1c3c1d342038d9e 0x1b2e38983a68d93 0xe9a367c715074d) (w 0x1cd423743a78e2e 0x1c4e39b846e8e1f 0x1342237c73908dd 0x1d5c26847158ea6))))))) (q (q (q (q (q (q (w 0x13463aa84d08e2f 0x172a39ac78d0b95 0x1eac33b45cb8f22 0x1c3e3d5870e8cef) (w 0x1cd2389c79f0e25 0x1d3c35047358f3e 0x11be3a7846e8d43 0x2ea348c7030d21)) (q (w 0x1e5c34940bb8e06 0x1b263cb86c88d27 0x1a52338c7990ce1 0x1e4c34546958f32) (w 0x1ace3c986b28d17 0x1c52381c7930e0d 0x1de400247078f26 0x80e3bc8202800b))) (q (q (w 0x1aba365c7790d95 0x1d0c38446af8e86 0x1c2e3a1870a8e13 0x19e238ac7430e7d) (w 0x1d0c36746798e86 0x1aee37a86ba8d9f 0x1b52379c6f50de5 0xec400c46d58dea)) (q (w 0xd661ac80188763 0x621aac3550031 0xd5c00c46f5912e 0xd6e1ad801886af) (w 0x621d5c3ab0031 0x20f400c43b7876e 0x1ce644780188e6f 0x6239fc8830031)))) (q (q (q (w 0x228c00c474390d6 0x1d4e44d80188e9f 0x623aac8870031 0x1f7400c47579126) (w 0x1e3644580188ef3 0x623c8c8530031 0x5c1dd40198f82 0x1e4e40c83ba802f)) (q (w 0xeea006c00d0775 0x20ac3c940138026 0x13560c284d48777 0x1bd2060c1830181) (w 0x6141ad46f59052 0x1c5e0be871686b7 0x1c1a268c17d09a1 0x203c39b417d82fa))) (q (q (w 0x1cde41287388e0f 0x1d0a39cc81d0e7d 0x20d43a7473f902a 0x1d3e41687528e87) (w 0x1d5a3a9c8210ea9 0x1f4c3bc4755904e 0x1de6411878c8eaf 0x623c6c8110f21)) (q (w 0x17e452540198f72 0x16c629785b08f23 0x6c23c9c18f143d 0x5c44f4797805a) (w 0x1e66474800d0026 0xaba3cfc90d09c5 0x1e84342875d1416 0x63c2a6862d0f4e))))) (q (q (q (q (w 0x1ee637682cc8f57 0x89c0d947c18f66 0x72c29289fb03f6 0x68c15082c28fbb) (w 0x87c1e289bc9033 0x209627184e50a76 0x20ae431857910b9 0x169a41ec935120d)) (q (w 0x1d7c27148539466 0xabc435c5bf0dba 0x170c2a6818f0f56 0xa4c16647ab8f56) (w 0x221e01982be9107 0x85c109c213053e 0xd2c1a387910482 0x1c141b1488b858e))) (q (q (w 0x13843648191111f 0x122424583f109c6 0x18d42d385bf0c2a 0x2434490878315b6) (w 0x153419b86f90dfa 0x1c044d2489384d2 0x2bfc09d48978f4e 0x225c315489b857a)) (q (w 0x29cc27148978c26 0x225a451c90d1242 0x225e0a982690a9a 0x282e20b84151451) (w 0x287e1e7822d0ae1 0x177431f8641057e 0x11fc25d4a298bae 0x28ce2d3854b0c86)))) (q (q (q (w 0x27544b989f70561 0x190411489ce93ef 0x2a2c50b49cf8c86 0x6e40df8a2a942f) (w 0x222e2fc888a9497 0xb04019822d0361 0x190c32085e3057e 0xa7c10982c094e7)) (q (w 0xa1413c82168427 0x2a2e18c8342950f 0x2c4126807f042d 0x9360ea82130166) (w 0x2b1604680650151 0x133c2bc81bd0a01 0xfc41fb83a69603 0x2c0c30c870e9607))) (q (q (w 0x192439a470f8972 0x1c3c2d385a509b6 0x1b4433c80b70172 0xa4c16683250da6) (w 0x6440dd81b7058a 0x79c0f281870316 0x19da05bc0c70206 0x19e4235846d053a)) (q (w 0x16c02c84bb074e 0xc9408486d30da2 0x15c42f186448173 0x2bfc03f8081058a) (w 0x136e2fc846d8276 0x2bda324c54f0b3d 0xa7c5724677837a 0xd2454386210e1f)))))) (q (q (q (q (q (w 0x1a4c3778316960b 0xfdc5058430862f 0x2e2583c4b907e2 0x16942a8854f0afe) (w 0x297423740b98b4e 0x1aa458184150c32 0x2c1a101c2030da6 0x1aa602d80590206)) (q (w 0x5de0bc817703bd 0x6440dd80cb1455 0x79c0f281090316 0xe9c240843094bb) (w 0x153c2bf86d31416 0x1aa42d385a50aa2 0x2c26081805900b6 0x46c150861f0605))) (q (q (w 0x24c44f8799042e 0x20403f808d012a 0x20c405980b100fa 0xfbc05c4b0b91d2) (w 0x1c744b987471616 0x297402a81031612 0xc94193814d0632 0x202c44e88e7105e)) (q (w 0x10ca05cc1510f9a 0x2a442d3841709be 0x6440dd8aa7160e 0x2c240f381e50316) (w 0x1a644b98917016e 0xc9c2fc80b90d36 0x2274473882f064a 0x12c4211847c816f)))) (q (q (q (w 0x101c3cc40b98c3e 0x15458581038802 0x297435187888847 0x20bc1928327016e) (w 0x31205bc89d11ce 0x46c150842501ea 0x19444f442581b6 0xfbc585806f08fb)) (q (w 0x12ec24083a689bf 0x15442a7857f0da6 0x109426f85a70b4a 0x1b14518874d0f02) (w 0x1f3405c8423016e 0x239c44e88d91016 0xc641938325105e 0x2de19f8151029a))) (q (q (w 0x20c44748a870f99 0x2dc10983430d8b 0x17e40ea814d02a2 0x1a8c08540b78632) (w 0xcfc1098a868f03 0x137e21284de960f 0x1302584c80b0632 0x2e42114b0b8ea2)) (q (w 0x2c2458587810847 0x1b12584c80b0632 0x27c584833f0426 0x2c2a586c5f903aa) (w 0x1743c0c3fb0f02 0x1f340b28b0c9617 0x22cc05b880b1616 0xbe417d846e816f))))) (q (q (q (q (w 0x282c33d8a5d1606 0x34406581bb036e 0xfdc354810903ca 0xb1217cc4b907e2) (w 0x11f217dc0c71106 0xcec4a5824d1202 0x23a458383ef09be 0x10940ea85f91062)) (q (w 0x61c17d8108849b 0x1a8c37685f903ce 0x6dc10c8a2a85f7 0xb444a5829b053a) (w 0x16c02c8423059a 0x239c4178831029a 0xbee17d889d11d2 0x5443e6880b0dda))) (q (q (w 0x11be30d864e8847 0x15fc2c083a70da6 0x16944f885510a9e 0x108c3c487b30b4e) (w 0x239c417814d049a 0x23a4583880b113a 0x17e441881510f9a 0xb32126c8d903aa)) (q (w 0x24ca211c6d30536 0x1af448b847d927a 0x32c083424d849a 0x16c02c867a89bf) (w 0x28ae26f810b1107 0x28ac52ecb030981 0x2c3e4b384be961b 0xe9a588c48113e2)))) (q (q (q (w 0x169c2d2854f0afe 0x2c0c3a587831627 0x108a586ca2b161a 0x79c0f2818b036e) (w 0x2c5614e82cc8847 0x108e58a88830845 0x245c3a48a5d0d86 0x2c3434c869f0d3a)) (q (w 0x227446c88839622 0x936126882f11ce 0x80c068818b06c9 0x10c421685810e06) (w 0x194455781e70c36 0xfdc354864f1212 0x80e4f884b907e2 0x230c05b824d1165))) (q (q (w 0x936240842c816f 0xbea354c481097d 0x1f3440586ed0d8e 0x1b8c10142fb82a2) (w 0x1d4451942039266 0x80c37546e38f12 0xbec3d986e31266 0xa1444e88e7105e)) (q (w 0x202c58283191296 0x23a40a681510f9a 0xbec39342039062 0x252c14283190406) (w 0x54440587cd160a 0x80e4748831029a 0x18fc17dc3cf0ae1 0x9e431089cf0dc7))))))))) (q (q (q (q (q (q (q (q (w 0x59458486c5050a 0x165c585880b0f9a 0x80c47488310bf2 0x239c41782031106) (w 0x10c2101c8d9113a 0x1d144b9893d1212 0x230a441c4bf0e8e 0x2de45980b70406)) (q (w 0x2c4437d869d1619 0x239c4178321066a 0x21f40a988d9113a 0x24263548a5c8407) (w 0x2de45980b70405 0x108c4f88b031625 0x1600286968407 0x124a211c2270361))) (q (q (w 0x1efa34bc6c90e76 0x6f42814a3382ba 0x12cc258879894bb 0x2c3622488c29613) (w 0x133c55140b7816e 0x4c00b873e9547 0x121c4de4b13801a 0x193c25d857f0c36)) (q (w 0xb3a4f8c9f10ca2 0x1bc0594b178376 0x1945794b1980fa 0x2c6e20080b295e7) (w 0x2c7603e806f001a 0x39c58e84ab09b5 0x2c7e03f80a889b7 0xfdc2614b21811a)))) (q (q (q (w 0x76e0ed810c9647 0x1ede0b6815f0f6d 0x19404681030161 0x109447484db113e) (w 0x75440581650172 0x9ac3e682550b2e 0x11f2081c26910fa 0x11f63a887450dda)) (q (w 0x2de05b81031185 0x2234450854d09c1 0x130a081c34d06a6 0x184c56d44db8912) (w 0x2c963778312911b 0x228a593c2f70d26 0x24ca451c54d0912 0x24220bbc17705f2))) (q (q (w 0x1d3435182f99456 0x18ac2a08b269213 0xc641a449338c6a 0x2ca62a0862a964f) (w 0x1e92595c6170c5d 0x96c41789331436 0x1224134854d04c6 0xa9c05b88f311b2)) (q (w 0x2c64579889e965b 0x2cbc1f78b2c965f 0x53413587cd04aa 0x2cb6461880b084a) (w 0x5b44058425165d 0x1f3412a84c307de 0x1224134887d04d6 0x24844994b3191e6))))) (q (q (q (q (w 0x12245968b310e8e 0x1534461882f054e 0x9a405b88f311b2 0x22ca499c26304b6) (w 0x230c4998b2d8892 0x2cc62a68a609267 0x26143c181770b4d 0x1bb435186c7127a)) (q (w 0x1e6c3d087a30f4a 0x22744738b310f4e 0x1a6c51541778a9a 0x1854581882f1146) (w 0xc4a451c89d11ce 0xa9c19688a30316 0x2c0c379863505ee 0x2ad4473862b0c2a))) (q (q (w 0x1bce44e854d02ee 0x23cc379889710f9 0x239c41782f88de7 0x1e94351874d113a) (w 0x23cc0bb86f30f4e 0x3d407b889e82ef 0x230c0bb8b2c8de7 0x5de49980b711b2)) (q (w 0x5dc44bc4891659 0x2de05b88c311e6 0x5de1a8834d0859 0x42a2dcc5770b71) (w 0x24ce35188a380b2 0x14ec364876f0ab9 0x2cd60c381e29667 0x1c661fe86c90e31)))) (q (q (q (w 0xe9a2aec21f0ab9 0x8d41684b378daa 0x14ec5944b39846e 0x2cee10e86349653) (w 0x2cf62ab835f0cf9 0x35a595c3071655 0x8d457b4005800a 0x34408640d78472)) (q (w 0xd7c5054b3f80b6 0x2d060bb8431086a 0xe961d283a307f9 0x2a4439e80cb0925) (w 0x252a1fecaaf0d96 0x1b4c3ba4b438ace 0x192a5a2c53b0aba 0x13825a3c5410a7a))) (q (q (w 0x17e455b4b49878e 0x2d2e1c1850a956f 0x192a5a6c40f073d 0xcca5a7c4c107b6) (w 0xdc1aa4b51863a 0x2d562b381b096a7 0x78a5abc0c70589 0x4c39b4b59804a)) (q (w 0x2cea5adc00d002e 0x1a840834b3b843e 0x43456681e696bb 0xf361e6837096bf) (w 0x10ea5b0c15f024d 0x5fc5a94b6381d6 0x2c4e43c8b1296a7 0x19f61de83c10cf9)))))) (q (q (q (q (q (w 0x19325b2c2f10599 0x100c0574b678c36 0x5c1ab4403812a 0x161e3bd858696d3) (w 0x1dee315854b0b79 0x2d0e1a48b430b79 0x1b42183c30716a1 0x1d4a5a8c25704be)) (q (w 0x22fc00b800d0026 0x2db60b680b096d7 0x10945b7c15d165d 0x258c1834b719016) (w 0x2c3c4c849639656 0x21f44618613112e 0x2dd63d9864e96e7 0x2dde34e86fb0665))) (q (q (w 0x97c4c8861b062d 0x4325bcc33304ae 0x126c3cc47778eee 0x2dc25bec4ab16f7) (w 0x95413387cd081e 0x2dfe310864496e3 0xe9a5b8cb7111dd 0x1d3451584c107b6)) (q (w 0x265c37d86ff0d3a 0x20bc2438b71066a 0x22cc588889d11ce 0xcd25b8c3210892) (w 0x1d14380893d16f2 0xc845b884bf0ea2 0x2dcc473882f054e 0x2dc643e88c3016e)))) (q (q (q (w 0xb325b9c0fd0ced 0x2b0648b893d1582 0x78a5bcc3350dee 0x16e255dc4e51576) (w 0x1e622dcc6770a96 0x159c041863f0c3e 0x251432e83491296 0xa3c474883111e6)) (q (w 0xffc1f6408382ca 0x1e642c6809b06fa 0x159c310861f042e 0x20c432186410aca) (w 0x5941a4409b91d2 0x197404d4b81851e 0x11fc44b88f3128a 0x103c0b28b428137))) (q (q (w 0x140a5a1c65d051e 0x6f4267867707ba 0x1d8c2dc862a9707 0x12fc3a387451242) (w 0x1b422dcc613112e 0x19e42ac8325064e 0x137c5c2c62b0c9e 0x1d143518921127a)) (q (w 0x225c25f87510e8e 0x20bc32e88f30c26 0x192a5c3c89d11ce 0x24f42dd8b898aee) (w 0x12fc47087450a3e 0x16e630988970b72 0xa7c01a80370589 0x159c2b2821706e2))))) (q (q (q (q (w 0x16ec2de839f0b16 0x2c201ac51f0706 0x5b410b8799012e 0x159c2b286210c3e) (w 0x20c423f86430c82 0xde204bc28f11d2 0x28ac5c185030e1a 0x1d443a286a30ec6)) (q (w 0x140a5c5c1bd099e 0x1c641bc867d0eca 0x1c6c1d2870d099e 0x59404180b2874b) (w 0x20e14783d71016 0x32c34d89731681 0x20c1d2867b1456 0x6f404b8b8b097a))) (q (q (w 0x23cc4a2803511c2 0x11244598b870b72 0x23a4473882f1062 0x15446188d9113a) (w 0x2dc4147805900b6 0x23bc02e87cd081e 0x225c4794035816e 0x25e32e84bf0107)) (q (w 0x2e1a1d2c897097d 0x1d4435188a3167e 0x2cfc5c244bd812e 0x248449e88a309be) (w 0x1d443a387450d46 0x20bc3098897074a 0x85a1d2c89d11ce 0x1884288850b0496)))) (q (q (q (w 0x190c32085670bbe 0x15942c48b7a89bf 0x18fa2dcc5bd0b76 0x6d431085130b56) (w 0xa1c13d81e5042e 0x29ec2dc45ab84aa 0x1a7436185ab0e92 0x137c23f810b0d3e)) (q (w 0x20c4302851f0706 0x24cc5c545ab91d2 0x26c33ec4bf0ea2 0x25142d588e11016) (w 0x22cc25e83a511e6 0x230c44e882f0892 0x2dc46c803511de 0x1c2c368403596e2))) (q (q (w 0x15642c28379064a 0x19dc5c185030c9e 0x24843b1893d0c56 0x1d1c3a28613112e) (w 0x20bc32e809711e6 0x6f426788c311ce 0xffc20287988137 0x1594584880a86f3)) (q (w 0x9ec10b86210c7e 0x11c41bc85b9050e 0xe94479894509be 0xe0c22488b3097a) (w 0x23a441886050a3e 0x26c4998750897b 0x19f204bc8c3012e 0x23cc2b2864308fe))))))) (q (q (q (q (q (q (w 0x25c22488b3074a 0x12f4470880b1612 0xd446c889d105e 0x230c05b88ef16e2) (w 0xa3c2078b2e806b 0x21f440587cd084a 0xd40a6815302a2 0xd605b88c311de)) (q (w 0x241204bc6210c7d 0x2de190809b961e 0x11fc4e543a58912 0x16ae3bb8334897b) (w 0x18fa2dccacd03c5 0x297a385c2170ace 0x4c5a947198c26 0x93620a824c8e37))) (q (q (w 0x27623a4c9ab0d79 0x122425f47658caa 0xa1c13d82168eef 0x60c0bf82be912f) (w 0x26ae0b6834a9267 0xe161be838516d1 0x297e1628aff0265 0x2b3637b89170599)) (q (w 0xcda587c6150c55 0x2ac618785551562 0x2b02597c11f0265 0x92c0e74ac18642) (w 0x2b0a5a0c5110a16 0x151c26a4ac38d3a 0x2da61908b7889ab 0x10c233ec4890cf9)))) (q (q (q (w 0xb025b8c4bf12ea 0x6f40ef4887910e 0x2dee227803496f3 0x16825c2c57715ed) (w 0x138c57b8b8783ae 0x259c3254b8b8f06 0x15e45c6c4bf12cf 0x24243b54b8f8c26)) (q (w 0x1d9c37d49098eda 0xe960a983a49723 0x21bc01a8b9394de 0xb125cacb7b118a) (w 0x2b0a5cbcaff0542 0xe9c4958a2b04aa 0x85c1eb83ff0b1a 0x188430f856716d6))) (q (q (w 0xc843b289cb0c86 0x116445284870902 0x207c41088bf08fe 0x19540a988bd110a) (w 0x2dac2c6870a9457 0xb1431b849b053e 0x159441088bf156e 0x36c57987528e17)) (q (w 0x57458c81b10e16 0x16f44958567081e 0x95413387c5081e 0x1ffc32a85f303aa) (w 0x2dec4378035172a 0x1bfc3a684be8e17 0x28ac190870b066a 0x2dec4378153006a))))) (q (q (q (q (w 0x1e0c101470b972a 0x1bf448b893d1462 0xc8419a86f70df6 0x207c38588c104d2) (w 0x54c45c88bd110a 0xcd2101cb7b10de 0x9a41908b011722 0x14cc29088c11176)) (q (w 0xd443781530406 0x2292101cb7b1172 0x1f140a884590cfa 0x180445d87ff0e3e) (w 0x208445f85f30c1e 0x2dec45c8885103e 0x14cc01a820305b2 0x19f601a82030cc2))) (q (q (w 0xafa37ec71f0f89 0x177431f888716aa 0x14cc307470b8bae 0x198433e88c50e16) (w 0xb645bd85f303aa 0x1ffa33ec0350406 0x29ba37ec1510dfa 0xbe4452492b8912)) (q (w 0x1e94351874d08b2 0x207c495862b0f4e 0x184c2a688bd110a 0x22e433e88c1006a) (w 0xf842c942f996f6 0x250456287529257 0xd0c4a5890100fe 0x5443ff87c5160e)))) (q (q (q (w 0x17cc0ea82f9029a 0x80c16c8821117e 0x1bf2515cb7b006a 0xbe437ec821117e) (w 0x80c16c8b7b1456 0x242458042f9806a 0x148422c88bb114a 0x196451486fd0c1e)) (q (w 0x19f446082f9118a 0x22f445c820305b2 0x17cc5bd881f110a 0x5dc4404035806a) (w 0xd9438487728407 0x70416542f98ab6 0x70c167467d863e 0x7f237ec6d10cf2))) (q (q (w 0x18b23b9c077036a 0x1cd43d64909861a 0x15e4309872c9457 0x4c609880aa8e5b) (w 0x13a62a6861309d1 0x18f2163c5f9058d 0x1e0c2cf463d8abe 0x18ce2ab8632958b)) (q (w 0x16f2022c0430089 0x24542204b078ac2 0x11025bdc74516ab 0x2dec25f4b918b82) (w 0x2e561fd8ab496f7 0x13d2385c70b1451 0x1c141b24b9995de 0x107c21d4b9b8cda)))))) (q (q (q (q (q (w 0x158c0d484f0973b 0x2e86300860e973f 0x7b628581ed0a19 0x29b25d1c4d309e1) (w 0x152c5d2c51709a6 0x290652084be974f 0x180428b84d303d9 0x2eae06984309753)) (q (w 0x2eb630085170c1d 0x13fe222897109fd 0x2ebe0b68a870695 0x167a4b8c9710a05) (w 0x1ea62bc8a570f52 0x2ec60b28a870685 0x1932511ca2314ad 0x39c57a4bb394ce))) (q (q (w 0x2ed626784e295eb 0x2ede241841916f5 0x2cee1878b3b066d 0xbfa5dcc2d5134d) (w 0xbf61a5834705fa 0x2eee2f784d30bd5 0xb325dec2950561 0x2d7436f4bbf8642)) (q (w 0x1ba456c850296bb 0x5de24481769783 0xaf416082a116a5 0x2f0e0a9810696a7) (w 0x24d25a9cb530875 0x19644348bc58642 0x2f1e1a783510886 0x2ea25e4c72302ed)))) (q (q (q (w 0xd3c2214bcb8aee 0x19643204bcd86a2 0x2f461bf850a979f 0x20625e9c6051695) (w 0x8b40d748198bfa 0xd4c1a78a5c97ab 0xbf617e82bc94bb 0x23da5ebc4ed0875)) (q (w 0x1ee439948f78bee 0x2f6622788848f73 0x1d82443c2d9110d 0x34c5674bdb8d0a) (w 0x2f7616f82c0959f 0x2f7e3c586d70561 0x1b925f0c2d90581 0x297441d4be38e6a))) (q (q (w 0x2b341994be59122 0x2f762f98bdc959b 0x164a5f3c2950e69 0x144428581cd07ce) (w 0x3de07b844697d3 0x167a5f5c55f09e1 0x5da270c4e1121e 0x220445089e312be)) (q (w 0x243e1a785f10bda 0xd341a880d30865 0x2fbe3af810297db 0x28425f8c5f317c1) (w 0x21a23b6c76d0dda 0x184c19088a10cb2 0x28462bc8a570ca2 0xd0a5f9c1511519))))) (q (q (q (q (w 0x17844eb4bf59296 0x18f62fa863c93af 0x15ca04bc55f012d 0x134c27a4bf7845e) (w 0x2ba62fa8ae897f3 0x22425fdc081026d 0xa545df4a5d94ba 0x2ffe22f889c97fb)) (q (w 0x2b6429c852117c9 0x300623287da97cb 0x1cbc2278bcd1109 0x54c5674be597ca) (w 0x11643ed88691102 0x279c17382e310a2 0x2ffc444834f0c1e 0x300e23f8640959f))) (q (q (w 0x184c22c82031142 0x29344b987b10c96 0x15e42eb8bcd0e56 0x2f9456786011122) (w 0xb6454d88688407 0x11644408bed10a2 0x297254dcbff1112 0x2b6454d860f0c02)) (q (w 0x1cac397870112e6 0x11943ed8bcd0e66 0x2f64101883b17ca 0x34c3098aa88407) (w 0x17b42f78bee8fb7 0x17b44508bc90406 0x17c44408bff1112 0x2ea408142038406)))) (q (q (q (w 0x284432588910aee 0x1cac526890d0f62 0x22241a8834f087e 0x1964450861317fe) (w 0x1e0c2d141038406 0x2ffc5e38668869f 0x40e08182030b2e 0x22040bb895f1799)) (q (w 0x40e0818bd882ef 0x2ffc444845902ed 0xb020bbc44f110a 0x2f32101c5dd0c16) (w 0x168e2278885178a 0xb644408bed10a1 0x14cc2f6860f08b2 0x22642d188690cc2))) (q (q (w 0x2f3439589730206 0x10ba081c44f110a 0x2f3c5f0847f018e 0x17744408bed10a2) (w 0x228408184590bae 0x1cac4b9890f02ee 0x2ffc444834d179a 0x168c434844f110a)) (q (w 0x20405941039802 0x2b2408441778812 0x17cc16c860e8813 0x16f41f085b48b47) (w 0x40e081889c8c17 0x20ee0b580e30269 0x142a442c1cb03f5 0x2f542774891870e)))))))) (q (q (q (q (q (q (q (w 0x22662e985e509ea 0x22862f686550c1d 0x8ac0d7490f8a3a 0x48e091830292bf) (w 0x41a199c30d0665 0x24dc1674a1181a6 0x3400b873894bb 0x289a54dc8af0026)) (q (w 0x164a564c3210c26 0xa7c15f4acf848a 0x9cc4d04bc78346 0xc9419389bc9343) (w 0x34c4e5884e9793 0x12243098926979b 0x2f6601b81ae97ab 0x2bea5f0c6551369))) (q (q (w 0x184c5c64afb8802 0x190a5f6c48917cb 0x2dfc10b4bef8cba 0x33406a867a96ff) (w 0x4c00b875697ff 0xb32600c7eb001a 0x301648a8917126e 0x2682603c3110c5d)) (q (w 0x177c0af834915ca 0x88c31a4c098bce 0x24844ea8311055e 0x302e1ec837a8c6b) (w 0x241a606c3211405 0x30463758c0f949a 0x206e40d881f059e 0x41a40fc3730889)))) (q (q (q (w 0x99c2d54b7796ee 0x4b4056426780ba 0x174c06240ad8162 0x16ae4c38440825b) (w 0x4322e9c16d0685 0x38c163498780ba 0x304e56c8500858f 0x127e24f85710c7d)) (q (w 0x206a527ca4f0881 0x5ec0bc844f08b2 0x5ee0d48a8482f3 0x20ba40dc163068d) (w 0x134c5a5417982f2 0x3f607e8500905f 0x29f25a5c6e70c99 0x184c52b4c15818e))) (q (q (w 0x24ee244893a982f 0x2f1a5fac16317e9 0x306616a8bc78bfa 0x10ea2cfc5770b3d) (w 0x15c260dc5fb06d2 0x307e1e98c1d845e 0x2c8a610c0790229 0x12a43204b23890e)) (q (w 0x30962f0843a9847 0x206a613c97f0dc9 0xefc249481b85c2 0xf642e0843e8927) (w 0x8a42b843d9969e 0x30a61ae8ba4969f 0x285a4edc9db0861 0xf842ca4a178912))))) (q (q (q (q (w 0x17aa2cac5b50b7a 0xc04060811f0c4a 0x18965338a568603 0x5f2268c35309a1) (w 0xd4c38b417d86a6 0x1c5e1e98bf686a7 0x7b24ecc65d13b1 0x17d404b41ed8c02)) (q (w 0x221e2f98886812f 0x2f3a5ddc6011775 0x17341014bcf8be6 0x2cf62468b3c8407) (w 0x28a23eec0070fb9 0x17343854a298b9a 0x29ce2fc8a728e17 0x99a5a9c5ff16a5))) (q (q (w 0x9945584267829e 0x2fde0c28c089563 0x144a582c15f1609 0x1f72287c50f0bb2) (w 0x151c5fb451380d6 0x212c03b87cc8fbb 0x212c035889e97ef 0x120424383a69813)) (q (w 0x30b625189b49857 0x190c55b85e117ad 0x2f5e07584a90c82 0x163438dc0170e35) (w 0x7cc0f783910b76 0xdc1e581b10ae2 0x8b421d82c1042e 0x178c310861f02fe)))) (q (q (q (w 0x2adc32185490bc2 0x17dc25480eb1396 0x190c60f813a806f 0xa5437682ce83df) (w 0x1d240ef41f3837a 0x19dc0de80d7047a 0xa5454086bc81af 0x105c2e545e1837a)) (q (w 0x157433c83630c2a 0x209401083c50b36 0x7cc3b084e509c6 0x17840f181df007a) (w 0x1b4434987090ede 0x6f42818b830206 0x63c14a80d7099e 0x35e0bc86770a7a))) (q (q (w 0x107630e841d0b95 0x185c1b18a0b0b95 0xf145578b330e06 0x1054447455d82f2) (w 0x187420e85cb0cda 0x166c10f80d70aba 0x1d8427284e3078a 0x14f45c1810303e6)) (q (w 0x78c01e81df0cee 0x5e426781bd0a06 0x10760cb82b283e7 0x6fe0df805903c5) (w 0x1efa2aec1791735 0x16340a885bb04fa 0x159c1ff8217020e 0x187c31086431626)))))) (q (q (q (q (q (w 0x25bc23f89cb0eca 0x1ccc3518879102a 0x1f6422f8871120e 0x113c437853308ca) (w 0x16240f6459b92a2 0x6f424d88751626 0x178c2f382cf1396 0x172e3b286550526)) (q (w 0x16241cf8a630f2d 0x272a2f0c3ff06fe 0x78230ec61f0936 0x61c0de873300ba) (w 0x2adc43a89070f7e 0x31c0f6825504fa 0x166c438886f0b76 0x195422f844f07fe))) (q (q (w 0x1f6416e88390b1a 0x22820f0c53305be 0x784539859b8a6a 0xdc2b3821710da) (w 0x190c2eb85df0c42 0x21e440a89cb136a 0x31c4b741e18caa 0x180c101886f0e07)) (q (w 0x19542f685330c1e 0x1dbe23f896e8e93 0x2c4c0f084a910da 0x1e5e32a861d0eca) (w 0x157c57485df09e1 0x31c15d8797006a 0x1f6416e88390bda 0x12a4436874905be)))) (q (q (q (w 0x78423f84a310e2 0x195430e87651626 0x1e5e227886e85bf 0x29b42c683910b65) (w 0x2ba40d485df042e 0x163632a855f012e 0x17842bb867710e9 0x20e432a86370b66)) (q (w 0x17aa31bc3ff10e6 0x109c10185e109aa 0x18fc2b381b10012 0x1634216835d0c6e) (w 0x25cc56c85cb058a 0x1ccc395872f0dda 0x1e5c21e8413120e 0x17b443c881505be))) (q (q (w 0x11fc3a482dd1072 0x128c43884a910da 0x18743b28b1303c2 0x29720f0c5330caa) (w 0x1392101c917122a 0x241a16fc2b317b6 0x163608384d59262 0x10b22e5c8d716b5)) (q (w 0x19ec2ae83a7090a 0xa7416745e182f2 0x123454a842c8c6f 0x2b2233bc92112e6) (w 0x5c00c4749852a 0x1f2e3e58013001a 0x209625d8965120d 0x24343c9488f8912))))) (q (q (q (q (w 0x25964b48a569143 0x138c1e285511379 0x192a4b4c17909ca 0x1c341bd4a638c32) (w 0x191e14b86469593 0x2cce2e885e50875 0x2d6e26083bf097d 0x27c23c2c1790f09)) (q (w 0x5e452549f182f2 0x19b60bc866c9497 0x282a338c1790ce1 0x5e433d4a0b82f2) (w 0x2a460bc8a908cf7 0x1b4233cc1790cf1 0x5e436946d182f2 0x2a9e0bc8aa68da7))) (q (q (w 0x1a52349c1790d25 0x5e44de469582f2 0x2d460bc8b50937b 0xff218bc179062d) (w 0x5e400243fd82f2 0x2d160bc8b44800b 0x2f2237ec1790df9 0x5e45ff4b8382f2)) (q (w 0x2e6e06c889e82f3 0x2f2645a86551161 0x1ae633c86b90389 0x124e24986cb0e79) (w 0x1b42417c519105d 0x63c4204bdb8cf2 0x49c09c4bff9172 0x49e0048033005e)))) (q (q (q (w 0x30be11682270b6d 0x1de2344c66d0d11 0x233400b800d0026 0x1ebc51089069863) (w 0xe9a61ac9831867 0x126c6004c378cf6 0xb6c4e24c398956 0xd2216dc32d0faa)) (q (w 0x171c28049c582da 0x1bb461dc763059e 0xc9c5a58a3e987b 0xaca61fc1c10b0a) (w 0x260414a8c41831e 0x311603a87569887 0x311e0fe802d03ed 0x123a550c1811541))) (q (q (w 0x10ea364c6c90e76 0xc0a39dc5ff01da 0x312e2ef8c498bce 0x19340ef8a310f5d) (w 0x28c63098579037a 0x61c626c52d09e1 0x150c5d688dd1462 0xd46184c4f8a8e)) (q (w 0x14842d14c519802 0x315629081ec98a7 0x233262bc5470a8a 0x315e62b8c5988be) (w 0x18fa62dc459115d 0x31762a185490bea 0x224262fcc5711d1 0x18fa630c5470a8a))))))) (q (q (q (q (q (q (w 0x28641594c638bda 0x28fa50cc295037a 0x1e143264c65837a 0x31a623288e898cf) (w 0x13ba635c613125d 0x151c2a183690bf6 0x13a62bc84e898db 0x317c46e831904aa)) (q (w 0x150c2a48c6298df 0x221c0d882be8a93 0xb2c632829310c2 0x6f40f286bd122e) (w 0x135c18c88470416 0x2862631c84700ba 0x2184457818f01a6 0x211c63185f30be2))) (q (q (w 0x2394147828b0f96 0x300419c825518de 0xebc1da83b918d2 0x15244768c5f11ba) (w 0x24e250cc33d11d2 0x218430985791696 0x14bc47284f1131e 0x150c10a82110516)) (q (w 0x317c46e83190a8e 0x17bc19e854911da 0x8564748a1911ae 0x15244768319189d) (w 0xe44536498f8bde 0x23945a5c5270b66 0x235c10a8847131e 0xce419e88e91432)))) (q (q (q (w 0x151c2a1854504aa 0x15143308b4a842b 0x13ba4c7c5470a86 0x263c4744a198a52) (w 0x235c2f788e8931f 0x13c41ca84f69697 0x151c2a181df030e 0x6f44234c4f908e)) (q (w 0x318e351810898bf 0x9545a58c5f189d 0x305c4764b4b91ae 0x1af449e88e90cb2) (w 0x235c4c788e51696 0x313e62e88ec9697 0x31765f6814d068d 0x13c45ec88af05b2))) (q (q (w 0x82c2968a6d18da 0x17bc10a85470a86 0x31a62aa89bc98bf 0x15e44748b4b18bd) (w 0x316446b898f11ca 0x286c3c3498f91d2 0x2d2c4c78c4e8f0f 0x89406b498f91ae)) (q (w 0xa5463282af064a 0x1af43b1891713aa 0x63c35f890d09c6 0x19642a44a1b899e) (w 0x263c50d88469697 0x263c12a818f16f2 0x2a244764b79908e 0x313e330865911ca))))) (q (q (q (q (w 0x135c229844d18a1 0xebc1da83b916d6 0x114c5bc886088a7 0x114e474898f108e) (w 0x1af25bcc54911d9 0x1740f28c518406 0x11943f54c5f837a 0x239414787cb18be)) (q (w 0x6f46278b791512 0xee41da83af04aa 0x23a4229898f108e 0x114c17188e888a7) (w 0x26be4d782b0931f 0x313e4768b4b11d1 0x11646188c5d115d 0xee41da83af08be))) (q (q (w 0x23944c788e90af2 0x313c10a84530516 0x30c41fd89b0842b 0xee41da83af0cc6) (w 0x85447288e90af2 0xa2414587cb189e 0xed41d7825508a6 0x315c46e42158772)) (q (w 0x1740f24215842a 0xebe33d8ac883cb 0x23a21dacc61039d 0x2f642774215842a) (w 0x151c2a1820b09e2 0xee607081148417 0x1432229c04d039d 0x54c5b443b5876a)))) (q (q (q (w 0x263e5e284448f97 0x138a4d8c45f11d1 0x22fa564c221044a 0x1f2c3f54b69889e) (w 0x21e4466825508ca 0x85647489b1042a 0x17a4d8c4890db5 0x54c19a405f8d12)) (q (w 0x313e3598aa68d13 0x317630a84850c55 0x317e2e685dd057d 0xba62a3854305d1) (w 0xed2105c5ef0415 0x27bc06b43b58c02 0xed206bc18f176a 0x8462a382110a8a))) (q (q (w 0x1eac188830901ad 0x237410588d70a9a 0xb8c43088470422 0x282449c40d785b2) (w 0xb9c3f5832102a6 0x21e416e8861061a 0x16d44728b7901ae 0x82e2a18545042a)) (q (w 0xc344888457115d 0x82c46682dd10c2 0x23945bc80d710f2 0x150c2a282150b6a) (w 0x24e2105c2e70fd6 0x218410586d7122e 0x35c43c832105ba 0x8542da88e516f2)))))) (q (q (q (q (w 0xba2105c5430a8a 0x2a2451888d7030e 0x84413488dd037a 0x21e4190820b108e) (w 0x16d44728b7901ae 0x82e2a18545042a 0x1ebc510890718b5 0x180c45f85791306)) (q (w 0xd2c0af88068423 0x22ba173c20b042a 0x17cc2f888611362 0x152447682110c1e) (w 0x23942a381ed11ba 0x150c2a282150b6a 0x21e423287eb0416 0x2ed2105cc5905ce))) (q (q (w 0x7dc46b81870a9a 0x6d40de884718da 0x1bb410a8937059e 0x28843d6890d0f66) (w 0x23b42bc89830f5e 0x15140f688dd0cb2 0x233433088e50a8e 0x22ba108c20b0cc6)) (q (w 0x1ebc5108211120e 0x15e432c88ed1306 0x198c46681ed11ba 0x198447285470a8a) (w 0x2392108cb690416 0x1964476866101ae 0x194206bc2110416 0x2f1449b82118f82)))) (q (q (q (w 0x23742bc82e78642 0x23942a3854503da 0x233406b88790caa 0xba65b4820b0cae) (w 0x12ec3a2893d1325 0x21e422e88af0912 0x19a42db83ef11da 0x35c10584b705d2)) (q (w 0xed62a18545042a 0x233222ec1bd0e91 0x319a1dac3b508c6 0x24f459d83211622) (w 0x1d143808921167a 0xfbc26187510e8e 0x19a446e89630b6e 0x12dc0f681530912))) (q (q (w 0x22542a385430a8a 0x35c43c820b042a 0x23b430983b50fd6 0x316422c88af05d2) (w 0x117c1c88a0c876b 0x15141da88d714da 0x82c10a85470a86 0x289a06bc2e901ae)) (q (w 0x2f144c7893709fa 0x35a105c32105ce 0x75c423421595a2 0x1d9c5da85010a72) (w 0x1cb43d687af121a 0x8542a6857914ae 0x23b426780d70c26 0xba662b88dd1696)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389877416323669033009156),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(26,8412530502476195242009),(27,1153060608130326709),(34,9076843046387410083975),(47,19948161548430509430849540),(65,1135043459968409693),(75,1153060609002873019),(77,563003285909782560),(86,7674638250120938897544),(91,563003285909807136),(92,139102919516319),(93,15975249690491451768851),(96,12081062043),(107,16712032488),(123,74357129229057803179778183),(124,117658348617879),(126,495452590436761638),(127,117658348609669),(129,67),(130,27808430166941764950327304),(145,9224227823600260079763),(147,8117549279416625119365),(150,9039706321523815121043),(152,66800826099900788803485832),(173,8191210140077684605070),(187,8892253978219376681096),(188,15089819494550180372486),(189,9335097462319832539309),(190,218259904036963),(204,10773348923201055662084),(205,10773348927599370608644),(215,810742502202318980),(216,1026915284316102788),(217,1026919682631049348),(223,10920936384940078211079),(226,10847144907794660253702),(231,95668787273862),(232,126455515512999),(233,126455515504774),(237,84626615338611193600483348),(240,9335174030108285902912),(242,10920688686960707051537),(246,9187550532977523703905),(247,77380587588826833874059412),(249,7261835529744121292993717613133828),(257,27716673574),(261,67077122220097),(264,7382482994),(265,9003038031501988372648),(266,16712032368),(292,990879889623253139),(294,1531277205727518788),(307,2398355975300804935697),(338,102266662445202),(341,37782695435645196773670965),(350,101167217803412),(355,633901771793477300343650123929),(365,633898145016045478053218156568),(367,30528992813381748808515604),(371,7382687809),(372,136904969822309),(380,33853944789819434383802372),(381,1080994217999442092),(382,633896029395834130854936010900),(383,1053947328648847525),(384,623996137740766995190251774107),(387,1441220604597854240),(395,37480611392548597437677612),(409,11806479192865823432736),(423,15680241429891399680048),(425,224307217989731),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(433,1459212463857246212),(434,1459221259950268420),(440,1026937276964839556),(444,136355616866513),(445,1468229558850871302),(450,70730204196258027511496836),(466,563003285440045081),(467,15053020595190753755202),(469,923326993851793540),(471,30830486412040401280090116),(472,932334193106534532),(475,986377388634980484),(476,6789122479188201242757),(477,119860593524899),(486,1026937276494618756),(492,945892588104166460805685567520),(510,168797668150216573936684183442075429158916),(513,72845418376549429549342860),(516,187468410421256),(526,11363649242107861958661),(529,1026918033095172228),(530,118209647992979),(531,981902380739747986),(533,1020100375804530819952653279273),(535,12544200349122673803284),(553,95668787273879),(558,563006582632652841),(566,42041784868921391234249543559689699473),(567,25636094011),(571,554661822473859659052858130574),(574,2891838),(585,2515281262251981731508037960171586),(591,5192923331761572848961158962192556),(606,1153060609606459485),(616,222108194734179),(618,18858303573),(620,13134568224770857803817),(621,12987070831176964505632),(623,348491185552484634634873123743612358148258),(624,34156213174253781957345348),(628,4612194981816908103728),(633,1062977070777794724),(636,421967749281312230811522458248172875595780),(639,495452590436966470),(642,10330415389651463372805),(643,7121298997547969536145),(644,116561185874004),(647,1071984270166769830),(649,8523422683936004055175),(685,13429734148748914294828),(686,30225949706249592599789572),(695,3579082729299630407712),(696,1080994217999302828),(697,1135039063399170220),(698,1135037413527748780),(707,15053047628335000698926),(710,391859898973102100),(712,131957436235982),(713,131957436039342),(714,77380144848956866029813934),(717,9335174032860353331369),(719,1657456062096048208),(721,9445854497302006735029),(725,210029673037911),(728,5213203265182545509298726564601992),(732,1265534037829910536),(741,1026940575633997924),(745,869299194036617361),(752,3791296842547965798877896812522907600360095748),(773,9445818463007429746864),(782,140754468692149),(786,197370525392999),(792,1711436585126035516),(793,114852565098902885036040252),(794,15385147558008279416877),(795,20804059155),(798,9445872513900143747292),(801,140754468831452),(803,11363577188362718978073),(804,13577312605488041033805),(822,1751936540138848260),(823,7674638263316085088398),(824,1769950938648330244),(825,16020111946448387969286152),(826,20804182054),(827,15385147574503101579341),(828,1823994134176776196),(829,1842008532686258180),(830,1396172513696170031),(831,15385147558008749203476),(832,436895897461628953),(833,3186971),(834,3547445),(835,436896997980028960),(836,11806353092076257017881),(837,3252489),(840,3547409),(841,1751958533056086060),(842,1769972931565568044),(843,307041169708493863709275947074),(846,3449113),(848,3514649),(849,3547417),(850,226505905635360),(852,1585320401255964704),(855,3318049),(857,3252517),(860,252559716987521837668862312452),(861,3350823),(864,2892073),(865,3481897),(866,1116998822943662096),(867,3547433),(868,262472305979671137239970709570),(869,14794766178158820032578),(870,1445708812874547232),(871,14942340130748496445506),(872,1819512527466643500),(873,1842030525603495980),(874,3350833),(876,105563922047040),(877,4612100396326712680473),(880,14056905428455328612372),(881,633901773896676373164203942060),(883,3137847),(886,3547447),(889,1117010915759415428),(890,80273342496875),(894,51509735027119074660946957828498800644),(896,3547457),(897,81919790997589),(899,756685010740740136),(900,3318085),(901,77380587620352028849905832),(903,1126004372998103199),(904,226501543010324),(905,15385134047211947704346),(906,3318109),(907,138554573168781),(908,563003285909766176),(909,8634058124478226407589),(911,77379886400858657276551313),(912,1153027619828392103),(914,1531274456545517588),(916,14020088513050473570349),(918,563012083076882480),(920,549501284194312233),(922,1878068121400131634),(923,1026900988382969956),(924,954843394345042004),(925,8117526774614708363397),(927,864771401797632064),(929,1134987379439861884),(934,3514721),(935,1080944183911415920),(937,963850593599782998),(938,1035908187637710950),(939,684627416702812184),(941,1157563658807279681),(942,3449189),(943,3481957),(945,3383655),(946,139104932995277),(947,3449191),(948,24092794965),(950,197366699671590),(951,121501874036756),(953,8560118009301033951271),(955,1585335794821406752),(956,1008886589873487968),(957,7707949547534089733677800754200668),(960,4169401027416077508616),(961,3481969),(962,33551491928950896100589612),(963,202866405638224),(965,1860053722890649650),(966,810728206269186100),(967,73753035317191154129739940),(968,9445872477612233072813),(969,107605761626495690282967060),(970,9076870068535266418886),(971,136902083264576),(972,136354073264332),(974,1715933587817988144),(975,1878060425020194852),(980,549501284194771024),(981,4612194980714644938793),(987,12953329680),(988,23018848306),(992,25703202866),(997,53330676416537),(1005,37782916774054983438344217),(1006,9445755388970327679135),(1017,86871217586308),(1021,8892199939422498898056),(1033,2398355979149565435924),(1036,8449437547607555735699),(1037,9445602264932320272537),(1039,22952861783),(1042,436899747228983376),(1045,1080990366486618164),(1047,1108016365720871127),(1049,153940822065177),(1053,990898033041555609),(1054,5839167550),(1065,1337631218984419376),(1077,1391679912071176228),(1089,3579082728198776291348),(1090,70126220762165797121491079),(1091,1121502422235496581),(1093,42540427894171886084087061399695802528),(1094,1711436585461653564),(1095,563003285574426704),(1096,9076870068535266394247),(1097,20771479608898340437291402634765606944),(1099,8892384591956164354210),(1100,70126147096801536703266948),(1101,68916889114188143675048084),(1103,136349240836228),(1104,126041880375618785197236244),(1105,1261030437799796743),(1146,1540287703248683087),(1147,139105000063189),(1148,238048428572710),(1149,2892057),(1150,154487894016032),(1151,4612122914324044054553),(1152,101167217877125),(1153,101167217844357),(1154,25636610110),(1155,22951944277),(1156,14020088513050138124341),(1157,8523332619641111781512),(1158,3416421),(1159,9335174032860353716408),(1160,1387155418501259289),(1161,1098984424098644121),(1162,3383639),(1163,3383607),(1164,279244069765586952),(1165,279250666835353620),(1166,279252316102795284),(1167,12987016795678822506528),(1168,3416445),(1169,1589839396126556220),(1170,4612235516962065317968),(1171,4612235516962065317920),(1172,4612235513113774497824),(1173,131957436063918),(1174,1071984270166614182),(1175,1720442135448969278),(1176,2810137),(1177,134152768102563),(1178,2809918),(1179,22951944243),(1180,20804255797),(1181,12544348973408069525524),(1182,3383679),(1183,3137917),(1184,815239504155795596),(1185,101715093749800),(1186,16443154556),(1187,1157564209166024768),(1188,1157562001754161216),(1189,8633945526239057166495),(1190,136901277941812),(1191,12080283700),(1192,12885590080),(1193,1253460),(1194,136899398893592),(1195,688152),(1196,16644251744),(1197,1253472),(1198,786456),(1199,810740302977540228),(1200,136350247157824),(1202,4501514517374382506016),(1203,23690428526),(1204,484580867991042345405566264820243863289892),(1205,58337460013471634447188104),(1206,3121461),(1207,50583374045204),(1208,1544791303614152742),(1209,3416405),(1210,2892117),(1211,9003056068993060806820),(1212,990912325283471508),(1213,176478126473248),(1214,1153027619224346784),(1215,1878030185027371028),(1216,101709120864280),(1217,25636610158),(1218,3449173),(1219,10330361346455935025169),(1220,8560320698775009263749),(1221,23019339886),(1222,210015110414398),(1223,5839044673),(1224,25636585537),(1225,25636610113),(1226,3137857),(1227,495431697299800096),(1228,2629943),(1229,176475777417254),(1230,7010478905023045746830),(1231,1112523260728615060),(1232,8633945523490613698722),(1233,12080848948),(1234,175926222913568),(1235,9445818439364708212896),(1236,9335178535359059959949),(1237,1153027619828400273),(1238,1387155418031357977),(1239,14094699641476494041108),(1240,4612122914324849532953),(1241,267425577478563625112409767956),(1242,1153060609002873052),(1243,140754468831411),(1244,16980549716),(1245,990882638469431429),(1246,262470492037476332793191841836),(1247,16980549684),(1248,1098979476296073363),(1249,1098995419416273043),(1250,1153027620231053457),(1251,968383332164452484),(1252,828761848849703060),(1253,1153060609606779061),(1254,14020088513050473963612),(1255,633901773675270397284876402850),(1256,210014305050686),(1257,131957435981998),(1258,3416373),(1259,140754468700371),(1260,139104395829441),(1261,1391662868097286164),(1262,1253462),(1263,1535786853340037188),(1264,30528992889958886600376340),(1265,188022327517254),(1266,3514709),(1267,9445854497302006636713),(1268,72846340790327503502999688),(1269,1044936279962443912),(1270,140754468700269),(1272,520009944979183266290998858662258516803628),(1273,25636094003),(1274,106113677852696),(1275,15384967400829514850324),(1276,1612349146651058246),(1277,1040432680804884615),(1278,1153060609606820021),(1279,131407076188334),(1280,8560158544446727987336),(1281,210029672849470),(1282,1153027619828400281),(1283,1715922041267961924),(1285,262468981064678267941168398340),(1287,208915598639164),(1288,1261054628464951321),(1289,292761466791313440),(1290,869295894897680544),(1291,4612122914324513988628),(1292,9003096605238199337156),(1293,1337625720956297257),(1294,1044961022799683748),(1295,1080994217999442085),(1296,3449175),(1297,188574432370791),(1298,210562315862086),(1299,67074370453542),(1300,77380587620358628872487093),(1301,1724945734069534770),(1302,5111771407403575510474127448834244),(1303,623994324093810174514053849224),(1305,864779649812004880),(1306,1855551774141546588),(1307,1878069772278267964),(1308,169328817643556),(1309,262473514794756239832709087236),(1310,76473561146694288360972484),(1311,170428463489062),(1312,549492487027671072),(1313,210562987032656),(1314,9003074085041039228997),(1315,6896623451315922887678104405975122),(1316,3121495),(1317,2150190453584585897409895756611588),(1318,3514711),(1319,47834259144742),(1320,62870636662092569238446216),(1321,134152768102547),(1322,2810165),(1323,210014909112423),(1324,25637642302),(1325,4612122915425703477313),(1326,188037292810278),(1327,604183654621506695799975919764),(1328,208915598770268),(1329,25636487259),(1330,188572754477088),(1331,3137895),(1332,1121523316177813670),(1333,37783433354935644281241632),(1334,9187541525778134745284),(1335,136903559659604),(1336,47833453862950),(1337,77380587534779237883355304),(1338,8892402627796626964589),(1339,9445818439364708245664),(1340,1153045212618490032),(1341,1585381974309830688),(1342,40546159957512829663711936759556907028),(1343,1153027619828400287),(1344,27716370470),(1345,5192920853161189796119410466226348),(1346,9335097462319832473764),(1347,8633945523490613641361),(1348,4612194981816907989030),(1349,869295894964731967),(1350,1585329197751205905),(1351,228700566265876),(1352,1787965337157812228),(1353,117660697501782),(1354,14020088513049064480837),(1355,1607847196761096240),(1356,563000535318757408),(1357,981901280825409620),(1358,1585320401322909721),(1359,1261030437799796753),(1360,8634116660276118233255),(1361,1612350795918647366),(1362,990894733097427084),(1363,1783483730447679532),(1364,37783433354950489835978772),(1365,15200680126069894455316),(1366,1657386792527913008),(1367,14610298737421724516418),(1368,4612194975767178092576),(1369,15385147558010427047996),(1370,34156139337732942207516704),(1371,9445872497403442266260),(1372,2531609),(1373,30528992813375150933442568),(1374,11363577184513824161817),(1375,1612356293946564678),(1376,3383361),(1377,1265547233580154912),(1378,1914091971422290000),(1379,6896623450106886374054148761600020),(1380,1603336999258267693),(1381,1265558230038773780),(1382,292768064666484768),(1383,131957436039345),(1385,391858252256002086),(1386,3394583760613008416788),(1387,633898146528692004546223014047),(1388,3481959),(1389,14020088513050473963580),(1390,1130537659238097044),(1391,9076843046387409543207),(1392,188030649032774),(1393,1153060609606975713),(1394,1126004372998078623),(1395,990894733097427092),(1396,1153060609606951141),(1397,1139548159779283125),(1398,124806919266468),(1399,1022418282630906004),(1400,1153027619828269119),(1401,7674638256169192398983),(1402,1031425481885761669),(1403,1612349146651205670),(1404,8855121781692070961176),(1405,8781650092015765151889),(1406,9261364533069014925476),(1407,125355601207437),(1408,1612350795918647337),(1409,123314603042287727034376258),(1410,5192923326923987777401299768959121),(1411,77380144830940816776732848),(1412,1117015317564457119),(1413,4169401032364349661201),(1414,16644743254),(1415,1711436585126035547),(1416,436899197338763296),(1417,981897982156210240),(1418,20804255763),(1419,170427658084359),(1420,936845490254913669),(1421,7637744768020833730696),(1422,70730204146703035830247557),(1423,6494033124651959435400),(1424,53199119357156548477517959),(1425,12987016787981436035104),(1426,14314961665113761153068),(1427,1153027619291398207),(1428,208915598762076),(1429,1711436584052072507),(1430,16644759636),(1431,986376289995882636),(1432,1711436585461653596),(1433,1022438075987951764),(1434,1333156202162733064),(1435,11252991316006586122306),(1436,20804149295),(1437,114859759342597481028755488),(1439,10330559509787811454981),(1440,74357498236005667501834374),(1441,626470506293155368230098034833),(1442,307042983687456031321362907180),(1443,3129451),(1444,13134536697925876686916),(1446,8892375587506359509128),(1447,1080994217999302833),(1448,14905446628855839596585),(1449,66498779337637093843304582),(1450,27716673618),(1451,1098977826827436053),(1452,10920657160112907026437),(1453,193520556679200),(1454,169876694179860),(1455,14508622630536774728974344),(1456,8043649713130834190482),(1457,9003002017000365523125),(1458,170428396429362),(1459,210014103388219),(1461,981902380337037398),(1462,7674714826158011170952),(1463,9150521906050125414545),(1464,3579082728200118468628),(1465,495452590638088233),(1466,28992028734),(1467,2398355985746635202580),(1469,436899747228958752),(1470,139104865722574),(1471,626471413061316077540284399778),(1472,9445818439365110784145),(1473,32039854985043497655459884),(1474,1612420065151197222),(1475,111225344864161877822070821),(1476,25637544058),(1477,70622499260159227230391533803200593961),(1478,549499634189041696),(1479,4612194981816639914016),(1480,22952239191),(1481,75263528040477499320705049),(1482,34156139337732940059901969),(1483,73752887527033892676722829),(1484,604184865318294815096062640276),(1485,1116976830227726468),(1486,9003002020299101733012),(1487,73753367372096930460377261),(1488,9445854496202495418552),(1489,9003074085041173471396),(1490,1121526065091354820),(1491,1121523316177797229),(1492,1121527164602982497),(1493,12544200348022960726041),(1494,9445854496202428293304),(1495,77379886400859758264598673),(1496,579414276066954893216732930193),(1497,197370525368382),(1498,1603340847884836900),(1499,563003285842878496),(1500,9445818439364506886304),(1501,9224493560170953719986),(1502,169328817643540),(1503,20804280370),(1504,1400676115538296870),(1505,1261061226339966996),(1506,2809921),(1507,1031427131354554537),(1508,9482747966750479745108),(1509,1121523316177100897),(1510,5192923331760687188994212902412309),(1511,9335178538107838931125),(1512,9076870068535266394319),(1513,1071984270166999255),(1514,563009333559468064),(1515,9445872510600803426485),(1516,887308094182588581),(1517,262463237744553761983627837444),(1518,1121495824964198548),(1519,36875853429412795251048468),(1520,1139547611097506012),(1521,1400686560898859058),(1522,563010433071153184),(1523,1878068121400131637),(1524,609139043437913678975786860679),(1525,76473561187228334476247204),(1526,563010433071095840),(1527,1139543212715376833),(1528,1121502422235496596),(1529,1585329197751148561),(1530,579414275845548921738874839193),(1531,136348636086288),(1532,9003056070092773687460),(1533,990904628702036113),(1534,20804280373),(1535,8412679160296561352741),(1536,981897982155882520),(1537,1153060609606975581),(1538,27716673598),(1539,14020088513049064284205),(1540,1116972981131706408),(1541,1468229559052197894),(1542,210029672849473),(1543,28790415445),(1544,20871569493),(1545,1914090321685004326),(1546,40546159957512829663820024801894563925),(1547,210015110439015),(1548,1031430430090764457),(1549,1031445275242807444),(1550,1080994217999302797),(1551,131957302001805),(1552,6789163015433339715732),(1553,1153060609606975701),(1554,9261364524271848161428),(1555,1400648624526098452),(1556,1121526065091354693),(1557,123314344747336099095494722),(1558,1153060609002873057),(1559,8892402627796626940069),(1560,1008926177124515936),(1561,25703407701),(1562,68726859423829),(1563,262470492037476332790507159556),(1564,1139532215585275928),(1565,1860157077789138982),(1566,1950285695185379366),(1567,67077121941551),(1568,11363649242107862130708),(1569,93094113860532469279948820),(1570,6235684124330732601368),(1571,8560118009301034123397),(1572,1126024714164592794),(1573,124807321968794),(1574,9187577556774176964772),(1575,1319612968828518444),(1576,19932045350),(1577,9445854497301939626165),(1578,1121527164602957921),(1582,1711436585126027349),(1583,135802035544228),(1585,238045945298952),(1586,1396172513494868009),(1588,20771479616327491572077834781940203566),(1589,1720443784716410942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693847,get4 s2693847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c5da81d70a01 0x1d745c541d7921a 0x1e6c3d087a30ec6 0x14e44234391899e) (w 0xba429688d6876b 0xc8432842e981ae 0xed61da80d68a87 0xed42bc832116e5)) (q (w 0x237410a82e910f2 0x35c29688d70a42 0x49e09381b081af 0x85649a89370f81) (w 0x295a174c3211326 0x63c15743b5944a 0x31ac4ca83308a8b 0x152606486fc8a8f))) (q (q (w 0xb2a2f8c297055d 0x33c1b142cb8536 0x6441b084e48c07 0x1d9e30c89908e93) (w 0x16923e0c605105d 0x6ec54847eb8afe 0xc945b34807954e 0x16762ce89bd105f)) (q (w 0x12fc26084831605 0x185c184862c908f 0x2a9a430c9bd0c2f 0x18611080610d16) (w 0x1242199c1530665 0x1a2e1e186cb0e7a 0x23a234ac6950d6d 0x1a540e240d781ae)))) (q (q (q (w 0xc8c18e86d08d2b 0x1b2e2098676863b 0x1cf632f84a30c85 0x295c2dfc5bf0a01) (w 0x1bbc18a48798af2 0x1c41dc48958d26 0x22be1fd805e80e3 0xc5437783270d25)) (q (w 0x1bbe2fa84f0862b 0x293a45fc0d51521 0x16408448cd852a 0x19ec1bb844291af) (w 0x239618e865091bb 0x23a61af8b490859 0x79a476c103075d 0xfc0f1496380ba))) (q (q (w 0x27be308864a9323 0x196c6164a098c8a 0xd361a6855c941b 0x28960af816f1001) (w 0x1572518c3210c99 0x4740a2455d8786 0xc2c0ca82b495a3 0xb5c071889a967b)) (q (w 0x2d2632f834a9137 0x226a17bc2f70f15 0x745ac489b82d6 0x2d6612c8aa69697) (w 0x11ba384c70906c9 0x62427c446f864a 0x14a27cc18f052a 0xbc43274053811a))))) (q (q (q (q (w 0x96c5534b698c36 0x12145574b7384c6 0x9845ac4b79891a 0x157c29484f296b3) (w 0x8d402f81e29717 0x40c5488aa716b2 0x8d618485f080bf 0x40c525805f03bd)) (q (w 0x10c42ae843280bf 0x17c62e1862a8abb 0xaf2525cae910c5 0xf44c84b5985ae) (w 0xbc4af403d8886 0x26460818a3a92bf 0x14542774c2d804e 0x31662b681ae98af))) (q (q (w 0x85a62bc4d318ad 0x35c4a5421781ae 0x16c606b85b09297 0x28b2541c0d71505) (w 0x35c56b4a2d81ae 0xbfe06b82fe95af 0x222a006c0d70019 0x35c582488b81ae)) (q (w 0x273e06b89ce960b 0x4a543c0d7150d 0x35c00b401381ae 0x2d0e06b8b42802f) (w 0x2c7226fc0d709bd 0x35c38f4b1d81ae 0x225e06b88968e3f 0x2ec21c2c0d70709)))) (q (q (q (w 0x35c17e4bb181ae 0x2ebe06b8bae85fb 0x2dfa4d0c0d71341 0x35c5fa4b7f81ae) (w 0x1c6e06b871a97eb 0xbda06bc0d71541 0x88c0cd42f78536 0x316e1128b829543)) (q (w 0x2b5a489c5fd1225 0x1a4c5924c618cca 0x319e499888a964b 0x3400b80130ea9) (w 0x28ce0af8a3298db 0x2ee2637c5770b75 0x158c2794c7182de 0xd0a639c52b033e))) (q (q (w 0x7fa63ac94b1342 0x31de1708bf5033e 0x273c60c8621093d 0x2ee413987911342) (w 0x267a24fc5f91692 0x170c15747918b9a 0x2d262988b98933f 0x21625ccc51b17f1)) (q (w 0x18ba5fcc7e301a6 0x5fc1614c79933e 0x2042b84c7b8306 0x31f609d864500fe) (w 0x31fe2fe81a31731 0x1b6202bc0570215 0x47410b46d982d6 0x4ec09a807f1903)))))) (q (q (q (q (q (w 0x178c0d18c7c9907 0x31f62fc82c1057a 0x2b92642c3fb0975 0x126c5894c878baa) (w 0x322e48a88f49913 0xe7a5a4c1a31691 0x39c3ab43c98792 0x18543894c8d81b6)) (q (w 0x323e035839e8e27 0x712648c57d0b49 0x178c4d44c938476 0xb0463e819d0112) (w 0x240c2fc82bd0276 0x52402381469353 0x31d608e8c7498fb 0x31f663a894b18f9))) (q (q (w 0x9fc64acc750269 0xa240444c978686 0x3254099834307a2 0x127a64acc751296) (w 0x2b744e5449f8cbe 0x152c4d94c998bf2 0x199463849b388fe 0x14c44d081fe98e3)) (q (w 0x45260cc1a31832 0x1cfa033c06701e6 0xaf416081a10542 0x327631082169937) (w 0xd2c64fc27f1295 0x1aec0e2481b9036 0x32c068867a838b 0x25cc26788e88d77)))) (q (q (q (w 0x88c1574ca1921a 0x328e1458a7e8447 0xd22652c2210331 0x274c2864ca7912e) (w 0x32ae1128b249953 0x18bc31582f1047a 0x184c24489051306 0x2b643d88878995b)) (q (w 0x2b8a657c72f149a 0x6c33c4cb18cae 0x32d62918ba09967 0x295c3258bcb10b9) (w 0x32e60cf8a84996f 0x3ce07880f3113d 0x24843d889931959 0x32b6483872b149a))) (q (q (w 0x272648189c91929 0x252c63e84c7068d 0x32ee24a8798898f 0x2bda263c15f098d) (w 0x23842bc8c6b14ce 0xd0c4fd81b50632 0x3024263827f12d6 0x32b44688c7111de)) (q (w 0x240c4e480db113e 0x202c41881d502be 0x110a263c2e910fa 0x4b4160496b92e2) (w 0x4b615080db0236 0x9dc4b8c1c703f9 0x1f34144834294cf 0x12bc3cc4c7187f6))))) (q (q (q (q (w 0x32fe5e28906997b 0x20c4468816f093d 0x1ec452c449f90fa 0x241c5bd8a4d097a) (w 0xd145dc8319029a 0x12f6209828b0cba 0x26a6071816b1351 0x160416981c51855)) (q (w 0x19444f989d10afe 0xb4e0a887cc838b 0x31c41a184c10512 0x227c01c81c50632) (w 0x7540af89c901b6 0x1fbc40589031062 0x1bb43a287b11352 0x241c3998915149a))) (q (q (w 0x12f625e88ef08fe 0x202a4d4c0b10f99 0x2dec063814d1392 0x12f4418841312de) (w 0x23cc24fc49f10fa 0x12f608184c7197e 0xafc1498c11177d 0x12f446c81a30bfa)) (q (w 0x7546048c18898f 0xaf406d89031062 0x18c59049f38346 0x12f44f988d894b3) (w 0x2afa25ec4c710fa 0x15b410b44c78af2 0x2a16542821693e7 0x2a12442c5251109)))) (q (q (q (w 0x7fc11f8bc715da 0x24fc4c94a8583f6 0x2afe13a81fc9327 0x2a12590c4650979) (w 0x31aa4f5c1a313d6 0x24f43c58af70592 0x914287478b8ec6 0x2efe6318732950b)) (q (w 0x2d9a5e3c21b0b41 0x28ae30d829b1456 0x1fc25b3c45f0979 0x2d9c59087e3195a) (w 0x2216035888498c7 0x24ac1d483711215 0xe1c2878245159e 0x31c603581cb13f6))) (q (q (w 0x31c43ab8c8d1381 0x10a4300859b1206 0x323a4e0c5390be6 0x3004646838107fe) (w 0x1d9430e879106e2 0x240c29c86550b36 0x1fb461989d08ecb 0x1f9c21483210eca)) (q (w 0x53444147659382 0xb6c5dc847f0632 0x1e445148641018e 0x1f6432c85a30bae) (w 0x14e42f981d50eca 0x12f459087e318c6 0x67410b42db96ce 0x1d9616082bd053e))))))) (q (q (q (q (q (q (w 0x27ec1c385af0a1d 0x198465145af8396 0x95439648839002 0x2804464894b0686) (w 0x36c3bc806b18e2 0x153451289c91206 0x21c44008883119e 0x10a446988c71046)) (q (w 0x25c2441ccbf0a72 0xa84139874300d6 0x31ec16089030eca 0x2e144714971818e) (w 0x1fec65a8a83036a 0x236c29c86610516 0x25a40c381fa9383 0x13fc43c8375036a))) (q (q (w 0xc9c19284cf0af2 0x23c463881c511c6 0xe40358a011382 0x12044818a530e86) (w 0x236c43f897112de 0x243456c87b1195a 0x1cac3978a4d0dda 0x32fc44189070e66)) (q (w 0x17cc08181d50852 0x7165b384bd0a72 0x1a1a441c28114b1 0x2b52343c3f106ea) (w 0x166c63849718912 0x16324e0c5390c02 0x31c4d949c982a6 0x133c31f8bcf030e)))) (q (q (q (w 0x23242eb8c5f0f22 0x251c4388cb50c1e 0xe9a4d9c5f3118e 0x2a8c6508a6306ea) (w 0x270435d88750af2 0x21cc64d872b0072 0x166c32c887b120e 0xaf43c881a113ce)) (q (w 0x31c60787b10ed6 0x17cc08184130852 0x175c30749c18a72 0x29662f98659179e) (w 0x240c5298c710e7d 0x11fc52c81e110ea 0x2a0e29c85f30852 0x152c4de8bc712d1))) (q (q (w 0x282430d81c106ea 0x15e452b88791546 0x784439887b099e 0x121c2408a8314b2) (w 0x1e0c3d8896f08fe 0x1cbc526890d15b2 0x40c4e089070e56 0x32fc4d985390be6)) (q (w 0x104c5b382db038a 0x16c20e2c4bd0a72 0x2d2457782db872e 0x14e44f385f30346) (w 0x15f40e085008b63 0x27062a98c689367 0x17cc16185dd0b61 0x1dc3e742c38346))))) (q (q (q (q (w 0x1d406d87568b63 0x1f4c3ec8c1900d6 0x36c3bc4a098586 0x21c460c806b00ea) (w 0x1ac3a14a839046 0x21fc60c890314a6 0x16c25a4c489106a 0x21fc5bd8c1902a2)) (q (w 0x2d242098cad106a 0xb0c65f8a091506 0x12f459085f308be 0x323440c42c3838a) (w 0x36c40c45b18eae 0x294c39f48198ef2 0x28262f9847f14b2 0x2dec0a88a530031))) (q (q (w 0x16c440c8cbf1412 0x1ac03a807708be 0x14e40e282c313d6 0x2c8425e85f30826) (w 0x12542508016838b 0x12f64ef842c8587 0x7142d8c45f10c9 0x206465688589033)) (q (w 0x1f5a4efc1c510ce 0x1ef2504c1c51346 0x54c0a8884f0e3e 0x175c6018b7b0fee) (w 0x204420986550b36 0x213a2cdc8650bda 0x1aec4b74a59997e 0xdd41bb8c03074e)))) (q (q (q (w 0x175c6508aa314c6 0x32d4307885d1056 0x166c4318a590cb2 0x1cbc5268ad90f62) (w 0x216c29c89070e56 0x277c2f681030826 0x282440c885910ca 0x165c525459b838a)) (q (w 0x1aec581485b8cb2 0x70c60184bb12de 0x218c415887914c6 0x1ec442e85d710b6) (w 0x32d43078ad90e8a 0x19643978915149a 0x166c2978a59120e 0x17b440c88591412))) (q (q (w 0x714432810313be 0x10cc00f8408838b 0x166e65f887c8813 0x20660e282dd05aa) (w 0x21f242dc50f11c1 0x2b0c08549df85d2 0x16c62d888589413 0x206443282e314b1)) (q (w 0x128465d41c5838a 0x15841b384f29033 0xd1c2b6894a9497 0x1cac4834a838c7e) (w 0x2c8625b895a9587 0x13fa5a4c5770a1d 0x304449c44ff86ea 0x2b3a5c2c32116cf)))))) (q (q (q (q (q (w 0x24544834bb986fe 0x318e4888bcf8dae 0x241a634c69b0211 0x264c5074c719492) (w 0x2ecc57b4993861a 0x2ece069858c95ef 0xb3a646c153038a 0x2e0c3264c8f836a)) (q (w 0x325c09e81349937 0x31f613f8c7c827b 0x2f407d800701dd 0x9fc63a8136992f) (w 0x1dbe3b7813c9943 0x34c4058961192e 0x10a4418887d0fde 0x32fc0e282a7087a))) (q (q (w 0x12144de4ca392b6 0x2aa427f8cad891a 0x184c209854d099e 0x117c6514cbb8af2) (w 0x184c61f8cba9947 0x23841e6890a9977 0x1c035804f1976 0x4d405f84c901f6)) (q (w 0x1534554847f0276 0x325c44e841309ae 0x184c214843d054e 0xa456540bf838a) (w 0x1ac402a81990212 0x6d40c3869303f2 0x24e416789ad064e 0x23646088bcf0a62)))) (q (q (q (w 0x318c1848311017e 0xd0419f88ef052a 0x34c209887d0cca 0x18340e281d51302) (w 0x2fe4ad8cbf1946 0x200464b8a250edd 0x208c4388bf905c6 0x10f421480bf11a2)) (q (w 0x256c65f81c5054e 0x26b426e8432817f 0x2b0c4ea89730e6a 0x184c14a80d30826) (w 0x6640148408879b 0x26b419386930d62 0xf346088bcf1272 0x66663183090622))) (q (q (w 0x104c3f783cd81a6 0x1f62204c1c503aa 0x104c2048663079a 0xf3665f81c503aa) (w 0x51c0a283e90139 0x9cc144806b18ea 0x61c1a181fb04fe 0xb3c4d68319036a)) (q (w 0x14e46088bcf1272 0xb8c4008a25052a 0x234441188710fc6 0x7144ad80bf079a) (w 0x2524479409d997e 0x241204eccbf013a 0x34c3d889811516 0x25bc145814d149a))))) (q (q (q (q (w 0x104c3338b7b120e 0x122443e84b703aa 0x27465f81c511e6 0xf3623287d8817f) (w 0xf34204c0d312dd 0x21fc24480bf038a 0x2aa2264c09d197e 0x104c30989830b32)) (q (w 0x24f43a384bb0912 0x1376218871d12e6 0x1b42358c4650fd9 0xfec31a81570d5e) (w 0x223c19383250e56 0x18d641e890716f6 0x1376244841309b9 0x18d2357c35d174d))) (q (q (w 0x1ac414a84890826 0x27465f8635838a 0x1ac605f84c90cc2 0x1ac43f88465017d) (w 0x1dbe23287f08d63 0x34c485c48912dd 0x5441fd84c292b7 0x14e414487729597)) (q (w 0x54437687cf059e 0xa54483858d0e66 0xb8c35880d312b6 0x2fc04e81c50992) (w 0x2fe4ac87ee813b 0x21f405f84891325 0x318a264c1c511e6 0x132447981c5061a)))) (q (q (q (w 0x29fc40544c990fa 0x1ac619681d51302 0x25d425d47738516 0xfec44749598862) (w 0x2fc35882890f9a 0x23cc04e877311de 0x10142de40bf8992 0x75420981988993)) (q (w 0x2fc47981c501a6 0x1f8a0ccc45f017f 0x17bc30746b188ca 0xf3405f47738a5e) (w 0x1224204888f997e 0x6640e28cbf10e2 0x1dbe3b780be92eb 0x234c43f8c8d111d))) (q (q (w 0x2722447c19912ea 0x15e461a497581a6 0x5fc0c081f69327 0x2e9e23287e49393) (w 0x119461aca7f0fa1 0x223c04e828b05c6 0xcb431a4c8d817e 0x257464680bf111e)) (q (w 0xc6451283468c6b 0xb8c04e8c111272 0x256c0e280bf111e 0x1dbc31ac1c50c6a) (w 0x1f3c38f880c8edf 0x34c41a858d02a2 0x7143b7819911a6 0x2fc44782e3013a)))))))) (q (q (q (q (q (q (q (w 0x30da05fc635013b 0x2d220ccc37706ea 0xa245b7463586e6 0x12ec1f783fb0f9a) (w 0x3c4070813d08fe 0x202c0b5883101e6 0x241c48a8745027b 0x1b440ca89688edf)) (q (w 0x2b64367861b1366 0x121c240890d0e6a 0x25bc27f872b0e5e 0x133c14a8413120e) (w 0x227c28988e10af2 0x714153807101b2 0x31c3b784d7113a 0x23bc3b7816b1842))) (q (q (w 0x234465f887d0cba 0x23ba06cc0bf1642 0x1d142cd865d027a 0x2c844688907122a) (w 0x15740148432827b 0x13fe4ea89730566 0x5ac61080711735 0x126c0448ca08a27)) (q (w 0x26741f484b5075a 0xa2419e8c7d18ea 0x5ac0388c7704fe 0x20c421e85131016) (w 0x14c4590813d0b36 0x1e405f80d911b2 0x554136833480e3 0xc2438a3a81b3)))) (q (q (q (w 0x25cc27f84330862 0x1c603887ee827b 0x26021d6c0950161 0x1c60ea8071197e) (w 0x36227fc7b9120d 0x144e1fd815512f6 0x23922cdcb850389 0x1a2c248857f0e2a)) (q (w 0x15fc18589ae8923 0x10cc1e1868b0922 0x1cac52689730f62 0x104c483896f179e) (w 0x23bc0e2862701a6 0x234432f887d0cb6 0x124644e8071017e 0x21f42488c330ecd))) (q (q (w 0x124605f88d10cbe 0x26b45b482210629 0x1a143d88c63126a 0xc564838733149a) (w 0x1c4248862712ea 0x2b4a038c0bf038a 0x2ff2248c1c306ee 0x206c405468b8dda)) (q (w 0x21f44c0883102d6 0x1fbc03881d50b36 0x166e13989ce80e3 0x2dc2353ca910d4d) (w 0x1a14488471588fe 0x241c27f832f0e66 0xcbe14a80d30b1a 0x22523b3c1c500e2))))) (q (q (q (q (w 0x1ee6178876f8442 0x1c405f86270629 0x7fa038c767038a 0xcbc358431580ee) (w 0x71432b86271292 0xf32197c0bf00e2 0x241c39986ed17fa 0x71405f80710cb2)) (q (w 0x8401d8060817f 0x42448889ad0866 0x1a8c3428973059e 0x1cac19283270dda) (w 0x241c41e81510e66 0x2fc06982950b1a 0x7140ea8413065e 0x2fe33d835280c3))) (q (q (w 0x3222197c4650fcd 0x252c1a346b18956 0x32e43e987d102be 0x1ac62247678bb2) (w 0x4bc4ff80c5073e 0x16ec07c824f0252 0xffc53f83450696 0x9fc61a40c58516)) (q (w 0x12f41ae80c50ae2 0x11fc61c84ab0a96 0x2e9c26786410c7e 0x175c2ed85dd0ece) (w 0x11943ec85390c1e 0x32d4209843d065e 0x17b403081d51302 0x61c29c81fa818b)))) (q (q (q (w 0x4244d681b500aa 0x1bb43518685059e 0x34c20984410e66 0x327c1a340f9852a) (w 0x27ba094c15f14fe 0x26b411086410f0a 0x293434287b11222 0x11fc24084870e66)) (q (w 0x13fc4b78441064a 0x12f614a80d30826 0x1d9e0698c0312dd 0x1e163d88b8903d9) (w 0x29342ef86110a46 0x12f4220876710ea 0x104c08180f905c6 0x4a440040f98bda))) (q (q (w 0x206e030845f1046 0x206c447c45f10e1 0x71403080c501f2 0x31407c888e9037) (w 0x71440d82e300c2 0x3e623287d4818b 0xd8440dc76303e5 0x286c15982df0dae)) (q (w 0x225614a818f099e 0x293a27cc18d09f1 0x104c07c88e5837a 0x273a07cc0c5052a) (w 0x25261a382418482 0x1c7437682f709f1 0xacc0c680bf0e4e 0xa5439386850562)))))) (q (q (q (q (q (w 0x1f9c2908ba0817f 0x3e62f680f908ca 0x61c1ae85df09e9 0xacc21986410fca) (w 0x1cac34289731886 0x25bc483847f0e66 0x17b429082950826 0xbde07c82e50fce)) (q (w 0x137c23d837f1801 0x7bc09a864113b2 0x252c0a3447b8fa6 0x25d661c89ce92d3) (w 0x133461c837f0a21 0x11ee26b84e308f6 0x29a4122837f12e9 0x89423d87e51752))) (q (q (w 0x13e45538349055e 0x1a144868a9102be 0x6d40dd87d10dda 0xc9419387330e56) (w 0x13fc4838a4f0632 0xbdc06380d5019a 0x17b4209852112ba 0x1f4c4c082950206)) (q (w 0x3e417287e70c02 0x6d41b98ad285ef 0x4ca23dc50d0a16 0xa544724975805e) (w 0x3e44c082f70826 0x1b1c40d40f9879a 0x63c27187610eb2 0x287a17bc295099e)))) (q (q (q (w 0x168c31f852d0a66 0xaf45f887910bc6 0x17b43eb82d91932 0x206e07c80c708ca) (w 0x222c539814d0e29 0x104c307895d0a5a 0x1c5616c87d30bda 0x1ed457c814d1729)) (q (w 0x1fb43e8871f1506 0x2ba423f854b12ba 0x175c38589cb0c7e 0x1f543eb82d90e2a) (w 0x206c23285ed0fa6 0x3e61e680f9018a 0x3e607c86590799 0x1fda38ac151153d))) (q (q (w 0x1a8c38a87bd1686 0x148440889070e66 0x184452687848fa3 0x17b43b389070bbe) (w 0x196407c87d10f0b 0x1e1441b47d18a42 0x196429087d11037 0x218a3e8c0c501f2)) (q (w 0x196407c87d10f0a 0x27bc32047d18a42 0x25bc526847f0f62 0x19643c2497b920e) (w 0x1b8c4e7478581f2 0x2a1c13c82850c42 0x267640889818692 0xe3c4e98acf14a1))))) (q (q (q (q (w 0x6d4534837f071a 0x2ea465b85c3149e 0x1ec438a87bd133a 0x1ccc52683190d46) (w 0x1e14483883d0fee 0x206c20987d10b2e 0x196429085a30bda 0x1ef23c2c0c501f2)) (q (w 0x1ccc0b686a30e2a 0x1e140a68bb3120e 0x31429085a31036 0xd223c2c65901f2) (w 0xc643e48827150e 0x5340a884bd0c42 0x16340818767107a 0x5444c344bd81a6))) (q (q (w 0x1f4620785bc8ecf 0x54454688fb0ecd 0x261e4a583489037 0x3e432c87850979) (w 0x14cc2d1499d8bda 0xa3c2078c6e935f 0x1c5429987bd0a02 0x80c52786990b8e)) (q (w 0x2b6441b89b3837a 0x26bc42e89070e5e 0x304c39749af8826 0x6f452789070b8e) (w 0x20ae209885d1056 0x29cc0a6847f16f5 0xb642d1852d18ce 0x19644d784131056)))) (q (q (q (w 0x53454649ef8bda 0x1c7c3a283470f76 0x20f43fa89150632 0x203c42482d9120e) (w 0x19644d789ef106e 0x298c0cc8aa28f77 0x303c06587b10ed6 0x1e144ce87ba8333)) (q (w 0x4223c2c0f9018a 0x1ccc4d686a303b2 0x7664838bcf149e 0x1eee0698413052a) (w 0x210a4cecbbf120d 0x27be3dd89af88be 0x168c2968a251115 0x196442c882305b2))) (q (q (w 0x3143c289ef08be 0x180425e478581f2 0x17b407c86590f0a 0x20ac3b489b2897b) (w 0x1c0a3b4c41310ba 0x1da44e58bf108fe 0x18042ee85d70cb2 0x1c0e25e878501f2)) (q (w 0x16340a68a830fe9 0xb645f8870b018e 0x12f43818837101e 0x196407c80c50bda) (w 0x12f63c285dd0bae 0x3144d787bb01f1 0xb643854703897a 0x17b4658470b8cb2))))))) (q (q (q (q (q (q (w 0x175c38588590ed3 0x1742dc81068e17 0x1c7c54187c7029a 0xafc06381871002) (w 0x21640de82d917e2 0x19642f688231192 0x17742eb870b0ed2 0x1e1407c80c50c02)) (q (w 0x210a2dcc703097a 0x1c0c2dc883715d6 0x3143c285d7097a 0x1a143af8792897b) (w 0x20e22dcc7270e46 0x31407c84bd0f76 0x24342a587928e07 0x1ccc39586430d0a))) (q (q (w 0x104c4b7844108fe 0x1c8e2dc84308e17 0x4623b4c57703d9 0x27b43c941198d06) (w 0xa8408d8a5e8d07 0xe7c03780650e7e 0xd741f7852106fe 0x10b425d87f9029a)) (q (w 0x104c23f86b116f6 0x1cac4b980c70bda 0x135c48389150e8a 0x8b451981268f0b) (w 0x2adc32181ef0c42 0x662093c61d1396 0x10b443a835f0af2 0x49c0ccc47f0f0a)))) (q (q (q (w 0x21ec434841309ae 0x25cc06880c703c2 0x49e3df89070e56 0x6d435883e50a21) (w 0x170c3088a4f179a 0x134c5d485770c96 0x21e2358c4130a2e 0x21cc3588875037a)) (q (w 0x1ccc3518715024e 0x303c48387b10ed6 0x21ec062883901f2 0x12f4381884f03c2) (w 0x49c25e888e824f 0x177c62a8874824f 0x25ec4e585770af2 0x21ec2f6896f08fe))) (q (q (w 0x21d2358c88f03c2 0x1ec452b864b1796 0x1ac23c2c907149a 0x12f4381884f024e) (w 0x1641f883fc824f 0x2dec2608b230d52 0x1a8c06884130216 0x241c48a87450e66)) (q (w 0x21cc0cc846c87fb 0x21ec43485ed0826 0x25cc06880c703c2 0x10b20ccc9070e56) (w 0x1ac623f86391852 0x47c10b858f1625 0x4d4040807f023a 0x20545d486b10276))))) (q (q (q (q (w 0x239443a458f928e 0x6643c2858f0b86 0x25cc0a687f90826 0x5443df89070e56) (w 0x78443d80c707fa 0x251c313883910d2 0x191460e81368333 0x101c589861f023e)) (q (w 0x2e0c4f8458f8802 0x16942a8857f0b02 0x163c05882550b4e 0x39c06d873f011a) (w 0x21a42f6887308da 0x1c122c7c1e110f6 0x170c30d80bb0232 0x135c3c2855d06ca))) (q (q (w 0x121c24084b90b1e 0x104c4b7843308fe 0x206c3df87f910d2 0x15439981e110f6) (w 0x25cc0a6805900b6 0x1d1439787830e56 0x241c52687b1122a 0x6642c68839133a)) (q (w 0x49c4a380f9018a 0x2ee25e8703109e 0x241c43d85c31445 0x1c0c52c81e1149e) (w 0x180443a81bd0826 0x12f405d80c51072 0x29343d88b468177 0x143a05dc0bb120e)))) (q (q (q (w 0xdc41cf40c58b12 0x46627c82b281f3 0x213a093cab90211 0x16242dd419983c2) (w 0x1e641bc889703c3 0xd96418861f0c42 0x225c285811d1891 0x1e641a4837f0b12)) (q (w 0x19042b3849b1296 0x276440583650c7e 0xdc63f7883102d6 0x1e641bc85890b65) (w 0x225a25cc49b0c76 0x13e61a484bd95ca 0x12e45f785671296 0x20c40b589d91016))) (q (q (w 0x1fbc1b885d50b9e 0x12e64a5880a86e3 0xdc605d851f06e1 0x6d41a48bb90a21) (w 0x11ec27f8a4f0632 0x1d1464244ff8826 0x15bc355891502ae 0x104c1d7867113c6)) (q (w 0x276c20e43af8206 0x6ec1d7455d81aa 0x1c2c52783af819a 0x1e641eb847f0aba) (w 0x104c14a849b0956 0x1fbc16b88650176 0x44c0f7456f8176 0x1fbc26b816b0ade)))))) (q (q (q (q (q (w 0xdc44ae80bb11de 0x2ec038884b11c2 0x293c1d7896e8227 0xf5c1b8c2950826) (w 0x126c255855d0f32 0x2ec209829508fe 0x169c45781e6875f 0x2a443688b730aa2)) (q (w 0xacc06a80cd0cf2 0x6ec36386850f06 0xc9419387330e5e 0x104c41e8441149e) (w 0x15760c782950206 0x5e40818c2b06e1 0x85a2b7c10301aa 0xeac0ad858f8132))) (q (q (w 0x1e6425a8087010a 0x4ec08e811b023e 0x2342042c831026a 0x2ec038884b0aba) (w 0x197432f88ef0abb 0xb5c43281130b67 0x18fa089c0bb0fde 0x157c277836706ca)) (q (w 0x186e28c84d30bea 0xf5c2b780bf0861 0x11fc24d84ab0f32 0x1c442581030826) (w 0xa5427f40bf8176 0x58c28c84d310ca 0x44c46c861b1016 0x2ec3f788e105ae)))) (q (q (q (w 0xbc31c813a89ff 0xdb431dc4f509de 0x43e2fa80f3021e 0x14444e9825108ed) (w 0x10f4527847b036a 0x15bc1eb808488f7 0x212c3f7843d018e 0x21640584b700e2)) (q (w 0x1fbc209810f08f5 0x202c25b84d3052a 0x2ec47088d90a32 0x13fc32e833b0682) (w 0x2ec3f782d710ca 0x4440ad447b8226 0x1e641a48243095e 0x187c310894b042e))) (q (q (w 0x1cf4320856b0ada 0x197c2fa88310946 0x2344405811182e6 0x1fbc08988d908f6) (w 0x12f42dd41138176 0x159c1bc85891296 0x20c41d788ef0a3e 0x126c3cc880b11c2)) (q (w 0x18fc32080bb0956 0x44c2ee85d70b9a 0x212c3f782d710ca 0x23420adc0bb00e2) (w 0x175c2e6815b15c6 0x2fa0adc0bb0226 0x212c1b880030002 0xf5c23f80bb00e2))))) (q (q (q (q (w 0x15ac000c49b0f32 0x2ba431f864111de 0x219408985d70b9a 0x56c46c87ef05ae) (w 0x44446840038176 0x202c0ad88d90006 0x2001c0bb0fde 0x293a000c0bb0956)) (q (w 0x15fc5c340bf8376 0x1a143c1813d0566 0x1ccc395872f0902 0x2fc4838a4f12de) (w 0x214088c413052a 0x43c00086450a96 0x202c47087ef0a32 0xa5405f810311b2))) (q (q (w 0x104c05d80711096 0xcec47788d10aba 0x58c001865d0cbe 0x17342eb85d91016) (w 0x1fbc16b88650226 0xebc32140038176 0x2b5c4a588ef0452 0xd1c50288311016)) (q (w 0x212c05d87ef02d6 0x21600180bb00e2 0x222c087c1631015 0x1fbc038808510ca) (w 0x135c00180bb1062 0x2524502408592ba 0x20c43f780010db2 0x186c47785f50006)))) (q (q (q (w 0x2ec470808511b2 0x2160b582c68003 0x20c43f7800110ca 0x212000c0bb0006) (w 0x44ae40859062 0x44e05d85b30003 0x1e0c2bf83f10b49 0x241c4b7872f0ade)) (q (w 0x212c2098295017e 0x2c0c3f5413d80e2 0x2fc08181790ade 0x29120adc413052a) (w 0x56c08884330a96 0x1cac39789730f06 0x12040818413120e 0x58c1a18255027a))) (q (q (w 0x1c442587ef1016 0x238446c851909a6 0x4f618c883c8223 0x44c46c85f50222) (w 0x234432e88ef0006 0x44605d80010cbe 0x18ea039c0730771 0x3862fa836d01c2)) (q (w 0x2092089c47f1135 0x90e362815b87f6 0x227c07980690229 0x38c529890100d3) (w 0x5c4405883117ea 0x44c121815b0f9a 0x234403884d70426 0xe1c0e685108227))))))))) (q (q (q (q (q (q (q (q (w 0x177414f889f042e 0x244c0b58a5301c2 0x2364269851902f6 0x4444df88650226) (w 0xc47088310fde 0x432f865d11de 0x316427a40018176 0x13d2001c5f509de)) (q (w 0x1442070c36d035a 0x182c38d4111809a 0x13bc30f889706ce 0x17d45f5411389e2) (w 0x25c2ef8112822b 0x44e2af85f515d2 0x56e1b681a51731 0x11fc31c8973148d))) (q (q (w 0x1d1c25d41718e56 0x2ec47380008487 0x2b643a481f28003 0x1b94374890d0d86) (w 0xb1e14a818f099e 0x319418c810f068d 0x1ecc43c42c7858e 0x1c4472884a8677)) (q (w 0xb5c432829511ce 0x289a1b8c4130fde 0xd1c54183190c22 0x20c43f7880b02c6) (w 0xb1c46c85f5052a 0x1c442587ef037a 0x1fba163c37111ce 0xb1c4328371010a)))) (q (q (q (w 0x21e2042c0bb0002 0x1102163c763127a 0x212c20981bd195e 0x197447788e700e2) (w 0x405d808506e3 0x216038884a8003 0x14421d7c15f1015 0xa9c17543b99952)) (q (w 0x404240c1d508f7 0x2d9a25ec0bb0002 0xebc1a384ff8632 0x12f605d84bd0abb) (w 0x2ec2b7c8e700e1 0x12f605d84bd1096 0x27641b28aeb08cd 0x5441fe43658a3e))) (q (q (w 0x260425187cd11a2 0x2274473862703de 0x119e47780c71062 0x5340b783fd11a1) (w 0x119a2d2c89d11ce 0xd9447785a5027a 0x404313843d0852 0x10f4214836488cf)) (q (w 0xd9605d80010202 0x26043e6805d1339 0x16322d9c4d71062 0x4f42d9458d829a) (w 0x135c23383650b1a 0x12f443289bf11c2 0x1f321b2c0010176 0x202c0a88467960a))))) (q (q (q (q (w 0x2274473862707fa 0x2a1c04445b39062 0x128c310856b0276 0x16cc46889fd0e7a) (w 0x169406388310692 0x44c477813d0c4e 0x1464269817b1062 0x206c233880a8b4b)) (q (w 0xdfc28744679062 0x273c3cc897d048a 0x187439e84a30ad6 0x2a122d9c5191062) (w 0x16cc46845bb92fa 0x44c477834908ce 0x134c07085a51062 0x16942c684b90a32))) (q (q (w 0x146426980e102f6 0x2ec418800111b2 0x21944df88e106ca 0x127a0bdc0bb097a) (w 0xb5405d889d11ce 0x12f4432817b1096 0x15bc425417b8176 0x2ec08082ea86cb)) (q (w 0x2e5c057446783aa 0x1e641f7809516de 0x11fc24d84ab0976 0x2dba236c5f908da) (w 0x46c04087990802 0x127e09a813b023e 0x11b428c84d302e2 0x1d142fc81d5018e)))) (q (q (q (w 0x1a8c38a87cd122a 0x5c620984410e66 0x187c03f85710c89 0x101c04687990152) (w 0x2dbc44f847f0802 0x11b407380db12de 0x110448a87450bf2 0x2914217446d8826)) (q (w 0x2b1a217c47f0c72 0x134c217849f0576 0x267402a846d0a32 0x25cc38a87cd02e2) (w 0x202c399872b0d46 0xd0423385f90882 0x23840008413067e 0x2ec32f88d10cba))) (q (q (w 0x21920b8c1d502f6 0xaee05d80010f76 0xc640a88bb10f99 0xa7c41e83fd1016) (w 0x239c31380c70582 0xcfe2fc8831113a 0x1f34418813d1761 0xd06194870e827b)) (q (w 0x206c405813d0c42 0x23bc0b882bb067e 0x432f88d10cba 0xd9209ec17b0176) (w 0x157209ec13d0176 0x219408081d505d6 0x77a0b8c0010176 0x61c36887cd04c2)))))) (q (q (q (q (q (w 0x3441628679160a 0x20c444e88e7018e 0x9ec4e7417b8bf2 0x16344b7834908fe) (w 0xc9c2bc88ef02f6 0x14041bb880b0632 0x1bb456c850305a2 0xa4c2e3829b053a)) (q (w 0x293c399872f0d7a 0x20c420989070406 0x6f400085f90176 0x44e29481128003) (w 0x239c042800102e1 0x2ec09e83710176 0x2164a58ca68003 0x2c9a09ec59b0691))) (q (q (w 0x32944884171829a 0x2f9c42f417b935a 0x25e04b889684c3 0x28f2062c37f0189) (w 0xffc0f042bb86ce 0x2ec000887c83c3 0x126c3204001997e 0x16241dd82168177)) (q (w 0x187c31081ed0b16 0xcfe2b285670bbe 0x1e621b2c567042d 0x4d409d811f010e) (w 0xdc62c48bd0810f 0xff6125823f0b69 0x10be30f849b0c89 0x2e8a233c1b50c69)))) (q (q (q (w 0x104c391446d8a2a 0x12e63bf85a0893f 0xf225eca971769 0x27ca01ec6bf0e56) (w 0x1b9c4e845038c42 0x190428186428abb 0x101c04083d48a07 0xf562b583670956)) (q (w 0x109a2b2c189055d 0x292a061c0c308f2 0x147c06244278a52 0x11e62fe8bd6818b) (w 0xdc2070c5fd01c1 0xd4450543718a3e 0x87e10f8b4486a3 0x1d922b7c2d51831))) (q (q (w 0x147419f458d98f6 0x140e2fa8502867f 0x31d22cdc53b1381 0xc9451545a182be) (w 0x7ce0c781f28b4b 0x17822d9c15f1929 0x17e452945b586a2 0xe5453385708bc3)) (q (w 0xa7c10b83cb072e 0x1c11681b11266 0x17a421d84ed16a6 0x12a416085e30c8a) (w 0xe5607582bd0bf2 0x220a01bc479006d 0x180448743cb82ba 0x187c1b3871a88f3))))) (q (q (q (q (w 0x2ba41b88ba508da 0x18042f686550abe 0x304416844ed89a6 0x1ecc2e388f88c17) (w 0x15e44e880fd81fa 0x190c31083648c37 0x2d3c1a543658c82 0x12b465e46358c7e)) (q (w 0x18ee2ef86448c73 0x1ac62bf857911d9 0x1a62092c1250605 0x63415943039502) (w 0x25ac2e38ad28db3 0xe1c0e68a688e07 0x42c02a839e839b 0xfec36680d88e17))) (q (q (w 0x58426540d982aa 0x132e25b895c82c3 0x1b4a366c5bf125d 0x1902387c26504ba) (w 0x19ca2e8c5df0ba2 0x24343414673831e 0x2d74159468393aa 0x2754450471b8532)) (q (w 0x16ac20d86b08e47 0x1c8c25c472f8882 0x1cf622f88a68973 0x19402947499166) (w 0x1d9622c874880a7 0x26ea3bfc8fb020d 0xda450e80030066 0x1e1626984a90a32)))) (q (q (q (w 0x1fae1a48279139d 0x1ce23fac45511a1 0x5400580110952 0xd9413d8348904b) (w 0xd961ec84c084f7 0x4740958a87015d 0x25425d814507de 0x12ac24d87c31536)) (q (w 0x423f84a9104a 0xc745a883348257 0x1f4074813a87b3 0x12bc04a814a904b) (w 0x134c28c8a1c9057 0xd1c120834a90bb 0x311c11681b28483 0x262c21f486983ee))) (q (q (w 0x125c252879890f3 0xb8c32c8cb4892f 0x220e14b82b0894b 0x16aa445c41b0d71) (w 0x119e222820308ce 0x2dfc08e8bfb0ae1 0x223e1408275042e 0x21b2124c0dd0491)) (q (w 0x29a244dc87d08ae 0x9d444784d31952 0xa34291860103f2 0x1de4447c1cb03f2) (w 0xacc0c388250492 0x275425485231046 0x1b9446888010f8e 0x44dc8bfd1786))))))) (q (q (q (q (q (q (w 0x5340848055052a 0x223c39f48a1820e 0xacc0c388250492 0x20562548523102a) (w 0x80c22083271115 0x222e0818915180a 0xc2c15a821b066d 0x223e22a88b28617)) (q (w 0x228445348af88be 0x53c5e18001115e 0x245c5fe48a1820e 0x228645088af8d32) (w 0x119e48a893d08cd 0x5443df88150ff1 0x4240838055029a 0x21c423386990dae))) (q (q (w 0x21f4436889b0a46 0xa5400089b91142 0x1fe63768b748f7f 0x197c44782e31969) (w 0x52240ac0011372 0xf841ef82531902 0x143c3be859e87bf 0x14941c3854b08ce)) (q (w 0x23bc1ef8013085e 0x4f404083ef0cba 0x2344a580a90162 0xa2444f81cb0796) (w 0x202c25488250492 0x1540a681510f9a 0x20c44dc8109020e 0x205446880011166)))) (q (q (q (w 0x236420e888a827b 0x80c222851b007e 0x1a644ea891508ce 0x75427d813d0d36) (w 0x26e43df84a5052a 0x119c34c413d8002 0x115c42788591786 0x219442a8523094a)) (q (w 0x4f600089b9027a 0x2f0a1e5c001111d 0xf2c46883df915e 0x116445343cb90fa) (w 0xf2c22f83df0002 0x9021e5c00112a2 0x197c25b832d12c2 0x44dc88b3093a))) (q (q (w 0x106c08c43df9062 0x6ec08183250882 0x24e408cc295059e 0x1a644ea8917122a) (w 0x111224ec8e70d36 0x1b5c48a893d0e5e 0x2364477818f0566 0x202c38f87850cba)) (q (w 0x1c5402d814d0f9a 0x1274084810711ae 0x212c17583df11a2 0x4f400088311166) (w 0x4621efc3cb052a 0x116441f4119968e 0xd245dc8a68893b 0x24e41678319036a))))) (q (q (q (q (w 0x1ecc2d5451b852a 0x146c37586ed149a 0x31044548ba90aee 0x14842338b430dae) (w 0x116440e87fd0f86 0x424083805d029a 0x146e32c82950002 0x245449e81191809)) (q (w 0x1a6c34c89d5122e 0x424e87650a36 0x253c1e583df027a 0x1dc1d641198002) (w 0xf2e01f8444827b 0x25521efc1190fdd 0x46608c83df0002 0x2aea1efc16f0481))) (q (q (w 0x236402c803f031e 0x10ec1ae8c1b0d62 0x11142d584110b8a 0x22cc25489b90882) (w 0x146e49e89150002 0x30322cfc7f51165 0x1bac3768a4d0f66 0x219443e872f97fa)) (q (w 0x80c1e5888a8f0b 0x1ecc50143cb922a 0x1efe49c89350dda 0x227c085882505a5) (w 0x1ae635c80390076 0xc444f80390d61 0x10443d9864b0876 0x29c452786ed0b82)))) (q (q (q (w 0x92409d86b9059e 0x1efc193880b02be 0xa5408183cb0d32 0x13ec0ea845511a2) (w 0x22cc25488ef1372 0x197c1ef40318002 0xd0c13c8c8287bf 0x202c38a815f0f9a)) (q (w 0xf7c46887bf0632 0x26e441888b30952 0x212c28d86990002 0x31c477803105d6) (w 0x46406480cf0f0a 0x187c1b887988063 0x27642e886410bae 0x19744dc88b30952))) (q (q (w 0x21943c280010062 0xbae25183de8063 0xdc601880010ec9 0x140a1efc4590061) (w 0x7bc3f581ed049e 0x5b432c85ed0ba2 0xce4337894a83df 0x114c53444a382da)) (q (w 0xd2409589810b76 0x1ff41bf80950946 0x126c25d8a9b07de 0x5b40f7847f0956) (w 0x1a643a287150f86 0x20fc290860f08ce 0x1cbc43684a50cb2 0x18042f680c706e2)))))) (q (q (q (q (q (w 0x41ef881d0062 0x2ec54d41198232 0xa3c3e881e1067e 0x276424e87150f86) (w 0x119c4368699094a 0x195428e87490e5e 0x17b400083df0232 0x44a640bb8062)) (q (w 0x2b82018c0bb0062 0x10041f640bb86e6 0x110208cc09506fe 0x106c220412b8832) (w 0xcfe0ae8c8283df 0xdc6018800112ad 0xf7e19381b7147d 0x19a055c08d0155))) (q (q (w 0x1b4c2c3406785c2 0x18842b3808487db 0x11b2042c6410c86 0xa542a2446d8bea) (w 0x41c55c8bbc893b 0x12a40af80848947 0xb8c3b940858bee 0x1a145a58c408a37)) (q (w 0xbdc5da87610d8e 0xbde0de8295031e 0x1c422a2c5f71845 0x17145e045878406) (w 0x14422ddcad3059e 0x17242dd465f991e 0x1ac60de85bb8e06 0xd6209ccb610271)))) (q (q (q (w 0x95c19a43bb8776 0xdae1b5873a8d73 0x1ae20f0c51f03c1 0x31c60d43238646) (w 0x1c0e04a81488d73 0x2042163c1bd058d 0x16c28247119266 0x24f448a83648a0b)) (q (w 0x1cee2bc8a6286cb 0x19ea32fc3730cbd 0xeb23a4c0cf0192 0x197404243ad8802) (w 0x14c41b4839e810b 0xaa61548bb48ecb 0x28723b9c53113d5 0xff43fd47858a62))) (q (q (w 0x17a435c82b287fb 0xddc22246b98526 0x1f4613589628f7f 0x21f2283c2890a0d) (w 0x2e423f5c6550cba 0x2822105c20b178a 0x18341ca48158642 0x1e562c487949117)) (q (w 0x2422403c1b7100d 0xf142ad489b8a96 0xc9c0e08af69143 0x22be2e78c868383) (w 0x14342858051039d 0x175c2ee8ae480a3 0x18ac2aa8b2491cb 0x23e630984850c5e))))) (q (q (q (q (w 0x215a487c5670c85 0x1c92497c8550002 0x25cc3418c4108fe 0x2a6a341c69b13aa) (w 0x19424a3cb6b0002 0x7408346518afe 0xddc2dd401d8216 0x19ac32145bb8386)) (q (w 0x25360ba80b09293 0x1cb43d681d70f5d 0x15342678c170af2 0x48e310812283af) (w 0x19222b2c3110ac9 0x145c27a464987ee 0xcc6186833092c7 0x61c2e1889b09e5))) (q (q (w 0x226e18682b50562 0x16324b5c53513d1 0xd4420497b85aa 0x14424c0c85712fb) (w 0xe0c4c5c181030a 0x2b0a4d7c8210c0a 0x184c20984cf17ce 0x26ce00088350e22)) (q (w 0x1f4e3e984651061 0x22fa236c55f08d9 0xb1c35e48bf819a 0x5fc2948a1c858f) (w 0x17e438849b9830a 0x17cc49947119022 0x6140bf89769383 0x5fc10384f10ae6)))) (q (q (q (w 0x1b541374977830a 0x1b56193859a84df 0x20424e7c4490ea5 0x60c06380d3058a) (w 0x17e440849db82fe 0x2c3a4edc0d313b6 0x5444f49e38906 0x2924f4c0110016)) (q (w 0x1a8c348810d0046 0xfec0a885a70f12 0x15403b82550032 0xb8c29c81fb1392) (w 0x5fc008800b002a 0x2042011c9e90302 0x60c06380cf17e2 0x14b42f78976821b))) (q (q (w 0x25de22787528f13 0x1e2439b872318d1 0x1c1c2cb89e90c4e 0x27b600a80110016) (w 0x20444e0c2d91381 0x1c1c02d810d13da 0x4400580150046 0x2d5c5af402393d2)) (q (w 0x60c02d819104d2 0x189c3c4873702fe 0x4400580150b2e 0x4364f485f302a6) (w 0x7ec4e480770521 0x203c29c82dd0523 0x81c2cb810d1393 0x27a4106818102fe)))))))) (q (q (q (q (q (q (q (w 0x4400580150e7e 0xad4435862c821b 0x33c18681970dc2 0x8c39f810d0f1a) (w 0x165c31387890e6e 0x27a4008800b002a 0x2c00a89768047 0x9a43e5410d8022)) (q (w 0x422c87388dc3 0x27a400880150016 0x8c41a886b821a 0xb64388402393d2) (w 0x5fc62649ed854e 0x9a440a49ef830a 0x27b439f815300b6 0x44005801513d2))) (q (q (w 0x81c2cb89ed1392 0x27a4106818102fe 0x20542a68834902b 0x542f989ef0e6e) (w 0x152c4f480110016 0x153439b48158046 0x542cb88350f12 0x27264f480110016)) (q (w 0x6040bf82070521 0x1a845e14207841a 0x1cfc14a841d0dbe 0x33c008800b002a) (w 0x20844d9881c841b 0x129422784590eaa 0x2c00a820d05c6 0x1072106c5ed0022)))) (q (q (q (w 0x16c0678295024e 0x27bc39b820d0e0e 0x20543c689c90bda 0x2c00a80230a96) (w 0x127a011c9e90022 0x116440e848901a6 0xbdc4138521135e 0x104c0a88104841b)) (q (w 0x208400c848901a6 0x113c02a8077103a 0x14e417181fb08b2 0x2c00a820d101e) (w 0x1e340c0817f0022 0x1e244e487371382 0x542cb886b106a 0x4164f480110016))) (q (q (w 0x954351883303f1 0x5fc3168a6b0f4e 0x1dc00c420d8302 0x5412a826d03f2) (w 0x6040bf80110016 0x1e34309820c8033 0x203c29c820705ba 0x20d441488171126)) (q (w 0x27a43c487371392 0x41439f81530b2e 0x60600a80110016 0x3ac40e841312e1) (w 0x17cc162810d018e 0x20d40c0830d1022 0x54c4f4817f0306 0x2c00a81050e7e))))) (q (q (q (q (w 0x2664344410d8022 0x14e400c4181859a 0x664f48269101e 0x60458a82950009) (w 0x2f0c085803b13b6 0x1bec48b869d05a2 0x54c40b86890dee 0x43401183210032)) (q (w 0x2c00a81050e7e 0x110a002c7d30022 0x117c411401994aa 0x2c00a889f000a) (w 0x34433c40058022 0x92c2c940238196 0xcea082c5110a16 0x43637486ed15b2))) (q (q (w 0x6061a382ff0695 0x2d020c1c44f113d 0x17bc51642078a42 0x117c3cc420d8a5a) (w 0x141db83ab0762 0x10c42a685b884db 0x1d0c10684890e6e 0x251c3ab841301a6)) (q (w 0x165c22c84650e72 0x60c5b5835506b6 0xeac1d8826d1862 0x9b644f8005076e) (w 0xd22148c459113d 0x267a19dc94b0cce 0x10763948311032a 0x165c2e5820d00e1)))) (q (q (q (w 0x1c1c1aa86f506b6 0x251c5b5873904da 0xeac1db81830522 0x1c224fc0050762) (w 0x60c39c8b6b0dea 0x141d883ab076e 0x1d5c24487da80e3 0x1c422f84651862)) (q (w 0x9b4383849f0a9a 0x1d0c39c8b6b0826 0xedc0c18291128e 0x1c600283b10756) (w 0x1bd422c81c50e71 0xec41db818316d6 0x1c603880050756 0x9b62ff847f16c5))) (q (q (w 0x81a038c071113d 0x1d8c58087550c02 0xd5c30989cd0f36 0x83439b80710e0e) (w 0xec41db86270f32 0xd6c00283550756 0x117c61840718b2e 0xec422c87390912)) (q (w 0x1c400283b70756 0x11643cc4071913e 0x60c0388743128e 0x141d583b1076e) (w 0x81e2ff8b9c80e3 0x19c2148c57f1305 0x19405543578192 0x104c00c89108157)))))) (q (q (q (q (q (w 0x27544908c788033 0x127e2fc8adc86b7 0x16521c4c3890f29 0x142e1028227045a) (w 0x42a2dcc16d1635 0x77a2e5ca391572 0x4445a046f584d2 0x129c24c800c8223)) (q (w 0xb7e26782de8e0f 0x49239bc94b0685 0xc2440341258c46 0xb7e0c782de8c47) (w 0x1e262f784d312c5 0x86e10e821b0569 0x132212bc2570d11 0xdf400644c98ad2))) (q (q (w 0x2b7c222437d870a 0x13a21c2c9150406 0x9541a544e995e2 0x15fc65644e989d2) (w 0x18dc20d8be28ad3 0x113c4974637853a 0x1e364a788670852 0x6f4657810d14b9)) (q (w 0x15c61d485708f2b 0x2dc2274c16f09d1 0x12ea3e9c4890826 0x2c2a3edc4891246) (w 0x30f43cd480f82a2 0xa6c40348118f4e 0x79613581e48537 0x205619283271649)))) (q (q (q (w 0x241207ec0fd0c99 0x57c56b4215842a 0x5445c087bc902f 0x1fdc41e8b7b0632) (w 0x12243eb88570826 0x19844a789a3089e 0x18aa3dec8650f1a 0x122442b87f798e2)) (q (w 0x21442cd894f089e 0x218c432878d0c26 0x166e19383250f7a 0x215c60787a511f1) (w 0x1e3442f894f089e 0x208e193832510ca 0x1d3425d8489129d 0x15fc1f889830f62))) (q (q (w 0x166a413c8650f1a 0x218c413832d1046 0x85442b459b8f7a 0x21943c6859b089e) (w 0x1ef62f78bac8b37 0x20da2cdc59b0b61 0x30c18041c5838a 0x16c62028b068603)) (q (w 0x315a1c4c6050711 0x1dfc26148238ac2 0x10ee06e843a904f 0x315a40ac3211029) (w 0x23d44de48298ac6 0x25e32e80969067 0x134c28c824b0a21 0x16442c986050706))))) (q (q (q (q (w 0x20de14789c48b23 0x1d921c4c5150711 0x10ea431c06b0702 0x10ee2fd83690842) (w 0x164a435caa5150d 0x58c610424f849e 0x24f44c1489385c2 0xd5a491c6d711f3)) (q (w 0x101c0554357819e 0x2a1c1948ad08157 0x841b1496382ba 0x17f40d482c48043) (w 0x14236882c92e3 0x20b2236c83502fe 0x2e7a4ccc0051372 0x26241aa499f8bfa))) (q (q (w 0x1c43a7435589ea 0x17f41aa81ad0e9f 0x2626002882c86ab 0x268e06d80e70e9d) (w 0x26ce3ef80010fc1 0x26e641f80011081 0x270645980011185 0xe1c1b383c91749)) (q (w 0x134c28b8601008a 0x17ec1b48828938b 0xbc61788caa9053 0x1c24e4c8a31521) (w 0x17f40d682c10542 0x14a437749db857a 0x20b40c2817f0abe 0x324c1674005800a)))) (q (q (q (w 0x8f44c14185859a 0x4740a446ef920a 0x12962f684a4905b 0xaea4e1c5ff1385) (w 0x59c41542bb8bea 0x19e0b1806682cf 0x48a415c2e312d5 0x14a42d841238652)) (q (w 0x16c62e782128653 0xbc2089c65d0225 0x14f41f642f18a76 0x7ce14a81f287db) (w 0x21aa4b5c65d1369 0x32438d486b82da 0x9ee32e827a8e37 0x137a249c3bf0925))) (q (q (w 0x14fc13044df9316 0x34c43342618a82 0x2ca4616453f8fe2 0x208a4c5c42d0862) (w 0x12b40b0482386ce 0xa3409e4161892a 0x12b6006874e827b 0x22a24f4c6610b45)) (q (w 0x2d924f6c8b90002 0x3945ac42f385e6 0x157c57e8ae881cb 0x2aa4f7c5f50cba) (w 0x1fc09b40ab8102 0x34408449f19296 0x2ccc27a49f380b6 0xdbe2fd81a506de))))))) (q (q (q (w 0x3f218ac2890629 0x7ca4fec1bd0af2 0x78c374805b15b2 0x78e0c78a1b059e) (w 0x35a0f9c4fd0b55 0x35e16a81fd1402 0x1a64351875106c9 0x27fe22f88f286cb)) (q (w 0x280638a871f0f9d 0xe3c12282510161 0x6d453489d3071a 0x59432585c3149e) (w 0x203c52687cf0f62 0x165c23287f1120e 0x23cc5d48577101a 0xe364ff88d30826))) (w 0x23ca1c7ccbf10fd 0x13c23b4a0388ca 0x5e45e78c4088ef 0x5e614a8413017e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,626467786025566774630070681732),(2,16980418723),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,3210116313280722411545),(14,153933775577093),(16,1459212463857246217),(17,14942245541958624911366),(24,9335092931777203462169),(26,8412530502476195242009),(27,140754468642997),(30,15348082927576656674823),(34,9076843046387410083975),(40,74357719601440902301991080),(41,7305658338148367868039),(43,1261025489527644167),(47,402911936794567094396327479338964495679492),(48,1157518020081016917),(51,7121204408210355814535),(52,614073875976925149342383358084),(56,80273342496881),(57,828750302635278469),(65,1135043459968409693),(66,9335137985918171103391),(67,74961518311336082767339668),(75,9335137994714264248482),(77,563003285909782560),(78,9297920189663474802773),(85,923325895212671111),(86,7674638250120938897544),(91,563003285909807136),(92,139102919516319),(93,188030649950295),(95,391858250913751047),(96,12081062043),(97,117661972979867),(98,132506654990502),(107,574474000815780173888225616008),(108,4169401060404111065105),(112,1044961022799421573),(114,869294244891926661),(121,1116980129031184516),(123,74357129229057803179778183),(124,574473094822490829554969542788),(126,549499634591449126),(127,117658348609669),(129,67),(130,74357793388417197140459718),(134,170981642264614),(135,136352395174041),(136,74357498236005667501834391),(137,1139543212245393570),(138,9335137996365948010660),(140,8781690632659352674449),(145,9334921798841399500947),(146,986392784549593247),(147,169876224376840),(148,9445602261633785413791),(149,22951977047),(150,828761847910023315),(152,66800826099900788803485832),(156,544759510864017288748833325196),(158,72845455409654113286480017),(173,1099005318040723589),(176,1153045214363517087),(179,8301967182756440096913),(184,1153027619290603553),(187,8892253978219376681096),(188,123616391689758623698165801),(189,762659319474357767117593583620),(190,218259904036963),(192,9445602262734303699104),(193,118207298977924),(194,11438305440068817715206),(204,9335174030108284944436),(205,10773348927599370608644),(215,810742502202318980),(216,1026915284316102788),(217,1026919682631049348),(223,10920936384940078211079),(224,549499634591768623),(226,6641305295930400342056),(230,1121523316177625223),(231,95668787273862),(232,126455515512999),(233,126455515504774),(235,563012082741321769),(236,215427259534827725061569585172),(237,84626615338611193600483348),(240,1153054011261837488),(241,31133566336097861371215897),(242,10920981420936486133777),(246,9187550532977523703905),(247,22951944211),(249,14094852760017346027559),(257,27716673574),(259,8117553797861740028052),(261,6912925761),(262,76171514195260165181767876),(264,7382482994),(265,9003038031501988372648),(266,8389320766),(267,102266259734690),(269,1387137825576951828),(271,37480832969660160073408558),(273,11363685274753373192237),(282,1387177408666705956),(288,633901773675207332047155904672),(289,228704928890960),(292,990909026748588179),(294,1531277205727518788),(295,131957436039359),(299,96717644530288697423503385),(304,229260254863442),(307,2398355975300804935697),(310,959382182505652317),(311,123615026459538941398024208),(317,626471413245720453040263413920),(328,210015110438991),(333,262463237486290336104581316612),(338,102266662445202),(340,107598382906348208862437427),(341,37782695435645196773670965),(349,1139538264443338957),(350,101167217803412),(353,123709890871443),(355,163285060870185),(357,170428463538214),(361,1116971878934913049),(365,636377351706831180216216756393),(367,31133566403653505653219348),(371,7382687809),(372,8389320769),(373,9335151503314123161762),(376,4021678473083544305710),(377,20804247611),(379,486445391383273513),(380,33853944789819434383802372),(381,1080994217999442092),(382,77378373727310567045292180),(383,105015844151461),(384,5111776360372363242630534638330011),(385,18858000422),(387,1441220604597854240),(389,96725429056282854917668884),(394,8560158546095726952593),(395,37480611392548597437677612),(398,1819512527936544812),(401,1441187618040913952),(404,1153054011127603376),(407,136904633532440),(408,11806479192865823432752),(409,96718677692073663508422681),(413,41875712499085481434851953057690026143),(415,8117351107838478549137),(416,1126006022265544863),(422,3689691126247949647876),(423,15680241429891399680048),(424,32039670540121858879045636),(425,224307217989731),(426,4868352778273971378819967776604294),(427,14499438108649850052614),(428,950348591616016516),(429,15385147558008749203492),(433,1459212463857246212),(434,1265564827444174880),(437,990909030104211589),(439,70126147137343278460076165),(440,1139537711398584407),(444,136355616866513),(445,1468229558850871302),(446,981902929958592674),(450,15238118617951275597911),(452,1085494519158989007),(454,5111739217636494967180164898398249),(455,1135012667535843413),(456,115154353777909426801123369),(458,139102516609205),(466,563003285440045081),(467,15053020595190753755202),(469,923326993851793540),(470,7637744768021773295752),(471,16644579489),(472,932334193106534532),(474,4501514517373711433798),(475,986377388634980484),(476,74357793388417197140197542),(477,65894242622850078675615876),(484,8744801638765108428936),(485,1860042727035830276),(486,136902083084312),(490,139103590523025),(492,1000352269719158941943463223328),(495,170427859460137),(502,33854018585804027250196524),(510,5192893616968946697632215144407176),(513,72845418376549429549342860),(516,414379000178581529),(526,114859316620751259287593005),(529,1026918033095172228),(530,118209647992979),(531,132506520756388),(533,1020100375804530819952653279273),(535,139104597410011),(541,125908847075475),(553,95668787273879),(558,563006582632652841),(563,227064722284631),(566,127008962273404),(567,3129403),(571,554661822473859659052858065031),(572,1139547611097522360),(573,1116994423688986677),(574,2891838),(576,1116994422614433833),(584,463918595878305799),(585,307041169708493863709477290050),(587,1139547059999383758),(590,1387164214594281513),(591,1139548706783535252),(593,270245116848054292),(594,1139547610426122409),(598,8855419053362740609158),(604,279807698323486957053413761044),(606,34156213174254881670037540),(611,1612356294147891270),(612,9445818460806594298029),(613,1843224),(616,222108194734179),(618,18858303573),(620,13134568224770857803817),(621,12987070831176964505632),(622,4612194978517433884692),(623,5192923330552647033852328840757446),(624,34156213174253781957345348),(628,633893309312739967149812801637),(630,1139547611097522405),(633,1062977070777794724),(636,5192915901399372249443602162516127),(639,105009199620149),(641,9445872502353861918882),(642,10330415394599735599109),(643,7121298997547499774097),(644,116561185874004),(645,9445818460808271995045),(647,1071984270166769830),(649,508960088569397265),(653,9445854497301805408425),(671,9297969744653746610197),(673,25636487233),(674,140754468946133),(675,37783101291024319976538160),(676,3456759802610970293228242346074146392454111236),(685,13429734148748914294828),(686,170981642264638),(690,11363757328498919055401),(692,20771479621279251839931340023090495532),(695,8449478080004202184840),(696,1080994217999327404),(697,1135039063399170220),(698,1135037413527748780),(707,391834060449849364),(710,9002839869819178000532),(711,6862963503626974257287),(712,1080995317578129614),(713,131957436039342),(714,77380144848956866029813934),(717,12953485364),(718,519970234150792705786515481399957096087596),(719,16643784788),(720,58337459972937038307778715),(721,9445854497302006735029),(722,60479716868155),(725,210029673037911),(727,77682376285845571971129479),(728,9261292448533922095272),(729,477900472098300217817323176068),(730,462804790350093481308189430282135533568004),(732,7637821338010592051336),(733,6912925703),(735,1612356293946564646),(741,2213847999418753818632),(744,140754468757724),(745,869299194036617361),(752,139100570427539),(760,1711436585126035507),(769,97926090784100854744162325),(773,47834460569638),(779,1711436585125765173),(781,62129319690278),(782,140754468692149),(785,20771337532983820851159295846537904132),(786,197370525392999),(792,1711436585126035516),(793,114852565098902885036040252),(794,42540427933790804778689802671530377376),(795,549493036447744019),(796,1117016417612955807),(797,1139544861982875868),(798,9445872513900143747292),(801,140754468831452),(803,11363577188362718978073),(804,13577312605488041173069),(808,210014304854078),(815,93700827863180148449271858),(822,1751936540138848260),(823,7674638263316085088398),(824,1769950938648330244),(825,250079908047615781915729231880),(826,20804182054),(827,15385147574503101579341),(828,1823994134176776196),(829,1842008532686258180),(830,1396172513696170031),(831,15385147558008749203476),(832,436895897461628953),(833,695799682665346462352687833108),(834,3547445),(835,4169428084752130891808),(836,11806353092076257017881),(837,29058670645),(840,3547409),(841,1751958533056086060),(842,262474118076930293647676858374),(843,307041169708493863709275947074),(846,3449113),(848,3514649),(849,3547417),(850,226505905635360),(851,1274554979637575684),(852,1585320401255964704),(855,1121523316177084485),(856,56630687875113),(857,3252517),(860,93095737710021233449803812),(861,15089819494548301324294),(864,2892073),(865,3481897),(866,1116998822943662096),(867,3547433),(868,262472305979671137239970709570),(869,15385147574503235821645),(870,115465624150921100168511526),(871,14942340130748496445506),(872,1819512527466643500),(873,1842030525603495980),(874,309519165997544756919495286842),(876,11363433067675876753413),(877,4612100396326712680473),(880,508960088569225241),(881,633901773896676373164203942060),(883,3137847),(886,3547447),(887,25636610095),(889,1117010915759415428),(890,10920981434130827100196),(894,51509735027119074660946957828498800644),(896,3547457),(897,67103020796430335752749201),(899,121510330744965),(900,1824012829767278596),(901,84633367599131830759194649),(903,15089945617330784911409),(904,139100570279988),(905,15385147558010829815834),(906,1261061224729354257),(907,138554573168781),(908,563003285909766176),(909,238710573607624723),(911,9445602261633315627153),(912,1153027619828392103),(913,15385071001762416369684),(914,1531274456545517588),(916,14020088513050473570349),(918,563012083076882480),(919,5839003701),(920,549501284194312233),(922,1878068121400131634),(923,58337459990953086084710559),(924,954843394345042004),(925,210014305050715),(926,136903425523796),(927,864771401797632064),(929,1134987379439861884),(932,15089733919008555704326),(934,3514721),(935,131951194325124),(937,963850593599782998),(938,1035908187637710950),(939,684627416702812184),(941,1157563658807279681),(942,3449189),(943,3481957),(945,3383655),(946,8449568166842102784136),(947,10330613552982870097937),(948,9187523510829667180641),(950,197366699671590),(951,37480611406061045989883941),(953,9335083926778918805640),(955,1585335794821406752),(956,1008886589873487968),(957,7707949547534089733677800754200668),(959,194065949990932),(960,4169401027416077508616),(961,3481969),(962,1031448573777354916),(963,202866405638224),(964,1121523316177797284),(965,8376944688194368188018378387767378),(966,136901278269492),(967,73753035317191154129739940),(968,135802035544212),(969,107605761626495690282967060),(970,62129319895081),(971,136902083264576),(972,136354073264332),(974,1715933587817988144),(975,1878060425020194852),(980,549501284194771024),(981,4612194980714644938793),(987,12953329680),(988,37480611406062145702838309),(989,391859900382519321),(990,1153058409308528824),(991,188023401275399),(992,130857387729111),(997,53330676416537),(1000,10920981420936351916049),(1001,4612122915425703165972),(1005,4612235510913945960508),(1006,9445755388970327679135),(1013,141304224686144),(1017,86871217586308),(1018,16644743264),(1019,4612235516961729732693),(1020,20871856190),(1021,8892199939422498898056),(1027,262463237744544753136515039236),(1031,508960086958481425),(1032,209464347910182),(1033,2398355979149565435924),(1034,477416199211614252),(1035,9445818439364708155551),(1036,136354543149262),(1037,4169401032363879858193),(1039,22952861783),(1041,1099010815733571789),(1042,990909026748473477),(1043,3579082725447983898644),(1044,1085494519158972589),(1045,9187564022331767816328),(1046,8191210155471317229710),(1047,25636487227),(1049,465523892308099012833568045482388725547052),(1051,1153054008711561361),(1053,990898033041555609),(1054,5839167550),(1059,1010265462141191375150966652960),(1065,1337631218984419376),(1069,9150657044827889516646),(1070,127008962683044),(1072,517249969098023311461261407400700556984364),(1073,8449568166842706763911),(1076,586853704731351957705168593062),(1077,66498041319243261653688460),(1084,549499633517871174),(1089,1387141674538803220),(1090,1040432680335081607),(1091,1121502422235496581),(1093,1157564209166983349),(1094,1711436585461653564),(1095,16644841556),(1096,9076870068535266394247),(1097,7121204408210355830932),(1098,3800484189479333339156),(1099,1085473625552068770),(1100,70126147096801536703266948),(1101,7708078290577981584557795260669972),(1103,136349240836228),(1104,13429734148748914237484),(1105,1261030437799796743),(1111,134702926618783),(1119,14647097636781151133702),(1126,47834259169318),(1131,1261030437329993735),(1134,1012738319093439253098075930628),(1138,135802438246559),(1140,107606942186589563183054925),(1142,3763487110841554223108),(1146,1540287703248683087),(1147,139105000063189),(1148,27716984942),(1149,2892057),(1150,154487894016032),(1151,4612122914324044054553),(1152,101167217877125),(1153,101167217844357),(1154,25636610110),(1155,22951944277),(1156,14020088513050138124341),(1157,563003285574426644),(1158,3416421),(1159,1153060609002799277),(1160,1387155418501259289),(1161,1031430429688086681),(1162,3383639),(1163,3383607),(1164,279244069765586952),(1165,279250666835353620),(1166,279252316102795284),(1167,12987016795678822506528),(1168,3416445),(1169,20737663086),(1170,4612235516962065317968),(1171,4612235516962065317920),(1172,4612235513113774497824),(1173,131957436063918),(1174,1071984270166614182),(1175,1139528367697461300),(1176,2810137),(1177,134152768102563),(1178,2809918),(1179,22951944243),(1180,20804255797),(1181,12544348973408069525524),(1182,3383679),(1183,3137917),(1184,815239504155795596),(1185,101715093749800),(1186,16443154556),(1187,9335034403677772824780),(1188,76473708756679523212951744),(1189,869299742987010207),(1190,68009752068149049088393352),(1191,12080283700),(1192,12885590080),(1193,1253460),(1194,136899398893592),(1195,688152),(1196,3579082728200118861844),(1197,4612122915425703338009),(1198,786456),(1199,98967322140813),(1200,136350247157824),(1201,58337201673478511736791182),(1202,4501514517374382506016),(1203,23690428526),(1204,549703714459914880380212297878),(1205,1139543212245614785),(1206,3121461),(1207,50583374045204),(1208,1031423832416952468),(1209,3416405),(1210,743181909782331525),(1211,1121476580557750358),(1212,990912325283471508),(1213,9002880402215824334996),(1214,68916667739741308687400985),(1215,1878030185027371028),(1216,68916667681155480130322457),(1217,25636610158),(1218,3449173),(1219,77378373691276822358261919),(1220,1966243),(1221,63145226128563981892316692146670911564),(1222,210015110414398),(1223,5839044673),(1224,32040223973969267557703684),(1225,563012082741207125),(1226,3137857),(1227,495431697299800096),(1228,15369674915),(1229,176475777417254),(1230,391859898503299080),(1231,8892375604550803300525),(1232,869296994543542434),(1233,131953543258246),(1234,175926222913568),(1235,9445818439364708212896),(1236,74961075454363176883257360),(1237,1153027619828400273),(1238,1387155418031357977),(1239,127558852304982),(1240,4612122914324849532953),(1241,1139528367697231896),(1242,1153060609002873052),(1243,140754468831411),(1244,1139528367697362984),(1245,990882638469431429),(1246,262470492037476332793191841836),(1247,16980549684),(1248,139104865665236),(1249,117110337872019),(1250,1121523316177870983),(1251,968383332164452484),(1252,983009018435119845220380983300),(1253,1153060609606779061),(1254,14020088513050473963612),(1255,959346993972412502),(1256,210014305050686),(1257,131957435981998),(1258,3416373),(1259,140754468700371),(1260,139104395829441),(1261,8449437547606146334833),(1262,1253462),(1263,136352327770199),(1264,30528992889958886600376340),(1265,1711436585126076507),(1266,3514709),(1267,9445854497302006636713),(1268,9187586566722411831477),(1269,76473118411300978417803400),(1270,1139536064413335652),(1271,9335137994714465706148),(1272,544751955003749634081578762385),(1273,1261054627659587589),(1274,106113677852696),(1275,15384967400829514850324),(1276,1612349146651058246),(1277,1040432680804884615),(1278,549501283858890793),(1279,16913277052),(1280,381158791358961316978862749263668667818009),(1281,16912687228),(1283,1715922041267961924),(1286,139104396026081),(1287,208915598639164),(1288,1261054628464951321),(1289,292761466791313440),(1290,869295894897680544),(1291,4612122914324513988628),(1292,9003096605238199337156),(1293,1337625720956297257),(1294,1044961022799683748),(1296,3449175),(1298,12953329760),(1299,67074370453542),(1300,77380587620358628872487093),(1302,623995533130310267332200071364),(1303,623994324093810174514053849224),(1304,210014909087809),(1305,88521356869648),(1306,1855551774141546588),(1307,1878069772278267964),(1308,169328817643556),(1312,549492487027671072),(1313,210562987032656),(1316,3121495),(1318,3514711),(1319,47834259144742),(1321,134152768102547),(1323,210014909112423),(1325,4612122915425703477313),(1328,208915598770268),(1329,25636487259),(1330,188572754477088),(1332,1121523316177813670),(1334,9187541525778134745284),(1335,136903559659604),(1337,77380587534779237883355304),(1338,8892402627796626964589),(1339,9445818439364708245664),(1340,1153045212618490032),(1341,1585381974309830688),(1342,40546159957512829663711936759556907028),(1343,1153027619828400287),(1344,27716370470),(1347,869296994543485073),(1348,4612194981816907989030),(1349,869295894964731967),(1351,228700566265876),(1352,1787965337157812228),(1353,117660697501782),(1354,14020088513049064480837),(1356,563000535318757408),(1357,981901280825409620),(1358,1585320401322909721),(1360,10773389486384832880644),(1361,1612350795918647366),(1363,1783483730447679532),(1364,37783433354950489835978772),(1365,15200680126069894455316),(1366,1657386792527913008),(1367,14610298737421724516418),(1368,4612194975767178092576),(1369,15385147558010427047996),(1370,34156139337732942207516704),(1371,9445872497403442266260),(1374,11363577184513824161817),(1375,70124486727690471911596168),(1376,3383361),(1378,1914091971422290000),(1380,1603336999258267693),(1381,12987016787981905371153),(1382,292768064666484768),(1383,131957436039345),(1385,391858252256002086),(1386,3394583760613008416788),(1387,77380144655275689210282143),(1388,3481959),(1389,14020088513050473963580),(1394,1126004372998078623),(1395,990894733097427092),(1396,1153060609606951141),(1398,124806919266468),(1399,1022418282630906004),(1401,7674638256169192398983),(1402,1031425481885761669),(1405,8781650092015765151889),(1407,125355601207437),(1409,123314603042287727034376258),(1412,1117015317564457119),(1414,16644743254),(1416,436899197338763296),(1418,20804255763),(1419,170427658084359),(1420,936845490254913669),(1422,8043699247229109936261),(1423,6494033124651959435400),(1425,12987016787981436035104),(1426,32038895677780574549164076),(1427,1153027619291398207),(1428,208915598762076),(1429,1711436584052072507),(1430,16644759636),(1431,986376289995882636),(1432,1711436585461653596),(1433,1022438075987951764),(1434,1333156202162733064),(1435,11252991316006586122306),(1436,20804149295),(1437,114859759342597481028755488),(1438,11363649248705133256724),(1439,10330559509787811454981),(1440,74357498236005667501834374),(1441,76473450466210050599018641),(1443,3129451),(1446,8892375587506359509128),(1448,14905446628855839596585),(1450,27716673618),(1452,869294244891926676),(1453,193520556679200),(1455,14508622630536774728974344),(1459,47834460569653),(1461,981902380337037398),(1462,7674714826158011170952),(1463,9150521906050125414545),(1464,3579082728200118468628),(1465,14610330271413866733609),(1467,2398355985746635202580),(1468,119688268305299409180672066),(1469,436899747228958752),(1470,139104865722574),(1471,76473561164703735578198178),(1472,9445818439365110784145),(1473,32039854985043497655459884),(1477,1139543212245418148),(1478,549499634189041696),(1479,4612194981816639914016),(1481,75263528040477499320705049),(1490,1121526065091354820),(1492,1121527164602982497),(1493,12544200348022960726041),(1495,9445602262734303674513),(1496,58337681396924563942793361),(1499,563003285842878496),(1501,9224493560170953719986),(1502,169328817643540),(1505,1261061226339966996),(1506,2809921),(1507,13577312605488510509093),(1508,9482747966750479745108),(1513,1071984270166999255),(1514,563009333559468064),(1516,887308094182588581),(1517,262463237744553761983627837444),(1518,1121495824964198548),(1519,36875853429412795251048468),(1520,1139547611097506012),(1522,563010433071153184),(1523,1878068121400131637),(1524,609139043437913678975786860679),(1526,563010433071095840),(1528,1121502422235496596),(1529,1585329197751148561),(1530,58337459990953086084702361),(1531,136348636086288),(1532,8264952076524132671509),(1534,20804280373),(1535,8412679160296561352741),(1538,27716673598),(1539,14020088513049064284205),(1540,1116972981131706408),(1541,1468229559052197894),(1543,28790415445),(1546,40546159957512829663820024801894563925),(1547,210015110439015),(1549,1031445275242807444),(1551,131957302001805),(1554,9261364524271848161428),(1555,1400648624526098452),(1559,8892402627796626940069),(1561,25703407701),(1563,262470492037476332790507159556),(1565,1860157077789138982),(1567,67077121941551),(1568,11363649242107862130708),(1573,124807321968794),(1575,1319612968828518444),(1576,19932045350),(1577,9445854497301939626165),(1581,269902968419197943425664540733),(1582,1711436585126027349),(1583,135802035544228),(1584,72846082535910471099482271),(1586,1396172513494868009),(1589,1720443784716410942),(1590,1035947774888738918),(1592,25569189973),(1593,1085493417432424617),(1599,1040457421158785193),(1605,1860043276791988303),(1608,13577312601638340788271),(1613,7748182559213894889247706624573484),(1614,1139548706112372898),(1622,2535563671855448907461402672087084),(1625,1824030971037630470),(1631,5839167553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280c3f8853f03b1 0x219c14a884d0826 0x23cc330838e83b3 0x14fc2d1838e8a7f) (w 0x238c30081d90a3a 0xcb41c7486791e6 0x2814629887e940b 0x23cc471860103b2)) (q (w 0xc641098bb0940b 0x203c41e87cf101a 0x213441a84650fe2 0xb6443388f1128a) (w 0x234c47981d910fe 0x219c4ff875b13fe 0xe341c7475b940a 0x1d6c433884d11e2))) (q (q (w 0x1e54478438d91c6 0x28021c7c38d109a 0x21fc406869905b2 0xe3c29f8cbf0406) (w 0x23cc4ff88d3106a 0xe3442681bd03b2 0xe3650187f083b3 0x276475809d03b2)) (q (w 0x29c54381210265 0xd9c1e484ee8243 0x25cc3a3877683b3 0x228c01183d8871f) (w 0x217c38086a31676 0x104c218815310a2 0x24bc42a809d1656 0x1d443bb43c990ae)))) (q (q (q (w 0x24bc04e81530792 0x1dda1e4c85510ae 0x54c1e487a50e9a 0x215442b892f013a) (w 0x2154497809d071e 0x15d21c7c85702a6 0xe3a117c22f07a6 0x14021c7c4290912)) (q (w 0x2c0a0dcc57d0372 0x21621e4c54d13c6 0x113c22f894f071e 0x7143c6859b109e) (w 0x115c42a43d390be 0xf4e23187d707a6 0xf4e1e9844d10ad 0x10b21ecc6c10fa1))) (q (q (w 0x14fe24484638826 0x30606180c10bd5 0x11943eb838f0389 0x21643c6859b109e) (w 0x113c42b894f07a6 0xbc431740c390be 0x19121c7ca61038b 0x103c57943d38baa)) (q (w 0x9c1a64575851e 0x30e0618864804f 0x4965d8829f0249 0xd1a2bec659068d) (w 0x84c44b459b8cc2 0x25e14585f9012e 0x15162fb8c250a89 0xaf22fbc3c31529))))) (q (q (q (q (w 0x267a2fcc94b0352 0xd2228ac4d30a2a 0x24dc566475b850a 0x25e23bbc153178a) (w 0x574055478d8932 0x25cc2cc82428f9f 0x1f5e24484311552 0x2a1c142894b1059)) (q (w 0x131e2638a56906b 0x1d3a14dc29d0535 0x27445a40f181e2 0x30cc3fe483d918a) (w 0x213e41e89050ffe 0x213a428c0970695 0x29dc2cd894b0632 0x116416c866110a2))) (q (q (w 0x17cc16c8933089e 0x18bc37782f08b37 0x1e943d882150c56 0x1224178c613181e) (w 0x233c4608001013a 0x213e196845f089e 0x22c227ec4fd0889 0x166c427885188b2)) (q (w 0x242c04e459b8186 0x22c4427c0d30002 0x1fb422784591182 0x12242184855919e) (w 0x119422f885490af 0x113c46048558b36 0x198417189a690b3 0x21960698a1690bf)))) (q (q (q (w 0x25cc55588a10869 0x1dd416786e5122e 0x22ec0de8c3f0da6 0x17bc3098a7d09a6) (w 0x1594184818717fe 0x14cc5de89ad1882 0x210445e848901a6 0x1dea3bac29510be)) (q (w 0x1f142e0828f081e 0x27943d387670862 0x1dd436f86850d42 0x1984244895b1082) (w 0x1dd6069885f0a66 0x1d9c3ff8b430f89 0x2ffc4d686df0d42 0x441080d30226))) (q (q (w 0x1dd441e89b90ef7 0x22aa3bac85f0a66 0x219e1018467037a 0x1a645c087150f85) (w 0x85443383190ffa 0x78e0de81e290cf 0xc408988ab1152 0x20741538867107a)) (q (w 0x20fc40ec8a5052a 0x217c29986610eea 0x166c42a846508b2 0x17542e784f88eeb) (w 0x173e227877489f3 0x252c19585630b29 0x1a6438a43398672 0x25b460345d58406)))))) (q (q (q (q (q (w 0x22fc4b745658aca 0x1dd620980bf0912 0xf042ad4867852a 0x228624489591552) (w 0x156c36583c10485 0x26142da43c18912 0x55c3d083f307f2 0xf045ea862b124a)) (q (w 0x1dc445080cd01aa 0x159405f88670d5a 0xa5420981030c26 0x1f844d9883d0912) (w 0x1fa41968429089e 0x173c42f859b0faa 0x173c4ab885508ca 0x354192805e82af))) (q (q (w 0x225450d8a270c6e 0xa540c781bd099e 0xf744b384ba80bf 0x17c155837b1816) (w 0x5e42b280bf0e1a 0x12242098103052a 0x1f844d9883d0c26 0x55c4ab8429089e)) (q (w 0x173c3f4885f0faa 0x17e42a859b08ca 0x1aac3bc80b50ce1 0xa3c20785751632) (w 0x42402e87c702b2 0x13544f98a1111ae 0x22dc45380d31002 0x117c421844f08b2)))) (q (q (q (w 0x2574196885f0206 0x17e2cd885500be 0x22da0abc24703a5 0x44dc845f0ef6) (w 0x56622785330852 0xa5401881e31155 0xa9c41f88a51152 0x566227815908b2)) (q (w 0x564002c0050225 0x21044ad883e8227 0x256c40e41599086 0x198402f8465144a) (w 0x20f40ac8a930a66 0x44c22c845f089e 0x2892089c46500be 0x1164549850912b6))) (q (q (w 0x6cc4154159889e 0x74a0bcc00700d6 0x21a42b381790e42 0x12941458533054e) (w 0xff20bcc2e30cc2 0xa2c2de85950736 0x6cc2af81788367 0x17c0ac883d094a)) (q (w 0xb8c22784590a66 0x2dea089c6610226 0x27d20acc4890826 0x44e232805f0226) (w 0x28943e980c717e1 0x14cc2d185dd029a 0x10f43308459107a 0x29020bcc4590a12))))) (q (q (q (q (w 0xc640d9cb7b0b82 0x41a2847f114e 0x5e438880971396 0x116422f85a30bae) (w 0x30c16c86610a66 0x6f42c34097829a 0x17c089809682f3 0x25c2278a92812f)) (q (w 0x57c404409780be 0x78a02fc09700be 0x17c4774113852a 0x78e1e282f883a7) (w 0x684449806701e1 0xfa40a2406796b2 0xa1c26440f1828e 0x57c5738896848f))) (q (q (w 0x69e0d380e48557 0x2d0217ccb5b0d2d 0x3c536837b8716 0xcc0d780ef045a) (w 0x3e28b84d30c02 0x19ba1cdc6610b25 0x814495859307d6 0xf1632c85a28783)) (q (w 0xb6e26982db18fd 0x20f2182c3050c8d 0x113c3f043dd889e 0x12fc1ad874687d3) (w 0x23c44d888b087e7 0x34c49d43f98fda 0x13262e1890887fb 0x22da26ac45f11a5)))) (q (q (q (w 0x445b450988be 0x159653284448ab7 0x161e412824900e1 0x166e13588530fa1) (w 0xac22dec7311379 0x74c43d44c98992 0x19ec3a688468b9f 0x191e33d88468c6f)) (q (w 0x284201ac0350185 0x1f5c47c46ab829a 0x104c1fe80d30e3a 0x104c55443fd8c26) (w 0x1c3651b872a8d5b 0x1c4625084950019 0x26c4069896f10dd 0xd2390c43d0912))) (q (q (w 0xe1438e47719362 0x27a21c2c4130866 0x2723bdc6010a3a 0x12d23e9c0011276) (w 0xb1225ac3e7098a 0xaf2150c2a101be 0x9cc0fb47d585b2 0x16a427847d78392)) (q (w 0x25cc23189568b53 0x15dc1ae864b0f5a 0x18a43f28ba9174a 0x118e309854b0a9a) (w 0x11643ef84890fed 0x118e23186298c26 0x21823f2c4650fbd 0x207c53447ed8e52))))))) (q (q (q (q (q (q (w 0x1e6c2cc88f88fef 0x18a4231862f0fb6 0x1742231c61300be 0x166631082090dc6) (w 0x18c22adc55b114d 0x17464908ab30d5e 0x40c166829b05a1 0x40c18886228537)) (q (w 0x12246388b308c47 0x19642d183708c53 0x13343b446e38c02 0x196416c8a728ed3) (w 0x4e609c813a8fb7 0x14843ec86e307d1 0x118c3ec480988ca 0x119440487f10912))) (q (q (w 0x255c23283e912ba 0xfa465f895487d3 0x1e221f4c4650fc2 0x2f7406144638f1e) (w 0x38e07180c28f1f 0x247a1f4c44f07d1 0x12241c747f188fa 0x854436879b064e)) (q (w 0xe3e30982e908ce 0x6ca1ddc00d0775 0x1a920d9c1530642 0x4c25646a588ce) (w 0x12841618495095b 0x12b600b84ac892b 0x118a404cb23186d 0x279a231c51709a6)))) (q (q (q (w 0x145c061860105b6 0x228c59f8bda85b7 0x1a8c1838323162a 0xc8408187010dda) (w 0xc8e29189e6860f 0x207645b82e90139 0x12341af8a071399 0x21c42ad881c86bf)) (q (w 0x1cf639e845f089e 0x1cf2191c6010645 0x2854028473d88b2 0x72c3a7481d8a1a) (w 0x25ec1dc80ed01be 0x6c206fc7d715da 0x24b4576888704e6 0xd0c50a82450a1a))) (q (q (w 0x81416c84d7144a 0x180429088010656 0x1d3a102c73d0186 0x134c0e680e114a6) (w 0xb642f98205118e 0x1cf406185210ef6 0x17e4512814a839b 0xe7c1ae8385018e)) (q (w 0x24ac022804917d2 0x1440e7845313a6 0x231c26982db0772 0x20043bd898905b2) (w 0x1164290855b114e 0x30c300873d087a 0xea407c4051839a 0x11408280f99256))))) (q (q (q (q (w 0xa6a0e7c387103a 0xd843b083190dda 0x31c4f084e30686 0x2bb41608187044e) (w 0x1d3c0e785e7099a 0x84c10b82191202 0x135c45388cb1086 0x2b920e7c98914a6)) (q (w 0xae419e89a10bbe 0x72c44289fb0772 0x28940e7858d1346 0x20040e680510a9a) (w 0x27420985210b46 0x10f422c88a70ab6 0x262416c85f30c02 0x30c39e877b119e))) (q (q (w 0x73622788b680a3 0x35a028c45f00a2 0x83c13985e7008a 0x294c4bd8bf10e9e) (w 0x148c06f81a101d6 0x18042f982d90ef6 0x68c2d48ba8808b 0x279c02885f309a6)) (q (w 0x35e29186010186 0x229206fc0130775 0x137a0e7c44f05d2 0x1a944c7847f06e6) (w 0x22940e788b51792 0x30c2f98601089e 0x14741f4805102a6 0x116402f895110a2)))) (q (q (q (w 0xfa4227897c839f 0x3272102c0510186 0x11b428a8ae90b16 0x195416e82051752) (w 0x189c000885908f2 0xae60e780510186 0x193418783070f65 0x210419086131532)) (q (w 0x12245d480d70aee 0xae41ee83e902a6 0x216402881cf0852 0x16bc3a940d7917a) (w 0xb744f3890314a6 0x180442c80d712fa 0xfa402880c30be6 0x73a06bc44f0a42))) (q (q (w 0xf7206bc0d7197e 0x73c21482b9071e 0x21bc43d851d00a2 0x35e02f80d7089e) (w 0xa7c10b824503d9 0x1f545f882270bce 0x35c2cb898900a2 0xf9c5d441cf8186)) (q (w 0x2ac1098a9b105a 0x1f0c5d88125011a 0x31c4d187d30ffa 0x17cc3db8343039e) (w 0x35c2cb898900a2 0xe3c06182d908b2 0x1c743a28bf308b2 0x85418c852108ce)))))) (q (q (q (q (q (w 0x4961f4805101ae 0x143c13980f90735 0x72c4fd806b070e 0x294c022890300e2) (w 0xb7406b85970be6 0x148c30080c313ce 0x279c16d80458cd2 0x30c30081250a46)) (q (w 0x35c3138597096e 0x12dc02240f980a2 0x180406189e700a2 0x165c31382db0a46) (w 0x1b54326404581ae 0x40c3d287b10c56 0x113c45e41258c26 0x228c59f8350839f))) (q (q (w 0x1bec490869d1316 0x1b3c18e86890df2 0x1d2a0f6c1530206 0x2c8c1fb8553069e) (w 0x279441781248427 0x15dc06b871d127a 0x11402882051752 0x84c0f6412581f2)) (q (w 0x7b60a982691562 0x31c0af85f90295 0x1241ae84350ffe 0x2fa45348111041a) (w 0x294c3a78387138a 0x4940f6886f05b2 0x180422780e11082 0x165c4c480c30be6)))) (q (q (q (w 0x135c1f4862701ae 0x2ea42bb851709a6 0x73c0288045040a 0x113c420404981f2) (w 0x12b459a84628223 0x1640dd8b4107ca 0x30c2f986010072 0x2ea428b84d30b2e)) (q (w 0x3e40228111040a 0xfa435f804908d2 0x16d2092c05101ae 0x7b642b80cb01a2) (w 0x1b44189831f04ad 0x96c0ef420d8de2 0x84e5e18b25036e 0x84a12bc577105d))) (q (q (w 0x95c1068023030e 0x18bc2a5855509e2 0x7b44f287a518ba 0x1a6c35f87ad024a) (w 0x30c2f981030df2 0x134c26b83e901ae 0x1441028ba90a2e 0x3e40228111039e)) (q (w 0x12430a84150746 0x9343578c5c824b 0x12409289731242 0x3e4022820500a2) (w 0x49601c837a8093 0x834189831f1335 0x1bc408188070da2 0x92c1c58a6883db))))) (q (q (q (q (w 0x8c0f682ef042e 0x172420b80d1024a 0xd740d4842d086a 0x152c2aa8ba509e2) (w 0x30c2f981030c02 0x134c1f485971312 0x4440e78ba90a2e 0x11410285d112e6)) (q (w 0x298402880d701f2 0x1241f882431242 0x2292022c05101ae 0x112024c459089e) (w 0x14407c80490912 0x99412e859c808b 0x2c8c26189a50ca2 0x40c0a983210d52))) (q (q (w 0x3e63d687470df2 0x49629185170409 0x2ea41348577132d 0xc840a982050222) (w 0x49422783c510de 0xf7400086010186 0x14406b80450852 0x72455f41ed87d2)) (q (w 0x10c42e4891a8393 0x1dc0e4858d018e 0x25cc06c87c503da 0x17cc30680f90642) (w 0x21bc0a980d7039e 0x18040618125078a 0x11421483dd0002 0x3e61f48051089e)))) (q (q (q (w 0x30c07c832303d9 0x49622c88b481f3 0x6cc4a885210dc5 0x40407c8049024a) (w 0x3e6022805107d2 0x129432c87bd0fb5 0x3e423f80c305b2 0x41738950824b)) (q (w 0x1f2c3a2891e8367 0x6cc4a88ac102a6 0x9a44cb41b38002 0x21bc2bb81530642) (w 0x814088844f1752 0x14406b83e90366 0xe5c63f4051824a 0x15c4322412593d6))) (q (q (w 0x144428785df159e 0x22144fd8387033a 0x1784481874f0396 0x35c2cb85f30c02) (w 0xb7409280f908fe 0x14602880c30a46 0x14406bc45907b9 0xc42844045808a)) (q (w 0xfa40808045054e 0x24f42a1886e80a3 0x26b400186d7094a 0x1e2415281870012) (w 0x4142c9838b041e 0x2eec2bb80490c02 0xf9c5b584730c3e 0xaec01880511752)))))))) (q (q (q (q (q (q (q (w 0x404227852109a6 0xe02282a707d2 0x11c400186550c79 0xc41f38b6b0c3e) (w 0x134c15d80511752 0xfa4080844f0a42 0x522001c045054e 0x1b7c35087ff0d56)) (q (w 0x9443c48187135a 0x4142c9824f0716 0x18045b5861f0182 0xc402484590bda) (w 0x134c15d80511752 0x113c27680030a42 0x11415383e90202 0xa5454086d68007))) (q (q (w 0x121c2e08c9a8183 0x1ecc12684350866 0x19d437286ed12e6 0x8840c3878906ba) (w 0x6d40608911157a 0xc1eb837f14d2 0xa540818ba90aee 0xc402480d3039e)) (q (w 0xfa4080844f00a2 0x21ba001c045054e 0x2af45ff84a51786 0x1b9437589d50d42) (w 0xa9c01880d3052a 0x3e61f48101008a 0x2ffc2528bfd10dd 0xa9c0188295157a)))) (q (q (q (w 0x4161f48101008a 0x9e454385990771 0x1f1432c8b430692 0x54418c886f036a) (w 0x24e45fe82cf029a 0x41436f86a11422 0x148400180f90ffe 0x124227882100a2)) (q (w 0xc42f682950c02 0xfa40808045054e 0x126c25584ac8007 0x3e60938c4080a3) (w 0x1a52082c9b11149 0x424620823b0076 0x1bb435186851272 0x2b4c18883090e66))) (q (q (w 0x34c20980190886 0x22dc46588c7114e 0x245c32f403b852a 0xa5400c89110dae) (w 0x17044e6805e8033 0x1dc4244885710de 0x27943d387bb116e 0x34c4d686df0d0a)) (q (w 0x35c227845f07d2 0x1140c784d70006 0x138c2ab8020824b 0x1d7c336870509ca) (w 0x3e436e805900b6 0x63c14a81031882 0x16624586328043 0xc74093c05f12a1))))) (q (q (q (q (w 0xd8c27385590a9a 0x19b4311870500b2 0x24e458b82cf0cf2 0x1a1448b875f0f4e) (w 0xa5408186d70dba 0x22b422f88a7031e 0x8406785c108b2 0x49402485c50836)) (q (w 0xfa4022800301ae 0x1b942a6879e80b3 0x188c4a882cf00be 0x33c02c82af061a) (w 0xa542e2841b0042 0x1140c7800301ae 0x4940248459115a 0x2334022402187d2))) (q (q (w 0x16601081250092 0x12740d9cb550dad 0x16c07c41c98c46 0xef42d340f9819e) (w 0x6cc62041cf89b2 0x16407c81c90192 0x49402488ad0042 0x35c22c83e9052a)) (q (w 0x1a52010c0450006 0xacc5de81950612 0x61411d86b706ae 0x1ccc37686851272) (w 0xa5408184fb0882 0x84022800301ae 0x1da439a405987d2 0x29343d886131306)))) (q (q (q (w 0x13ec01d84430e56 0x117c29083e9052a 0xc06b844f08b2 0x1caa01dc4d7008a) (w 0xfc220805904c2 0xee02282a70076 0x2b2c0c383150f89 0x1a143a3803f935a)) (q (w 0x1c9c4b9805f05c6 0x26c4069885710de 0x22dc45288410912 0x116422f852107d2) (w 0x11400180d7089e 0x16401d8a4e80b3 0xee0108045052a 0x1e94342874d007d))) (q (q (w 0x17c17189cd0f4e 0x210424489b110de 0x1141f488b7114a 0x113c22c845f0a42) (w 0x1704010800301ae 0x141c3e1403f8076 0x1ff402f82e317e6 0x8544a887450632)) (q (w 0x229c41f82e908ce 0x8401d803f0826 0x116422f852107d2 0x1fda010c00301ae) (w 0x1bb451082cf036a 0x15dc4c187b30f5e 0xee45388a91752 0x116422f8045052a)))))) (q (q (q (q (q (w 0xfe010800301ae 0xc3443880610a35 0x210c46384d30032 0x180401f895b1196) (w 0x35c22f852107d2 0x6601080450006 0x2f41a180f1159d 0x16cc4a585a101de)) (q (w 0x29f4549819f0ffe 0x21bc02f82e30b2e 0x17bc269815b0b82 0x2ea424489b101a6) (w 0x229445c884100b2 0x40400c89af116e 0x14841f48045054e 0x35c227845908be))) (q (q (w 0x4ca00cc0210006 0x1ffc4af800f0602 0x18043098a9314fa 0x75429082a70202) (w 0x17bc06984890032 0x21bc01088b909a6 0x35c22f88b71362 0x22941f480450006)) (q (w 0x112007c44f08b2 0x3c00c83e90f76 0x11414a800f0076 0xc06b845908be) (w 0x15fc5c140038042 0x57c3308ad6801f 0x863bf84da8033 0x1d9c01dc8fb1595)))) (q (q (q (w 0x11614489aa807f 0x2ef202cc15f165d 0x18b2030c62d12da 0x30a05ec3110446) (w 0x24fc44640f185ba 0x2ff2092cc1701f3 0x1bd20adc3210aba 0xb640614185837a)) (q (w 0x6ce2cb8096832b 0x44422c8993107d 0x305a0e4c003108a 0x72442441ed9486) (w 0x441f41c98366 0x724426811108b2 0x305c49f8b308223 0x81613680c28393))) (q (q (w 0x138a106cb831209 0x29d2109c551178e 0x3ac06142238aee 0xa5c11b883281d7) (w 0x120c19983370b92 0x245437f82b10616 0x1a6435089d50cfe 0x8de0a9830d0d36)) (q (w 0x1a6c11b848b0cfd 0x4441058838846f 0x113c4208003108a 0x90e32e890e8223) (w 0x27c2125c2d70185 0x252c142866f027e 0x6760ce80c2849b 0x30a127c2bf0185))))) (q (q (q (q (w 0xb1406142518582 0x97615e80c284af 0x3ba130c9410185 0x39c06140ef854e) (w 0x36e06d80c281cf 0x30a076c0ed0185 0x17f4061426d8bfe 0xa1616a80c284f3)) (q (w 0x30a0d0c1a10185 0xa7c06142a5856e 0x68e0d180c2853f 0x30a0d4c1a90185) (w 0xa9c0d741ad835a 0xabe4e580c2835f 0x30a15bc9e70185 0x2bbc06142b995da))) (q (q (w 0xaf621280c28577 0x30a15fca290185 0x2fc406142c1956e 0xb5617e80c2858b) (w 0x30a16bcaf50185 0xa9c44c42d99076 0xb7630e80c285b7 0x2f6201bc0370185)) (q (w 0x317c06142ef854e 0xc061538bf885fb 0x30a185c9130185 0x4b406143138ade) (w 0xc563c880c2825b 0x30a18fc3950185 0x38406143238bc2 0xc6153803081c3)))) (q (q (q (w 0xdc21a7c7730185 0x222c06142a7854e 0xd5e5ac80c286a3 0x30a1b0c49f0185) (w 0x81c06143639386 0xdc62d880c2840f 0x30a1aac3550185 0x268c061437b92e2)) (q (w 0xe164ed80c286ff 0x30a072c0e50185 0xa84061406780ce 0x69e0d380c28543) (w 0x30a1b5c36b0185 0xf14061438f8a2a 0x30e1a080c2872b 0xd0645980031155))) (q (q (w 0x48614789890241 0x105c1a685c10bed 0x1ffa1a6c431086a 0x129c256439b902e) (w 0x2ccc27b43a38932 0xeee2e285008753 0x2ba42af85df14d9 0xeec21843bd8a4e)) (q (w 0x1b94374897315b2 0x27bc46085790cea 0x34c4d6818717fe 0x65423f84a9114a) (w 0x22ec1718841037a 0x20bc3b743bb8006 0x1bb43d982b10566 0x8cc3138295117a))))))) (q (q (q (q (q (q (w 0x23042bc88210a06 0x152c17b88b9077a 0xb8c42081950c86 0xc45d8659065a) (w 0x34c2a288a48467 0xeec33a8233018e 0xb8c42081bd032a 0x8ce32c80031176)) (q (w 0x65417bc0d30091 0x171421980488777 0x2f8446085790a02 0x25cc1ae80031176) (w 0xf163748ad90dca 0x11fc25484351149 0xb8c42081bd078a 0xeec1ae80031176))) (q (q (w 0xb7c45c86e512e6 0x21040ca82950776 0xc45d835d05c6 0x6f40ca8295059e) (w 0xc45d82e31082 0x1b944ea823285bf 0x65414a82cf05be 0x22ec1718841037a)) (q (w 0x3040ca42338006 0x22ec1718841037a 0x33c37e40c18006 0x1a8446b834c85bf) (w 0x1b9437589731242 0x117c45b8489059e 0x229406989ad031a 0xc45d81bd08b2)))) (q (q (q (w 0x231406082e31082 0x135c0ca82950466 0xd3606786d88467 0x3040ca89ad14dd) (w 0x3041198bfe8183 0x19d2060c19505c6 0x22ec086c1bd021a 0x19841cd42338006)) (q (w 0x30441082331182 0x18243ff81291082 0x1ffa119c0c11042 0x22ea094c8210252) (w 0x95a1cdc3410002 0xaec27a43bb853e 0xfbc1fd89a88577 0x15546278aa0878b))) (q (q (w 0x248426443dd8a9a 0x404e43e593aa 0xf9e2c887c0813b 0x8243e686c5163d) (w 0xd9c2b08a1887d3 0x172442b831687e3 0x245c1668b3905e6 0x87434d869912e6)) (q (w 0x22945bb8bc31026 0x54c45e80c701d6 0x30417287e085e7 0x14c40d184f28183) (w 0xc5e32e8ad685cb 0x16fa07cc0f918d5 0x3f220ac5c30eda 0x15e420bc1bd0642))))) (q (q (q (q (w 0x72624481c88837 0x3242212c16918c1 0xffc431442d84b6 0x108406f82db06b2) (w 0xd6629483691332 0x37a229c0eb1835 0x114a231c421083e 0x7cc1e5446988fe)) (q (w 0x24f448a8203088a 0xd6620f835883e7 0x184c5c68223124d 0xf2e03583128447) (w 0x1941cf804b16d9 0x6f42ea87cd051e 0x255c4cc83cb1096 0x230c22a88d10852))) (q (q (w 0x238429483690892 0x2542025c45910ba 0x230c214804b05d2 0x230a025c44908b2) (w 0x3b412b444585d2 0x17ec02582a1113e 0x14a450e85e708b2 0x3b6383836a8097)) (q (w 0x212a1b5c2a1113d 0x1d441e586a30e2a 0xdac17484c110fa 0x112446185fb1332) (w 0x255c3e6815107de 0x115422c88d10852 0x12c20783ff01da 0x12e2948a1d0bca)))) (q (q (q (w 0x1112076c3190429 0x1c2a1b5c4590892 0x1d441b983cb8d46 0xf2a236c4bf0aca) (w 0x227c06f87330702 0x104421083f10882 0x11fc60d8b33040e 0x6b407585fb08da)) (q (w 0x230c02583690a52 0x255c22a88d10892 0x216a06fc4590852 0x28d2103c1b5037a) (w 0x16dc2a582070406 0x2540a484b507c6 0x184c10284a70f32 0x2dbc21082490236))) (q (q (w 0x202c14788370f1a 0x37c0a681510f9a 0x255c1b5887d01d6 0x12c0d1884b01da) (w 0x112446183690a52 0x10a422c845511a2 0x1d440a88a7a81bf 0x103c3e687150d46)) (q (w 0x12c0d1884b01be 0x255c22a845911a2 0xffc23184690852 0x1912025c0df080a) (w 0x13bc2ef84a90bf6 0x17ec02588f30abe 0x12e22c852906d2 0x37e18681530e31)))))) (q (q (q (q (q (w 0xa3c4a5847b0685 0x1f344058799027a 0xfbc0a681510932 0x21f43098925124e) (w 0x13cc2a5856301be 0x116c1b48999084e 0x234421489570a52 0x12a4479847f08aa)) (q (w 0x6ba06fc04b08b2 0x202c09e828f163a 0xde40a681510f9a 0x1c6c659413d8f32) (w 0x1b440d789150f7e 0xa2c3a2823d07da 0x29045c683090622 0x4f438c8223097e))) (q (q (w 0x61c473889d0b2e 0x1e641eb83790c26 0x54405787cc840b 0x8ac11183eb029a) (w 0x1e641028227185e 0x11fc24c84a706f2 0x234421489570a52 0x12c22488c308aa)) (q (w 0x37c22c84a911e6 0xc340a983f28447 0x37c0c3822312a2 0x255c23f84a911e6) (w 0x116422a88d10852 0xfc423140df8096 0xda42fd8c1b1666 0x1d34260422381be)))) (q (q (q (w 0x88c06382b50dbe 0x54c18683ef07fe 0x2344214895712a2 0x8ae025845908aa) (w 0x306c1cf89150175 0x28e406380550dae 0x14a41b484a30b96 0x54c06f84491186)) (q (w 0x115422c88d112ae 0x10a44a8804b061a 0x82c47040bb8456 0x2ec47980310457) (w 0x10a44ab845b12a2 0x12c22484591186 0x5c408340bb830e 0x1b7c48b86a11272))) (q (q (w 0x31c14a82b30dae 0x255c19483591836 0x12c06f81870852 0x5c605d828b034a) (w 0x22211ec28b0685 0x47409b8c4b07e2 0x16b423b839e8653 0xca410b809904a6)) (q (w 0x57c2ba823d03d6 0x302410a83191016 0xa2c0b8843b113e 0x26640ea8c73034a) (w 0x23cc22488c308aa 0x14a406f80bb12d6 0x26622c85fb06d2 0xc6414a8c2718c9))))) (q (q (q (q (w 0x11ec1d7834282e3 0x20a44708171044e 0xb6c60d80c7035e 0x37c22d80991096) (w 0x61c05d83690a52 0x27220b8c4590096 0x4f455786a30e36 0x10fc241848b0e66)) (q (w 0xffc1cf8373040a 0x104420f83f107ae 0xb460d8b330446 0x5c400d80330356) (w 0x25ac47980991096 0xda42fd81870176 0x227421489570a52 0x230c22a88d111ce))) (q (q (w 0x37c025844908b2 0xa3c21d8b6e805b 0x5443e6880b081e 0x1164468842912ae) (w 0x230a019c0df08aa 0x212c06388e102f2 0x112421489570066 0xb450e8b3310ba)) (q (w 0x116406f83690a52 0xc3411b81068133 0x2644a881530177 0x239c44e842912ae) (w 0x1124461845511a2 0x23cc42e88e10096 0x2ccc06384591716 0xda4294802d143a)))) (q (q (q (w 0x2ec4a8409981be 0x239c44e842912ae 0x1124461845511a2 0x23cc42e88e10096) (w 0x2ccc06384591716 0xda4294802d143a 0x6d418140bb81be 0x3a460481f9020e)) (q (w 0x2ec14582950876 0x1164025842912ae 0xb450e8b33018e 0x75406f83690a52) (w 0xcc43e402d8132 0x255c468802d02a6 0xb6214845908aa 0x1fbc43e81530fe9))) (q (q (w 0x1e54470403388b6 0x146404cc84b0097 0xda405dc39f0eca 0x1124461802d11de) (w 0x1e5442e88e081bf 0xb4477884b035e 0x16aa09ec4491186 0x1ae20b8c915127a)) (q (w 0x15e42f581710dae 0x23dc470860709d6 0x61c1a486670062 0xe6409e828903f2) (w 0x134027847501be 0x252c0a280eb0292 0x118c1f4811f1836 0x2340558065095a))))))))) (q (q (q (q (q (q (q (q (w 0x23bc2fd8999000e 0x12dc019814d005a 0x1fd440581510f9a 0x1124461845b0fde) (w 0x10041c080ba809b 0xda42c38065009a 0x1f340a6802d11de 0x1fbc3fa880b02a2)) (q (w 0x13622488c308b6 0xf8c09980a701bd 0x2dbc5438835023a 0xe8c21c8401012a) (w 0x5340168999009a 0x202c0a887cd0066 0x13622d87ef0fea 0x2c441a83e301bd))) (q (q (w 0x1004019814d1332 0x13421d83a3012a 0x202c0a887cd005a 0x13e22d87ef0fea) (w 0x13c090866f0675 0xe8c2548401012a 0x202c02680dd0876 0x1fd425b81510f9a)) (q (w 0xb44cc814d0066 0x12a019c45b0fde 0xe744618a2d09a6 0x10ec22484a70952) (w 0x1bc0328bf70e9e 0x23bc1b485fb013e 0x1e04477404d805a 0x1f3402a8033005a)))) (q (q (q (w 0x1154468845b0fde 0xc7c516404d809a 0xd8c44f838703b2 0x17ec269851901c2) (w 0x12c016804d06d2 0x1344cc83131096 0x12e586802d11de 0x17ec2f4843704a1)) (q (w 0x1b8443e404f88a6 0x234401688ef0096 0x12e22d87ef08aa 0xb941a783cf145d) (w 0x13c025884b0a62 0x12e026802d06d2 0x1e142f3843904ad 0x95a027c5fb0346))) (q (q (w 0x15ca037c5fb01d6 0xb403781a90952 0xa9450e406f879e 0xdcc358409f8bce) (w 0x130c1ec87cc814f 0x29c1cf83ef0802 0x23bc468847f092e 0x2ee49e8c168157)) (q (w 0x11fc1f784c30e8a 0x23cc47788d111c2 0x374053839e81bb 0x238422488c30156) (w 0x13bc27984d3030e 0xda42fd809f00de 0xcc22d87ef005a 0x212c22a804b009a))))) (q (q (q (q (w 0x1e54477404b809e 0x2384027884b005a 0x12e586804b0a32 0x23bc22480991185) (w 0xf84231404f805a 0xe1c448839f03b2 0x17ec4cc851906aa 0x10842ed802d06d2)) (q (w 0x13c0d1878480df 0x3ac60d8b3300de 0x12e025804d06d2 0x13e08388a30e91) (w 0x134c037cb8f11c1 0x23bc1b485fb145a 0x11fc47987f50066 0x1ba04cc4a7005a))) (q (q (w 0xb447780990a32 0x11fc47987f50066 0x1f34519858680df 0x1d1402788468133) (w 0x10fc39989150d46 0xdbc60d884b0822 0xe1c21d874f01d2 0x146451681d906e6)) (q (w 0x22741b485fb09a6 0x23bc026803311ce 0x230c02588f3005a 0x1fbc3fa806f0892) (w 0x24c446e404d88b6 0x322c3a2409f809e 0x104404f8847074e 0x122c24180e91836)))) (q (q (q (w 0x23cc01988e7113a 0x1124461802d11de 0x23843f787f500de 0x12c22d884b009a) (w 0x10b45ed409f8036 0x1e0c45182350622 0x1d2c351868506b6 0x211c58187510e8e)) (q (w 0x1b0c0df40a78e36 0x2ae027867b0d3e 0xd6c3e8830d0131 0x211c3a887470d8e) (w 0x1c00d809f0156 0x23bc42588e7113a 0x1c6c02688e1005a 0x23cc22d87ef0fea))) (q (q (w 0x1e019804b00de 0x23cc0198483171d 0x238401688ef0fea 0x1414053401b809a) (w 0x1d4425f4099809e 0x227447e8098813f 0x1fd4479803311ce 0x212c025845b0fde)) (q (w 0x134470802d11de 0x96c36940998036 0xad40f382350622 0x33c02d89d50d86) (w 0x13c33d869b0d3e 0x27e421f405b8e36 0x15ec1ba89150ec6 0x211c1d38745014f)))))) (q (q (q (q (q (w 0x10ec3a7803900b6 0x1c00d80990916 0x23cc01988e7113a 0x112446187ef0fea) (w 0x212c025845b00de 0x134470802d11de 0x2ad415681da800f 0xe9c24585530c62)) (q (w 0x1a9c08b401b9606 0x1c4c31781ef05ea 0x6c20c84830c2a 0x2454451804f014e) (w 0x1d1c3a286a31242 0xea200dc18d0ea2 0x185c158854b018e 0x110202dc5fb052e))) (q (q (w 0x16a04cc1b90b8a 0x1d8c04c86d30612 0x1a644ea8921122a 0x6c423804f0d36) (w 0x212c00381870312 0xcc473889d06d2 0xb447788f30096 0x238422d87ef0fea)) (q (w 0x1bc22488c3009a 0xc6433387dc800f 0x248444d887d123a 0xb425b803313aa) (w 0x1fbc3fa804b11e6 0x31c003853108b6 0x2a3c03783691666 0x31c22d87ef0066)))) (q (q (q (w 0x1c0c387851666 0x18da003c06f06d2 0x28e425186df019e 0x74323401b8e36) (w 0xb7a00ec6a10e9a 0x24e416782b30476 0xc4400e86eb0dbe 0xa5438d801b0612)) (q (w 0x1b94063897e8037 0x70c20882cf1836 0x1c14a801b0922 0x239c44e802d11de) (w 0x1fd402588f30066 0x134470845b0fde 0x202c03784491186 0x16aa00dc4a9000f))) (q (q (w 0x7648a893d0af2 0xcc026c1070d32 0xc4470802d11de 0x1c02584491186) (w 0x1a5a027c45b0fde 0x29345ad87b114c6 0x5c42208b7b0e8a 0x104402dc6870af2)) (q (w 0x6c02780c71836 0xcc473889d0852 0xb447787f50c4e 0x1c025803111c2) (w 0x1124461845b0fde 0xc620084ac8037 0x1ca2019ca8b1271 0x39c09d404b8f4e))))) (q (q (q (q (w 0x444425404f80fa 0x26631080c280df 0x1154225845f1381 0x2ae170806e814f) (w 0x3763cc800318d9 0x190206fc6251545 0x4da074c63f05f6 0x12a447b811d183e)) (q (w 0xe4c27841118c42 0x24f4366411789ee 0x123a090c5790ec6 0x8209ec6d30e82) (w 0x23a410f402181a6 0x9644b9890d0e46 0x171c2e4829704d6 0x1d9c3398b5f0d36))) (q (q (w 0x17401a818f01a6 0x229431389ed02a2 0x61409086bc828b 0x184452041218642) (w 0x19545f08ae908fe 0xe6c0c381211182 0x27744d981530006 0x177c31f41218642)) (q (w 0x157c293865509e2 0x6164df898102f3 0x23042bc8415082d 0x1f820c4c0031176) (w 0x41c0c6c9dd05ee 0x22dc4ee87e102a6 0x634024868308be 0x142c177418d8caa)))) (q (q (q (w 0x17b40018179077a 0x63445c41798caa 0x5e60ea853302f2 0x22dc4ee81850fc1) (w 0x6160bc81d508be 0x1f8401a802d0241 0x6f422f88b713ba 0x61400188bb02f2)) (q (w 0x116434088a48243 0x22dc4ee87e102f3 0xc84179418588be 0x61407882b7062a) (w 0x48403785350caa 0x117c45b89dd0fc2 0x48404b886e8243 0xc6430d40978b2e))) (q (q (w 0x8cc18a812f0afa 0x1f84296860f037a 0x22ec04b88c113ba 0x3042f686590006) (w 0x2ebc31086348243 0x4840a287c502da 0x27743f084a90956 0x22dc32c806f012e)) (q (w 0x30441085ed05d6 0x48454982408243 0x30432c85ed1042 0x21bc0de81888243) (w 0xc45d806f0242 0x14e415b4121812e 0x68c17e412f8242 0x3c404b812f057e))))))) (q (q (q (q (q (q (w 0xa4c108412f8242 0x23042bc82f304a2 0xc8407880031176 0x25c0908657116e) (w 0x21bc4ee87e10bda 0x48204bc12f0cb2 0x48606086590252 0x25c090818510dd)) (q (w 0x4860ff806e812f 0x1ba094c9bf04a1 0x38c1ab412f8346 0x3960d680e4828b) (w 0xd2c1a3829f05fd 0x92c0b581450616 0x61629f809c828b 0x92c21e831f1381))) (q (q (w 0x58c034418993ba 0xa2c5fa40698496 0x5fc125819d00ce 0xdc4061406786ae) (w 0x2fd41a38667112e 0x58c0d380e51296 0xd5c0bf80670496 0x3cc09640678312)) (q (w 0x19e125806700d2 0x2bfc1e880450111 0x82416c8133005e 0x92c0a2818105aa) (w 0x199a017c16b06ae 0x1ff2022c02f08ca 0x92c0228001063e 0x198c405400193ba)))) (q (q (q (w 0x202a000c001005e 0x1194033402f8f1e 0x193a000c00108c2 0x1a630980459866) (w 0x1a418c810f0685 0x92c145845b0ffa 0x4232806713ba 0x108c07f807280d3)) (q (w 0x92c44b829f0616 0x1ce0bf89dd087a 0x1cc1a183190089 0x184c12589dd02d6) (w 0x11422d87fc808b 0x1194033835700d2 0x116c4e040458002 0x10f423280451406))) (q (q (w 0xa7c017404593ba 0x5cc33284250302 0xd5c0bf8001008a 0x1ba000c0e30496) (w 0x1fec037402f83f6 0x19e0738256808b 0x22ea034c7f91271 0x54c3e340738006)) (q (w 0x5543f140e38f6a 0x36c09a40e5829e 0x116441840f38236 0x2740c1875281ff) (w 0x1fca07fc0ff0e72 0x1d0c3a780ff010a 0xec410580dc821f 0x1cfc07f83ab076e))))) (q (q (q (q (w 0x251a06ec9cf021e 0xeac1db80dd0306 0x3763a180ff0762 0x1de207fc53700dd) (w 0xa8c091410f889a 0x4b613682a08247 0x272071c0e501c5 0x5942ba40e594b6)) (q (w 0x516365809c8267 0x2720a7c351006d 0x18a404e415587fa 0x5ce13c82ba82c7) (w 0x1dda0bfc5850381 0x57c41a41818642 0x62618683e48307 0x2720c6c53b07b9))) (q (q (w 0x57c27c415982b2 0x6962a781ce8347 0x1ba0d3c27f00dd 0xa0c03741ab8502) (w 0x6760ce806e835f 0x1ba0dcc27300dd 0xa2c03741bf8512 0x70e297806e8383)) (q (w 0x1ba0e7c53900dd 0x14c403741d98a56 0x79e292806e83b7 0x1ba0f5c2e300dd) (w 0xa3403741f9850a 0x7a60f4806e83f7 0x1ba0ffc27700dd 0x7c4037420584ea)))) (q (q (q (w 0x1de03b806e83e3 0x1ba03cc07900dd 0x18c037406d80da 0x1ae035806e80c7) (w 0x1ba0d0c1a100dd 0x72c03741c7838e 0x67e0cf806e8397 0x1ba03ac07500dd)) (q (w 0x7dc03740f181e2 0x7d60fa806e83ef 0x742037c1fd00dd 0x7540d841d183aa) (w 0x7560ea82ec8363 0x16a0fecb470419 0x252c0d1405b813a 0x3fc03b8b4c841b))) (q (q (w 0x87e232889e8423 0x1c44d8805f0e7d 0x43c10f875701ba 0x82c39f40dd913e) (w 0xc3aa807100be 0x1c644f8977113e 0x33c084801f0565 0x4261c58446803f)) (q (w 0x13c41b385d91612 0x1734084410f89e6 0xdb4379810f1612 0xd12084c4f306ce) (w 0xc197410f83f2 0x6bc0ff8216843f 0x88e3f589b483ff 0x89e3d8876b098d)))))) (q (q (q (q (q (w 0x2a2a119c30d1779 0xa4c14f82cd150e 0x2cc02080ae846b 0x2be075825c8083) (w 0x8de06482990565 0x1c20d7c1af0241 0x52c08d811d0b1e 0x15e44914147828e)) (q (w 0x8f623288d08477 0xb2a120c3091105 0x92e12f8b51063a 0x10c10b819d0241) (w 0x5d43ad4043838e 0x5be0b7834882eb 0x1c2021c04303ed 0x3600b8013001a))) (q (q (w 0x67c03f81ab0461 0x8a411681208027 0x8a638783a6802f 0x2c404080910959) (w 0x25400640418082 0x4e2b680128123 0x1c20d7c19d035d 0x2e00a800b0022)) (q (w 0x6fc58c804101b9 0x4420380308023 0x560df85d28023 0x93a018c23d0fc5) (w 0x6ac05940dd853e 0x1f12059c15d00fe 0x271c07b422d9596 0x26ec12b40f78e9e)))) (q (q (q (w 0x2c07b423d81ce 0x94e1bf838481ef 0x96608180231785 0x5740bb80910161) (w 0x14f4518409183f6 0x18ec08a40b18a82 0x5ac055834282ef 0x5ae38484328157)) (q (w 0x97e15887b90565 0x1fba139c0291321 0x27743f7427588a2 0x113c21e868104ef) (w 0xa062f183d284ff 0x27dc15a8b3d04e5 0x2443e6427393aa 0x2842048c37917ee))) (q (q (w 0x9fc59642838d46 0x9fc21e8048850b 0x942a4427f850a 0x28e4119831b04ca) (w 0x1a1419983370cfa 0xa5418687010dda 0x208c217800c804b 0x8fc0e842338abe)) (q (w 0x9fc22588d083a3 0x122443f4265889e 0x9ea13fc86d10e2 0x2c121815f1296) (w 0x484031815684f7 0x26b40c3801503ee 0xc444de4063837e 0xa165de824102af))))) (q (q (q (q (w 0x1554394821b0f39 0x57c19583488437 0x252c58481468513 0x24c09182168517) (w 0x130414187508127 0xf1405980928507 0x1f345fb81bf16de 0x2c0af83ef07f6)) (q (w 0x20403f828a8127 0x2407a811b026e 0x5443e68bf70022 0x57c05c80930506) (w 0x21f423f80099016 0x2c46888ef04ca 0x113c22487ef1166 0xcfc03e80ee8023))) (q (q (w 0xd0c107812310d6 0x206005815f1762 0x4fc077802b07d1 0xcfc03f81370236) (w 0x1f34040832b1296 0x1204405815f1036 0x22cc3f780d308fe 0x23bc008800b10fa)) (q (w 0x113c468844904ca 0x90c106827a8023 0x443f5880b0016 0x994227887d08fe) (w 0x260c00789048023 0x1d14490893d0e52 0x20a007c6130e8e 0x4622788d10022)))) (q (q (q (w 0x922015c3111705 0x112c008408382be 0x3be2c085688023 0x16e2008c4510021) (w 0x52c379807d00da 0x1b60df815f012a 0x23ba091c0d3104d 0x22cc468800b0012)) (q (w 0xfa2004c7ef0892 0x254036894b00ee 0x12cc09181510f9a 0x44405815f0126) (w 0x234422488b311de 0x2c0048b7d0fde 0x8c42a58aaa8013 0x31ac0cf807f127a))) (q (q (w 0x6fc1a483191296 0x23645f281510f9a 0x112445980d30392 0x23bc00888e10af2) (w 0x1b6005880b02be 0x2fdc0df80b3130d 0x841f783fb0f9a 0x86005880b02be)) (q (w 0x17940a18141088d 0xe0c5fb8bd30152 0x252c1e0807f03ce 0x5443e681bf0692) (w 0x181422488b30042 0x199c405815f00da 0x2344477800911e6 0x1652004c00b0fde)))))))) (q (q (q (q (q (q (w 0x252c2b380ff03c2 0x2e414483490f32 0xcb43f581c102be 0x202c005800913b2) (w 0x129c24c800c8043 0x23cc47f88d080db 0x25a2054c4491166 0x12c408f80b301ea)) (q (w 0x2445fb840f16de 0x1fbc05481510f9a 0x8400481c111a2 0x2a9a004c00b02be) (w 0x202a010c3090622 0x1a0445940098012 0x2443e87ef0892 0x1c94620400991a2))) (q (q (w 0x1cda054c9d512e6 0x25420081830cde 0x5b43cc8b090902 0x202059c00b0172) (w 0x12ac203824d0902 0x2c3e6816d0166 0x22cc069803f1016 0x112446888ef0022)) (q (w 0x2063f7800910fa 0x202c00584810e3d 0xfc3e680810cce 0x23bc00888b301a6) (w 0x2443e844911a2 0x23f450840818fde 0x22cc00888d102a6 0x20604087ef0892)))) (q (q (q (w 0xc5a019c4810065 0x2ce005815f0902 0x18ac2e4834d03c5 0x25cc4908431086a) (w 0x21f207ac0d313aa 0x4407a86e50066 0x23cc30985970fde 0x21f4147815f0166)) (q (w 0x1b9401940f58f9a 0x3d43f780d30152 0x23fc0a887cd051e 0x2cc47988650622) (w 0x204004801102be 0x1fbc22488b311a2 0x422019c80b10fa 0x17242088abd030e))) (q (q (w 0x444ea89730862 0x1a6c50840b381a6 0x157c05940f582a6 0x3d405488d90a52) (w 0x444d888f301a6 0x112445980331016 0x2446887ef0102 0x2c10b40098896)) (q (w 0xce005894a8023 0x225a040c00b150d 0x2c1be40a98016 0x3d60058b7e8167) (w 0x258a042c00b0109 0x2c19c411f8016 0x4de00588168247 0x60a09fc00b0555))))) (q (q (q (q (w 0x2c0d141418016 0x6600580188287 0x51a0b6c00b138d 0x2c11a41478016) (w 0x67e00581fe8307 0xd1a005c00b0085 0x114400440438066 0x57c0d380428013)) (q (w 0xa40bd404394fe 0x2622780088053 0x5ee45589b111c5 0x16f20d1cb270429) (w 0x78e30984830916 0x124c1e383c309c1 0x2f9c3d641ff8d2e 0x133c30c846b0e76))) (q (q (w 0x239c44e81fe841b 0x15e400488c3013a 0x293447a41ff899e 0xdd406f82270b82) (w 0x83c10681fe841f 0x6c46c80091186 0x238400488f31382 0x2446188f3054e)) (q (w 0x1f340df81a283ff 0x3c4058bf302be 0x12dc241848b0cce 0x2446188e7113a) (w 0x12a007c8ef0c4e 0x2d9c1428b830d0a 0x12e0698613187e 0x1a14120821b1379)))) (q (q (q (w 0x12a0d1c7ed0f4e 0x1c459848d090a 0x239c00488c30c4e 0xdd41da404b913a) (w 0x22cc209804b037f 0x189c00488c3000e 0xefc270404b8c26 0x5fc0d1420d8786)) (q (w 0x239c44e86c901a6 0x1534267820d0c26 0xdd406f41a38af2 0xaa439a40df8c26) (w 0x1cec09287ad121a 0x133c06f81a308d6 0x230c02588d90a9a 0x2f7a025c6130012))) (q (q (w 0x184c14a8b670056 0x2abc0be841301a6 0x22cc26b88e7113a 0x244618627000e) (w 0x1ebc51084408057 0x1234015857f1306 0x230c00388b30826 0xae47786270012)) (q (w 0x2e0c49c86e71319 0x184184831101de 0x167c24680d30c26 0x23642a688e7113a) (w 0x241c09e406191de 0x1a144908a21083a 0x1eb43d78327064a 0x15fc4c180690f66)))))) (q (q (q (q (w 0xac46c80610742 0x184c00488c311ce 0x7fc43e800f0096 0x223a015c7ef11de) (w 0x3c468802b090a 0x23bc0ff887d0fde 0x1c3dd88b2801f 0xae31380091186)) (q (w 0xc2418881e30fe9 0x2274473854d0f56 0x32b412d84b88097 0x12c45980d301de) (w 0xc242a688e7113a 0x1362025c7ab0622 0x2434391842b0c06 0x1a4c3d6893d0e0a))) (q (q (w 0xe842bf87311306 0x1eac18483110096 0x3c01588d90a9a 0x1fbc47381ff0c26) (w 0x56c470400f91de 0x2446188f3054e 0x223434587a68057 0xc34313800711b2)) (q (w 0x64c39588dc8097 0xa642a3831d04e6 0xc1415882b50452 0x104c069830d0476) (w 0x1102030c3a70d9e 0x34c0c480698e56 0x22cc00488c30826 0x265419840df8fde)))) (q (w 0x2f7c14b8229120a 0x15342aa817d063a 0x2de4367806101be 0x34c209848d090a) (w 0x239c44e804b1166 0x24461830d0c26 0x23bc007802b0fde 0x97))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953264180),(1,2040039),(2,139104396026049),(3,138555109974229),(4,1761333),(5,574460400068223070638363279400),(6,14631420108),(7,9150666008039631880245),(8,12483674284),(9,1139536611417137192),(10,869299194036363304),(11,8744801627218558124072),(12,1121528811319918751),(13,16644874453),(14,227056735281239),(15,11364455386441161318405),(16,14610384314609596538926),(17,14942245541958624911366),(18,589389830986674317663465021281771425366041),(19,3689691126248151072774),(20,6247705145133938900292068507426841),(21,9150269675880602673205),(22,16175112405),(23,8560118003803140194344),(24,15033171992),(25,106115691282591),(26,8412152194057900466201),(27,140754468642868),(29,10367579129515149041681),(30,15348082927576656674823),(31,34155733486817281222803473),(32,594277112988789785409853915271),(33,1153027619828260904),(34,8892199939422297325608),(36,16710811732),(37,9150666008039631994933),(38,4169428079250881323028),(39,990879888683606068),(40,139104328851662),(41,7305658338148367868039),(43,1261025489527644167),(44,986394431937740940),(45,2515298597342020314475441773101088),(47,16711688304),(48,11419241678048235239229715412050531309771534278681),(49,51179983926258063825461147698253332505),(51,1098976176620216372),(52,27918000210),(53,9195020328),(54,14832804046),(55,8560118009300832550952),(56,9798992004),(57,136903559790678),(58,9195003944),(59,9731907624),(60,10268778536),(64,106115355779217),(65,990909028963180691),(66,1139543211171651743),(67,74961518311336082767339668),(72,9150670547927571955728),(73,626472620400377873029344665640),(75,139104932773974),(76,1139516821147476020),(77,563003285909782560),(78,8322211925),(79,237501021913120),(83,2072801),(84,132504104681649),(85,869299193499557928),(86,7674638250120938897544),(87,117110337732660),(88,25636462657),(89,119861197504711),(91,563003285909807136),(92,139102919516319),(93,227057540669543),(94,114859316620756203868667949),(95,391858250913751047),(96,1121513967912951894),(97,1126006022265364532),(98,132506654990502),(107,16913473660),(108,4169401060404111065105),(109,10000425012),(110,1098981125764972596),(112,1044961022799028276),(113,1008889889078911009),(114,436896998315573313),(115,10000310324),(116,77380587633871627583520940),(117,14295408692),(118,12818817111),(120,136901613223976),(121,990879889623244852),(122,9335151509363248971948),(123,609139043068906731107169484932),(124,4612194981816908103740),(126,549499634591449126),(127,16175145000),(129,67),(130,529902414494705247877689942041),(132,614089594669226572198767263903),(134,62129319616553),(135,9445602264932789157928),(136,76473413554718501464440991),(137,463926290513469465),(138,9335137996365948010660),(139,9003074083391570321572),(140,8781690632659352674449),(143,7121240437007173427342),(144,8560118009300698333224),(145,5192893615759947253175826593030303),(146,563012082741321788),(147,136896714539072),(148,1139511872741081140),(149,22951977047),(150,117108995416116),(151,125905154768936),(152,66800826099900788803485832),(153,1085473623739867271),(155,1153054008711512223),(156,66498963728517734570541196),(159,8892321541560777040020),(160,8191223660772573978766),(161,9445836480152100913311),(162,1878068120661958733),(163,67102393526067036335292548),(167,139104932765748),(170,4169401057656674099225),(171,20771337592410081520240228794521526318),(172,53332153114656),(176,1153045214363517087),(177,508962289740341333),(179,8301967182756440096913),(181,1002834194205556931943454638084),(182,118210855846020),(183,1153045212618539184),(184,27716862039),(185,70126147029240944149037108),(186,9445746381771072970897),(187,626471413245792532077395804324),(188,75263527914370661030993945),(189,623991300856338407472222347289),(191,67077122334767),(192,436896996973314073),(193,93698872292106961392115764),(194,1531277205459083332),(198,309519165997400627436425879556),(202,136902151184436),(204,9335174030108284944436),(205,10773348927599370608644),(206,95118829191208),(207,132503634845736),(208,90718635196456),(210,911231467481404650877782196265),(211,106114751766568),(212,125905692565556),(213,97318390079528),(214,125905155432500),(215,72846340749789057327202344),(216,1026915284114505769),(217,16712081601),(220,106114751782952),(223,4501514517373711433807),(224,132504104607784),(225,136904835899432),(226,7707625171273715408989293098991662),(227,96218475716648),(228,4612194981816908390485),(229,127004801294376),(230,136904230830166),(231,16712015912),(232,126455716831273),(233,16107708528),(234,1116998273120534569),(235,563012082741321769),(236,132506789388328),(237,15638241320),(240,1153054011261837488),(242,10920981420936486133777),(243,15638257704),(244,97317987590184),(245,136902151184424),(246,4612194981816639914064),(247,22951944211),(248,128104984256552),(249,227054989934596),(250,6789194543930004275240),(251,8560118009300832780328),(252,106115287646248),(253,132503030603816),(254,115457027864582366089986092),(257,27716673574),(258,97318524297256),(259,9150657044827888492583),(261,6912925761),(263,508963389520404559),(264,1085476375001964584),(265,111234309995293603084910637),(266,8389320766),(271,16710942744),(273,1139543212245614656),(277,136354877595713),(278,871574470501428349508562632729),(279,138554371768461),(281,9335151512112766689486),(283,1387137824704372755),(285,169882936025191),(286,9003001997755556077620),(291,9445818460806594437293),(292,990909026748588179),(293,122112945239820544485171238),(295,1098979476094877748),(296,1098979476094746676),(297,8855468580859315888180),(299,1098976176620339252),(300,122414069849558378749304838),(302,101166076821556),(303,6247289199093352951668953269518356),(304,720663361419837492),(307,2398355975300804935697),(310,16443416628),(311,123615026459538941398024208),(314,16644759576),(315,16643702808),(316,16443547700),(319,9298167936027263213632),(320,139104060407987),(328,210015110438991),(333,11437458741348236861444),(335,12550823988),(339,1139537709519003701),(343,1153060609606778932),(348,124806919127092),(350,118208171499572),(351,77380587620358628872486964),(352,9445872497402301284404),(353,123709890871443),(354,1121502422033924148),(355,163285060870185),(361,1116971878934913049),(363,1031425481684066356),(366,140754468692020),(371,7382687809),(372,8389320769),(376,4612100397427566575668),(380,58488547095799759426026121008758931488),(384,8264825944947502260245),(387,8782592875430665097676256128008217),(399,139102516609076),(401,139100570148916),(416,14227914836),(425,224307217989731),(431,37783433377473435775156301),(432,1139548706783264820),(433,117110337593396),(434,1265564827444174880),(444,136355616866513),(445,1031422182813761588),(447,131951395651636),(452,1085494519158989007),(454,16912449560),(455,1085494519158644788),(456,115154353777909426801123369),(458,9335174032859749425204),(461,1139537163924963430),(466,563003285440045081),(467,15053020595190753755202),(470,7637744768021773295752),(474,4501514517373711433798),(476,74357793388417197140197542),(477,1098981124422664244),(484,8276163990502839726534314276036674),(486,136902083084312),(490,139103590523025),(495,170427859460137),(499,1080990919531618510),(504,1099010815599329485),(508,623994323171112632275012427829),(513,72845418376549429549342860),(516,414379000178581529),(525,549501283858915369),(535,139104597410011),(546,136353804165185),(558,563006582632652841),(563,227064722284631),(567,3129403),(574,2891838),(576,1116994422614433833),(586,131956496638158),(593,270245116848054292),(606,34156213174254881670037540),(613,1843224),(616,222108194734179),(618,138555176222816),(622,4612194978517433884692),(628,633893309312739967149812801637),(638,1540292102368976935),(639,105009199620149),(649,508960088569397265),(685,1139533865390080096),(717,34156139261143708042731537),(722,60479716868155),(730,462804790350093481308189430282135533568004),(733,6912925703),(743,16107044928),(760,1711436585126035507),(773,47834460569638),(796,1117016417612955807),(803,58488567395543243858251839327531220996),(804,13577312605488041173069),(808,210014304854078),(823,7674638263316085088398),(824,1769950938648330244),(827,15385147574503101579341),(828,1823994134176776196),(834,3547445),(835,4169428084752130891808),(840,3547409),(846,3449113),(849,3547417),(854,37783433354950489970221076),(857,3252517),(861,15089819494548301324294),(864,2892073),(866,1116998822943662096),(867,3547433),(872,1819512527466643500),(877,4612100396326712680473),(883,3137847),(886,3547447),(887,25636610095),(889,1117010915759415428),(894,51509735027119074660946957828498800644),(896,3547457),(897,67103020796430335752749201),(902,1544803399852851260),(904,123709890871429),(906,1261061224729354257),(907,138554573168781),(908,563003285909766176),(912,58033051464417626089234457),(918,563012083076882480),(919,5839003701),(922,1878068121400131634),(925,210014305050715),(932,15089733919008555704326),(934,3514721),(941,9445602264932588716177),(942,3449189),(954,8052426126979195745341622257598505),(961,3481969),(963,202866405638224),(965,8376944688194368188018378387767378),(966,986405427121217684),(969,107605761626495690282967060),(970,62129319895081),(971,136902083264576),(972,136354073264332),(980,549501284194771024),(981,4612194980714644938793),(987,12953329680),(991,188023401275399),(992,130857387729111),(997,53330676416537),(999,112710613344391),(1010,136903425425432),(1013,141304224686144),(1016,4169464113547471888416),(1027,262463237744544753136515039236),(1028,3925084980185476497832361012339828235668865028),(1031,508960086958481425),(1032,209464347910182),(1034,477416199211614252),(1036,136354543149262),(1037,4169401032363879858193),(1046,8191210155471317229710),(1054,138552828133500),(1063,436896998315434009),(1067,12544348973407935283220),(1074,4612122914324513988633),(1084,549499633517871174),(1094,1711436585461653564),(1105,1261030437799796743),(1111,134702926618783),(1119,14647097636781151133702),(1138,135802438246559),(1142,3763487110841554223108),(1155,22951944277),(1162,3383639),(1163,3383607),(1164,279244069765586952),(1168,3416445),(1169,20737663086),(1171,4612235516962065317920),(1172,4612235513113774497824),(1178,2809918),(1182,3383679),(1183,3137917),(1185,101715093749800),(1188,76473708756679523212951744),(1190,68009752068149049088393352),(1193,1253460),(1195,688152),(1198,786456),(1200,136350247157824),(1202,4501514517374382506016),(1207,50583374045204),(1209,3416405),(1210,743181909782331525),(1217,25636610158),(1218,3449173),(1225,563012082741207125),(1230,391859898503299080),(1234,175926222913568),(1240,4612122914324849532953),(1241,1139528367697231896),(1243,140754468831411),(1246,262470492037476332793191841836),(1247,16980549684),(1248,139104865665236),(1254,14020088513050473963612),(1256,210014305050686),(1259,140754468700371),(1260,139104395829441),(1262,1253462),(1263,136352327770199),(1266,3514709),(1273,1261054627659587589),(1278,549501283858890793),(1286,139104396026081),(1287,208915598639164),(1289,292761466791313440),(1296,3449175),(1299,67074370453542),(1305,88521356869648),(1316,3121495),(1318,3514711),(1319,47834259144742),(1323,210014909112423),(1335,136903559659604),(1340,1153045212618490032),(1342,40546159957512829663711936759556907028),(1348,4612194981816907989030),(1352,1787965337157812228),(1356,563000535318757408),(1358,1585320401322909721),(1363,1783483730447679532),(1366,1657386792527913008),(1367,14610298737421724516418),(1374,11363577184513824161817),(1376,3383361),(1378,1914091971422290000),(1380,1603336999258267693),(1381,12987016787981905371153),(1386,3394583760613008416788),(1389,14020088513050473963580),(1405,8781650092015765151889),(1412,1117015317564457119),(1416,436899197338763296),(1418,20804255763),(1420,936845490254913669),(1426,32038895677780574549164076),(1428,208915598762076),(1430,16644759636),(1432,1711436585461653596),(1435,11252991316006586122306),(1439,10330559509787811454981),(1453,193520556679200),(1463,9150521906050125414545),(1464,3579082728200118468628),(1465,14610330271413866733609),(1468,119688268305299409180672066),(1470,139104865722574),(1472,9445818439365110784145),(1473,32039854985043497655459884),(1478,549499634189041696),(1481,75263528040477499320705049),(1493,12544200348022960726041),(1499,563003285842878496),(1526,563010433071095840),(1538,27716673598),(1543,28790415445),(1546,40546159957512829663820024801894563925),(1547,210015110439015),(1565,1860157077789138982),(1567,67077121941551),(1576,19932045350),(1581,269902968419197943425664540733),(1582,1711436585126027349),(1622,2535563671855448907461402672087084),(1631,5839167553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x236400389071165 0x1ebc4908a2115b6 0x12c2bf89830f5a 0xac313830d0c26) (w 0x2446188ef001e 0x1d2436b825e801f 0x170c2dd8327003a 0x239c44e8a5713a2)) (q (w 0xad2025c0091186 0x7bc3a48a91032e 0x1ebc3428a210f7e 0x230c44e804b0f66) (w 0x1d64564404b8012 0x27442678b83003a 0x37e10788e7113a 0x1d3425d80931015))) (q (q (w 0x29c46880df0f62 0x12c3ca88f310fa 0x239c44e8aaf074e 0x270400d88d9041e) (w 0x12e00488c311e6 0x37e1fb87870c91 0xfbc124808116dd 0x1f3425d84a90222)) (q (w 0x5340a8880b0e9a 0x186439d8b8d0f62 0x29c46888ef0af2 0x236406f804b0036) (w 0x21f405388d10036 0x15e44e0800f0fde 0x230c47982a711c2 0x23ba025c8ef0012)))) (q (q (q (w 0x230a015c04b0056 0x37e004804b88ce 0x1c46c89cd0f36 0x1eac0f386130c4e) (w 0x3be313800711b2 0x446188829103f9 0x27343cd893d01de 0x189c44e800711b2)) (q (w 0x44431740ef8c26 0x1c744f2893d0f4a 0x22cc06984130862 0x230c3f7889d01de) (w 0x184c477800f0012 0x37a077c8e10056 0x18ac3cd80df83ce 0x3c30988ef0aa6))) (q (q (w 0x236447787ab0056 0x4f60158627000e 0x33c2e2803d1521 0x1e4c271823716e6) (w 0xc2406f818f034a 0x227400388d9027a 0x2446187ef11ce 0x1a1449088e10c4e)) (q (w 0x1e843ae879b0f4e 0x154c31587a30f06 0xac30988ef01de 0x34c356403d801e) (w 0x3bc2a9803d1166 0x3c3f780091186 0xf6015861311de 0x230c3cd89150255))))) (q (q (q (q (w 0x2eac45940df8012 0x236406f89cc81df 0x37e3098627000e 0xf406f84091165) (w 0x3c00488c30fde 0x1e6a01ec8ef0056 0x24f408840bb8176 0x34c20984310e3a)) (q (w 0x23642a980071166 0x2ec598862f0c56 0x184c31387ef113a 0x230c007802b007a) (w 0x3ba05dc8ef0012 0x248459888d9000e 0x106439d87ad12e6 0x230c3f7803d0176))) (q (q (w 0xac313800f0012 0x120409b400791de 0x2edc4948156801f 0xf5c04881510946) (w 0x1c473889d0766 0xae00488c30fde 0x24a418883651379 0x184c2518107176e)) (q (w 0xf610a8325064e 0x1f34207808316dd 0xac036803d02a2 0x23640e088e7113a) (w 0xc941938613005a 0x1c04288f3042a 0x20e3f780091186 0x19e43758a4d0f7d)))) (q (q (q (w 0x1b5c05e86d10dfa 0x33c06481f30f36 0xc941938613052a 0x227404180bb842a) (w 0x1fbc00488c311ce 0x1c04288f311c2 0x44c46c408390fa 0x213c459802d0106)) (q (w 0x2446187ef000e 0x19941a4408391c2 0x22cc27f80070382 0x3c00488c308aa) (w 0x20c46889610cca 0x2dba007c87d000e 0x1b43e68249081e 0x227401e802b02a2))) (q (q (w 0x22cc01688d911ce 0xc9c3098007109e 0x244618215064a 0x54402b402b8fde) (w 0xf43c68090807b 0xac06380c90cf2 0x1b5c00f80bd0da2 0xc94233879b0d32)) (q (w 0x7043098215064e 0x147c14a88e7113a 0x57c003884f1166 0x230c3f782a711e6) (w 0xa3c1a1401f8012 0xc6434c87150f9a 0x7c240821508ce 0x1c28f87ef02be)))))) (q (q (q (q (q (w 0x2446182a711e6 0x5bc1238032803f 0x12040e081e10f32 0x102c3328161026e) (w 0x3c28f801f11a2 0x42003c87d000e 0x16dc2c4858b010e 0x4ec1bc811d045e)) (q (w 0xb428f878d026a 0x1e003880a801f 0x7e20781fb16dd 0x23cc153822b000d) (w 0x1112015c0091186 0x1e003802b0012 0x80c0f7846f100d 0x1a015c915127a))) (q (q (w 0x23cc4e0802d88b6 0x69c008403d8012 0x1224386890680af 0x230c003861312a6) (w 0xf7a041c03d0012 0x51a042c6ef0dce 0x250c02140878066 0x137405f88be8123)) (q (w 0x2a9c4a982950826 0x22743338091010a 0x230c47784b711ce 0x189c003887d0012) (w 0x20c01e83110612 0x6d451340919016 0x3fc055806f0632 0x2444a181c100f2)))) (q (q (q (w 0xf4309800710fa 0x1dd44594079852a 0x2a9c14a889d005a 0x244618079010a) (w 0xf418488e70622 0x24461872f0106 0x23442308006805b 0x23408f4007805a)) (q (w 0xf605388f2805b 0x1f8203cc4650fd1 0x8ec158408393ba 0x117c0034085852a) (w 0x25e04b88c48123 0x1a055c0431009 0x10c3fe40bd88b2 0x22d4436865903d6))) (q (q (w 0x1c04b809d017a 0x1e541cd40bf8012 0x2f445a80df8006 0x1c04b809d017e) (w 0x3205fc5cf0012 0xbe425f40ef8802 0x7402d87450832 0xe6c44088ad0d0e)) (q (w 0x25c04e88b50006 0x2fc0a98009000e 0x25c04e80bd114e 0x26ca02dc009000e) (w 0x25c04e88b512a6 0x2f402d80070012 0xc10588de80b7 0x16c0048097017e))))) (q (q (q (q (w 0x1c202dc091000e 0x191a03ac07500d6 0x1d4406780c90f7e 0xc3401284a30e66) (w 0x554455402582a6 0x32608288b6817f 0x8b2067c17b1191 0x25cc342874700c6)) (q (w 0x2406080030e4e 0x1acc0144063800e 0x30fc4918021157a 0xc45d88bd0af2) (w 0x219414a8009000e 0x215c21a85c10392 0x34c00188bb00c6 0x16c05e88a50912))) (q (q (w 0x1c0e780070012 0x22dc45d886f021a 0x8600380030012 0x1f0a014c003017d) (w 0x13418c8151002a 0x21b40f58029042a 0x220445680290176 0x16c05e800702aa)) (q (w 0x1e5445540158042 0x1c00a81550006 0x32b200ac021017a 0xa63098413037e) (w 0x30fc184831112de 0x232c4448613010a 0xc46481010602 0x1c0108015114e)))) (q (q (q (w 0x16d200ac0bd00b6 0xddc4b989211662 0x7b41da87ad07ee 0x6fc4c180cd01aa) (w 0x104c309857909ba 0x1f9403c821f0912 0x40c0048083017a 0x86018800700b6)) (q (w 0x22040124015802a 0xc31380cf115a 0x26c405e80090192 0x96003805b002a) (w 0x104c30981bf00c1 0x229c36d8485091a 0x33c01288891196 0x1c00180090192))) (q (q (w 0x16c00a80bd0c4e 0x862e780158042 0xfe4012c465000d 0x16c31388cf0042) (w 0x560488015017a 0x21bc06080190ffd 0x6600380150012 0x2400c8179000d)) (q (w 0x8422b88b68043 0x8600488a5000e 0x25c00c845f0191 0x842148009000e) (w 0x5c427e82028033 0x165c0934021922a 0x52026c007002a 0x21c202dc0070366))))))) (q (q (q (q (q (q (w 0x16c00c809d0e42 0x643978091009a 0x160c1ba88788033 0x16e00c8956809b) (w 0xc3f3845d0fb1 0x612030c019000e 0x1e84108898506ba 0x564507837301c6)) (q (w 0xc34018848901ca 0x542cb805f0fb2 0x20c02d809d000e 0x1c22f80090032) (w 0x20c02d809d00c2 0x542cb805f0012 0x1e0128019000e 0x15a004c0a71169))) (q (q (w 0x199409b40158372 0x2600488a68033 0x3ba012c1e10019 0x12cc0a54057880e) (w 0x16e3e083e707d6 0x1862fa83890465 0x54413583fb0149 0x2c64038406380ba)) (q (w 0x1e60b2828f0266 0x2c6403880650081 0x21602b80810083 0x10203cc40f00f1) (w 0x7e4057404180ae 0x2be0dc80108123 0xda05dc007006d 0xde003832d0fd6)))) (q (q (q (w 0x25a05ec20b11c5 0x116c3f740bf8416 0x3261dd80108183 0x242066c2b909e1) (w 0x116400d4091800e 0x33e48b8c3a8037 0x34e3f7800110f9 0x4bc13c80170199)) (q (w 0x32fc4594017800e 0x34c13b801b019b 0x19405640d3800e 0x3425980f6815b) (w 0xb042eb856b01ce 0x2e4157894913ae 0x322006c007057a 0x2541d68131048a))) (q (q (w 0x574059805715f6 0x2e402884ab0026 0x1c03b812f04f2 0x14600380988027) (w 0x1c05c82bd0081 0x15e0b280510102 0xa7c0908017015d 0x9e4129824f00d6)) (q (w 0x1c0fc81db025e 0x23cc2af81768133 0x22cc13c847f0912 0x1c0ec812f0036) (w 0x2de0a980b68167 0x32612e82b91829 0x184c05b887d03f2 0x4bc00d88b304f2))))) (q (q (q (q (w 0x1c47780b303b2 0x1794084880a8167 0x23cc461855f022a 0x4bc0ec80b3013a) (w 0x1c477801b1166 0x23c1bc80ac8167 0x99c07a87cd04fa 0xb5c06381a900e2)) (q (w 0xa041908361049e 0x157c191842f0c8a 0x9e423f848911e6 0x23e003801b1166) (w 0x2a641878307013d 0x9e4064409f82a6 0x27c45940ad800e 0x75404788e70036))) (q (q (w 0x23bc0598101065a 0x96412540b781a6 0x1bb435189a51146 0x6f454e87510e02) (w 0x239c459806111c2 0x23cc461801b02a6 0x75404780b7013a 0x23bc00d88b3065a)) (q (w 0x18606981010166 0x11fc244822311e5 0xbc2047c01b1166 0x1e416940b3800e) (w 0xaf440588ef097e 0x23c40580b31186 0x22cc47988ef10fa 0x193a05bc0070036)))) (q (q (q (w 0x18ac3178225102a 0x23bc04788e70c26 0x24f43a3892111e6 0x34c03080b70e8a) (w 0x18443e8005000e 0x34405400591de 0x19ac23f848911e6 0x21f465f88c3096e)) (q (w 0x4a030c01b1166 0x4bc00683d51612 0x19c07b400d800e 0x9e42ec85e70bca) (w 0x23ca009c007057a 0x202c3e6800d0136 0x19ac097806101b2 0x32fc46184b70b2e))) (q (q (w 0x54c00d88b30642 0x262006c00710fa 0x34c00680618b2e 0x2cfc404400d800a) (w 0x1a743a68b150ca2 0x1bfc01c8917127a 0x2c4412986f70df6 0x9a419081d5134a)) (q (w 0x22cc081832d02a6 0x142cb88e70036 0x19e00380d30202 0x202c02b881b0f99) (w 0x1a7438a408f8b2e 0x4e403d80630d1e 0x66c0ee406388fe 0xf5c0458201036e)))))) (q (q (q (q (q (w 0x1ad4346813916fa 0x28c011867100f6 0x1b1c34888a3014a 0x18c56587510d46) (w 0x54402e826b07f6 0xaf402880570f9a 0x344065880b0172 0x19c43e808f018e)) (q (w 0x135c04e88f31186 0x165c00d88b30206 0x1c069800d000a 0x1bcc01683488047) (w 0x6a40d6803300e2 0xb6003815d057a 0x4c06184b10109 0x1c0ae82bd0bbe))) (q (q (w 0x5b437980528027 0x7441dd80e706fe 0x3f418c83490102 0x14644708579037a) (w 0x574016801314fa 0x202c46187cd057a 0x34c13c84dd007e 0x184c00d88b30912)) (q (w 0x142cb86270cce 0x8c033887d096e 0x3da01fc007001a 0x13d407083671612) (w 0x2fb2029c00704f2 0x14c28c88e10af2 0x95c2ee85e70bd2 0x165c00d88b304f2)))) (q (q (q (w 0x2382029c007057a 0x16c1fd806392ca 0xb401986f30f9a 0x184c02981a9035a) (w 0x12dc2cb86270cce 0x45a029c00702be 0x2145b780590e2e 0xb400983bb0d8a)) (q (w 0x57c02981510f9a 0x31c461880b057a 0x19c43e803f0166 0x8c31384890cce) (w 0x6c45984b704f2 0x34c00680050b2e 0xec38a4005800e 0x4e00d87e4801b))) (q (q (w 0x20c2328cbf0fb1 0x4c02f8005089e 0x113c05f4023800a 0x17c00d834110da) (w 0x2742278096805b 0xb6002802d0077 0x12201fc00701b9 0x12600d886d05d2)) (q (w 0x2c2029c05f074a 0x122404f8b29127e 0x16e30980ac80b3 0x1224293812f01e2) (w 0x7142f84067800e 0x8452783270f36 0x1ee0038613042a 0x6f4227886f0826))))) (q (q (q (q (w 0x1224029887500ce 0x8c02f80030092 0x22c2016c02d000a 0x972024c01b0076) (w 0x23042098ad5018e 0x22c409780f1089e 0x122402c80070036 0x22c42e781530092)) (q (w 0x70c05640498036 0x122029c007025e 0x8e0028023005a 0x5ca009c0130009) (w 0x4bc035839706fe 0x7bc013402d800e 0x19dc5108377030a 0x1eb43d783b512e6))) (q (q (w 0x104c3098c1709ba 0x135c2278083013a 0x8c0028013043e 0x106c2e18a128027) (w 0x792013c1bd04d2 0x2292024cacb0d82 0x14227801b0416 0x25c244805a80b3)) (q (w 0x8fc008405b997e 0xb40908017005e 0x1c0978279007e 0x3c402d8058802f) (w 0x14227852d025e 0x27404b402d800e 0x54c013802c805f 0x22ea013c0230026)))) (q (q (q (w 0x113c01388ab197e 0x9e00280030036 0xd0422787951149 0x6c43680610036) (w 0x12243098052805b 0x9c016844f005e 0x1c00280f10046 0xee01d802c80a7)) (q (w 0x61c12a82c703bd 0x6543db80ad0686 0x12407e83190f2e 0x15e401d84890c26) (w 0x14b401681bd0f2a 0x60c162403b800e 0x1edc3e480c70dd6 0x122400684dd181e))) (q (q (w 0x654227802f1176 0xb4001803b10ea 0x8c0028053000e 0x93a002c0270026) (w 0x1c128400d800e 0x8e00381948027 0x972013c00704ad 0x1c130402d800e)) (q (w 0x12600380ea8077 0x9b2029c007137d 0x1c13c4059800e 0x19e003829e80b7) (w 0xafa041c0070579 0x1c01a408b800e 0x23e00382dc806b 0x2c9204cc0070331)))))))) (q (q (q (q (q (q (q (w 0x1c070409f800e 0x296003814e8147 0xd8a056c0071029 0x1c1bd40b1800e) (w 0x2fe003812c816f 0xc7a064c007071d 0x1c06d40d3800e 0x30e00380c281ab)) (q (w 0xdfa06dc0070729 0x1c07340dd800e 0x13e003804e81c3 0x632072c0070775) (w 0x1c07840e7800e 0x3be003812e81d7 0x7e2000c0070001 0x1c09440f1800e))) (q (q (w 0x3de00381a081eb 0x672079c00701e5 0x1c08740fd800e 0x41e00381ae820b) (w 0x8f2005c0070015 0x144ae4007800e 0x1422788d08213 0x246403b80e2821b)) (q (w 0x4840fb8055036a 0x3ac01f819f0642 0x149c080805b01de 0x6f4190860a80ab) (w 0x229c00188c900aa 0x21c202ac01b000a 0x43445b805500be 0x42400288cf11a2)))) (q (q (q (w 0x1c203bc44b00ab 0x283441e40e181c2 0x117c22240e38036 0x1de02a807701c6) (w 0x21f2071c45f1165 0x11c03840ef88be 0x18e401d8087105a 0x177c05183f10112)) (q (w 0x2e0405482870186 0x14a4332805b0692 0x258400c8123008f 0x1994294805f1016) (w 0x1dc00284fb01de 0xc43e401980aa 0xcc023405b90ea 0x2384064880b12c2))) (q (q (w 0x1400c805b00be 0x23ba00cc05500ee 0x6602a801908be 0x70c00c8597002d) (w 0x5e00288d101d6 0x11e0ef80e71559 0x11c51982550685 0x1af43be89f303ca)) (q (w 0xc9c01180cf0d32 0x182c4388319064a 0x23240de85790836 0x200400b88d10006) (w 0x22dc018883d0c26 0x6c453810d0ab6 0x112c002c019000a 0xc626a88f2802f))))) (q (q (q (q (w 0x1b445bc85550c55 0x38a02ac6791522 0xbc4e040778036 0x1844ef4087907a) (w 0x6c00b80871186 0x117c00c800500ee 0x1cc4614061800a 0x184c20d82e900e7)) (q (w 0x18403b801b010e 0x32600c8005002e 0x95405a840d16dd 0x79402380550f9a) (w 0x1a6435e877d13e6 0x16ec0678325064e 0x15e44fe804d1022 0x239c0438613037a))) (q (q (w 0x1c2023c8c30826 0x854461404d81e6 0x1400b8077010e 0x5c02540b58036) (w 0x1aec0b5404b91c2 0x51439a835309a2 0x6ec16480690826 0x462034c4130c26)) (q (w 0x12542508089095e 0x374079803b016e 0x15fc02a803900e2 0xa743d8864b0aee) (w 0x241c5278a4d0526 0x184c00285970206 0x134c05184130032 0x1c744f980690a32)))) (q (q (q (w 0xc9c025879b0d32 0x238428c80b5064a 0x1fbc4058169008e 0x230c473887d0002) (w 0x6c043810309ae 0x1400b806100ee 0x1422f80c90032 0x5e59688c2800b)) (q (w 0x4200cc0bb0719 0x6ac10280e90c42 0x10400dc00500a6 0xe605c815d0106) (w 0x20c0ae80b90081 0xcd4050810a8083 0x11f437b86990982 0x11e0a983211582))) (q (q (w 0x202c041801f0f9a 0x202a00fc8ef11a2 0x144c3e6801b0082 0x122447985970642) (w 0x26c01c88f28037 0x6c06c880b0f9a 0x54c00f85970cd6 0x9d401a832111a2)) (q (w 0x21f4002801711a2 0xcc1a140179186 0x3c4022401b82be 0x69c07e81f4803f) (w 0x1974082403981e2 0x3dc01640418382 0x71c00f404580e2 0x34c406401f80d6)))))) (q (q (q (q (q (w 0x70400d404b81e2 0x24402180fd0cce 0x3c4069805581e2 0x374022404b8096) (w 0x116058804480c3 0x4e02c80490025 0x70407f81070035 0x20c02180750cce)) (q (w 0x23c012406981e2 0x960e0865d13b2 0x72c01c80af00dd 0x144012807500c2) (w 0x960f380f10106 0x3f42b389b70019 0x3c432e80410066 0x354070400d80a6))) (q (q (w 0x19c00f80108073 0x244009804501fa 0x202a008c0f10092 0x230c468803500d2) (w 0x1400b80010fde 0x36006880a8027 0x23843a585791589 0x202c04980250982)) (q (w 0x14c23f86450a96 0x202a00fc61111de 0x19c07e80150036 0x2dc406380f5005a) (w 0x3c422488b3003e 0x15c3e6401f8b82 0x43f781511016 0x34468801f0083)))) (q (q (q (w 0x7e00b80131186 0x202c049802500c5 0x3446888ef0082 0x4c00b88c3003e) (w 0x446887ef006a 0x236a006c005002e 0x1443988a9074a 0x5e227800c8027)) (q (w 0x25c4ee8b930fc1 0x7e00b886f001a 0x25c03981c914dd 0x732012c0051172) (w 0x3402f800d003e 0x3400b88b7004a 0x2a2413180ac801b 0x223430981bd13fa))) (q (q (w 0x5e2bc854d0722 0x21f200fc00511b1 0x254a012c00d0416 0x32fc1a040358852) (w 0x1fbc006803510fa 0xf6c59b4025804a 0x13041388b5b0256 0x87411c847d126a)) (q (w 0xc840a98181008e 0x239c43e87cb05ce 0x9600680250206 0x3406980bd10fd) (w 0xd601280eb0006 0xd41a0820b10d9 0x3421e8025005e 0x10622c8024806b))))) (q (q (q (q (w 0xf342328cbf0fbd 0xb2403d4045801a 0x241c3958735042a 0x21b413f84cf0826) (w 0x34174801310ea 0x114009c6130c4e 0x940018041008b 0x34c4794025806a)) (q (w 0x94060810103aa 0x96006809d1166 0x21f401ac2e90019 0x1164012c0250083) (w 0xbc1058340808f 0x940068035087a 0x4c1e64035808e 0xd443d809910fe))) (q (q (w 0x4e0128003008e 0x4c0e9803711e5 0x4c00881d2804b 0xd600087ee8023) (w 0x316c49340378026 0x184c4948bb70e32 0x8434c40478206 0x3c3e688e10e2a)) (q (w 0x57c079813f00f2 0x1f40d8400f8092 0x25420180bf0cde 0x5443e6828f00f2) (w 0x11fc03683d7008e 0x8543138379001e 0x124405815f0f1a 0x23bc00288e711b2)))) (q (q (q (w 0x940068013006e 0x274459400f8022 0xb2008c00f001a 0x3c401c801b01fa) (w 0x22cc24480b28043 0xcb4006800f0022 0x3e009805f0026 0x54c3e587f105cd)) (q (w 0x46190800f001a 0x165c335887d0032 0x3404e88b3001e 0x58c00f40138082) (w 0x116400940199166 0x21b40088956803f 0x3421e8013005e 0xc0224011803e))) (q (q (w 0x46008801f0026 0x29406b40138096 0x9605288e2803f 0x212009c01f0025) (w 0x12a402880f30f1a 0x202c0b285970092 0x3c479880f0f9a 0x4400087ef0026)) (q (w 0x4c3ca80248003 0x3400780010006 0x189c02a880a8003 0x6c2009c0110002) (w 0x39408e801f92ea 0x1d6c02483490102 0xc6440587cd1466 0xcb40098215101e))))))) (q (q (q (q (q (q (w 0x165c313866700b2 0x3c0088001006a 0x9ba000c005001a 0x1e6c1fd83c9043a) (w 0x5fc00e87a90e5a 0x11640004013824a 0x36c06f81ce8003 0x22cc01186590116)) (q (w 0x3421e809d107a 0x4008800f0b2e 0x400c401d800a 0x235200cc00d001e) (w 0x8e00288a91326 0x22b445581d70025 0x1534309810302c6 0x7400c80030046))) (q (q (w 0x3c008832d0002 0x11644684001801a 0xba4438400f8002 0x229c04e88d100be) (w 0x460068001001e 0x27430984130f15 0xc4648579099e 0x3400788a711a2)) (q (w 0x140088001118e 0x2cc410980288027 0x4c3cd87590efa 0x232c44485a502fe) (w 0x133c04e86130826 0x234400188c90af2 0x231c006800f114e 0x600280110002)))) (q (q (q (w 0x115c000400d8896 0x4622f8000801f 0x704078866514f1 0x3422f88c28027) (w 0x1154000400d8002 0x196c05d89c08033 0x10f400084b70062 0x21f200ec00d05d2)) (q (w 0x4e000801d0026 0x132011c4cb0001 0x81c40c8007070e 0xcc28f80c50286) (w 0x6f410c857711c2 0xa6c3298293036a 0x1bb43d882cd05a2 0x1a643998a4d13e6))) (q (q (w 0x19944738c05120e 0x5a405388f30c26 0x8c009800d0002 0x22cc405801d10fa) (w 0x7c01340078032 0x31c4ce401f800a 0x174033811d003e 0xd243e680a9050e)) (q (w 0x5a433281431702 0x9418c8006804b 0x7443e880b0026 0x3400c88b30002) (w 0x1e000845f0046 0x23ba009c03510f9 0x5c003c011000e 0x64066800c802f))))) (q (q (q (q (w 0x115c00440118022 0x425b809d007a 0x27c07c4009801a 0x6c1a182190632) (w 0x760008169000e 0x12f44578187007d 0x7412a8015067a 0x15e4267817f0b4a)) (q (w 0x24003854d0c26 0x2a00ec0f10086 0x8410480fd03ce 0xee2005c0f10036) (w 0xfc2ef81f103d2 0xcf406188e5115e 0x238400581b9002a 0x104c4058043003a))) (q (q (w 0x236407880191166 0x342cb887d11ce 0x2e00280070022 0x2a00ac125000d) (w 0x88425e400f801e 0x5fc2d2809f043a 0x133c00a84130af2 0x21dc436805b0a9a)) (q (w 0x1c309800d10e6 0x10c4014015800a 0x1c00084e9000a 0x400a86630156) (w 0x3c07580030012 0x2532001c0110016 0x2e206808d00ca 0x12bc04a80330291)))) (q (q (q (w 0x46c01d82c300fe 0x1f342068b6f01e6 0x5a4003825504d6 0x3b4006400f8002) (w 0xac3be40158012 0x166c2d3818b0322 0x153400788e70206 0x34009880b11b2)) (q (w 0x4443e80070012 0x32007c0050006 0x292462e401b933a 0x1aec47683a70886) (w 0xfd400d80d10196 0x40c4738017001e 0x1534309841306be 0x2400688b311b2))) (q (q (w 0xc02e8019000e 0x1600280110026 0x140dd8c5103c9 0x44003800d0026) (w 0x18e40a040058006 0x404687cf0016 0x474457801e800f 0xd240ba86c500ce)) (q (w 0x1c0a004c00102d2 0x3cc08d82c3098a 0x13c0b387108017 0x24005807101f6) (w 0x143e680070072 0x5a40808003002a 0x10f400080131016 0x117c008887d001a)))))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h14 h15 h27 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h94 h100 h108 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3972 u15 15),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1044 21),(R u100 Z2044 100),(R u121 Z3027 121)⟩,⟨⟨(R u78 Z288 78),Z4081,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1220,Z2330,Z3333⟩,⟨Z565,(R u85 Z1493 85),(R (R Z2616 u52 52) u59 59),Z3619⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),(R u63 Z2815 63),Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨Z372,Z4099,Z372,Z372⟩,(R u121 Z1271 121),(R u78 Z2370 78),Z3437⟩,⟨(R u78 Z650 78),(R u63 (R u27 Z1560 27) 63),(R u100 Z2681 100),Z3710⟩,⟨Z923,(R u37 Z1873 37),(R (R Z2881 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1157 85),(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),(R Z3207 u94 94)⟩,⟨⟨(R u65 Z449 65),Z4129,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1337 u94 94),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3510⟩,⟨Z767,Z1651,(R u37 (R u21 Z2720 21) 37),Z3749⟩,⟨(R u27 Z954 27),(R u37 Z1908 37),(R u57 Z2924 57),Z3905⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4045,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1194,(R u108 (R u100 Z2267 100) 108),Z3308⟩,⟨⟨(R u78 Z496 78),(R Z4151 u60 60),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1437,(R (R Z2562 u52 52) u58 58),Z3570⟩,⟨(R u78 Z807 78),Z1732,Z2791,Z3783⟩,⟨(R Z1012 u52 52),(R u101 Z1987 101),(R u121 Z2940 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3977 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),Z2053,(R u108 Z3084 108)⟩,⟨⟨(R Z296 u69 69),Z4085,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1225,Z2341,Z3351⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1507,Z2639,Z3639⟩,⟨Z894,Z1808,Z2838,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),Z2117,Z3178⟩,⟨⟨Z400,Z4116,Z400,Z400⟩,Z1293,(R u78 Z2374 78),Z3446⟩,⟨(R u78 Z701 78),Z1582,(R u100 Z2685 100),Z3716⟩,⟨Z927,(R u101 Z1889 101),Z2887,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R u108 (R u100 Z2251 100) 108),(R u63 Z3226 63)⟩,⟨⟨Z462,Z4134,Z462,Z462⟩,(R u27 Z1352 27),(R u108 Z2478 108),Z3517⟩,⟨Z774,(R Z1656 u94 94),(R u101 (R u85 Z2746 85) 101),Z3760⟩,⟨Z969,(R u101 Z1934 101),(R u57 Z2928 57),Z3911⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4065,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1200,Z2276,(R Z3314 u127 127)⟩,⟨⟨(R u78 Z503 78),(R Z4157 u60 60),(R u78 Z503 78),(R u78 Z503 78)⟩,(R Z1441 u91 91),(R (R Z2567 u52 52) u58 58),Z3577⟩,⟨Z813,(R u100 Z1752 100),Z2795,Z3789⟩,⟨Z1016,(R u101 Z1999 101),(R u121 Z2944 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),Z2064,Z3105⟩,⟨⟨Z333,Z4089,Z333,Z333⟩,Z1232,(R Z2353 u14 14),Z3399⟩,⟨(R u108 Z601 108),Z1518,Z2644,Z3665⟩,⟨Z899,(R u108 (R u100 Z1855 100) 108),(R Z2853 u127 127),Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4012 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1128 u94 94),(R (R Z2140 u44 44) u58 58),(R Z3182 u64 64)⟩,⟨⟨Z404,Z4120,Z404,Z404⟩,(R (R Z1311 u28 28) u58 58),Z2421,Z3488⟩,⟨(R u78 Z715 78),(R (R Z1628 u28 28) u64 64),(R u100 Z2689 100),Z3722⟩,⟨Z932,(R u101 Z1894 101),Z2900,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),(R u108 (R u100 Z2258 100) 108),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z474,(R Z4138 u60 60),Z474,Z474⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2511,Z3524⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),Z2766,Z3764⟩,⟨(R Z984 u91 91),(R u101 Z1940 101),(R u121 Z2932 121),(R Z3919 u15 15)⟩⟩,⟨⟨⟨Z181,Z4070,Z181,Z181⟩,Z1205,(R u101 Z2304 101),Z3319⟩,⟨⟨Z539,Z4163,Z539,Z539⟩,(R u21 Z1449 21),Z2589,Z3603⟩,⟨Z820,Z1763,Z2802,Z3813⟩,⟨Z1028,Z2019,(R u121 Z2975 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,(R u57 Z2076 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z343,Z4095,Z343,Z343⟩,(R u57 Z1245 57),(R u78 Z2362 78),Z3432⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1553,(R u100 Z2676 100),Z3689⟩,⟨Z906,(R u108 (R u100 Z1861 100) 108),Z2862,Z3868⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R u21 Z1133 21),(R u108 Z2156 108),Z3198⟩,⟨⟨(R u1 Z415 1),Z4125,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1322,Z2450,Z3505⟩,⟨(R (R u78 Z722 78) u94 94),Z1637,(R u100 Z2693 100),Z3739⟩,⟨Z943,(R u101 Z1901 101),Z2909,Z3899⟩⟩,⟨⟨⟨Z149,Z4041,Z149,Z149⟩,Z1188,(R u108 (R u100 Z2263 100) 108),Z3303⟩,⟨⟨(R u78 Z486 78),(R Z4145 u60 60),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1433,Z2547,Z3564⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),Z2771,Z3775⟩,⟨Z992,(R u37 Z1959 37),(R u121 Z2936 121),Z3925⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4074,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1216,(R u101 Z2320 101),Z3325⟩,⟨(R Z561 u91 91),(R u21 Z1461 21),Z2593,Z3615⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),(R u63 Z2811 63),Z3823⟩,⟨Z1038,Z2026,(R u121 Z2979 121),(R Z3966 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3973 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2047,(R u121 Z3028 121)⟩,⟨⟨Z289,Z4082,Z289,Z289⟩,Z1221,Z2332,Z3337⟩,⟨Z576,(R Z1496 u94 94),(R (R Z2618 u52 52) u59 59),Z3620⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1799 100),(R u63 Z2823 63),Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4000,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1083 21),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨⟨Z378,Z4100,Z378,Z378⟩,(R u121 Z1280 121),(R u78 Z2371 78),Z3439⟩,⟨Z656,(R u63 Z1562 63),Z2682,Z3712⟩,⟨Z924,(R u37 Z1875 37),(R Z2883 u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4025,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z3208 u94 94)⟩,⟨⟨(R u65 Z450 65),(R Z4130 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1338,(R (R Z2461 u44 44) u64 64),Z3512⟩,⟨Z770,(R Z1653 u94 94),(R u101 (R u85 Z2736 85) 101),Z3756⟩,⟨(R u27 Z956 27),(R u37 Z1910 37),(R u57 Z2925 57),Z3907⟩⟩,⟨⟨⟨Z173,Z4046,Z173,Z173⟩,Z1195,(R u108 Z2268 108),Z3309⟩,⟨⟨(R u78 Z497 78),Z4152,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1438,(R (R Z2563 u52 52) u58 58),Z3572⟩,⟨Z809,(R Z1734 u36 36),Z2792,Z3784⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1995 101),(R u121 Z2941 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u15 15) u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1064 85),(R u100 Z2054 100),(R u108 Z3088 108)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4086,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1226,Z2343,Z3353⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1511,Z2641,Z3649⟩,⟨Z896,(R u108 (R u100 Z1846 100) 108),Z2839,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4008,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),Z2135,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z401,Z4117,Z401,Z401⟩,Z1294,(R u78 Z2375 78),Z3470⟩,⟨(R u78 Z706 78),Z1587,Z2686,Z3718⟩,⟨Z928,(R u101 Z1890 101),Z2889,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4031 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R u108 (R u100 Z2254 100) 108),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z463,Z4135,Z463,Z463⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2485,Z3519⟩,⟨Z775,(R Z1658 u94 94),Z2753,Z3761⟩,⟨Z972,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3913⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4066,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1201,(R u37 Z2281 37),(R Z3315 u127 127)⟩,⟨⟨(R u78 Z504 78),Z4158,(R u78 Z504 78),(R u78 Z504 78)⟩,(R Z1444 u91 91),Z2574,Z3578⟩,⟨(R u78 Z815 78),(R u100 Z1753 100),Z2796,Z3791⟩,⟨Z1017,(R u101 Z2000 101),(R u121 Z2945 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R u57 Z2067 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,Z1235,(R Z2354 u14 14),Z3401⟩,⟨(R u108 Z607 108),(R Z1521 u14 14),Z2645,Z3666⟩,⟨Z900,(R u100 Z1856 100),(R Z2856 u127 127),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4013,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R (R Z2141 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z405,(R Z4121 u60 60),Z405,Z405⟩,(R (R Z1312 u28 28) u58 58),Z2426,Z3491⟩,⟨(R (R u78 Z718 78) u94 94),(R (R Z1629 u28 28) u64 64),(R u100 Z2690 100),Z3724⟩,⟨Z934,(R u101 Z1895 101),Z2906,Z3886⟩⟩,⟨⟨⟨Z139,Z4037,Z139,Z139⟩,Z1180,(R u108 Z2259 108),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨Z475,Z4139,Z475,Z475⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u121 Z2516 121),Z3525⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),Z2767,Z3769⟩,⟨(R Z988 u91 91),(R u101 Z1941 101),(R u121 Z2933 121),Z3921⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4071,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1213,(R u101 Z2313 101),Z3321⟩,⟨⟨Z543,(R Z4165 u60 60),Z543,Z543⟩,(R u21 Z1452 21),Z2590,Z3604⟩,⟨Z822,Z1765,Z2803,Z3816⟩,⟨Z1030,Z2020,(R u121 Z2976 121),(R Z3962 u15 15)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3995,Z35,Z35⟩,(R u21 Z1077 21),(R u57 Z2080 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z346,Z4096,Z346,Z346⟩,(R u57 (R u27 Z1248 27) 57),(R u78 Z2365 78),Z3433⟩,⟨(R u78 Z645 78),(R u27 Z1554 27),Z2677,Z3696⟩,⟨Z908,(R u108 (R u100 Z1862 100) 108),Z2863,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),Z2168,Z3201⟩,⟨⟨(R Z429 u11 11),Z4126,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1328,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3506⟩,⟨(R (R u78 Z723 78) u94 94),Z1639,(R u37 (R u21 Z2710 21) 37),Z3742⟩,⟨(R u27 Z944 27),(R u101 (R Z1904 u69 69) 101),Z2910,Z3900⟩⟩,⟨⟨⟨Z155,Z4042,Z155,Z155⟩,Z1189,(R u108 (R u100 Z2264 100) 108),Z3304⟩,⟨⟨(R u78 Z491 78),Z4146,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1434,Z2548,Z3566⟩,⟨(R u78 Z804 78),(R u101 (R u65 Z1704 65) 101),Z2776,Z3776⟩,⟨Z1001,(R u37 Z1961 37),(R u121 Z2937 121),Z3926⟩⟩,⟨⟨⟨Z247,Z4075,Z247,Z247⟩,Z1217,(R u101 Z2322 101),Z3327⟩,⟨(R Z562 u91 91),(R u21 Z1462 21),Z2594,Z3616⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),Z2812,Z3825⟩,⟨Z1039,Z2031,(R u121 Z2980 121),(R Z3968 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3974 u15 15),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u100 Z2049 100),(R u121 Z3039 121)⟩,⟨⟨(R u78 Z291 78),Z4083,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1222,Z2335,Z3339⟩,⟨(R (R Z587 u11 11) u44 44),Z1501,Z2630,Z3632⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),(R u63 Z2824 63),Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u121 Z2106 121),(R Z3155 u127 127)⟩,⟨⟨Z379,Z4114,Z379,Z379⟩,(R Z1282 u91 91),Z2372,Z3441⟩,⟨Z660,(R u63 (R u27 Z1566 27) 63),(R u100 Z2683 100),Z3713⟩,⟨Z925,(R u37 Z1879 37),(R (R Z2884 u52 52) u64 64),Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),(R Z3209 u94 94)⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,(R Z1339 u94 94),Z2464,Z3514⟩,⟨Z771,(R Z1654 u94 94),(R u101 (R u85 Z2742 85) 101),Z3758⟩,⟨Z959,(R u37 Z1911 37),(R u57 Z2926 57),Z3908⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4047 u60 60),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1197,(R u108 (R u100 Z2269 100) 108),Z3310⟩,⟨⟨Z499,Z4155,Z499,Z499⟩,Z1439,(R (R Z2565 u52 52) u58 58),Z3574⟩,⟨Z811,(R Z1735 u36 36),Z2793,Z3786⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1996 101),(R u121 Z2942 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3979 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),(R u100 Z2055 100),(R u108 Z3097 108)⟩,⟨⟨Z331,Z4087,Z331,Z331⟩,Z1227,Z2346,Z3384⟩,⟨(R (R Z591 u28 28) u44 44),Z1513,Z2642,Z3651⟩,⟨Z897,(R u108 (R u100 Z1849 100) 108),Z2842,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z402,Z4118,Z402,Z402⟩,Z1305,Z2412,Z3471⟩,⟨(R u78 Z708 78),Z1606,(R u100 Z2687 100),Z3719⟩,⟨Z929,(R u101 Z1891 101),Z2893,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),(R u108 Z2255 108),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2488,Z3521⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),Z2764,Z3762⟩,⟨Z981,(R u101 Z1938 101),(R u121 Z2930 121),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z179,Z4068,Z179,Z179⟩,Z1202,(R u37 Z2285 37),Z3317⟩,⟨⟨Z505,Z4159,Z505,Z505⟩,(R Z1445 u91 91),Z2586,Z3579⟩,⟨(R u78 Z817 78),(R u100 Z1754 100),Z2797,Z3792⟩,⟨Z1020,Z2009,(R u121 Z2973 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1073 85),(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨Z335,Z4092,Z335,Z335⟩,(R u57 (R u27 Z1239 27) 57),(R u78 Z2359 78),Z3410⟩,⟨Z612,(R Z1524 u14 14),Z2674,Z3668⟩,⟨Z901,(R u108 (R u100 Z1858 100) 108),(R Z2858 u127 127),Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,(R (R Z1314 u28 28) u58 58),(R Z2429 u127 127),Z3495⟩,⟨(R (R u78 Z720 78) u94 94),(R (R Z1631 u28 28) u64 64),Z2691,Z3733⟩,⟨Z936,(R u101 Z1896 101),Z2907,Z3895⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,Z1182,(R u108 (R u100 Z2260 100) 108),Z3301⟩,⟨⟨Z479,Z4141,Z479,Z479⟩,Z1431,Z2537,Z3551⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2768,Z3773⟩,⟨Z989,Z1957,(R u121 Z2934 121),Z3922⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4072,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1214,(R u101 Z2316 101),Z3322⟩,⟨Z551,(R u21 Z1455 21),Z2591,Z3613⟩,⟨Z823,Z1782,Z2804,Z3817⟩,⟨Z1036,Z2021,(R u121 Z2977 121),(R Z3963 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1078 21),(R u57 Z2083 57),(R u57 Z3124 57)⟩,⟨⟨(R Z349 u69 69),(R Z4097 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 (R u27 Z1251 27) 57),Z2367,Z3434⟩,⟨(R u78 Z647 78),(R u63 Z1557 63),Z2678,Z3707⟩,⟨Z920,(R u108 (R u100 Z1864 100) 108),Z2869,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2170,Z3205⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1335 u94 94),(R (R Z2457 u44 44) u47 47),Z3508⟩,⟨Z762,Z1641,(R u37 (R u21 Z2716 21) 37),Z3746⟩,⟨(R u27 Z945 27),(R u37 Z1906 37),Z2911,Z3901⟩⟩,⟨⟨⟨Z158,Z4043,Z158,Z158⟩,Z1191,(R u108 Z2265 108),Z3305⟩,⟨⟨(R u78 Z492 78),Z4149,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1435,Z2551,Z3568⟩,⟨(R u78 Z805 78),Z1712,Z2777,Z3778⟩,⟨(R Z1010 u28 28),(R u37 Z1970 37),(R u121 Z2938 121),Z3927⟩⟩,⟨⟨⟨(R u78 Z284 78),(R Z4076 u60 60),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1218,Z2325,Z3328⟩,⟨(R Z563 u91 91),(R u85 Z1487 85),Z2613,Z3617⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),Z2813,Z3826⟩,⟨Z1040,(R Z2034 u36 36),(R u121 Z2981 121),(R Z3970 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u15 15),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1061 85),(R u100 Z2050 100),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R u78 Z293 78),Z4084,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1223,Z2340,Z3341⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1504,Z2636,Z3635⟩,⟨Z883,(R u100 Z1801 100),Z2829,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),Z2112,Z3158⟩,⟨⟨Z391,Z4115,Z391,Z391⟩,Z1288,(R u78 Z2373 78),Z3445⟩,⟨(R Z670 u69 69),(R u63 (R u27 Z1571 27) 63),Z2684,Z3715⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4029,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1166 85),Z2222,(R Z3210 u94 94)⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,(R Z1340 u94 94),(R u108 Z2467 108),Z3515⟩,⟨Z773,(R Z1655 u94 94),(R u101 (R u85 Z2745 85) 101),Z3759⟩,⟨Z968,(R u37 Z1913 37),(R u57 Z2927 57),Z3909⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,Z1199,(R u108 Z2272 108),(R Z3311 u127 127)⟩,⟨⟨(R u78 Z502 78),(R Z4156 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,Z1440,(R Z2566 u58 58),Z3575⟩,⟨Z812,(R u100 Z1750 100),Z2794,Z3787⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1998 101),(R u121 Z2943 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u100 Z2056 100),Z3100⟩,⟨⟨Z332,Z4088,Z332,Z332⟩,Z1228,(R Z2351 u14 14),Z3394⟩,⟨Z594,Z1515,Z2643,Z3661⟩,⟨Z898,(R u108 (R u100 Z1853 100) 108),Z2851,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4011 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R Z2139 u44 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z403,Z4119,Z403,Z403⟩,(R (R Z1310 u28 28) u58 58),Z2417,Z3473⟩,⟨(R u78 Z710 78),Z1609,Z2688,Z3721⟩,⟨Z930,(R u101 Z1892 101),Z2894,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4035,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),(R u108 (R u100 Z2257 100) 108),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z473,Z4137,Z473,Z473⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u57 Z2490 57),Z3522⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2765,Z3763⟩,⟨(R Z983 u91 91),(R u101 Z1939 101),(R u121 Z2931 121),Z3916⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4069,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1203,(R Z2299 u47 47),Z3318⟩,⟨⟨Z509,(R Z4162 u60 60),Z509,Z509⟩,Z1447,Z2588,Z3598⟩,⟨(R u78 Z819 78),Z1758,Z2799,Z3810⟩,⟨Z1026,Z2011,(R u121 Z2974 121),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨Z336,Z4093,Z336,Z336⟩,(R u57 Z1242 57),Z2361,Z3417⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1525 u14 14),Z2675,Z3670⟩,⟨Z903,(R u108 (R u100 Z1859 100) 108),Z2859,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u108 Z2147 108),Z3192⟩,⟨⟨(R u1 Z411 1),Z4124,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1316,Z2435,Z3500⟩,⟨(R (R u78 Z721 78) u94 94),(R (R Z1632 u28 28) u64 64),(R u100 Z2692 100),Z3735⟩,⟨(R u27 Z941 27),(R u101 Z1898 101),Z2908,(R Z3897 u15 15)⟩⟩,⟨⟨⟨Z146,Z4040,Z146,Z146⟩,Z1187,(R u108 Z2261 108),Z3302⟩,⟨⟨(R Z484 u14 14),Z4143,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1432,Z2541,Z3563⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),Z2770,Z3774⟩,⟨Z990,Z1958,(R u121 Z2935 121),Z3923⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4073,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1215,(R u101 Z2317 101),Z3323⟩,⟨Z556,(R u21 Z1456 21),Z2592,Z3614⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2806,Z3818⟩,⟨Z1037,Z2025,(R u121 Z2978 121),(R Z3964 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨Z353,(R Z4098 u60 60),Z353,Z353⟩,(R u121 Z1268 121),Z2369,Z3436⟩,⟨(R u78 Z648 78),(R u27 Z1558 27),(R u100 Z2679 100),Z3708⟩,⟨Z922,(R u100 Z1867 100),(R (R Z2880 u52 52) u64 64),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4023,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R (R (R Z2191 u44 44) u47 47) u59 59),(R Z3206 u94 94)⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1336 u94 94),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3509⟩,⟨Z764,Z1650,(R u37 (R u21 Z2719 21) 37),Z3747⟩,⟨Z946,(R u37 Z1907 37),(R u57 Z2923 57),Z3903⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4044,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1193,(R u108 (R u100 Z2266 100) 108),Z3306⟩,⟨⟨Z495,Z4150,Z495,Z495⟩,Z1436,Z2560,Z3569⟩,⟨(R u78 Z806 78),Z1729,Z2790,Z3780⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1986 101),(R u121 Z2939 121),Z3929⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4077,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1219,Z2329,Z3331⟩,⟨(R Z564 u91 91),(R u85 Z1490 85),(R (R Z2615 u52 52) u59 59),Z3618⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),(R u63 Z2814 63),Z3827⟩,⟨Z1041,(R u100 Z2043 100),(R u121 Z2982 121),(R Z3971 u15 15)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
