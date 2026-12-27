import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2652806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044950) (lf 57349) (lf 57349)) (lf 91277957943850287122137102) (lf 1531274456545771540) (lf 3195179)) (node (lf 11610988677) (lf 846777897163571364) (lf 1071984270166999206) (lf 3375457)) (node (lf 981886983952621714) (lf 9298023808194401697964) (lf 110620845065368920025317422) (lf 125353990062096)) (node (lf 10847144904496058220550) (lf 647245) (lf 139105067180221) (lf 98967321215016))) (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 26941055115281) (lf 1810525) (lf 3244349)) (node (lf 1543675923) (lf 104465954029718) (lf 15638241449) (lf 3457383)) (node (lf 8191210140077751713934) (lf 35738356162593) (lf 1657386792527724592) (lf 786456)) (node (lf 1333091880732508168) (lf 7315529805) (lf 3162371) (lf 12080283700))) (node (node (lf 1543577607) (lf 97318390276241) (lf 53332555735073) (lf 3227975)) (node (lf 29138736029701) (lf 16845873339) (lf 68727060930661) (lf 3539313)) (node (lf 811043) (lf 581699) (lf 1666398938913718322) (lf 15436333158)) (node (lf 1433773) (lf 5302181903) (lf 3383707) (lf 12885778496))) (node (node (lf 13745036271621) (lf 1482931) (lf 1603340847750348836) (lf 3424597)) (node (lf 86871553228934) (lf 11658900734477227950124) (lf 139104127590573) (lf 3359103)) (node (lf 95119098552453) (lf 56630687948871) (lf 1007707) (lf 704547)) (node (lf 11879686309) (lf 16174948559) (lf 3424537) (lf 16107724912)))) (node (node (node (node (lf 286727) (lf 876640) (lf 286727) (lf 286727)) (lf 16040468655) (lf 188022327492630) (lf 3326251)) (node (lf 113810124972175) (lf 846777897163456660) (lf 132506789404901) (lf 3490145)) (node (lf 846764701211852940) (lf 1432179870104240174) (lf 131407143362735) (lf 131951059927056)) (node (lf 15503532199) (lf 12175328519692063703106) (lf 1153060609606910140) (lf 11274977320))) (node (node (node (lf 2483200005) (lf 16913358972) (lf 2483200005) (lf 2483200005)) (lf 35737416572945) (lf 53332555767885) (lf 3350935)) (node (lf 10403094675) (lf 1515701) (lf 16175145129) (lf 3309933)) (node (lf 53330676293657) (lf 1441187619047604256) (lf 141303419117745) (lf 1925144)) (node (lf 128104447402149) (lf 15906513101) (lf 3227907) (lf 126455917625396))) (node (node (lf 4764917767) (lf 132503030833297) (lf 1585320401323032608) (lf 3195211)) (node (lf 10182836929063844724740) (lf 16845856923) (lf 68727060930605) (lf 3506547)) (node (lf 1859747) (lf 1630403) (lf 1859795) (lf 16912728188)) (node (lf 1433763) (lf 14966972615) (lf 3326217) (lf 688195))) (node (node (lf 9740061023700435124228) (lf 1466515) (lf 1062977070777794724) (lf 3359063)) (node (lf 18143619751945) (lf 12685107381) (lf 9298240007368016167084) (lf 3473791)) (node (lf 125905424130181) (lf 12027736546106338197510) (lf 16846119099) (lf 15301640227)) (node (lf 11611185293) (lf 16174948497) (lf 3162395) (lf 786516)))) (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 16040452239) (lf 8255152219) (lf 3277107)) (node (lf 82209907429036952849055752) (lf 12416508055) (lf 16175145191) (lf 3391845)) (node (lf 990895282450497676) (lf 12953575583) (lf 62129856946257) (lf 1335320)) (node (lf 8486285992611741450374) (lf 1925325) (lf 25636585582) (lf 126455112319016))) (node (node (lf 11074084997) (lf 91882494582086001678942224) (lf 12839492374438441861204) (lf 3473729)) (node (lf 12013723795) (lf 12953526453) (lf 909419) (lf 3285391)) (node (lf 12953329823) (lf 141300197728433) (lf 9445818464106941382832) (lf 11275583528)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 3318163) (lf 138550545711156))) (node (node (lf 11208351879) (lf 132504104607889) (lf 8634112179769926238370) (lf 3342667)) (node (lf 98966046916740) (lf 68723839311931) (lf 110016824881924623630434348) (lf 3219847)) (node (lf 29139809902597) (lf 55531042086981) (lf 2105577) (lf 12080930868)) (node (lf 1925307) (lf 16040714383) (lf 3178773) (lf 786499))) (node (node (lf 92918464454789) (lf 33538661720085) (lf 1612349146651181126) (lf 3490135)) (node (lf 1261025489527685128) (lf 12953559221) (lf 1957999) (lf 9663963152)) (node (lf 6641602578041397330052) (lf 14027382981) (lf 68726792364093) (lf 876579)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 3326247) (lf 1925204)))) (node (node (node (node (lf 1597575) (lf 138553766936676) (lf 1597575) (lf 1597575)) (lf 62125695688745) (lf 16846151899) (lf 3473717)) (node (lf 7674638256168252850316) (lf 12819161239) (lf 15638257833) (lf 3539301)) (node (lf 105014032031895) (lf 864796144299262110) (lf 1657386792662171696) (lf 548888)) (node (lf 26940786663433) (lf 1794243) (lf 17249050865) (lf 138549740404776))) (node (node (lf 13221666949) (lf 106114751783057) (lf 16980353243) (lf 3178821)) (node (lf 1220629) (lf 4094124059) (lf 1958123) (lf 3441009)) (node (lf 1335331) (lf 9445602264933595545760) (lf 1007667) (lf 1294420)) (node (lf 483375) (lf 1695823) (lf 3449251) (lf 12885606464))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 59930162274341) (lf 3293521)) (node (lf 1252013892092182534) (lf 68723839311917) (lf 132507057823917) (lf 3441021)) (node (lf 55528894341157) (lf 15369609413) (lf 2056315) (lf 1335363)) (node (lf 4094042157) (lf 62128917192781) (lf 3293463) (lf 1925187))) (node (node (lf 1155085) (lf 1387141674136010772) (lf 128108608413863) (lf 3277149)) (node (lf 12550660251) (lf 12685058221) (lf 7584211023) (lf 13087408144)) (node (lf 1368103) (lf 1712325) (lf 14020088513050138345532) (lf 16107044899)) (node (lf 7449485359) (lf 119860928987282) (lf 3457321) (lf 15301640278))))) (node (node (node (node (node (lf 155653) (lf 16912449622) (lf 155653) (lf 155653)) (lf 11879702695) (lf 1531270608053633044) (lf 3244331)) (node (lf 13758734477) (lf 846777897163571348) (lf 1044962122311188646) (lf 3408225)) (node (lf 12684845205) (lf 1564735) (lf 132507192058063) (lf 126453501706256)) (node (lf 10847144907794593103878) (lf 745549) (lf 139105067049149) (lf 105564391079976))) (node (node (node (lf 1409359877) (lf 16107044971) (lf 1409359877) (lf 1409359877)) (lf 62125695672361) (lf 53332555817045) (lf 3211583)) (node (lf 5570224147) (lf 104465551376534) (lf 15638241449) (lf 3506535)) (node (lf 1318945) (lf 11806208975238779502624) (lf 141303419363565) (lf 15301640216)) (node (lf 1333091880732491784) (lf 6241755205) (lf 3187075) (lf 12080300084))) (node (node (lf 2617319431) (lf 132503030833321) (lf 193520556802128) (lf 3293511)) (node (lf 46730922074117) (lf 12819325083) (lf 62129722662989) (lf 3359091)) (node (lf 1351843) (lf 680003) (lf 2056419) (lf 1294443)) (node (lf 1417379) (lf 14966989007) (lf 3178761) (lf 15772155968))) (node (node (lf 22541666164741) (lf 12550840499) (lf 1062977070778040516) (lf 3473749)) (node (lf 18143619768341) (lf 106115557187765) (lf 130307497500845) (lf 3383707)) (node (lf 125905692598437) (lf 47834057990151) (lf 1007675) (lf 1335382)) (node (lf 12685025453) (lf 14027448465) (lf 3473689) (lf 16912449603)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 1540278906820018198) (lf 3522863)) (node (lf 113811198828687) (lf 12416606375) (lf 15638257893) (lf 3514795)) (node (lf 990879889287708812) (lf 12953575611) (lf 1080995317913600174) (lf 138548129792016)) (node (lf 127004935774343) (lf 1695949) (lf 1153060609606779068) (lf 11274993704))) (node (node (node (lf 4630683653) (lf 138554572243056) (lf 4630683653) (lf 4630683653)) (lf 62126769446953) (lf 68725987057749) (lf 3375425)) (node (lf 12013707411) (lf 12953526441) (lf 1908905) (lf 3342701)) (node (lf 53330676293649) (lf 1441187618913386528) (lf 9445818464107210014928) (lf 16107044888)) (node (lf 128104984289447) (lf 14832738501) (lf 3252619) (lf 12080472116))) (node (node (lf 4765048839) (lf 106114751733905) (lf 1859683) (lf 3244363)) (node (lf 10182981059645083369476) (lf 9224227824150620029082) (lf 68726792429645) (lf 3252619)) (node (lf 1351717) (lf 1728707) (lf 1859763) (lf 11274616867)) (node (lf 1532079) (lf 16040714439) (lf 3440913) (lf 1597524))) (node (node (lf 92918464454791) (lf 1482805) (lf 1892455) (lf 3408215)) (node (lf 10330320810210796666888) (lf 139100906021045) (lf 8855504637150434525356) (lf 3506559)) (node (lf 125906229502117) (lf 15503843527) (lf 1135045110511911098) (lf 15302156388)) (node (lf 15906218149) (lf 1728595) (lf 3277089) (lf 15301640276)))) (node (node (node (node (lf 1597573) (lf 15301697636) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 6241869851) (lf 3375413)) (node (lf 6493974569610265067656) (lf 12819259559) (lf 16175145191) (lf 3424613)) (node (lf 990895282853150860) (lf 106115691307167) (lf 62129856946225) (lf 11274616856)) (node (lf 1384489) (lf 1695939) (lf 210014909087806) (lf 11275165736))) (node (node (lf 10000375941) (lf 106114751783081) (lf 12839492374438441861196) (lf 3506497)) (node (lf 14161207443) (lf 12416622761) (lf 876643) (lf 3342703)) (node (lf 106113677910161) (lf 141300197695665) (lf 9445818463007429755056) (lf 12080889908)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 3326211) (lf 12885450816))) (node (node (lf 11208417415) (lf 7084346957107568115856) (lf 1876069) (lf 3178833)) (node (lf 1237015) (lf 68723570860085) (lf 110016824868412175078228012) (lf 3375485)) (node (lf 55528894308389) (lf 55531042021381) (lf 17248886969) (lf 12885426211)) (node (lf 1053944579064430754) (lf 1712209) (lf 3277077) (lf 1597536))) (node (node (lf 9731907717) (lf 1387141674136125476) (lf 1612349146651181094) (lf 3539287)) (node (lf 1261025489527668744) (lf 139101174472885) (lf 7584211047) (lf 10939924496)) (node (lf 8412490009117514285188) (lf 1630405) (lf 1711436586065690716) (lf 1925155)) (node (lf 1433647) (lf 6107619411) (lf 3375401) (lf 16107044948)))) (node (node (node (node (lf 1335443) (lf 15435915366) (lf 1335443) (lf 1335443)) (lf 35737416622097) (lf 14967070875) (lf 3506485)) (node (lf 7674638256168252850312) (lf 104465954128038) (lf 16175145189) (lf 3359079)) (node (lf 7010483411371519295630) (lf 1581121) (lf 13577312605488510795824) (lf 1597464)) (node (lf 10920688686960707141640) (lf 1925339) (lf 17249050817) (lf 105565196386356))) (node (node (lf 13221798021) (lf 132504104607919) (lf 16980353229) (lf 3227973)) (node (lf 29138736029715) (lf 4228341811) (lf 1925347) (lf 3457393)) (node (lf 303139) (lf 9445602264933327044768) (lf 811091) (lf 1294422)) (node (lf 876591) (lf 5436465223) (lf 3482023) (lf 12885688384))) (node (node (lf 1122313) (lf 3959857203) (lf 1603340847750594628) (lf 3342673)) (node (lf 1252047976952643590) (lf 68723570810925) (lf 139104396091597) (lf 3473789)) (node (lf 55528357404677) (lf 15369543813) (lf 1024123) (lf 1597603)) (node (lf 7315267629) (lf 62128917192721) (lf 3326231) (lf 1597547))) (node (node (lf 9731940485) (lf 103916265447589) (lf 127008828350631) (lf 3293533)) (node (lf 14698143899) (lf 139100905971885) (lf 7584210991) (lf 9664364560)) (node (lf 56628003282983) (lf 1613961) (lf 1711436585126035516) (lf 16107462768)) (node (lf 4228243495) (lf 51132995625029) (lf 3506473) (lf 15435874390))))) (node (node (node (node (node (lf 286725) (lf 15301640288) (lf 286725) (lf 286725)) (lf 12819243183) (lf 1531274456545656852) (lf 3260715)) (node (lf 87420906365063) (lf 828761849185206420) (lf 1071984270166769830) (lf 3440993)) (node (lf 12684845197) (lf 4362592315) (lf 132507192058031) (lf 9664552976)) (node (lf 11745435815) (lf 647235) (lf 139104127525053) (lf 11274838056))) (node (node (node (lf 2483101701) (lf 16108052592) (lf 2483101701) (lf 2483101701)) (lf 35737416605713) (lf 68725987057755) (lf 3277119)) (node (lf 82814444134824463330082835) (lf 12953526453) (lf 1974505) (lf 3539303)) (node (lf 35736342700049) (lf 1441187619047702576) (lf 141303419363505) (lf 15435874328)) (node (lf 97318121824421) (lf 7315497029) (lf 3195139) (lf 12080382004))) (node (node (lf 4764803079) (lf 106114751766673) (lf 193520556802080) (lf 3342663)) (node (lf 46732801155093) (lf 16845889723) (lf 62129722662957) (lf 3391859)) (node (lf 1368227) (lf 811075) (lf 2056403) (lf 1925278)) (node (lf 1532077) (lf 16040730831) (lf 3211529) (lf 131954281152576))) (node (node (lf 22541666230281) (lf 12148170899) (lf 1062977070778040484) (lf 3490133)) (node (lf 13745439023113) (lf 12953559227) (lf 139104127393965) (lf 3408255)) (node (lf 99517145063557) (lf 56630687883271) (lf 16980599003) (lf 786467)) (node (lf 15906250925) (lf 14027432081) (lf 3490073) (lf 16913031292)))) (node (node (node (node (lf 1106053) (lf 16107044960) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 188022327394326) (lf 3211569)) (node (lf 927837190414786694) (lf 12819308711) (lf 15638257893) (lf 3539297)) (node (lf 990895282853200020) (lf 106115691405471) (lf 1076488969238724782) (lf 1294360)) (node (lf 15503581351) (lf 1679555) (lf 1139548160517701820) (lf 11275075624))) (node (node (lf 4630814725) (lf 62125695639569) (lf 68725987057741) (lf 3408193)) (node (lf 14161191059) (lf 1581241) (lf 1925227) (lf 3162479)) (node (lf 1297089473536073744) (lf 141300197744817) (lf 9445818464107210014896) (lf 16912449560)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 3260675) (lf 15772057652))) (node (node (lf 10134560903) (lf 132504104607913) (lf 6913040483) (lf 3260747)) (node (lf 12147925139) (lf 1548349) (lf 68726792429613) (lf 3449251)) (node (lf 29140078370853) (lf 1859779) (lf 1728691) (lf 11275624488)) (node (lf 1925295) (lf 13893165199) (lf 3391763) (lf 704579))) (node (node (lf 9731907719) (lf 33538661834789) (lf 61029808365639) (lf 3424599)) (node (lf 1261025489527685140) (lf 16980091067) (lf 9298240007368015970476) (lf 3539327)) (node (lf 125905692565637) (lf 15503777927) (lf 2072701) (lf 15435874339)) (node (lf 15906349229) (lf 5839167571) (lf 3211559) (lf 15435874388)))) (node (node (node (node (lf 1204359) (lf 15772450916) (lf 1204359) (lf 1204359)) (lf 35737416622121) (lf 14967087323) (lf 3391797)) (node (lf 7674566190327676371080) (lf 12819259543) (lf 1908967) (lf 3457381)) (node (lf 105014166282391) (lf 12819325087) (lf 62129722499121) (lf 12080021528)) (node (lf 26940786663461) (lf 1794255) (lf 25636585534) (lf 15771959336))) (node (node (lf 11074117765) (lf 97318524493969) (lf 12839492372788973043788) (lf 3522881)) (node (lf 14161240211) (lf 12953526441) (lf 1007723) (lf 3375473)) (node (lf 12953329809) (lf 7121298999747529801888) (lf 1007715) (lf 12886196288)) (node (lf 8560118009301034107016) (lf 15906480269) (lf 3350935) (lf 13087801408))) (node (node (lf 13355901063) (lf 8855301943827497320616) (lf 59930162520133) (lf 3211601)) (node (lf 47830433718291) (lf 35738221977645) (lf 139104396091621) (lf 3391869)) (node (lf 55528088969221) (lf 11953868503918561476612) (lf 2105529) (lf 12886237248)) (node (lf 1417261) (lf 62128917192783) (lf 3211543) (lf 15301640259))) (node (node (lf 11342520453) (lf 1387141674136125460) (lf 1612345298024710182) (lf 3178845)) (node (lf 155037179789339) (lf 12953559213) (lf 62129856897103) (lf 98965710602256)) (node (lf 8412526037914533249156) (lf 1712327) (lf 1711436586065690684) (lf 1335403)) (node (lf 3288719399) (lf 5839151123) (lf 3408169) (lf 16912449620)))) (node (node (node (node (lf 1597587) (lf 15772467302) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 14698569883) (lf 3522869)) (node (lf 7674638256168252833928) (lf 104465954128022) (lf 132506789388457) (lf 3408231)) (node (lf 8191210140627843104918) (lf 35738356260913) (lf 13577312605488510795824) (lf 688152)) (node (lf 1333091880732508196) (lf 1053962173398220994) (lf 17248952513) (lf 12080144436))) (node (node (lf 7231862348606289805445) (lf 132503030849681) (lf 138553297944780) (lf 3293509)) (node (lf 46730922074131) (lf 12819341499) (lf 2056427) (lf 3482023)) (node (lf 319523) (lf 9445602263833815416992) (lf 811059) (lf 1294432)) (node (lf 876603) (lf 7449747535) (lf 3514795) (lf 125357211287616))) (node (node (lf 13745036271623) (lf 3557187603) (lf 1603340847750594596) (lf 3375445)) (node (lf 10671546515) (lf 11658630518499585720364) (lf 139104396091565) (lf 3506557)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 8389615707) (lf 688163)) (node (lf 4094009381) (lf 12396644407632502292496) (lf 3375385) (lf 1925315))) (node (node (lf 11611021453) (lf 101716973625493) (lf 131407143297191) (lf 3342685)) (node (lf 14698111123) (lf 16980091061) (lf 7449927759) (lf 9664380944)) (node (lf 56627600613383) (lf 1712265) (lf 141304224768237) (lf 16912449571)) (node (lf 7449468967) (lf 51132995510293) (lf 3522857) (lf 876630))))) (node (node (node (node (node (lf 155655) (lf 15435874400) (lf 155655) (lf 155655)) (lf 11879702671) (lf 188022327492678) (lf 3309867)) (node (lf 96217938927759) (lf 846776247694688404) (lf 1071983720075411622) (lf 3473761)) (node (lf 14832378005) (lf 4362592303) (lf 132507191861423) (lf 15771762704)) (node (lf 11342766215) (lf 745551) (lf 1153060609606910172) (lf 13087604776))) (node (node (node (lf 4630585349) (lf 16912449643) (lf 4630585349) (lf 4630585349)) (lf 62126769446957) (lf 68725718605909) (lf 3326271)) (node (lf 10134659219) (lf 12416622761) (lf 16175145129) (lf 3178861)) (node (lf 53328528744465) (lf 1441187619047702560) (lf 141303419347121) (lf 876568)) (node (lf 92919941079177) (lf 7315628109) (lf 3219847) (lf 125356405981236))) (node (node (lf 2617434119) (lf 132504104607917) (lf 193520556703776) (lf 3162443)) (node (lf 46732801122309) (lf 12550824091) (lf 68727060930637) (lf 3424627)) (node (lf 1466531) (lf 1614019) (lf 2056371) (lf 16107421808)) (node (lf 1925293) (lf 14027448463) (lf 3293449) (lf 138551351017536))) (node (node (lf 9739988966106397196292) (lf 1532083) (lf 1044961022799544484) (lf 3539285)) (node (lf 18143619768329) (lf 139101174472891) (lf 9298240007368016167116) (lf 3441023)) (node (lf 125906229469349) (lf 12027664488512300269574) (lf 16980598971) (lf 1335392)) (node (lf 12684992677) (lf 132505178579089) (lf 3522841) (lf 704596)))) (node (node (node (node (lf 1204357) (lf 16912449632) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 6241869907) (lf 3227955)) (node (lf 927837191354310790) (lf 12819308695) (lf 128108608659625) (lf 3375461)) (node (lf 990895282853200012) (lf 12953575599) (lf 1974385) (lf 286744)) (node (lf 15503515783) (lf 1794253) (lf 1153060608667254972) (lf 125355600674856))) (node (node (lf 10000343173) (lf 62126769446929) (lf 68725718556749) (lf 3440961)) (node (lf 10403111059) (lf 1515689) (lf 893035) (lf 3211631)) (node (lf 10805829777) (lf 141300197744801) (lf 8892402629997261095088) (lf 1294371)) (node (lf 8560118009301034123428) (lf 13758931085) (lf 3293443) (lf 131953475846196))) (node (node (lf 11208302727) (lf 132503030800529) (lf 15504023779) (lf 3293515)) (node (lf 12147925125) (lf 35738222026805) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 55528357437477) (lf 1613893) (lf 137454121795762) (lf 12080021539)) (node (lf 1532067) (lf 16040845519) (lf 3522835) (lf 1597526))) (node (node (lf 11342520455) (lf 33538661834773) (lf 61029808136231) (lf 3473751)) (node (lf 1261021641035644936) (lf 106115557138605) (lf 9298226494919463764140) (lf 9663873040)) (node (lf 125906229436549) (lf 1035941177349128326) (lf 68727732019293) (lf 15436374118)) (node (lf 15906218125) (lf 6107603027) (lf 3227943) (lf 876628)))) (node (node (node (node (lf 1335431) (lf 131956697071716) (lf 1335431) (lf 1335431)) (lf 26941189333009) (lf 14967070931) (lf 3424565)) (node (lf 7674638247921714299016) (lf 12013854871) (lf 15638257833) (lf 3506533)) (node (lf 87421577519247) (lf 12819226783) (lf 1657386792662171728) (lf 12885426200)) (node (lf 22542605918217) (lf 1925327) (lf 25636487230) (lf 131952670539816))) (node (node (lf 11074183301) (lf 132503030849705) (lf 12839492374438441812044) (lf 3547567)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 1941739) (lf 3408241)) (node (lf 105563922088080) (lf 9445602264933595545776) (lf 1007699) (lf 1294403)) (node (lf 385069) (lf 8707854109071898083468) (lf 3416479) (lf 12885590080))) (node (node (lf 13356032135) (lf 8855301943827497320592) (lf 55531981545509) (lf 3244369)) (node (lf 47830433718279) (lf 68723839311925) (lf 132507057823949) (lf 3416479)) (node (lf 29140078338053) (lf 11953940561512599404548) (lf 17181769912) (lf 548899)) (node (lf 3288703013) (lf 53331750412305) (lf 3277079) (lf 15302418532))) (node (node (lf 11342585993) (lf 1387137825643986964) (lf 1612349146650951718) (lf 3195229)) (node (lf 10671579283) (lf 16980123837) (lf 62129856897071) (lf 105562780467216)) (node (lf 8412526040113556504708) (lf 1630345) (lf 1711436586065559612) (lf 1925283)) (node (lf 4228259887) (lf 14698569875) (lf 3424553) (lf 786518)))) (node (node (node (node (lf 873787397950718084) (lf 131956831289446) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416605737) (lf 9224371956933029675162) (lf 3178813)) (node (lf 1204243) (lf 101167016493206) (lf 1908965) (lf 3424615)) (node (lf 8191210140627843072142) (lf 35738356260897) (lf 1657386792661942320) (lf 704536)) (node (lf 1333088032240467976) (lf 6241787981) (lf 141304157569216) (lf 13087703092))) (node (node (lf 1105927) (lf 106114751766697) (lf 14967062734) (lf 3342661)) (node (lf 46732801122323) (lf 12685107355) (lf 1941613) (lf 3506545)) (node (lf 417827) (lf 565315) (lf 679987) (lf 15302115428)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 3547567) (lf 126456722931776))) (node (node (lf 22541666164743) (lf 11289668610479358230546) (lf 1603336999258325028) (lf 3391829)) (node (lf 10671546503) (lf 11658900736126696767532) (lf 139104127590605) (lf 3539325)) (node (lf 99517413531813) (lf 1630279) (lf 8389615675) (lf 1335380)) (node (lf 7315365933) (lf 12396716465226540220432) (lf 3408153) (lf 16107044931))) (node (node (lf 13758505101) (lf 103915996881045) (lf 1071984270166999238) (lf 3318163)) (node (lf 102815008776339) (lf 16980091053) (lf 7449927727) (lf 9664462864)) (node (lf 10846892702916925472774) (lf 1044949476048404616) (lf 139105067180253) (lf 16912769148)) (node (lf 7449600047) (lf 1531274456545771588) (lf 3162411) (lf 1925206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a12416c361080d 0xa72417c5e10d9a 0x156c2ca483184c2 0x20d61f684089067) (w 0x20de0f381e90211 0xdfa41cc5370b29 0x1b5c348483b8932 0x103241fc6b7107b)) (q (w 0x3c42ee85c10cd2 0x210e06282749083 0x1b52422c6e30cd1 0x212634188478dae) (w 0x10b4425c4450ae6 0x18c005484d8996 0x10541ce484f80be 0xece084810d0766))) (q (q (w 0x164a20ac54b0901 0x21142ee485189e6 0x102242ac40910a7 0xfb420048578a7e) (w 0x216e37186e090b3 0x166c3dd485d8da6 0x74a430c80f10bf 0x11c2186c30d0626)) (q (w 0x1b8c32e4313889a 0x101c432c66910c7 0x21a636b862c90cf 0x1a02435c6d10c91) (w 0x21be370886d8dc6 0x1b0c2a04871888e 0x1b842ca46c38b82 0x185a439c62b0b82)))) (q (q (q (w 0x1a0422348758d9a 0x1a8435e866e90ef 0x21ee36b865e90f3 0x127c391487d8d06) (w 0x21b6436866890ff 0x1a2c3444881880e 0x111c442c6331107 0x22264348614910f)) (q (w 0x222e2db861504ed 0x1982446c55b0b21 0x186c13b488f8d9a 0x1642448c6650b7a) (w 0x1b3c30f48938a6e 0x225e2de86ea912b 0x74a44cc8870655 0x50c0af8167102a))) (q (q (w 0x2276371862a9137 0x1b842e0862b0651 0x22862ea80d8913f 0xc8c317887504f1) (w 0x21d611f81d28647 0x1f1a451c3030651 0x13cc2ad87c50b32 0x1642452c5970b2a)) (q (w 0x1b8c35a48a78a72 0x22ae26a858e9153 0x193a2d8c5b10bb1 0x6fc1c486070cfe) (w 0x22b613282828bb3 0x162a457c3030539 0x16d430448b185e6 0x20e42034609837e))))) (q (q (q (q (w 0xc440c382a09167 0x22de29e845e916b 0x101a45cc2fd0b15 0x159c0e948bb86be) (w 0x228e31788a2917b 0x22fe2de8689088d 0x176a460c4f30b2d 0x7840e945db8b6a)) (q (w 0x231636b86149187 0x231e21d84db0b1d 0x2326332868b0c35 0x198a465c8910805) (w 0x100c466c6950d7a 0x9a400f48cf88be 0x234e0c4848491a3 0xa8246ac2fd0505))) (q (q (w 0x98446a48d7830a 0x2366260872291ab 0x165a44ec89d0dc1 0x236e279889f913e) (w 0x199246ec8890655 0x10ac39648df8d16 0x50c0a281b091c3 0x239625f858e91c7)) (q (w 0x1652473c6e30d35 0x153414f48e98ac2 0x23ae29c85948a9b 0x100a476c4390739) (w 0x181c0df48ef8a7e 0x22a645486e08c0f 0x23ce2cb88f18a3e 0x6ca47ac8a90b25)))) (q (q (q (w 0x107a47bc4990316 0x9da20fc3f701fa 0x1b8430a85950a72 0x18ac31685c10b6e) (w 0x23ee12181b491f3 0x19a437088390811 0x237413c48fd8b82 0x167a47fc1530456)) (q (w 0x1b642bb49018a5e 0x24162ad85769207 0x1faa483c1230655 0x21742ba490988ca) (w 0x243615487149217 0x17d2434c8690da9 0x244630a890f8dae 0x46c1e4841b087d))) (q (q (w 0x15a42a74913823e 0x245e29f8274922b 0x14041c4886b0d5d 0x19b2435c3070d5f) (w 0x101c37389198d9a 0x247636585a89237 0x236248fc00b0c06 0x7ac27648d988c6)) (q (w 0x74a490c46308ce 0x14fc13b492385f6 0x16dc3348615080e 0x6742f985f50b82) (w 0x1b342fb492582a6 0x248e1758922924f 0x247432549298506 0x15da48ec3890016)))))) (q (q (q (q (q (w 0x15da495c5b70daa 0x1b542ba48499092 0x24be365864a925b 0x118a498c2610509) (w 0x137c232493389be 0xbb417f81d2926b 0x23b621d88ec926f 0x7c2728039076d)) (q (w 0x3e4054839d03a6 0x24dc089810f01f6 0x159420f493991da 0x1fc03d839d003e) (w 0x4bc20fc8ed1272 0x24f60a9845e9277 0x16ca49fc86f0b29 0x99405b45b38b6a))) (q (q (w 0xffc29d845a816f 0x16d62db865f0d22 0xa0c18a81e703a5 0x25061308831050a) (w 0x153a4a1c0cd003d 0x220c221494584ce 0x1b4a4a4c6eb128f 0x14442c8494b908a)) (q (w 0x1b9c221894d8ae6 0x17042dc86810da6 0x10ac20386690cda 0xfb42cd872d0ab6) (w 0x236625f88d8929f 0x167a4a8c68b0ce1 0x1c7438f872b129e 0x63420f495386be)))) (q (q (q (w 0xf6c09186ef0e1a 0xd24221844507a6 0x107e3948057028a 0x2352456c0cd1159) (w 0x15642ca4955819a 0x2b414e854f0606 0x4324abc269014e 0x1564091854f016a)) (q (w 0x1c324acc5950652 0x2564181829d01ba 0x2324abc26912ae 0x3dc0868121025e) (w 0x249439149598e1a 0xd3c2be846312b7 0x2e405684030a9e 0x2434148828d12b2))) (q (q (w 0x18ac0bc826912ae 0x1b9c33485c10cba 0xfb4203866d0b72 0x8ac0a28729126e) (w 0xdc233895a92af 0x67201cc0b90072 0x10742a7495982a6 0xd42be839d0222)) (q (w 0x256e233846309be 0xe44ac872306b6 0xd7c1a4890d0516 0x74a4aec72902f2) (w 0x13844ad895f84ce 0xe44ac872308c6 0x1ca449b835f0692 0x258606788d492b7))))) (q (q (q (q (w 0xdcc4b0895b0e29 0x8ac4ab801f12ba 0x6240c68713126e 0x17cc340841f0842) (w 0x254c20386690b82 0xd24395894f0e2e 0x11e402b8179028a 0xfb41b5872908f6)) (q (w 0x107e1af871d0e3e 0x11142bb831f1065 0x16e434086d30dce 0x101c334866d0b82) (w 0x1cb42ad842b12a7 0x107c2ce85990e2e 0x1c741af871f07da 0x156c1f68952883f))) (q (q (w 0x1cb438f89538856 0xd7c2ce85990e2e 0x156c2b949578e3a 0xecc0c6893692b7) (w 0x100422280b90246 0x19a42e0865d0d02 0xd2421f841b080e 0x107c1e48729028a)) (q (w 0xd7c38e871f07da 0x1c5448688308767 0x253c1d9859e8837 0x1c744ab872b0e3e) (w 0xdcc01e43b386be 0xe404081eb06ee 0x7c0e9822b0b1a 0x99c38989370836)))) (q (q (q (w 0x634149829704d2 0x105c2b2854f0312 0x166c38b871f087e 0xecc210842b0e5a) (w 0x107c1e489570e56 0x5e40a2835f0692 0x1ca423d847900ae 0x15942a740398e3a)) (q (w 0x74a14bc43f082e 0x15942b3839d09ca 0x23b449b858f0b16 0x5141e4c18d0767) (w 0x14ac39544178e52 0x156c2b984bf11b2 0xdd420b872d0856 0x11e41a4836b06e6))) (q (q (w 0x1b4c01c847b08fa 0xd7c20386690b82 0x118201cc71d07da 0xc2c19c441782a6) (w 0xe601c871e8837 0x107e2228885064d 0xc9a440c8810889 0x236613a88859112)) (q (w 0x14aa424c8490889 0x1112476c53103ca 0x14c43f9494f90da 0x21a42ba495786ea) (w 0x111a4aec2d70656 0x1a242c885750a22 0x16dc2de86e10daa 0x18ac31686330b82))))))) (q (q (q (q (q (q (w 0x8ac3c449638ab6 0x1e8416b89630656 0xcaa4b1c7b70252 0x259e29889658426) (w 0x18b425f85b71259 0x84c3f9832b0a56 0x1e8416b837512ae 0x1edc094847d08f2)) (q (w 0xab42ad82a912c6 0x54c484492d8312 0x16dc30a82730296 0x257419584bf0c5a) (w 0x16fc2f3490985ae 0x24b649680388bcf 0xcf419d82f50619 0x84c4ac49578262))) (q (q (w 0xa7406980f092c7 0x1bec185812700ca 0x1fc4123825103a6 0x14ec20387e684a3) (w 0x9443f984c108ba 0x16ec33486910bc6 0x17d42fc85c10b6e 0xd7c10189630be6)) (q (w 0x1e240a98179028a 0x1a461ed844684a3 0x155a047c08f0135 0x1b62496c92d08f2) (w 0x15cc2028969911e 0x119423384bf069e 0x15dc29b840092d7 0x16e42de86d90cca)))) (q (q (q (w 0xce24b6c6170c36 0x16a4005496f8262 0x198420049718b56 0x1b6429f89738b72) (w 0x25d64b6857704ea 0x155a4bbc3750a55 0x101c3dc8979855a 0x100432e85c10cd2)) (q (w 0x25ee215835f0a7e 0x52c23484070ff1 0x15cc13b84bf0982 0x16f433486d90c36) (w 0x198433285c10b72 0x156c21584010cba 0x130423187f88cc3 0x25ac3fc497d897e))) (q (q (w 0x9dc4b5c14b02a6 0x15cc36c85b90c2e 0x10ac33083ed12fa 0x219c20046618ab6) (w 0x1984400497f87da 0x101425f834f12ee 0x16f436c86650ae6 0x9dc30b861b0b72)) (q (w 0x11f423c897b12d6 0xb5c1af897f08f6 0x185e215855b12ea 0x1002332c90f0cbd) (w 0x197c13b890f8a7e 0x5e40cf496b8c2a 0xe4062861692ef 0xf4c2954617925a))))) (q (q (q (q (w 0x25fc30b878a92f7 0x624215835f018a 0x47230bc039125a 0xb342bb498181f2) (w 0x254c156879a9307 0x20024c2c35f0f46 0xaa44c2497d92fa 0x11e449686170aae)) (q (w 0x24b603280f08c2f 0x261606282d712e9 0x14ba4c3c6090d65 0x262e1e98989897e) (w 0x250a4c6c3a50ae5 0x257c14e4943806e 0x10124c7c145031a 0x98414049918172))) (q (q (w 0x2656162854e9327 0x5140e9898f04ce 0x16fc2fe4997831a 0x43a4ccc1a10bfb) (w 0x16fc30e499b81f2 0x247e48f81be8b7f 0x264a4cec4bf0ae5 0xaa4498499f82d6)) (q (w 0x268e062896a9343 0x10140a5834f08cd 0x268e062865f1346 0x25b629c896d04e9) (w 0x26164c282d7018a 0x10024d2c603037d 0x14fc4d3c57312d2 0x192c1c449a98a72)))) (q (q (q (w 0xb8e17181d29357 0x26b617c82e903a5 0x1b541ff85370aed 0x1aea4d7c5b70cbe) (w 0x26c634386bb8d7a 0x26ce45c8547050d 0x26d630a86d70bbd 0x9da4dbc22b12b1)) (q (w 0x26e630a865f11de 0xa0a4ddc12f0139 0x79c14149bd806e 0x27060628276937f) (w 0x20c24e1c2a91325 0x138423249c58552 0x272643d85de938f 0x168400549cb8806))) (q (q (w 0x250c14149cd8b46 0x98415489ad1386 0x15c4148943831a 0x184a4e7c349028a) (w 0x1af42fc49d1908a 0x266a4eac5e313a7 0x14ac0e984ef076a 0x20ac1f4855511da)) (q (w 0x18e41ab8453136e 0x1d2409785a10b46 0x354166800b0e16 0x10a4013805f00ca) (w 0x3cc07682790842 0x17cc309896b1372 0x19ac2e085b70bba 0x1f1c09488bb0cd2)))))) (q (q (q (q (q (w 0x6240c682ad0f32 0x11f423c8179028a 0xfb43f1877d1052 0x214c20544ef818a) (w 0x153c20c811c9177 0x7c1fb80fd025e 0x1c2c1b5835b073a 0x177c079874900ca)) (q (w 0xeb4201865f0b6e 0x20642338465069e 0xa34145879902a6 0xd2409481890522) (w 0x11ec23c8057028a 0x52c06283ed1052 0x200c4e787b109de 0xab43e340fd8072))) (q (q (w 0xb344cd40fd81fa 0x7ac03f827903a6 0x119c23189210296 0x84c1668334823b) (w 0x20640a9895904f2 0x1d243858311023a 0x4764148123024e 0x17c03180d51239)) (q (w 0x111c07980ed07aa 0x184c3408799023a 0x6240c685dd0be6 0x10a421186690b82) (w 0x25fc203882b0842 0x5e40a287c70b3a 0xfb43f1877d104e 0x164208ec557018a)))) (q (q (q (w 0xef420cc671112e 0x27042238539080e 0x192c1ab838902a6 0x16a42d185ab0c72) (w 0x18c06a800b0b42 0x3cc076840300be 0x1774309865d0d02 0x10a409480c507da)) (q (w 0x119c40c44ef8846 0x101a32fc14b02a6 0x23b61af889787da 0x17042db84ef12d5) (w 0x197c47686690cd6 0xdcc08e81890f32 0x273c3d880c501fa 0xe423d847906be))) (q (q (w 0x1f8c3be88271006 0x476062897e81fb 0x34c206465f8856 0x26e62df89c091db) (w 0x273e20089c901d9 0x140416e88950d59 0x12bc0ff83bd0a22 0x20cc2c881df056e)) (q (w 0x1b9c22185770ae6 0x17042dc86810da6 0x254c20386690cda 0x10ac235835f0ab6) (w 0x4fc4e046ad87da 0x197c35648958276 0x26a4330465f86be 0x6243c5837312fa))))) (q (q (q (q (w 0x31423d847906be 0x26143dc859d1002 0xe430b865f0856 0xcbc196808e8cc3) (w 0xd244a1408f8622 0x1ffc356c057028a 0x3f432f86610f46 0x5144a140fd8072)) (q (w 0x1986098873a8cbf 0x52c0a984670f79 0x1b4431183089287 0x13e427d83890c92) (w 0x14e412d85910b2a 0x100c1a789431382 0x108c32f879b018a 0x11e402b83490852))) (q (q (w 0x1f0c3e087b308f6 0x19a42e0865d0c26 0x101c33685b90dce 0x6243c1835f07da) (w 0x197c08e879a8c47 0x1ee43e187c50c46 0xe402b835f0692 0x47607e85990b36)) (q (w 0x268c4b581530ff1 0x1a0c2224623818a 0x6243c586230b6e 0x25fc094847b08f2) (w 0x208a311c0c506be 0xd5c2f984ef136e 0x2c2d085a30c72 0x35406b8613112a)))) (q (q (q (w 0x9c214833f01da 0x100c09485dd01e6 0x13be1f680c50cba 0xf6c1eb88230711) (w 0x170c32584ef00d2 0x16842d485a30b56 0x35c013833f0016 0x2254201844701aa)) (q (w 0x197434080ed01e6 0x19a42e085dd0c26 0x5e41af83ed080e 0x10a406281290b32) (w 0xe72277c6230846 0x24e408783e501f6 0x17822d0c937025e 0x192631785a38d9a))) (q (q (w 0x168439d465f81da 0x1ffc04f801f00f6 0x178406d80ec813f 0xf5422386850b72) (w 0x16ac2ea864b0712 0x213c2d285a90b4e 0x17c03286fd013e 0x1d843fe80c50692)) (q (w 0xb2a04fc1290f9a 0xe740e980fb04ce 0x119449a89c70afa 0xc0c0a587f90e76) (w 0x17e4194819b136e 0x178c2dc85bb0c5e 0xdac04f80f30bc2 0x6343c589370456)))))))) (q (q (q (q (q (q (q (w 0x13bc3ff88010312 0x188c21084290846 0x5e40a28349018a 0x166423d847900ae) (w 0x234414b409f8252 0x1bd42d0893b00f6 0xf4c1ed836b0e66 0x1a0422284470842)) (q (w 0x101c334818d0b82 0x1e8c3d687af07da 0x15c0a2835f0692 0x7a277c12908f6) (w 0xaa42d3c95512c2 0x13bc02b81450692 0x3f42cc811d013e 0x1084440409f8072))) (q (q (w 0x12f43ff858707da 0xd240c683b3096e 0x27c1b5814506be 0x47601c812901fa) (w 0xf22277c2ad0f71 0xd2415681450f86 0xdac08e84790aae 0x261a04fc0fd013e)) (q (w 0x16540ff8501060a 0x1fc41d940fd8b22 0x4760a2834906d6 0xece07989b504ed) (w 0x4760c6809f0239 0x1fac2a7857d08c5 0x17dc20389b707d6 0x1a142e085b90cd2)))) (q (q (q (w 0xf4c1b884470d02 0x1fcc2cd87b706be 0xd6423143718b32 0x15942be839d0793) (w 0x26dc1f587eb0a9e 0x16e433485f7080e 0xd2434086850b82 0x166c3db87f106be)) (q (w 0x1ce22ddc5990fe6 0x1bec3f883491276 0xdc42dd844707b6 0x1e241b587e7052e) (w 0x1e840c4818d0516 0x11e402b8179028a 0x4a42cc87f308f6 0x27c08e859b0f6e))) (q (q (w 0x169a14bc2a90072 0xa5c02b81450692 0x5c401a85a086e3 0x119c39c86fb09c2) (w 0x1fac1ed842108c6 0x1a044db8447088a 0x1e243d087f10be6 0x180c01089708b43)) (q (w 0x75413481bf003e 0xc141838997053a 0xfd406980d70606 0x101c206883907d6) (w 0x16842e086690dc2 0x6341b583730fce 0x5141af83490312 0x1d7423d805702f2))))) (q (q (q (q (w 0x1fcc3f887ef0f92 0x11e414b81290b32 0x4742cd87b706e2 0x24a208ec039013e) (w 0x111214bc14504c2 0x1a2422243718d02 0xfae19586330b7a 0x168605c82f10505)) (q (w 0x169e04f87f10d59 0x13043f5837308c5 0x11ec08e87f5097e 0x44a2ddc09f08f2) (w 0xdc4c780e10262 0x74c0b8830b001e 0x119c49083b503d6 0x15c0a2837308c6))) (q (q (w 0xab40c4847b08f2 0xcd409a86fa8b7b 0x153c4928293045a 0x3c01e83f90172) (w 0xf60bc835f0692 0x153c05a80ad0221 0x15ac01e801f04d2 0xe3c0e281e503d6)) (q (w 0xd2427384e9076a 0x143c3f88057028a 0x34c4c7403d8fd6 0x49c032830b1082) (w 0x1fc04186fb03a6 0x1e243f88145076e 0x249c2e540838312 0xf6c11680910336)))) (q (q (q (w 0x1f437d812700ca 0x15a40e981f100f2 0x9a412883f70a9e 0x5141a4801f02ea) (w 0x1fc423d805702f2 0x1e243d087eb02a6 0x4c448940798312 0x210439c80d30622)) (q (w 0x1bec046812700ca 0x2e4492409186be 0xcd403d81130426 0x1e4048808f026a) (w 0xdcc01e8083073a 0xd241ba837706d6 0x16f43f582ad00ae 0x15d416682d70f6e))) (q (q (w 0x143c2dd85730842 0x185c0c487890fe2 0x4743fa85a70f42 0xd7c0bc847b0072) (w 0xf34046403d813e 0x4c419a8913048a 0x1034069898f05ea 0x1fc402b82ad0622)) (q (w 0x1e604f835f0e72 0x1edc094822b12b9 0x1b4c2e0866900f2 0x1fd40c48789007a) (w 0x27c2d387a1023a 0x1fd42ad85bb0072 0x3ca01ec09f023a 0x213c2f080798182)))))) (q (q (q (q (q (w 0x1a142d485b90016 0xef430184470b56 0x242410f80fd037e 0x20cc2c88305060e) (w 0x1fbc3e4875d08d6 0x156c2ce87b70252 0x84c4c540838fe6 0x1b4c19584470aea)) (q (w 0x20a046c62b0d02 0x103429f83f501ae 0x170433486e1080e 0x4a416b855b011a) (w 0x20e3f9859d0f6e 0x1e24041818d0079 0x11f423c835f0312 0x169c3d0803908f6))) (q (q (w 0x47404f87f50c2e 0x15da01cc09f0fce 0x185436a82750a72 0x1b3c2f4403d8b6e) (w 0x103443684468107 0x23e2ad8578811b 0x14c2048c6e30be5 0x2214139409f8b32)) (q (w 0x5d62608572823b 0x15042808141130d 0xb4c13783bd03fe 0x20cc25781df0a22) (w 0x15cc2bb84430b22 0x1b4c34086e70d92 0x19c437186cd0d16 0x225c4bf86690cda)))) (q (q (q (w 0x946215855b07da 0xa4e16482c70a9d 0xb1e26482db0ae9 0xcaa15fc2bf0601) (w 0xbbc17142c98452 0xc0605983f885c7 0xede17282f503a5 0x11e62c888a90a31)) (q (w 0x155a23dc4fb0432 0xeb4232447d8552 0x17f40ce44e788ce 0x15e632f832a89d3) (w 0x4822d3c6e30d1d 0x3fe18a80dd01fe 0x9dc090c53d08b9 0x1b3430e86930b53))) (q (q (w 0x16ae36f86d90c6e 0x153a2dbc8f50a31 0xe6c25d87dd0602 0x5c0704301897a) (w 0x14ec23845b98036 0x151c0f082808b77 0x240a2dec1e50b12 0x21c04d45c18d9a)) (q (w 0x175627985908b97 0x16422d3c5a70dc1 0x1b3437345e991e2 0x7040e283188bef) (w 0x122c22784828bf3 0x3c00680e08c07 0x185e4de89c28c2b 0x14d42b9461d84c2))))) (q (q (q (q (w 0x192e04886688c47 0x197e41a88650801 0x19c423b868b0d45 0x11dc43c840a8cd3) (w 0x98c0b9828088ef 0x15c14f466d838a 0xf2c285405780aa 0x13f427f85d88ce3)) (q (w 0x1a2622784808d0b 0x1a7c28c86cd0d71 0x13cc26086ad88e6 0x20fc28c46b9889a) (w 0x1b8e27984708dab 0xcec19e830f076d 0x74c1db841a909f 0x106e42782470476))) (q (q (w 0x101a442c4f30a31 0x11c2334c4f30cd2 0x1b3434948d18a6a 0x23c625288248d27) (w 0x1a7a466c8cd08b5 0x218c37045f78bee 0x17a62ad85e88dc3 0xce419e82470619)) (q (w 0x1a8635e86a090c7 0x1fca048c0910d35 0x13042ba469b894a 0x1a5635e869491eb) (w 0xce419e82450619 0xc0c069829c8d7b 0x24262a382829207 0xc2c187824703a5)))) (q (q (q (w 0xa6a123c339067a 0xc2c0e94925831a 0x24d607c82ca9253 0x20a249cc4d50b11) (w 0x13cc3f6493b8b12 0x13cc23949438fe6 0x230e10288c292d7 0xcf4141828904c6)) (q (w 0x16ce2d9800a92fb 0xa7a4c3c23b05c5 0xc3c171498b831e 0xc624cbc33d0676) (w 0x5bc14249a3857a 0x26f6106829a9353 0x984418820b053d 0x275e22684728417))) (q (q (w 0x268e418820b1345 0xa824dfc9bf0509 0x165c4ecc1790606 0x18d631b863493b7) (w 0xa0c10589411345 0x17042f049dd84c2 0x13c02880928b83 0x277e029829a8bc3)) (q (w 0x1a7a4f0c5f70b2d 0x135c1e4469f8d9a 0x278e227847e8793 0x20ca32fc3ed0cbd) (w 0x24bc31d490b9216 0x91a497c3570712 0x1622123c997130e 0xa0c4be8547096e))))))) (q (q (q (q (q (q (w 0x5ca4bec2f30672 0x261e0a1803503d2 0x14322b5c4bd0ad5 0xd241b7450d8972) (w 0x11461a6845086df 0xd721fcc34b07f1 0x5140c8435d868e 0x142e25c850a8323)) (q (w 0x13b2275c4b709d5 0x50c0b944ed896e 0x5c60a1817082e7 0x230a0bbc14302ed) (w 0x12e433848c38286 0x134e25784d28ce3 0x133a268c4af09a1 0x4f40c044cf895e))) (q (q (w 0x5fe09e817e8303 0x97a0c1c13d0305 0xcfc1ab425f827e 0xd9e1a0836686af) (w 0xd521b4c34106d1 0x12c42804355867e 0x22d606f88b48a03 0x187247bc06f11ed)) (q (w 0xbec2de461d8552 0x73e0e7866c8b7b 0x1a12336c1330d79 0x82c4a046858962) (w 0x16be2d7800a8d7b 0x2a2d2c5a50015 0x1734052400b8b5a 0x2962e780a48b5b)))) (q (q (q (w 0x6fa2e6c5ff037d 0x18140df45cf8c02 0x8063058200837f 0x97a2ffc60f04bd) (w 0x191c1c4425f8c22 0x181632683888c03 0xe22305c64f0711 0x1b142a043898ca2)) (q (w 0x184636385408c1f 0x16b22a0c6c90a81 0x1b5c30745ad8dae 0x184636686108c1f) (w 0x2922f2c68b0bc9 0x18dc10040a58c6e 0x173636785cc8403 0x19da300c6cf0c01))) (q (q (w 0x1b442d246378da2 0x173e36885ce8b4b 0x18ea2f7c6cb0bdd 0x1b2c320463b8d96) (w 0x17fe36585fe8c83 0x6fa005c6b10015 0x1ac430241bf8d62 0x171e33f85c68c0b)) (q (w 0x190a31ec67f0c79 0x19fc32c46438cfe 0x193633f867a8c8f 0x182a2d7c67f0b5d) (w 0x18a4313460b8cfe 0x17c631485f08c4f 0x7a2e4c6290b91 0xe4c00f46298fba))))) (q (q (q (q (w 0xd2e1a5801e8727 0x7a1a3c347003d 0xd2400f464f8fb6 0xd361a6801e8693) (w 0x7a1c6c38d003d 0x1e1c00f43998732 0x19663eb801e8ca3 0x7a33bc7cb003d)) (q (w 0x1f9400f467b8f6a 0x1a2e3f0801e8cff 0x7a358c7cf003d 0x1f4c00f46c58e36) (w 0x1b263cf801e8d8f 0xe7200fc6f9003d 0x1d6c1ce401d803a 0x4e009839c8d97))) (q (q (w 0x1b2a00cc0190739 0x1ddc314439d8eee 0x11460a484508c53 0xd32327c7750c9d) (w 0xaac45a434d8292 0x19463a686508d97 0x19da32cc76b0cb1 0x1d5433d46778ebe)) (q (w 0x19fe3bf867e8cf7 0x1ac2345c77b0d15 0x1c4436246b18ec6 0x1b1e3b386c68d8b) (w 0x7a364c7510d91 0x263c150401f8de6 0x16a60a985a88d9b 0x1b3e0a988b704e5)))) (q (q (q (w 0x1b4612e825b123d 0x1b5e13c827502a2 0x1b3e462883d0d9d 0x16fc349812104e5) (w 0x13042ba86df0db2 0x624241412182a6 0x13cc4ed89d68de7 0x13ac0f6858a8df3)) (q (w 0x1d6e10282568e37 0x23dc0d881e102ed 0x1ea23bbc18b0932 0xd2a3c3c7af09e6) (w 0x161a2a6c54d030e 0x1a5422e471b8e36 0x14d43dac6190f3f 0x13040a9812104e6))) (q (q (w 0x8e412289288f97 0x1f2a3e7c33d0672 0x164a090c1210a72 0xdc14047cb89e2) (w 0x74c0e7c1cf04c6 0xcf419c85bd040a 0x18e41aa47d392fa 0x117422d860102aa)) (q (w 0x1574215842d07aa 0x23d42bd85210a6a 0x18c441e88470d76 0x8ac260832b0c5a) (w 0x211c311845c8c63 0xfbc48e4623907a 0x272420243ef87e2 0x7ac27547d781e6)))))) (q (q (q (q (q (w 0x1f7609486308fb7 0x200c3ee82f10f71 0xb343fe87cd05fa 0x1f6e1d887da8fbb) (w 0x231443d88ef04e9 0x162c0f288bc8fc3 0x25b44ba47e58b1e 0x5ec0be891e916b)) (q (w 0x1f4e17987d2916f 0xa0c01b81eb02e5 0x163c2c585470502 0x98c0e78282917b) (w 0x91411c81d2839f 0xf541ec8388848b 0x250606686769253 0xa1c27585470b19))) (q (q (w 0x44c4c3807d00fe 0x173430f82e092db 0x25d6115832a85c3 0x25f625784b10a31) (w 0x263e09e813b0339 0x9124cbc5e70d81 0x175a4e4c333039e 0xcd22ebc0db0016)) (q (w 0x1aa426949db854a 0x24a422346a98c16 0x279e437844493cb 0xa72474c42311d2) (w 0xc4439d49e98622 0x27b6211844493d7 0x264a4f7c42111c9 0x20e420049f1854a)))) (q (q (q (w 0x1a0c340887b10b6 0x13c428f49f3888a 0x2e40a5828693eb 0x27e62b3858a93ef) (w 0x168c07989f70345 0x2c2e949f7924e 0x27f60f0817293f7 0x19d630086750869)) (q (w 0x1b8a4ffc12f0ded 0x265c28d46e3889a 0x6400e867a8a37 0x116429049978026) (w 0x280e03d809c9403 0x281603d80730139 0x1cc00983e30139 0x1f40494a0780f6))) (q (q (w 0xa9414e4a09810a 0x276e18889da9417 0x1da2506c3d90891 0x1da609d814108ba) (w 0x1fac507c55b11e9 0x187c16e4a118fea 0x1304215862285bb 0x188e07184008c3f)) (q (w 0x256a509c55f0aed 0x7e42c9495b8982 0xcfc1ff4a1583ee 0xa9446a4a178686) (w 0x180435384d09433 0x28760ed8a1b895e 0x287e1ef86010ca5 0x18fa510c1db09a1))))) (q (q (q (q (w 0xcfc01583550b66 0x288e15282828c7f 0x12cc22e4a2584c2 0xaec2ff89a48967) (w 0x12e410689228bff 0x7642bd4923828a 0x132c1a885b4944f 0x284e1688a128b6b)) (q (w 0x11d24fdc9fb0195 0x7d44eb4a298092 0x30c07941f983f2 0xd441f74a2b80c6) (w 0x285e50b8401080a 0x28a2516c03702e5 0xbcc4c94a29808e 0x2f421a4a2f854a))) (q (q (w 0x26ac30289710cf2 0x28761d38a1c9463 0x12bc51086090d55 0x12d425885909443) (w 0xc142b185949467 0x28de1d3845a946b 0x164251cc3e906fd 0x12ca51dc447077a)) (q (w 0xc1419344b3895e 0x282e1308a0a947b 0xa8a51fc03b068d 0x28c2004a41831a) (w 0x6432c40a3817a 0x289a521c013003a 0x18c0d14a2783b6 0x17940764a4582aa)))) (q (q (q (w 0x29264ea81a2948f 0xc0c2ca4a4b81e6 0x28fe0a18a3e949b 0x28924cbc7c3132d) (w 0x158c2c94a4f85e2 0x294e502835c94a3 0x247a280c6b30a01 0xb4451e46b385b2)) (q (w 0x85410f8606923f 0x14140c68480947b 0x4c00c86b094ab 0xcda52bc7ff003a) (w 0x28b252cc2a50622 0x28645178a590b7a 0x16f639d82f3054a 0x247a516c635123d))) (q (q (w 0x2412517ca1310d2 0x12fc4bd4a59859a 0x21cc193497b89e2 0x28d651a85d894b7) (w 0x175a324c64901e5 0x179c20080ed07e2 0x1114341887b0d1a 0x297e2f38a2a94bb)) (q (w 0x1642530c5670b19 0x8340e94a6389e2 0x150c2b3848308fe 0x29962c7858b09ba) (w 0x73a533c07b0131 0x20ca0e7c56b0582 0x18740b949e793ce 0xca2534c2a91326))))))))) (q (q (q (q (q (q (q (q (w 0x156c4244a6b8c92 0x268c2fc8a6894db 0x275407849a3938a 0x20c40bc80d30342) (w 0x23520d0c2610536 0x45c04a49d58172 0x29c6215844494df 0xa02539c42b13e5)) (q (w 0x111a140c1470286 0x29de0798a75905e 0x42253cc2f10501 0x1a2a53dc287130e) (w 0x29f6412801d0032 0x114253fc8690655 0x21f420044518976 0xbf44c94a81888a))) (q (q (w 0x2a160f5858c9507 0x21be222886f0b21 0x262543c55b09e6 0x2492544c23d010e) (w 0xb344244a8b862e 0x10ac2ad82610506 0x2972546c2a90fce 0x1f9c2158a8d0172)) (q (w 0x200c09487cd0ec2 0x2a3602f80630f72 0x34c16685c101e1 0x170613086bd0506) (w 0x1ac41a9803f14b9 0x2e406780cd0fae 0x1ffc215873b0b82 0x4a43e687610ec6)))) (q (q (q (w 0x200c54687e70ab6 0x170615487b90ff2 0x29c14d80530d61 0xaa413089a30bf2) (w 0x1ac4042809294bb 0x261c52e8955025e 0x18744e1828303c2 0x166440087dd14d2)) (q (w 0x9843fc819308fa 0x1bf402d85c10552 0x1a7c3174a5d80ca 0x5e41948a8d93ae) (w 0x9844e2829f0606 0x1f7430e4a8f8552 0x2a3c06f80dd0d62 0x1fec11584f30e76))) (q (q (w 0x1fe425284951002 0x682547c7b90252 0x1f7411589f71146 0x11f452e85991002) (w 0x4a43fc85c1151e 0x68615482610f72 0x16742e0c4a508f9 0x10ac42548a38342)) (q (w 0x27de2ad84c10fce 0x1bf417889c913b5 0x1ffc09181270e76 0x20040c989f70ec6) (w 0x27260d087f91146 0x270c0f089eb066d 0x20040c987dd14d2 0xac44e487f91146))))) (q (q (q (q (w 0x166c2de43378342 0x6840c983371006 0xcde1e2850a8343 0xd9a0fcc1f90651) (w 0xeec23843678096 0x1f7622385bd877a 0x274042807b0cf5 0x41404c48a38136)) (q (w 0x276e0c2829a9393 0x10161a980c30809 0x15d24f5c4f108e5 0x2cc1fc49f785ae) (w 0x13cc2ad847894bb 0x13042ad85b6951f 0x2a4626a85868b6f 0x147a549c6eb0b2d))) (q (q (w 0x21142044a958d76 0x1b9254bc4450d02 0x27ca495c55b1256 0x18e41ab4a998606) (w 0x26fc0b94a9b939a 0x158c2ec4a9d850a 0x165c2ca83bf09f6 0x2a7e422885b080e)) (q (w 0x155a550c8451069 0xe42404aa38922 0x25445494aa588fe 0x2a9e22784649527) (w 0x118a554c49b0aad 0x24a555c48b089e 0x26f2556c0870406 0x33432849bd841e)))) (q (q (q (w 0x2ac60c78602955f 0x277e13089df1389 0x642559c5991551 0x9144ab4ab580a6) (w 0x14c32842e585ca 0x14e14e829b014e 0x2a9249fc93f0889 0x155a55bc48b089e)) (q (w 0x13e42c84ab98916 0x103443c84709577 0x4d4122833c90f3 0x17544548516957b) (w 0xb943364abf89e6 0x4cc122833485cb 0x2b0618887308cdb 0x100a561c5f70b25))) (q (q (w 0xbe44cf4ac5919a 0x267e06789a885f3 0x2aba563c44d08b9 0xfcc54b4aaf819e) (w 0x289c1954ac9884a 0x291c30d4a2785b2 0x2b2e16b8120948f 0x22c2566c4f1156d)) (q (w 0x232413a4acf8b36 0x2b4e1b5847e95a3 0x5c256ac55b0d85 0x13a434c4ad783d6) (w 0x2b662df869889d3 0x2b6e361861304e9 0x13aa56ec5bf04ed 0x13542324adf875a)))))) (q (q (q (q (q (w 0x116c41f851695c3 0xd0c0628402907f 0x9ec2324ae3867e 0xd0c1a0840695cb) (w 0x2ba64a8840695cf 0x49c3484aeb8d46 0x2bbe0f784ec95db 0x100a578c44f08cd)) (q (w 0x231413a4ad195a2 0x2bd6115851e95e7 0x2bde062855b134d 0x165a57cc6bb0a39) (w 0x1fc04e4afb90e2 0xac42ab43e787ce 0x1f2e3e58ab695fb 0x6c257fc14b08d1))) (q (q (w 0xc0c151418b8316 0x119c56b84629603 0x6240d84ad78a92 0x236e11588da9607) (w 0xa7a582c5990aad 0x12445824b078312 0x2c2e2f781829613 0x1192586c1e902e1)) (q (w 0xa9c1414b0f82e2 0xa9413085a09623 0x2c4e03a81b08b43 0xb5c1934b158932) (w 0x4c00e8676962f 0x142a58cc7f10032 0xd8444b4b1b8412 0x21d61198874963b)))) (q (q (q (w 0x212e215855b1095 0x79c58fc03b02e1 0x161c2a1846508c6 0x2c862cc84d51156) (w 0x11c423a81fd02fd 0x2c9622786f29647 0x2c9e215855b10dd 0x2982594c1290e19)) (q (w 0x16ca530c1d3126e 0x26ba595c0bf018e 0x7436249af8856 0x2cb639480130032) (w 0x29f6412801314f9 0x2c92368c6d104e9 0xeec1b44b25891e 0x15044a88834965f))) (q (q (w 0x2cc60a0813f07da 0x3b2599c42b152d 0x19cc2f3812913aa 0x108432f49d5906a) (w 0x1d4c50c8acf0172 0x15642ad877d13aa 0x16524eac2a91662 0x1564308c6110dce)) (q (w 0xbf454181eb0b1a 0x27cc210842b0efa 0x74c05c87530252 0xc0c18a86bd0622) (w 0x34c4e2820b0e5e 0x4fc3ae83ed13aa 0xaa40a087730272 0x29aa4eac7650ec2))))) (q (q (q (q (w 0x1c3a535c0650452 0x63434449d593aa 0x224e44984088d13 0x3ca541c1350669) (w 0x5ac4e34acf80ca 0x2cd610486709663 0x17524f0c9e108e5 0x4f44b54b378ab6)) (q (w 0x10ac42c413d8282 0x25ae071840c90b3 0x4f624a813d0ed9 0x22523b6c2670535) (w 0x2b544ea874f0c26 0x1c3c1f68141027e 0xb344724ad58eba 0x2cee0f784ea9673))) (q (q (w 0x10a45064b3d876a 0x183c34e813c941b 0x4f60a0813f0ab2 0x1c3c3b48ad91129) (w 0x12fc4ea874f093e 0x1de417b813d0b12 0xfb41568557094a 0x155a09ecad50efa)) (q (w 0x172a3b4c2af0956 0x1bc43bc83e9025e 0x194109822b0e5e 0x3cc195893700b6) (w 0x1dcc09c87650252 0x18b430d85e5018a 0x27543a78895118a 0x1004210858b059a)))) (q (q (q (w 0x186c36188df0ab2 0x1c3c06288950c26 0x1d2c1f68141027e 0x1d4c56a877d0ed2) (w 0x4e64ea874f027a 0x27543a788950e1d 0x18644e9898e827b 0x4f63bc822b027a)) (q (w 0x111c03485c91251 0x220c2b080f30d22 0x184c30d86c30bca 0x1c3c062812904ee) (w 0x4ec0048005027e 0xfb43b887570282 0x4f43bc89d50e9e 0x16643b2859b0ea6))) (q (q (w 0x1d7409c8ad50efa 0x262df86a4800b 0x101a09cc39f0869 0x4ee51d83bb0a6e) (w 0x13aa09ec2671269 0x4a4195413f83ca 0x10d646484008283 0x22d2002c0050ec1)) (q (w 0xf1428646f18856 0x17521e2c52d0a66 0xed4577450d8bee 0x1c3e15489de8bef) (w 0x16d2397cae30e31 0xa9412345b5885e 0x360068776848f 0x29aa354c4af0d51))))))) (q (q (q (q (q (q (w 0x4bc451474b824a 0x1d4e15489a28e9f 0x2c82006c06f0019 0xebc08747578936) (w 0x10a41c443ab8756 0x113449e43af8846 0x163c59e81128ebb 0x1d960ae82768ec3)) (q (w 0x1dc60be805f033d 0x155a3b9c0051535 0x9242994777855e 0x232413c477989ba) (w 0x108416684010efb 0x2a9244ac5870b12 0x10e445c48a38a06 0x16642e048c98aca))) (q (q (w 0xfd406a840a8b83 0x263e2538776927b 0x268e13b8ad908bd 0x214e07688531069) (w 0x16442d784fb0c0d 0x9dc29c825d04b6 0x275600284c508b2 0x10224efc8151485)) (q (w 0xd8448e4a4381aa 0x1441a840701aa 0xe2421383fe923b 0x29ae00285b30ee6) (w 0x21ec217898d07fd 0xac3594a9b908e 0x21ec20083ff0aee 0x322359c005108e)))) (q (q (q (w 0x32600289cd0ba2 0x64009801d003d 0x21b441a401f8e0e 0x147a2e8c42b0886) (w 0x2aea0fec1f503fa 0x20f42d447078a6e 0x1aa256ac5bf1577 0x1aa628b851f03b6)) (q (w 0x2c4256cc8710ba9 0x13142ec4ae384c2 0x1422f845d074a 0x2c462b0859095df) (w 0x210a590c64506d1 0xe7c222484384b6 0x1407e4b3d888e 0x1a16002868481fb))) (q (q (w 0x22da36bc0050dad 0x144e648b7800a 0x2e002800a939b 0xfba2d2c0050b49) (w 0x142d943ef800a 0x25c600289708b67 0x181a2d7c0050b5d 0x143044607800a)) (q (w 0x269600289a48c13 0x173a2e6c0050b99 0x140df45cf800a 0x285e0028a16837f) (w 0x28d22ebc0050bad 0x142ec4a35800a 0x17fe00285fe8bb3 0xb8251ec0051479))))) (q (q (q (q (w 0x1451842e1800a 0x27ee00289fa9463 0x288231fc0050c7d 0x1454f4a21800a) (w 0x1b4600286d0953f 0x1fca002c0051655 0x207a595c7f50b32 0x263a59fc4f909fa)) (q (w 0x181433c4b418b32 0x16bc30341398272 0x287c11285d89687 0x2d1620a829e844b) (w 0x113c0c4848f0901 0x1fe40a9878a968f 0x151c0c2829e9693 0x4425a5c58d14c2))) (q (q (w 0x3c01b80350202 0x113427989e08203 0x170e4e685c2969b 0x1d940a98b4f80d2) (w 0x17bc0bf4b5184ee 0x108c5404b53934a 0x4c00c86c696ab 0x3225abc80b003a)) (q (w 0x284024860f04de 0x101c41a802b08aa 0x10041ff85770ae6 0x1b9c43d88471232) (w 0x1c642ad888d0dca 0x16cc1c440c987da 0x28402483bb04df 0x20d4221802b06a2)))) (q (q (q (w 0x220c20083ff080e 0x1b9c375887b1232 0x2cb2015c3ed0dca 0x1cb222ac43b0872) (w 0x2d66210842b0b1a 0x1b125adc15304ed 0x126447b81b300ea 0x6cc01881ae96bb)) (q (w 0x152c24c848096bf 0x7bc0f6811296c3 0x22862d288a096c7 0x257a153c2a71325) (w 0xabc150829d030a 0x2d96188874492bf 0x16225b3c4951549 0x18a25b4c4b7097a))) (q (q (w 0x185c141854f015a 0xda25b5c4bb097a 0x164a5b6c9ab0c82 0x156c4284b6f8d0a) (w 0x16de27985b696e3 0x126c23183790a55 0x12ec25b84b90b3a 0x2dd60bc829a96e7)) (q (w 0x6740a5849f08c9 0x2dde3ca84bb096e 0x119458f826116e9 0x12ec25b81c7093e) (w 0x1d1606f874496eb 0x2dd45bcc49f08c5 0x3ba5bac4bb096e 0x2dd45bb4b7b8bce)))))) (q (q (q (q (q (w 0xccc40a8b650426 0x166c59b882896eb 0x20945ba85f310b6 0x2da25bac81516e6) (w 0xce25bbc82905ee 0x1b9409188471306 0x10ac2ad888d164e 0x119458f87f10562)) (q (w 0x12dc0e3849f08c6 0x17624c1cb650976 0x2dd44c144c98992 0x20545b9882509e6) (w 0x251c35f49839016 0x2dd44c18b768d7f 0x260e2cd8b68928f 0x2dce14d8ab50539))) (q (q (w 0xe441cb839b14ad 0x13a6274845c96eb 0x166c41286b91051 0x2ad414d4b778b3a) (w 0x2d940e682611416 0x13045474ab588d6 0x2dfe2ce882516fb 0x20a44c1c2f71305)) (q (w 0x1b0c1f687f09703 0xb344b74b838c26 0x156c5bf8b8304e6 0x1d1407089831052) (w 0x2e023a2c153089a 0x2ddc2ab88f10d72 0x9a43a282a102f2 0x7341098b7304b2)))) (q (q (q (w 0x1eb45ba846b16ca 0xab44a38795156a 0x1d1645382748d73 0xe445ab83db0bd1) (w 0x2094279839b072e 0x92c126801f1702 0xe5c1c882130d72 0x2a94405424d8736)) (q (w 0x12ec25c84950723 0x936126881d072f 0x23b22f4c5b31641 0x121c35cc2a306be) (w 0x18a60678628890f 0x23b62328b1f08c5 0x251e25d84b7038e 0x71c249849904a9))) (q (q (w 0xe424b7c24d039a 0xe464b784bb0972 0x73440a889b08c9 0x74625d84b703a2) (w 0x226e422885b1165 0x1172459c0d31601 0xa7a4b7c1dd03be 0x182255ac2610602)) (q (w 0xebc580c2cf05aa 0x27cc46c84ff09fa 0xa7c1818259113e 0x31442980d30542) (w 0x4a43ff8ab50f5a 0x207410987d9095a 0x9343e1880b0722 0x27ce39482af0fe2))))) (q (q (q (q (w 0x22da444c8890649 0x2612590c25b04ba 0x2dce4058b658856 0x15545bac3e90a55) (w 0x95412984b70972 0x2dde0e6824d038e 0x2ad421589850f59 0x1fc429585991052)) (q (w 0x12dc25c872907d2 0x71c12a82530f86 0x27cc5bb81cd049a 0x37c02c49f39016) (w 0x19a02cc06d010a 0x4a419445c38b86 0x1574213857296ef 0x95428788f096ff))) (q (q (w 0x9345c0c1cd038e 0x27ce4f984ab13e6 0x12f416682d71275 0x22dc0ce493b896e) (w 0x2e1605f88a09707 0x12dc0d581a508c9 0x17625c3c9f30976 0x2b43144b8989ee)) (q (w 0x12f413089a10a9e 0x61c4f981a50976 0x9c419541a593e6 0x2dce5b987f08c53) (w 0x6ae4f981ab0eed 0x1f0c5c5c1291501 0x6943d680c5049a 0x6963ff83ed0e52)))) (q (q (q (w 0xb342798a8d0655 0x20a42cc858d104a 0x12f40d284210856 0x27cc0bc8213096e) (w 0x20740d58b87102a 0x9343e181290722 0x69640587f10e52 0x2dd20d5c24d1702)) (q (w 0x95412984b70972 0x71c0d281cd049a 0x2d9441441ab8356 0x1f0c0d585991016) (w 0x9340e381a504aa 0x153a0d5c729039a 0x6ac3d6826107f2 0x5425d839b097a))) (q (q (w 0x27cc0e681a50322 0x11920d2c7f10722 0x275a0d5c4bb096e 0x9364ac81c78122) (w 0x1fc409480c511fd 0x14b4412893b1016 0x1f0c25b84b9034a 0x1ca423e87ad055a)) (q (w 0x2052129c2af0f2a 0x11f41578253128e 0x188c41a42538aae 0x1fc421583ed164e) (w 0x1b94373887b1232 0x13cc2cd8829111a 0x12e44058aa5103a 0x94c2ce88250976)))))))) (q (q (q (q (q (q (q (w 0x7421c8c7ff0e52 0x541818191169a 0xc040bc83f9138a 0x12f41308ab50a9e) (w 0x1664412839b039a 0x94c4058aa5103a 0x2d420e6c4bb0972 0x16fc44180f30d22)) (q (w 0x14e435286a30bce 0x24720e8c5d50df2 0xe6e201830186a6 0xac43d89190852) (w 0x12b40e886e50dce 0x34c1f68b550fb2 0x31442980d501ae 0x270429c85d48057))) (q (q (w 0x199c32e85bf10b6 0x6ac1a7814b0806 0x314015881508c6 0x1fc41f681cd0f5a) (w 0x12e4552881d096e 0x4a42cc88250976 0x202c1c887c30e52 0x94c2aa87ff04a6)) (q (w 0x1a3429c89b88057 0x2dba0d5c44510de 0x1c3c5b541cd91d2 0xb340e6830304c2) (w 0x16d442d8905144e 0x1a0c3408635108e 0x14bc1e984490d1a 0x10ac2cf881d145e)))) (q (q (q (w 0x12dc25c8aa50252 0x94c0d287d90976 0x156c39483910f86 0x202c3f8802b1052) (w 0x118c1bc8900839b 0x12dc25c81cd102a 0xe4412981a50976 0x2dcc39441a58056)) (q (w 0xe443e1802b1052 0x94c2aa81a50f5a 0x69611585b68057 0x1e520e6c8f10055) (w 0x2b1c23984ab032a 0x1b94373883d0d3e 0x130427985d5151e 0x1134015855b039a))) (q (q (w 0xe5c40e89831052 0x2b1c0ca847283a3 0x1e520cac83d0d3e 0x127c40a42538956) (w 0x17620e8c02b03a2 0xc744284391856e 0x1ad437488f50a32 0x1a7447386a1108e)) (q (w 0xe5e2ad84f30982 0xfaa129c2530055 0xb3421087290252 0x12dc25e8b690b0e) (w 0x7443e182530456 0x2df441444ad839a 0x1f0c0e6822b095a 0x125440e825303a2))))) (q (q (q (q (w 0x1544015849f102a 0x4040b9402b8056 0x131426185d88203 0xae015880a839b) (w 0x9ca0e8c91b0ba9 0x2274192425382a6 0x96c13944ad96e2 0x12e627e8590896f)) (q (w 0x175a25dc5cd0d4d 0x11bc0cf44bd84ba 0x53c10f81a28b6b 0x5541a9845e829f) (w 0x188e1828a508b6f 0x1be61dd8707080d 0x24a2394c4f90a3d 0x1e562228447084a))) (q (q (w 0x1eb606a80d70b65 0x15d23e1c06312e1 0x17642afc55f05a6 0x1fc60948b168fb3) (w 0x19e630286790865 0xc1430347ff8746 0xfb454d480b860e 0x9e40a686d6902b)) (q (w 0x209629a8472903b 0xeba414c4f30baa 0x7fc23948f187aa 0x31c4b848f583f6) (w 0x17c06b80ee9203 0x251e2d7880a9277 0x1eb42d983650815 0x27ce40585969307)))) (q (q (q (w 0x28be1a88a3707fd 0x12d40de825f0d85 0x101c1df888c837b 0x2c0de891c946f) (w 0xdba0dec84507da 0xdfc04d83cd010a 0xdbe33e84328137 0x101a1e6c3870865)) (q (w 0x13342ba4a51965e 0x68c0fa8182951b 0x1940d14183833e 0x2ad63d683ae9537) (w 0x1d3a58bc04b033d 0x120a3a7c67b00da 0x15642c84b5182f2 0x2dae19f877296d3))) (q (q (w 0x4c439e4b6f81aa 0x2dd60ee81a296e7 0x1dca5bec3a30ee5 0x27dc3e04b81804e) (w 0xb540ac8278970f 0x2e3e18f88ea971b 0x202a5c8c6270611 0xb645464b93829e)) (q (w 0xda423686c2951b 0x216c1c384111622 0xd840bd85d886d3 0x2c2e58589a48823) (w 0x3625cac54b0545 0xebc49785db0006 0x36621183a30e32 0x176e41489d91181)))))) (q (q (q (q (q (w 0xa724ecc18f0905 0x74a526c559149a 0xa7c185830f028a 0x68a5cbc02b053a) (w 0x145a014c0230052 0x26925ccc3bb077e 0xb5413c4b9b842e 0x31c5c24b9d829a)) (q (w 0x15841c44b858e32 0x2e7e2cb8595077e 0x13425d0c7191141 0x54c2d4827903be) (w 0x2e8e188833889a3 0x2e962b182b70b29 0x26925d3c3bb088d 0x134a111c2230432))) (q (q (w 0x109c4d54ba9874e 0x8845cd4bab885e 0xb541678b828443 0x7d42e1819e9707) (w 0x1c644b889a50442 0x12de16984b68443 0x6721e6c3810799 0x88638c88b70442)) (q (w 0x2df62008b7d0805 0x67a58bc045162d 0x2c5c20580470082 0x2e6e1d28520962f) (w 0xe22586c0351619 0x1b0a5cdc9291736 0x51414d426d84da 0x150c2314bad828e)))) (q (q (q (w 0x2ec62708170975f 0xc320e9c02b03a5 0xac366430d8056 0x1af601586bc8d9b) (w 0x24da4abc02b12ad 0xac4d649378056 0x24860158920935b 0xeda171c02b05c5)) (q (w 0xac14b43b78056 0x213e015884e852f 0x91a431c02b10c5 0xac46142478056) (w 0x277601589dc9187 0x1f4a009c02b0025 0xac3e747d38056 0x1f9601587e48f9f))) (q (q (w 0x62122c02b0489 0xac00e40198056 0x29960158a64803b 0x106a503c02b140d) (w 0xac336441b8056 0xb9601582e48cdb 0x21d255ec02b1579 0xac53048758056)) (q (w 0x257e015895e94c3 0x2282015c02b1695 0x6725a5c7190142 0x37c1504bb38426) (w 0x2ede1158520976b 0xb72585c1fb1615 0x4c43e242dd8b9a 0x27fe09889fe9773))))) (q (q (q (q (w 0x11a25ddc35f0815 0x2ef624e816309b2 0x2efe18688750669 0x1946009801d0ca1) (w 0xcf419c830b10e9 0x2f0e0b481b09783 0x102a2bdc2d70af5 0x14e41394bc5808a)) (q (w 0x2f2603b837e978f 0x181a247c48f15e1 0x1e92578c2cf05aa 0x15da5e5c721018a) (w 0x50c1424bc7978e 0x113422f4bcd828e 0x1cac06287ae979f 0x1e9c062872297a3))) (q (q (w 0x1f403f84ea97a7 0x20ea03fc1130b1a 0x27d25eac3e306d6 0x2d7c24283d30426) (w 0x20ee0c484991076 0x27d612784a90365 0xa7a230c4c108c1 0x24a2dcc1450b72)) (q (w 0x44c08b8937046a 0x3c208bc07b0216 0x90c0e94bd780ba 0x3e40e94bd9846e) (w 0x24dc089810d00fa 0x2f760b382a697b7 0x2f7e18b831503a5 0xa9a5f0c439132d)))) (q (q (q (w 0x2d8c2c642a782be 0x33406786c497c7 0x2f9e0168b7c97cb 0x19425f4c04d0359) (w 0xc2c0e946518032 0x2fae1a9826e8617 0x1bca27bc4f70a3d 0x2fb624c8b070a96)) (q (w 0x2cf43d683bb0711 0x38c061844713da 0x23543e34bef8682 0x2fce0c4829a97e3) (w 0x43407cc0f9177d 0x2ed25dfc335047e 0x24244584bb5830e 0x2f640d948b185e6))) (q (q (w 0x2f662b381d29213 0xc2a186c23f0619 0x37c363430b861e 0x3743624bf581ba) (w 0x2fe646a874897ef 0x235a5fdc4fb0b25 0x11345174bfd862e 0x19e25ffc83d10f6)) (q (w 0x30061b085d50ac2 0x300e5928671168d 0x2c1c1bb82671211 0x2426254818917da) (w 0x26065ef898103a5 0x1462602ca150649 0x24dc5f14c0789f6 0x152c151831717be))))))) (q (q (q (q (q (q (w 0xbdc5d14be38a86 0x51c583876e9813 0x2ebe26a8bae9817 0x30360bf85ef1355) (w 0x1dca0bfc1fb02fd 0x9dc1d1802d08ae 0x8cc1db44578806 0x2f065e0884f0467)) (q (w 0x303e0a189a10ea1 0x26fc4d68bdf13b5 0x6b24edc2610506 0x20408481e300ea) (w 0xa6c5ef8119106e 0x20606f80dd0d92 0xdfa0d6cbf90e65 0x26c428f4837869e))) (q (q (w 0x28416886b297f3 0x2a5c42484ff0d06 0x156c1f68b2714e2 0x2864a983650856) (w 0xa6c18188330359 0x303c4ed89ad030a 0x1bac05c82610506 0x2774069883512a2)) (q (w 0xb4618d80b9181e 0x1c52608c0d70b5d 0x34c54b8c138252 0x1ea460980a0982b) (w 0xd7c60a8bed0f3a 0x2861f6842b12a6 0x37409781170d91 0x28c403b803f0e66)))) (q (q (q (w 0x27b421083d50dea 0x2a5c59e84470d22 0x1a0438a80c30252 0xfb40698835108a) (w 0x2d043d7879d0172 0x83c3384c138f62 0x2fb45838b610542 0x2fbc2034b078312)) (q (w 0xfb44a88883106a 0x1bac35185da97db 0x1c5458387a917da 0x1ec45a087af1826) (w 0x2e460787a50142 0xbc439a40a185a2 0xb46130828313b6 0xc0c4a886eb0b29))) (q (q (w 0x156c069829b106a 0x26b43e389dd030a 0x98414188d505e2 0x26fc5cb89dc97df) (w 0x303c5f74b9784c2 0x77c16e4bef8172 0x15dc2b982b703fe 0x156c2158833111a)) (q (w 0x1ec42cd8768856f 0x1b7437582b71827 0x1e6c38a87a517da 0xa9a050c0a117de) (w 0xa9e18b8bdf135a 0x1cf45f7c12914e5 0xc0c0d6870d182b 0x276c4d681850536))))) (q (q (q (q (w 0x6b61308c0f0506 0xa9c1028be901c1 0x9844d681850536 0x5c5f786c693b7) (w 0x1c445d683030efe 0x33417e827f13b6 0x37c3864be9819e 0xf4c2e84c1797ca)) (q (w 0x6a40d3837f17ea 0x2f7c51f83490536 0x30520d3c0d301be 0x69c070870f0606) (w 0x6a60af8261182e 0xa6c2a7818517b1 0x2f7c1a6867f0696 0x84c4794bd981be))) (q (q (w 0x12ac1bf81b307a6 0x1d1c46784f3069e 0x1cfc3a08b41089a 0x2f5260ac3ed0e92) (w 0x1d6c58d838b06ba 0x2d0424b81b3090a 0x1341818749182a 0x384387818700ae)) (q (w 0x52c0af81a917b2 0x2fa44e18bdd0502 0x2840d680cd019e 0x26520d4c31b04c2) (w 0x33c18c854d069a 0x61c5cb82a7019a 0x2714105829f028a 0x6a618d82610352)))) (q (q (q (w 0x6b6066827f13b5 0xb4213fc15f0615 0x37c39a42a7981e 0x69c5ec42d18cf6) (w 0xb44185870f01c2 0x6b44e1815f04c2 0x1d520d3c0cf019a 0x9fc33d41ad94f2)) (q (w 0xa7c4d681871386 0x6b40d389c50416 0x98415380cd019e 0x10ac32f41a78352) (w 0x2f7c39941a98f4a 0x17e408a8080835b 0xa5414c831b0ea2 0x2060d38751035a))) (q (q (w 0x1bd441a886d0d21 0x2d7c3d282350252 0x2d7a08ac7af0956 0x45608a84a7046e) (w 0x5840d6c4ab1625 0x1c54364811503a6 0x9a4133873301be 0x69c3a880810536)) (q (w 0x34c0d4408181a6 0x1a843758828822b 0x20d40d4c66f12a2 0x4543d88b410f5e) (w 0x5e40c487a901a6 0x2060d380a10102 0x29c06880370359 0x1eba040c1a70102)))))) (q (q (q (q (q (w 0x1a843758b411052 0x10ac33789510f62 0x1ea43d2865f106a 0x34c04081790312) (w 0x19c2040c1a70142 0x1054379820f1212 0xa7c2a582a1092e 0x1c545f787a4822b)) (q (w 0x20415083030142 0x2f2437a427f834e 0xd7c223869107a6 0x100c2038129069e) (w 0x21ec48c88830e2a 0x1b9437386eb0956 0x1e9414ac3ed1182 0xa9e1818b410f5e))) (q (q (w 0x1ea4153827f0f61 0x69c3a880a1022a 0x2cca13fc0810542 0xfb438a87a50252) (w 0xc143598682854f 0x2fbc2158a71060e 0x1e9409480d501ae 0xfb42ad82a70e2a)) (q (w 0xa9e0d3879d0142 0x10a44af81d50bb1 0x2d541818307060a 0x1e940948295152e) (w 0xfb423b83610e2a 0x1ebc3d487510f3a 0xa9c3d88b410f0e 0x624050808102f2)))) (q (q (q (w 0x16ba168c1a704fe 0x754364880b0042 0xc0c14e895f04d2 0x1e9406a80d7052a) (w 0x2d043d782d10e2a 0x1e7405082a70f62 0x1ea40c380810ea2 0x2060d3827f0312)) (q (w 0x237c42d86dd056d 0x304c21584010cba 0x2043cd83ed0f4a 0x1ea2040c0a1034e) (w 0x2862ea8591159a 0x2020d3c163138d 0x1dc4fa4081855e 0xa56282848084ff))) (q (q (w 0x2822153c3510cf1 0x13cc468406b80d6 0x135424e8464856f 0x62e24c818a85a3) (w 0x19ca18cca15180d 0x1bc0c5447796f6 0x15361048b5c8317 0xa24131815f03a5)) (q (w 0x90403542638506 0xf541b0808c8cf3 0x1d6e21589ce8d67 0x21b61a883a71589) (w 0xdfc2f8835f1645 0x1f741a783d3075e 0x1a843408403088e 0x19ac337884510f6))))) (q (q (q (q (w 0x286c4058a9e91a3 0x233c562865d02b6 0x247430583530806 0x2d5421488d1163a) (w 0x56e226812907da 0x1b1a264c4c70991 0x23341ff48d1819a 0x242627889e2919b)) (q (w 0x27da4cac66b1069 0x16fc423827908b2 0x276e16b86730cd6 0x57436883071809) (w 0x199c2df8279171a 0x100c3f0862d0dca 0x27d610e8c0693c7 0x4524cac7e11329))) (q (q (w 0x9b432e4a098312 0x21e2136c403119e 0x149c2344a1586c2 0x1d40b4835b036a) (w 0xdec47d449d893a 0x11a2293cbbd02c6 0x128e251816906b6 0x257a47dcaa10c25)) (q (w 0x216c59b495f97be 0xf7a550c61314f3 0x252c41a4ac58256 0x1cf4589c42b120a) (w 0x1b645c289729647 0xfb44a989050092 0xb5c589842b05ae 0x494523827892e7)))) (q (q (w 0xfa40da86ff0296 0x102c1af837f0a52 0x265403a834f13b6 0x2c8c253855b17ea) (w 0xb5c18d83ed0b3e 0x14a606982af0102 0x7543428ac313ad 0xa740bc830317be)) (q (w 0x2b6c12c825b053e 0x156c403873d089a 0x1d9c3e882d71412 0x10bc1f68529055e) (w 0x1c840408985084e 0x2041358bcb100a 0xa53 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,2941237),(5,1805979735667294212),(6,8523422683936004055175),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,981897982155816976),(20,1333091880732368901),(21,5132034003920272200081627141128342),(28,127006949040225),(30,15385147558008749203476),(41,57430765635247113562521640),(43,109413756452999),(44,891803996355960967),(53,53199119397689495819264135),(60,10330415389651463372805),(63,5132068672287477190466749028532369),(64,761166616981053492),(65,3186971),(70,3579060207452397240342),(71,1711436585126035516),(72,2941225),(77,4706088543336633349641333143380104),(79,9335137999664684073136),(80,115460865192697855879159860),(81,12544200348019135275027),(82,130869245464505973024653331),(91,7748447747163028619411),(100,37782990601567523549388824),(108,17614299425298978765985462968905818118),(124,3914970574576477838236887897333915),(126,945823066384076886364528320556),(127,999901932284960910),(128,4624934149143260406514033687306398),(138,8523224517305122963606),(139,344402312522002174164200251596783874015365),(142,19647332235247982129479712),(144,4612194980714644938793),(156,2515281262251981731508037960171586),(157,945892588104166460805685567520),(158,1126004373065261215),(159,1080994217999302833),(160,11806353092076122800153),(167,10920927390935567114248),(173,11651134591249410089055721732343920048822185302761933721731078),(184,810742502202318980),(185,1026915284316102788),(186,14020088513050473963612),(187,1026919682631049348),(191,1324092927747874822),(192,1324114368224616454),(193,89471357796387604540751878),(197,1040432680335081607),(200,1035923583082487942),(202,8539926918379562255679575762018345),(208,8412530502476195242009),(210,37783101291044111387181097),(211,9335097462319832473769),(212,188573828309030),(213,272376128488493059905652260889),(214,828755251310133381),(222,37726159635387299315964970111592729404921029378052),(223,1806001728584532012),(227,1337629569381605414),(230,2292182188181463838263381710028846),(231,76171587928187214358814888),(232,4501514517373711433798),(233,102266259734690),(252,886461785994385625646570528800),(254,1657386790648406055),(256,130870278536229392593764366),(261,101167217893526),(272,402911936794567094396327479338964495679492),(273,14610330271413866733609),(274,152464114477142015958780054190553332850734),(281,869298643810984098),(290,869296994543485073),(291,9445818439364506828960),(294,33249260523574189116170278),(296,37782695435645196773670965),(297,11363649245956354228265),(303,1801471740275482642),(305,56826302738953897734586516),(310,2474704065155258334920596617863188),(311,262470492037476332790507159556),(319,1085468676608802961),(320,103366442524835),(329,124258908332187),(330,8892375605650314879142),(331,9334881263145949913236),(339,20605184120177088693891282883716882498),(347,1612356294147891270),(351,9298023808193998979227),(355,14020088513050473570349),(356,11806208974137992675345),(360,9335137994716478775460),(366,32038895677780574549164076),(368,37480611392548597437677612),(369,869298644079460514),(370,9445602261633315627153),(380,125906430894253),(384,31240779577656690500135987790370018207882570571782),(389,106115691282594),(390,7121303497298836471967),(393,1612349146651205702),(396,14094969864054763257903),(401,160950945671151468505186172948),(411,131957436063918),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(426,1459212463857246212),(427,1459221259950268420),(430,125358017388676),(435,1468220762757849127),(436,1022637003335526969705224355846),(439,15053101663283588055116),(440,226505905635360),(452,15053020595190753755202),(454,923326993851793540),(456,2150158270771006118244577354039340),(457,932334193106534532),(459,13245325257006199382081),(460,986377388634980484),(461,255945840795063414916773389475138302356661185565327366),(462,119860593524899),(469,923346238124064922),(471,123314344747336099095494722),(473,16020111946448387969286152),(475,106115557081250),(482,77380144848956866029813934),(484,1085495068914893005),(486,1567320846489067599),(499,8892253978219376681096),(501,3579082717203525926944),(503,262468981064678267941168398340),(508,14631461010),(514,12544240884268098854917),(520,144296839210555928168030771995941166981159),(522,1071984270166614182),(523,13134568224770857803817),(524,23019339886),(525,9445818439364708155552),(527,3579082717203660242976),(538,1391662868097286164),(552,15436906723),(554,139103053660184),(555,3791545928077335452654124609426299489769111558),(560,13134644792563807584292),(571,1544748417559986184),(572,549501284329029680),(573,549501284194312233),(574,17181769909),(579,846822926480880858502045941847),(583,1040457421158686884),(590,9482711947303336616069),(593,129757741392005),(598,37783101291024319976538160),(601,195720251220004),(603,1387177408666705956),(604,210014909030479),(605,1643872141999194156),(606,25994340330651076257693700),(612,2535581007852476998544656895000622),(615,13429734148748914294828),(616,60487095108641117244522027164792856596),(617,13429788191944442740780),(627,1044961022799618212),(628,32644723813277031559643172),(629,1080994217999302828),(630,1135039063399170220),(631,12415844416),(635,13577312601638340788271),(640,15053047628335000698926),(645,131957436039342),(646,197370525392999),(653,10367579136663048814640),(659,8892375604547984662697),(660,42706561096362282280157212725748604993),(672,1927607717301207090),(678,591805161033684558216399306776),(687,1711436585125765173),(693,138555311210682),(700,19647258394216945212899348),(701,14020088505352482988085),(720,12953493525),(721,3449113),(722,1769950938648330244),(723,3137893),(724,107605761626495690282967060),(725,14056905428455328612372),(726,126033542186047456325828627),(727,1823994134176776196),(728,3318039),(729,1842008532686258180),(730,89464606292576719482421256),(731,13134536697925339521029),(732,101167016468638),(733,1612349146651058246),(734,1612345298024800335),(735,3547445),(736,16980517045),(737,19948161548430509430849540),(739,3318025),(740,3350793),(741,62870636662092569238446216),(742,1751958533056086060),(743,1769972931565568044),(744,4612122915425703559190),(746,210014909112423),(747,3173137230899041058820),(748,262470492037476332793191841836),(749,14094924862145833082983),(752,6494006103054195196039),(754,3514649),(755,3547417),(756,30830486412040401280090116),(759,3252519),(760,3350823),(763,138554573168781),(764,105565935476894),(766,3547433),(767,32038858743756181790359570),(768,14352044320389790793794),(769,127008962560166),(770,14794766178158820032578),(771,1819512527466643500),(772,1842030525603495980),(773,14942340130748496445506),(775,1878068121400131634),(776,549493036112396338),(778,10604437637),(779,846777897163571333),(782,12617949317),(783,126035128889805808591347748),(785,210014103412795),(787,3350847),(788,96716463884617087231197205),(792,20771479608898340437291402634765606944),(794,3547457),(795,3219805),(797,3252549),(798,3318085),(799,3099395315889445421062),(800,3252551),(801,3318087),(803,3318097),(804,1445673074249859080),(805,2810153),(806,3318109),(807,80273342496875),(808,981897982156013608),(812,1026900988382969956),(815,414379000178327572),(816,12953329750),(818,2793769),(820,4169428079254237134886),(822,477902286077402023408285507729),(824,131957435981998),(826,307041169708493863709275947074),(827,80273342496852),(828,6383334645812132192391),(829,864771401797632064),(831,1134987379439861884),(834,33551491928950896100589612),(836,1071984270167023791),(837,1080944183911415920),(840,1585329197751205905),(841,3449189),(842,3481957),(845,15637282900),(847,3449191),(848,3481959),(852,61147003104704680988997221355635703874),(854,34156213174254881468710950),(855,2271904730338006202848682145497134),(856,80273342496854),(857,34155954870289456265691158),(860,12618469267208731410519),(861,3481969),(862,6789217059728782442644),(863,202866405638224),(865,1860053722890649650),(866,80273342496792),(867,80273342496864),(868,810728206269186100),(869,106114214781063),(870,1040435979876663446),(871,15385039458423552778281),(872,51177427936563469212387987540404125700),(874,1607847196761096240),(875,51177427936563469212387987541813526534),(880,3137877),(881,1612350795918647366),(888,4612122914324513988628),(889,1044962122311188649),(892,14094852765514904248399),(899,210014304886863),(903,12752167047),(909,77380587633869427754893516),(916,1657386790648668208),(919,186922681524277),(930,14094699641476494041108),(933,2398355975300804935697),(935,515041091276029763119016345664),(937,8412580088257088569494),(939,9335137994716076212392),(941,309514329408786528776199782420),(942,13134545706772720951337),(944,633901773527669423098173849748),(946,11363649242107861958661),(948,2097321),(950,104466155503782),(952,10920936384940078211079),(953,30225949706249592599789572),(955,17181769897),(956,77380587593332631719485585),(958,1535760461839237140),(963,1080990366486618164),(970,1010265462141191375150966652960),(975,1914089222039158820),(982,15089828501747556081668),(986,1391671665264181284),(993,119988322751631005075972102),(997,14094352929730289475646),(999,77378373745326614956474513),(1001,5192923325110599020957758645354656),(1003,27808430103891370167140360),(1004,517249969098023311461261407400700556984364),(1005,1080994217999442085),(1006,108211847827261846859669536),(1008,15384967400829514850324),(1010,77380587498732848208527522),(1016,96718677692073663508422681),(1023,307041169819187842248950194242),(1029,1819512527936544812),(1034,15385147574503235821645),(1038,6247244621162532862840330308976646),(1042,1612356293946564646),(1044,1720571877821046822),(1046,1540287703248683087),(1047,2892057),(1048,104465954152598),(1049,25636610110),(1050,188022327517206),(1051,1044949476047913029),(1052,25636266046),(1053,7464498722291024585055879457448049),(1054,3416421),(1055,34156213174253781957345348),(1056,3210048738393241862152),(1057,11363577188362718978073),(1058,3383639),(1059,3416445),(1060,4612235510914415558688),(1061,563009333559468064),(1062,4612235513113774497824),(1063,9445602261634255175840),(1064,1720442135448969278),(1065,3210116292387652419604),(1066,154487222845462),(1067,188022327238678),(1068,12544348973408069525524),(1069,3383679),(1070,3137917),(1071,141304223498304),(1072,141295566454848),(1073,633898145016036472503902929055),(1074,2810197),(1075,187472571678790),(1076,3121473),(1077,18611443550928946813736404135912677439),(1078,30528992925989333826641940),(1079,549499634189041696),(1080,210562986934304),(1081,21542944830),(1082,869296994543542434),(1083,226505905537056),(1084,4058747620859629322262),(1085,3416405),(1086,2892117),(1087,15637184536),(1088,3579082729299630407712),(1089,3514721),(1090,1657386792527913008),(1091,176478126473248),(1092,1391648023146627120),(1093,1878030185027371028),(1094,25636610158),(1095,3449173),(1096,1535756613347213332),(1097,1720563081526566934),(1098,5192923331761277002917761473871892),(1099,188022327517254),(1100,3579028674007997480992),(1101,227054990180414),(1102,3137857),(1103,495431697299800096),(1104,2435078316766309433348),(1105,8892375605650315141217),(1106,14094470002978360655934),(1107,25636487219),(1108,3137905),(1109,9445872508951536042172),(1110,103366442524819),(1111,101167016362047),(1112,77380587498735597457416340),(1113,97867675459607),(1114,4612100396326377136148),(1115,2150190453584585897409895756611588),(1116,1153060609606779061),(1117,1265559329550417942),(1118,633901773084911518939671339176),(1119,235851754373152),(1120,210014305050686),(1121,105015844151461),(1122,3416373),(1123,1153060609002676412),(1124,140754468692149),(1125,25692699239112873404039188),(1126,32644723813301223768604740),(1127,30528992889958886600376340),(1128,815233455163998304),(1129,1071984270166769833),(1130,139100570427540),(1131,855785096015585430),(1132,19647332235247982129446932),(1133,4169428067158266814496),(1134,1391648023012311072),(1135,3514709),(1136,1134960438653132824),(1137,1044936279962443912),(1138,1153060607593250925),(1139,3383655),(1140,436899197338763296),(1141,25636094003),(1142,71335183677961894102401192),(1143,1531270607113969684),(1144,1010193228122421061515146305602),(1145,508967236401610800),(1146,1612345298024652847),(1147,1040432680804884615),(1148,1445689568803454996),(1149,169880385658902),(1150,227054990114838),(1151,279804976653788186213557207060),(1152,119989023840511190087385094),(1153,101167015649303),(1154,208915598639164),(1155,1441240395807162416),(1156,1044962122512515183),(1157,563017030878871612),(1158,12415565848),(1159,1531274456545517588),(1160,2531625),(1161,7342659913237203697806),(1162,1017933926403367090),(1163,1387154318989631508),(1164,3449175),(1165,210562315862086),(1166,3813571725787947113133496344362408688987717636),(1167,1441220604597854240),(1168,76171182117838041390874820),(1169,1139542110049312935),(1170,1040435979876712623),(1171,3449129),(1172,123314603042287727034376258),(1173,210564866080828),(1174,10330361346455935041553),(1175,262473514794756239832709087236),(1176,101167217803412),(1177,9335097462319832735940),(1178,9224227824150620029087),(1179,139100905914530),(1180,9445872513900143747260),(1181,10330568516986596392967),(1182,1540278906014343187),(1183,549492487027671072),(1184,815233455163998292),(1185,131956831281236),(1186,137454121795771),(1187,262463238002884740209226858500),(1188,210562987032656),(1189,3121495),(1190,115466435861710136658329681),(1191,188572754477088),(1192,3514711),(1193,4612122915425703477313),(1194,139100570427539),(1195,9445602261634255175839),(1196,10920927384338698674214),(1197,1711436585461653596),(1198,37783433354935644281241632),(1199,774712055513211030),(1200,139100570427525),(1201,10921269684298993442854),(1202,1441249191900184608),(1203,6491004971315210977273829407555616),(1204,3121493),(1205,12617964798070036307989),(1206,42041703709569996652487871197344858257),(1207,1603336999258267693),(1208,1787965337157812228),(1209,37782510923167362550505496),(1210,11806425149670160670752),(1211,1333157301674344456),(1212,17181769921),(1213,9445818460800285515857),(1214,202317723689008),(1215,414379000178720788),(1216,67101803230257777208451222),(1217,8296352310013454361379438493581316),(1218,4612100396326712680473),(1219,125355601207437),(1220,8892402627796626964589),(1221,1040432680938946695),(1222,14020088513049064480837),(1223,17181843625),(1224,1531305793096949828),(1225,103366442524836),(1227,981897982156210240),(1228,1950085029682266120),(1229,8117414171977224282252),(1230,1711498158918287452),(1231,1031425481885761669),(1232,12148048020),(1233,30528992813381748808515604),(1234,1783483730447679532),(1235,37783433354950489835978772),(1236,8449437547608159715461),(1237,14610298737421724516418),(1238,103915996954786),(1239,15385147560759206117436),(1240,3023201),(1241,77380587498732848476881044),(1242,2531609),(1243,89464680070542517336350758),(1244,15975263202941212065817),(1245,7674638255618497020040),(1246,131403989008559),(1247,828761849185280148),(1248,11363577184513824161817),(1249,12617949348),(1250,12752167062),(1251,9335097462319832473764),(1252,62871116281942085045723278),(1253,1265558230038773780),(1254,1751936540138848260),(1255,27808430166941764950343700),(1256,2810165),(1257,3481897),(1258,4259861579572952101802860055828514513929420804),(1259,1612349146651205670),(1260,1044962122311188615),(1262,7084378486152579170452),(1263,1026940575633997924),(1264,495452590436761638),(1265,1360489753617170144185781189860499247757164550),(1266,1010265461698437987236273733664),(1267,563003285909782560),(1268,869295895098941590),(1269,1612420065151172646),(1270,1585320401255964704),(1271,1153060605445120093),(1272,106115490029732),(1273,14906689647095226834988),(1274,1657386792527601711),(1275,14020088513050138124341),(1276,1153060607593251003),(1277,25389877416323669033009156),(1278,1026918033095172228),(1279,88521356869648),(1280,111225344823614089892069413),(1281,7674638256168252801157),(1282,936845490254913669),(1283,8043699247229109936261),(1284,1040432680335065238),(1285,106115624247446),(1286,12987016787981436035104),(1287,1711436585461653564),(1288,14020660528477266149436),(1289,1711436584052072507),(1290,4058747620859629395990),(1291,6896281739058667973788143892611076),(1292,139101174407316),(1293,307042983687519092713074475052),(1294,307042983687532610109160570929),(1295,277330608654923736974124138512),(1296,307042983687456031321362907180),(1297,869298094323679380),(1298,106115490029716),(1299,114859759342597481028755488),(1300,1612345298024325127),(1301,10330559509787811454981),(1302,1950127362490720288),(1303,107606942186589563183054925),(1304,168797668150216573936684183442075429158916),(1305,3129451),(1306,7748142939086975578280643652861996),(1307,14094852772111974023247),(1308,8892375587506359509128),(1309,14094897806459651350560),(1310,14905446628855839596585),(1311,108312969494662),(1312,1040435979474034838),(1313,1540278906819649555),(1314,10920927381589449711621),(1315,1391629878721429524),(1316,1265537886321934344),(1317,14508622630536774728974344),(1318,1720513058714304662),(1319,12953493652),(1320,103375185313601849316220934),(1321,68916446482411163823112337),(1322,1085495069049110703),(1323,119860593524822),(1324,208919893876828),(1325,549474892828344352),(1326,14631461015),(1327,15975263196342934249477),(1328,9335115471767049961634),(1329,25637544058),(1330,5192923329041046992433677784809634),(1331,7674638256168252850309),(1332,1026924081281597608),(1333,3791296842547965798877896812522907600360095748),(1334,563003285909766176),(1335,515031419242265535929763594376),(1336,1585335794821406752),(1337,4612122914324648034324),(1338,154487893917728),(1339,3579028655863706583048),(1340,227057540669543),(1341,564557484106178380711456882836),(1342,1080983771162443888),(1343,1715907196182986784),(1344,3579082728200118468628),(1345,7121298999747529801873),(1346,9335178522162772680869),(1347,4612194981816639914016),(1348,72845455265533977341075596),(1349,1040432680939151519),(1350,14020088513049668362285),(1351,563012083076882480),(1352,9445872513900143747292),(1353,23019241534),(1354,1914091971422060592),(1355,3579082729299630096406),(1356,7047093135904143048724),(1357,10920688686960572833809),(1358,68915560935102388437680260),(1359,68623687457151986946961698742191243308),(1360,169882936025191),(1361,140753663484088),(1362,1071984270166999137),(1363,1062977070912282788),(1364,140753663467704),(1365,129757876101316),(1366,52896666541324006669254792),(1367,815243901531111464),(1368,127008962560135),(1369,139104396026040),(1370,17614238568164834107961725334996574212),(1371,130857387728993),(1372,140752992379064),(1373,126041880375618785197236244),(1374,77378373745327715944513681),(1375,549501284194771024),(1376,106115691249704),(1378,831929559901757939104627564577),(1379,1603340847884836900),(1380,4612122917624860639254),(1381,4612194980714980483113),(1382,127008961847393),(1383,10330361346455935025169),(1384,25692699239116721896177684),(1385,1071984270166999247),(1386,130881605044285370578313236),(1387,70126147096801536703266948),(1388,4501514517374382506016),(1389,36875853429412795251048468),(1390,1950087779065298964),(1391,1080994217999245484),(1392,9335137996365948010660),(1393,103366241099924),(1394,71335183677961894706487477),(1395,22951944259),(1396,235851083300934),(1397,197368176328774),(1398,1585329197751148561),(1399,484580867991042345405566264820243863289892),(1400,14905446628856040955950),(1401,1878034033519509524),(1402,13577312605486631624745),(1403,37782916774054983438344217),(1404,15680241429891399680048),(1405,495449290693918752),(1406,140753059193013),(1407,1062977070777794597),(1408,15089914069593136472110),(1409,8560329682881567031432),(1410,139104396050616),(1411,1080990916511342742),(1412,139104396042424),(1413,32040297639337375192899590),(1414,98967322140813),(1415,584377824689863836486870564996),(1416,25636487259),(1418,8523224517305122979973),(1419,103374078441400680801665031),(1420,119860593524820),(1421,131957436039345),(1422,1540287703248707663),(1423,887308094182588581),(1424,2150190453584401461496005454520324),(1425,5829734125080100175894),(1426,127008962560169),(1427,563010433071095840),(1428,86867928686625),(1429,141295566585940),(1430,119860593524760),(1431,1468229559052197894),(1432,9335097462319832539309),(1434,131957435982001),(1435,210015110439015),(1436,1153060607592603709),(1437,1080994217999302797),(1438,193520556679200),(1439,131956831281231),(1440,16980517033),(1441,262463237744553761983627837444),(1442,8781695141205238923414),(1443,130857387729065),(1444,1026913079789002789),(1445,108099036849946628),(1446,508963389520199718),(1447,19948751844240868136501252),(1448,1044962122311188519),(1449,32038674249289998237229062),(1450,3579078224600491098132),(1451,119860593524832),(1452,75566571435847176828919832),(1453,11363649242107862130708),(1454,69822255277290414245298200),(1455,8560118009301034123397),(1456,1071983716921057446),(1457,1067474069577007252),(1458,4612122914324849532953),(1459,130857387704417),(1460,25637642350),(1461,3689691126247949647876),(1462,262474119257666047147430658054),(1463,247614304797868534487954014212),(1464,1720443784716410942),(1465,12953329760),(1466,10920747237604623458312),(1467,11806353092076257017881),(1468,129757741859012),(1470,6896266878942124250284575321800708),(1471,1711436585126027349),(1472,30225949706249592599814150),(1473,3300654586221255948571070830489630961832181764),(1474,3136185196506557620230),(1475,114855036976131106944147509),(1476,18777597050402363529304283675741339692),(1477,29319845709415372709634068),(1478,11363649248705133256724),(1479,1720410795877490721),(1480,1842007436194955310),(1481,1000345016164403387604566089736),(1482,124807321796758),(1483,828761848111349908),(1484,1657386792527716423),(1485,67798091991571342324599619614803509296),(1486,11363487112520941248532),(1487,123324527390587836625862718),(1488,108099036648620036),(1489,9445602263833815285919),(1490,25636085819),(1491,1585320400450543648),(1492,13429788191944442880044),(1493,119688268305299409180672066),(1494,12752191651),(1495,9335183037310225391812),(1496,76473302878739515617616004),(1497,1333162799232499748),(1498,855785095612850311),(1499,13577312604387119996969),(1500,1080952431926181952),(1501,1540340479806816278),(1503,36557684859612732508375924543407251604),(1504,9445602261633785413792),(1505,70126146975189502417502341),(1506,12617964804666367746055),(1507,114859316620739711664037924),(1509,98962489647125),(1510,101167217795220),(1511,1603338098971279396),(1512,1080962874132307989),(1513,1026919677798555669),(1514,8523328114940160647304),(1515,10330320810210796642311),(1517,626464157218677832465725423761),(1518,125906699329705),(1519,105014904504479),(1520,9335047910078071439424),(1521,5132011720998753307411646193516692),(1522,99515802632216),(1523,56494218272293881969218881507607855110),(1525,17614319690375003757757909580850020358),(1526,129661205300309603727384597),(1528,7084378486151639433280),(1529,1040435979876712617),(1530,87421308928096),(1531,716155362873475096),(1532,1589832798251384880),(1533,1720442135448633391),(1534,828758550046302358),(1535,15385048483766427336781),(1536,519972061981303398002415716510946866815042),(1537,1080990919531282601),(1540,9445872482560236585119),(1541,828755251108692070),(1542,2150158270771006118235230095859718),(1543,10939957300),(1544,122406949266701350246432772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652806,get4 s2652806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2044b9cb6512e5 0x15c1a445298a52 0x3140698852932b 0x203c39681290102) (w 0x21141cd49db8a52 0x3cc2ef85dd10f6 0x64c214815b00b6 0x214c06b83ed16aa)) (q (w 0x2a040948081018a 0x282425388210737 0x1dfc18d83ed0b3e 0x20406288190fc6) (w 0x14a4407872d0252 0x2fd2294c9db055e 0xc6c2cf8b23093a 0xabc04082d701a6))) (q (q (w 0x149c4af449d8a52 0xc6c2cf873d0a4f 0x12743b384a1055e 0x127604089730a52) (w 0x25ce06e80df0cfd 0x20b449787490042 0x2c924edc7e307da 0x100c4ed88211776)) (q (w 0x177c2ee887b108a 0x34c4e780ed0852 0x273e062845307da 0xc6c2cf85270e91) (w 0x273c25082af0efe 0x1cb4062812916aa 0x203c294808107da 0xedc19a449d893a)))) (q (q (q (w 0x149e4af88d7047e 0x4665df81190219 0x43a294c4f90bb1 0x3e611f833101f2) (w 0x8fe21784270bb1 0xcc41db818516bd 0xcd401980f891af 0x1084019c8d70232)) (q (w 0xc443b389a716e6 0x201207cc73d17ea 0x3e425f84c10946 0x156c255873d17ea) (w 0x2f2c15a859d101a 0x20413583ed0f76 0xc4429340f9893a 0x1cf45b98119856a))) (q (q (w 0x127407c87670f76 0x133a07cc49d10c2 0x90c29743358976 0x110c4af84f107a6) (w 0x216c3418735111a 0x197443d84bf01a6 0x31420089a70cbe 0x167c253855b0e2e)) (q (w 0x10ac3aa808107da 0x128e07c849d0f8e 0x2532253c59d0e55 0x254442386eb0ab6) (w 0x34c41a85d10cd6 0x175439244bb8856 0x1bac3888a090ab6 0x149e15a883512a2))))) (q (q (q (q (w 0x156c4468511134d 0x1a0c221842b07da 0x100432e887b10b6 0x2fc0638a6a8a5f) (w 0x12443d88150802 0x7441b080c90dca 0x156c39284f30baa 0x12ec29387111412)) (q (w 0xad404083ed094e 0x3e421587190946 0x10ac1f6852e8193 0x326064872c894f) (w 0x197c5dc80d30231 0x314215877b0e8e 0x49c1ed84488977 0x31425384ba8893))) (q (q (w 0x4c4019867e8977 0x1dfc365831101ba 0x197c21084ab0e92 0x12ec06282b501a6) (w 0x204251859d0192 0x462019c0f9093a 0x1bac2ed41198262 0x149e33789510d42)) (q (w 0x1dfc01981190e91 0x128c2ce80c90976 0xce040849d01f2 0x32643a832d0ed9) (w 0xa8a07cca510885 0x21f42214119862e 0x1924193432d8802 0x128e2508776893b)))) (q (q (q (w 0xe6a019c0330ed1 0x4a404080c507da 0x50c0a281ae8737 0x1bcc1bb81b28977) (w 0x4c43a4452f8312 0xd941b0826e8ba3 0x300c10782a084df 0x3032324c189168e)) (q (w 0x2854588836503f6 0x2ffc37188c11052 0x64c1f6844d09e6 0x1bac33786a10cd6) (w 0x69a365c83512a2 0xae2c6802b0a86 0x9dc5be802d0805 0xca23b6c8c510f6))) (q (q (w 0x100240ac12b045e 0xa9e43d8403054e 0x74a43ec35117d5 0x205246bc241046a) (w 0x221e1ed812b110e 0x27924a6c12b0655 0xb5418f860916aa 0x9b44f149cf87da)) (q (w 0x21f44edc53d0a72 0x130c4fa49e384ba 0x16cc4b88389134a 0xb5416785bf0eca) (w 0x21f42018ad10cce 0x19ac5e280ee90fb 0x2ad24fac0d70bbe 0xfb4201840106a6)))))) (q (q (q (q (q (w 0x2b0e10e852094a3 0x10cc27c864d13e5 0xf7450044338ffe 0xc7c190864704f2) (w 0xe1c2b085951016 0x2e3420183510866 0x16fc43d86bb0dd6 0x19ac3378951024a)) (q (w 0x20d432f88530ce6 0x314019856d07da 0x1adc43e43218102 0xdba153c9e3054e) (w 0x100c20083530f5a 0x147a1b7c0c507da 0x9d437c8597063a 0x16fc422885b0d76))) (q (q (w 0xdbc333865d0cc6 0x35c15384f90702 0x15b4062832101aa 0xdbe1f680810066) (w 0xf040c0821d0401 0x101c48e86071016 0x16fc48c85ed171a 0x1bb437385a50b5e)) (q (w 0x96c4ed859106a6 0xe0427c836f0a72 0x15b40c983ed054e 0x35404080c50066) (w 0x18420c0c32101ae 0x10045c684571016 0x80620183530b5e 0x184c4228369080d)))) (q (q (q (w 0xd4c3d686450402 0x3141f684030802 0x8062b080d701aa 0x2e343b289470b29) (w 0x199c32e85bf10b6 0x35c06a80c50402 0x4941ee42018ac2 0x87427d889f11e6)) (q (w 0x1ed21b4c6071016 0xda45c68159098a 0xd4c3d685af0cb6 0x80429e825b13b6) (w 0x35c0c083870706 0x3141f6832101aa 0xb543a241818102 0xe8c3ff843309f2))) (q (q (w 0x254443d86eb0806 0x20d432f88fb0cd6 0x1112190c0c507da 0x16fc3418765156a) (w 0x314528866710f6 0x86c44f436f8252 0xe1e5d388968703 0xb3c22c8ac30c0d)) (q (w 0x9d44e084030b5e 0x21ec35d8b8d0eca 0x1a3434186870b7e 0xfb41b783d5088e) (w 0x35c06a8129018a 0x9c1ea892e8783 0x2e02219c0eb088e 0x44a22bc0d701aa))))) (q (q (q (q (w 0x21c42c845ed859a 0x14e44f184f907aa 0x35c1f68b550782 0xf06062812910a6) (w 0x152c133829503a5 0x9e2308cbdf0546 0x231443d87e117ce 0x191e195862d0c8b)) (q (w 0x201a326c4211501 0x2c442ea84f1168e 0x20d42b089510dd6 0x1be640287d10642) (w 0xa7c181817913c1 0x271c2a5844b053a 0x257c403816309e6 0x128437c80d31412))) (q (q (w 0x1c840c088050e7a 0x15b44308081055e 0x166440687d10ece 0x2c6c5b041818066) (w 0x2f7c41d829b06d6 0x1d458a81610076 0x3406e8b5d0d8a 0x1c443928a090312)) (q (w 0x20413584530d96 0x1aec38c80330b32 0x1a42006c8350cde 0x3742a646f98256) (w 0x28240c48b471806 0x2f0c362454d8e22 0x20a406f80dd02f2 0x1dc2a687250a4e)))) (q (q (q (w 0x345e986ef0942 0xcc2cc808104d6 0x2544375866f0d42 0x1664395400d906a) (w 0xabc006454d8066 0x6042a686f90e1a 0x1c5c41a88450d02 0x2822006c0330b36)) (q (w 0x1c9438887b5855e 0x254435086eb1052 0x12402384070cde 0x16641f6872b170a) (w 0x3406980810066 0x5e44148724801b 0x45c01b81ad1606 0x37c06e86c500e2))) (q (q (w 0x12ac0978711055e 0x2c1c2938724835b 0xabc38686ef035a 0x2544375866f0d42) (w 0xcc2cc854d0df2 0x1a040c0865f0842 0x1c5c0068835108a 0x1be2006c0330b36)) (q (w 0x6b61ed822f17f2 0x1b1422a80f7021d 0x6d404e816107c6 0x1dc03e824100d6) (w 0x13cc0d686ef025e 0x257c255872505fe 0xabc388870d0f6a 0x166439581810066))))))) (q (q (q (q (q (q (w 0x1c5c00680d30066 0xaa006c0330b36 0x2a6414e406b89c2 0x271c015854b0842) (w 0xe6c40b816309c2 0x257c40f82ff0956 0x1dec3a382af0f6a 0xcc2cc856d0fbe)) (q (w 0x604094885301a6 0xae040800d018a 0x2db4414817f1181 0x2cf449483d50be2) (w 0x216c3418897088e 0x197443d884511ce 0xe6e18389ce82ff 0x216c34682cf11d6))) (q (q (w 0x17742f386450eda 0x2df401380f30bbe 0x64c1e0817f0806 0x35c01583ed16aa) (w 0x314094885301aa 0xae0408181001a 0x5fe1a088670e5d 0xae04083ed0056)) (q (w 0x34c3da85db0f7d 0x2114473885b106a 0x45a2a6c2af0eaa 0x374581867b006e) (w 0x1dc3aa8b0701be 0x1aa429a8a14822f 0x1efc27985d50d96 0x49c37b8735022e)))) (q (q (q (w 0x12ac3d984470246 0x108435a8681055e 0x197420084230852 0x166c2cc87c50a9a) (w 0x2041f6800d018a 0x20d44a886eb0302 0x45e019856d0056 0x18542b383151269)) (q (w 0x5dc49b81d3082a 0x6cc12082351636 0xe41b58b071606 0x114c365837f0f7e) (w 0x3ac21986f700b6 0x45c1e9844107b6 0x12ac3aa87b304d6 0xd3c34085dd055e))) (q (q (w 0x100421184290806 0x16643e2854d0cba 0x314019859b0056 0x60404083ed001a) (w 0xd4c03587bc8073 0x257c293891d05fe 0x35c3da87350f7e 0x10a4211803901a6)) (q (w 0x197420184010842 0x1ecc06282af0a9a 0x1f1425583ed0eaa 0x2040c0800d0b32) (w 0x1da401580330b36 0xae34e8312801b 0xe628b89b1088d 0x1dea035c43b17c1))))) (q (q (q (q (w 0xce208bc14305a2 0x6060988957061a 0x1f92168ca631549 0x2012186c339040a) (w 0x1002189c8071572 0x12542ab43399122 0x12fc20b44338e4a 0x105e21083fd0b1e)) (q (w 0x153610889130c05 0x9ba219c2ad0865 0x19ac5ff860f0ac2 0x11341f6883510f2) (w 0x101c1b28b848be3 0xfb42f880d30a4e 0x13cc05f80c70e32 0x2b1c26282208d53))) (q (q (w 0x1b941b285fd107a 0x96c2ea81d10dda 0x1cac0a986a90a72 0x31c1f684a510fe) (w 0xc3442746a9817e 0xab43548556861b 0x34c2ed46a98866 0x2114473885b0812)) (q (w 0x97413781d08bb7 0xbdc47246cb8a72 0x1a3c2008421158e 0x1cac0a985db0cba) (w 0x155c1f684a510fe 0x1c4c3548433055a 0x158c2084433801a 0x10ce21987168823)))) (q (q (q (w 0x162424f84a50fb5 0xa24511854715fa 0x1c5415882f31162 0x1932144c4330172) (w 0x127c3e988bd0246 0x1c441f685570e42 0xa2438a82f30562 0xa2638b8433001a)) (q (w 0xa26144859b0e2d 0x162a219c1271259 0x254421086eb16d2 0x110a326c8350cbe) (w 0x1a0c0d185a90a2a 0x21ec2fe85bf0d2a 0x100407386670cc6 0x6ae0a980c50356))) (q (q (w 0x16443768ad50dc9 0x162c2c78559097e 0xfb432681ab0842 0x12544bc4515818a) (w 0x20f426846a98b36 0x49c56747db918a 0x1a443ffc82f0fcb 0x219448e4691824e)) (q (w 0x2a04515842916fa 0x20ee06283ed16aa 0x5ec2b18b911251 0x17544608b110886) (w 0x239c42d86831052 0xfb4200865d10f6 0x2ee4604486589e6 0xb9438148678e8e)))))) (q (q (q (q (q (w 0x1cfa381c76f0e82 0x1dbe3b5870105ca 0xd4c0a986cb1381 0x100c21484230ede) (w 0x184c32e872f0802 0xfb434887030bb6 0x4c45d14703818a 0x219c381873105ee)) (q (w 0xab42ab849f094a 0x1aa42cd8289001a 0x2c4413786e28e07 0x2fb405e86eb0d46) (w 0x1f4c08388bc8edf 0x166c17982811432 0x149c48e4107855a 0xbdc32680d301ae))) (q (q (w 0x16dc3b784010846 0x176c32e868f145e 0x1e1c3d387af089a 0x41c3d487810f3a) (w 0xab42ab84a5093e 0x341f686a90e06 0x233a179c59b0512 0x11dc41a45278a7a)) (q (w 0x270412d822288ef 0x1c0e2fe85bf0346 0x5e44e0800913ad 0xc4414e82a104b2) (w 0x912004c0d30e7a 0x4cc3e7833b05ce 0x292407741338622 0x4cc37f8065045a)))) (q (q (q (w 0x13cc0a980090e7a 0x1d9c403880d100a 0x155c06284a5093e 0x1e34354859b055a) (w 0x41e24f81068013 0x166c15685570f4a 0xa2400682f30012 0x16fc34a85a88013)) (q (w 0x16a2173c6670cc6 0x163c2df883d097e 0x102421086730cd6 0x1452179c3ed0cbe) (w 0x1aac30384d109f6 0x16dc1a887ad0b5e 0x14f412d896f04da 0x16fc34a89c104f2))) (q (q (w 0x15b41f686670cc6 0xbcc06a80d702a6 0x13e428a426d818a 0x265c2c784db0f8a) (w 0x294420083b90842 0xfb42ac856504da 0x9b606282f30f66 0x108419dc2e70801)) (q (w 0x9b444a858b097e 0x9b60a980c507da 0x125418b8b950905 0x34c3df8937031a) (w 0x20d4528835f06c2 0x186c42288df080e 0x9b416682790c26 0x1ecc3c183ed02a6))))) (q (q (q (q (w 0x31400687350eaa 0x1efa136c0090512 0x2adc2ac87c50baa 0x13c42c587570dd6) (w 0x1024326842112a2 0x31413583ed0cbe 0x7a40f089ba8b6f 0x11941bc837b163e)) (q (w 0x1f9437b849f08c6 0x15fc20086670bce 0x9ac3c183ed0842 0xdee2a180c50e6a) (w 0xf0c07b8a670e9d 0x80c4ff811f0236 0x1a44151808b0dee 0x1f145ef81d3132e))) (q (q (w 0x163c3ab84e109be 0x151c2b2856706f6 0x1cd413587550f06 0x22e2db80d3018a) (w 0x17a432081510e05 0x39c5cc80f906f7 0x219442286bb0d06 0x1974331887b1502)) (q (w 0x1f144bf84010cce 0x162449c8421097e 0x35c06a808b0b16 0x1ecc3c183ed0b6e) (w 0x1ef414480c5001a 0x2072045c00904da 0x31423b88fb00be 0x10fc1e189c88b6f)))) (q (q (q (w 0xa8c08f811b0406 0xc5c04385b701a6 0x1bdc4ff893703e6 0x160c3ab87c50d22) (w 0x1ecc3c185470aca 0x31439a826b0eaa 0x24da2c1c2cd0f7a 0x16fc354c6d703e6)) (q (w 0x225433380d7029a 0x10842c284010cbe 0x3143aa87b307da 0x191435b4585859a) (w 0x1efc10984f30a32 0xf3c1e18ab70132 0x46c08280fb132e 0x34c06b80d5023e))) (q (q (w 0x24dc0f980870b6e 0x1a445ef86f713fe 0x1f1425f84e109be 0x160c2c287570b0e) (w 0x9b43de808b059a 0x1d543d9878307da 0x314006873504d6 0x16a2045c0090512)) (q (w 0x20f4375840313aa 0x18c02f85bf10f6 0x11dc339866b12a2 0x9b606283ed0812) (w 0xd4c16f89710c41 0x100c2d481df04b6 0x21ec41e82791382 0x31437686e50b7e)))))))) (q (q (q (q (q (q (q (w 0x13c455242df82a6 0x16442a987bf09bf 0x151c2ac8a4d0baa 0x144c0d145838a86) (w 0x199c17380e70bfa 0x3142008a810356 0x26e436041ab82a6 0xf542c885170a72)) (q (w 0x3141738a5109f2 0x10fa289c26d02a6 0x237c07d8a510772 0x21c30d811f0236) (w 0xb3449b8279062e 0x108428984bf0b1a 0x35416f85830356 0x54c13680d301ae))) (q (q (w 0x1bdc3aa87b30ada 0x16643e2869113fe 0x3439a83ed0f06 0x6ae0048289018a) (w 0xae4041c08301e9 0x974052863904ea 0x21ec2018b7d06ae 0x19cc335806300be)) (q (w 0x11dc47d84290846 0x3141f6865f0812 0x100c1a78b7881eb 0x15f42c186e510f6) (w 0x16643e283ed0a86 0x180c0a889768573 0x39c3df85e90bfa 0x21941dc835f0cce)))) (q (q (q (w 0x1ac4bf84011502 0x343d987830842 0x35c00483ed018a 0x60a16fc28901aa) (w 0x17bc2208539157e 0x16fc38180f31382 0x60e06285e70bfa 0x14642b181f50611)) (q (w 0x13cc2ea8829114a 0x2e641d78b6d0c4e 0x1a9436086ed080e 0x10a43d983ed0ce6) (w 0x5443b941f58846 0x10a422b81f50306 0x35c06284010806 0x1ecc1f680f501aa))) (q (q (w 0x3e4073837a83eb 0x35c0628a8110ca 0x3e61f6840701aa 0x1eb403181510305) (w 0x101c5cc80f9075e 0x21ec42286bb0d06 0x7d4333865d0cc6 0x1ecc1f680f501ae)) (q (w 0x154c0398b0e81f3 0x26410182a117c6 0x40c21f83c3012a 0x47c08d810501f6) (w 0x24dc17f8317010e 0xb7c07c84bf0b1a 0x1ef407a80d30572 0x1a4437b89ff0356))))) (q (q (q (q (w 0x1cd404585990f8a 0x9ac3aa87b30f06 0x240068289018a 0x19cc2df82788117) (w 0x54c1798835059a 0x275c12d88b681f3 0xb9c47386c3098a 0x16a2081c44d0cba)) (q (w 0x1eea082c2791672 0x29ea045c0090116 0x1b433d826501ee 0x12541b5837f00e6) (w 0x1cd4091834f07a6 0x1ac54b83ff0886 0xbf405c83ed0842 0x2114340866b10f6))) (q (q (w 0x402035c453106a 0x1d842b381eb13fe 0xbf445c89b30b1e 0x13cc3b741019192) (w 0x1ac1ff87bf06a2 0xfb422981010842 0x2e42e087c50f66 0x20d4335887b0186)) (q (w 0x127c23e406b8dee 0x179c219806b0f7a 0x1e0c14488350ce6 0x24045879b001a) (w 0x1ac00487ba80d7 0x150c5b387be80d7 0x193445c84f109e6 0x1f1432f82fd0842)))) (q (q (q (w 0x1efa080c7bb0b82 0x1bac2ea8591159a 0x40208dc83512a2 0x24045879b00d6) (w 0x1eec43287be80d7 0x7ac2c78421092a 0x2f7c05c82fd1326 0x11f415489c50d7a)) (q (w 0x1e0c03580d30e6a 0x1f143aa87b3001a 0x24045879b0b82 0x17c1ea8a3080d7) (w 0x2a5c2238a0d13da 0x179c06183ed01e2 0x20d442286810ce6 0x2e41548bf08203))) (q (q (w 0x2cec087411f8ada 0x265c2b280fb0b1a 0x270a0c1c3e307ca 0x2140c18095130e) (w 0x25b406780cd0cf6 0x20c31c41838b82 0xd5c29c8563014a 0x60c229811b16fa)) (q (w 0x100c21084290846 0x1cd43d983ed0cbe 0x17043e286910dee 0x17c031805b0ce6) (w 0x20d4335887b0246 0x214c17e878308ee 0x217c144800d023e 0x24045879b00d6)))))) (q (q (q (q (q (w 0x63c4aa867a80d7 0x5ac3de8b4d0f7e 0xbf40bc89c30c3a 0x271414f830317be) (w 0x1ac06982a904c2 0x17043e287550e6a 0x26004808b0f36 0x1c1425286911045)) (q (w 0x1e4c15681330aae 0x1c9c06287690e86 0x243e0859b0eea 0x2bf4255810680d7) (w 0x1f042cd806b0f56 0x2600488090012 0x74a035c5030909 0x6343084083926a))) (q (q (w 0x2602052c9370117 0x6342a64107879e 0x46c083850a8237 0x17043cd410797be) (w 0x47e28185308237 0x1d92099c5030a55 0x244a0c1c0c7086a 0x2e645b641ab8422)) (q (w 0xd4c293818283eb 0x2ec42334183818e 0x5bc233426588c6 0x5a4247428986b6) (w 0x1a0c22142b986b6 0x239c42d882885bf 0x10044f785a885e7 0xdee462887b107a)))) (q (q (q (w 0x252104c2090d11 0x63404140898112 0x6ac24140838546 0x99c145841503a6) (w 0xae1bd802a8357 0x9e21e1c3111759 0xdac0354435936a 0x123e1ac893280d7)) (q (w 0x27e208fc3e1023d 0x141428181d308aa 0x5e45d945138e22 0x1a64035811f0bfa) (w 0x112c2c5845d08aa 0x13742898aa50a86 0x150c451411f897e 0x47c2c7858908aa))) (q (q (w 0x47e390871502a6 0x1414281839d03a5 0x150c2b28567154a 0x20a289c4db09ba) (w 0x1ccc3088bdf0516 0x2e406280d3181e 0x162c2108a81152e 0x155c1f684dd0a26)) (q (w 0x21ba289c0090252 0x150c2ac8aa509e2 0x144c2c785890842 0x1aa289c0090252) (w 0x10e40418b570522 0x199c2df89c104b2 0x136c210857f0802 0x1ae3b384dd17be))))) (q (q (q (q (w 0x29942b2836b16ad 0x1d9c26d806b0b16 0x2d5c1f0813280d7 0x1ac2c48565118e) (w 0x1e945e581530e7a 0x1ae1f685570a26 0x47a041cbdf0105 0x13740e9406b80d6)) (q (w 0x159c52a858f023f 0x2012099c58b0a86 0x124c03587230a26 0x1cbc5d38a5080d7) (w 0x237c44184071466 0x184c30d884510b6 0x54c062827910a6 0x34c052436b87da))) (q (q (w 0x2409488530e66 0xdd429840a58ea2 0x63419584850426 0x2fb449b86330a0a) (w 0x144e0048129059a 0x1eac28982ff0149 0x24094836b0ea2 0x141449b40a5859a)) (q (w 0x259404f45138ece 0x3cc03286ff07d2 0x2314316861b0bca 0x8f404f451784f2) (w 0x49437f83e9126e 0x144c3b382cd0a2e 0x2943d28bcb02a6 0x253437740a58012)))) (q (q (q (w 0x19cc109823d0c6a 0xd7c1ba8407013e 0x24dc282818d090a 0xfb405287210e22) (w 0x27e16684930012 0x172a052c12906d5 0xbfc045436b847a 0x214c39f80d3126e)) (q (w 0x2f4c39188050252 0x24035809f0ed6 0x2b4a035c5990926 0x80c296409f8a06) (w 0x145e09e81d28a27 0x1002296c0c51715 0x237c58b88351696 0x1a3c34b85fd108a))) (q (q (w 0x15361f6852d0d32 0x74c09582490ddd 0x159c278850710de 0x162429585330ab2) (w 0x60c2a6845d097e 0x1154226815307c2 0x14b439287230e22 0x242cc83ed0842)) (q (w 0x111c3ff801e8aa7 0x7e1e983e107d2 0xa8c10682030a61 0x2942101c1d317be) (w 0x1dd41ce83b905ce 0xaa1cec0c50eb2 0x1d0c2ec868506c2 0x80c0f987410e6e))))))) (q (q (q (q (q (q (w 0x34c00f839d03a6 0xb3c4298b550852 0x294094852d05aa 0xae00483ed018a) (w 0x13a4203846f0b21 0x1a3c109884510b6 0xf84283845d0a62 0x1c44596844d03a6)) (q (w 0xfb40a9802b0e4a 0xf84101873e8057 0x1c8c07a89df01a6 0x159c015876b0faa) (w 0x136c2a385590aca 0x163c2c584bf09ba 0x1342015c5990aa6 0x16fc34a89830d56))) (q (q (w 0xce4333866304ba 0x233c1a883530802 0x3141f68153089a 0x97412d8b42873b) (w 0x7cc2df86c3173a 0x11740e986990d1e 0x12fc26e85590ace 0xe74210858f0b16)) (q (w 0x233c33589f506a6 0x20240a9844d06f6 0x201440387d10ece 0x1664287856d07da) (w 0xac39080c50012 0x2e7a015c06b094a 0x16bc2fe885b1726 0x2f406b87ad01ca)))) (q (q (q (w 0xd4c1a8868d0d02 0x11145408a971102 0x162c25f8421119a 0x2409483ed0b12) (w 0x2e7c15d825e873b 0x2ffc307885b0016 0x2f406180d70f5a 0x2a5c44086830d02)) (q (w 0x11341f684451502 0x1ccc06982028017 0x4a43a88853003e 0xff434b845a803f) (w 0x137426d801f17da 0x2c210858f097e 0x151c2ac85650ace 0x24343d28129073a))) (q (q (w 0x1eac2cc80090aae 0x1ea422684a50f3a 0x2e035802b0f4e 0x186425f8695158d) (w 0x7e0a98279112a 0x10a4211826f080d 0xfb4347854d108a 0x14aa015c0bf018e)) (q (w 0x161c22a83e10a0e 0x7c0158ac7097e 0x1c9c38c815307da 0x228212fc009014a) (w 0x97442289d3162e 0x2b6c309861906a6 0xfb413c80f9119e 0x24052871902a6))))) (q (q (q (q (w 0xe7610685128577 0x1bbc1f4823d1409 0x2a5c36281230256 0xa8c06980df01ba) (w 0xac3ae83fd073a 0x151c2ac85810576 0x24dc17f8bdf04be 0x1c9c388870d089a)) (q (w 0x54c2cc83ed0e4a 0x2416680a50e32 0x177c41d402b894a 0x4a406b80d50c8a) (w 0x1f543918bd301ea 0xfb401588111026 0xc8a015c009059a 0x34c07382a30606))) (q (q (w 0x68c0ce817901f2 0x96c25985af147a 0x274c34a89f504ba 0x231419f835315b6) (w 0x233c2a385590c32 0x54c226801f04f2 0x31400482cd07da 0xac3908807100a)) (q (w 0x7e005859900d6 0x1a0433786a10fb9 0x25c40de891d1356 0xd4c467402b87da) (w 0x354214802b02aa 0x214c5aa8a8101ae 0x11d2015c44d07da 0x28f445b85af06ca)))) (q (q (q (w 0xc9c1958305043e 0x30c5f686330d46 0x1e94094802b017a 0x16640048557121a) (w 0x12943ce87ab059a 0x7c3d387a9089a 0xc02005c06b0016 0x2d5406b84290cd6)) (q (w 0x214c296837b119e 0x241f680c50252 0x2b1a00fc44d02a6 0x186421186951436) (w 0x88412e82770672 0xd441a982d5059e 0xae2268153119e 0x1a5421088e5158d))) (q (q (w 0x9e429c86190672 0x28a4416802b0576 0x3e42fa866b0d3a 0x54c2b683ed06f6) (w 0x7e004801f089a 0x2d2c0248aeb1451 0x16bc51e824c80d7 0x35c06a8685116e)) (q (w 0x214c5aa82d5059e 0xd441a98129014a 0x11341f68153119e 0x10042118a1a82ab) (w 0x231443d883d0b52 0x20b4024802b0bea 0x233c1a8856d080e 0xb5422683ed02a6)))))) (q (q (q (q (q (w 0x9744e6402b8012 0x1a8413b86a71452 0x19ac33785bf0fb6 0x6f622681530ce6) (w 0xcac033c12b00cd 0x286c50e85c9029e 0xce45638561075e 0x274c34a862d15b6)) (q (w 0x228430c88c504ba 0x20b4015804904f2 0xd4c2b681bd080e 0xfb40a988cf06a2) (w 0xae0048155089a 0xb3c3428a151435 0x20f413c8b9d0b52 0x19cc33584230b7e))) (q (q (w 0xd4401588350cbe 0x242b683ed119e 0x14ca015c44d02a6 0x23b4232837903c2) (w 0xf3c1248980829f 0x14ac29986ef0a0e 0x48c0958b2908aa 0x111406983d30e22)) (q (w 0x2441a84430a5a 0x211424d859909aa 0x100443d86830cba 0x5563ab842107da) (w 0x53e24d814f08c5 0x150c49c82cd0d51 0x1f443b38809029e 0x24ec5ce859909aa)))) (q (q (q (w 0x179c2df81550e42 0x10841f684010cce 0x55600580090eae 0x14ac49c8507126d) (w 0x11540a783e10a86 0x13540aa80c50e22 0x2c24d85990eae 0x2a5c459841e82ab)) (q (w 0x24e41668937073a 0x1e942a1854b0252 0x5543a88715029e 0x166424d87570842) (w 0x2c26a800907da 0x159421c858c8017 0x19441f0820282ab 0x1d342a385650ace))) (q (q (w 0x20b20dec4db09ba 0xfb41b7827513a2 0xdf40ad4221818a 0x15b411082590406) (w 0x4a442980d701a6 0xfb4004852d018a 0x56c045879082b7 0x162c166893705da)) (q (w 0x1d343c984dd037a 0x214c06987310f0a 0x14b421080c50252 0x1e42045c3ed0012) (w 0x24dc17f8a5502b6 0x163c2a18567059a 0x1cc4210808b0b0e 0x241f687130a5a))))) (q (q (q (q (w 0x16643c2874d0f26 0x22e3c78781094a 0x1d5c210852d0e25 0x2c3c0878d0116) (w 0x1a12005c00907da 0x22e2ca8591060a 0x150c2b38a5503a5 0x6f65ce86d682b7)) (q (w 0x122455342038b7e 0x197442288968443 0xaee296872284bf 0x2a02176c3ed0675) (w 0x100432e885b171e 0x12545a8430187da 0x150c180880d136e 0xce417684bf0b12))) (q (q (w 0x16fc2fe815304f2 0xd7c1f684010cce 0xaec40243238012 0x100412f83230577) (w 0x170a191c00907da 0x17f44db81a30086 0x101c44086730256 0x10e11581530e32)) (q (w 0x1244ac864b0811 0x8ac02185e90096 0x1cac5e5833b8e32 0x2fc59683b917a6) (w 0x241f680c5018e 0x504391436f88d6 0x54c40b88050456 0xb3431a85bf04f2)))) (q (q (q (w 0xdbc20083230cce 0xce20a0c00907da 0x199c2df82790602 0x1042180c3ed0802) (w 0xf642ea82f31622 0x54c40b881109e6 0xd0451984430602 0x1a0c32e885b12fe)) (q (w 0x199c2df8b9d10f6 0xc8e00483ed0802 0x13cc29c825d0205 0x201c0a981830672) (w 0x203440287d11012 0x40e1f684010646 0x2464ac809108e9 0x170c41a864b0345))) (q (q (w 0x10c0d6836500d6 0x1134395822b09e6 0x2fc06383ed0e4a 0x1c840a980c50e32) (w 0x2f4c062800900d7 0x1ae062806a8647 0x10ec0a083230205 0x40e00584210872)) (q (w 0x9e20a0c3ed0575 0x5040a982ed1672 0xfb420086670b7e 0x97c52841418012) (w 0x1f7c53e83b916da 0x97e06b846b1046 0x12c427c872f14a1 0x290215dc51505ce))))))))) (q (q (q (q (q (q (q (q (w 0x97c27281d317be 0x34c15d877b0e8e 0x12fc004812910a6 0x101c4be81f484bf) (w 0x17d433586b7162e 0x1c64395822b06f6 0xfb4214842304be 0x12fc0a9800908d6)) (q (w 0x13c4181848684bf 0x26dc28c859502f2 0x17d433586b70dca 0x97c406822b06f6) (w 0x151c2ac85650ace 0x163c2c584bf0a86 0x1ca212fc00907da 0x8ac47f8b6d0882))) (q (q (w 0x20d4519872b0092 0xfb421180a5080e 0x39c39042bb88d6 0x8ac47f81a301f2) (w 0x100c1a882bb101a 0x274c35d88df0e5e 0x186430d884510b6 0x97c16682790c26)) (q (w 0x3e600483ed02a6 0x179c43d8a2b16f9 0xb4212fc6ed0dca 0x191a15dc5430ab2) (w 0x97c15d858b059a 0x4a407a80d701aa 0x201424a822b0e46 0x50407c87d5102e)))) (q (q (q (w 0x40c004800b07da 0x506024883481f3 0x208c3ef801f103d 0x25f42ea81f4803f) (w 0x1b943978b17080e 0xb9c2fa866b0d6e 0x108c00f822b06f6 0x54c00483ed0852)) (q (w 0xdec35b8518803f 0x2034403822b09e6 0x12fc2ac82ed003e 0x241f6858f0b16) (w 0x147c59f81cc803f 0x11041828307176e 0x1cac11588ff064a 0x216c21180a51466))) (q (q (w 0x18b430c86bb0c26 0x237c200872f118a 0xfb40a982790c36 0x201c60086e2839b) (w 0xd440e6880d1012 0x237c39784010806 0x184c30d88e710b6 0x54c00f82cd04f2)) (q (w 0x7e004856d07da 0x162c25f855908f1 0x16fc36b41cd8b1e 0x197c333814d0092) (w 0xfb4200830112fe 0xb458e892e83eb 0x17f43f088450346 0x1b0435b86b500b6))))) (q (q (q (q (w 0xed41d48519012a 0x204c2c3871b097e 0x6b4380822b0faa 0xc8e40b800909e6) (w 0x74437683650405 0x108c19185590b22 0x7cc04381f50852 0x4bc0e682cd126e)) (q (w 0x13cc0d6873f0e02 0x205c40288110456 0x7c409876b0faa 0x2400583ed01f2) (w 0x211458b401f8206 0x1a6434780050bfa 0x13e419d8417075e 0x31c1f681cd0962))) (q (q (w 0x54c0628719017e 0x147a07cc0090456 0xcec1ea84f90d7e 0x2e1441a42038456) (w 0x1b3c2fa866b162e 0x3e4166820307fa 0x2f4c39581531796 0x31400483ed08d6)) (q (w 0x732191c0bf018e 0x2411580f909e6 0x68c37c85c281f3 0x17d43358683162e) (w 0xfb407c82cd0d9e 0x31438c80bf018e 0x1c84004822b02a6 0x31403583fd0e56)))) (q (q (q (w 0x7c1918bd30012 0x2b1a00fc00b0206 0xf04389406b8daa 0x243c787850f26) (w 0x5e435640f98f2e 0x3e607c878c8207 0x95200fc00b003e 0x81e04e8095040e)) (q (w 0x74c285807d0111 0x2ad2044c12f066e 0x34453e80210772 0x7bc08780a901f6) (w 0x208c21084eb16c6 0x2f7c36642558fbe 0x95627282548647 0x142c43d83b914a1))) (q (q (w 0x150c15d8aa50dca 0x10840e082550b1a 0x9563ef8823102e 0xc8c5ef854b0355) (w 0x15f40c68a608357 0xcee0d580830546 0x34c210825517be 0xf5c22342558ef6)) (q (w 0x179c183868d0bb2 0x4bc38487e50e96 0xb3416a82cf04aa 0x208c3ef8747014a) (w 0x4a45aa8853102e 0xfb4004852d0852 0x28cc2d384b2814b 0xcfc1a288ce84ab)))))) (q (q (q (q (q (w 0xfb40a982550782 0x3ec50380d0868b 0x7940f7810f0152 0x20a054c12f09ca) (w 0x1fc2c680a90356 0x1cfc16680d1825e 0x97c38082bb0c8e 0x1a441a2876b0faa)) (q (w 0x108424a80a50456 0x35c06983ed0a5a 0x24094885301aa 0x1f7c015881e814b) (w 0x1db2015c8171046 0x20ec2ea85df0a72 0x204c3ea881104be 0x35c1f6802b068a))) (q (q (w 0x24094885301aa 0xc1c294402b814a 0x43a052c887035a 0xed41d4802f14de) (w 0x37c06e84eb071a 0x2d6403f80d10152 0x227a017c7110842 0x1bac27888830736)) (q (w 0xb3c2a182bb154a 0x1fc097802e80ff 0xb5416780a50dde 0x8ac38c88ff059a) (w 0xc04211842904aa 0x1fe24a800902a6 0xbc479854309bd 0x48c24a82cd063e)))) (q (q (q (w 0xbe09586ef0882 0x2c5c28f84f916d9 0x21144e986bb080e 0xbc13c86130c32) (w 0x1c641f6807f0882 0x10a439582550456 0x240a983010846 0xbe015870d08d6)) (q (w 0x1a5458e830515dd 0x184c30c8845153e 0x5ec26286cb04ee 0x233c126806b06a6) (w 0x8ac1f6844d09e6 0xc04211842904aa 0x1c64017872502a6 0x1c8c004802b0e56))) (q (q (w 0x216c4ea402b8056 0x199c32e89db0b7e 0x100417683390306 0x292a017c15307da) (w 0xda203fc065024a 0x16bc32d867d079a 0x29606a80d70f5a 0xd4c52286650805)) (q (w 0x2942df8b8c8153 0x804203825b0ce6 0xf3415385e90706 0x3543d6802f0cfa) (w 0x1f442b6826d01ae 0x203411580a91012 0x23ca052c3ed0012 0xf341ee84c51016))))) (q (q (q (q (w 0x196c33e886d00d6 0x1134279802f0b5e 0x29406b80d50f5a 0xfb403f80a904da) (w 0x8ac40487d10ada 0xbe40681530012 0x1c82052c5af15e1 0x2c0158805005e)) (q (w 0x2a54337401f803e 0xebc494840909f2 0x1c641f68005170a 0x2c5a002c423018a) (w 0x2c5a015c5f50cd6 0x1bb437385fd1232 0x164427d8528805f 0xb541678535005e))) (q (q (w 0xac41e86cf08be 0xff42148423000a 0x54c12a822b07da 0x181a002c0c50e32) (w 0x5ec26285f104b6 0x93403585af170a 0x80c02184f306ca 0x31c1f68255000a)) (q (w 0x54c0628719017e 0x245e887210456 0x2c00f8bd3018a 0x18b2002c00b01f2) (w 0x191c195833f0fc2 0xfb42bc80d701aa 0x13845ef8516803f 0x182c405402f8b1a)))) (q (q (q (w 0xaec2c88595167e 0x1564094825f1466 0x3e61f6817e8087 0x13c42798ab70e49) (w 0x43e515894681f7 0x179c31a822b0652 0x165c484880682ff 0xd7c0bf831f1182)) (q (w 0x1974422885b080e 0x20243e883ed0cce 0x35c02f84768307 0x104c2d6866a8357) (w 0x35432f83210812 0x113c40341e584ba 0xe8c0108c0104ca 0x10042018b7d069e))) (q (q (w 0xc1c0de861b11be 0x19ac3728325080e 0x1f4440486450c5a 0x8ac229856d07da) (w 0xd9433441ef8012 0x202c549420182fa 0xfb45c285af0812 0x31438c80bf018e)) (q (w 0x101c325819a8407 0x11e02480470082 0x16fc37588a704e5 0x10240a6867312a2) (w 0x3141f68b850406 0x18d4483810684db 0x101c0a58673138e 0x113c0698049008e))))))) (q (q (q (q (q (q (w 0x2fdc08342a7956e 0x52c23389c706b6 0x1644091853904e6 0x18d42df86eb0656) (w 0xa9c204867312a2 0x804392844f156e 0x3ec386826d007e 0x3141f687270e22)) (q (w 0xfe004822b093e 0x1db434685391475 0x16bc51585df0bce 0xbc0f98a3515e2) (w 0x1dec16682d50086 0x14b421484211046 0x10e229812904be 0x18b42ef810f064d))) (q (q (w 0x10c00f8645043e 0x3d45aa874701aa 0xfb439581290356 0x208c24f80f908a6) (w 0x54452540438012 0x199c2018b7d08ae 0xb5412f8a3302fe 0x214c00f842901aa)) (q (w 0xfb4094852d0356 0x1c9207ac22b01f2 0x147458e84bf1556 0x366220834f01b2) (w 0x1aec2008403106a 0x1b9c374887b1232 0xfb444f85970dca 0x43e07d872708a6)))) (q (q (q (w 0x5fe3438ba915f1 0x2d5454086a71252 0xc7c2e68609139e 0x3e42b683ed060e) (w 0x7ce00482cf05aa 0x1b9c48c8141080d 0x3ec1f68597021e 0x100c06c832a821f)) (q (w 0x1aec46f862d106a 0x186430d88c5108a 0x3ec1f681bd0c26 0x8ac087830703ea) (w 0x3e422980f50e4e 0x16fc375874481b3 0xa9c204867312a2 0x7cc06c82010e4a))) (q (q (w 0x1c4407d870d021e 0x8ac24f83ed0e4e 0x24229804301ea 0x3cc22b84028087) (w 0x214c1f685dd0cba 0x23ac16a88d881b3 0x7ca07ac85b153e 0x3e416a831d0a52)) (q (w 0x43e0048307060a 0x1a0c0a0c60913c9 0x43c00f8645044e 0x36407a8305060e) (w 0x214c21480d701aa 0xfb4094852d16aa 0x1e5c38980f90012 0x7e22980430f26))))) (q (q (q (q (w 0x2df41a7802104c9 0x241f681830806 0x1e340d587d108a6 0x15b41f681e48087) (w 0x40c15140d98012 0x2fd418b84bf09e6 0x84017858d100e 0x152c225844f0842)) (q (w 0x10c2008b7d0a86 0xfb416682d50306 0x1e340d5822b0ece 0x202406c80090e7a) (w 0x3640f784530fa2 0x20243e887210356 0x7c406849f0f1a 0xc1c18f8140803f))) (q (q (w 0x1a0437585971622 0x11c204884512a2 0x9c416a82cf0406 0xfb401f872701f6) (w 0x2411580c50e32 0x7c0628bd10e26 0x2c002801f1796 0x111c3d688f0800b)) (q (w 0x220c0768a2b088a 0x7e31786330b46 0xeba01fc05f01e1 0x10843d681cd09f2) (w 0x214c1f68a810152 0x4a400f832b059a 0x41a021c0090456 0x10842c784e1025e)))) (q (q (q (w 0x1d441f68ab71502 0x2a0421081cc808f 0x10c3d380470f0e 0x1bd4069832b059a) (w 0x1a44429801f0e66 0x1e743d583ed0252 0x1c5400487af0456 0x16bc5ba880a8087)) (q (w 0x35c07283290656 0x30c08086330bf6 0x15b40948bed017a 0x11e38a80090456) (w 0x1ebc3ce87ab0086 0x143c0800b0f4a 0x4bc0ea833a8087 0x1d442b6842105c2))) (q (q (w 0x125454082cd0f56 0x2472054c7a507da 0x292c35a8063108a 0xb840ef81dd0a32) (w 0x1ea454084290846 0xc1418380a90f0e 0x34c194832b0606 0x214c00f87330dea)) (q (w 0xfb409486910356 0x8ac3ce87ab0ada 0x1c543d287af0012 0x1ebc3ce87ab008e) (w 0x143c080430f4a 0x96c2ec40058016 0x7e0c681188017 0x10e51988a912f9)))))) (q (q (q (q (q (w 0x2e22023c21d15e1 0x4ac44c40a989ea 0x3d61388b8281b3 0x3e605a841d07f1) (w 0x216c46288eb04e9 0x3ee192862b0c5a 0x99c4a280f90595 0x40603b8bd481f3)) (q (w 0x27a081c149022d 0xd0c1f7409f8926 0x43e0ed8a20820f 0x17a208bc7190b85) (w 0xd045c041198682 0x6f60a385b88307 0x2e120edc2ab1781 0xa0413141dd818a))) (q (q (w 0x7be19f892e83cb 0x3220f9c34116d9 0x126429740c98666 0x80625784c883eb) (w 0x2a2101c34104dd 0x2f344ee40a98962 0x98e1f98b5484bf 0x3f2132c5471499)) (q (w 0xcfc5cd40fd9466 0xa601480f484db 0x60a07ac10714d5 0x4bc33c4107808a) (w 0xbe49b802e8307 0x2ac2136c97d04d9 0x1294582426f80ae 0xa061818b7684e3)))) (q (q (q (w 0x225c22383bb0231 0x179c48c88831456 0xa9e37686e70dd6 0x2adc2108a8514d1) (w 0x165c13284f11502 0xc0c17e8993054e 0x214c06980d51062 0xaa41f681290356)) (q (w 0x17e2165c00908d6 0x63c387829f01be 0xbf446a8a6917ca 0xbb613082a90636) (w 0x159c4a280ad0725 0xa5c49181d30c3a 0x142c5588603028a 0x2adc59889bd0ce2))) (q (q (w 0xb2c176848b089e 0xaa458482610012 0xb2e24a847c852f 0x2fd414f818f11a1) (w 0x1cf417e861d0506 0x1414b82a904c2 0xf4c04b8704852f 0x225c59e84470406)) (q (w 0x179c48c88831456 0x1bb437386eb054e 0x5541fc854f04ca 0x29a44c381e103d6) (w 0x23a4028804f08a2 0x264c09489c50606 0x644004801505fa 0xaa41058261053e))))) (q (q (q (q (w 0x1d0446d8746802b 0x54559816b17be 0xc0c17e874b1326 0x35414f89c5028a) (w 0x4a40d5885301a6 0x5600482610552 0x15c0e6855106fd 0x2f94210834f00da)) (q (w 0x100420186ef07a6 0x6b457a82fd11aa 0x8ac279865d0d6a 0xfb4138872b0bb6) (w 0x1c9400482610552 0x71c0ce4015802a 0x264c14f814b02f2 0x9844b082fd17ea))) (q (q (w 0x1cf4402822b09e6 0x201c1548271101a 0x2712028c009002a 0x258417c8bf517be) (w 0x14439e87670552 0x560028297002a 0x2d343c8818f155d 0x2f7c4c9816b0f1e)) (q (w 0x271417e81790606 0x214c069825f053e 0xaa4130878d0252 0x17043cb874d0636) (w 0x5438980090e62 0x159c08f4015800a 0x14649b858b0b1e 0x15e1f085070a61)))) (q (q (q (w 0x1c142018077106d 0xf4c1ed835f10f6 0x208c56c81d10dca 0xfb425a881b1466) (w 0x2d040698b07001a 0x24255812910a6 0x159c0d381d28013 0x32017c02f0a86)) (q (w 0x202004c0091012 0xabc004411f8f56 0x36393800c8013 0xcf2004c0150012) (w 0x11d200ac589027e 0x13cc08c413f8406 0x77c28c415589f2 0x2e415488d4834f))) (q (q (w 0xb82002c0050012 0xc9c10a821f174a 0x227a0d5c12916ee 0x209442841c789f6) (w 0x47e08f8004839b 0x2408f80c50019 0xd945d0400d800a 0x6cc13388d6823f)) (q (w 0xacc46a41df8536 0x1400680090172 0x89c10e8608800b 0x3617e81e48013) (w 0x4620f2c54b0539 0xc0c2cb42658772 0x12142a584f10546 0x10241af80d30906)))))))) (q (q (w 0x9c6422885b080e 0x2c6214bc20f1805 0xa9e09988c70872 0x162426e80830e71) (w 0x2b72159c5990107 0x1e843c4868d02a6 0xbb621084450fd6 0x1f9459e8a1f088d)) (w 0x216c2f288831476 0x54c13b86130c36 0x1e843f587ef0f12 0x603))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(4,15089945617330784911409),(5,2150158270771006118239079124811820),(6,9334881263145949929620),(9,119860593524869),(10,42540427933789595410040237834620043424),(12,119860593524871),(14,119860593524883),(15,1040429382202810518),(20,402911936794586907784554544737503779397650),(21,15348082927576656674823),(23,626467786025539740936940306591),(25,1135000021944164437),(28,4169459615997507534880),(30,15385147558008749203476),(31,10330361346455935041543),(33,7584178224),(35,122105677222655503727239217),(40,9445872508950931685538),(41,57430765635247113562521640),(43,9445818460806728515759),(44,891803996355960967),(51,653661659592031801468912713732),(53,34156213174254881670037540),(60,10330415389651463372805),(63,19646815640836177815306257),(64,761166616981053492),(65,42540427933789897752103540092050784340),(68,594283459037677016870997336200),(69,945823066051963421149261996076),(70,3579060207452397240342),(71,1711436585126035516),(72,255046177085610725577148669990),(77,4706088543336633349641333143380104),(79,132506655146191),(80,115460865192697855879159860),(81,12544200348019135275027),(82,2150098845719558045365482201071620),(84,279808000370424893023302664236),(91,7748447747163028619411),(100,9482495745932913852578),(104,23112782560154343263768331466571006483235781918865),(108,3579028674007997480977),(122,462804790350093481308189430282135533568004),(124,1126024164408787131),(125,2398355985748044677140),(126,115456917283210309908570156),(127,999901932284960910),(128,1040445326530781329),(129,1139536611148849264),(130,59156893428488453847937601113900220436),(131,3689691127350883926025),(135,37480832969660160073408558),(138,8523224517305122963606),(139,885524789128048197636),(140,3763487110841554223108),(141,1139543209761308724),(142,19647332235247982129479712),(143,31133049908314295937155076),(144,4612194980714644938793),(153,633901773564580931693564100770),(156,2515281262251981731508037960171586),(157,945892588104166460805685567520),(158,1126004373065261215),(159,59485103001838242485684987619474292740),(160,58488323989294119146862892459881758752),(167,77380144848955216493969576),(170,4169464099250867585028),(173,76473819441645366543745186),(184,810742502202318980),(185,1026915284316102788),(186,14020088513050473963612),(187,1026919682631049348),(191,60487033805847047212695403383126097964),(192,77378373745326615426252959),(193,779215654939140231),(197,1040432680335081607),(200,1035923583082487942),(202,8539926918379562255679575762018345),(208,8412530502476195242009),(210,37783101291044111387181097),(211,13577312605485356417069),(212,188573828309030),(213,63477127476844071321647664460693053465),(214,508967237542486033),(222,12349366430),(223,1806001728584532012),(227,4169256928722219819040),(230,115465624150921100168511526),(231,76171587928187214358814888),(232,4501514517373711433798),(233,102266259734690),(237,1153027618821652640),(238,382835106928304134),(239,574461608994011161171470721160),(242,124807321944214),(247,32040223973969267557703684),(249,32040297760945562395926534),(250,1040455771085996201),(252,886461785994385625646570528800),(254,1657386790648406055),(256,309519165997544756919495245870),(257,262474421489161483201370275844),(259,4868293345967529398097962876371080),(260,1044962122512343215),(261,101167217893526),(272,1085497268072390820),(273,14610330271413866733609),(274,152464114477142015958780054190553332850734),(281,869298643810984098),(287,2535563671855448907461402672087084),(290,869296994543485073),(291,9445818439364506828960),(294,33249260523574189116170278),(296,37782695435645196773670965),(297,11363649245956354228265),(298,7181475876),(303,864792295672823956),(305,3579078225700204052500),(306,7637411452711616954372),(310,1010270297401675909507230244912),(311,1040457420353454215),(312,15238055567002373382226),(319,1085468676608802961),(320,11806776448033617215513),(324,1044961022799421573),(329,124258908332187),(330,8892375605650314879142),(331,8855513642700488827049),(339,5192923329041046992425980532113492),(345,5132068672589819181714163079757908),(347,1612356294147891270),(348,127008962322565),(349,1720513061935964257),(351,9298023808193998979227),(355,14020088513050473570349),(356,11806208974137992675345),(357,17181761717),(360,14094357434436408000609),(366,32038895677780574549164076),(367,228704928890960),(368,37480611392548597437677612),(369,869298644079460514),(370,9445602261633315627153),(371,12581165902558564524052),(374,4624936613537805420303904676249620),(377,227056735281190),(380,125906430894253),(384,20828405627723257910161677675839833488477644857364),(389,106115691282594),(390,633901772789642016570379354272),(393,1153022666522525792),(396,14094969864054763257903),(401,8523224518954121945238),(406,3579082728200118861844),(410,277331515939669825596911108140),(411,131957436063918),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(426,1459212463857246212),(427,1459221259950268420),(430,125358017388676),(435,1468220762757849127),(437,72845455265533977341075592),(440,226505905635360),(448,4058576464279895277585),(451,106398090135930783023095840),(452,15053020595190753755202),(454,923326993851793540),(456,2150158270771006118244577354039340),(457,932334193106534532),(459,13245325257006199382081),(460,986377388634980484),(469,923346238124064922),(471,123314344747336099095494722),(473,16020111946448387969286152),(475,106115557081250),(481,106115221446815),(482,77380144848956866029813934),(484,1085495068914893005),(499,8892253978219376681096),(501,3579082717203525926944),(508,14631461010),(514,12544240884268098854917),(522,1071984270166614182),(524,23019339886),(525,9445818439364708155552),(527,3579082717203660242976),(537,10330613552982870114321),(538,1265544484197007380),(548,12987016787981905371153),(560,13134644792563807584292),(573,549501284194312233),(574,17181769909),(583,1139538264443338957),(590,19647332235236435579535368),(593,17181745321),(595,4612194978517433884692),(598,37783101291024319976538160),(603,1387177408666705956),(604,210014909030479),(605,1044936280432255139),(606,25994340330651076257693700),(615,13429734148748914294828),(617,13429788191944442740780),(627,1044961022799618212),(630,1135039063399170220),(631,12415844416),(635,13577312601638340788271),(640,15053047628335000698926),(645,131957436039342),(646,197370525392999),(653,10367579136663048814640),(659,30528513261094473547677716),(672,1927607717301207090),(687,1711436585125765173),(693,138555311210682),(700,19647258394216945212899348),(701,14020088505352482988085),(720,12953493525),(721,3449113),(722,1769950938648330244),(725,14056905428455328612372),(727,1823994134176776196),(728,3318039),(729,1842008532686258180),(730,89464606292576719482421256),(733,1612349146651058246),(734,1612345298024800335),(735,3547445),(739,3318025),(740,3350793),(742,1751958533056086060),(743,1769972931565568044),(744,138551418429564),(746,210014909112423),(747,3173137230899041058820),(748,262470492037476332793191841836),(749,15237839329344845701202),(752,6494006103054195196039),(754,3514649),(755,3547417),(758,990879888884990013),(763,138554573168781),(764,105565935476894),(766,3547433),(767,32038858743756181790359570),(768,14352044320389790793794),(769,127008962560166),(770,14794766178158820032578),(771,1819512527466643500),(772,1842030525603495980),(773,14942340130748496445506),(775,1878068121400131634),(778,10604437637),(779,846777897163571333),(782,12617949317),(783,126035128889805808591347748),(785,210014103412795),(788,96716463884617087231197205),(792,20771479608898340437291402634765606944),(794,3547457),(795,3219805),(797,3252549),(798,3318085),(799,3099395315889445421062),(800,3252551),(801,3318087),(802,69288037731723697135210547218877661190),(804,8855477612800938156182),(807,80273342496875),(812,1026900988382969956),(815,414379000178327572),(816,12953329750),(822,477902286077402023408285507729),(824,131957435981998),(826,307041169708493863709275947074),(827,80273342496852),(829,864771401797632064),(831,1134987379439861884),(834,33551491928950896100589612),(836,1071984270167023791),(837,1080944183911415920),(840,4169401032363879858193),(841,3449189),(842,3481957),(845,15637282900),(847,3449191),(855,2271904730338006202848682145497134),(856,80273342496854),(857,34155954870289456265691158),(860,12618469267208731410519),(861,3481969),(865,1860053722890649650),(866,80273342496792),(867,80273342496864),(868,810728206269186100),(870,1040435979876663446),(872,51177427936563469212387987540404125700),(875,51177427936563469212387987541813526534),(880,3137877),(881,1612350795918647366),(888,4612122914324513988628),(889,1044962122311188649),(892,1585329197751476241),(899,210014304886863),(903,12752167047),(933,2398355975300804935697),(937,8412580088257088569494),(939,9335137994716076212392),(941,309514329408786528776199782420),(942,13134545706772720951337),(946,11363649242107861958661),(952,10920936384940078211079),(955,17181769897),(956,77380587593332631719485585),(958,1535760461839237140),(970,1010265462141191375150966652960),(975,1914089222039158820),(982,15089828501747556081668),(986,127004935733398),(993,119988322751631005075972102),(997,14094352929730289475646),(999,77378373745326614956474513),(1003,27808430103891370167140360),(1004,517249969098023311461261407400700556984364),(1006,108211847827261846859669536),(1008,15384967400829514850324),(1010,10330613552982870097937),(1016,96718677692073663508422681),(1029,1819512527936544812),(1034,11806425167262682431505),(1046,1540287703248683087),(1047,2892057),(1048,104465954152598),(1049,25636610110),(1050,188022327517206),(1052,25636266046),(1054,3416421),(1055,34156213174253781957345348),(1056,3210048738393241862152),(1057,11363577188362718978073),(1058,3383639),(1059,3416445),(1060,4612235510914415558688),(1061,563009333559468064),(1062,4612235513113774497824),(1063,9445602261634255175840),(1065,3210116292387652419604),(1066,154487222845462),(1067,188022327238678),(1068,12544348973408069525524),(1069,3383679),(1070,3137917),(1072,141295566454848),(1073,633898145016036472503902929055),(1076,3121473),(1077,18611443550928946813736404135912677439),(1079,549499634189041696),(1081,21542944830),(1082,869296994543542434),(1083,226505905537056),(1085,3416405),(1088,3579082729299630407712),(1089,3514721),(1090,1657386792527913008),(1092,1391648023146627120),(1093,1878030185027371028),(1094,25636610158),(1095,3449173),(1097,1720563081526566934),(1099,188022327517254),(1101,227054990180414),(1102,3137857),(1103,495431697299800096),(1109,9445872508951536042172),(1110,103366442524819),(1111,101167016362047),(1113,97867675459607),(1114,4612100396326377136148),(1115,2150190453584585897409895756611588),(1117,1265559329550417942),(1119,235851754373152),(1121,105015844151461),(1122,3416373),(1123,1153060609002676412),(1125,25692699239112873404039188),(1127,30528992889958886600376340),(1128,815233455163998304),(1129,1071984270166769833),(1130,139100570427540),(1134,1391648023012311072),(1135,3514709),(1136,1134960438653132824),(1137,1044936279962443912),(1139,3383655),(1141,25636094003),(1142,71335183677961894102401192),(1143,1531270607113969684),(1146,1612345298024652847),(1147,1040432680804884615),(1148,1445689568803454996),(1150,227054990114838),(1151,279804976653788186213557207060),(1152,119989023840511190087385094),(1153,101167015649303),(1154,208915598639164),(1157,563017030878871612),(1158,12415565848),(1159,1531274456545517588),(1160,2531625),(1162,1017933926403367090),(1163,1387154318989631508),(1164,3449175),(1165,210562315862086),(1167,1441220604597854240),(1168,76171182117838041390874820),(1170,1040435979876712623),(1171,3449129),(1172,123314603042287727034376258),(1173,210564866080828),(1176,101167217803412),(1179,139100905914530),(1180,9445872513900143747260),(1181,10330568516986596392967),(1182,1540278906014343187),(1183,549492487027671072),(1184,815233455163998292),(1185,131956831281236),(1188,210562987032656),(1189,3121495),(1191,188572754477088),(1192,3514711),(1193,4612122915425703477313),(1195,9445602261634255175839),(1196,10920927384338698674214),(1197,1711436585461653596),(1198,37783433354935644281241632),(1199,774712055513211030),(1201,10921269684298993442854),(1203,6491004971315210977273829407555616),(1204,3121493),(1205,12617964798070036307989),(1208,1787965337157812228),(1209,1134994527406293116),(1210,11806425149670160670752),(1212,17181769921),(1213,9445818460800285515857),(1215,414379000178720788),(1216,67101803230257777208451222),(1217,8296352310013454361379438493581316),(1218,4612100396326712680473),(1220,8892402627796626964589),(1221,1040432680938946695),(1222,14020088513049064480837),(1223,17181843625),(1224,1531305793096949828),(1225,103366442524836),(1226,7342632901535245418628),(1228,1950085029682266120),(1229,8117414171977224282252),(1230,1711498158918287452),(1231,1031425481885761669),(1232,12148048020),(1233,30528992813381748808515604),(1234,1783483730447679532),(1235,37783433354950489835978772),(1236,8449437547608159715461),(1237,14610298737421724516418),(1238,103915996954786),(1239,15385147560759206117436),(1243,89464680070542517336350758),(1246,131403989008559),(1247,828761849185280148),(1248,11363577184513824161817),(1249,12617949348),(1250,12752167062),(1251,9335097462319832473764),(1253,1265558230038773780),(1257,3481897),(1259,1612349146651205670),(1260,1044962122311188615),(1263,1026940575633997924),(1267,563003285909782560),(1268,869295895098941590),(1269,1612420065151172646),(1270,1585320401255964704),(1272,106115490029732),(1275,14020088513050138124341),(1277,25389877416323669033009156),(1278,1026918033095172228),(1279,88521356869648),(1281,7674638256168252801157),(1282,936845490254913669),(1285,106115624247446),(1286,12987016787981436035104),(1287,1711436585461653564),(1288,14020660528477266149436),(1289,1711436584052072507),(1291,6896281739058667973788143892611076),(1295,277330608654923736974124138512),(1297,869298094323679380),(1298,106115490029716),(1299,114859759342597481028755488),(1301,10330559509787811454981),(1302,1950127362490720288),(1303,107606942186589563183054925),(1305,3129451),(1306,7748142939086975578280643652861996),(1307,14094852772111974023247),(1308,8892375587506359509128),(1309,14094897806459651350560),(1310,14905446628855839596585),(1311,108312969494662),(1313,1540278906819649555),(1315,1391629878721429524),(1317,14508622630536774728974344),(1319,12953493652),(1321,68916446482411163823112337),(1322,1085495069049110703),(1323,119860593524822),(1324,208919893876828),(1325,549474892828344352),(1326,14631461015),(1327,15975263196342934249477),(1328,9335115471767049961634),(1332,1026924081281597608),(1334,563003285909766176),(1336,1585335794821406752),(1337,4612122914324648034324),(1338,154487893917728),(1339,3579028655863706583048),(1340,227057540669543),(1343,1715907196182986784),(1344,3579082728200118468628),(1345,7121298999747529801873),(1347,4612194981816639914016),(1348,72845455265533977341075596),(1349,1040432680939151519),(1350,14020088513049668362285),(1351,563012083076882480),(1352,9445872513900143747292),(1355,3579082729299630096406),(1356,7047093135904143048724),(1357,10920688686960572833809),(1358,68915560935102388437680260),(1360,169882936025191),(1361,140753663484088),(1362,1071984270166999137),(1364,140753663467704),(1365,129757876101316),(1366,52896666541324006669254792),(1368,127008962560135),(1369,139104396026040),(1370,17614238568164834107961725334996574212),(1371,130857387728993),(1372,140752992379064),(1373,126041880375618785197236244),(1374,77378373745327715944513681),(1376,106115691249704),(1378,831929559901757939104627564577),(1379,1603340847884836900),(1380,4612122917624860639254),(1381,4612194980714980483113),(1383,10330361346455935025169),(1387,70126147096801536703266948),(1388,4501514517374382506016),(1389,36875853429412795251048468),(1391,1080994217999245484),(1392,9335137996365948010660),(1393,103366241099924),(1394,71335183677961894706487477),(1395,22951944259),(1396,235851083300934),(1398,1585329197751148561),(1400,14905446628856040955950),(1401,1878034033519509524),(1403,37782916774054983438344217),(1405,495449290693918752),(1407,1062977070777794597),(1408,15089914069593136472110),(1409,8560329682881567031432),(1410,139104396050616),(1411,1080990916511342742),(1412,139104396042424),(1413,32040297639337375192899590),(1414,98967322140813),(1416,25636487259),(1418,8523224517305122979973),(1420,119860593524820),(1423,887308094182588581),(1424,2150190453584401461496005454520324),(1426,127008962560169),(1427,563010433071095840),(1428,86867928686625),(1429,141295566585940),(1431,1468229559052197894),(1434,131957435982001),(1435,210015110439015),(1438,193520556679200),(1440,16980517033),(1441,262463237744553761983627837444),(1442,8781695141205238923414),(1443,130857387729065),(1444,1026913079789002789),(1446,508963389520199718),(1447,19948751844240868136501252),(1449,32038674249289998237229062),(1451,119860593524832),(1453,11363649242107862130708),(1455,8560118009301034123397),(1458,4612122914324849532953),(1461,3689691126247949647876),(1463,247614304797868534487954014212),(1464,1720443784716410942),(1467,11806353092076257017881),(1471,1711436585126027349),(1475,114855036976131106944147509),(1478,11363649248705133256724),(1483,828761848111349908),(1486,11363487112520941248532),(1490,25636085819),(1493,119688268305299409180672066),(1495,9335183037310225391812),(1498,855785095612850311),(1507,114859316620739711664037924),(1509,98962489647125),(1510,101167217795220),(1511,1603338098971279396),(1515,10330320810210796642311),(1517,626464157218677832465725423761),(1518,125906699329705),(1519,105014904504479),(1522,99515802632216),(1526,129661205300309603727384597),(1529,1040435979876712617),(1530,87421308928096),(1532,1589832798251384880),(1533,1720442135448633391),(1534,828758550046302358),(1541,828755251108692070),(1543,10939957300),(1544,122406949266701350246432772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152c54b80d30565 0x4cc04f84210a86 0x3b2153c005054e 0x18ac2ee83271166) (w 0x29540c6854b04e2 0x4a415382cd126e 0x4400b8676854f 0xa9c38e42b38036)) (q (w 0xa9e00284930566 0x14dc1a183f30601 0x1c7409482a70a7e 0x143f480050a1e) (w 0x28ec43542a78b32 0x2cf451988390b22 0xd0c29b868d0dda 0xc760a983b28603))) (q (q (w 0x54c462883d0209 0x2c6412e8264820b 0x10e421d82ed1102 0x99600287a10842) (w 0x159c552801f0111 0x22606885430a8e 0x34c068c85501d9 0x22623582650112)) (q (w 0x16cc30d8929117d 0x14fc1f983f504ee 0x18c37d87390112 0x1fc166805b00be) (w 0x54c11588ff1496 0x1fbc3d087890fe6 0x4a400287eb0f92 0x23e45bb4089854e)))) (q (q (q (w 0x354523827684cb 0x28ec07e42a784ba 0x2bc446e8b9c81fb 0x9942d783071016) (w 0x18c02f8129054e 0x202c0e3860684cb 0xfd406a80d0838f 0x71c16780fa81a3)) (q (w 0x9940a685af1016 0x344115805f00c6 0xb540e340fb8252 0x5743684265859e) (w 0x101a0aecb8d04f2 0x190c3058b2f081e 0x996023826485db 0xbb420780d70811))) (q (q (w 0x231455d42ed8c16 0x18ac0aa889a863f 0xc860948b77113e 0x22600282b30111) (w 0x224159c0050fd1 0x1438e4089892a 0x53a044c0890667 0xce6227859909aa)) (q (w 0x1a345ce8b110281 0x17742f388c510b6 0x3cc18283070bbe 0x1fcc11580fb113e) (w 0x1419c87c90fde 0x1fa455b84f10252 0x143c48089000a 0x1438e80050f42))))) (q (q (q (q (w 0x1edc2cd89788113 0x5065fc844681f7 0x1660c7836d00b1 0x22424a800501f5) (w 0x51c0a2829e8113 0x4ee09d8446828f 0xca219dc3bf0231 0xca219ec80b147a)) (q (w 0x11e4058327008e 0x2bc20a3c1470645 0x111c13a84fb05da 0x224c3838445167a) (w 0x216c138868d10ae 0x17742f388c5108a 0x2c1c06980ed0bbe 0x2d0415781290fe6))) (q (q (w 0x1fbc3f487b7092e 0x624002846b0f92 0xc8e24b877685db 0x11ac1578c0b0229) (w 0x106420341158312 0xd0e10281d2867f 0x143d082ed0111 0x216c278889285db)) (q (w 0xd7c3408485108a 0xc8a1a2c08d088e 0x22417683698b36 0xbb6113880a8113) (w 0x13c424284150d71 0x14dc41c85910606 0x9c642d884504e2 0xdbe1a683490de5)))) (q (q (q (w 0xa3c5ef81611605 0xa3e06f80dd06de 0xcaa14bc297168d 0x6f2176c32705da) (w 0x6dc57841bd8786 0x16bc023c04705da 0xdee12d827485db 0x22600280890e39)) (q (w 0xb5413c81d70655 0xdf6025840c83af 0xbb21cdc18d00a1 0x2ec06080e900be) (w 0x11c60880f081d3 0x30431585dd01d2 0x5141cd439d8176 0x35c07182ec8737))) (q (q (w 0xa82176c0bb0182 0x17c19d405580aa 0xcee078840d1126 0xa0201fc0d7007d) (w 0x1bec0d981df0426 0x1a0407886f900b6 0x34c094862b0bba 0x45459587e904e2)) (q (w 0x1d7c3bb82af0312 0x125c002856d0f6e 0x18a40d1428186d2 0x17944e9863306d3) (w 0x3a411580f10bc6 0x17942f386330602 0x2ec06081290676 0x10341a0885b1466)))))) (q (q (q (q (q (w 0x3a6422840907e6 0x202c493814d0335 0xbb42d783210c5e 0x5e407480d701ca) (w 0x4a41ce849504e2 0x304235822b0566 0x1e243f787c90176 0x3ea074c0050fe6)) (q (w 0x24dc04140fb892a 0xaec0c6828b0522 0x2c24002885b04e2 0x259a041c4910b32) (w 0x1440998505059a 0x111c22283d30842 0x4a4041862b0d02 0x3a42cc84910566))) (q (q (w 0x224002875f01f6 0x143d040838502 0xc1451e40838106 0x292044c32b064e) (w 0x17f41b440a583f6 0x4bc5ed40e98c6a 0x4ce12e85ae81f7 0x2520cdc0830665)) (q (w 0x18242804085810a 0x7ee18586cc812b 0xa060d1891104f1 0x9d2145c88904a5) (w 0x1774462884510ae 0x101a159c0ed0bbe 0x14fc20342ed8a76 0xc8621a80f28603)))) (q (q (q (w 0x22ac3ab854315c9 0x126c26a8a911566 0xc1c10a83288667 0x175429b85da842b) (w 0xda60c7829a8677 0x1eb21cec2670cd9 0x18c03c43b380c6 0x216c422813a876b)) (q (w 0x111456284428277 0x28ec1dd891a8783 0x1240f943c3888e 0x2c421e6c4070812) (w 0x2ec2d943e189e6 0x216c19d43ef8182 0x104603c85ae8677 0x1032209c0bb01a1))) (q (q (w 0x290a20bc0d706ca 0x8b454d43f587ea 0x17c1b288408833 0x2e1c3d5441d81ae) (w 0x114644e8592886b 0x100222ac2ad13d1 0x12840174457922e 0x116e1578bfd005f)) (q (w 0x212a22fc0c501d9 0x115439c446f8982 0x11de3e587a888eb 0x9ca176c2ed0b79) (w 0x1e8a0cec19d1642 0x23b223cc7a1000a 0x243a242c46503d2 0x21ec0828b5b0842))))) (q (q (q (q (w 0x2c62082c5df118a 0x3b2243ca57000a 0x272011c0f10046 0x285a078c3e90492) (w 0x101407680f30082 0x1b940ca86e68493 0x113459b84f3151e 0x87450f41958982)) (q (w 0x1aac269421b8436 0x167412344058c12 0x12262458466848f 0x634366820f1689) (w 0x29c07044938382 0x1266405889e81c3 0x26b430b88ad0ced 0xaa4387829b031a))) (q (q (w 0x2c0a259c75f04c2 0x88225ac2af092e 0x2fc480422189aa 0x13461f884008993) (w 0x13b40a4814309cd 0x5240a181c308ca 0x11cc1b384708293 0x52624f814886cf)) (q (w 0x6c425d807704ad 0x11ce29a879e88e3 0x6c00880050ced 0x70c23844bb802e) (w 0x70e0e481450286 0x726094822b1495 0x1d42238c2ad0379 0x50c16682d71386)))) (q (q (q (w 0x12ac15781c289a7 0x1d6426986310e9a 0x19643bf867b0eea 0x4400d850f0292) (w 0x11c433d8129002e 0x52600b80110036 0x1c440a484bb0ec5 0x49419541498ece)) (q (w 0x49456741c3845e 0x17dc2f6857488e3 0x30c2d744bb897e 0x83428540c3817a) (w 0x1f0a106c48308fe 0x97412d822300be 0x54c5ad8959033e 0x26ac32083668447))) (q (q (w 0x134e03e810886cf 0x198a26dc49f1241 0x11ce20089a708e6 0xd3428784db13bd) (w 0xe341cc8487068e 0x2bda26ec1490726 0x13045ab86c50856 0x19dc52b83ed09ba)) (q (w 0xe341cc84870cfe 0x19da26ec1490726 0xe6452b864f0102 0x13740a4838d0726) (w 0x9840e7854e89bf 0xd3428784db0552 0xe341cc834b068e 0x137c26e86c90292))))))) (q (q (q (q (q (q (w 0x121c33f41cf8ada 0xe341c98399039e 0x14dc20541cf8292 0x5c4018837e8697) (w 0x248423181eb0752 0x113447a81f8871b 0x216036808483f3 0x23e047886912e9)) (q (w 0x2f1a164c12b0591 0xa9a1ccc8c5108e 0x167a153c0bb02a6 0x7ac1e2400d801a) (w 0x2aa21e2c1c103c2 0xeda243c2ad0b3a 0xb5c08e44dd8472 0x1b7c1a58572823b))) (q (q (w 0xd2e30985bf108a 0x6064ab82330301 0x422119c44d1345 0x8c2057c0a7015e) (w 0x16bc30680d717ae 0xc9c0fb86070b9e 0xafc08941098656 0x54c119410b8216)) (q (w 0x8c622784888227 0x74a119c4f9047d 0x1f741b342bf841e 0x11e43d84367941a) (w 0x14c40f682be8913 0x1e9a15fc2bd0a66 0x211c42d81750142 0x12242ad86830d02)))) (q (q (q (w 0x10ac1f68a808143 0x10cc1ed8a7489bf 0x8ec1db4433824e 0x1ccc4ab813110c6) (w 0x8ee156859d0ea2 0x12242ad8b7108ed 0x11dc0ba87a688ef 0x197446f885b0dba)) (q (w 0x1baa0bac4890ab6 0x20cc0ba840117da 0x10ac38a87a307da 0x1ebc24487ab0f42) (w 0xbd433641758476 0x11de14e81fb04ce 0xcc412282bb0279 0x1b245f68a050dd6))) (q (q (w 0x34c06f80dd0cbe 0x5d418187ab08ee 0x154422183d30262 0x28422486f505ca) (w 0x12243d0842b0e2a 0x8ec3d787a30e66 0x1002050c751055a 0x1b94375887b17da)) (q (w 0xfb405087a9166e 0x1e8421587150f46 0x12243d5823b0f5e 0x13743e740a18f4a) (w 0x2043c0413d909e 0x5d641685d88103 0x280a11dc9ed06cd 0xedc08642bb80e2))))) (q (q (q (q (w 0x9141db899a821b 0xb0c1a142398472 0xb0e107850a848b 0xbb2172c85b1119) (w 0x78c1a142ed8776 0xe8c5b541e3857a 0x10c2198c4030802 0x27621a1c4370706)) (q (w 0xfdc48a436786da 0xa3416184808707 0x10c613080f90506 0x9841418291016d) (w 0x1a2410782a2816f 0xf24218420f831a 0xa8c1e582bd003a 0x1514130844f0906))) (q (q (w 0x10c61fb80b3015a 0x98415e828d0505 0x13b404f801c851b 0x27e2338465075a) (w 0x3e441882eb04f6 0x2cc2a281c5089e 0x10c424040f987ee 0x113c05680f9051a)) (q (w 0x19c41e4801c81f3 0x15a424184810796 0x113c13080f90a9e 0x9f404f427b8396) (w 0x9ec05b80a71062 0x159c1608569058a 0x71407c854f0526 0xa1a04fc261089e)))) (q (q (q (w 0x5ac23281ed019a 0x984227818d03a6 0xb0a05bc09f0036 0x74c13e846509b2) (w 0x29c10782a3053e 0xf2c04f801b04c2 0x113c05b84810906 0x11940f6828681f3)) (q (w 0x159400e427b82d6 0xdcc490427d891e 0x9f42b5838f051b 0xa5410780b30a9e) (w 0xf2c07c827b03a6 0x27c05b84830902 0x27e130844f0036 0x1dea05bc44f06cd))) (q (q (w 0x3e60a181490442 0x5140c782890691 0x27c227848108fe 0x83e291847c828b) (w 0xe4c1a3820d08c6 0x27c22780b70692 0x27e2278289028a 0x5243bd820f08c9)) (q (w 0x113c0a2809f0286 0x2de0e7868a813f 0x27a0a1c1490ef5 0xe54285409f891a) (w 0x5ac4f841458ad6 0x1c7a107c30b05c6 0x1e2a110c71d000a 0x15aa13dc789000a)))))) (q (q (q (q (q (w 0x230a13ec6710396 0xe3c21f428984ce 0x7fc44642958716 0x1df420142bd9066) (w 0x8e611c809c8583 0x83a081c1490205 0x12bc2024149861e 0xafe0f182be841f)) (q (w 0x2e5a04ac4b10129 0x238c0ef42c3979a 0x1fe114807e83bf 0x116a09cc39f0271) (w 0x40c01742298206 0x8940dd821a805f 0x1cb406287b08207 0xd24058829a8377))) (q (q (w 0x19240c4829706ce 0x2c60a1844f164a 0x15ec1cc84bf15fd 0xb5c423834f07fa) (w 0x9a415c80b68437 0xc2c1558bf2844b 0xb1625784348557 0x1faa009c013016d)) (q (w 0x1022175c7f9000a 0x21bc37380e31232 0xa6a1a4c4f30baa 0x119a152c2a50616) (w 0x106a1e4c48d06b6 0x4a403343cb855a 0xfde22a874880cf 0x185414782af17e5)))) (q (q (q (w 0x1d2417c8bde851f 0xff63bf80d31062 0x6ec202c2a904bd 0x149c46544318172) (w 0xfde06983f6886b 0x136c007838f07f1 0x3e24f854915ae 0x263a21bc0650e15)) (q (w 0x21d40fa443f8b3a 0x116e157854b04ce 0x18c1a989cb00f1 0x179c346813a80f3) (w 0x1a341c344678bba 0x2d6c3d843878ce6 0x9c1988b4f138a 0x165c29c83030806))) (q (q (w 0x225c4a886eb1476 0xeec1de83d70cba 0xfb43f184470276 0x1e621dec3870b7e) (w 0x27143da87b116b6 0xc0c29c8403020e 0xefc4108afb0b22 0x216c44b882d0776)) (q (w 0x1a0c340887b108a 0x1dfc1c385bf077a 0x1f4078410787da 0x5a60b481b481e3) (w 0x117c01f8a2b16dd 0x18bc43d85a30806 0x29da1c3c3ed0c5a 0xef61e983e9086e))))) (q (q (q (q (w 0x19ac5158203112d 0x119c51543d78bbe 0x2e7419882cf0bb2 0xf5c462887b0c8a) (w 0x10a406b8387042a 0x2a04131885301a2 0x6ec198c3ed0252 0x203c3f188270f62)) (q (w 0x41c07943878e5a 0x35c06980d108ce 0x19ca083c80f10a6 0xe241e687ad14be) (w 0x98c4298429020e 0x1f8c41381291502 0x1cb41ebc80f07da 0x11de54589ac886f))) (q (q (w 0x432246c97308a9 0xe2c1ca8509087a 0x1a444ff8748821b 0x1c2a247c80f018a) (w 0x2114340813515da 0x122413083f7106a 0x20ac3e38799091e 0x1874246448f901e)) (q (w 0x122413082f10e92 0xf9422784da891b 0x88c11c88211032 0x25cc0bc807b0352) (w 0x1f8c41384550536 0xc4441582ad0efe 0x6a633985bf0bfa 0x99c13a82cd0cd9)))) (q (q (q (w 0x16c1a781a904b2 0x16fc43d80ef0806 0x19cc33584210bce 0xfb43bf88350cbe) (w 0x314348870b055a 0xc443cc882b091a 0x208202dc80f0e92 0x9d40a3861305e6)) (q (w 0x5e433682cd05ea 0xfdc150825904ce 0x1d24188805b01a6 0x1a4438582ad0efe) (w 0x20ac246880f018a 0x1cb43e3848f0f32 0x16743bf83ca80b7 0x16e3e3805b0ba2))) (q (q (w 0x1c2c0f4812f0109 0x1d2c1de867f1386 0x3341818bdf135a 0x82c2188753019e) (w 0x34c1fe825f138a 0x4a43cc831b0efe 0x1224154805b0e5a 0x30c51e4085901e)) (q (w 0x6ac01f832b060a 0x18cc37585e7059a 0x2e45f686730506 0x4a40428853106a) (w 0x122415482610e5a 0x1e6440787e3104e 0x41c55a408580b6 0x2a04198842900f2)))))))) (q (q (q (q (q (q (q (w 0x6ec0948853086e 0xfb43f188270e5a 0x16c042826b101e 0x5442d940798f32) (w 0xa41648116810b 0x17f401581a301df 0x2fc34c883d0c6a 0x10d45e780c5018e)) (q (w 0x3ba083c15307da 0x98a077c0c5017e 0x169413685c500ce 0x19c47f41178b66) (w 0xebc30585c915e2 0x186c46f84010846 0x3bc08b825d04ee 0x25640d1882d02f6))) (q (q (w 0x18b42fa866b0d6e 0xd4c1a8815307da 0x932033c22b020e 0x96c59084230152) (w 0x21ec4628b5b0802 0x54c41e8ac7098a 0xa6014819c81df 0x17cc42281dd1069)) (q (w 0x131407780bf0052 0x19c462883d158e 0xd4c1a8815307da 0x242014c22b020e) (w 0x1134014817d06ca 0x206424a88210053 0x8ac40787e3104e 0x1e6402d80791056)))) (q (q (q (w 0x27b4305849880cf 0x4a40a083d907aa 0x146440c872d098a 0xcec34086b5093e) (w 0xaa424a882109e6 0x8ac3f188270912 0x16c40787991056 0x127c033409180f2)) (q (w 0x114c1c340678122 0xc6c2cf847d0f32 0x24603c806700b6 0x209c04880291031) (w 0x20ac115880f0fc6 0x167c23e87b10f32 0x19c03c805b0636 0x1cb40dd83d68053))) (q (q (w 0x1e418d859f08fa 0xa43cc805b00ce 0x29c2014c8270066 0x4a4019c87b0d06) (w 0xfc061833c80b7 0x1eac31a85e7144e 0xfb420081290f3a 0x11e43d080291426)) (q (w 0x1a3453840678f46 0x11e4014812900ce 0x29c2033c7a10f46 0x4a403386dd1106) (w 0x1e843d184790052 0x1e8423c80290066 0x3ca019c7a30252 0xca033c0ed0766))))) (q (q (q (q (w 0x2e9416e40338856 0x2a3451b8a348123 0x211c422885b042a 0x1a3434186810c6a) (w 0x28b437640ef8ab6 0x2a32083ca350bb2 0x45e16c821f14fe 0x67610a889d0579)) (q (w 0x18ac31988830275 0x10ac1f683fe8353 0x1c5401980808357 0x1e9424480a10f36) (w 0xce3d587a30f42 0xa8a040c1611629 0xe842b940a1882a 0x5a20b0c42d0886))) (q (q (w 0x1094357416980ea 0x8e617180328377 0x24f2131c3a31319 0xb7a003c00703e6) (w 0x10044d3887b0a22 0xa5c14d426d8856 0xadc2ea42978312 0xade51b83cc8547)) (q (w 0x1d1a164c2f10065 0x168432f42dd88aa 0x1fcc00280290856 0xb7216fc80d1002) (w 0xb7e16f82dd81a6 0x98415881bd048e 0x200c01487f4848f 0x91e123803285e3)))) (q (q (q (w 0x4f20edc14303b5 0x1f9438482ad0286 0x199c2f381db0f2e 0xa41f6842b0802) (w 0x20043f980c5000a 0x1c220edc80d0e56 0x49c16e8311073a 0x200426f865f0e8e)) (q (w 0x10ac45a82cd0286 0x1cac15687f3018a 0x76c2cd882b101a 0x156c48541db848e) (w 0xb7606286f0848f 0xab40de859d0835 0x14fc44541bd83b6 0x31422f875b0bbe))) (q (q (w 0xbd6069847483b7 0xcc6252859d12f1 0xb4c0ff80491685 0x2fc063893f05b6) (w 0x156c5368b27152e 0x10ac1f684df1102 0x6f4098874683ff 0x49c22241bd8662)) (q (w 0x13c02682a0867b 0x13e5fa873c809b 0xe1e39d80050e71 0x142a1cecb3d0ce9) (w 0x48c08543b38b3a 0x17dc276808f0762 0xcc16b88ed097e 0x42e48d888c811f)))))) (q (q (q (q (q (w 0xef642c82e50cb9 0x16fc48c830104e5 0x9ce44686ed0dce 0x222180c2cf1085) (w 0x7d2044c21515e2 0x113c15784a30a4a 0x63c02a8ab08797 0x9a408e8a3f0606)) (q (w 0x52c04f803304b2 0x47606e873880ab 0xa7418184510fe1 0x1541378347023a) (w 0x118c232803b0ab6 0x2a9427885230aaa 0x4a45b2848b089e 0x53a02ac09f0066))) (q (q (w 0x113c552809f0796 0xe0c00e411d8916 0x9bc1ad834684df 0x47426c84d703a6) (w 0x113c552850314aa 0x122c22783670916 0xb94369411d80aa 0x2aac25f855b13ee)) (q (w 0x113c55284f1023a 0x47604f80330916 0x53a137c12f0e75 0x47413381d309b2) (w 0x2a941e58a5500aa 0x1d7c04f848b089e 0x15604f803316ca 0x2a94278892b1119)))) (q (q (q (w 0xcc16b844f0916 0x15438e842b013e 0x13b4476405585e2 0x17dc0f68110823b) (w 0x11141cc8682829f 0x12140f3811083db 0x10f408e814f08ca 0x2d400780ad06b2)) (q (w 0x167c191848b089e 0x53e04f831b00aa 0x714106838b0239 0x53c2a7856b04fa) (w 0x122c2278aa5013e 0x1542cf832304d2 0xa34106414f8636 0x2dc0a78395071e))) (q (q (w 0x154245844f06ce 0x20ac5b287f2829f 0x4a42ad895c84fb 0x9f613e872a851b) (w 0x10ac5b2808f0e25 0xa32047c0330636 0x23c38e87890456 0x2aac0b68037097e)) (q (w 0xd6c1e4827d05e2 0x113c02a814f0572 0x15604f80330916 0x8ac1ed851b08e1) (w 0x23c13786fc811f 0xc6c1ba8207018a 0x1f9c062808f0dfa 0xf8c285414f89e2))))) (q (q (q (q (w 0x53c241837f031a 0x1f9c062808f0dfa 0xc425f827b0442 0xf245558b0d02da) (w 0x66c55284f106b6 0xcc22780550916 0x4bc04c408f813e 0x26434886fc8133)) (q (w 0x74c4e38b0d03c2 0xcdc1e783d101fe 0x1cec06e801f0a16 0x9ec11087e7018a) (w 0xcc0cd80f9089e 0x23c05b8269013e 0x122c1b38055154a 0xae4058401f889e))) (q (q (w 0x2004245801f055e 0x7e02a809f0336 0x15400f8b410671 0x31442c401f813e) (w 0x1b9443d87b700ab 0x1f1c3dc808f911a 0x121c1e583390e2e 0x2a94278809f0066)) (q (w 0x26600f848b089e 0xcc0cd808f0f8d 0x113c55284f1013e 0x7c3dc87170916) (w 0x1bf409381da803f 0xd2c4e0408f8fce 0x10cc37d40b18856 0x25c04780b10f12)))) (q (q (q (w 0xbc41bb814b037a 0xea42fb835f0462 0x96406984bf075a 0x124c476811d0c06) (w 0x8240c68211137a 0xab455c859b0382 0x113c552809f0066 0xcbc086408f8916)) (q (w 0x25e05a80ad053a 0xe4c134854f0166 0xab455c859b06b6 0x514245844f154a) (w 0x2ac408e8921038a 0x23c1d986710716 0x122c2278aa5013e 0x2ae42cd80990286))) (q (q (w 0xa5a047c01f055a 0x2b6156814308b6 0x153c1fc8a5d012d 0xe5408e81c5028a) (w 0x27c4de83b30716 0x113c55280ad0286 0x122c1568ab90b36 0xf241af838c812f)) (q (w 0x1c7c362825106b6 0xcc227846b06ce 0x2b4245872d013e 0x9a41568ab90b36) (w 0x2b4047871d012e 0x44200fc099003e 0x74c0b88293006e 0x3c1d885f709c6))))))) (q (q (q (q (q (q (w 0xdcc55582311242 0x113c344847f076e 0x121c0a1809f0916 0x3e1568ab90b36) (w 0x102c098894b0975 0xd7c0698615006e 0x138c1c681fb02e2 0x2aac11889210762)) (q (w 0x121c0a1848b089e 0x27c1568ab90b36 0x1cf452e8454806f 0xe5413481450a9e) (w 0x83405b81c1038a 0xd641b9835b023a 0xfb41b3800f006e 0x121c245844f0fd2))) (q (q (w 0xc6c430855b0b36 0xab455c87f7013e 0x18b429c8af2801f 0xb5c115897512ba) (w 0x23e29c89f6806f 0x1b742328275097e 0x199c46f814b0b7e 0x3141f684030582)) (q (w 0x48c4c0409785ae 0x12fc0f58295006e 0x2f2c55582311242 0xa4439e87e906e6) (w 0x20343dd859f0626 0x50c229846b0f1a 0x1a2404f8033001e 0x113c245848108fe)))) (q (q (q (w 0xddc10386fe806f 0xea44ae8123024a 0x23b408e84bf0bee 0x122c22786710382) (w 0x20343c6822b0066 0x266407855b0f76 0x24841a780970fd1 0x1c8404c820d0716)) (q (w 0x122c22780370f76 0x27c019800f101e 0xde00f87f7003e 0x1fda04cc0050fed) (w 0x27c01b80ad8336 0x27c19c4037803e 0x16fc5e582788163 0xb5c2ad89f70dbe))) (q (q (w 0x52c01987bb0fd2 0x27c5558231097e 0x2ce058880f001e 0x122c3fb80970e41) (w 0x3c3dd844f0fd2 0x2c440780b3069e 0x7c01b809f0066 0xa5c1b38224801f)) (q (w 0x3c1578b470796 0x7d2007c44f0916 0x125c3798481166a 0xd3200fc189055e) (w 0x7842fc818b01ba 0x152c5f981890102 0x18541ae8100806f 0x32401b8bdf04ae))))) (q (q (q (q (w 0x142c1c581890286 0xde2a589bd17e6 0x50c155800d02ed 0x79c19780ae801b) (w 0x29c00685f903d2 0x6bc47b834d01ba 0x6244de803716be 0x152c5f981150eee)) (q (w 0xde1578497003e 0x29c0f082050019 0xa3c1b784b50366 0xdc469836d06ee) (w 0x45400f854b17e6 0xabc24b81430eee 0x1032006c00f0312 0x38c4d3401f929e))) (q (q (w 0xde215855b1096 0x9d2040c2ad0e2d 0x37c4c5408f811e 0x26b430e88ad016e) (w 0x98415481431516 0x3b441a89fa812f 0xfd434685e70046 0x4a42228681108a)) (q (w 0x27e18789248047 0x1cac3cb81a11019 0x2c613082de815f 0x15b4059c59f0595) (w 0x32600287f2816b 0x2c406480b51055 0x6f43e240af815e 0x6f413e87c48163)))) (q (q (q (w 0xcc40680c9016b 0x2004007800d015e 0x2b2c0cd872c815f 0x32639180810e3e) (w 0x20c3cc8b650f11 0x3438987830f16 0x3e61548033055a 0x2b2c07fc08305e1)) (q (w 0xcc06287e70066 0x16cc3ca41018552 0x18cc2d18883007e 0x206416b89750c5e) (w 0x40440987f90106 0xcc05d80c10252 0x20c3f141018552 0xcc3ea87cd1596))) (q (q (w 0x3fe15480fe821b 0x168c44180670f29 0x204c4ba862f0c66 0xcc07f8acb05ae) (w 0x3fe154810d0252 0x18b446284bd16b5 0x274c58589b68223 0x175c12e82770c32)) (q (w 0x8ac07681110652 0x23fc16a82cf0ffa 0x72402f80630252 0xca412e80a48223) (w 0x274c3198b5b0446 0x177c2f185e5118a 0x17c03188ff0456 0x4a43fe81c90222)))))) (q (q (q (q (q (w 0x3fc5a487f9014b 0x3c235810d0202 0xaa401980af001a 0x21643db40ff81f2) (w 0x2bc3e384c105ce 0x3c3de84ef0106 0xab407c82a90066 0x3143db408381fe)) (q (w 0xcc15680ff0106 0x3c07c80c90552 0x20e1548033015e 0xb8a064c1a10065) (w 0x3e6130861d013e 0xc7c37283091065 0x156c23d81bf0c4a 0x48416d82d30982))) (q (q (w 0x20d4024815481ff 0x2fc0638897111a 0x187c239866b0dca 0xc1414541018856) (w 0xb92086c25b059e 0x154062865d04da 0x1c8c088c55b07da 0x1fe43f580051032)) (q (w 0x13041f68100822b 0x118413183548203 0x67a08ec83d108e 0x4742fa866b06fa) (w 0x18ec4b8805f01ae 0x2ec16d82d3134a 0x1f2407f81210182 0x156c23d81010e3a)))) (q (q (q (w 0x54c12a8acb0982 0x3fc0cd82f081ff 0x3c057811504d6 0x31405287b881ff) (w 0x11ac2ab871f0b36 0x2bc08a8153092a 0x20c3f387cd001e 0x117422582d0814b)) (q (w 0x256c37286d90d26 0x13042ad842b0c3e 0x3fc3f380a505e2 0x2bc08a8153092a) (w 0x66c3c540a5801e 0x1e24088871281ff 0x2943c580ff0f32 0x296057800d04d6))) (q (q (w 0x9ec3c4846f0f31 0x3fe38981290f1e 0x3e454e8ac100a5 0x9840a180ff0f06) (w 0x3fe0d0871e80a7 0x21ca059c2210165 0x202c0e383290ac6 0x292c031805f0b5e)) (q (w 0x29a44e181d50296 0x235405c80d105fa 0x1fbc3e481290456 0x11f42cf80050f6e) (w 0x14c07f80b3092a 0x1bac0488a108167 0x1fbc3358951108e 0x28440b083908123))))) (q (q (q (q (w 0x220c36d88390e0e 0x1a3c34b869510b6 0x102429d83f308ba 0x13042ad847b0122) (w 0x1fac3f787c905ea 0x11f42cd82f1094e 0x270c0ea814b092a 0x2a7417180b914d2)) (q (w 0x2cc18d80f9013e 0x14c130814301fe 0x3c04180a50066 0x1cf2029c0af001a) (w 0x1c4b84083812e 0x1fdc49d8a371756 0x11ac230835307f6 0x19ac2ef88090fa2))) (q (q (w 0x10bc5bf831f0dca 0x13040a985ab12b6 0x2fec1194007900a 0x5e414d83030b26) (w 0x16fc4e0822304b2 0x156c4ad80070d32 0x1b94090855f05b6 0x2f2c18f85ab0bea)) (q (w 0x20243e884c10e42 0x2014041803302a6 0x26440740078f1a 0x3405787e9000e) (w 0x2b2003c053001e 0x1eec565880f0552 0x1c15482ad0066 0x2bc02988050f1a)))) (q (q (q (w 0xada003c00f001a 0x109c1f6880908d6 0x1c0028079085e 0x2614309884510b6) (w 0xb5c39080c504f2 0x64c3f4800500f2 0x3c40281530fee 0xcc43dd400d800e)) (q (w 0x36003800d00a7 0x1c845e5812510a5 0x9fc3f486ff04d6 0x34c3fb82af0312) (w 0x1e343b380070f6a 0x10fc3dd4079801a 0x1c006878d00f2 0x26b4545873c801b))) (q (q (w 0x9843b3804f0c3a 0x13e00680330552 0x97c4c580cf11a1 0x167402782610552) (w 0x1244006803308fa 0x3bc1e1400d800e 0x111442681ba809f 0x156c44682bd0276)) (q (w 0x1b7444186d310b6 0x31432f87b880f3 0x1ee2041c42b16ca 0x2465b280c5077a) (w 0x85451d8609075d 0x18cc3468b9d0802 0x179c462887b10b6 0x96c2ef85dd0bca))))))))) (q (q (q (q (q (q (q (q (w 0xc7407985390a7e 0x2d6a04bc129018a 0x18cc30d80890266 0xe6c28280a0813f) (w 0x10842c58937057e 0x220c22f80d3088a 0x1de40ad809f0bca 0x17c03286fd07d2)) (q (w 0x314094809700c6 0x1fe43e687e709de 0x88413d87630ffa 0x3400782f10336) (w 0xc8c248847d0066 0x1f9a04bc0071546 0x3427780a196ca 0x11f401980971546))) (q (q (w 0x29638f80070922 0x28dc20480490231 0x31c33586e504a2 0xfb445a8399017e) (w 0x54c16b871d0856 0x11ac38987230102 0x11f4019800d001e 0x1c55183230922)) (q (w 0x3f2040c0a5012e 0x16ba056c6830dca 0x181c2ec80c106c6 0x211c25b8279058a) (w 0x213421280ad118a 0xa9c4248117033a 0x54c2ad82d70252 0xda057c3410066)))) (q (q (q (w 0x20c048832d12f6 0xde21580c507da 0x25429f8385009d 0x2b446284b704a6) (w 0x9cc08b884d0962 0x10940ce8153015e 0x156c16b81291092 0x11ac3db87eb0066)) (q (w 0x20401b850f001e 0x2a8c1568097014a 0x1244006847d0066 0xc8c3c4404f800e) (w 0x25c0528081006e 0x11f40198aa3055a 0x13c0038491001a 0x1bdc340833c809f))) (q (q (w 0x12440c7805904e2 0x1f1c00687350856 0x13c2ce87b90b32 0x216c15e4059800e) (w 0xb4c1df80950cba 0x94402a809105ba 0x20cc370885880ab 0x20c412f83030172)) (q (w 0x51c0ea80550066 0x98423b405588d6 0x20c33d80330c3a 0x1cd43aa80d301ba) (w 0x16742cc87c7001a 0x155402a8007009e 0x143c3db873500b2 0x1ee400685990f8e))))) (q (q (q (q (w 0x1c5c003804f0b3a 0x156003804f0b3a 0x29cc02cc0cf1281 0xc0c05c8be50252) (w 0x34418825f1316 0xbc413080550b3a 0xaa4003804f0b32 0x197c06786b08103)) (q (w 0x10ac06980b9014e 0x2a2c5948a708107 0x24144d686dd1106 0x9ac1418c0f059a) (w 0x2a6204ac42b04c2 0x20c06f83691652 0x98421580950172 0x11406580ea8107))) (q (q (w 0x18140f985d30002 0x24641fa840d0776 0x9c41a286e70bba 0x12cc18182991066) (w 0x1fac094884d1592 0x1f9c38e87ef0f92 0x156c04080d30106 0x11ac13582a905e2)) (q (w 0x16640068491001e 0x602a8007009e 0x1163f8889d1065 0x2ec2d7803f0211) (w 0x1040ae40818182 0x119c04080f30566 0xc1440581070352 0x2b44628045060e)))) (q (q (q (w 0x1e44248a8d084a 0x1f243f58129109a 0x156c3f3871d0fde 0x1240ee407985ae) (w 0xfb44a984010812 0x2114447871f0856 0x2d942bb86d30db2 0x156c16b80790856)) (q (w 0x143c007846b05e2 0x1c0278599001a 0x6000803300aa 0xa2003c2d714d9) (w 0x362006c00510b2 0xb1c3ec400f845e 0x13e04c87e88093 0x4e00e80190025))) (q (q (w 0x4a00cc9ad0065 0x1122009c4390876 0x283a00ec7e5105e 0x2a202acb3710ba) (w 0x1e628c8521073e 0x10ac1f68349094d 0x56403540818ab6 0xca041c227098a)) (q (w 0x2043c440958562 0x43c887130f16 0x2664a48b36812f 0xcc43cb80970f19) (w 0x29613d8798812f 0x1a3411d4097812e 0x13cc2ee85e711ce 0x2a629b886e814f)))))) (q (q (q (q (q (w 0x2b604b80d30809 0x14fc12d81f702e9 0x75c21287f10656 0xf4422863304ea) (w 0x177c2ee85e5118a 0x1e0a057c12905ae 0x32003c097000e 0x1e2c04b878300b6)) (q (w 0x16e16b88b4801b 0xf2059c9c50065 0xf62ef80af085a 0x1c4c05c800d0f11) (w 0x2c13a400d8f32 0xc9c19581f703ae 0x157421288488017 0x7c1b28022815f))) (q (q (w 0x1e642158788803f 0x1e0c09487128047 0x8c00380cb812e 0x2b400f40078f32) (w 0x1e1438980070066 0x43c880970f06 0x32c011800d0f16 0x3630e8032800f)) (q (w 0xca00fc15f0065 0x20c40194023850a 0x2b61418032812f 0xca065c2a90065) (w 0xa1c01940d985de 0x33e067803281d7 0xca066c0cd0065 0x98401940ef82ca)))) (q (q (q (w 0x3f6174803281f3 0xca07fc1670065 0x5bc019410182d6 0x4261358170820f) (w 0xca08ac2fd0065 0x264c019411985f6 0x4864e18032823b 0xca098c9a10065)) (q (w 0x26fc019413388fa 0x50e10580328277 0xca0a2c9a90065 0x289401941479416) (w 0x5563878032829f 0xca0acc2f90065 0x267c019415b9446 0x57e498803282bb))) (q (q (w 0x2c7a0b0cae30065 0xb0c019416584d6 0x5ae1358bca82cf 0xca0b6cbe50065) (w 0x2f74019416f915a 0x5d6527803282e3 0xca0a4c1490065 0x1640194177854a)) (q (w 0xd4c47787648067 0x100c29f89c080b3 0x1fb20c4c027004a 0xc64024418b8002) (w 0x37c06e86b0831b 0x126c5d78938831f 0x67e18d84ee8337 0x6063b181810e75))))) (q (q (q (q (w 0x6860c580050ff5 0x23e4628847011d 0x38c4b88b3d1355 0x1401440e38182) (w 0x231443d84568053 0x21c00980fa8377 0xaec0388093078e 0x134a009c12f00f6)) (q (w 0x63c07b895f05fe 0x4bc3b180130d62 0xb5c10d89ae8027 0x13da038c42b00b6) (w 0xc0c41940878432 0x211442d88928127 0x19c01f83ee81ef 0x16ec20340fb8f2a))) (q (q (w 0x13d41b0884511ce 0x216c2798892837f 0x3b42ee81c1908a 0x1bac5888674838f) (w 0x2a5c3408951167a 0x1acc27980f70812 0x65c590827681ef 0x38e071827483af)) (q (w 0x2942b680070f19 0x12e0258b52800f 0x3aa052c5990665 0x11641cc40eb9322) (w 0x10ac16b857b135e 0x220c11d41db908e 0x31c02c41dd91ce 0x78628686e280b3)))) (q (q (q (w 0x79e1da85af0111 0x13cc473885b0399 0x7a60bc8b4c839b 0x1bf20b8c171000d) (w 0x43a0f5c6fb000a 0x21ec41e831f145e 0x14fc12d822d042e 0xc7452585df0a7a)) (q (w 0x3240a980c50fca 0x15b4175812700ca 0x2f7c14e410f8fce 0x340808387031e) (w 0x32c3b180f9023a 0x150c2c44101822a 0x135424d859908ca 0x1c7c06287e683e7))) (q (q (w 0x8f402b8a5683eb 0x1d8c2c580510aca 0x258c2994057918e 0x17f42df84bf03ae) (w 0xee4124866705ce 0x15c210843914ae 0x3cc23886fd07d2 0x1fec46387cd0ffa)) (q (w 0x12943f381f50002 0x4a416682d50b32 0x1f9c08287f70e3e 0x59202bc59903ea) (w 0x40f9819b078a 0x1643f341058b32 0xed42ef88c510f6 0xb3408287f900ae))))))) (q (q (q (q (q (q (w 0x129438f87f70252 0x18c19040578326 0x1dc40f340598182 0x41631a85e70bfa) (w 0x232c34289d706ad 0x87c0cc863d0852 0x97405183f1060a 0xc9c195808913da)) (q (w 0xc8402f805903ce 0x220c46f861311ce 0x179407688c50c5a 0x17e09482790c36) (w 0x1fec3e687fd0fce 0x15c38f87f70002 0x27ac295416583ea 0x1f5c1bc869d032e))) (q (q (w 0xd3c22587e70376 0x29423484650842 0x5940a58b4909aa 0x43fd805703ea) (w 0x64c3fb81290b32 0x166409984a50e3e 0x2d040034057894a 0xcc43dc405780ae)) (q (w 0x155a02bc057014b 0x52e0cf859b093e 0x4d455e85670029 0x10ec0a5810f0dfa) (w 0x166c00380570e3e 0x67c3b187f705ee 0x54330830c802b 0x67c2cd876305ee)))) (q (q (q (w 0x179422f8354802b 0x22dc05d809f0226 0x34c0c782590042 0x227c18182a10536) (w 0x5f426185cd0c72 0x1ac39d817902f6 0x13cc0868083049a 0x4a411587cd0ffa)) (q (w 0x1fec3fc80c91692 0x15c40080070002 0x1ae00a87b90e3e 0x17a04fc22b0281) (w 0x227c4058265029a 0x108c04f83d50c16 0x13cc094822b0852 0x2a4540405f818a))) (q (q (w 0x404062805f013f 0x1ff403584f30fce 0x1c00087fb0f9a 0x1c7c09480571002) (w 0x27a035c0150f72 0x1c7c3f38129018a 0x200427980150f72 0x2a600087fb00ae)) (q (w 0x1c7c003805f0fcd 0x1ff43e680010ff6 0x200400a87b90152 0x1fdc03580cb00ae) (w 0x2dc06e80e0802b 0x1cea02fc1550166 0x58400f805f17be 0x15c3b18121001a))))) (q (q (q (q (w 0x52035c115002a 0x2a60cf859b0302 0x13cc31581dd0c65 0x6b40344101889a) (w 0x10427980db0006 0x4a402385b10b8e 0x29c22f80f30202 0xe0628129089a)) (q (w 0x2dc00980ab0539 0x1bf40b48bb5031e 0x70c18182130e76 0x4a425583270656) (w 0x1f9c00187f9055e 0x1ac05487b90fee 0x15c40080150326 0x1f3400087fb0e3e))) (q (q (w 0x108404f40138ffa 0x12ac0ef8185005e 0x6d2017c077055e 0xba023c1630482) (w 0xabc03b804717be 0x5fc223402f8956 0xc1c58086ab013e 0x1bf41ed822f102a)) (q (w 0x4c16a873b005e 0x4a427987630ada 0x1f9c00187f9018a 0x1ac05487b90fee) (w 0x15c40080150326 0x1f3400087fb0e3e 0x108405140138ffa 0x1040c482290bae)))) (q (q (q (w 0x117c079873b01a6 0x18bc462887b0b46 0xc3fc80130c5a 0x1fdc09487e7018a) (w 0x43fd87cd0ffa 0x540c980571002 0x1c7c03580a90f72 0x4e0da80068007)) (q (w 0xa200ac0ff000d 0x6c4003402f8356 0x11e594873c8083 0x15e37781290dfd) (w 0x1a6092812b0e41 0x1b1c09088c30bc1 0x33c066801900fa 0xa7c0a18bdf062a))) (q (q (w 0x3e43b380b302ce 0x17844fe812080d7 0x640ac807d0306 0x50c5ef80cf02da) (w 0x1c440598167053e 0x48c07c806b0252 0x1ae0348057008e 0x640188aad0535)) (q (w 0x2b4011807b17be 0x5b436280238276 0x8a018c0f90e22 0x4a43b38bf5019e) (w 0x1ac06f80dd0062 0x3e4023806900ae 0x1ac2011c0cb0246 0x1a018c6770052)))))) (q (q (q (q (q (w 0x1a402b406b8952 0x1a64a9802880af 0x66a03dc4df0051 0x29c401440a38b32) (w 0x2a609a813c814f 0xa2055c0f902ed 0x12bc19a40b78222 0x23e16b808e81b7)) (q (w 0x3a07fc1ff0051 0x904003400f87b6 0x43612180068203 0x1a00fc01f000d) (w 0x1284003410f8496 0x44e25580068223 0x1a08ac2af000d 0x93c003412b856a))) (q (q (w 0x4f611b8006826b 0x1a0a1c235000d 0x1bc003407780ee 0x3be077800680df) (w 0x1a0a5c185000d 0x1d4003416182c6 0x58e0c3800680eb 0x1a0b2c1af000d)) (q (w 0x64c0c840078366 0x5a60c9817282cf 0xf2084c1930211 0xa407b403d85ae) (w 0x51e0a4814681ef 0x5b603580771471 0x6f20b9c14b076d 0x2d943634177839e)))) (q (q (q (w 0x19dc01881770cf6 0xb3405641778d8a 0x32c03d8a6d0172 0xc4215817701f2) (w 0x73c0de867b0252 0x1ac433b86c50d8e 0x30c26885ae8063 0x5de0de87c08187)) (q (w 0x74a0bec0010e49 0xa8a086c10d027a 0x15ea09ec6eb0d46 0x9a4018417f8856) (w 0xa7c14480068303 0x52c0e941838542 0x57e00a815e830b 0xe220c3c2d306f5))) (q (q (w 0x80426384b7010a 0x2fd45ef8096810b 0x25e3b380ef003e 0x102077c06b1609) (w 0x60e0b1806f0306 0x2b6c12e8b21027d 0x100426684270ade 0x239c34a88df158e)) (q (w 0xd4c30986190c36 0x54c467827906a2 0x4fe01483ed089a 0x35c1b288bb1275) (w 0x18c0a882808313 0x73431188b68323 0x202c192862b10b6 0x79a0c9c4f30456))))) (q (q (q (q (w 0x179431681a301ce 0x186430d88c513a6 0x16bc0c9814d173a 0x2aa073c22b0322) (w 0x2ae06c82390296 0x7c201dc03b0211 0x3660b0807d0202 0x646270816108c9)) (q (w 0x45408c801f0239 0x2600483888233 0x3aa06cc4e101b1 0x11a4232834f0a96) (w 0x64e0878a8281d7 0x1dc0c98173000d 0x2720b9c12b021e 0x1f6097807d0202))) (q (q (w 0x26bc50983a501b5 0xb5c423842b02fe 0x4400b8030813b 0x58400940118036) (w 0x75413381848027 0x7ba00bc29d0542 0x18cc005401b805a 0x2e2ef85e5118a)) (q (w 0x1f8413c8b8d0035 0x4442ab401b918a 0xc0c00b880a805b 0x99c14e40178022) (w 0x36e0088bdf03a6 0x150c570803b08c5 0x166424d84d51522 0x36617f80d88077)))) (q (q (q (w 0xa840c8814b01b5 0x10ac3e3410183ca 0x238438e412f8f76 0x1c18181e882c3) (w 0x4403b810f02e6 0xbcc025813c830b 0x220c2b184c503ee 0xe40a08afb0d02)) (q (w 0xe6279844715b2 0x19b200cc0110031 0x44530404b8022 0x64e008830a8323) (w 0x1420cbc01117bd 0x4405440518022 0x52600881488153 0x9120ccc01103c5))) (q (q (w 0x444ca419b8022 0x51e00881468347 0x4320b9c01102e5 0x44055410d8022) (w 0x4e08880128023 0x2ae12c88af11d5 0x20820d5c75d041d 0x1fa20d7c7ed16ca)) (q (w 0xe8c41f41b1930a 0x4e633a8139074e 0x211c42d86bb0319 0x156c2ef85dd0bc6) (w 0x61c1848b70831b 0x1b7c36985bf10b6 0x1814312855b0092 0x61e1b081d08093)))))))) (q (q (q (q (q (q (w 0x6ce1d1839f107d 0x4b436080651331 0x8640bd806700f2 0x1240c681b9036e) (w 0x12630285eb0712 0x4b40f781510831 0x179446f80670806 0x31430c861b13a6)) (q (w 0x18142f5838907da 0x9740a8897080cb 0x15c4032827504f2 0x3140c480b70092) (w 0x10bc21389ab07da 0x19e1d381b280cb 0xf741a186370ca9 0x7e40fe8b77024a))) (q (q (w 0x275c5a98307043a 0x183c34f86bb04b6 0x1b9c37483650c6a 0xf840f086ed0dca) (w 0xa409c8561081e 0x13cc22680670106 0x4f429b8ae880cf 0x19ac4c1407983c2)) (q (w 0x12b4405801b02ae 0x9d413c800904ba 0x31416b8aa10602 0x261c4860b07da) (w 0x20e2008a790cb9 0x21da01ec03d01d9 0x1022092c1bf07aa 0xfb4062808f0cd6)))) (q (q (q (w 0x4a401e408f8052 0x177c00d880a807b 0x6e06280f3093a 0xb02005c2d70015) (w 0x3b43d68025004e 0x31416b801b0016 0x10bc1c4860b07da 0x13fc1c0400b930a)) (q (w 0x25c42d789a51016 0x1d7200dc05d00c2 0x1a6420b8b3d0c7e 0x54c08286730d1a) (w 0x9609480bb018a 0x7dc10f81530139 0x107c1f581ed0d06 0xa416b842b014e))) (q (q (w 0xcec0338370804f 0x54402c405d824a 0x18c0a881c880b3 0x35c07382650b5e) (w 0x3ea030c1c701a2 0x18bc31985a31106 0xc401406792ea 0x1a0457681ea8007)) (q (w 0x166c156833b0152 0x27638e80010342 0xa43fa87e90f6e 0x172053c0b10006) (w 0x6c208405d8252 0xb5416782650bce 0x4a4576800f0d1a 0x18fc16a81aa801f))))) (q (q (q (q (w 0xc144ba803f110a 0x1ad405d83d9060e 0x227c31585dd0d1e 0x13cc0e081c70282) (w 0x6e094822b0052 0x2a616680b90af1 0x3a449486ed07c1 0x35c03080e507de)) (q (w 0x8ac09484f30282 0x2b9c4a8813c80c3 0x8ac02180610682 0xfcc1ce84448087) (w 0x1acc0e080f70d02 0x40d087c90fde 0x4a400180290fea 0x40406c819680c3))) (q (q (w 0x17400782eb0df6 0x35c39c81150226 0x29c03080d301aa 0x1fbc3fa80010342) (w 0xc01487e90f92 0x6843f4801b001f 0xa405387f50002 0x29c00780430006)) (q (w 0x1fa43fa80010342 0x1fd411080030052 0x1fca007c0030052 0x3e00780030052) (w 0x6e03a806f0061 0x21436b836112d5 0x3ec2128441010e 0x15d42bb83f5082e)))) (q (q (q (w 0x246435d8883058e 0x1bac2f385bf108e 0x1bb437286e70dd2 0x59a021c55b166e) (w 0x1fb202ec29b01be 0x2843fb4061816e 0x1d60d7880680df 0x5cc37e8127013d)) (q (w 0x10ac279873b0622 0x43fd800f0226 0x36a042c7e7018a 0x7140e5826700ba) (w 0x1cec025c3110096 0x7416e86fd059a 0x314215819f010a 0x43fb87e70f72))) (q (q (w 0x4030401d801e 0x64c00987ea80bb 0x43c03b8173030a 0x1bac4418aed0df6) (w 0x4ac009c55b0baa 0x2dc02e81130f6e 0x1bea02ec01d001e 0x1a0457687390096)) (q (w 0x1fbc021833b059a 0x1edc15687ed0f92 0x3c02e80b70002 0x60c0c04043803a) (w 0x1eb4069802108aa 0xd8448c83890812 0x109c59b81d10dce 0xfb440487d1085e)))))) (q (q (q (q (w 0x1cf42ad812b0226 0x201c0418001100e 0x12e1f6816b0002 0x10bc02484c100c9) (w 0xcec32e4049884e 0x156c0c380490802 0x5ac02582ad07da 0x1f4440487e90f76)) (q (w 0x400e8043100e 0x256c07a401d801e 0xf641b2887b108e 0x31c04c81d10dca) (w 0x129c0c3888d017e 0x10ac1f6855b09e6 0x1c7c38e872702fa 0x10e390800f0e32))) (q (q (w 0xb43f5401d803a 0xc6c2b680550b3e 0x15b403a811505ae 0x3c00e8b650002) (w 0x4a43f787c900ce 0x7403782d716ca 0x61c004402d801e 0x109c21783ed0ab6)) (q (w 0x1f4440487e9130a 0x40378075005a 0x10c007801d0ada 0x102408f84068013) (w 0x2405a880c803b 0x294004c00f0ada 0x1eda007c00300de 0xb6004850f037a)))) (q (q (q (w 0x1eea021c3310011 0xa4004806b006e 0xde0168043001e 0x216c36181150155) (w 0x24432e80d308da 0x156c200865f12fe 0x167409787bb0f7e 0xa41f680c5006e)) (q (w 0x24000802d000a 0x4542ab402d801e 0x3b201bc00900d6 0x18b42ef83271206) (w 0xdc2cc82f08087 0x403a40498012 0xcac25c81028097 0x19cc4a886350dd6))) (q (q (w 0x2ec101808d081a 0x2bc2ad803d0182 0xc1416b8a6d085a 0x84018403d808a) (w 0x5c14e85af04d2 0x34c06a80d70306 0xc0c3f787c9007a 0x1ac2878b65008a)) (w 0x12c024800f022a 0xb400480370b32 0x2f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,1015894),(2,16979255381),(3,8560118009300832550952),(4,1966133),(5,170158797557045673455040929642199627595801),(6,12617556020),(7,5771796505),(8,106115556081704),(9,38551526838415782644913209644144721945),(10,125905154768936),(11,436878303597690905),(12,12685000756),(13,9799016488),(14,103366957998188227773743108),(15,95118829191208),(17,4362502177),(18,144296839433687195933346386258003440640021),(19,277327888461167146866363932704),(20,8322211925),(21,15348082927576656674823),(22,35187929186329),(23,1531277205459083332),(24,9798992004),(25,81922609545268),(27,17180303400),(28,279806489213199925878546825248),(29,76473450452714095794102313),(30,1393949039022904799303589615097134501505212438),(31,10330568516987066195975),(32,8560118003803140194344),(33,1030021729840472318861983817748),(35,10603733025),(36,8321933352),(37,1134963185552891929),(38,104465953792135),(39,2072672),(40,1153060609002799278),(41,16174022720),(43,9664208929),(44,2213848002167532888069),(45,4612100396326712680468),(47,1080968374173859892),(52,436896998315573313),(53,16175145000),(56,1032512118910716586802417246261),(59,9731907624),(60,508963389520404550),(61,436896998315261972),(62,7674624744819614875688),(63,2398261396959851085841),(64,37783101291041913840508953),(68,122113314174702018944639008),(69,945823066051963421149261996076),(71,32644207245905519190417430),(72,58033051522969918803189785),(73,25637150845),(74,12953526324),(75,6789145000481248411688),(77,4706088543336633349641333143380104),(78,9334921758154032865364),(81,1139543212245418172),(84,57127242399285560157085718),(86,846777896961998900),(87,563003285842657312),(89,12751913012),(97,1002834193910409017964586123268),(100,8412152194057900466201),(101,1515572),(102,10000425012),(103,10000310324),(109,828758000491815062),(112,86871553253510),(113,263425806174914807447401810805315466186024427288936454),(117,6896603643066257636832965005320244),(119,139104395657256),(120,1085462628690698376),(124,1466420),(126,12685107252),(127,32040113279997874037760032),(130,589386673867261185762188627655140204290066),(131,125905155432500),(132,774709854475821097),(133,563010432399982662),(134,132503634845736),(136,15638241320),(137,1908776),(138,1515560),(139,37783433323410446352719904),(140,139099831173160),(141,1139543209761308724),(142,103366442385460),(144,12617809972),(152,11007066164),(153,17181769780),(154,132503030603816),(157,828760199582089268),(159,17614360282429496646496306924706144276),(161,97318524297256),(162,8449437545956878884916),(163,125907034619956),(164,125907034955828),(165,11745419304),(167,106115489759284),(170,12751790132),(172,125906430828596),(173,869298094122106932),(174,1031425481684066356),(175,1031425479670136872),(176,138544975421464),(177,11208286248),(178,8560118009300832780328),(180,1026915284114505769),(182,1085476375001964584),(183,103366442246196),(184,125906698272808),(186,12953223220),(187,7517069376),(190,835608),(191,114852565035850290759737397),(193,1044936278687146024),(197,835668),(199,87421308928086),(200,1139540462862188716),(202,563012082741321769),(203,12819202207),(204,12819341489),(205,105015240130715),(206,562985690703667232),(209,896317492863058052),(210,37783101291044111387181097),(211,13577312605485356417069),(212,1445708812538994720),(214,508967237542486033),(216,4612118414573512859673),(222,1581168),(237,126035128835760413234176053),(247,32040223973969267557703684),(249,1139543212245352612),(266,1441187618040913952),(287,2535563671855448907461402672087084),(291,68726725001276),(352,25692699239116721896062996),(356,12953559092),(366,4612122914324513988633),(368,37480611392548597437677612),(373,16980410468),(374,13209409044479287631951),(376,2064508),(406,3579082728200118861844),(413,1860087808757915735),(415,549499633517871174),(430,125358017388676),(437,72845455265533977341075592),(452,15053020595190753755202),(459,13245325257006199382081),(469,923346238124064922),(480,871611341558262914637223264321),(482,9445818460808271995045),(499,8892253978219376681096),(501,3579082717203525926944),(521,391842306787057683),(526,3800421114893884923911),(595,4612194978517433884692),(612,14647097636781151133702),(615,13429734148748914294828),(672,1927607717301207090),(727,1823994134176776196),(730,89464606292576719482421256),(742,1751958533056086060),(748,262470492037476332793191841836),(767,32038858743756181790359570),(768,14352044320389790793794),(771,1819512527466643500),(794,3547457),(845,15637282900),(847,3449191),(982,15089828501747556081668),(1029,1819512527936544812),(1046,1540287703248683087),(1049,25636610110),(1050,188022327517206),(1058,3383639),(1059,3416445),(1060,4612235510914415558688),(1062,4612235513113774497824),(1069,3383679),(1085,3416405),(1089,3514721),(1094,25636610158),(1095,3449173),(1103,495431697299800096),(1114,4612100396326377136148),(1122,3416373),(1150,227054990114838),(1154,208915598639164),(1158,12415565848),(1164,3449175),(1167,1441220604597854240),(1183,549492487027671072),(1185,131956831281236),(1197,1711436585461653596),(1204,3121493),(1210,11806425149670160670752),(1220,8892402627796626964589),(1230,1711498158918287452),(1235,37783433354950489835978772),(1246,131403989008559),(1257,3481897),(1259,1612349146651205670),(1267,563003285909782560),(1282,936845490254913669),(1301,10330559509787811454981),(1310,14905446628855839596585),(1321,68916446482411163823112337),(1324,208919893876828),(1325,549474892828344352),(1334,563003285909766176),(1347,4612194981816639914016),(1348,72845455265533977341075596),(1379,1603340847884836900),(1391,1080994217999245484),(1427,563010433071095840),(1429,141295566585940),(1435,210015110439015),(1526,129661205300309603727384597),(1530,87421308928096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2652806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2c27e83610215 0x1fa40d883ed084e 0x12c00b87d11012 0x2401b8599005a) (w 0x36a005c049001e 0x281403e836b17ea 0x15c09a83e900ee 0x2c0918129008e)) (q (w 0x2e08a8009005a 0xe242d781a90111 0x35406b842d0f5a 0xf453680af00b2) (w 0x194a00bc12905ae 0xf7c16982db0b9a 0x13fc27e82dd0742 0x156c4d3832d024e))) (q (q (w 0x31407f842b0122 0x1ecc3db802907da 0x3c00081770f7e 0x86004850f037a) (w 0x7541f584210075 0x5c3fa880b147a 0x43f687ef0f92 0x242878129004e)) (q (w 0x84182800f0016 0x14e42b080e2805b 0x296c47e88c51106 0x18ac31686330352) (w 0x1642d78089005a 0x107420987c90fde 0x2428780270fda 0x2c01081290002)))) (q (q (q (w 0xf14084402d801e 0xb3405181f306b6 0x1fd4595869b005a 0x1fb43f787c9002e) (w 0x143c09480270002 0x3c010800b0012 0x14cc11e8050805b 0x2b1c1f48421097e)) (q (w 0x1a3434c86fb088a 0x54c012810500fe 0x2cac209802d05d6 0x1a6c3e480170fea) (w 0x4a401387ed0fde 0x2428780010042 0x2200bc00f0016 0x1fa2010c01700a6))) (q (q (w 0x140254025802e 0x1600780250042 0x9e27e8361067d 0xb04047814d099d) (w 0xe241f681ef0f5a 0x109c21786010d4e 0xa406282d7116a 0x101c2da888c805b)) (q (w 0x1864422885b13a6 0x18c0a882790c26 0x9c09f850f005a 0x31416b83ed0ab6) (w 0x1400580090052 0x1f4400780250042 0x1c74002c0171012 0x223c1a7802e8017))))) (q (q (q (q (w 0xd7c02b86d902da 0x10ac03480ff120a 0xb5c39387190e42 0x2428781bd0e2e) (w 0x1438f800b0052 0x2fc063801c801f 0x10ac038805b0cd6 0x1294000872507da)) (q (w 0x1c7c00580290e46 0x2428781bd0e2e 0x5e0028721000a 0x5fa00ec6570781) (w 0xd44265802f12d2 0x132400e40218052 0x19ac341802b105a 0xfb4215802103b6))) (q (q (w 0x3c393813f02a6 0x143c0de871705ae 0x1c7c00580290012 0x1c640008725002e) (w 0x160028721000a 0x111a004c1d9034d 0x132005c5d905da 0x4540b280410332)) (q (w 0x2674075400f82c6 0x5e002887b108e 0x11b418385ff0a81 0x2c9c05e8bed05b2) (w 0x1ec536806913ce 0x141f681290ab6 0x860148002803b 0x9603680730061)))) (q (q (q (w 0x2b2015c0050591 0x1404a402d800a 0xde00280f8805f 0x41a01dc00501f9) (w 0x1408e403d800a 0x11600281208083 0x2432023c0050165 0x1400c4049800a)) (q (w 0x12e00281308033 0x4ca006c0050019 0x1409d404d800a 0x14e002814480a3) (w 0xb8202ac005029d 0x140644057800a 0x16e002815480b3 0x56a02ec00502b1))) (q (q (w 0x140ae4061800a 0x196002811a80c7 0x5ba033c00502e9 0x140a44069800a) (w 0xce002803280db 0x32a037c0050199 0x140674071800a 0x56002801480e7)) (q (w 0x17a03ac005028d 0x14011405f800a 0x7e002801e8047 0x57a03ec00502e1) (w 0x1408c407f800a 0x21600280968107 0x5a002c0050021 0x462ad884714b2)))))) (q (q (q (q (q (w 0x18200bc0730061 0x1bc01840618172 0x45403f803700c6 0x1f400a8111001e) (w 0x11c02e8196802b 0x2e4166802c80bb 0x176038805c80e7 0x4416680b90085)) (q (w 0x63c01e800d00a6 0x126c3fb842b00ba 0x200439d80710006 0x8c01b871f0fce) (w 0x10ac03988488007 0x462ad803700f6 0x10ac00e403d8052 0x3740318030803b))) (q (q (w 0x1ce02e80df0087 0x1ee03880370e72 0x1cf402e806317e9 0x1c40118037007a) (w 0x2a1a001c00300f6 0x14a031c0290856 0x63c029c00d0152 0x1c7c39d805d01a6)) (q (w 0xc1158023006e 0x1c8203ec071002a 0x1f403d8071007a 0xf439e407f8046) (w 0x1f403d802300e2 0x3740298030807b 0xf402e80d301be 0x8ac011803700fe)))) (q (q (q (w 0x1cd40018071002a 0x1c401b80728007 0x38403340038006 0xc03a806d00b6) (w 0x1b402d80750086 0xe03880370006 0x294a00ac06f002d 0xb200bc09b07ce)) (q (w 0xc0c166805b002a 0xdc2ad893f1092 0x63c0cb80468063 0xf6022800d003e) (w 0x640a583170535 0x45401b873b007a 0xf402c871e807b 0x1fca01ec0030fee))) (q (q (w 0x45401082f101de 0x10ac01180308087 0x16638b80538e3a 0x204c408801d0fd5) (w 0x26f44c4405d8006 0xec00c8247021a 0xeaa01dc037059a 0xd7409a819b026e)) (q (w 0x60c06f837f000e 0x6c0d1805b02c6 0xb4034801f0066 0xf4c01d800d0082) (w 0x20cc3758883088e 0xc01b806b022a 0x52c00c802c8037 0xc0c02d829b002a))))) (q (q (q (q (w 0x4401b81150036 0xf408a80590252 0xfa403b80168037 0x48c09386f7026a) (w 0x6c3db80110e6a 0x401e806b00b2 0x1caa00bc003022a 0x207c3e287f3003a)) (q (w 0x402180171046 0x12940264017807a 0x6e01087f31656 0x7600d804900a5) (w 0x1a7c441891f0015 0x1b9c37586351232 0xc4212808b0dda 0x443f787c90316))) (q (q (w 0x213408b819d00e2 0x401e812900ba 0x6c00e800b8ab6 0xd4544401b802e) (w 0xb4028801902d2 0xc03880370096 0x16c07881968033 0x640378015004a)) (q (w 0x48c09386f707d2 0x1c5c39a80710022 0x1f1403287b70f8e 0x6f401e80170036) (w 0x52c0a180068023 0xdfc2108adf0322 0x1bec3408077088a 0x6b419d83d306be)))) (q (q (q (w 0x20c011803900f2 0x1edc17881150226 0x143c00089430fde 0x44010818b0fd6) (w 0x15a003c003007a 0xc1c18289750012 0xcec44f862b0d6a 0x1c11580710046)) (q (w 0x1edc3f7818b1286 0x44287803d0042 0x44c2ab40078002 0x1c2b6859f022a) (w 0x1ef2004c0110a1e 0xc0ca80630046 0x5e000871d0e4a 0x2c3de81950f7d))) (q (q (w 0x40038009002e 0x1e0018011007a 0xf4014809d05e1 0x5f2004c0070022) (w 0x256c369885b166e 0xc2b6872302c2 0x1fac04088108017 0x44c00940178006)) (q (w 0x24005802f0102 0x4e01e8011000e 0x129c00280b900a9 0x1c00480130316) (w 0x182002c03d0022 0x62c25380370056 0x400b8005032a 0x4400380090016))))))) (q (q (q (w 0x24c0234005807a 0x52003c85b01a6 0x2140258045001e 0x1cf4038880d00d6) (w 0x1c41a4009800a 0xf43f48029108a 0x30c3034007800a 0x854515803f047e)) (q (w 0x18ac2ee865d123e 0x9c0048117000e 0x1f4439087bb0046 0x156c40283ed1012) (w 0x201c01e87e90052 0x6f400180050002 0x44c18181a4800f 0xdc038804d0536))) (q (q (w 0x167c1cb89d702f2 0x143c014804f0f76 0x1fa4000880709e6 0x1c0028805007a) (w 0xc4402f40018006 0xac39e8067001a 0x14003850f0002 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h100 h108 h122 h124 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u124 (R u108 (R u100 Z2257 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2263 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2266 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2269 100) 108) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4129 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1154,(R (R Z2140 u44 44) u58 58),Z3519⟩,⟨(R u78 Z290 78),(R Z1336 u122 122),(R Z2642 u123 123),Z3758⟩,⟨(R Z670 u69 69),Z1548,Z2829,Z3910⟩,⟨(R Z960 u27 27),(R u37 Z1873 37),Z3193,Z4017⟩⟩,⟨⟨⟨Z35,Z4152,Z35,Z35⟩,Z1194,Z2329,Z3601⟩,⟨(R u1 Z408 1),(R (R u91 Z1392 91) u123 123),(R u124 Z2688 124),Z3789⟩,⟨Z776,Z1614,(R (R Z2885 u52 52) u64 64),(R (R Z3931 u76 76) u112 112)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1908 37),Z3317,(R Z4039 u106 106)⟩⟩,⟨⟨(R u1 Z90 1),Z1220,Z2450,Z3645⟩,⟨Z473,(R u85 Z1482 85),Z2764,Z3832⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3974 u15 15)⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),Z3341,Z4073⟩⟩,⟨⟨Z152,(R u121 (R u91 Z1265 91) 121),(R (R Z2567 u52 52) u58 58),Z3710⟩,⟨(R (R Z560 u76 76) u107 107),(R Z1525 u14 14),Z2797,Z3880⟩,⟨Z921,Z1782,(R u63 (R u57 Z3117 57) 63),(R Z3997 u107 107)⟩,⟨(R u85 Z1103 85),(R u100 Z2043 100),Z3434,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4135 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1159 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3525⟩,⟨Z335,(R Z1340 u122 122),Z2674,Z3762⟩,⟨(R u78 Z718 78),(R (R Z1574 u15 15) u27 27),Z2851,Z3914⟩,⟨(R u91 Z971 91),(R u37 (R Z1888 u5 5) 37),(R Z3206 u122 122),(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4159,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1199,Z2340,Z3613⟩,⟨(R u65 Z437 65),(R u124 (R u91 Z1424 91) 124),(R u100 Z2692 100),Z3816⟩,⟨Z796,(R (R Z1631 u28 28) u64 64),Z2905,(R Z3935 u76 76)⟩,⟨Z1019,(R u101 Z1934 101),Z3321,Z4043⟩⟩,⟨⟨(R u1 Z103 1),Z1224,(R (R Z2461 u44 44) u64 64),Z3663⟩,⟨(R Z480 u14 14),(R u85 Z1493 85),Z2768,Z3840⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),(R u121 Z2942 121),(R Z3979 u15 15)⟩,⟨(R u85 Z1065 85),(R u101 Z1995 101),Z3359,(R Z4081 u106 106)⟩⟩,⟨⟨(R Z164 u36 36),(R u121 (R u91 Z1277 91) 121),(R Z2593 u122 122),Z3716⟩,⟨Z576,(R u78 Z1532 78),Z2801,Z3884⟩,⟨Z925,(R Z1788 u36 36),(R u121 Z3150 121),Z4001⟩,⟨(R u85 Z1108 85),(R u100 Z2056 100),Z3441,(R (R Z4115 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1171 85),(R u37 Z2284 37),Z3559⟩,⟨Z379,(R u91 Z1375 91),(R u124 Z2678 124),Z3776⟩,⟨(R u78 Z722 78),(R u91 Z1585 91),Z2862,(R Z3921 u76 76)⟩,⟨Z985,(R u101 Z1892 101),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4027⟩⟩,⟨⟨(R u65 Z64 65),Z1205,(R Z2352 u14 14),Z3617⟩,⟨(R u65 Z446 65),(R u124 Z1433 124),(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨(R u78 Z806 78),Z1647,Z2910,(R Z3963 u15 15)⟩,⟨Z1039,(R u101 Z1939 101),Z3326,Z4048⟩⟩,⟨⟨(R u65 Z126 65),Z1228,Z2537,Z3670⟩,⟨(R (R Z509 u76 76) u106 106),Z1504,Z2777,Z3868⟩,⟨Z897,Z1729,(R u124 (R u108 Z3095 108) 124),Z3984⟩,⟨(R u85 Z1073 85),(R u101 Z2000 101),Z3412,(R Z4085 u112 112)⟩⟩,⟨⟨Z179,Z1305,(R (R Z2615 u52 52) u59 59),Z3722⟩,⟨(R (R Z590 u28 28) u44 44),(R u78 Z1538 78),Z2806,Z3898⟩,⟨Z930,(R u100 Z1845 100),Z3178,Z4005⟩,⟨Z1128,(R u57 Z2074 57),Z3506,(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1189,(R u101 Z2316 101),Z3568⟩,⟨Z403,(R u91 Z1384 91),(R u100 Z2683 100),Z3783⟩,⟨Z762,(R Z1603 u127 127),(R (R Z2881 u52 52) u64 64),(R Z3926 u76 76)⟩,⟨Z995,(R u101 Z1898 101),(R u124 Z3301 124),Z4032⟩⟩,⟨⟨(R u65 Z70 65),Z1216,(R u78 Z2365 78),Z3632⟩,⟨Z459,(R u21 Z1455 21),(R u101 (R u85 Z2742 85) 101),Z3828⟩,⟨Z830,Z1655,(R u57 Z2925 57),(R (R Z3970 u15 15) u106 106)⟩,⟨(R u21 Z1050 21),Z1958,Z3333,(R Z4069 u107 107)⟩⟩,⟨⟨Z139,Z1235,Z2560,Z3694⟩,⟨(R (R Z533 u15 15) u27 27),Z1515,Z2792,Z3876⟩,⟨Z901,(R u100 Z1750 100),Z3105,Z3991⟩,⟨(R u21 Z1078 21),Z2025,Z3428,Z4092⟩⟩,⟨⟨Z247,(R (R Z1314 u28 28) u58 58),Z2630,Z3746⟩,⟨(R u78 Z647 78),(R u78 Z1543 78),(R u63 Z2814 63),Z3905⟩,⟨Z936,(R u108 (R u100 Z1855 100) 108),(R Z3182 u64 64),Z4009⟩,⟨(R u21 Z1133 21),(R (R Z2112 u106 106) u107 107),Z3512,(R Z4125 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4131 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),Z3521⟩,⟨(R u78 Z293 78),(R Z1337 u122 122),(R Z2644 u123 123),Z3759⟩,⟨(R u78 Z703 78),Z1553,Z2838,Z3911⟩,⟨(R Z962 u27 27),(R u37 Z1875 37),Z3194,Z4019⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1195,Z2330,Z3608⟩,⟨(R u1 Z421 1),(R (R u91 Z1393 91) u123 123),(R u100 Z2689 100),Z3791⟩,⟨Z777,(R Z1627 u28 28),Z2887,(R Z3932 u76 76)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1910 37),Z3318,(R Z4040 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),Z1221,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3649⟩,⟨Z474,(R u85 Z1487 85),Z2765,Z3833⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),(R u121 Z2939 121),(R Z3975 u15 15)⟩,⟨(R u85 Z1061 85),(R u101 Z1986 101),Z3351,Z4074⟩⟩,⟨⟨Z155,(R u121 Z1268 121),(R Z2588 u122 122),Z3712⟩,⟨Z566,Z1527,Z2798,Z3881⟩,⟨Z922,Z1783,(R u63 (R u57 Z3118 57) 63),(R Z3998 u107 107)⟩,⟨(R u85 Z1104 85),(R u100 Z2044 100),Z3436,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4136 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),Z3543⟩,⟨Z346,(R u91 Z1369 91),(R u124 Z2675 124),Z3763⟩,⟨(R u78 Z719 78),(R u91 Z1580 91),(R Z2856 u127 127),Z3916⟩,⟨Z972,(R u101 Z1889 101),(R Z3207 u122 122),(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4163,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1200,Z2341,Z3614⟩,⟨(R u65 Z440 65),(R u91 Z1425 91),(R u124 (R u100 Z2693 100) 124),Z3817⟩,⟨Z797,(R (R Z1632 u28 28) u64 64),Z2906,(R Z3936 u76 76)⟩,⟨Z1022,(R u101 Z1936 101),Z3322,Z4044⟩⟩,⟨⟨(R u1 Z104 1),Z1225,Z2488,Z3665⟩,⟨(R Z484 u14 14),Z1496,Z2770,Z3854⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),(R u121 Z2943 121),Z3981⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),Z3394,(R Z4082 u106 106)⟩⟩,⟨⟨Z173,Z1288,Z2594,Z3718⟩,⟨(R Z587 u44 44),Z1533,Z2802,Z3885⟩,⟨Z927,(R u100 Z1797 100),(R Z3155 u127 127),Z4002⟩,⟨(R u85 Z1109 85),Z2064,Z3472,(R Z4116 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R u37 Z2285 37),Z3563⟩,⟨Z400,(R u91 Z1378 91),(R u100 Z2679 100),Z3778⟩,⟨(R u78 Z723 78),Z1587,Z2863,(R Z3922 u76 76)⟩,⟨Z989,(R u101 Z1894 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4028⟩⟩,⟨⟨(R u65 Z66 65),Z1213,(R Z2353 u14 14),Z3618⟩,⟨(R u65 Z447 65),(R u124 Z1435 124),(R u37 (R u21 Z2719 21) 37),Z3825⟩,⟨Z811,Z1650,Z2911,(R Z3964 u15 15)⟩,⟨Z1040,(R u101 Z1940 101),Z3327,Z4065⟩⟩,⟨⟨(R u65 Z128 65),Z1229,Z2541,Z3689⟩,⟨Z512,Z1507,Z2778,Z3873⟩,⟨Z898,Z1732,(R u124 Z3096 124),Z3987⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,Z3417,(R Z4086 u112 112)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1310 u28 28) u58 58),(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨(R (R Z591 u28 28) u44 44),Z1539,(R u63 Z2811 63),Z3899⟩,⟨Z932,(R u108 (R u100 Z1846 100) 108),(R (R Z3179 u58 58) u64 64),Z4006⟩,⟨Z1129,(R u57 Z2076 57),Z3508,(R Z4120 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1190,(R u101 Z2317 101),Z3569⟩,⟨Z404,(R (R u91 Z1389 91) u123 123),(R u124 Z2684 124),Z3784⟩,⟨Z771,Z1606,(R Z2882 u52 52),(R Z3927 u76 76)⟩,⟨(R Z1010 u28 28),(R u101 Z1901 101),(R u124 Z3303 124),Z4035⟩⟩,⟨⟨(R u65 Z71 65),Z1217,(R u78 Z2375 78),Z3635⟩,⟨Z462,(R u21 Z1458 21),(R u101 (R u85 Z2745 85) 101),Z3829⟩,⟨(R u21 (R u1 Z836 1) 21),Z1657,(R u57 Z2926 57),(R (R Z3971 u15 15) u107 107)⟩,⟨(R u21 Z1052 21),(R u37 Z1959 37),Z3335,(R Z4070 u112 112)⟩⟩,⟨⟨Z141,(R u57 Z1242 57),(R (R Z2562 u52 52) u58 58),Z3696⟩,⟨(R (R Z538 u15 15) u27 27),Z1518,Z2793,Z3877⟩,⟨Z902,(R u100 Z1754 100),(R u63 (R u57 Z3106 57) 63),Z3992⟩,⟨(R u21 Z1080 21),Z2031,Z3430,Z4093⟩⟩,⟨⟨(R u78 Z284 78),Z1325,Z2636,Z3747⟩,⟨(R u78 Z648 78),Z1544,(R u63 Z2815 63),(R Z3907 u106 106)⟩,⟨Z943,(R u108 (R u100 Z1859 100) 108),(R (R Z3184 u58 58) u64 64),Z4010⟩,⟨(R u21 Z1140 21),Z2122,Z3514,(R Z4126 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4133 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),Z3522⟩,⟨Z331,(R Z1338 u122 122),(R Z2645 u123 123),Z3760⟩,⟨(R u78 Z705 78),(R u63 Z1557 63),Z2839,Z3912⟩,⟨(R u91 Z967 91),(R u37 Z1878 37),Z3204,Z4020⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4155,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1196,Z2332,Z3610⟩,⟨Z429,(R u91 Z1421 91),(R u124 (R u100 Z2690 100) 124),Z3792⟩,⟨Z794,(R (R Z1628 u28 28) u64 64),Z2894,(R Z3933 u76 76)⟩,⟨Z1016,(R u37 Z1911 37),Z3319,(R Z4041 u112 112)⟩⟩,⟨⟨(R u1 Z92 1),Z1222,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3651⟩,⟨Z475,(R u85 Z1488 85),Z2766,Z3835⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),(R u121 Z2940 121),(R Z3976 u15 15)⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),Z3352,Z4075⟩⟩,⟨⟨Z158,(R u121 Z1271 121),(R Z2589 u122 122),Z3713⟩,⟨Z567,(R u78 Z1529 78),Z2799,Z3882⟩,⟨Z923,Z1785,(R u121 Z3137 121),(R Z3999 u112 112)⟩,⟨(R u85 Z1106 85),(R u100 Z2050 100),Z3437,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4137 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3546⟩,⟨(R Z349 u69 69),(R u91 Z1372 91),(R u100 Z2676 100),Z3764⟩,⟨(R u78 Z720 78),Z1582,(R Z2858 u127 127),(R (R Z3919 u15 15) u76 76)⟩,⟨(R u91 Z980 91),(R u101 Z1890 101),(R Z3209 u122 122),(R Z4025 u112 112)⟩⟩,⟨⟨(R u1 Z45 1),Z1201,Z2343,Z3615⟩,⟨(R u65 Z441 65),(R u124 (R u91 Z1427 91) 124),Z2700,Z3818⟩,⟨(R (R Z801 u14 14) u15 15),Z1641,Z2907,(R Z3938 u76 76)⟩,⟨Z1036,(R u101 Z1937 101),Z3323,Z4045⟩⟩,⟨⟨(R u65 Z116 65),Z1226,(R u57 Z2490 57),Z3666⟩,⟨(R u78 Z491 78),Z1500,Z2771,Z3861⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),(R u121 Z2944 121),Z3982⟩,⟨(R u85 Z1068 85),(R u101 Z1997 101),Z3403,(R Z4083 u107 107)⟩⟩,⟨⟨(R u100 Z174 100),Z1293,Z2606,Z3719⟩,⟨(R (R Z588 u28 28) u44 44),(R u78 Z1536 78),Z2803,Z3886⟩,⟨Z928,(R u100 Z1801 100),Z3158,Z4003⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),Z3500,(R Z4117 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1187,(R u101 Z2304 101),Z3564⟩,⟨Z401,(R u91 Z1379 91),(R u124 (R u100 Z2681 100) 124),Z3780⟩,⟨Z756,(R u91 Z1591 91),Z2875,(R Z3923 u76 76)⟩,⟨Z990,(R u101 Z1895 101),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4029⟩⟩,⟨⟨(R u65 Z67 65),Z1214,(R Z2354 u14 14),Z3619⟩,⟨(R u65 Z450 65),(R u124 Z1438 124),(R u37 (R u21 Z2720 21) 37),Z3826⟩,⟨(R u78 Z817 78),Z1653,(R u57 Z2923 57),(R Z3966 u15 15)⟩,⟨Z1041,(R u101 Z1941 101),Z3328,Z4066⟩⟩,⟨⟨(R u65 Z129 65),Z1230,Z2547,Z3690⟩,⟨Z516,Z1511,Z2790,Z3874⟩,⟨Z899,(R Z1734 u36 36),(R u124 (R u108 Z3097 108) 124),Z3988⟩,⟨Z1076,Z2019,Z3424,Z4087⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1311 u28 28) u58 58),(R (R Z2618 u52 52) u59 59),Z3742⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1540 78),Z2812,Z3901⟩,⟨Z933,(R u108 (R u100 Z1849 100) 108),(R (R Z3180 u58 58) u64 64),Z4007⟩,⟨(R u21 Z1130 21),(R u57 Z2080 57),Z3509,(R Z4122 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,(R u101 Z2320 101),Z3570⟩,⟨Z405,(R (R u91 Z1390 91) u123 123),Z2686,Z3786⟩,⟨Z773,Z1608,(R Z2883 u64 64),(R (R Z3929 u76 76) u106 106)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u124 Z3308 124),Z4036⟩⟩,⟨⟨Z87,Z1218,(R (R Z2376 u106 106) u112 112),Z3639⟩,⟨Z463,(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨(R u21 (R u1 Z842 1) 21),Z1658,(R u57 Z2927 57),(R (R Z3972 u15 15) u112 112)⟩,⟨(R u21 Z1057 21),(R u37 Z1961 37),Z3337,Z4071⟩⟩,⟨⟨Z146,(R u57 Z1245 57),(R (R Z2563 u52 52) u58 58),Z3707⟩,⟨(R u91 Z550 91),(R Z1521 u14 14),Z2794,Z3878⟩,⟨Z903,(R Z1763 u106 106),(R u57 Z3111 57),(R Z3995 u106 106)⟩,⟨(R u21 Z1081 21),(R Z2033 u36 36),Z3432,Z4094⟩⟩,⟨⟨(R u78 Z287 78),Z1328,Z2639,Z3749⟩,⟨(R u78 Z651 78),(R u78 Z1545 78),(R u63 Z2823 63),(R Z3908 u107 107)⟩,⟨Z946,(R u108 (R u100 Z1862 100) 108),Z3186,Z4013⟩,⟨(R u21 Z1142 21),Z2135,Z3515,(R Z4127 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4134 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1158 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3524⟩,⟨Z334,(R Z1339 u122 122),(R Z2646 u123 123),Z3761⟩,⟨(R u78 Z710 78),(R u63 Z1562 63),Z2842,Z3913⟩,⟨(R u91 Z970 91),(R u37 Z1879 37),(R Z3205 u122 122),Z4021⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1197,Z2335,Z3612⟩,⟨(R u65 Z434 65),(R u91 Z1422 91),(R u124 Z2691 124),Z3810⟩,⟨Z795,(R (R Z1629 u28 28) u64 64),Z2900,(R Z3934 u76 76)⟩,⟨Z1018,(R u37 Z1913 37),Z3320,Z4042⟩⟩,⟨⟨(R u1 Z102 1),Z1223,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3661⟩,⟨Z479,(R u85 Z1490 85),Z2767,Z3837⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121),(R Z3977 u15 15)⟩,⟨(R u85 Z1064 85),(R u101 Z1988 101),Z3357,Z4077⟩⟩,⟨⟨(R Z163 u36 36),(R u121 (R u91 Z1274 91) 121),(R Z2591 u122 122),Z3715⟩,⟨Z570,Z1530,Z2800,Z3883⟩,⟨Z924,(R Z1787 u36 36),(R u121 Z3138 121),(R Z4000 u112 112)⟩,⟨(R u85 Z1107 85),Z2053,Z3439,(R (R Z4114 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4139 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1170 85),(R u37 Z2281 37),Z3557⟩,⟨(R Z352 u69 69),(R u91 Z1373 91),Z2677,Z3775⟩,⟨(R u78 Z721 78),(R u91 Z1584 91),Z2859,(R Z3920 u76 76)⟩,⟨(R u91 Z982 91),(R u101 Z1891 101),(R Z3210 u122 122),Z4026⟩⟩,⟨⟨(R u65 Z63 65),Z1202,Z2346,Z3616⟩,⟨(R u65 Z443 65),(R u124 (R u91 Z1429 91) 124),(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨(R u78 Z805 78),Z1642,Z2908,(R Z3961 u15 15)⟩,⟨Z1037,(R u101 Z1938 101),Z3325,Z4046⟩⟩,⟨⟨(R u65 Z117 65),Z1227,(R u121 Z2516 121),Z3668⟩,⟨(R u78 Z502 78),Z1501,Z2776,Z3866⟩,⟨Z896,Z1712,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3983⟩,⟨(R u85 Z1069 85),(R u101 Z1998 101),Z3410,(R Z4084 u107 107)⟩⟩,⟨⟨(R u100 Z177 100),Z1294,Z2613,Z3721⟩,⟨(R (R Z589 u28 28) u44 44),Z1537,Z2804,(R Z3895 u76 76)⟩,⟨Z929,(R Z1817 u107 107),Z3166,Z4004⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),Z3501,(R Z4118 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1188,(R u101 Z2313 101),Z3566⟩,⟨Z402,(R u91 Z1381 91),(R u124 Z2682 124),Z3782⟩,⟨Z761,(R u91 Z1596 91),(R (R Z2880 u52 52) u64 64),(R Z3925 u76 76)⟩,⟨Z992,(R u101 Z1896 101),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4030⟩⟩,⟨⟨(R u65 Z69 65),Z1215,(R Z2355 u14 14),Z3620⟩,⟨Z455,(R u21 Z1449 21),(R u101 (R u85 Z2736 85) 101),Z3827⟩,⟨(R (R Z828 u76 76) u112 112),Z1654,(R u57 Z2924 57),(R Z3967 u15 15)⟩,⟨(R u21 Z1044 21),Z1957,Z3331,(R Z4068 u106 106)⟩⟩,⟨⟨(R u65 Z130 65),Z1232,Z2551,Z3691⟩,⟨Z521,Z1513,Z2791,Z3875⟩,⟨Z900,(R Z1735 u36 36),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z3989⟩,⟨(R u21 Z1077 21),Z2020,Z3427,Z4088⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1312 u28 28) u58 58),(R (R Z2619 u52 52) u59 59),Z3743⟩,⟨(R u78 Z645 78),(R u78 Z1542 78),Z2813,Z3903⟩,⟨Z934,(R u108 (R u100 Z1853 100) 108),(R (R Z3181 u58 58) u64 64),Z4008⟩,⟨(R u21 Z1131 21),(R u121 Z2109 121),Z3510,(R (R Z4124 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4150,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1193,Z2325,Z3598⟩,⟨Z406,(R (R u91 Z1391 91) u123 123),(R u124 (R u100 Z2687 100) 124),Z3787⟩,⟨Z775,Z1609,(R (R Z2884 u52 52) u64 64),(R (R Z3930 u76 76) u107 107)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1907 37),(R (R Z3314 u112 112) u127 127),Z4037⟩⟩,⟨⟨Z88,Z1219,(R (R (R Z2429 u107 107) u112 112) u127 127),Z3641⟩,⟨Z469,(R u85 Z1481 85),Z2753,Z3831⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),(R Z3973 u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z3339,Z4072⟩⟩,⟨⟨Z149,(R Z1256 u27 27),(R (R Z2565 u52 52) u58 58),Z3708⟩,⟨(R u91 Z555 91),(R Z1524 u14 14),Z2796,Z3879⟩,⟨Z920,Z1765,(R u57 Z3112 57),(R Z3996 u106 106)⟩,⟨(R u21 Z1085 21),(R Z2034 u36 36),Z3433,Z4095⟩⟩,⟨⟨(R u78 Z288 78),Z1331,(R Z2641 u123 123),Z3756⟩,⟨Z656,(R u78 Z1546 78),(R u63 Z2824 63),(R Z3909 u112 112)⟩,⟨(R Z957 u27 27),(R u100 Z1867 100),Z3192,Z4014⟩,⟨(R u21 Z1144 21),(R (R Z2138 u44 44) u58 58),Z3517,(R Z4128 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
