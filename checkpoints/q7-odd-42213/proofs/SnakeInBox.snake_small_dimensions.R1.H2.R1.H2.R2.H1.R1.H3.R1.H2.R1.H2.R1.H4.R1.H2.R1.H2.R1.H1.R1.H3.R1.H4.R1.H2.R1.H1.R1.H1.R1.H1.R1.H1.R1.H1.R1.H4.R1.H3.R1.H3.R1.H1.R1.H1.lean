import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s2678450 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 846776247694688404) (lf 128108541542568) (lf 141838207991812)) (node (lf 7748434236364146507923) (lf 1153027620231053472) (lf 17249050849) (lf 7748434236364146507923)) (node (lf 990895282853200020) (lf 1728595) (lf 3260747) (lf 990895282853200020)) (node (lf 163831125229612) (lf 139103053717709) (lf 126454038577176) (lf 163831125229612))) (node (node (lf 7231862348606289805445) (lf 35738222026805) (lf 1007715) (lf 7231862348606289805445)) (node (lf 12147957909) (lf 6912925767) (lf 3383707) (lf 12147957909)) (node (lf 10805780625) (lf 1531274456545656852) (lf 3244381) (lf 10805780625)) (node (lf 15906218125) (lf 6376054863) (lf 1572928) (lf 15906218125))) (node (node (lf 22541666164741) (lf 12953559213) (lf 2097368) (lf 22541666164741)) (node (lf 5838659591) (lf 1794255) (lf 3326247) (lf 5838659591)) (node (lf 99517145063557) (lf 972895731106496662) (lf 3424615) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 1859683) (lf 1884262) (lf 8781505959783715618958))) (node (node (lf 11610988677) (lf 12953575599) (lf 1711436586065559612) (lf 11610988677)) (node (lf 119307817394327) (lf 7449747535) (lf 3178813) (lf 119307817394327)) (node (lf 15503532199) (lf 1810525) (lf 3416479) (lf 15503532199)) (node (lf 12550840499) (lf 1892455) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 9798992004) (lf 12752142486) (lf 1639370194458083372) (lf 9798992004)) (node (lf 46732801122323) (lf 6778626117) (lf 3227907) (lf 46732801122323)) (node (lf 10551960982613844508694) (lf 6107619411) (lf 3391829) (lf 10551960982613844508694)) (node (lf 3288703013) (lf 1826911) (lf 123156577386536) (lf 3288703013))) (node (node (lf 2617434119) (lf 68723839311925) (lf 811059) (lf 2617434119)) (node (lf 117110136316053) (lf 127008023109831) (lf 3408153) (lf 117110136316053)) (node (lf 15101075617) (lf 972894631594852500) (lf 3375457) (lf 15101075617)) (node (lf 3288719375) (lf 123160269373646) (lf 1736788) (lf 3288719375))) (node (node (lf 2751602697) (lf 139100905971885) (lf 1024123) (lf 2751602697)) (node (lf 118207768879239) (lf 7315529805) (lf 3457321) (lf 118207768879239)) (node (lf 125905692565637) (lf 14564384981) (lf 3342701) (lf 125905692565637)) (node (lf 35737416572945) (lf 1603340847750594628) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 44531361898505) (lf 1441187619047702576) (lf 141304224768189) (lf 44531361898505)) (node (lf 720660063086346376) (lf 14027448519) (lf 3440961) (lf 720660063086346376)) (node (lf 1035923583082487942) (lf 53332555767885) (lf 3359103) (lf 1035923583082487942)) (node (lf 1482805) (lf 128108608413863) (lf 1482805) (lf 1482805)))) (node (node (node (lf 11074084997) (lf 4228358203) (lf 130307430383788) (lf 11074084997)) (node (lf 46732801122309) (lf 125908377247941) (lf 3326211) (lf 46732801122309)) (node (lf 4362346521) (lf 14295916691) (lf 3539285) (lf 4362346521)) (node (lf 7315365933) (lf 53332690001999) (lf 125356405981236) (lf 7315365933))) (node (node (lf 13355786375) (lf 106115557187765) (lf 2056403) (lf 13355786375)) (node (lf 117110136283269) (lf 5436399685) (lf 3522841) (lf 117110136283269)) (node (lf 24741763391493) (lf 1540282755446358086) (lf 3514795) (lf 24741763391493)) (node (lf 7449600047) (lf 12986944728738600452128) (lf 1753174) (lf 7449600047))) (node (node (lf 84122371432581) (lf 4362592315) (lf 1007675) (lf 84122371432581)) (node (lf 963853893275631750) (lf 14832771277) (lf 3309867) (lf 963853893275631750)) (node (lf 1026919682631049348) (lf 14564384921) (lf 3482023) (lf 1026919682631049348)) (node (lf 106114751766697) (lf 130307766132933) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 7674638256168252850316) (lf 1441187618913386528) (lf 1153060609606779068) (lf 7674638256168252850316)) (node (lf 972865490711117960) (lf 13893165199) (lf 3375433) (lf 972865490711117960)) (node (lf 1333091880732508168) (lf 12839492374438441861196) (lf 3506559) (lf 1333091880732508168)) (node (lf 1387141674136125460) (lf 1071984270166999206) (lf 1387141674136125460) (lf 1387141674136125460)))) (node (node (node (lf 13221601413) (lf 12819325083) (lf 7449927727) (lf 13221601413)) (node (lf 12147925139) (lf 116561924366468) (lf 3449251) (lf 12147925139)) (node (lf 6510092321) (lf 1744981) (lf 3473751) (lf 6510092321)) (node (lf 12684992677) (lf 6510338127) (lf 117660629778496) (lf 12684992677))) (node (node (lf 1122313) (lf 16980091067) (lf 1728691) (lf 1122313)) (node (lf 1677910023) (lf 180325276221448) (lf 3522847) (lf 1677910023)) (node (lf 55528894341157) (lf 119311441748167) (lf 3457381) (lf 55528894341157)) (node (lf 11879702671) (lf 141302345490593) (lf 1835104) (lf 11879702671))) (node (node (lf 684626317392527492) (lf 532543) (lf 2072701) (lf 684626317392527492)) (node (lf 1261021641035644936) (lf 13758931085) (lf 3391797) (lf 1261021641035644936)) (node (lf 1324083581899038726) (lf 15101272217) (lf 3187075) (lf 1324083581899038726)) (node (lf 1466419) (lf 1062977070778040516) (lf 1466419) (lf 1466419))) (node (node (lf 14161191059) (lf 141300197728417) (lf 210014909087806) (lf 14161191059)) (node (lf 12684894357) (lf 6510223439) (lf 3539273) (lf 12684894357)) (node (lf 1044931881915957412) (lf 123709890928845) (lf 98966247473176) (lf 1044931881915957412)) (node (lf 103915996881045) (lf 15638257893) (lf 103915996881045) (lf 103915996881045))))) (node (node (node (node (lf 1106053) (lf 103366241058964) (lf 1941613) (lf 1106053)) (node (lf 1220629) (lf 1153027620096835744) (lf 17249050817) (lf 1220629)) (node (lf 990895282450497676) (lf 5839167571) (lf 3293515) (lf 990895282450497676)) (node (lf 1433773) (lf 14832804045) (lf 1245208) (lf 1433773))) (node (node (lf 1105927) (lf 68723839311931) (lf 1007699) (lf 1105927)) (node (lf 14295441557) (lf 5839052807) (lf 3293453) (lf 14295441557)) (node (lf 12953329817) (lf 121510599237781) (lf 3277149) (lf 12953329817)) (node (lf 1433647) (lf 778327) (lf 138551351017536) (lf 1433647))) (node (node (lf 1677795333) (lf 139101174472877) (lf 1900760) (lf 1677795333)) (node (lf 10268893331) (lf 14631420108) (lf 3375401) (lf 10268893331)) (node (lf 125906229469349) (lf 999917878962077846) (lf 3457383) (lf 125906229469349)) (node (lf 1450033) (lf 6913040483) (lf 138553901154406) (lf 1450033))) (node (node (lf 9961593105863934074886) (lf 105565935583406) (lf 1711436585126035516) (lf 9961593105863934074886)) (node (lf 119307280507017) (lf 5436465167) (lf 3350935) (lf 119307280507017)) (node (lf 11745419399) (lf 53332555817045) (lf 3441021) (lf 11745419399)) (node (lf 12148170899) (lf 1612349146651181126) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 78582687194285503361908741) (lf 11946737814) (lf 1639378441399271468) (lf 78582687194285503361908741)) (node (lf 29138736029701) (lf 6778691653) (lf 3252619) (lf 29138736029701)) (node (lf 10551960982613844508686) (lf 5839151123) (lf 3424597) (lf 10551960982613844508686)) (node (lf 4094042157) (lf 53332690034775) (lf 125355600674856) (lf 4094042157))) (node (node (lf 4764917767) (lf 68723839311917) (lf 679987) (lf 4764917767)) (node (lf 12147925125) (lf 127008023044231) (lf 3424537) (lf 12147925125)) (node (lf 106113677861009) (lf 990909030104334484) (lf 3408225) (lf 106113677861009)) (node (lf 7449485359) (lf 1843297) (lf 138552693194836) (lf 7449485359))) (node (node (lf 2751668233) (lf 16980091061) (lf 8389615707) (lf 2751668233)) (node (lf 14429659287) (lf 6241755205) (lf 3522857) (lf 14429659287)) (node (lf 125906229436549) (lf 119311441764505) (lf 3211631) (lf 125906229436549)) (node (lf 11215841098488869093392) (lf 1603340847750594596) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 97316510998665) (lf 1441187619047702560) (lf 141304224653533) (lf 97316510998665)) (node (lf 972865490711134356) (lf 16040730831) (lf 3506497) (lf 972865490711134356)) (node (lf 1384489) (lf 68725987057749) (lf 3383707) (lf 1384489)) (node (lf 29140480991253) (lf 127008828350631) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 13221568645) (lf 12819341499) (lf 138554371571884) (lf 13221568645)) (node (lf 10268876947) (lf 125907840311429) (lf 3350935) (lf 10268876947)) (node (lf 6509830169) (lf 14698602707) (lf 3359063) (lf 6509830169)) (node (lf 11879686309) (lf 6510338135) (lf 126455917625396) (lf 11879686309))) (node (node (lf 11208417415) (lf 12953559227) (lf 2056371) (lf 11208417415)) (node (lf 1237015) (lf 180325276237892) (lf 3277083) (lf 1237015)) (node (lf 55528357437477) (lf 1540282755446358038) (lf 3539297) (lf 55528357437477)) (node (lf 7449468943) (lf 1585320401457348640) (lf 138552827412566) (lf 7449468943))) (node (node (lf 92918464454789) (lf 4362592315) (lf 16980599003) (lf 92918464454789)) (node (lf 1253401) (lf 15906513101) (lf 3326251) (lf 1253401)) (node (lf 1368103) (lf 15101272277) (lf 3391859) (lf 1368103)) (node (lf 106114751766673) (lf 130307766132901) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 7674638256168252833928) (lf 141300197744829) (lf 1139548160517701820) (lf 7674638256168252833928)) (node (lf 1270064576834265106) (lf 16040845519) (lf 3408201) (lf 1270064576834265106)) (node (lf 1333091880732491784) (lf 12839492372788973043788) (lf 3539327) (lf 1333091880732491784)) (node (lf 1387137825643986964) (lf 1044962122311188646) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 11074183301) (lf 16845889723) (lf 1648378493358686254) (lf 11074183301)) (node (lf 14295408787) (lf 125358017388676) (lf 3482023) (lf 14295408787)) (node (lf 53328528744465) (lf 1531274456545771588) (lf 3490135) (lf 53328528744465)) (node (lf 11611185293) (lf 794719) (lf 123158187999296) (lf 11611185293))) (node (node (lf 22541666164743) (lf 106115557138605) (lf 137454121795762) (lf 22541666164743)) (node (lf 5838675991) (lf 181425459019852) (lf 3227941) (lf 5838675991)) (node (lf 55528894275589) (lf 119311441649815) (lf 3506533) (lf 55528894275589)) (node (lf 12819226791) (lf 141302345474265) (lf 138553498501216) (lf 12819226791))) (node (node (lf 1207006484530069517) (lf 516155) (lf 68727732019293) (lf 1207006484530069517)) (node (lf 1261025489527685128) (lf 15906611405) (lf 3424565) (lf 1261025489527685128)) (node (lf 1324114368627269638) (lf 1008925627905638552) (lf 3219847) (lf 1324114368627269638)) (node (lf 3959857203) (lf 1062977070778040484) (lf 3959857203) (lf 3959857203))) (node (node (lf 10403111059) (lf 869299194305052832) (lf 210014908956734) (lf 10403111059)) (node (lf 14832607373) (lf 6510223437) (lf 3162443) (lf 14832607373)) (node (lf 1044928033423917192) (lf 139103322218709) (lf 117657945423896) (lf 1044928033423917192)) (node (lf 103366241173668) (lf 128108608659625) (lf 103366241173668) (lf 103366241173668))))) (node (node (node (node (lf 1204357) (lf 12013854871) (lf 68726792429645) (lf 1204357)) (node (lf 29138736029715) (lf 1613893) (lf 17248821441) (lf 29138736029715)) (node (lf 990895282853150860) (lf 6107603027) (lf 3342667) (lf 990895282853150860)) (node (lf 1532077) (lf 16980353237) (lf 138548666662936) (lf 1532077))) (node (node (lf 4764803079) (lf 68723570860085) (lf 1007667) (lf 4764803079)) (node (lf 99516071190661) (lf 6912794631) (lf 3326223) (lf 99516071190661)) (node (lf 15100813465) (lf 990910679573217476) (lf 3293533) (lf 15100813465)) (node (lf 3288719399) (lf 123710025195735) (lf 123159530176596) (lf 3288719399))) (node (node (lf 2751537157) (lf 16980123837) (lf 17181769944) (lf 2751537157)) (node (lf 118207768879251) (lf 5436448837) (lf 3408169) (lf 118207768879251)) (node (lf 125905424130181) (lf 999917328870719638) (lf 3244397) (lf 125905424130181)) (node (lf 35737416622121) (lf 15504023779) (lf 2064508) (lf 35737416622121))) (node (node (lf 96216999387271) (lf 1581121) (lf 141304224768237) (lf 96216999387271)) (node (lf 119307817394325) (lf 7449731143) (lf 3375425) (lf 119307817394325)) (node (lf 15503581351) (lf 68725987057755) (lf 3506557) (lf 15503581351)) (node (lf 1532083) (lf 1612349146651181094) (lf 1532083) (lf 1532083)))) (node (node (node (lf 9463472261) (lf 12752044182) (lf 139104127590605) (lf 9463472261)) (node (lf 46730922074117) (lf 5704818693) (lf 3260675) (lf 46730922074117)) (node (lf 10551960982613844475918) (lf 14430150867) (lf 3473749) (lf 10551960982613844475918)) (node (lf 7315267629) (lf 6510338139) (lf 1376296) (lf 7315267629))) (node (node (lf 10134560903) (lf 68723570810925) (lf 1666398938913718322) (lf 10134560903)) (node (lf 14295408773) (lf 117661570228358) (lf 3473689) (lf 14295408773)) (node (lf 1351717) (lf 990910679573102740) (lf 3440993) (lf 1351717)) (node (lf 4228243495) (lf 53332689952801) (lf 123159664394326) (lf 4228243495))) (node (node (lf 84122371432583) (lf 16980091053) (lf 8389615675) (lf 84122371432583)) (node (lf 14429642899) (lf 7315497029) (lf 3162411) (lf 14429642899)) (node (lf 810742502202318980) (lf 15101272279) (lf 3285391) (lf 810742502202318980)) (node (lf 106114751783081) (lf 1603336999258325028) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 97317584773257) (lf 11806208975238779502624) (lf 1153060609606910172) (lf 97317584773257)) (node (lf 972861642219094152) (lf 14966972615) (lf 3522881) (lf 972861642219094152)) (node (lf 22542605918217) (lf 68725987057741) (lf 3408255) (lf 22542605918217)) (node (lf 33538661720085) (lf 131407143297191) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 10000375941) (lf 12685107355) (lf 1957999) (lf 10000375941)) (node (lf 99516071190675) (lf 125908377182341) (lf 3375365) (lf 99516071190675)) (node (lf 4362346513) (lf 14430134419) (lf 3408215) (lf 4362346513)) (node (lf 12685025453) (lf 6510338135) (lf 1474612) (lf 12685025453))) (node (node (lf 13355901063) (lf 139101174472891) (lf 1859795) (lf 13355901063)) (node (lf 1677910035) (lf 180324605132808) (lf 3326235) (lf 1677910035)) (node (lf 29139809902597) (lf 1540278906820018198) (lf 3375461) (lf 29139809902597)) (node (lf 11879702695) (lf 1585320401457250336) (lf 125359358771296) (lf 11879702695))) (node (node (lf 92919001325701) (lf 4362592303) (lf 16980598971) (lf 92919001325701)) (node (lf 10330320810210796666888) (lf 14832738501) (lf 3326257) (lf 10330320810210796666888)) (node (lf 56628003282983) (lf 123709622493337) (lf 3252619) (lf 56628003282983)) (node (lf 106114751733905) (lf 128108474179749) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1812127763) (lf 141300197744817) (lf 1153060608667254972) (lf 1812127763)) (node (lf 12550627475) (lf 16040714383) (lf 3424585) (lf 12550627475)) (node (lf 128104447402121) (lf 139103053766869) (lf 123154966773776) (lf 128104447402121)) (node (lf 11363464594523139899412) (lf 1071984270166769830) (lf 11363464594523139899412) (lf 11363464594523139899412)))) (node (node (node (lf 13221666949) (lf 16845856923) (lf 131407143362735) (lf 13221666949)) (node (lf 117110136283283) (lf 1630279) (lf 3514795) (lf 117110136283283)) (node (lf 53330676293657) (lf 1531274456545771540) (lf 3539287) (lf 53330676293657)) (node (lf 15906218149) (lf 6376087639) (lf 125357211287616) (lf 15906218149))) (node (node (lf 1677795335) (lf 12953559221) (lf 17181769944) (lf 1677795335)) (node (lf 47830433718279) (lf 1695949) (lf 3227943) (lf 47830433718279)) (node (lf 10773348927599370608644) (lf 999917878962176198) (lf 3539301) (lf 10773348927599370608644)) (node (lf 16040452263) (lf 141302345441441) (lf 1867876) (lf 16040452263))) (node (node (lf 9731940485) (lf 516143) (lf 1711436586065690716) (lf 9731940485)) (node (lf 1261025489527668744) (lf 15906480269) (lf 3506485) (lf 1261025489527668744)) (node (lf 11745435815) (lf 6241869851) (lf 3375485) (lf 11745435815)) (node (lf 3557187603) (lf 1044961022799544484) (lf 3557187603) (lf 3557187603))) (node (node (lf 14161207443) (lf 1153027620231151792) (lf 210014103650366) (lf 14161207443)) (node (lf 846764701211852940) (lf 6510223377) (lf 3195211) (lf 846764701211852940)) (node (lf 1044931881915957384) (lf 15101305045) (lf 123155503644696) (lf 1044931881915957384)) (node (lf 103366241173652) (lf 15638257833) (lf 103366241173652) (lf 103366241173652))))) (node (node (node (node (lf 1204359) (lf 12752142502) (lf 68726792429613) (lf 1204359)) (node (lf 46730922074131) (lf 5704884293) (lf 141304157438144) (lf 46730922074131)) (node (lf 4228128791) (lf 5704933395) (lf 3375445) (lf 4228128791)) (node (lf 12483674284) (lf 9298167940976811344076) (lf 98967321215016) (lf 12483674284))) (node (node (lf 1543626759) (lf 35738221977645) (lf 811091) (lf 1543626759)) (node (lf 117108257235077) (lf 56630687948871) (lf 3375385) (lf 117108257235077)) (node (lf 12953329809) (lf 990910679573217428) (lf 3318163) (lf 12953329809)) (node (lf 4228259887) (lf 123710025162959) (lf 125358553464916) (lf 4228259887))) (node (node (lf 1677860873) (lf 12685058221) (lf 2056315) (lf 1677860873)) (node (lf 10268893319) (lf 6241787981) (lf 3424553) (lf 10268893319)) (node (lf 125906229502117) (lf 123709622509781) (lf 3309933) (lf 125906229502117)) (node (lf 35737416605737) (lf 1876069) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 113261375774854) (lf 35738356260897) (lf 141304224768221) (lf 113261375774854)) (node (lf 119307817394313) (lf 7449731087) (lf 3408193) (lf 119307817394313)) (node (lf 15503515783) (lf 68725718605909) (lf 3539325) (lf 15503515783)) (node (lf 1466515) (lf 1612345298024710182) (lf 1466515) (lf 1466515)))) (node (node (node (lf 10000343173) (lf 104465551376534) (lf 139104127590573) (lf 10000343173)) (node (lf 46732801155093) (lf 55531042086981) (lf 3293443) (lf 46732801155093)) (node (lf 1318945) (lf 14698586323) (lf 3490133) (lf 1318945)) (node (lf 7315234853) (lf 6510338139) (lf 123157382692916) (lf 7315234853))) (node (node (lf 11208302727) (lf 11658900734477227950124) (lf 2056419) (lf 11208302727)) (node (lf 14295670933) (lf 126457663250566) (lf 3490073) (lf 14295670933)) (node (lf 29140078370853) (lf 1761367) (lf 3490145) (lf 29140078370853)) (node (lf 7449468967) (lf 1585320401457348688) (lf 125358687682646) (lf 7449468967))) (node (node (lf 92919001325703) (lf 1564735) (lf 1007707) (lf 92919001325703)) (node (lf 14429642887) (lf 14027432133) (lf 3244331) (lf 14429642887)) (node (lf 1026915284316102788) (lf 123709622509721) (lf 3342703) (lf 1026915284316102788)) (node (lf 106114751783057) (lf 1603340847750348836) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 7674566190327676371080) (lf 1441187619047604256) (lf 1153060609606910140) (lf 7674566190327676371080)) (node (lf 972865490711134344) (lf 16040714439) (lf 3547567) (lf 972865490711134344)) (node (lf 1333088032240467976) (lf 68725718556749) (lf 3441023) (lf 1333088032240467976)) (node (lf 1387141674136125476) (lf 1071984270166999238) (lf 1387141674136125476) (lf 1387141674136125476)))) (node (node (node (lf 11074117765) (lf 16845873339) (lf 7449927759) (lf 11074117765)) (node (lf 117108257235091) (lf 125358554316997) (lf 3416479) (lf 117108257235091)) (node (lf 6509830161) (lf 981902380739747986) (lf 3424599) (lf 6509830161)) (node (lf 15906250925) (lf 6510338127) (lf 116561118134336) (lf 15906250925))) (node (node (lf 13356032135) (lf 12685107381) (lf 1859763) (lf 13356032135)) (node (lf 47830433718291) (lf 180325276237832) (lf 3359007) (lf 47830433718291)) (node (lf 55528894308389) (lf 1540282755446259734) (lf 3391845) (lf 55528894308389)) (node (lf 12819243183) (lf 1585320401323032608) (lf 126458870415456) (lf 12819243183))) (node (node (lf 92919001391241) (lf 4362592303) (lf 138555311210682) (lf 92919001391241)) (node (lf 1261025489527685140) (lf 15906480325) (lf 3375413) (lf 1261025489527685140)) (node (lf 56627600613383) (lf 14564368537) (lf 3449251) (lf 56627600613383)) (node (lf 864788446912544912) (lf 130307497435301) (lf 864788446912544912) (lf 864788446912544912))) (node (node (lf 10134659219) (lf 141300197744801) (lf 210014909087838) (lf 10134659219)) (node (lf 119859250946194) (lf 1712209) (lf 3457353) (lf 119859250946194)) (node (lf 792726454291169416) (lf 14832853205) (lf 1179664) (lf 792726454291169416)) (node (lf 1387141674136010772) (lf 1071983720075411622) (lf 1387141674136010772) (lf 1387141674136010772)))) (node (node (node (lf 13221798021) (lf 1548349) (lf 16040706222) (lf 13221798021)) (node (lf 10268876933) (lf 5839118407) (lf 3547567) (lf 10268876933)) (node (lf 53330676293649) (lf 1531270608053633044) (lf 3178845) (lf 53330676293649)) (node (lf 15906349229) (lf 778331) (lf 126456722931776) (lf 15906349229))) (node (node (lf 2751537159) (lf 139101174472885) (lf 2097384) (lf 2751537159)) (node (lf 5838659603) (lf 1794253) (lf 3309863) (lf 5838659603)) (node (lf 99517413531813) (lf 999917878962176150) (lf 3359079) (lf 99517413531813)) (node (lf 16040583343) (lf 9445746396616225063072) (lf 138553766936676) (lf 16040583343))) (node (node (lf 11611021453) (lf 12953575611) (lf 1711436586065690684) (lf 11611021453)) (node (lf 88520954929301) (lf 6376005711) (lf 3522869) (lf 88520954929301)) (node (lf 11342766215) (lf 14698569883) (lf 3391869) (lf 11342766215)) (node (lf 1482931) (lf 1062975421309026468) (lf 1482931) (lf 1482931))) (node (node (lf 14161240211) (lf 1153027620231151776) (lf 1720442135247568958) (lf 14161240211)) (node (lf 990879889287708812) (lf 123159329751244) (lf 3244363) (lf 990879889287708812)) (node (lf 385069) (lf 16980386013) (lf 125354526933016) (lf 385069)) (node (lf 99517749035156) (lf 15638241449) (lf 99517749035156) (lf 99517749035156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc22e3c2a10661 0x11ca153c2a70722 0x155c29645c9870a 0xecc2e6c4ab0b97) (w 0x17460ef82088b9f 0x174e05581410405 0xcca2eac44908f5 0x108c18d45d78606)) (q (w 0x108c23d45d988ba 0x17762b085368bb7 0x129c2508513066d 0x17861ca85df81b6) (w 0x7c22f1c395066d 0x8f40fe45e5811e 0x17a62b585128bcf 0x15842af45eb89e2))) (q (q (w 0x11742f7c52b0bdb 0xdb42f9c3b30be3 0x10dc1f845f5880a 0x41410a80f68bef) (w 0x17a425340ff81fe 0x17e62158332842b 0x17ee2368431064d 0x222fec3030639)) (q (w 0x15a22ffc095014a 0x11ec2ae86018ad6 0x180e22483a308c2 0x11fa2f1c0bb0bc5) (w 0x15a423e447f8842 0x12042cd46058942 0x12142d146078906 0x141a303c6070b76)))) (q (q (q (w 0xf8a304c5130ad6 0x1584273447f88fe 0x13f62ad84fc8c17 0x15a42adc56b0a51) (w 0xc7a307c3b50c1b 0x15a423d46118c12 0x1462309c4e50942 0xf3230ac5430aa2)) (q (w 0x15842844617884e 0x144a30dc52b0c33 0x1876198855b8ab6 0x14ba302c6050a51) (w 0x187e275852f8a62 0x182c26c4621876a 0x189622484768c47 0x7ca313c5570a15))) (q (q (w 0x18a6287849d09ba 0xeda315c42308ed 0x18b628484970a56 0x11e2317c60f08f5) (w 0x139c13846318892 0x18d62b584e48c67 0x15a425084e504dd 0x18e60e881868c6f)) (q (w 0x140a31dc43308dd 0x60415d84d10a4e 0x18fe0f181fc8c7b 0x2740044641813a) (w 0x191611f84708c87 0x134a323c21f08e1 0xf32269c1810926 0x92c23846498852))))) (q (q (q (q (w 0x193622a81868c97 0x7f2327c385064d 0x64c0c3465183be 0x19562b084d88ca7) (w 0x1432314c629063d 0xf3418f85390aa2 0x19660b083f48caf 0x196e0ef824b03f9)) (q (w 0x18d42b4465d815e 0x197e31b847c8c6b 0x143a316c62d0641 0x100c23a46618a62) (w 0x19962b5853e8cc7 0x82a333c44f08f5 0x109423d46698872 0x19b604980088cd7))) (q (q (w 0x602337c42b063d 0x10940f944d189a2 0x125c2b484d908f6 0x15a627284e70942) (w 0x31c338c0c30011 0x48c12282828ce7 0x190e05886428ceb 0x118233bc09f0cd9)) (q (w 0x182c2af46798892 0x27c078460b84d6 0x131c2ab84e88cf7 0xcc233fc2710cfb) (w 0x128428986818726 0x1a1608c83b28d07 0x106c15d84fd0a95 0x155c28b44fd84ae)))) (q (q (q (w 0x9ba343c56f0a97 0x13d2344c11904b2 0x1a2e29684f58aae 0x1a3e1da868d856e) (w 0x133c348c5550911 0x67420946938002 0x13fa34ac3d907ba 0x1a4615d80010d22)) (q (w 0x10ec104821b08ad 0x17c41d7469783ce 0x17be2f784608be3 0xa5434a4699876e) (w 0x1a760ef81fe8d37 0x13ca341c6830a0d 0x110a34fc5090ac2 0x9340c346a186b6))) (q (q (w 0x4dc1e642398472 0x1a8e306847a849b 0x96408c839b0c5d 0x124624984908c5f) (w 0xc6c249c4270791 0x14de24b85090a6e 0x1a9605580990011 0x146a353c1e50875)) (q (w 0x26431f451b8a62 0x196a2e9c5d30012 0x7940c3463f8132 0x1aae055865a8d53) (w 0xecc23082670ba9 0x1264294855d0ade 0xcc428985170942 0x99e1b584490606)))))) (q (q (q (q (q (w 0x10fa1e7c137079d 0x18741d946ad87d2 0x1abe145859c8c3b 0x188e0f8862304d5) (w 0xeca358c5ef0765 0x1ad62f186b38ab6 0x178a35bc3490879 0x1782250c4a10a26)) (q (w 0x12c22f0c1130176 0x178e06e84b1893e 0xc6a35cc04b056d 0x189c2b146bb8516) (w 0xa1422e83210c4f 0x1af61ed83dd0806 0x143c23084230639 0x137424c849d0ac6))) (q (q (w 0x1224000449d89b6 0x142c18e44898916 0x7c42b1842b0932 0xc72245c49d08c2) (w 0x9f226dc3030d06 0x3720dac1bb036a 0xe6c1d9450f8b9e 0x1a0e02582b48b9f)) (q (w 0x8a424546bf8b0e 0x134c2a7448b811e 0x1b0e166845c8d83 0x1aa60b286a90411) (w 0x2414c82bf0d2d 0x1a5e1ec83db003e 0x131a362c1df03f5 0x86c21d44c78b96)))) (q (q (q (w 0x5940c386a903ca 0x132e24f84ca8b97 0x1632363c265090d 0x1a0c2c5424d849a) (w 0x126c2798539049a 0xc84284850d092e 0x1afa126c595011e 0x1af424b808f09e6)) (q (w 0x172c22e819d0abe 0x110c19d86970806 0xa741808427049a 0x11641f583e9006e) (w 0x9360b083190892 0x110c19d83390d2d 0x13cc341858c8937 0x93418d8509092e))) (q (q (w 0x16f2126c161053a 0xce42e5458b8516 0xf74221819d0676 0x934142858b07b2) (w 0x9361b583eb07d2 0x60224fc49f09bd 0x9342c144df8d26 0x1a4e0a386c4849b)) (q (w 0x172a24dc0370935 0x52c0048315019a 0x1a7234bc3dd028e 0xa141eb83210106) (w 0x158c24c850b0d2e 0xfa401b840308ba 0x934224836b07d6 0xc641f583e90936))))) (q (q (q (q (w 0x12740f8449988b2 0x122c114808f084a 0x126e26781808917 0x13cc2c6858b0d05) (w 0xaea267c509092e 0x162c19044ff89fe 0x174a267c36b099e 0x8c40c3450b847a)) (q (w 0x121c28584ce8463 0xdc1d5829d049a 0x126435684590b06 0x133e11e86508933) (w 0x142e22c83ab090e 0x8de1238237030d 0x20c356850b0499 0x108c23042478932))) (q (q (w 0x125c284855f0636 0x1266025858c849b 0x142e32584330401 0x1a0c27c84cb02dd) (w 0x142433781f28997 0x374254849709b2 0x14260258595011e 0x7f22b1c28507b1)) (q (w 0x6640fe458b8036 0x16f414584ca8ba7 0x5242e544cb8096 0x14240ce85628293) (w 0x142609684cb029a 0x10ec234809903f9 0x524004850903c6 0x16842c6811d0996)))) (q (q (q (w 0xfac01b8153053a 0x1ab4241812d0b06 0xfa422183390676 0x23c0f9414982c2) (w 0x7ec234843a83c7 0x13de2a884f688d3 0x1a7c18f4509895a 0x1a5e241843e8ac7)) (q (w 0x11a2356c40f07b5 0x132c09b859503be 0x16342e586ad0b7a 0xfa40a9829d087e) (w 0xce4221446987d6 0x110c19d84688673 0x5240b083e90672 0x186425441498b06))) (q (q (w 0x11a61b4831a8673 0x52612381490b89 0x12b4123c5510991 0x132e18186808993) (w 0xc641f483ab0d41 0x23c26d41498292 0x99e1c982668d7b 0x78a35fc0b3066d)) (q (w 0x155c25541e3893e 0x35c364c4e90957 0x1b361c9861c8d97 0x94c36046cf86c2) (w 0x11dc23d81b10836 0xed425085288da3 0x5260a485a88943 0x1a9e0c384650d4d))))))) (q (q (q (q (q (q (w 0xf72369c4830b41 0x12c06d46d5852a 0x1b661c983b28daf 0x37236dc0830bcd) (w 0x4dc0b746dd8116 0x1b8621284608dbf 0x125c26c855f03e2 0xe4c02585de892f)) (q (w 0xed226cc5b10b1a 0x36a2afc3370ab6 0x2ec26c45098a12 0xd24089829d0b62) (w 0x5242c183e90886 0xa54196414982c2 0x1b8e1a4844289b3 0x1b9618881e70875))) (q (q (w 0x1b9e1b283090d99 0xecc04185e30a65 0x1ba61ab84428bc7 0xeda375c14907d2) (w 0x30c18b461f8c3e 0x84c10b85d10876 0x1a740fe8199030e 0x16542ff81df02ca)) (q (w 0x110c1a882ad0582 0x5241f583e9006e 0xe1c08046eb8dd6 0xeac22a8217043a) (w 0x1bb609080ea843b 0xfa4377c3510885 0x14403746f18292 0x1ab418b86a68de7)))) (q (q (q (w 0xa6400f800507b6 0xc5c21d4297852e 0x61c0a681e5000a 0xf641ee8465081e) (w 0x3dc36781028d4f 0x16c418180e5021e 0x39c00280210332 0x172c030818501ca)) (q (w 0xaf414b844301c2 0xc5c0b2829d0b8a 0x1bc415682c1000a 0xdc1f483eb0292) (w 0x87403081868043 0x5407482050876 0x79407b400d801a 0x3f408284670876))) (q (q (w 0x3401b82390cee 0xaf400283170042 0xdc15682c10b8a 0xfac0b281490de2) (w 0x5607a8262801b 0xd8436981190d99 0x10c40c2841108e6 0x19dc00a808104c6)) (q (w 0x8242d883030472 0x34339800903ce 0x171424182970d4e 0xb0415e816503d2) (w 0xfac3788037055a 0xfa414e86eb02c2 0xfa421f85a90292 0x360a483e90dd2))))) (q (q (q (q (w 0x106a00ac56b0985 0x89412e82e10d82 0xebc23d84770322 0x14a42b7845d08c2) (w 0x145c2b585570aba 0xdac22484cb0a26 0x18612e841a8043 0xa741f080210b51)) (q (w 0xfa4374839b001a 0xfa437785b10292 0x156c1d7400d8292 0x2062a583308043) (w 0x1652073c1c904e1 0x8ec118400d801a 0x340b2823681eb 0x340a485ff0ca2))) (q (q (w 0x9040c3400d806e 0xa1419641498466 0x87636582708333 0x11ea118c56b0a69) (w 0xf2a119c3a304b2 0x118211dc1f30852 0xe8c19b42418c4e 0xf4c0fd42978542)) (q (w 0xd3422043eb88de 0x10cc0c981fa8837 0xc72233c19708de 0xd4c22042418482) (w 0x60c0c282628987 0xfe41e283f28997 0x1400180d08a2f 0x17fe34f82b88b97)))) (q (q (q (w 0x1b12313c4850835 0xcf22c5c1df0b16 0xd02353c313074a 0xc7a356c0cd062a) (w 0x182418e46c18c2e 0xa141ef46cb8bae 0x1abe357831e8d9f 0x6140f0814f03f5)) (q (w 0xd401b820a8dd7 0x1bd6177841e8de3 0x1bde20b84190c79 0xfc22f5c5eb0569) (w 0xbc07746f9878a 0x3c400881fe8df7 0x9840a446fd814a 0x150a37fc2810506))) (q (q (w 0x5429f45438aa2 0x14fe1d185b2802b 0x16ce1a083e90415 0x3aa29cc5510a71) (w 0x110a2a8c0ef001e 0x10cc0fe470187f2 0x1c160b282068e07 0x16c2383c25f030d)) (q (w 0x8c428947098542 0xa841458335079a 0x6dc32942318786 0x7f410181e10a27) (w 0x124400046538506 0x1c2e0b3820a8923 0x180a386c21304c5 0x52c0ff470f84b2)))))) (q (q (q (q (q (w 0x1c4e0de82068e23 0x77c2e881bb0415 0x1c5e1e183e48e2b 0x1c362e887150e19) (w 0xad22e9c5d303fd 0x7242bb45638ac6 0x13b627784ec8e33 0xf9a38dc57304da)) (q (w 0xcca38ec2a10786 0x1a1e1d182330d0e 0x1c86059871f8892 0x1c8e0ef870d03f9) (w 0x81a392c4850881 0x155c2a047278066 0x90c11a81868a83 0x90e18186ca846b))) (q (q (w 0x3c42abc0130651 0x15bc1d180808d97 0x12e627784b88103 0x8ca1e8c3d108d9) (w 0x96431b44ef8892 0x194c13f463789de 0xa2c2df4653847e 0x179e05085e68e53)) (q (w 0x119a14bc0bb052d 0x123c00044678492 0x62468000891f 0x602005c4950015) (w 0x13ec15d4181899a 0x125628082ba891b 0xaea266c5030575 0x154c21642bb8a0a)))) (q (q (q (w 0x12de2b584b6885b 0x12ba216c5610859 0x15640c044af8a62 0x12362ac848c8303) (w 0x12f225dc5550975 0x153400044bd8aaa 0x12562a684948003 0x1492251c5270945)) (q (w 0x149c24744fb8a4e 0x133629384cc891f 0x12d2252c4e30949 0x138c26044b589c6) (w 0x135627184d48983 0x8ea271c6a90419 0x19240f7423b826e 0x76c26f4501826e))) (q (q (w 0x7c409a850383ba 0x440a7450583ee 0x1402292c1ff0ba6 0xfca280c6550bba) (w 0x67c238452782c2 0xb5c21885318822 0x15362fd8327065a 0x6dc0eb455386f6)) (q (w 0x634166863c83af 0x1222166c3cb079a 0xccc19b830b0546 0x15660af80088aab) (w 0x22298c53108d9 0x74c38345618622 0x15ae141827f039e 0x7ea2fdc0b30681))))) (q (q (q (q (w 0x192637581e10036 0x9fc23381b7030e 0x1a42329c6530506 0xc82354c307060a) (w 0x1bae06e83398672 0x109c101812d0799 0x1c1e190831b0106 0x1c1a395c19d0821)) (q (w 0x1caa383c6190bba 0x19bc0f842db85b6 0x1932337c6550c32 0x65e23a8471032e) (w 0x194a326c3490881 0x6740a74653847e 0x10cc0fd81fd0036 0x61a395c47508e2))) (q (q (w 0x199a0e9c1d3039e 0xe3c1d94667871a 0x604270822e871f 0x8be1b182ba8303) (w 0x199c270c60d0765 0x35a396c363071a 0xe3a397c087016a 0x176c18e438f86c6)) (q (w 0x14ac29486190c02 0x147c1b947318766 0x2c41934733891a 0x1cde02e80728e6b) (w 0xe6c12dc25b08f5 0x2e406d473988a2 0x1804253473b8076 0x15cc25c81088e7b)))) (q (q (q (w 0x1d061b583b68e7f 0x11823a1c25504dd 0x6ac23c444d889a 0x44c2e74745834e) (w 0x102e0c6840a8e8f 0x14da0c5c18b08c5 0x1132147c405051e 0xac1f3444d8446)) (q (w 0x6ac0d2871688c7 0x10404680dc8357 0xa601484628a6f 0x1522231c3c30791) (w 0x102e205871789a6 0x1d26129845108f5 0x11da3a5c40308d9 0x1d361cb83b505c2))) (q (q (w 0x223a7c25304d5 0x88c3a74751803e 0x1d4e17e82b88e9f 0x35a0c5c18d0315) (w 0x13240b94755895e 0x93c23d475781ba 0xb1416485d88eb3 0x13342a38408858b)) (q (w 0x1cec39784de8593 0x13b4258874f0a6e 0x18f22a3c1c7038a 0xe3c22682c505be) (w 0x14cc2b383b70766 0x71c0e285470a22 0x8ac26f42c586d6 0x14dc39d872f04aa)))))))) (q (q (q (q (q (q (q (w 0x12c413782710e9e 0xdac1d9853309da 0x7140e384d085bf 0x8f405786508a8f) (w 0x1a2e34582b88eb7 0x13b4135475d876a 0x1a3634683b68ebf 0x9aa3b0c15707cd)) (q (w 0x1d2431e46138c26 0x1d8e182831a8e93 0x14aa3b2c6c901b9 0xaf41d447078e0e) (w 0xe6c16282de8753 0xca416a829a858b 0x1404e82df864e 0x182e3058678813b))) (q (q (w 0x1b12270c4e10ba9 0x1aae355824b029e 0x1c8c386864904c5 0x1d22324c5d10e2a) (w 0x7140e3870d86c6 0x91c29681710766 0x129c25684ab0c02 0x81c059815301b6)) (q (w 0xbec17c81df0ba2 0x53a0b8c28b0eba 0x12223b3c6c50b16 0x1cee39d872f0a6e) (w 0x1ac23b4c2850569 0x1db61cd876b8892 0x1dbe1cb838d0999 0x1dc61cb838d09fd)))) (q (q (q (w 0xc9419483610bc5 0xc9a2f1c30d0692 0x17ea3b9c30d0692 0x17ee34180db053a) (w 0x1da2264c4c901b5 0xe6c25685e309ee 0xcfc14e80b301b6 0x16a41868349067a)) (q (w 0x1aac26581708ed3 0x5ac2de82c50b8a 0x12c3b481718736 0x2c434e42c58b42) (w 0x16cc06780090ea2 0x77c37184010bc6 0x16a41868349013a 0x196a355c04b02d6))) (q (q (w 0x5c42d047698106 0xb141c4804b0d56 0x18642ee86c082e3 0x4b404180dd0952) (w 0x22162c6c50ca2 0x77c10382730b16 0xcf420082ab001a 0xc341a486e3013a)) (q (w 0x17341da409d82d6 0xa2c162427381ba 0xb1611e804b0b7a 0x2760b8809d0b52) (w 0x274162864d0b51 0x2bc3b9409d82e2 0x13d42fd42c586c2 0xecc299852d0962))))) (q (q (q (q (w 0x12c2f18285058a 0xb161c4830d0692 0x8f41b587070765 0x13d62d485c50516) (w 0xe2416285bd0906 0x13d627a85bc858b 0x80c21982db08dd 0x37404182db83fa)) (q (w 0xd841d985330962 0x12c27a823f0e56 0x2741c482c50c9a 0xeba04ec16b02e2) (w 0x44c04e41718d16 0xb1630d8320813b 0x197a27ac1c90b41 0xc72296c2590736))) (q (q (w 0x11da2c5c3b30c36 0x7f22f1c3b30c1a 0x16c22fdc0af046e 0xbac20f409d813a) (w 0x186e023875285d7 0xf220d5c1ab04dd 0xcf2144c289080a 0xb5c14d468b853a)) (q (w 0xe661cc83b48d57 0xc5a360c22908bd 0xd44220470780fa 0x46c17e83b48e57) (w 0x1dd605081fc8ea7 0xd643bbc4810881 0x1dee29280f08ef3 0xcca3bec0cb01d5)))) (q (q (q (w 0x1e06294877f8bd2 0x1e0e105802f01d9 0xeca3c2c4230665 0x108c35847818f02) (w 0x6f41f681688d63 0x14407843ed806e 0x1e2624184408f0f 0xd023c5c5e90b8d)) (q (w 0xaba3c6c0cb0cd2 0xc541a0833f05da 0x1e4602880ec8f1f 0xc043c9c3610f01) (w 0x3ac01680f08f2b 0x7fc2e9814e8f2f 0x1e6e2f485d68f33 0x361f7800d07e1))) (q (q (w 0x1e762e386090d75 0x1e7e04f805101d1 0x1e861fc83c507b1 0xd02389c1bf0e25) (w 0x59c28b47a3861a 0x77c39385d08f4b 0x14a4211877e8e4f 0xeca317c3b50c5e)) (q (w 0xf1400646a38d46 0xfe421f477f87f2 0x2dc05e84908f4f 0x13fc15d85550f53) (w 0x49c0e982828aab 0xf0c145865683a7 0x1eb61bd84748f57 0x1e8a3d7c0ab0e21)))))) (q (q (q (q (q (w 0x33c32447a3819e 0x1ec614583208c93 0x1e021e5c3c30795 0x1ece1b2838b0612) (w 0x62e115818b04e1 0x13723dac3c50875 0x7419347558eaa 0xce406b47b7864a)) (q (w 0x19ee02a867a8673 0x1ee607480390569 0x14f21ebc3d70655 0xbb41a0453d893e) (w 0xd2419f47bb867e 0xc9c16a83288f7b 0x1efe1fc843c85ab 0xcfa3e0c11104dd))) (q (q (w 0xd243e1c33d006a 0xcc1a047c5861a 0x1f26051864e8f8f 0x9aa1a5c30d0696) (w 0xc4419347cb8222 0xc94218846c8f9b 0x11f2167c2cf05a6 0x28c3b947cf8c1e)) (q (w 0xea615f83a88fa3 0x5ea3e9c24f041d 0x31c3c147d582c2 0x1f5e09280ea8f07) (w 0x1d2a3ecc3570881 0x10b23a5c3c906c2 0xdec19247db83d6 0x1f7e0b0820a8fbb)))) (q (q (q (w 0x3b23f0c0a903fd 0x1e323f1c013003a 0x1a723f2c02f0062 0x77c36d47e78286) (w 0x1fa6114826a8db7 0x18e23f5c09f0011 0x5b415a4639839a 0x10f20b6c71d0542)) (q (w 0x11242f9443d86a6 0x7c0a645f386d6 0xf9c0d781588fdb 0xf14293415987c6) (w 0x77c05781fe835f 0xdac22485e287cf 0x22404884908fdf 0x9361b5824c8fe3))) (q (q (w 0x1fce04783850b51 0xdde1c183770585 0x11821c1c50303e1 0x45c1da4503845a) (w 0xd3c1a147f585fa 0xfec0d7434f8196 0x10bc122846e835f 0x1f5e1ac87d68fef)) (q (w 0xcda118c3030461 0x1fe6150871d0c2a 0x1c7a3fdc0a50e21 0xa842f047fd8606) (w 0xa2c1e645e18096 0x504007817a8fff 0x200605d80d8801f 0xcca37cc1650df1))))) (q (q (q (q (w 0x49c13d462b8c56 0x20163f280ee9007 0xa620ffc43903fd 0xe4c23b480785ae) (w 0xdac2fe48098892 0xfc417782ac9017 0x203e1428328901b 0x81a36cc1130db1)) (q (w 0x87c331481183ca 0xb740d084108cc7 0xb761c284708343 0xdca0ccc0830331) (w 0xc343e44813858e 0x1f963f28008902b 0xb3a3dec30d0f79 0xdbc14742cf85a2))) (q (q (w 0xb46003878e851f 0x18ba296c1190a59 0x189c324462f8726 0x1fc4117831a8c93) (w 0xbec17c803f0d52 0x8be04882b3056a 0x1aa61b183690575 0x11d4285843107ad)) (q (w 0x2bc125838508e2 0xcac00f86aa87af 0x192c28584750862 0x142e1c280af0496) (w 0x412325c7db063d 0x68623a81058342 0xc0c14585ff0635 0x55c01d816e8bff)))) (q (q (q (w 0xc2c05b833482df 0x14f41e6430b8542 0x8542eb453d83e6 0xf5414d421581ae) (w 0xf8a16ac2d5003e 0xf8e1e183d58542 0x1e3e027815f02f5 0xc6a40bc2a10669)) (q (w 0x17b430c836f0d86 0x1e1e05287868d87 0xdac1d7855b0bad 0x20662ee823a8ab7) (w 0x1f6240dc22b08c1 0xe7423b481d890e 0xe8431e481f889e 0x76c2f24821873a))) (q (q (w 0x208e21a832a8bcb 0x209605d811101b5 0x209e1da82c70765 0x1f2a414c2f90c79) (w 0xffc22147cb84b2 0x20b626581509057 0x20be2c183570b51 0xe6c33581190c45)) (q (w 0x1254291483184b2 0x9c08548339026 0x2243f880f30212 0x123425a851f1026) (w 0xed441382e10576 0x14bc27284b70766 0x1144418826b09d6 0x4642ea866708f6))))))) (q (q (q (q (q (q (w 0x9e1cd825908fa 0xfc2170c5f70415 0xfee1e2816107f6 0x9c246c75f0ae5) (w 0x1dda013c11904b2 0xa7c159451f869a 0x440bc42b385f2 0x2ec10a401182fa)) (q (w 0xa1c34842158222 0x1a161b586848ebf 0x1fc61d180bb0665 0x5ca018c0310559) (w 0xe7c37b4813826e 0x3621cfc4790baa 0xa7435f44798962 0x7414c46bf841e))) (q (q (w 0x20d61ac84409063 0x1fb61ed87ed07b1 0xab2019c0330df5 0xc343db46fb869a) (w 0x9643e0483786f6 0x19a6334833e8f83 0x20e6110822709a5 0x17a430085db0b8d)) (q (w 0x122e1b5848a9077 0x9ba3b8c4890ee1 0xd9c22e483d823a 0x2ec2ef483f8896) (w 0xdc3e348418222 0x1f1e1148026806f 0x12fe0ac848f097d 0x1bda421c3ab090d)))) (q (q (q (w 0x109c1ea484586ca 0x15bc2a585410b8e 0x11f2423c3931012 0x28c075484984b2) (w 0x13602680ee81d7 0x5ca425c13703dd 0xc7a33ec2710cfa 0x1bdc23b484d8516)) (q (w 0x21460ed81ee909f 0x214e1cb841708ed 0x2156047828b0cdd 0x1d8a42bc2290f95) (w 0x5ca3b1c28b06ce 0x362099c133038e 0x13fa42cc0b7010e 0x216e244839d0742))) (q (q (w 0xbec15c82cb076d 0x1d0e2a3874290bb 0xdc23f4c11d0fd1 0xeda24ac4950a46) (w 0x94c268452386d2 0xc0c361485f84ae 0x218e009832c90c3 0xf9226cc0ad09b1)) (q (w 0x3aa0d6c1ad0362 0xa2c30b40eb8246 0xec05e80d887cb 0xcc417286248077) (w 0x101c22f42e58742 0x117e14f82ba8743 0x4e6113813903ed 0x213230bc22b0741))))) (q (q (q (q (w 0x28432d48658c32 0xa3414f869090cf 0x21a60b383f28d23 0x1d6622387590411) (w 0x21ae12f8261030d 0x89c0fb486d8412 0x114412d486f825e 0x21c622782ba84b7)) (q (w 0x846228821108f5 0x21ce1b7836709fd 0x214243ac37f0b69 0x95424d4851844a) (w 0x13040ad425184a2 0x56e14f82a10576 0x95614382a30d21 0xad21efc7f707bd))) (q (q (w 0x53201fc2a3007e 0x63c09e44c1881e 0x18263048816827b 0xa0c13f825f0c71) (w 0xa6014815890ef 0x1342012c0250669 0x163a0acc221044e 0xf3219ac57d011e)) (q (w 0x23c2ca48798786 0x23c2bf487b8b06 0x50c36245918b22 0x21fe016817690fb) (w 0x81a440c1e70fbd 0x1c0c322488382c2 0xa343af423f847e 0x21c04684908c8b)))) (q (q (q (w 0x6bc37a83fa8e07 0x1d163a282688ebf 0x224048848910e5 0xcc2439c31f0636) (w 0x13fa2f5c2a10bd6 0x7340a444bd897a 0x48c43bc8770dfe 0xff440683f2910b)) (q (w 0x108439483cc901b 0x93c2ea847b0b7e 0x196c11b815d040e 0x4b40ef81fd0fce) (w 0x17742b880830d3a 0x2cc2eb85150a36 0xe8c13280830e46 0x22261818720910f))) (q (q (w 0x11ea443c8870b29 0x175c127851b0ae2 0x57422480b3040e 0x8f411b85a30e46) (w 0x8f60ef81fd0cb6 0x77c2e9886d0e45 0x8f61d1823c90db 0x121443b488b8106)) (q (w 0xd6c3c448778252 0x221c4458594911b 0x222e05d871e910f 0xb3617384210599) (w 0x8dc0a086730e29 0x77c05087750d3a 0x11f41ae82cc8eeb 0x424086823304b6)))))) (q (q (q (q (q (w 0x12e42ee857104da 0x147428a851b09da 0x14fc12185d70222 0x93c3fe85850b7e) (w 0x8dc0d1815d040e 0x1a740fe812d043e 0x77c19787e70cb6 0x21fc068426d8eea)) (q (w 0x8dc0ae8207036e 0x18a0fcc1f903be 0x1254252862f00d2 0x6cc17382cb0576) (w 0x43418f847d06ba 0x18642b880d50212 0x145428d84b10972 0x44412185d70a3a))) (q (q (w 0x93c2c183030746 0x222406880230e4e 0xcbc059826d0132 0x21b2031c775110e) (w 0x18c105815f0d4a 0x2640fc406383be 0x145430c86ae80d3 0x2cc18183a30bae)) (q (w 0x21ac39380d081ab 0x21f409f832f01aa 0x28419780690d8a 0x156410540698132) (w 0x8f404c80ab00d2 0x165403181df110e 0x149c0df86f480c7 0x10dc10683fd0bee)))) (q (q (q (w 0x20427740698416 0x2ae1fe843e8103 0x3561ca81190f01 0x42618186090d75) (w 0x61a0fcc1130f01 0x13c0044237881e 0x18541f1423d80aa 0xb3623c851c84db)) (q (w 0xf741ed801d100d 0x78409f818685cf 0x7e21f1c1fd0406 0x1d2c18d41f9872a) (w 0x125614c869488f3 0x192a252c8350b71 0x205c11885150c32 0x8c61e1828b0606))) (q (q (w 0x10b418f81eb0799 0x1d120f5c6190bba 0x4e409d838304ae 0x15b4288849f03ee) (w 0x4e618f866f09ce 0xc0c04187210fad 0x8cc432856c8277 0x4ee22483030276)) (q (w 0x12a405e803d01b1 0xc0c14588550272 0x7a443d85830892 0x4e609d80630452) (w 0x3bc3eb80930479 0x19ec339812506b2 0x85211ec359024a 0xe0e047832f0a7e))))) (q (q (q (q (w 0x4e411e858500c6 0x8f60b080688273 0x19c21c1c3830b09 0x49433d87d70f2e) (w 0x7a4041859106b2 0xc7c3488330885b 0xdbc1b386190a96 0x2fc060856d0ade)) (q (w 0x8cc38f870f0746 0x10b621683030892 0x4e42df80630452 0x14fe181888a8273) (w 0x160a2acc1611019 0x110c1ac83031116 0xe0a2c8c13907fe 0x18c1ff844306b2))) (q (q (w 0x4e636381390b22 0x22136c26d0b8d 0x1bdc13643838de2 0xd8c01382270442) (w 0xe4c2df830306d2 0x1646181879c84db 0x12142d0426d84da 0x9ee0a4827a8c13)) (q (w 0x4e609c86090b71 0x18261b783670c79 0x180a30ac7170811 0x4e2301c76d020e) (w 0x842e3464b9086 0x15dc0ea87368043 0x43c08b82f700aa 0x30c3c0855b0012)))) (q (q (q (w 0xdac18180b3018e 0xbf402b85768cb7 0x156c041810f01d2 0xdac18182430f02) (w 0x126c20c884680af 0x156e03180910912 0x8b42ad870909b5 0x2fc0608603044a)) (q (w 0x196c11e85c100ae 0x18c19785830726 0x171409c864b06d6 0x186429586d880af) (w 0x23c181836b063a 0x4e402b85c50ab7 0x9d4408405780c6 0x95443941398c72))) (q (q (w 0x18642a58331053e 0x3042b6856f06ce 0x13bc1d1870f017e 0x116c1e442558e3e) (w 0xf0c14582310212 0xc0c40b85150bba 0x152e3b2826a84eb 0x2ec1d1879b0a0d)) (q (w 0x23c181853f0d5e 0x192e08880d68c07 0x160a32dc3ff087d 0x18c114842d0276) (w 0x171402b865b0b42 0x196c30180628277 0x4ee2e2813b00ae 0x10b603187c70b71))))))))) (q (q (q (q (q (q (q (q (w 0xe2c01482890979 0x199429c80298722 0x9d41e182a10b22 0x1aec2cf85070a1a) (w 0x166c2ce836b0156 0x18c0b58303085a 0xe2e02b865b0276 0x9b2216c3930485)) (q (w 0x168c09d85bb0726 0x2ac2e1865b0b7e 0x4ee1c5806300ae 0x15c43b88850af9) (w 0x2ac2e0426d8276 0x164225ec0570717 0xf0c15082750052 0x141c332806302d6))) (q (q (w 0xc0c35d850d0a72 0xa613684bd06d6 0xff409d88770b6d 0x9d605d827484db) (w 0xcbc222887706b5 0x9d413680d30632 0x18c014813b00ae 0xa603180290ab6)) (q (w 0xa432d88770b69 0x16f2136c0570276 0x22141ad427587fe 0xcbc18c8275088a) (w 0xa409d80570756 0x22142c2402984da 0x4ee014813b00ae 0x17a405582970b85)))) (q (q (q (w 0x196c394426d8a0e 0x15c181826d063e 0x18c09d808f0052 0xb8c0d987488053) (w 0x12e42b8810d08fa 0x175c163851d0a36 0xe4c181862f01aa 0x15e12c81190e5a)) (q (w 0x12a428a802501b1 0x10a40fa4025817a 0x89c02b40d58cae 0x12dc0854057804e) (w 0x85206cc0f309ca 0x12042dc413b8746 0xe4c136c029042b 0x18c02b826c84eb))) (q (q (w 0xa5e01484830b42 0x209c11386f708fd 0x9c12c838f04b6 0x150c29485710232) (w 0xcc428c85e90a36 0x8f42e0870904b7 0x9d41368303065e 0x168414b80b300c6)) (q (w 0x160a014c0290906 0x9d6014826d894a 0x96a14bc063011e 0xa4181838b0542) (w 0xa5c12dc3a300c6 0xb8e32d85bc852f 0x96c14b813b04e9 0x18642ee847884b7))))) (q (q (q (q (w 0x205c1188515088e 0x8c61e1828b0606 0x17740f5844708f1 0x2ec32541eb8c32) (w 0x2cc27987b884eb 0xf0c145823103d6 0x1102118c2a10606 0x22142ce429786b6)) (q (w 0xf0c14581ea8717 0x7ac32d838a83d7 0xe4c18185c70a2a 0xe2c442859e8717) (w 0xcbc18c82970156 0x18c014826d0756 0x14540f582e284db 0xe8c15083030662))) (q (q (w 0x167a171c02900c6 0x34c14b80ab10ee 0x9b41718319065e 0x6dc0cb426d8052) (w 0xa2c314429784fe 0x1e9c2da42e3826e 0x131c0b9438b8b6e 0x11e61d5835a888b)) (q (w 0xdfc23fc2970dfd 0x4dc3d544b78252 0xbf402485fe897b 0x6842b583610aee) (w 0x20c1e382450246 0x16f41fc85c08343 0x160c21f81a1098f 0x1de42dc826d0b1a)))) (q (q (q (w 0x10cc3ac41a18b06 0x354201821f08de 0x144424f8137079e 0x143429c85070c02) (w 0x1634059828b063e 0xc7c28385e90666 0x3561c983030516 0x35606a84c7087d)) (q (w 0x68406a87790b71 0x145206ac26d0b06 0x68618185c703d6 0x21ac289840f07bd) (w 0x19d4091827f04be 0x8bc14285bd048a 0x145428c861909ee 0x68415085c70b1a))) (q (q (w 0x9b42c183030726 0x1b3c2f541a181aa 0x103c02483a30fee 0x97c43585750a26) (w 0x16d40f5c27f0ad6 0x162411882450cea 0x20c0d081230ef2 0x35413685830606)) (q (w 0x19d409182968343 0xa8426d8361048a 0x8be0d080d50b06 0x48c12281eb0ce9) (w 0x1de42c484bd0b6a 0x160c06a81a1045e 0x3562d0826d0606 0x6862ca82db047d)))))) (q (q (q (q (q (w 0x80c0fe83d30c75 0x91421f81a10b2a 0x7ae32985948343 0x61c22a81e107d5) (w 0x6dc0f5859508ce 0x91421f827f0506 0x6842c1878901ca 0x1b4c2d080d504da)) (q (w 0x396214865681ab 0x68609b828b05c6 0x12da0f0c2cd102d 0xc644468483048a) (w 0x35606a80d3065e 0x7ae0fb86630475 0xf7206ac0d50b41 0x5f2117c3d90982))) (q (q (w 0x14ac1d742318c72 0x9b62088472847f 0x15fa141c13b01a9 0x6cc06c413b8276) (w 0x1344259852d0d12 0x30424780010a8e 0x15c11382210e5a 0xe4c12c80270232)) (q (w 0x9a000c0890122 0x18d433540d9843e 0x11dc12986f68367 0x1bdc1ea429788f6) (w 0x21bc14b842108a2 0xd8c24f85430ae2 0x147428c851b06d2 0xb3615085c709b6)))) (q (q (q (w 0xcc216dc5710465 0x17a4012885910b6 0x144428386190962 0xda438640258606) (w 0xb8e1c984db10de 0xb8c0f8842510a5 0xcc6437850485c7 0x8da1e9c0010b71)) (q (w 0x133442f423788aa 0x11b421787ec87ab 0x474025827287b3 0xb4e169853084e7) (w 0x8e4238823708e9 0x8e6169846c846f 0xb4e18181a10b79 0x111c32343df8f4e))) (q (q (w 0x21bc0d1829705c6 0xd8c24f8571046e 0x147428d836106d2 0x170415085c709b6) (w 0x6842de83930606 0x16e41ef830301aa 0xc0c0d0813a852f 0xa64117413b81aa)) (q (w 0x107420682ad0006 0x59437c83d90a2e 0xfe41e282370306 0xdfc19783190276) (w 0x4ee14b8779052e 0xdc426b839d0f15 0x56429085fd0662 0xa342478489004a))))) (q (q (q (q (w 0x158c05e80b7050e 0xa8402581a303c2 0xc0c2e08583046e 0xdfc16980d508b2) (w 0xa5c09d87790756 0x941e980d4804b 0x1de443d80248277 0x2a012c58d0276)) (q (w 0x16c0228135051a 0xda430084a3091e 0x7240e2847d09a2 0x2fc11382210b16) (w 0x15c29682590182 0x1dfc20a80270232 0xc0c0d085bd0726 0x1702005c0d50b72))) (q (q (w 0x354181800b059a 0x16e400085b90726 0x1634012848101aa 0x4bc0f740018b2a) (w 0x960d986228017 0x11603f835f062d 0x20da02bc1df0ff5 0x634205405b868e)) (q (w 0x2fe08c862e80ff 0x130a060c2a302b5 0xf5c28541358902 0x56e05d81f88277) (w 0x414188670b05 0x63412d80d4831b 0x96012826a831b 0x60c687690001)))) (q (q (q (w 0x1a1a0c6c5010989 0x96c00041a18176 0x92c1f1400181aa 0x83c127847c81ab) (w 0xfcc1fa8437082a 0x1a04199829d0166 0x68e1c985e90c02 0x920d9c1bf0ebd)) (q (w 0x88403f41e184b2 0x11dc3a684fc83f3 0x14cc2b988270bb6 0x76c03f422f8846) (w 0x14cc0f9823b10ba 0x71432a85dd09ee 0x1d5c25484ad0962 0x4dc025811d01ba))) (q (q (w 0x19542ee81ea8477 0x12a413a41eb826e 0x20f20f5c37b03d6 0x1d540f9425b8ad2) (w 0x1b4205bc1dd016e 0x21bc0f984250e9a 0x12c432a86010a66 0x77609b84a9094e)) (q (w 0x89c2a3885f04b5 0x18ca12dc1370442 0x7dc12986550a8e 0x104247825b004a) (w 0xe4c0ee80dd0076 0x9608e8137016e 0x16f201dc6551031 0x8ec2de4025804a))))))) (q (q (q (q (q (q (w 0xf84012858c816f 0x120421e40258b2a 0x8ee2d485b903bb 0x7762d381dd0b69) (w 0x16f42dc848103d5 0x163401280010b52 0xf52012c5830b2a 0x9cc23e882705f2)) (q (w 0x129c3008393103e 0x12c06e84b10a66 0x12a432a886f023a 0x105408e804b01ba) (w 0xfe4000823b0efe 0x160c2ca858d004a 0x26c188864e804b 0x76c0d2807e83d7))) (q (q (w 0x14cc0f986df10ba 0x195401d824709ee 0x1d5c25484ad0962 0x44c09b804b01ba) (w 0xee2ca84590b7a 0x1fe22c8607087d 0x16e40f9c1350b51 0xee01d800104b7)) (q (w 0xec1fc86970b41 0x962c180250b1a 0x1b5401dc01b0659 0xe8c3c24275852a) (w 0xff435042338466 0xd42934283865e 0x54214ac3fd0ab2 0xa5e0bc8011033a)))) (q (q (q (w 0x12bc275883d0b41 0xa5c0e1811301ae 0xf142398207049e 0x2cc14a842f086e) (w 0x58419783fd047a 0xb360128283070a 0x84c0dbc1b7030d 0xa540ca8437040e)) (q (w 0x5841fe823d02f2 0x87c0fb812d05a7 0xb36012832f059a 0x93c1c985db0345) (w 0x8f414a8437040e 0x18040b0832f07fa 0xb3601282cd09ae 0x9bc2e481c3052d))) (q (q (w 0xb4c06b84af09d6 0x172c265811102a2 0x10dc1e28207049e 0x1a414a80b3085e) (w 0xa0c166859b07fa 0x16540128161065e 0x1a424080aa80d3 0x120c0554069804a)) (q (w 0x9601280690157 0x10541fa85f70d7d 0x108c2ed8477049e 0x18042f483930346) (w 0x68e0d983fa80d3 0x81a0d9c1db03e1 0x105412783f7086e 0xcdc31585db053a))))) (q (q (q (q (w 0xa0e2f486010666 0x9c2012c0250b05 0x62611381f70312 0xb0a14bc3850a99) (w 0x113c0d042cd8522 0x58403441a18612 0xb8e025882480d3 0x177a198c0350419)) (q (w 0x2f605e803d0546 0x17a41fe823300fd 0x2ec1fe80690c02 0x4b416985c880d3) (w 0xa141e483cd0806 0xf041e2882303ba 0xff411e8295085e 0x1f542e5882c80ff))) (q (q (w 0x10dc1e28039040e 0x8f408e829501b6 0xff419785a102c2 0x1fc11e80b30156) (w 0xcbc03484a70a6a 0xe1401280830002 0x154a034c0010b52 0x16e424083530f7e)) (q (w 0x8ba012c0250106 0xc2408e86d70962 0x16842f483930666 0x1fe05d83e10b1a) (w 0x129c08e849901b5 0x1a405d807f0b42 0xe140cb4025804a 0xa0c0b2823504fa)))) (q (q (q (w 0xccc2ed824f0906 0x96c30083930bd2 0x15aa034c0bb0002 0x1d4c2bb8245024e) (w 0x1a429483930906 0x96012800104b6 0x9601280010b51 0x9c413582530a8d)) (q (w 0x96012858280d3 0x75a03fc0c31101 0x6640fb40ab8996 0xa6c3ee41978a02) (w 0x75e09a85b88333 0x7761ba830f0649 0x7c204bc0970011 0x129c32a85e90bf2))) (q (q (w 0xb7206bc0d70952 0x2cc3fc422f848a 0x54e103820902a6 0x5638e80150dbd) (w 0xc92119c509056d 0x1edc0cc42358862 0x8e4167843106f6 0xf440ee419986f6)) (q (w 0xe8c42041dd88a6 0xbec17c82ba8473 0x95c0e2826e84b7 0xa0e17e857684fb) (w 0x9211ac23508e1 0x4142e442a38cba 0x10436e4105870a 0x28c09081048083)))))) (q (q (q (q (q (w 0x1860308476820b 0x25a12ec25d08f9 0x21424842b7814e 0x97c40842cf8116) (w 0xc2c25f425f8462 0x100437442d38542 0x1b4c200843e85bb 0x163c2f085868613)) (q (w 0xb4a185c5930af2 0x10c29485e90cca 0xa8434783b5007a 0x20f40fc83ca85a7) (w 0x20ec272853504d6 0xbec00a8155026e 0x12c08e82a10d1e 0x8ee200823a83f3))) (q (q (w 0x4ca11cc04b0471 0x217c0ac85470cfe 0x22c0fc848f04a6 0x47405b8393010a) (w 0x12c00a815502ae 0x11642c1858d0b7a 0x8ec2e082dd0612 0x4d416e830b0002)) (q (w 0x11141da40158cba 0x47c0e482fd0092 0xd5c0518296810b 0x5205bc13b004a) (w 0x36408241338546 0x165409b80850aee 0x1f24218865d0b7a 0x4cc2c6839306ae)))) (q (q (q (w 0x5405b86d303ae 0x14f42158656802b 0x1c4205bc1370516 0x13b43e540d98162) (w 0x1b0411481058ace 0x1b7c0d281728267 0x5f209ac1370096 0x118a09dc01100b2)) (q (w 0x13cc2ee81558516 0x72600085b082af 0x11d418f84030925 0x19f20ebc6190bba) (w 0x7e608e81c70456 0x8ee11582231041 0xf72005c22d0015 0x6fc170429787f2))) (q (q (w 0xa8e0c1816509c6 0x9fe094814904fd 0x1f5216ec07701a1 0x154004430987fa) (w 0x1fc0b0817b0f1e 0x2dc213884c8617 0xcce1c4868a861f 0xc3a162c2c5075d)) (q (w 0xdf4196430f811e 0x1eb43558234865b 0x154c0cc83bf01f2 0xcf207cc34706f6) (w 0x2342474199869a 0x6f420f4087810e 0xca20dec3f307de 0x3d40fe42358692))))) (q (q (q (q (w 0xd54196435f83be 0xd561d287c2865b 0x6ae1e181ad0355 0x7d4212842b0481) (w 0x1b8442541ad893a 0x39a0fac6550bda 0xf9418d40e7823e 0x5ca120c6190bba)) (q (w 0xdb41db41738992 0xb54194431b85f6 0xee00f803a85ab 0x39a0e7c1cf0291) (w 0x157a073c2fd0c3e 0x8d2194c39105f2 0xbcc19e4235861a 0x132436f433d87de))) (q (q (w 0x1ec07e43718096 0xf1414b407b80ee 0xdee0518326852f 0x1582196c0a30659) (w 0x1e5c07883270026 0x28c092837d065a 0x1d0c31e432d86b2 0xe3c17d82f9099a)) (q (w 0x14cc226818b076e 0x12bc25885ed09d6 0x10221bfc36b0952 0x1d8c225845d1036) (w 0xdac17d82f909fe 0xe462f686190a8a 0x13b40c5825104dd 0x151c1c883b70a66)))) (q (q (q (w 0x62e1b585ed089a 0x14ac1db838f04b5 0x2e424784910316 0x1cec39785370dae) (w 0x62e1b5811d06fe 0x94613e876f09a1 0x1daa12dc0c50681 0x173436b426f8726)) (q (w 0x182a1c8c3b506ff 0x24c3eb43b784b2 0xefe297853a8127 0xcec15186f505c1) (w 0x120402d80f88793 0x3e602182b880b7 0xae61b585ef075d 0x15aa0adc30302b5))) (q (q (w 0x17520e7c6ff039e 0xf424443cb8e36 0xa9c31e403d8086 0xf361cd8848854f) (w 0xd1621c82050689 0x11a21e8c3ab0751 0x18423d43d3850e 0xe5c17c83ae80c3)) (q (w 0xf561558340875f 0xf5e0f380cd0415 0x155a0adc36b02b5 0x29c43143d9814e) (w 0xa741c4868e87bb 0xa6a19fc341067e 0x1dc00443a98752 0x4021efc7c50f7a)))))))) (q (q (q (q (q (q (q (w 0xf7c3b941018292 0xf7e18683490f6e 0x107a1ccc2f90731 0xb6414c43e5837e) (w 0x10cc10340198032 0x84c0ca81b685b3 0xff4007869c832b 0x1222007c14102c2)) (q (w 0x83a0dbc0b50172 0x83e0b286f9037e 0xfae0ef821303f9 0x1e41f5807d0ba1) (w 0xfae06682ac80fb 0x86c32880770ba1 0xf1403e843b042e 0x264100407d83be))) (q (q (w 0x61c0a383db033e 0x1f40ef83c502ca 0x77c03b820a842f 0x67c100421b842e) (w 0x83a0a3c14707b6 0x86c0a3818707d6 0x85c1f983f105de 0x77c1e2800700fa)) (q (w 0x52c173871080fb 0x59c37883f2828f 0x1f400481df078a 0x51e0ef83c5028e) (w 0x240a586d50011 0xf141f881670297 0x1bd2100c14700fa 0x59c1f98035041e)))) (q (q (q (w 0x1f40ef83c50296 0x21a203ec201028e 0xfe403e41478556 0x115c160841e80fb) (w 0x16c4171858c8297 0x21ac07a86928403 0x83e063870a81eb 0x20a208ac1150ae9)) (q (w 0x209c1d983b506ca 0x17540d88624842f 0xb8e241872a8437 0x96a173c31306a9) (w 0x98407a425b862a 0x7761ba81dc81eb 0x2012154c2a90679 0xa7c1944313818e))) (q (q (w 0x90614582408653 0x39a163c2c71065 0x6e403340e7823e 0x220a033c07300de) (w 0x1ea415d411f90d6 0xaec1ce80608373 0x1f2a030c8710a9e 0x148a19ec4ef0c6a)) (q (w 0x21ac103435585f6 0xed604d87cc873b 0xfae1818611102d 0x20021fac3031099) (w 0xfd61fa85110962 0x2dc288842903c5 0x2de0478137061e 0x18a20f1c2ad0379))))) (q (q (q (q (w 0xf2401840e581ca 0x110c293823105de 0x58421b81e50bee 0x79604a80088063) (w 0xb0420e83870201 0xc1c3224101857a 0x8c6190831d060a 0x97a177c1df0415)) (q (w 0x12c287425f82c2 0xfde1c9821a861f 0x96408c839b0d45 0x1102205c44907f7) (w 0x7e2206c459090e 0x102441f41318262 0x1c0a0fcc5490576 0xf406e80db0172))) (q (q (w 0xe6439782bb09fe 0x173a01ec38f06aa 0x44c01e439986d6 0x7e626981f8807b) (w 0x81a195c29b0655 0x220d1c1610346 0x77c3f0440987aa 0x7f406f85d0881f)) (q (w 0x11040ef827704f2 0x7960f2879881bf 0x17141b586db0859 0x16e42d885a90002) (w 0x2b404d800884f3 0x2b629587468137 0x1cc2121c08f0485 0x14ac1cc44258736)))) (q (q (q (w 0x137a1ccc80b0c32 0x8b411281b10056 0x1e0404480910d46 0x1b34224826f0fde) (w 0xdac18183930732 0x22618286f68057 0x33c048c0cd0011 0xbc016820c8363)) (q (w 0x10a63ad8594805f 0x1960b180650381 0x21120b1c18f03ed 0x1124099418f86da) (w 0xf6c14884128267 0x5341fc83c5052e 0x8ec0e3821c8383 0xd9c2aa86090372))) (q (q (w 0xb9413e874f051a 0x1804275831f063a 0x12bc30c88610bd2 0xc0c06e84a9094e) (w 0xc820dcc4490096 0xbe4139421d8d3e 0x47413e82510c7a 0x8ec11085e48477)) (q (w 0x14cc4378355071e 0x12bc258865509d6 0x47404780dd0952 0x564034423b8096) (w 0xcc43d2406984fa 0x1f1c2ca415982ce 0xa5411e425180fa 0x94612885c4847b)))))) (q (q (q (q (q (w 0x60c1e2814b0dc9 0x70603e81c1030a 0x40a139c4130fd9 0x122c2d44103833e) (w 0x1cea0cfc5830b8a 0xf2411e42918962 0xf140b0882b035e 0xfb41e441af87f2)) (q (w 0x6bc11d858c852b 0x160c2d4807d0b2a 0xd440e485a88477 0x9441fc823b0886) (w 0x1b9413a80088393 0x60c3f6846508d6 0x51c18682a9083e 0x1f40d783490d6e))) (q (q (w 0x16c211dc3c507f2 0x1f41288275804a 0x340e486e90476 0x72612883f9078a) (w 0x1d440f383150f69 0x51e1fc83c5028e 0x220e4c1c90b41 0xaf43d2869b0382)) (q (w 0xfe41e2841f0dea 0xab20e0c7a70906 0x10740df851702b2 0x1c041a481c102ca) (w 0x5641e482ac8383 0x59420e81bf0a2e 0xfe41e2800d0e02 0x82413b810082b3)))) (q (q (q (w 0x11e4380407980f2 0x3dc081410181a6 0x6441883db000a 0x52c0808147092a) (w 0x9cc34a8387030a 0x56420f82bd0582 0x341d5807d0382 0x1e9c24183f9078a)) (q (w 0xc40d140f78392 0x1bbc2c1403187f2 0x11403c410187f2 0x10ec08083170e0e) (w 0xb0413981850296 0x1f4389841f057a 0x3401881c10756 0xfe43d38483078a))) (q (q (w 0xaf400181e2808b 0xa5c34a819d029a 0x1e61fc83c50f42 0x3a4087839b0be5) (w 0x100c37a83f3040a 0x4c13983db0306 0x1f4149801f003a 0x120c1fc83c5001a)) (q (w 0x107a009c0310f4e 0x125433982bd0546 0x1f41ad80790026 0xc40e087010756) (w 0x120c2e283c5001a 0x4e02283f90f4e 0xfcc0de82f30689 0x1142d48013052a))))) (q (q (q (q (w 0x1c0401881c101ee 0xfe41e2800d0392 0x4e24285b8801b 0xd342dc401d8f4e) (w 0x3fa00fc00d0e02 0x143d383bd0776 0xa6441880190063 0x1bec03c82bd0582)) (q (w 0x59c1f7807d06a6 0x16e41e283f907e2 0x20c401840458e02 0x6f415e82c1092a) (w 0x1e400c83f9078a 0x9ca00cc35300fa 0x1bd40c187ed05ae 0xfe41e280790032))) (q (q (w 0x121c1c5401980fa 0xf1c1f080450032 0x3400f801d0e02 0x16a400085ac8033) (w 0x6413a83590dd2 0x1f41fc801f0e02 0x8a419e400d801a 0x360d7800c8033)) (q (w 0x8f200ec6050765 0x83421b85270676 0xff42218161040e 0xcd41458338803f) (w 0xd8443a857d0b4a 0x11604784248063 0x160c022852d0b2d 0x6c07e810f0062)))) (q (q (q (w 0x11cc1848361002e 0x121c02982190822 0x65405582630996 0x442ca81c30272) (w 0xd240cc81b1001e 0x10fc22181610dde 0xbcc15e8415049e 0x2cc21a842f07ca)) (q (w 0x1bd429384370fbe 0xff4006801f037e 0x6e13a8486801f 0x7ec191819304d9) (w 0xd6c243801b01aa 0xc629f85ae8037 0x16c414583030cad 0xa42cc40318062))) (q (q (w 0xc4014857a808b 0x7ec041812d008a 0xd4c1e085a907c6 0x65400d84810b8a) (w 0x10dc00781610272 0xaf437a8527085e 0x110c00f81bf07ca 0xa61fe800d087e)) (q (w 0xb4035807b0011 0x2ac26581510612 0x6540b081390b96 0x10fc22183bd003e) (w 0xc621b87df07fa 0xc2022c0450b2d 0x4e40ca801b0052 0xaf4221843f02c2))))))) (q (q (q (q (q (q (w 0x149c21b842f07ca 0x3400f81bf0dea 0x1c2007c00f07fa 0x6e265819b04ee) (w 0x61c0a8821307c5 0x16400480770036 0x440bc817d005a 0xbac21f8161001e)) (q (w 0x10dc3ef83e505ea 0x7c0df86f50a4e 0x1bca007c3fd001a 0x5f400480ab002e) (w 0x38407180c704be 0x1f7c007830b00fe 0xbac17a8527086e 0x5840df83e50dea))) (q (q (w 0x3e00f83fd0886 0x5f400b806f0155 0x384071838304be 0x5e0b0830b00fe) (w 0xc24036806b00f5 0x132c03b865102a2 0x4e42e580d10156 0x6540b083fd087e)) (q (w 0xba41788017003e 0x7c01a833b055a 0x16a2014c3fd0886 0xcac02285b10ffa) (w 0x1c431f80fb0b8a 0xef431f8486805b 0x47c0a881fd005a 0x4ec00480770036)))) (q (q (q (w 0x5c014801102f2 0x10d400f843f02c2 0xbc417482bd0166 0xff4221833b055a) (w 0xfc417085f7006a 0x340b0800f0cb2 0x1acc19b400f87fa 0x12a41b081d68023)) (q (w 0xb7a00bc0dd0dd6 0x8d200dc30d012e 0xf5400d87e3014e 0x6e1868357001a) (w 0x1dea00fc22b09a5 0x1e62014c1250142 0xf9c1be80af0076 0x1c92016c1df06a6))) (q (q (w 0x16c2d4403186a6 0x942c185b1016e 0x962ca85bd0ef2 0x1e7c07780930fc9) (w 0x139c1348719024a 0xd6411482590a02 0x1c942d040358196 0xd61ac858d006a)) (q (w 0x13d4114818d1025 0x14439285770b42 0x3c406180390012 0x20c09287d70f2e) (w 0xd42d8830301ca 0x2dc145858306b2 0x17142de8595026e 0xd62d4858d004a))))) (q (q (q (q (w 0x11609b8655032d 0x16c401884ef0b41 0xd4c022856d061a 0xdf401885a10452) (w 0xd4c1be837a80b3 0x7d202cc58d00b2 0x215a035c04506c2 0xc42d0858309ce)) (q (w 0x942e2803500b2 0x1662de85950b1a 0x8a402c837d0089 0xd41a980310b42) (w 0x16f42ca80250b8a 0xb601680258b1a 0x36c25784eb0f95 0x7f4436821f0166))) (q (q (w 0x19242d8403583be 0xd404186a50372 0x163402587770b8a 0x44401685a9004a) (w 0x1a0c381845e806b 0x13dc3b1831f007e 0x12a42568619051e 0x418185c50402)) (q (w 0xa2c01a834d0b62 0xb42d4858d0b7a 0x1b6c1fa85b0806b 0x12c01a85a10c4e) (w 0x16a4012858d0b7a 0xd64014402d805a 0x940ef802d0b06 0x3c2012c00f001a)))) (q (q (q (w 0x20bc00a881d01be 0x32c2d885250b52 0x83c0f280a510da 0x902014c58303be) (w 0x175c2e2851506d6 0x4b42de80290002 0x16c41ca80b30d3a 0x29443685b90196)) (q (w 0x160c0ef820f03ca 0xb613087048053 0xa42c6809d0b71 0x9e4057835e806b) (w 0xa40ef80bb005a 0xd6a016c035065e 0x116424384410bf6 0x542d4403f83be))) (q (q (w 0x87c19e40158002 0x171401f81830ece 0xcbc01685a1002a 0xa601480d3006a) (w 0x1ecc2fa81a50181 0x44c1b881730bbe 0x2ec02583930892 0xa42ca81370b72)) (q (w 0x17142c685bd004a 0xb6006800f002a 0x241ec879507b9 0x48c05980c301e2) (w 0xe541ab82b701d6 0xd401585a8806b 0x41c2ea402b8b72 0x90428a856d0bae)))))) (q (q (q (q (q (w 0x2201ac39506d6 0x3ac07880c300a2 0xd42d4882f0cee 0xac08781170aee) (w 0xa42ca81370b72 0x542e2858d0b7a 0x14aa015c583041e 0x8a41b5868503ea)) (q (w 0x71410b4035872a 0xfe3a78271038e 0x20bc03584e70a56 0xe5408c80350b52) (w 0xb401585a10452 0x16542c685b90b7a 0x542e280250052 0xfa015c00d001e))) (q (q (w 0x14bc27383950232 0x8a40f784dd0caa 0xb62e2858d0b42 0x14cc428800b042d) (w 0x12a425881a50caa 0x2ec36b837102e6 0x12c1c981370226 0x1b2c16f40358b1a)) (q (w 0x20bc21c81230146 0xc6401680350b06 0x17142c685bd026e 0x182016c1d9002a) (w 0x1184112821b09a6 0xf3c2108407080a 0xacc29c85650ffe 0x13cc2b6850d0cc2)))) (q (q (q (w 0xe4c14582410d76 0x16a41b58303026e 0x542e2802b005a 0x16342dc85bd07c2) (w 0x3c01280290b2a 0x6c42044015801a 0x6e065801a8057 0x15da016c4870c99)) (q (w 0x6b407380830dda 0x67c1b583510196 0x16f409b802d0b52 0x16e400a85b10b1a) (w 0xa42ca85c50452 0x1684006800f004a 0x20c3c88576805b 0x241c480e5010a))) (q (q (w 0xd041a181670602 0xa2c09b86ad0f1a 0xd605b85830196 0x154404281210aed) (w 0xf5c33480090712 0x1bbc01a83e90556 0x2dc2c183510196 0x1edc0154035826e)) (q (w 0xd24186838503d6 0x168401680350b52 0x16542c685b90b7a 0x3400780250052) (w 0x16ca016c0150b62 0xae0d8802b03ce 0xc341a487bb06ed 0x44c1bf8746806b))))) (q (q (w 0x1edc1b080350166 0xc3400d85830056 0x16342dc83490dc6 0x542d8800f004a) (w 0xad414e825a8037 0xc4c27980390012 0x48c120855101de 0x32c17185c506d6)) (q (w 0x2dc145858306a2 0x16c4016801b0b52 0x165409b85b9002a 0x342de80250052) (w 0x7c00f0b1a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(5,11363757328498919055401),(6,1892581),(7,231),(8,29319919527919614054105110),(9,17248559200),(11,42540427780243015090040092231427325960),(12,562997786539630617),(14,4058720597063177322528),(15,15089999637986056552494),(16,31133418946815949248544848),(19,53330676514869),(23,12751806599),(24,15101239489),(25,972869339471618183),(27,972895731106242695),(29,990910679572848773),(30,1585421006972559385),(32,10330415394599735599109),(38,7969714099905612619911),(43,125906229338245),(45,1139536065151557845),(49,92914571714612),(50,8781505959783715446919),(51,62871743399174749788635270),(52,14906410399175761272864),(64,562997787680620609),(67,1824004580007124998),(68,33551491906436746925522988),(72,118207634522244),(77,14295408774),(78,8412530502476195242009),(86,228704928890905),(94,423386195876323335),(95,436896997979987990),(107,232759023736076107084845989908),(108,1031441424804364421),(117,972894630453649558),(122,125907034955957),(124,1477224662806241285),(127,8117549265121833009292),(130,209461327659033),(132,3800484193329906098198),(138,1008885487811174433),(152,309514328670750137589407219717),(153,563009331411722265),(154,10920927384338631565337),(158,10773389486384832880644),(164,12953559214),(169,7010564445374929158231),(170,1603340847884836949),(171,1481743657945833557),(173,563003285574426649),(177,11363685274753373151252),(182,886464203846024866999950450725),(183,10920936384940078211079),(184,3579091739247529984008),(192,4575067281746565644332),(196,96725429056282854917668884),(197,4612122914324849434649),(199,37783027504065619404734508),(202,12819341489),(207,9298113859840010362933),(208,50033618067481),(213,108210667235642776568061984),(216,14429642884),(217,1387141674538803220),(218,1153027620096827559),(219,218254736023556),(231,140750441676945),(233,1153027620096917649),(238,77380587557302186171629781),(240,3468280652822080651284),(245,139102718173331),(249,16980385876),(252,7707625164623737894349496530616364),(255,116010624778388),(264,210013029638203),(266,17249050720),(269,210015110283311),(270,1481734860644581396),(279,1153060609606721729),(280,12544200348022692020230),(281,2951794321361308139528),(283,1153060608197492910),(284,391851654850617369),(287,1873550777609060432),(288,1878056576125411364),(289,28413151353713248545480726),(291,3481897),(294,15385147560759206117436),(298,37782141979277039837347893),(302,210014103650351),(307,4612122915425703477313),(311,4612122918174616682528),(317,869299193499730080),(318,1441187618040913952),(319,1153045212618539182),(321,9664471121),(324,1603350193599430733),(328,15976668343616533692441),(339,56826586148181901351099326660969087020),(348,37783433305411993446514748),(349,224306412503116),(354,29319919527918515213860884),(355,4575211414528975315022),(356,4021840617514677665836),(358,1031444175731146949),(359,1842001386330562566),(360,1035946675980648595),(361,2089330854743741493598212724097049),(362,8597155632980245651604),(364,16845881510),(365,235303676338241),(366,963853893275656326),(369,139102650900633),(371,1013430327178879111),(375,12148064406),(391,29319919527894322736472084),(393,972895727750684807),(397,1585335794821341216),(404,436896997912608790),(406,15101239449),(409,972895731105652807),(414,562997786539687961),(415,534855084482396669308362293256),(421,139102651064473),(423,1013431976379072665),(449,109413353537668),(456,29319919473851127208026134),(460,4612122915425703165972),(462,106114818867366),(463,945823973447362953716993310764),(464,14020088513049668321325),(468,1026943875309674628),(471,193520556802127),(474,120960776315027),(475,563000535318757408),(479,2924897),(485,37782400143611083771740192),(486,210014103674945),(488,14966956129),(489,1531277205324841037),(491,14429765779),(495,122060556394709),(499,14295670948),(501,3800421139085556629524),(507,1720443783642538031),(509,67076719607873),(517,68725987049537),(518,123159799398525),(519,117110136406169),(525,17181712599),(532,14295769140),(575,9445872497404247769248),(582,1724914395572043808),(583,222652312633348),(587,15385147558008749203476),(589,217707194990636),(591,3547445),(592,29319919505397767626555417),(594,17181122656),(597,3449113),(599,3514649),(600,3547417),(602,3350811),(604,3547423),(605,3252517),(614,222657145061452),(615,12953493652),(616,222105241501740),(617,224854020571180),(618,3350833),(620,1031445275444158597),(624,4612122919274463871008),(630,3547457),(631,210015110225985),(635,3481929),(637,3318109),(641,14020088513049064284205),(653,3514711),(655,16980386007),(662,60479649620016),(663,3514721),(671,562997787881906201),(672,3449191),(673,3481959),(675,1819489987478298665),(677,19647332235236435579535368),(680,972865490711134341),(687,29319919505397767626555414),(709,29319919527918515347783700),(712,3800484194429753286741),(741,117657945956485),(744,12752167062),(745,99517749108884),(746,210015110283326),(748,114860497212369227316109380),(750,3416421),(751,28412966809682178847457288),(752,463924093771915289),(753,4501501003276764282912),(755,106115020243097),(756,3383639),(758,3416445),(760,37783433354953239219109968),(768,3383679),(772,37782363340203724858834988),(774,3137889),(775,1724931989905735712),(777,4501428928088392564768),(778,4021840609816753848364),(779,14020088513049668362285),(780,3416405),(781,1477234008655077393),(782,29319919527919614859722784),(784,1445708813008764960),(785,19647332235247982129446932),(786,210015110414430),(787,15101255873),(790,29319845709414273399390228),(792,210015110414398),(795,562997786539589664),(798,3320765255823988736044),(800,117110606307475),(801,117110136283270),(806,17181630677),(810,3416373),(814,16980287669),(815,4058707070319363227680),(818,3383655),(819,210013231210558),(821,210013029646387),(822,84122639843460),(825,10268893316),(828,208915598639164),(832,1540284404713799750),(836,175928370536496),(838,3579082725450534092808),(843,16980443329),(844,37783433305410893599178784),(846,12148048020),(850,12147925126),(851,1013430327178879174),(852,1837521980522930254),(856,37782510954696409440813088),(858,29319919527919614054105113),(859,140753059373269),(860,1477224662940590105),(862,29319845718424221567590425),(865,15385147574503101579341),(866,12617949348),(868,2629913),(875,1261030437799796758),(878,10330415389651463372805),(881,15571017941),(883,4612122917624860950560),(885,27808430103891370167140360),(887,15571017881),(891,4095641104608263618604),(894,7969808689242353901701),(895,140750441808032),(900,14362140743),(904,1031423832416747653),(906,12148138134),(911,562997787680579606),(913,105565264199828),(915,12752167047),(917,17181630617),(918,436899197338763296),(921,4575211414528975290444),(922,8117540287063797440645),(924,25636380731),(925,14647975849153043628057),(926,3137817),(927,14130629332913497522198),(928,12987070831176964505632),(931,193520556802073),(942,3579091732649654616072),(944,13208332681418425835527),(946,1445673074249859080),(950,563003285909766176),(952,3579096234046903074820),(953,120960709206164),(955,16980386008),(956,16980385945),(958,972895727750684820),(960,29319919527919614859411478),(961,972875386315767943),(963,7969808679346279424133),(964,16980312257),(969,66796730625444760787353622),(971,972865490711117959),(977,972895731307823239),(980,1842020078028251140),(983,125906229543045),(984,1531279404817883156),(987,990910679573217413),(992,175926222913561),(995,68725986828341),(996,1139529467276443801),(997,175926223011865),(999,4058720597062372016160),(1000,120960709206169),(1001,97867676172351),(1003,123705327009940),(1004,17181614233),(1005,126035018141776923609833493),(1012,96718677692073663508422681),(1013,84122639941766),(1016,188022327492633),(1017,1139532205316579349),(1018,193520556818449),(1025,869299194305052817),(1028,1720443784515035223),(1031,972894631594459205),(1034,1139529467410686105),(1035,1540287703248683030),(1045,15369699497),(1047,14563311640),(1052,1842007985816510510),(1053,1860043277261791294),(1059,563010433473847383),(1063,945823066051981443245023903788),(1065,1720442134777831503),(1071,222105711403052),(1075,16980025497),(1077,12953575596),(1078,12147933332),(1084,1603338098971279396),(1085,98966247743509),(1086,125906699329705),(1094,9335061425275536941208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678450,get4 s2678450 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678450 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2cc1c883330465 0x1a2200ac04b067e 0x6e08c839b0c42 0x8fa012c09d0b29) (w 0x4440f040298482 0xc341a483248057 0xd61b5840a805b 0x7fa01cc0a10b29)) (q (w 0xee39a80b10076 0xb0a01fc2210c45 0xc92022c3750702 0xb340164059859a) (w 0x108c2f14045808a 0x1ae267859480c3 0xa9a036c0af0b29 0x9c421581db034e))) (q (q (w 0x7c40c483650fd2 0x195424b85e909d6 0x8a425484a7095e 0x17442ca406f823a) (w 0x1bc1b6849680e3 0x1ac430e406f8952 0x1e630c83d280ef 0x165203dc13f0b29)) (q (w 0x2a42ca407d83fa 0x216101859480ff 0x1652049c0990b29 0x2942ca4095812a) (w 0x2660588594812f 0x165204ec1410b29 0x50c2ca40a183be 0x29e1258594814b)))) (q (q (q (w 0x1652054c2490b29 0x1a742ca40ab8d8a 0x2c62e98594815f 0x165205bc7230b29) (w 0x1bf42ca40c18e2a 0x34e388859481a3 0x165206ac7270b29 0xf9c2ca40db8f5e)) (q (w 0x3863c3859481bf 0x165202bc0570b29 0x21b42ca40e590ce 0x3a62f3859481cf) (w 0x21ea07bc6a50b29 0x21f42ca40fb83d2 0x40632e859481fb 0x1652081c6410b29))) (q (q (w 0x3642ca40f581ea 0x41e177859481b3 0x165208fc40f0b29 0xec2ca412d8c86) (w 0x4be09781f68077 0x4d616481350c79 0x82c019817502d1 0xc3402c403381de)) (q (w 0x88c00f4059868e 0x4de224839e803f 0x19a000c0010b89 0x3fc16082bf05fe) (w 0x14001809f00ba 0x28407440038242 0x1760d88070800b 0x19e27782590919))))) (q (q (q (q (w 0xd3435382e7055d 0x1a204fc00f0582 0x1632020c041091e 0x67c2d0406981fa) (w 0x18642f685d881d3 0xc0c114825481fb 0x186030858a81ff 0x17209cc73f08f5)) (q (w 0x2942c6405d81ea 0x4ee1a8882a814b 0x132060c0cb0181 0x20ac2c6404d8256) (w 0x13e027858c827f 0x73c2e082830041 0xdac181800f0726 0x7e2010c123094a))) (q (q (w 0x140c1d783f70422 0x1b0c294857108c2 0x14542f4851b0bda 0x11241c986810b22) (w 0x3c1b585c10542 0x840098303000a 0x154402680088027 0x4ac1a8800f05a2)) (q (w 0x3c06282d08043 0x7b415c404d86a2 0xe6c14182c50052 0xa6145844906d6) (w 0x8401486270b71 0x4c2d880050196 0xa1c20c86148053 0x5c42f18191044a)))) (q (q (q (w 0x12408b85f10572 0xdac22485770506 0x32c01040498736 0x16342e080050092) (w 0x189c2dc813b001e 0x4c2d880290b7a 0x16c417185c4800b 0x162d480050002)) (q (w 0x1fd2009c00f0b81 0x1442f485770a52 0x16c43848009066e 0x1e5c05980cb0186) (w 0x48c07580a301e2 0x4c00283570736 0x8419685b88043 0x5ec2c64005800a))) (q (q (w 0x94c0e384d28043 0x9f441c826b04e2 0x12601c87d68053 0x38c05080d10011) (w 0x43c02480c70186 0x1241ac80f08093 0x1692024c10f0072 0x17141ab871f0606)) (q (w 0x2cc024811901ca 0x452028c0cb0b62 0x14407040c58232 0x31c0618009018a) (w 0x39a024c10f0092 0x160a024c0490072 0xf2024c0490222 0x99c00040518a5e)))))) (q (q (q (q (q (w 0x3161cc80008187 0x2063c127039d 0x2841ce40e182b6 0x55422d87da81c7) (w 0x163403183c30212 0x14642a184f702da 0x14542ee887907d6 0xa2c0008303102e)) (q (w 0x3ae0e8858c80c7 0x163203dc07b0b19 0x7542c64109839a 0x45e1ff858c822b) (w 0x163202ac0550b19 0x2742c6405380a6 0x48e0ae858c813b 0x1632095c1450b19))) (q (q (w 0x5e42c6413b82be 0x50e0bb858c8283 0x53a0a2c16b02d1 0x5ac200414782d6) (w 0x1be114806e8297 0x9ea038c0f500e1 0x7b43d8414d90d6 0xdac30c8241049a)) (q (w 0x2ec031414f8516 0x1604002859e80c7 0x79c0044151801e 0x48c02f814c82ab) (w 0x17e08a814300e6 0x1df42a883130cd9 0x4ec067820c80e7 0x53608b86ee8287)))) (q (q (q (w 0x10e418887830011 0x56e04e811e82b3 0x1fc08f815905a9 0x1e8c004411f8886) (w 0x6ec0a2415d8706 0x79c06683d70412 0x51602b811e819b 0x57e0ac84d90295)) (q (w 0x6ca0b0c0a5015d 0x6540a04165844a 0x10643184167840e 0x154004416984ae) (w 0x1ec055404f809e 0x4ec067810680ab 0x156054805480f7 0x9fa054c1151005))) (q (q (w 0x2ae09482810212 0x434085807501e5 0x7643e9866a80eb 0xeb401482ba819f) (w 0x18f2014c38d05f6 0xfa079c6f704ba 0x12ac028403f83b6 0x16f2028c4e909d6)) (q (w 0xf40d58583029a 0x12c42a0852f0c7a 0x15bc2b882f909da 0x1bdc1e687cf0ae6) (w 0x9c08c82270442 0x3c2e0839b04b2 0x1d201ec36906c6 0x197c2b981a90972))))) (q (q (q (q (w 0xe6c0bf841901e6 0x105c3e74075896a 0x16a2079c39705f2 0x45c371403d807a) (w 0x1edc1e8829b020f 0xb41ef8349061a 0xf61b0803d0213 0x16a2085c117087d)) (q (w 0x1d431e410d86d6 0x89c11080f30d52 0xda41b1802704b2 0x13ec2a3801a80eb) (w 0x6e399837305f2 0x6c16382cb0eb9 0x13b425880408037 0x4e42b980b9016a))) (q (q (w 0x6c227835d0cce 0x9c12c822101e6 0x6e1cd804b023a 0x7142b982910935) (w 0x88437b852d079a 0x10608e8027044e 0x160a039c35100e5 0x16a42e2834b0036)) (q (w 0x6e00987c7007a 0x10205ac0cb00e5 0x1d2020c36906c6 0x1042c180b5021e) (w 0x6e009803d0036 0x1e8a01ec7d10b51 0x52c0ee804505da 0x8541a4800f0d6e)))) (q (q (q (w 0x16a41ef87730136 0x41c02d85b88083 0x11428f85a4808b 0x10600d83610082) (w 0xe24114802b0b05 0x17141ef87730106 0xd84020803d0b52 0x6e00d85b88057)) (q (w 0x1c066403d8a3e 0x12c3b24007801e 0x160c04781110f96 0xac01e85c50452) (w 0x10409280b48083 0x58c09b40418036 0x139427386010caa 0x96409987cb007e))) (q (q (w 0x8a407d85830222 0x1faa01fc00f0b82 0x13c07780f10192 0x10401f8125009a) (w 0x17141b7801b069a 0x63a00dc02b007a 0x59406784770016 0x13e4278849f0c02)) (q (w 0x2e224804b056a 0x6c1a487890b41 0x11c40da82d88057 0xd84122823704c2) (w 0xf600d85a10906 0x15dc20181570c35 0xa2c12280c708ea 0x1d7201fc5c10b7a))))))) (q (q (q (q (q (q (w 0xd8401f4041808e 0xf42d48483001e 0x160c00d802b0b42 0x6c2d0402b8b72) (w 0x171400585c0807b 0x3c0d887a3053a 0xa141ef83890f6e 0x26c01b8083005a)) (q (w 0xc341a483610ee6 0x2e2dc802b0b06 0xde2bb811b0081 0x1edc005813f0751) (w 0xc341ef802d0692 0x4342e2400b86c2 0xfe116812e805b 0xac005802d0b71))) (q (q (w 0xbe430788528017 0xe941d380588057 0x4ac029805e8083 0x13614680f8808b) (w 0x2ac37f80eb10d5 0x2a029c4850252 0x2e00d85a10c4e 0x2e00580050079)) (q (w 0x6e112822d0935 0x59422e831b0269 0x17b41238533007e 0x12a425684b10caa) (w 0xc3c06e838d072e 0xf608984490096 0x1b5c0db821b0035 0x14cc29484b10c02)))) (q (q (q (w 0x22c1cd87470eda 0xa1c164401b8226 0xc74190845d060a 0x13202cc6190bda) (w 0x19e2026c28d043a 0xeba02dc229020a 0x18f202fc8530c1a 0x108c295841900f2)) (q (w 0x74113822101e6 0x9641fd872d0766 0x7608c839b004e 0x9e1cd811300c1) (w 0x44c2bb8047002d 0x160c07d828b018e 0x120c08585a90b7a 0x16e42d08349048a))) (q (q (w 0xd242d44017869a 0x18600e85c0808f 0x16e4007800b008e 0x16200bc017069a) (w 0x1a64295828b045a 0x222023c7410c5a 0x9c2c58225045a 0x11c17d839b0eda)) (q (w 0x1714224805f0226 0x16a42c185c101f6 0x5c1a4800f0016 0xa200bc34d0b72) (w 0xc3c06e82f90d92 0xc1c1528770804f 0x14cc18e86b90762 0x12b4258861909ee))))) (q (q (q (q (w 0x1bac06e82870952 0x1d82014c04d0096 0x199418e8231084e 0x12a425382f90c32) (w 0x1bac06e80290562 0x3ec014c1130096 0xd242d485830b82 0x5c1a685b9001e)) (q (w 0x203c01b40178016 0x50c054809b0506 0x1db4270821f049e 0x1e242e2830d0736) (w 0x2b201bc5a90226 0xdc2e285bd029e 0x5c09f87890016 0xe1408440378b06))) (q (q (w 0x20c3f98772808f 0x11c00e85a8809b 0x2c01b80130b42 0x121c32680e88027) (w 0x4e01b83ab0026 0x168408e80270029 0x134186804b0f12 0x3c01485c0802b)) (q (w 0x5600a85a9011e 0x542e2801b0079 0x5c00580130b06 0x5c3bb85b88027) (w 0xdf41ef40158026 0x189c02d85a0802f 0x2c2e285830b72 0xb0a009c0150026)))) (q (q (q (w 0x5c1d3804106f2 0x3c0304015813e 0x121a00bc0050b42 0x5c2d487d9102a) (w 0x5e00283510b72 0x8a41db810f00e5 0x5c06587790b8a 0x4c002800b0b42)) (q (w 0xaec16780d68017 0xe82009c0bd0652 0x202439c86f7045a 0x59442740178892) (w 0x146c24f8571007e 0x1fc41b783670a3a 0x2ec22483a30486 0x1b7200dc08f0606))) (q (q (w 0x1ea4167804300de 0x2f41b682bb0026 0x11241c9826f0056 0x4e3738229023a) (w 0x160a00ec7d90b51 0x16aa013c5a1000a 0x142d88001111a 0x43c14184a08053)) (q (w 0x120c122847f03a6 0x120c11784550726 0x17142d482a1070a 0x17042dc85a1004e) (w 0x2c2d88001001e 0x146c22782da806f 0x442af8337058e 0x47419480010726)))))) (q (q (q (q (q (w 0x3c2e087090176 0x2c2d880370b72 0x2cc14180be8023 0x13c07880ed0242) (w 0x57c221403d8146 0xf401fc0a3001e 0x160c41781eb0f92 0x17142d483850022)) (q (w 0x16c400080370b72 0x7cc2e240118016 0x2c2d880010022 0x1940aa82068023) (w 0x2a402281490246 0x5c20a824f0b7a 0x17b42b886250baa 0x145428d8127022a))) (q (q (w 0x157c19b82f70506 0x1ad405d836d0dce 0x16841c9800f0b82 0x47400940178226) (w 0x17040088709002e 0x16e400585b1001e 0xdb417d868c8027 0x3c2f085c0802f)) (q (w 0x4c2dc800b0b62 0xd8401f83268027 0x2cc141855e806f 0x13c0ac80ed0006) (w 0x1dc1b083b5064e 0xc644178119072a 0x28c00880270452 0x3c2e087090b06)))) (q (q (q (w 0x2c00985b90b62 0xe5401b80768007 0x170438480030232 0x9c11485b1001e) (w 0x28c00585b90022 0xc64009882f0b06 0x4e01885a08007 0x4c00c832d0b05)) (q (w 0x2c2d880030022 0x9c15086bc8007 0x2c2d8800f0b82 0x11642dc802d0b52) (w 0x30a016c0030022 0x16a400785c10e12 0x16e4016800b0b62 0x6c029402d8006))) (q (q (w 0x642d0800f0b82 0x2c2d880030b52 0x9a00cc011005a 0xc2d4801901fe) (w 0xe008800b0b62 0xb1a005c3970055 0x8c00440118342 0x6e29f80008033)) (q (w 0x512011c00301c9 0x10a2016c00306ae 0x1c0ae40318006 0x59c09d812c806f) (w 0x294050806902c2 0x40201ec003022e 0x1062e2803f8006 0x5040108195005d))))) (q (q (q (q (w 0x4c442f40218276 0xaec3d4801f0c26 0x5c2ef8419099a 0xe4c423800b0dce) (w 0x1124150804b023a 0xc05080368017 0xeac2068040802f 0xd242d8402f84ca)) (q (w 0x10a42cc402f805e 0x36401e80170087 0x5e001802f0142 0xbc00b83490085) (w 0xb42c140178006 0x3c00585c0805f 0x5c01e8041005e 0x2c21485a08017))) (q (q (w 0x542d8400b8006 0xda00ac00b0b72 0x5e00180a10692 0x160c2e087090471) (w 0x36400b8015001e 0xc01e802d0142 0x5400985b8802b 0x64118400b8016)) (q (w 0xc0418097012a 0x5e00085b0802b 0x21200cc00300f9 0xc036402d8006) (w 0xde0018098805f 0x29a01ec0030141 0xc05740418006 0x11600180b08087)))) (q (q (q (w 0x34a023c00301a1 0xc0c0404d8006 0x960018024809f 0x36a029c00301a9) (w 0xc06f40598006 0x15e001805680b7 0x4f202fc00301cd 0xc03540618006)) (q (w 0x1ae001810280cb 0x2da036c00301e9 0xc071406f8006 0x1d6001809280e7) (w 0x1fa01cc0030071 0xc01d40778006 0x1e600180f68077 0x1c203ec0030149))) (q (q (w 0xc04e40718006 0x126001804880ff 0x302042c003023d 0xc03440898006) (w 0x22e001816080d3 0x15202ec00300b9 0xc03d40558006 0xe001815a80f7)) (q (w 0xf402c80750011 0x1a408b80210116 0x2c2d4402180fa 0x1340d8806e80d3) (w 0x1ce4027404d807a 0x15c1c1834e809f 0x1cf439d406f807a 0x5ba03ac49b026e)))))))) (q (q (q (q (q (w 0x91c046808700c2 0x12a425686eb01fa 0xf1c03a873b050e 0x126c25d80210096) (w 0x8e011858280c3 0x8c2c184870e55 0x1804027402384ca 0x1f2c3e084a7038e)) (q (w 0x12c02880dd04fa 0x9942dc804d0106 0x8401180690092 0x13c0c585b8809f) (w 0x8e01180690042 0x22403783b90065 0x3401e80570ce6 0xdbc03084d08067))) (q (q (w 0x152c1158223026e 0x129c300816904b2 0x1a4024804b01ba 0x106c22180330b06) (w 0x20c0108007069a 0x342e08265009a 0x1e011851f0b8a 0x19c10f80390031)) (q (w 0x160430480148047 0xa8414f86190032 0x87c1158223038a 0x19c31b80810ada) (w 0x124006803d09de 0x16c400083030042 0x2e00585a9000e 0x5c29f80070b61)))) (q (q (q (w 0x1e005800700d2 0x1682005c05900b9 0x2c2d84007800e 0x192005c007007a) (w 0x2c197800505ba 0x1c038806d00a6 0xdc03f802c800b 0x17a003c06b0012)) (q (w 0xc6a004c0830166 0x242005c289077e 0x1e4021805f00fe 0x17a006c5b100f6) (w 0x16a200ac0390196 0x942c14021806a 0x16e40028015001a 0x10400340158b62))) (q (q (w 0xc04240078276 0xe2d48583105e 0x20ec29480110765 0x54c169824f05f2) (w 0x170c08e803d0786 0x3c1c985a30b7e 0xfc002832f002e 0xcbc00b8003002a)) (q (w 0xcbc00b85a9002a 0x185c0e54003802a 0x135400f855d0796 0x106417e82bb1076) (w 0x2c01586e7049e 0x160c0a9884705a6 0xf4024801d0e12 0x17042d084870786))))) (q (q (q (q (w 0xe4c19783190b7a 0x112422c800f002a 0x542005c0050006 0xdac010859d0b22) (w 0x4600283930b52 0xdac06280090f01 0x4742d483930606 0x165a004c0150022)) (q (w 0x54008800901c2 0xea001c0030016 0x51c05983010f26 0x10c022805f05aa) (w 0x260028443007a 0x11402f85cb028d 0x2e01e802f00b6 0x214004810f008d))) (q (q (w 0xe4c1ab8077007a 0xc00a832f0016 0x5c2d44003800a 0x540018021065e) (w 0x15403940038b42 0x1a5a003c5c5000e 0x3c00385c50296 0xc1978029000a)) (q (w 0x16442e04007802a 0x3c2d4836b0b7a 0xc0038031000a 0xe2dc80150726) (w 0x142de4007865a 0xd340a584428013 0x3400780030b62 0xbc00c4005800a)))) (q (q (w 0x160c002833d043e 0xf401f85c5000e 0x1c0098002800f 0x16a401180008007) (w 0x12401e80050006 0xc00d85a88003 0x60008583000a 0x16a40008063004d)) (w 0x1400785c10006 0x12 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h56 h58 h59 h60 h63 h64 h78 h91 h92 h100 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have good : Claims4 f s2678450 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1339 u122 122),(R (R Z2696 u100 100) u120 120),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z455,(R Z1657 u92 92),(R u124 Z3302 124),Z455⟩,⟨(R u78 Z720 78),Z2064,Z3666,(R u78 Z720 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2372,Z3933,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z87,Z1501,(R u57 Z2923 57),Z87⟩,⟨(R u78 Z497 78),(R u36 Z1773 36),Z3341,(R u78 Z497 78)⟩,⟨(R u78 Z814 78),(R (R Z2143 u44 44) u58 58),Z3745,(R u78 Z814 78)⟩,⟨(R u85 Z1112 85),(R u63 Z2399 63),(R (R Z4075 u56 56) u120 120),(R u85 Z1112 85)⟩⟩,⟨⟨Z155,(R u78 Z1540 78),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z155⟩,⟨(R u15 Z530 15),(R u101 Z1895 101),Z3506,(R u15 Z530 15)⟩,⟨Z923,(R Z2220 u123 123),Z3787,Z923⟩,⟨Z1180,Z2488,(R (R Z4150 u56 56) u120 120),Z1180⟩⟩,⟨⟨(R u78 Z290 78),(R u91 Z1584 91),(R (R Z3181 u58 58) u64 64),(R u78 Z290 78)⟩,⟨Z598,(R u37 Z1961 37),Z3598,Z598⟩,⟨(R u91 Z971 91),Z2329,Z3875,(R u91 Z971 91)⟩,⟨(R u121 Z1268 121),Z2594,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R Z2776 u53 53) u56 56),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z469,(R u36 Z1724 36),Z3321,Z469⟩,⟨(R u15 Z747 15),(R u57 Z2076 57),Z3708,(R u15 Z747 15)⟩,⟨(R u21 Z1077 21),Z2382,Z4025,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1513,(R u57 Z2927 57),(R u1 Z102 1)⟩,⟨Z501,Z1808,Z3433,Z501⟩,⟨(R u78 Z819 78),(R Z2167 u122 122),Z3758,(R u78 Z819 78)⟩,⟨(R u21 Z1132 21),(R (R Z2432 u79 79) u127 127),(R (R Z4120 u56 56) u120 120),(R u21 Z1132 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1544,(R u63 (R u57 Z3106 57) 63),(R u36 Z160 36)⟩,⟨Z547,(R u37 Z1908 37),Z3512,Z547⟩,⟨Z928,(R u124 Z2252 124),Z3817,Z928⟩,⟨Z1199,(R (R Z2562 u52 52) u58 58),Z1199,Z1199⟩⟩,⟨⟨Z360,(R (R Z1628 u28 28) u64 64),Z3188,Z360⟩,⟨(R Z612 u92 92),(R u101 Z1985 101),Z3616,(R Z612 u92 92)⟩,⟨(R Z985 u81 81),Z2340,Z3880,(R Z985 u81 81)⟩,⟨Z1288,Z2630,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1449 21),(R (R Z2802 u117 117) u120 120),(R u65 Z64 65)⟩,⟨Z479,Z1755,Z3327,Z479⟩,⟨(R u15 Z783 15),(R u121 Z2100 121),Z3715,(R u15 Z783 15)⟩,⟨(R u21 Z1085 21),Z2387,Z4042,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1527,(R u121 Z2940 121),(R u65 Z118 65)⟩,⟨Z505,(R u36 Z1819 36),Z3439,Z505⟩,⟨Z895,(R (R Z2191 u44 44) u59 59),Z3763,Z895⟩,⟨(R u21 Z1144 21),(R Z2457 u44 44),(R (R Z4129 u56 56) u120 120),(R u21 Z1144 21)⟩⟩,⟨⟨Z178,(R u15 Z1556 15),(R u63 (R u57 Z3118 57) 63),Z178⟩,⟨(R Z560 u79 79),(R u101 Z1933 101),Z3524,(R Z560 u79 79)⟩,⟨(R Z934 u81 81),(R u124 Z2259 124),Z3830,(R Z934 u81 81)⟩,⟨Z1219,Z2579,Z1219,Z1219⟩⟩,⟨⟨Z403,(R (R Z1632 u28 28) u64 64),(R Z3207 u122 122),Z403⟩,⟨(R Z617 u92 92),(R u101 Z1997 101),Z3652,(R Z617 u92 92)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2353 u14 14),Z3885,(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2642 u123 123),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1487 85),(R u63 Z2824 63),(R u65 Z68 65)⟩,⟨(R u78 Z491 78),(R (R Z1760 u97 97) u100 100),Z3333,(R u78 Z491 78)⟩,⟨(R u15 Z787 15),Z2117,Z3721,(R u15 Z787 15)⟩,⟨(R u85 Z1107 85),(R u15 Z2391 15),Z4069,(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R u78 Z1536 78),(R u121 Z2944 121),Z141⟩,⟨(R u15 Z517 15),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3467,(R u15 Z517 15)⟩,⟨Z901,Z2198,Z3780,Z901⟩,⟨(R u85 Z1158 85),Z2471,(R (R Z4137 u56 56) u120 120),(R u85 Z1158 85)⟩⟩,⟨⟨(R Z189 u100 100),(R u63 (R u15 Z1563 15) 63),Z3158,(R Z189 u100 100)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1938 101),Z3564,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z957 u17 17) u27 27),(R u124 Z2268 124),Z3866,(R (R Z957 u17 17) u27 27)⟩,⟨Z1235,(R Z2588 u122 122),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z441 65),Z1648,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u65 Z441 65)⟩,⟨(R u78 Z709 78),(R u36 Z2016 36),Z3660,(R u78 Z709 78)⟩,⟨(R Z1037 u92 92),Z2366,Z3923,(R Z1037 u92 92)⟩,⟨Z1331,(R u124 Z2675 124),Z1331,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1340 u92 92) u122 122),Z2753,(R u65 Z19 65)⟩,⟨Z459,(R Z1658 u92 92),(R u124 Z3303 124),Z459⟩,⟨(R u78 Z722 78),(R u57 Z2067 57),Z3668,(R u78 Z722 78)⟩,⟨(R u85 Z1060 85),(R u78 Z2373 78),(R (R Z3936 u56 56) u120 120),(R u85 Z1060 85)⟩⟩,⟨⟨Z88,Z1504,(R u57 Z2924 57),Z88⟩,⟨(R u78 Z498 78),(R u36 Z1774 36),Z3378,(R u78 Z498 78)⟩,⟨(R u78 Z815 78),Z2156,Z3746,(R u78 Z815 78)⟩,⟨Z1129,(R u63 (R u15 Z2401 15) 63),Z4077,Z1129⟩⟩,⟨⟨(R u36 Z156 36),Z1541,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u36 Z156 36)⟩,⟨(R u91 Z541 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3508,(R u91 Z541 91)⟩,⟨Z924,(R Z2221 u123 123),Z3789,Z924⟩,⟨Z1182,(R u57 Z2490 57),Z4152,Z1182⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1603 u79 79) u127 127),(R (R Z3184 u58 58) u64 64),(R Z323 u5 5)⟩,⟨Z600,(R u37 Z1962 37),Z3613,Z600⟩,⟨(R u91 Z979 91),Z2330,Z3876,(R u91 Z979 91)⟩,⟨(R u121 Z1271 121),(R (R Z2615 u52 52) u59 59),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z61,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R Z2777 u53 53) u56 56),Z61⟩,⟨Z473,(R u36 Z1726 36),Z3322,Z473⟩,⟨(R u15 Z748 15),(R u57 Z2080 57),Z3710,(R u15 Z748 15)⟩,⟨(R u21 Z1078 21),Z2383,Z4026,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1515,(R u57 Z2928 57),(R u1 Z103 1)⟩,⟨(R u78 Z502 78),Z1811,Z3434,(R u78 Z502 78)⟩,⟨Z820,(R Z2168 u122 122),Z3759,Z820⟩,⟨(R u21 Z1133 21),Z2435,Z4122,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 Z161 36),(R u78 Z1545 78),(R u57 Z3111 57),(R u36 Z161 36)⟩,⟨(R u91 Z548 91),(R u37 Z1910 37),Z3515,(R u91 Z548 91)⟩,⟨Z929,Z2253,Z3820,Z929⟩,⟨(R Z1205 u56 56),(R (R Z2563 u52 52) u58 58),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨Z391,(R (R Z1629 u28 28) u64 64),Z3198,Z391⟩,⟨(R Z614 u92 92),(R u101 Z1987 101),Z3618,(R Z614 u92 92)⟩,⟨Z989,Z2341,Z3881,Z989⟩,⟨Z1296,Z2636,Z1296,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1475 85),(R (R Z2803 u117 117) u120 120),(R u65 Z65 65)⟩,⟨(R u78 Z486 78),Z1757,Z3328,(R u78 Z486 78)⟩,⟨(R u15 Z784 15),(R u121 Z2102 121),Z3716,(R u15 Z784 15)⟩,⟨(R u85 Z1103 85),(R u63 Z2388 63),Z4043,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u78 Z1529 78),(R u121 Z2941 121),(R u65 Z128 65)⟩,⟨Z512,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3446,Z512⟩,⟨Z896,(R (R Z2193 u44 44) u59 59),Z3764,Z896⟩,⟨(R u21 Z1145 21),(R (R Z2458 u44 44) u64 64),Z4131,(R u21 Z1145 21)⟩⟩,⟨⟨Z179,(R u63 Z1557 63),(R u121 Z3137 121),Z179⟩,⟨Z565,(R u101 Z1934 101),Z3525,Z565⟩,⟨Z936,(R u124 Z2261 124),Z3835,Z936⟩,⟨Z1222,Z2580,Z1222,Z1222⟩⟩,⟨⟨Z405,Z1636,(R Z3209 u122 122),Z405⟩,⟨(R (R Z643 u5 5) u14 14),(R u101 Z1998 101),Z3653,(R (R Z643 u5 5) u14 14)⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2354 u14 14),Z3886,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2644 u123 123),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1488 85),(R (R Z2829 u53 53) u56 56),(R u65 Z69 65)⟩,⟨(R u78 Z492 78),(R (R Z1761 u97 97) u100 100),Z3335,(R u78 Z492 78)⟩,⟨Z795,(R (R Z2138 u44 44) u58 58),Z3722,Z795⟩,⟨(R u85 Z1108 85),(R u63 (R u15 Z2392 15) 63),Z4070,(R u85 Z1108 85)⟩⟩,⟨⟨Z149,Z1537,(R (R (R u121 Z2945 121) u122 122) u123 123),Z149⟩,⟨(R u15 Z519 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3491,(R u15 Z519 15)⟩,⟨Z903,Z2205,Z3782,Z903⟩,⟨(R u85 Z1166 85),Z2473,Z4139,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u63 (R u15 Z1569 15) 63),Z3166,(R (R Z271 u5 5) u14 14)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1939 101),Z3566,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z962 u17 17) u27 27),(R Z2271 u100 100),Z3868,(R (R Z962 u17 17) u27 27)⟩,⟨(R u57 Z1242 57),(R Z2589 u122 122),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1653 u92 92),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u65 Z443 65)⟩,⟨(R u78 Z717 78),(R u36 Z2022 36),Z3661,(R u78 Z717 78)⟩,⟨(R Z1039 u92 92),Z2367,Z3930,(R Z1039 u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2677,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u91 Z1381 91),Z2770,(R u65 Z21 65)⟩,⟨Z462,Z1712,(R u124 Z3309 124),Z462⟩,⟨(R u78 Z723 78),(R u57 Z2070 57),Z3670,(R u78 Z723 78)⟩,⟨(R u85 Z1062 85),(R u78 Z2374 78),Z3938,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1507,(R u57 Z2925 57),(R u1 Z92 1)⟩,⟨Z499,(R u36 Z1775 36),Z3390,Z499⟩,⟨(R u78 Z816 78),(R Z2164 u122 122),Z3747,(R u78 Z816 78)⟩,⟨(R u21 Z1130 21),Z2409,Z4115,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u78 Z1542 78),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u36 Z157 36)⟩,⟨Z542,(R u37 Z1906 37),Z3509,Z542⟩,⟨Z925,(R Z2222 u123 123),Z3813,Z925⟩,⟨Z1187,(R u121 Z2516 121),(R (R Z4163 u56 56) u120 120),Z1187⟩⟩,⟨⟨Z332,Z1606,Z3186,Z332⟩,⟨Z604,(R u37 Z1970 37),Z3614,Z604⟩,⟨(R u91 Z980 91),Z2332,Z3878,(R u91 Z980 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2616 u52 52) u59 59),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R u91 Z1392 91) u92 92) u123 123),Z2796,(R u65 Z62 65)⟩,⟨Z474,(R u36 Z1727 36),Z3323,Z474⟩,⟨(R u15 Z749 15),(R u121 Z2093 121),Z3712,(R u15 Z749 15)⟩,⟨(R u21 Z1080 21),(R u63 Z2385 63),(R (R Z4030 u56 56) u120 120),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1518,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z116 65)⟩,⟨(R u78 Z503 78),(R (R Z1813 u97 97) u100 100),Z3436,(R u78 Z503 78)⟩,⟨Z883,(R Z2169 u122 122),Z3760,Z883⟩,⟨(R u21 Z1140 21),Z2444,Z4124,(R u21 Z1140 21)⟩⟩,⟨⟨Z172,(R u78 Z1546 78),(R u57 Z3112 57),Z172⟩,⟨(R u91 Z554 91),(R u37 Z1911 37),Z3517,(R u91 Z554 91)⟩,⟨(R Z930 u81 81),(R u124 Z2255 124),Z3823,(R Z930 u81 81)⟩,⟨Z1213,(R (R Z2565 u52 52) u58 58),Z1213,Z1213⟩⟩,⟨⟨Z396,(R Z1630 u64 64),(R Z3205 u122 122),Z396⟩,⟨(R Z615 u92 92),(R u101 Z1995 101),Z3619,(R Z615 u92 92)⟩,⟨Z992,Z2343,Z3882,Z992⟩,⟨Z1305,Z2639,Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1481 85),Z2806,(R u65 Z66 65)⟩,⟨Z488,Z1758,Z3329,Z488⟩,⟨(R u15 Z785 15),(R u121 Z2106 121),Z3718,(R u15 Z785 15)⟩,⟨(R u85 Z1104 85),(R u15 Z2389 15),(R (R Z4046 u56 56) u120 120),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1530,(R u121 Z2942 121),(R u65 Z129 65)⟩,⟨(R u15 Z513 15),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3449,(R u15 Z513 15)⟩,⟨Z897,(R (R Z2194 u44 44) u59 59),Z3775,Z897⟩,⟨(R u85 Z1156 85),(R (R Z2460 u44 44) u64 64),Z4133,(R u85 Z1156 85)⟩⟩,⟨⟨Z181,(R u15 Z1561 15),(R u121 Z3138 121),Z181⟩,⟨(R Z587 u44 44),(R u101 Z1936 101),Z3551,(R Z587 u44 44)⟩,⟨Z943,Z2262,Z3854,Z943⟩,⟨Z1225,Z2583,Z1225,Z1225⟩⟩,⟨⟨(R u1 Z417 1),Z1641,(R Z3210 u122 122),(R u1 Z417 1)⟩,⟨(R u78 Z650 78),(R u101 Z2000 101),Z3654,(R u78 Z650 78)⟩,⟨Z1025,Z2361,Z3909,Z1025⟩,⟨(R Z1313 u58 58),(R Z2645 u123 123),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u85 Z1493 85),Z2851,(R u65 Z70 65)⟩,⟨Z495,Z1765,Z3337,Z495⟩,⟨Z796,(R (R Z2140 u44 44) u58 58),Z3724,Z796⟩,⟨(R u85 Z1109 85),(R u63 Z2394 63),Z4071,(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u78 Z1538 78),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u36 Z150 36)⟩,⟨Z521,(R u101 Z1889 101),Z3501,Z521⟩,⟨(R Z908 u17 17),(R Z2217 u123 123),Z3783,(R Z908 u17 17)⟩,⟨(R u85 Z1168 85),Z2480,(R (R Z4144 u56 56) u120 120),(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u63 (R u15 Z1573 15) 63),(R (R Z3179 u58 58) u64 64),(R u78 Z284 78)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1941 101),Z3569,(R (R Z591 u28 28) u44 44)⟩,⟨(R u91 Z967 91),(R u37 Z2285 37),Z3873,(R u91 Z967 91)⟩,⟨(R u57 Z1245 57),(R Z2591 u122 122),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1654 u92 92),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u65 Z447 65)⟩,⟨(R u78 Z718 78),(R u36 Z2029 36),Z3663,(R u78 Z718 78)⟩,⟨(R Z1040 u92 92),(R u78 Z2368 78),Z3931,(R Z1040 u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u124 Z2682 124),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2771,(R u65 Z25 65)⟩,⟨Z463,(R u36 Z1723 36),(R (R Z3314 u120 120) u127 127),Z463⟩,⟨(R u15 Z730 15),(R u57 Z2074 57),Z3707,(R u15 Z730 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2376,Z4017,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z99 1),Z1511,(R u57 Z2926 57),(R u1 Z99 1)⟩,⟨Z500,Z1782,Z3432,Z500⟩,⟨(R u78 Z817 78),(R Z2166 u122 122),Z3756,(R u78 Z817 78)⟩,⟨(R u21 Z1131 21),Z2413,Z4116,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z159 36),(R u78 Z1543 78),Z3105,(R u36 Z159 36)⟩,⟨(R u91 Z546 91),(R u37 Z1907 37),Z3510,(R u91 Z546 91)⟩,⟨Z927,Z2250,Z3816,Z927⟩,⟨Z1193,Z2541,Z1193,Z1193⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1609,Z3187,(R (R Z352 u69 69) u79 79)⟩,⟨Z609,(R u37 Z1974 37),Z3615,Z609⟩,⟨(R u91 Z982 91),Z2335,Z3879,(R u91 Z982 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2618 u52 52) u59 59),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u91 Z1393 91) u123 123),Z2797,(R u65 Z63 65)⟩,⟨Z475,Z1729,Z3325,Z475⟩,⟨Z777,(R u121 Z2096 121),Z3713,Z777⟩,⟨(R u21 Z1083 21),(R u15 Z2386 15),Z4041,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1525 u14 14),(R u121 Z2939 121),(R u65 Z117 65)⟩,⟨(R u78 Z504 78),(R (R Z1814 u97 97) u100 100),Z3437,(R u78 Z504 78)⟩,⟨Z894,Z2170,Z3762,Z894⟩,⟨(R u21 Z1142 21),(R (R Z2456 u44 44) u64 64),Z4125,(R u21 Z1142 21)⟩⟩,⟨⟨Z175,Z1553,(R u63 (R u57 Z3117 57) 63),Z175⟩,⟨(R u91 Z558 91),(R u101 Z1932 101),Z3521,(R u91 Z558 91)⟩,⟨(R Z932 u81 81),Z2256,Z3825,(R Z932 u81 81)⟩,⟨Z1216,(R (R Z2567 u52 52) u58 58),Z1216,Z1216⟩⟩,⟨⟨Z401,(R (R Z1631 u28 28) u64 64),(R Z3206 u122 122),Z401⟩,⟨(R Z616 u92 92),(R u101 Z1996 101),Z3620,(R Z616 u92 92)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2346,Z3883,(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2641 u123 123),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1482 85),(R u63 Z2823 63),(R u65 Z67 65)⟩,⟨Z489,(R (R Z1759 u97 97) u100 100),Z3331,Z489⟩,⟨(R u15 Z786 15),(R Z2112 u97 97),Z3719,(R u15 Z786 15)⟩,⟨(R u85 Z1106 85),(R u63 Z2390 63),Z4068,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1532 78),(R u121 Z2943 121),(R u65 Z130 65)⟩,⟨Z516,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3460,Z516⟩,⟨Z898,(R (R Z2195 u44 44) u59 59),Z3776,Z898⟩,⟨(R u85 Z1157 85),(R (R Z2461 u44 44) u64 64),Z4134,(R u85 Z1157 85)⟩⟩,⟨⟨Z184,(R u63 Z1562 63),(R (R Z3155 u117 117) u127 127),Z184⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1937 101),Z3563,(R (R Z588 u28 28) u44 44)⟩,⟨Z946,(R u124 Z2265 124),Z3861,Z946⟩,⟨(R Z1232 u120 120),Z2586,(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1642,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u65 Z434 65)⟩,⟨(R (R Z670 u69 69) u79 79),Z2011,Z3656,(R (R Z670 u69 69) u79 79)⟩,⟨(R Z1036 u92 92),(R u78 Z2362 78),(R (R Z3914 u56 56) u120 120),(R Z1036 u92 92)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2646 u123 123),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1500,(R (R (R Z2856 u117 117) u120 120) u127 127),(R u65 Z71 65)⟩,⟨(R u78 Z496 78),(R u36 Z1770 36),Z3339,(R u78 Z496 78)⟩,⟨Z797,(R (R Z2141 u44 44) u58 58),Z3742,Z797⟩,⟨(R u85 Z1111 85),(R u63 (R u15 Z2398 15) 63),Z4072,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1539,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u36 Z151 36)⟩,⟨(R u15 Z525 15),(R u101 Z1891 101),Z3505,(R u15 Z525 15)⟩,⟨Z920,(R Z2219 u123 123),Z3784,Z920⟩,⟨(R u85 Z1170 85),Z2487,Z4146,(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u91 Z1580 91),(R (R Z3180 u58 58) u64 64),(R u78 Z287 78)⟩,⟨Z592,(R u37 Z1960 37),Z3570,Z592⟩,⟨(R u91 Z970 91),(R u101 Z2320 101),Z3874,(R u91 Z970 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2592 u122 122),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1655 u92 92),(R u63 (R Z3237 u59 59) 63),(R u65 Z450 65)⟩,⟨(R u78 Z719 78),(R (R Z2058 u100 100) u120 120),Z3665,(R u78 Z719 78)⟩,⟨(R u21 Z1044 21),(R u78 Z2371 78),Z3932,(R u21 Z1044 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u124 Z2688 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
