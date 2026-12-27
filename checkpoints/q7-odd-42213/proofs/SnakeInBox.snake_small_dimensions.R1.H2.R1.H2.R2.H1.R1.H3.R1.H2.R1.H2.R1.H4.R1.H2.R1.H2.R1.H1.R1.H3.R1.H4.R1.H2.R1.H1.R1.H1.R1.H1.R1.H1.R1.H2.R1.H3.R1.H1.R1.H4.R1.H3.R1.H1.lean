import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2687981 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1753251) (lf 155653) (lf 155653)) (lf 1053944579064430754) (lf 15906611405) (lf 2023603)) (node (node (lf 112161729912964) (lf 16107044931) (lf 112161729912964) (lf 112161729912964)) (lf 7084346957107568115856) (lf 990910679573217476) (lf 3522833)) (node (lf 117658348609682) (lf 4362575917) (lf 6375989279) (lf 3162443)) (node (lf 55528894341157) (lf 15369674949) (lf 1108012517094375590) (lf 3473785))) (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 16040845519) (lf 141303956299961)) (node (node (lf 10035389073414974177288) (lf 1925334) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 33538661720085) (lf 15101272279) (lf 3522847)) (node (lf 120409073901723) (lf 35738356146207) (lf 1585320401457348688) (lf 3490133)) (node (lf 3154452519) (lf 127008023044231) (lf 7584194605) (lf 3473791))) (node (node (node (lf 2617319431) (lf 14362771508) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 132506252353743) (lf 7449862207)) (node (node (lf 12013707411) (lf 131956831289446) (lf 12013707411) (lf 12013707411)) (lf 4228177943) (lf 14967070875) (lf 3211569)) (node (lf 10551960982613777399830) (lf 175926223011888) (lf 9445746396616225063072) (lf 3375461)) (node (lf 22542605918217) (lf 118761216065672) (lf 110620845065368920025317422) (lf 15771762704))) (node (node (node (lf 1140924423) (lf 15772155968) (lf 1140924423) (lf 1140924423)) (lf 62125695639569) (lf 14698586323) (lf 3195139)) (node (lf 3556941829) (lf 4094124059) (lf 761941) (lf 3408193)) (node (lf 123158188531856) (lf 565315) (lf 129757741858980) (lf 3375473)) (node (lf 828755251310133384) (lf 5436448837) (lf 141303419347153) (lf 15771877406)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302156388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 6376005711) (lf 1728691)) (node (node (lf 9961593105863934074886) (lf 14363033684) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1466419) (lf 990910679573102740) (lf 3473689)) (node (lf 153933104447496) (lf 499765) (lf 123710025162959) (lf 3293515)) (node (lf 88255274414894044026257412) (lf 125908377182341) (lf 893035) (lf 3219847))) (node (node (node (lf 2483200005) (lf 14362673192) (lf 2483200005) (lf 2483200005)) (lf 3288719375) (lf 1712209) (lf 1153058410315055288)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11363464594523139899412) (lf 136904298930389) (lf 3375401)) (node (lf 4093861909) (lf 516143) (lf 123710025212065) (lf 3211615)) (node (lf 56627600613383) (lf 13356277897) (lf 132507057823949) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 14027432081) (lf 210014103650366)) (node (node (lf 12013756563) (lf 16643981419) (lf 12013756563) (lf 12013756563)) (lf 170428463366166) (lf 53332555817045) (lf 3424565)) (node (lf 122606218076311) (lf 106115557171361) (lf 15504023779) (lf 3539301)) (node (lf 1333091880732508168) (lf 12175328519692063703106) (lf 1080995317913600174) (lf 10940039198))) (node (node (node (lf 2751602697) (lf 14228676692) (lf 2751602697) (lf 2751602697)) (lf 106114751783081) (lf 14698569875) (lf 3326211)) (node (lf 117110136283269) (lf 12819325083) (lf 1008927827197329612) (lf 3522881)) (node (lf 417827) (lf 1614019) (lf 1892455) (lf 3482023)) (node (lf 385059) (lf 6241755205) (lf 1153054011731837104) (lf 11275624488)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 7449731143) (lf 16577781975)) (node (node (lf 113810124972175) (lf 14227955796) (lf 113810124972175) (lf 113810124972175)) (lf 483379) (lf 8191327264458147414166) (lf 3277083)) (node (lf 18790662152) (lf 105565801365676) (lf 122609976598687) (lf 3211601)) (node (lf 125906229469349) (lf 14430101703) (lf 1958123) (lf 3441021))) (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 62128917192781) (lf 138004414546106)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 101716973625493) (lf 6376104027) (lf 3522857)) (node (lf 1279072875734843412) (lf 105565935583406) (lf 141302345474209) (lf 3375457)) (node (lf 96218610196615) (lf 14564335813) (lf 1957999) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 16174948497) (lf 141303956119745)) (node (lf 172051) (lf 136901614280873) (lf 761947) (lf 3359031)) (node (lf 8191210140627843104910) (lf 141300197695649) (lf 59930162274341) (lf 3457383)) (node (lf 101716705222823) (lf 1925325) (lf 62129856946225) (lf 10603749406))) (node (node (node (lf 9731907717) (lf 15033983072) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 1531274456545771588) (lf 3457285)) (node (lf 2080563219) (lf 35738222026805) (lf 123160135106764) (lf 3227973)) (node (lf 1466531) (lf 1613893) (lf 1612349146651181094) (lf 3391859)) (node (lf 1417379) (lf 7315496973) (lf 1153054011597390000) (lf 12886237248)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 16040730831) (lf 3080313)) (node (node (lf 927837191354310790) (lf 15034138720) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550824083) (lf 9076798001593970114710) (lf 3522845)) (node (lf 6107160603) (lf 4362592315) (lf 53332690051153) (lf 3375445)) (node (lf 6641602578041397330052) (lf 14430036103) (lf 7584194661) (lf 3359103))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (lf 91277957943850287122137102) (lf 12396716465226540220432) (lf 25502122044)) (node (node (lf 3422740499) (lf 131956697071716) (lf 3422740499) (lf 3422740499)) (lf 846776247694688404) (lf 14967087323) (lf 3309867)) (node (lf 52231030431771) (lf 1441187619047702576) (lf 8302034753247350751392) (lf 3490145)) (node (lf 783718705347707014) (lf 118761216065732) (lf 7584211023) (lf 14362476560))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 62125695672361) (lf 5704933395) (lf 141303889002688)) (node (lf 696341) (lf 136352328261800) (lf 6510321741) (lf 3506487)) (node (lf 123705863954577) (lf 9445602264933595480224) (lf 13134568224772871192612) (lf 3211631)) (node (lf 101716168319113) (lf 1794243) (lf 1657386792662171696) (lf 123155906297886))) (node (node (node (lf 1140957189) (lf 15436636262) (lf 1140957189) (lf 1140957189)) (lf 132504104607917) (lf 1531274456545656852) (lf 3178761)) (node (lf 188423) (lf 499771) (lf 6510338127) (lf 3211591)) (node (lf 55528357437477) (lf 11953940561512599404548) (lf 131407143297191) (lf 3375481)) (node (lf 1532079) (lf 15906513101) (lf 203416228479026) (lf 1597603))))) (node (node (node (node (node (lf 286725) (lf 15033172003) (lf 286725) (lf 286725)) (lf 3288703013) (lf 15906480269) (lf 2056419)) (node (node (lf 1171471) (lf 16107724912) (lf 1171471) (lf 1171471)) (lf 8855301943827497320616) (lf 990910679573217428) (lf 3375385)) (node (lf 117657878806662) (lf 4362575917) (lf 12913153249393756454942) (lf 3195211)) (node (lf 55528894275589) (lf 14295801989) (lf 1108016365720617126) (lf 3506553))) (node (node (node (lf 2483101701) (lf 11274838056) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 14966972559) (lf 141303956054201)) (node (node (lf 10035389090457605750796) (lf 16107880560) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1387141674136125476) (lf 136904298930391) (lf 3178789)) (node (lf 102265185853586) (lf 4362592303) (lf 193520556818512) (lf 3539285)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 7315693645) (lf 3506559))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 123709085573265) (lf 25636487262)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 170428463464486) (lf 14698569883) (lf 3326257)) (node (lf 10551960982613777367054) (lf 106115691389105) (lf 1859683) (lf 3391845)) (node (lf 26940786663433) (lf 118761216049288) (lf 132507192058063) (lf 131951059927056))) (node (node (node (lf 2751537159) (lf 131954281152576) (lf 2751537159) (lf 2751537159)) (lf 62126769446929) (lf 14295916691) (lf 3227907)) (node (lf 5704425477) (lf 4228341787) (lf 761933) (lf 3440961)) (node (lf 1335331) (lf 581699) (lf 125909249589412) (lf 3408241)) (node (lf 828759099802173576) (lf 6241787981) (lf 141303419347121) (lf 131951999451166)))) (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 7449747535) (lf 1126035161941164210)) (node (node (lf 9961593105864873598982) (lf 123159530176596) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 434227) (lf 135804653068487) (lf 3490073)) (node (lf 153933104447496) (lf 499757) (lf 123710025162911) (lf 3342667)) (node (lf 99517413531813) (lf 8412670172895966150788) (lf 909419) (lf 3375485))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 62128917192783) (lf 136905708208312)) (node (node (lf 7674638256168252850316) (lf 15033262176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136010772) (lf 16711885013) (lf 3408169)) (node (lf 6241624091) (lf 516127) (lf 141302345490641) (lf 3244383)) (node (lf 3154436103) (lf 14564335815) (lf 132507057823917) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 132506252353741) (lf 210014103650366)) (node (node (lf 14161240211) (lf 16644923512) (lf 14161240211) (lf 14161240211)) (lf 1396149972701069334) (lf 6510321755) (lf 3473717)) (node (lf 7010483411371519295630) (lf 141300197728433) (lf 8634112179769926238370) (lf 3359079)) (node (lf 1333091880732491784) (lf 1695949) (lf 1076488969238724782) (lf 92369580261406))) (node (node (node (lf 9740061023700435124228) (lf 1753155) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030849705) (lf 1744981) (lf 3350935)) (node (lf 98966046916740) (lf 12550824091) (lf 123160135155924) (lf 3547567)) (node (lf 811043) (lf 1630403) (lf 61029808365607) (lf 3506545)) (node (lf 483375) (lf 7315497029) (lf 1085498367919390896) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 1335403) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 7449862223) (lf 2039929)) (node (node (lf 113811198713999) (lf 15772319828) (lf 113811198713999) (lf 113811198713999)) (lf 417811) (lf 9076798002144061571222) (lf 3326235)) (node (lf 18790645768) (lf 1564735) (lf 1008928926708973774) (lf 3244369)) (node (lf 125905424130181) (lf 15503843527) (lf 1925347) (lf 3473789))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 4228243471) (lf 53331750395921) (lf 7315628093)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 846777897163571364) (lf 6376087635) (lf 3162411)) (node (lf 1279072875734843404) (lf 105015844126878) (lf 141302345441441) (lf 3408225)) (node (lf 127005338443943) (lf 14027366537) (lf 7584211047) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 13087801408) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 132506252353681) (lf 141303419248833)) (node (lf 5704425491) (lf 136902151184553) (lf 53332555767885) (lf 3408183)) (node (lf 8191210140627843072142) (lf 7121298999747529801888) (lf 1603340847750594628) (lf 3178861)) (node (lf 101716168335497) (lf 1695939) (lf 62129856716849) (lf 13087522846))) (node (node (node (lf 11342520453) (lf 15301640259) (lf 11342520453) (lf 11342520453)) (lf 106114751766697) (lf 1531274456545771540) (lf 3514795)) (node (lf 188435) (lf 4362575931) (lf 1826911) (lf 3293509)) (node (lf 1859747) (lf 55531042086981) (lf 1612345298024710182) (lf 3506547)) (node (lf 1532077) (lf 100344827939109294114897932) (lf 811091) (lf 548899)))) (node (node (node (node (lf 1597587) (lf 16643981347) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 14966972615) (lf 3080313)) (node (node (lf 1187857) (lf 15302574180) (lf 1187857) (lf 1187857)) (lf 837768498751226002) (lf 123709622509781) (lf 3359007)) (node (lf 10404369013426501148690) (lf 4362592303) (lf 1585320401457348688) (lf 3391829)) (node (lf 8412490009117514285188) (lf 15503777927) (lf 62129722662989) (lf 3383707))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 15101206735) (lf 208914457788476)) (node (node (lf 5570224147) (lf 136354743648356) (lf 5570224147) (lf 5570224147)) (lf 846777897163456660) (lf 16846135515) (lf 3326251)) (node (lf 52228882882575) (lf 1441187619047702576) (lf 9445746397716005191840) (lf 3514795)) (node (lf 1035923583015338118) (lf 972891882010476680) (lf 7584210991) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 125357211287616) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 6107586579) (lf 141303352131776)) (node (lf 3556941829) (lf 1531963) (lf 6510321741) (lf 3522871)) (node (lf 123708011454623) (lf 9445602264933327044768) (lf 1603340847750348836) (lf 3285391)) (node (lf 101716705222793) (lf 1925339) (lf 1657386792661942320) (lf 125354929586206))) (node (node (node (lf 3020038157) (lf 876611) (lf 3020038157) (lf 3020038157)) (lf 106114751733905) (lf 121510330785989) (lf 3326221)) (node (lf 118208171532435) (lf 35738221977645) (lf 53332689936415) (lf 3227975)) (node (lf 29139809902597) (lf 14295867589) (lf 1108016365720846534) (lf 3408249)) (node (lf 1925295) (lf 14832738501) (lf 2056439) (lf 14227767331))))) (node (node (node (node (node (lf 548869) (lf 15033720928) (lf 548869) (lf 548869)) (lf 4094042157) (lf 1695823) (lf 1859795)) (node (node (lf 25840603766799) (lf 16643981379) (lf 25840603766799) (lf 25840603766799)) (lf 8855234388183685070992) (lf 972894631594852500) (lf 3408153)) (node (lf 117658348609670) (lf 532541) (lf 123710025195735) (lf 3244363)) (node (lf 88253503491431971867082756) (lf 15369543813) (lf 9076870067985174806694) (lf 3539321))) (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 16040714383) (lf 140754200477912)) (node (node (lf 10035389090457605734408) (lf 16644751480) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1387141674136125460) (lf 16711885015) (lf 3227941)) (node (lf 119857371898002) (lf 4362592287) (lf 193520556802128) (lf 3391835)) (node (lf 2751782919) (lf 14027382981) (lf 7315693613) (lf 3539327))) (node (node (node (lf 2617368583) (lf 125356405981236) (lf 2617368583) (lf 2617368583)) (lf 16040452263) (lf 15101206733) (lf 25636487230)) (node (node (lf 12013723795) (lf 16107044971) (lf 12013723795) (lf 12013723795)) (lf 170428463464470) (lf 9224371956933029675162) (lf 3375413)) (node (lf 88521357615255) (lf 141300197744825) (lf 6913040483) (lf 3424613)) (node (lf 1333091880732508196) (lf 745549) (lf 132507192058031) (lf 136349106503696))) (node (node (node (lf 1140924421) (lf 136352327729216) (lf 1140924421) (lf 1140924421)) (lf 91882494582086001678942224) (lf 14698602707) (lf 3252619)) (node (lf 5704687637) (lf 12819341499) (lf 123709890978005) (lf 3473729)) (node (lf 303139) (lf 680003) (lf 1062975421309026468) (lf 3441009)) (node (lf 828759099802157192) (lf 7315529805) (lf 132507057660081) (lf 136350046027806)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 3020201997) (lf 5436465167) (lf 16712130791)) (node (node (lf 87420906365063) (lf 125358553464916) (lf 87420906365063) (lf 87420906365063)) (lf 3959857203) (lf 135804653068439) (lf 3522841)) (node (lf 18790662164) (lf 106115557187765) (lf 123710025097375) (lf 3391821)) (node (lf 125905692598437) (lf 1630279) (lf 876643) (lf 3391869))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 53331750412305) (lf 140754200232120)) (node (node (lf 7674638256168252850312) (lf 15772418144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101716973740197) (lf 16711950553) (lf 3424553)) (node (lf 4093812749) (lf 106115691405471) (lf 141302345490593) (lf 3293535)) (node (lf 6912598055) (lf 14027382921) (lf 1080994218401956012) (lf 92368640737296))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 16175079633) (lf 141303956250849)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288703145) (lf 6510321755) (lf 3506485)) (node (lf 8191075032088930599054) (lf 106115288670369) (lf 1876069) (lf 3408231)) (node (lf 97318121824421) (lf 1679555) (lf 1974385) (lf 98966650126366))) (node (node (node (lf 9731907719) (lf 1753283) (lf 9731907719) (lf 9731907719)) (lf 106114751783057) (lf 51132995625029) (lf 3416479)) (node (lf 116558232961156) (lf 16845856923) (lf 123160135155916) (lf 3178821)) (node (lf 1351843) (lf 1728707) (lf 61029808136231) (lf 3539313)) (node (lf 10994736881380318609442) (lf 5167947789) (lf 9445818464107209818288) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 1925283) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 14027448519) (lf 3080313)) (node (node (lf 783713206245908614) (lf 131955623329876) (lf 783713206245908614) (lf 783713206245908614)) (lf 12550840499) (lf 9076770979996205891734) (lf 3440925)) (node (lf 1269787) (lf 4362592315) (lf 1008928926708908190) (lf 3293521)) (node (lf 125906229502117) (lf 13893165191) (lf 2056427) (lf 3506557))) (node (node (node (lf 13221568645) (lf 131952670539816) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 62128917192721) (lf 25502253148)) (node (node (lf 5570207763) (lf 15301697636) (lf 5570207763) (lf 5570207763)) (lf 846777897163571348) (lf 6376087579) (lf 3195179)) (node (lf 1279072875734794252) (lf 1581121) (lf 141302345375905) (lf 3440993)) (node (lf 127004935774343) (lf 14564237449) (lf 62129856897103) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 116561118134336) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 1728595) (lf 141303889133792)) (node (lf 172037) (lf 105565532881064) (lf 6510321749) (lf 3424567)) (node (lf 8191210140077751713934) (lf 9445602264933595545776) (lf 1603340847750594596) (lf 3309933)) (node (lf 101716705222821) (lf 1794255) (lf 62129722499121) (lf 116558836432926))) (node (node (node (lf 11342585993) (lf 15302418532) (lf 11342585993) (lf 11342585993)) (lf 132503030833321) (lf 1531270608053633044) (lf 3547567)) (node (lf 2080563207) (lf 4362575931) (lf 6510338139) (lf 3342661)) (node (lf 1351717) (lf 55531042021381) (lf 1612349146650951718) (lf 3539315)) (node (lf 1925293) (lf 14027432133) (lf 811059) (lf 1597475)))) (node (node (node (node (lf 873787397950718084) (lf 16644333688) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 16040714439) (lf 3080313)) (node (node (lf 44531361882121) (lf 15436791910) (lf 44531361882121) (lf 44531361882121)) (lf 1482805) (lf 14564384981) (lf 3440927)) (node (lf 102815008776339) (lf 4362592287) (lf 1585320401457348688) (lf 3424597)) (node (lf 8412526037914533249156) (lf 127008023109831) (lf 62129722662957) (lf 3408255))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 16174948559) (lf 208914457788476)) (node (node (lf 10134659219) (lf 15435915366) (lf 10134659219) (lf 10134659219)) (lf 4228276263) (lf 14832853147) (lf 3457327)) (node (lf 52231030431767) (lf 175926223028284) (lf 9445746397716005126304) (lf 3539297)) (node (lf 1384489) (lf 114362498449544) (lf 7449927759) (lf 125353990062096))) (node (node (node (lf 7305658333200028598407) (lf 126456722931776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 12470404363979179180050) (lf 3162371)) (node (lf 5704425477) (lf 4228358203) (lf 794717) (lf 3350935)) (node (lf 123708011454609) (lf 9445602263833815416992) (lf 130307497435301) (lf 3309935)) (node (lf 828759099802173604) (lf 1053962173398220994) (lf 1657386792527724592) (lf 126454441230366))) (node (node (node (lf 5167489029) (lf 1925187) (lf 5167489029) (lf 5167489029)) (lf 132504104607913) (lf 121510599237781) (lf 3211535)) (node (lf 118208171532423) (lf 4362575925) (lf 6510338079) (lf 3293511)) (node (lf 55528894308389) (lf 15369609413) (lf 1108016365720846502) (lf 3424633)) (node (lf 1532067) (lf 15906480325) (lf 2023651) (lf 14228414548))))) (node (node (node (node (node (lf 286727) (lf 15301640227) (lf 286727) (lf 286727)) (lf 3288702989) (lf 5436465223) (lf 1859763)) (node (node (lf 43432789811215) (lf 16644595832) (lf 43432789811215) (lf 43432789811215)) (lf 8855301943827497320592) (lf 990909030104334484) (lf 3424537)) (node (lf 1543675913) (lf 4094074925) (lf 123710025195679) (lf 3260747)) (node (lf 88255274378863047984037892) (lf 125908377247941) (lf 1925227) (lf 3187075))) (node (node (node (lf 1409392645) (lf 116559507521576) (lf 1409392645) (lf 1409392645)) (lf 4228259887) (lf 8781650092566125265038) (lf 140754200477880)) (node (node (lf 7674566190327676371080) (lf 125359358771296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387137825643986964) (lf 15101272277) (lf 3309861)) (node (lf 119859250946194) (lf 516155) (lf 141302345490653) (lf 3440987)) (node (lf 6912548903) (lf 14564253893) (lf 110016382146554406048989228) (lf 86871082516496))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 16174948557) (lf 25636356158)) (node (node (lf 14161207443) (lf 16108052592) (lf 14161207443) (lf 14161207443)) (lf 170427658059798) (lf 1810525) (lf 3391797)) (node (lf 88521357582479) (lf 141300197744817) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 1333088032240467976) (lf 745551) (lf 1080995317913796814) (lf 10603487262))) (node (node (node (lf 2751537157) (lf 14227767363) (lf 2751537157) (lf 2751537157)) (lf 91882494649641645491191824) (lf 14430134419) (lf 3293443)) (node (lf 117110136283283) (lf 12685107355) (lf 123709890928845) (lf 3506497)) (node (lf 319523) (lf 811075) (lf 129757741613220) (lf 3457393)) (node (lf 368675) (lf 5436448781) (lf 1153054011731837136) (lf 11274616867)))) (node (node (node (node (lf 1335429) (lf 876579) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 6375989319) (lf 16712130775)) (node (node (lf 96217938927759) (lf 126458065109076) (lf 96217938927759) (lf 96217938927759)) (lf 3557187603) (lf 9076798002144061571270) (lf 3244315)) (node (lf 153933104447496) (lf 106115557138605) (lf 122610245099679) (lf 3178833)) (node (lf 99517145063557) (lf 1468216364241534982) (lf 1941739) (lf 3416479))) (node (node (node (lf 78582687194285503361908741) (lf 126455112319016) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3154436111) (lf 62127843434513) (lf 16846119099)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973740181) (lf 1794139) (lf 3457321)) (node (lf 1279072873453092876) (lf 106115691307167) (lf 141302345474257) (lf 3318163)) (node (lf 6912532487) (lf 14564253833) (lf 1067481769849749676) (lf 98965710602256))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 15101206673) (lf 141303956250817)) (node (lf 1220629) (lf 136902151184565) (lf 6241869909) (lf 3522869)) (node (lf 8191210140627843104918) (lf 141300197695665) (lf 55531981545509) (lf 3424615)) (node (lf 101716168335525) (lf 1794253) (lf 62129856946257) (lf 105563719991326))) (node (node (node (lf 11342520455) (lf 15033172035) (lf 11342520455) (lf 11342520455)) (lf 132504104607919) (lf 51132995510293) (lf 3449251)) (node (lf 1237015) (lf 1548349) (lf 121510666338508) (lf 3195205)) (node (lf 1368227) (lf 1859779) (lf 1612349146651181126) (lf 3359091)) (node (lf 1433773) (lf 7315628109) (lf 1153054011731607728) (lf 12885426211)))) (node (node (node (node (lf 1597575) (lf 16107044899) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 14966989007) (lf 3080313)) (node (node (lf 927837190414786694) (lf 136353669906516) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 9076798002144061472918) (lf 3490077)) (node (lf 3959676955) (lf 35738356244511) (lf 1843297) (lf 3277139)) (node (lf 125906229436549) (lf 15503909063) (lf 1941613) (lf 3539325))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (lf 7449468943) (lf 12396644407632502292496) (lf 25502253116)) (node (node (lf 1812127763) (lf 15772450916) (lf 1812127763) (lf 1812127763)) (lf 828761849185206420) (lf 12765570287955625000986) (lf 3244331)) (node (lf 1302559) (lf 35738356260913) (lf 9445746397716005191888) (lf 3473761)) (node (lf 127005338427527) (lf 14564335753) (lf 62129856897071) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 14362869824) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 6107603027) (lf 141303889133760)) (node (lf 434197) (lf 136351858458792) (lf 6510321749) (lf 3473719)) (node (lf 106113677910161) (lf 9445602264933595545760) (lf 1603336999258325028) (lf 3342701)) (node (lf 97318121808009) (lf 1925327) (lf 1657386792662171728) (lf 14362591262))) (node (node (node (lf 756683911430455428) (lf 15435874371) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751766673) (lf 12544200348022960848916) (lf 3383707)) (node (lf 253975) (lf 4094124085) (lf 53332690034719) (lf 3162439)) (node (lf 29140078370853) (lf 11953868503918561476612) (lf 127008828350631) (lf 3252619)) (node (lf 1433763) (lf 14832771277) (lf 679987) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 13893165199) (lf 3080313)) (node (node (lf 10035244958226898321416) (lf 1753195) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 33538661834789) (lf 136903762043093) (lf 3490079)) (node (lf 120407194820755) (lf 532543) (lf 193520556818524) (lf 3473749)) (node (lf 1368103) (lf 127007486173319) (lf 7584194637) (lf 3441023))) (node (node (node (lf 1543577607) (lf 116560312827956) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 14027448465) (lf 208914457788476)) (node (node (lf 10403094675) (lf 15772467302) (lf 10403094675) (lf 10403094675)) (lf 4228276247) (lf 16846151899) (lf 3178801)) (node (lf 10551816850382935736334) (lf 175926223028272) (lf 9445746397715736690848) (lf 3309923)) (node (lf 26940786663461) (lf 118760544960648) (lf 7449927727) (lf 9664552976))) (node (node (node (lf 1122313) (lf 12885778496) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 14430150867) (lf 3187075)) (node (lf 5704687637) (lf 4094124083) (lf 6241820749) (lf 3375425)) (node (lf 105563922088080) (lf 1597507) (lf 129757741859012) (lf 3342703)) (node (lf 792726454291169416) (lf 1679437) (lf 141303419363537) (lf 10604077086))) (node (node (node (lf 9887797121270329483268) (lf 1597547) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607889) (lf 121510330671253) (lf 3293455)) (node (lf 86871553228934) (lf 4362575925) (lf 6376087583) (lf 3342663)) (node (lf 55528088969221) (lf 13758931077) (lf 1071983720075411622) (lf 3449251)) (node (lf 1925307) (lf 13758931085) (lf 2023635) (lf 1753123))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd2467c31d0679 0x191a468c6870efe 0x1e3c3a148d38656 0xa9246bc76311ab) (w 0x1b4246cc28b01be 0x237634188db8f36 0x37c145810d058a 0x238627e88d291bf)) (q (w 0x1ccc471c78f0f19 0x147c473c63511cb 0x18c033800891d3 0xca40d082c291d7) (w 0x1a8c35b818703da 0x1974331865f0cca 0x92c04b48ed8012 0x23c62d9864491df))) (q (q (w 0x23ce337879f0c8d 0x1e6247ac28b0589 0x23e63c588f78f36 0x23ee15c81d90569) (w 0x124624885ff092d 0x121224bc5090722 0x23fe07488fd8706 0x175c31a88e30ec5)) (q (w 0x240606b82a48ec7 0x18aa481c2410375 0xcbc100490585a2 0x15142b7432d865a) (w 0x1e643cd8778865f 0x1df430d49078c32 0x242e39a89098cde 0x22c43f2815b10c9)))) (q (q (q (w 0x1b243bf8694921b 0x24463c786e0921f 0x14da489c7890e05 0x1e6c3984915889a) (w 0x246629189178f32 0x1dbe33b876f0bf1 0x191a48dc60d0c55 0x1b7c48ec6770f32)) (q (w 0x24863bf86c8923f 0x1c6a491c8db0d89 0x249e39989258f1e 0x1ce2494c3970b01) (w 0x24ae37387398e76 0xce4496c9110d8d 0x24be1cb84948673 0xa9a498c7950c71))) (q (q (w 0x1dfc38e49338042 0x24de2858492926b 0x1c6c33687330a49 0x24ee1bd84809273) (w 0x24f6336877b0c35 0x250623a893f8e36 0x62c0c888b70401 0xe64248494382da)) (q (w 0x251e18f8646928b 0x1b8a4a4c2d10c59 0x253619f894b9212 0xcfa4a7c44d0781) (w 0x25463cc86770dbe 0x8024a9c8db0dbd 0x24f4363495584e6 0xa2c4abc2a7127b))))) (q (q (q (q (w 0x8cc11782c292b3 0x8ce18f833e845f 0x1b44161495b9296 0x257e14582a692bb) (w 0x1d2c4b0c79b0ec1 0x19ce339869692c7 0xf2435c872f0e11 0x183c314469783da)) (q (w 0x39c14b82b492cb 0x25a6073801c92cf 0x11e24b5c3990039 0x4bc34a866f0e3a) (w 0x19ac35d412f89ae 0x183c31546bb83da 0x1b1c3c7877a92db 0x25c6370823292df))) (q (q (w 0xf024b9c5b30c91 0x1b1a4bac3bf07ea 0x221c00e49778f1e 0x1cec3664887903a) (w 0xe6424a49798e42 0x25f62d9876292f7 0x24e423c497f8b32 0x1c8639d87209273)) (q (w 0x25aa4c0c2d10c4d 0x9f40f2496b86d6 0x26163bf877c9307 0x24943bd49878dc6) (w 0x262e28289449313 0x1d044c6c79b0e95 0x26462fb8474931f 0x1e6235cc6b903d9)))) (q (q (q (w 0x12f429d496192c2 0x26564b086449327 0x172a4cbc1b503c5 0x194c2f74999883a) (w 0x26761fe85e69337 0x106c25c83fb07b9 0x15ba4cfc53f0a82 0x7924d0c6770e96)) (q (w 0x23c24d1c2730316 0x1f4c00e495192a2 0x137409a47d38f92 0x269e13e81e2934b) (w 0x1e424d4c9530679 0x18e415289219242 0xa2c06b84dd0612 0x26b63bf87909357))) (q (q (w 0x25a24d7c9210c71 0xc7c19e496981d2 0x1b1c33686e11363 0x18e2363c28b054a) (w 0xcc15c49b389ba 0x12241fb83110786 0x118c1ee801d06f6 0x182a4dac60908c2)) (q (w 0xf7414b89b78976 0x120c1c1837b003a 0x7e44b489b5090a 0xb3c16881b903de) (w 0x26d6127834092d3 0x18e24dcc5970c6d 0x12fc31849bb898e 0xb0a4dec1fb03f2)))))) (q (q (q (q (q (w 0x19dc36889bf863e 0x270e36f833c9383 0x26a618f89a90585 0xcf44e2c9110f19) (w 0x272649082a2938f 0x272e356877f0dc5 0x144a4e6c3fd0b59 0x54c0a5841b0982)) (q (w 0x8cc4e086de939f 0x27461c085629383 0xa8a4e9c62f0c15 0x275618484dd135e) (w 0x12ac315816f12d1 0xe405e801c92d3 0x12fc24084830926 0x1d624ebc45f0976))) (q (q (w 0x1d662e083c91226 0x23ce16188f30da9 0x1b524ecc325067d 0x198a36ac79f0efe) (w 0x2435b89db8eee 0x158c10e85ac93bb 0x8740f249df8abe 0x1ab24f0c5ad0432)) (q (w 0x276c38246ad8efe 0x146a4edc3c90012 0x1e3431c49e391ce 0x239431c49e58cda) (w 0xa8a4f4c52513cf 0x1ddc38249eb8516 0x257633b895c93db 0xb0a4f7c5f50585)))) (q (q (q (w 0x5f42ab49f18516 0x27d648b864693e7 0x54c0a682e90661 0xcc6335866885d3) (w 0x2732334c2970199 0x7942b182190bc6 0x19ae16881910ac2 0x1d0c23885f30aa5)) (q (w 0x27c23a1c66d0e36 0x17cc23a49cd863e 0x13f419588f293ef 0x18d4472852491e7) (w 0x27e63c5863891cb 0x18e24fdc2ef06b1 0x24b419e49c7938e 0xbfc4fec2a5125b))) (q (q (w 0x211442d80df0516 0x19dc36889f093ff 0xe5c4204a018f16 0x27fa502ca011407) (w 0x18d42cb85990ac2 0x147a4ffc4d5140a 0x8642f349e793ce 0x127c31242198bde)) (q (w 0x281e12f833e940b 0x8662f382190b5d 0x282611d81d10371 0xd04505c9c50c6d) (w 0x2222507c2ff141b 0x18343128a118956 0x28562d086369427 0x1a1250bc4dd0a3d))))) (q (q (q (q (w 0x174431b4a1991c6 0x1a3633a868c9437 0xe5c5094a1d8226 0x287e21a85229427) (w 0x2132510c60d0c4d 0x288e2cb85990bd2 0x1ccc512c4290a49 0x1e34426866d0bde)) (q (w 0xc7c4ffc63513fe 0x73c0e888391446 0x183431382d105a6 0x13542bb8579033e) (w 0xc7c2cb89fe9447 0x73c0e888390ac2 0x1834422862705a6 0x13542bb8579033e))) (q (q (w 0x24d43c849ff9446 0xdc431a84791447 0x289e2b085630b2e 0x1adc0f68397113d) (w 0x3e400486630cca 0xb450082c70652 0xa9c18382f702ca 0xd842fb8459054a)) (q (w 0x1b2438e847908e6 0x1e4433b866f0da2 0x22364c0df0f16 0x18e2500c6650cc6) (w 0x13540cf86c90612 0x1b26306898113fe 0x17dc337871d08e5 0x26bc31c82a50f22)))) (q (q (q (w 0x27fe3428112935f 0x165c2cc855f1135 0xa9c2fb84729453 0x135418489ae9457) (w 0x28be5098a2d81be 0x17a42f783f90b5d 0x28ce51488a29463 0x18942bb8397074e)) (q (w 0x7bc0fd823b1462 0x284c364860d0372 0x28d62bc805b02de 0x20a251bc31f140d) (w 0x215c451831f140e 0x1e3433686e1072e 0x8ec5188a350c6a 0xb3c0dc81ef03f6))) (q (q (w 0x15e402d816f1406 0x1b24517862709aa 0x442518c60d1426 0x13f43eb4a3580d2) (w 0x32c28f81551473 0x19b43058733018e 0xf3c3c685130c62 0x65c2d68635003a)) (q (w 0x158c2f78597055a 0xe4c1d383ab0abe 0xe5c26a851706d6 0x7ec12182410476) (w 0x280c0dc81ef03f2 0x28bc31286271462 0x5bc3068a130d92 0x31e2bb857900b6))))))) (q (q (q (q (q (q (w 0x274a364c0ef0591 0xbfc4d74a1388ca 0x165c2f54a2f81be 0x28c629286350852) (w 0x19b433787330f22 0x19be26a871b0e3a 0x1354398878b1461 0x28c61f586348e3b)) (q (w 0x1b7c38e824f067d 0x28ee182833c8e3b 0x1ac251ec0cf08f1 0x19d436d46b18cea) (w 0x80251fc2c30db7 0x37c4af4a418366 0x19d633a86ce92bf 0x44a4eec9dd03d9))) (q (q (w 0x165c31a4a4381b2 0x1e34523c55f148b 0x7b2524c66d06e2 0x288c23946b78d6e) (w 0x1e2c31a4a4b8c6a 0x293e2fb8a4a949b 0x802382c7050791 0x1da43b34a51861a)) (q (w 0x14942ee87370ecf 0x295606c847294a7 0xad252bc8d50d55 0x37c1534a598436) (w 0x26a617e89a894b7 0x1e6633b8799128d 0xcfa52ec2890571 0x23442924a5f8dc6)))) (q (q (q (w 0x198c4754a618226 0x3dc16446638cca 0x23ae26b851e8ccb 0x11d4531c9250d09) (w 0x19740044a658226 0x135c23c465d8cbe 0x299e19586648cbf 0x432534c4d708e5)) (q (w 0x1da43574a6b81b2 0x432536c6890d5f 0x296a537c47314c6 0x1ee2538c16502d2) (w 0xd4c2928157086a 0x19b40e6832d0e66 0x23cc3c682b30fae 0x293c31a830d052a))) (q (q (w 0x268c4518a330402 0x13540cf816f0c9e 0x1c720e6c2d11142 0x196c18f89bf11b6) (w 0x25c238ec8570a2e 0x1c6c2f5866d049e 0x293c23985971466 0x73442b871d0bee)) (q (w 0x18ac1d383ab075e 0x67c30681b305a2 0x210426a85770af2 0x7361cb80c7145a) (w 0x97c08682bf067d 0x19b445186850dc2 0x17dc239871b0cde 0xeae42b871d09aa))))) (q (q (q (q (w 0x55c08980690f71 0xb1c34280ef139e 0x1e3436887d70cda 0x293c31a867711e6) (w 0x228c1d38a29149a 0xeac167864f0c56 0x20a412182410476 0x145c30681cd0372)) (q (w 0x15e402d819f02de 0x28b442084d50aee 0x1b82063c397018e 0xeae4d881cd93ca) (w 0x31a1d7c0f90221 0x1dfc34340c781b2 0xb22337c6e30af3 0x5bc5044687863a))) (q (q (w 0x1c6e488871a8e3b 0x2842479c0d914d1 0x35c0894911872e 0x268e0b781b892e3) (w 0xa2c1634a0980b6 0x28a625586249423 0x120a516c05f0221 0x293e0678a33898e)) (q (w 0x25a2539c5d30a45 0x16c306836b0726 0x12ac31545778aee 0x29d630682d112d3) (w 0x15da53bc3890ac5 0x5bc53a81b903f6 0x13741d541b980b6 0x24443154577860a)))) (q (q (q (w 0x15dc42a860d059e 0x18d2063c0c70372 0x16640dcc66d0f1a 0x1e3626e86348cdb) (w 0x19de33b86d1058d 0x1cf2488c4f30925 0xc141d54a1d943a 0x31c4d5884094eb)) (q (w 0x24ac29240c7872e 0x29e63cd86a89257 0x24b415146d18da2 0x29ee2cc8634925b) (w 0x182a53ec45f0925 0x18da175c2ed05d6 0x182a176c5a1060e 0x244c39449bd937a))) (q (q (w 0x9741a049138792 0x29461878a5094ff 0xc42540c5cd0cb5 0xb22541c1ef03f2) (w 0x432542c33f12a6 0x142c29c4a8791ba 0x2a2e1fe85609513 0xcc1e14a8d8ac6)) (q (w 0x2a4622f8484951f 0x2a4e18484e1135d 0xa9c54ac5f50aa9 0x1dfc3678745152f) (w 0x1b3e3cb87910dd6 0x156c2fa846f054d 0x1b143a086350aaa 0x11be2cc817d0f16)))))) (q (q (q (q (q (w 0x176254cc49f0c55 0x9b45284995932a 0x259254dc35b06ae 0x23c05649658946) (w 0x2a7e2d98642953b 0x1a5a550c4e108e5 0x1e7a08bc1170232 0x15242c041198efe)) (q (w 0x19444b24aa38c1a 0x2a9e4d68744954b 0x123a554c509091d 0x1252555c4650a0a) (w 0x1e243774aad88ce 0x2abe27785368ddf 0x1a5a558c41d0b91 0x18e2559c5bd0b7e))) (q (q (w 0x258c2b74ab589c2 0x12b43154ab78bb2 0x17643bf87649573 0x16cc2cc85710e9e) (w 0x1e7c32547658a8a 0x15ba55dc74f0efe 0x16cc2ec4abd8b66 0x2b062228540957f)) (q (w 0x1d12561ca230c79 0x4643a747458efe 0xd7413c832c8233 0x1da43a84ac586ae) (w 0x2b1e285853e8ea3 0x2b2622085090a7d 0x18da3a5ca790e95 0x25e423b4a798b32)))) (q (q (q (w 0x1d1e3b4874692f3 0x2944196823b06b5 0x9dc1964acb861e 0x932566c35706ba) (w 0x2b2c196826d011e 0x23e566830f14a2 0x185431c89ad0ef9 0x191a3bec4e1049b)) (q (w 0x126c53e49ad920e 0xc401982ba94fb 0x18544c484729597 0x22542d9888e9313) (w 0x2b462d98570959f 0x158a569c0510b01 0xd2c54e4ad5806a 0x288e511863495af))) (q (q (w 0x158456cc6070565 0x2b7630382b695b7 0x20256fc44d0bdd 0xcc40044ae18806) (w 0x4d403d81168663 0x14142484ae38262 0x45c1858ae295cb 0x50c0a08087010a)) (q (w 0x2b2042c6950d3a 0x15142b84087811a 0x1a761cd83c08d2b 0x1f0a52cca59056d) (w 0x1ba2571c25f04ba 0x15142b946e98dd6 0x12141c0819a95cf 0x4c0804ae9856e))))) (q (q (q (q (w 0xcb41ad4101820a 0x2c076410582b6 0x1dfc3a74aeb8026 0x1dfe0728aa08e9f) (w 0x218a576c5490af5 0x2bc63d88aef84c2 0x18b2350c6eb0d41 0xc944a64af3895a)) (q (w 0xf244f686f095eb 0x16642cf89ed86f2 0xc3c13c835c95ef 0x23be21288ee95f3) (w 0x18c214dc1710535 0x16442e546318b2a 0x171e2c885c68b97 0x152a1d1c36b0745))) (q (q (w 0xda41c5454b86de 0x125e25084968717 0x17220ddc16f0375 0x163c2d645c98b22) (w 0x16be2c785ae8b5b 0x6620cdc16d0335 0x5b40ce419982da 0x240e0b78902833b)) (q (w 0x28124ccc5911331 0x183c54c4a058c1e 0x2ac62c88ab09533 0x169a57dc64d15e5) (w 0xd9422e45a78b12 0xde61b0837888bb 0x6121c7c363071d 0xd841bb418582ca)))) (q (q (q (w 0x17062c585c086ef 0x61a2a3c58d0a8d 0x5940c4418782ca 0x265e03789968313) (w 0x25b257ec60d1571 0xda44cf4aff894a 0x27862c789e0933f 0x2b32549c0e51525)) (q (w 0xf644eb4acd82ae 0x2bde2c48af693af 0x23a559c58b1565 0x594476408f82ae) (w 0x199e333800891db 0xba004c6610011 0x1acc0f6402f8ce2 0x7b635a81ec8cc3))) (q (q (w 0xf2211cc6bd0471 0x1c0c1e446718e02 0x1ad638383c88d67 0xf2235ec7090791) (w 0x1c341f943c98e16 0x117638b845c87e7 0x12da380c725096d 0x1cfc2a344b78e4e)) (q (w 0x1c0e3b885f88a8f 0x17e2383c7750bf1 0x1e6c34d45f98ee6 0xfce3c783f28d37) (w 0x1c0a380c78f0e01 0x1da401747038f1e 0x8e63b48238805f 0x1a7a345c73b0d15)))))))) (q (q (q (q (q (q (q (w 0x1bac34c469f8e76 0x1a0637586808d33 0x1982375c7870ded 0x1e1c33846618f0e) (w 0x263c480088ce3 0x1aca0f6c78903d9 0x1ddc35246b38f12 0x1bc63bb86f08d4b)) (q (w 0x1ad237bc7770df5 0x1cbc33f46b58eb6 0x1bce39786f28cff 0x1c5237dc72f0df9) (w 0x1cbc39646fd8e5e 0x199e39786668e13 0x1a4a35ec72f0d79 0x1b7433d46938dba))) (q (q (w 0x1b0e36e86c28cf7 0x721e9c3d30039 0xda400e436d86da 0x1b763fa801c86d3) (w 0x72385c87f0039 0xdac00e435f86be 0xdbe1b7801c86d7 0x721e6c3cd0039)) (q (w 0x209400e43d987b2 0x1c5643a801c8e1b 0x7238bc8690039 0x220c00e472590a6) (w 0x1cb6436801c8e4f 0x72397c8790039 0x20f400e473b90e2 0x763da801c8e7f)))) (q (q (q (w 0xf7200dc01b07b9 0x441ee475b8ff2 0x5e00b83dc8023 0x152a1eec8150eb5) (w 0x58c36e454b82e6 0x1c2e409870a8dbb 0xdba1afc7f706bd 0x5ac2a3436f82e6)) (q (w 0x1c363f4870c8a8f 0x1c5a38ac8090e29 0x1fc439247178ffa 0x1c9e40c87268e4b) (w 0x1cba396c8010e59 0x201439d472f901a 0x1cfe3f6873e8e77 0x275a00ec7ab0039))) (q (q (w 0xd8457b475b8bf6 0x1dc60be8a968ed3 0xd023b9c5970ac9 0xe041e147759296) (w 0x6c4434777889a 0x1e1e4658011002e 0x19d43a28a950545 0x166431b87970f22)) (q (w 0x25bc152478982fa 0xada3c7c28b0c2e 0x1eae0c8879b852e 0xcf23dac3710909) (w 0xc943fac619130e 0x21342d988468ff3 0x20f60c782b6904b 0x147a3fcc3050ff1))))) (q (q (q (q (w 0x16c43224853898e 0x21b601b82b290d3 0x29e2438c6ed06ed 0x21d61a086e111c6) (w 0x115c4ed487984be 0x36449c487f88b2 0x298c23c488389ae 0x3644a5c1131273)) (q (w 0x18c43f496f89ae 0x275e2798498930f 0x25dc49289910549 0x1e143748a369323) (w 0x9b410049db8c3e 0x3cc500426d84ee 0x16cc0d3857084ef 0x13d43234a378a8a))) (q (q (w 0x10ac21883c894c7 0x43c0e182c8952b 0x2a5427a8642952f 0x174c3224af78ba6) (w 0x2c0e06a81129603 0x147a582c1a70d29 0xb040e444f789ee 0xa444ee4b078222)) (q (w 0x176c32085229613 0x2c3612f83409617 0x2c3e2c4858b0bb1 0x2c460b381650389) (w 0x119c589c0fb0199 0x1ac43468b06962b 0x2c5e06c8474960f 0x2c1c39e876d1615)))) (q (q (q (w 0x11cc03389869617 0x261e26b80d90226 0xcc2535c0f714d5 0x3740698b1981f2) (w 0x43258dc1130222 0xcc258ec0f301a6 0x2c6c58fc06700c6 0x13e41e44b1b963a)) (q (w 0x2a54292852309a6 0x147a591cb1b1643 0x132427a8a63122e 0x166c2dc83c8964b) (w 0x1cdc3b385dd0bb6 0x1cde58d8b23152a 0xcc414880f30589 0x5e40d281a10d76))) (q (q (w 0x2c9e0e581c902fe 0x2ca607982930589 0x2c7e5948b1f164d 0x236c39a8b210d5e) (w 0x1cdc34186890af2 0x1abc3c04b27964a 0x2c4430fc61f1657 0x13d428f4b2d9036)) (q (w 0x13da598c4c9165f 0x3c408644c98992 0x27d428f40f181a6 0x11cc2fb82c489ef) (w 0x1a14341892511b6 0x1cda599c0f7021a 0xcfc59286e30af2 0x2cc45904737863e)))))) (q (q (q (q (q (w 0x13362668b2e9643 0x44259ac2130335 0x16cc34a4b3781ee 0x3cc068810c9673) (w 0x2c1c33186b69677 0x2cf60d385728cc7 0x2cfe19584fd0c91 0x2d0607380e906bd)) (q (w 0xe5c24784f30c8d 0xc9c3314b438c22 0x144428787868cc7 0x2d1e0688666968b) (w 0x1c9255ec5451579 0x2d2600880170036 0xb1406e81a51611 0x2a5e5948a970592))) (q (q (w 0x1492043c06d010d 0x442584c4d70862 0x1c0a07ac06301ea 0x162c2eb446d88da) (w 0x15544034b4b8b12 0x9da5a6c16502d6 0x1274249427781f2 0xc9c35d4b4f88be)) (q (w 0x2cfa57bcaf71602 0xb12580c4fd14e6 0xcac54b4b5181ee 0x3f44a24a9781ee) (w 0xe0c073888716a7 0x117c24e84810906 0x44406a8b1896ab 0x2d5258cc1131676)))) (q (q (q (w 0x149429184c709e6 0x70c58c4b55914a 0x1a3414883270586 0x2a543d286bb0db6) (w 0x2bde12c825315ee 0x148c5aa84fd0fc9 0x232440d84cd15ee 0x23dc3414af7910a)) (q (w 0x2d5e2cc855296ab 0x2d661b0836710e6 0x6e25adc4d50a49 0x2c825aec59909aa) (w 0x16643c64b219636 0x2d86189835896bf 0x2d7a5b1c49d0905 0x2d7e30e877b11c6))) (q (q (w 0x1af435c82dd0c89 0x2d9e12684f516cb 0x175631a85d50a49 0x1e0c39c88e309ba) (w 0x25ea5b4c61d0ef6 0x1444248497b81fa 0x1de447b8b6696d7 0x147c3c286b11622)) (q (w 0x2d9e30e87830e72 0x2d9a5b6c2f90c71 0x10ac3c08767161e 0x14942e785a10862) (w 0x2c3e30e87830e72 0x18c0c486670d4d 0x6840e281c900ce 0x18d25b3cb111676))))) (q (q (q (q (w 0x18743bd88e3161e 0x2dbe2d08634961f 0x238c5b78b67161d 0x2d7c3c2868d0d62) (w 0x1dec46a8b5916d2 0x2c3e26e829d0c3a 0x10c43468935130d 0x14943cb87910856)) (q (w 0x2214464881b0baa 0x2d7439945d589aa 0x175658788bb0baa 0x16644738af7112d) (w 0x175658785d51176 0x151407387b50aa5 0xe5c1cc88c3110e 0x4223dac45f11fe))) (q (q (w 0x13742ea48e780be 0x232440d8b208bab 0x1e543468739110a 0x221a4c3ca7b0f2e) (w 0x1f9257bc0fb01fa 0x184424a8af711c2 0x1ed42ec85b31186 0x1e4c47b87450ece)) (q (w 0x23fc53d878b0f22 0x261c44b845f093a 0x2c3c45d8599114a 0x19122eac4dd0baa) (w 0x11c24c3c2270456 0x17b2587c36506c2 0x33c0894b5d8b62 0x44402381c696cf)))) (q (q (q (w 0x2da6358868d00c6 0x2dc613386610d7d 0x1c3a5b9c02b0ab5 0x2dde21c8b758ce2) (w 0x2de63088397091d 0xac1bb83310de9 0x70c1634b7b86c2 0x2df634686db0222)) (q (w 0x191252ec17514b9 0x17d42b94b7f8b82 0x99c36183c89703 0x261c10285890b46) (w 0x93427a84f90c6a 0x89c11282c89707 0x2dc416f8702970b 0xd943f9887b06ce))) (q (q (w 0x9345c18987040a 0x89c1614b8391c6 0x2e262c48634970f 0x26fc0e380691705) (w 0x2c6c0b3816902ca 0x1a3436d8b0f0792 0x23dc49287850d62 0x14942048b890ef2)) (q (w 0x168c27a87830e72 0x18743bd88e30c6a 0x220440b86969717 0x196432285b10bda) (w 0x93c19a833705ea 0x1c0a5c6c205130e 0x2d9414885c10a8a 0x2d9635e875d0d2e))))))) (q (q (q (q (q (q (w 0x2e3e0b38165038d 0x2d9635a845d16c9 0xd9c2ab8a5d0e05 0x2e3c5bd8b6506ca) (w 0x44406780b301f2 0x2e345c180690226 0x8142cb85a31716 0x13d431a898705de)) (q (w 0x1a342ea8517049a 0x23dc46a87850d62 0x1dec4718b890ef2 0x1ce429284090852) (w 0x18fa52ec61d0f06 0xdcc3a14b65840a 0xbd431c4b7b8b46 0x2e2e2d186349707))) (q (q (w 0x1e0c39c8a5d0a3d 0x1242b94b8d8c3a 0x8ac11286948093 0x19c06e8112844b) (w 0x2e4e3a387809723 0x11cc23c837310fd 0x104c2b74b95961e 0x11c0244b97881e)) (q (w 0x2e6634687848093 0x154a5cdc61b0222 0x5fc5b94b9d8a8a 0xf1c1e2843896e7) (w 0xfa41f7855a878f 0x1c140688a00973f 0x2e8616081c681a3 0x8a611382290285)))) (q (q (q (w 0x15ea5d1cb990c39 0x102c3214ba5872e 0x18da5d3c4f90a46 0x148a5d4c5a5040a) (w 0xec1b44bab881a 0xbd418b833c975b 0x2e3626e8b8c862f 0x117c08680cf16c5)) (q (w 0x2c660338b1896c7 0xeba5d7c0cf0571 0x2d3c44643af80c6 0x2ece01481c69763) (w 0x19c4598113034e 0x3cc5d886670c22 0xebc439880701de 0xa4c0338666976b))) (q (q (w 0x1ae45da8b7d0222 0x1ac44398807116a 0xcf25dac68d075e 0x2ed45dbc31505e6) (w 0x1e14374825704a2 0x2ec2394bb58c3a 0x6245b440bb81a6 0x1ae435b86670d4a)) (q (w 0xb0c0d38b7e96d3 0x2da43af83150522 0x2ed45c88b1d1636 0x147c29284f30812) (w 0x1b6c34688f70e72 0x18743c287790f06 0x22d414e825104ae 0xcc25b4c873100e))))) (q (q (q (q (w 0xebc43988071632 0x19041614b1981e6 0xe3c2b985750bea 0x2ec430888b3034e) (w 0xebc0778b190dfe 0x46a58cc40909e6 0x1c4c09983c70272 0xb2410382050d1e)) (q (w 0x1a40e18b711402 0x444148829300ce 0x149458c8b8516fa 0x263439c83af0a3e) (w 0x1e0c36d868d0d32 0x22d430e87850ef2 0x4ce5b48873100e 0x4400d80170e29))) (q (q (w 0x175426e81328273 0x169c31a4133971a 0x2d92103c2670866 0x261c10383c78412) (w 0x1b0458d87570a4a 0x201c4398b1d0012 0x1ce43468b91075e 0x1de43c188e311ee)) (q (w 0x4cc30e87850ef6 0x17545c684dd16d2 0x5fc03381ca8267 0x117c24e892e840f) (w 0x2da6191833e96cb 0x4325bec1c1058d 0x2e360678b7f9746 0x2cae30e8b2b0395)))) (q (q (q (w 0x29b60898a6d0395 0x2eb25d1c4f31359 0x13cc2484bad82da 0x18725dac0ef1763) (w 0x21845a44bb98f0a 0xf841f287429693 0x280438984388e87 0x44c22c806300d2)) (q (w 0x10243a180d908e6 0x2e4458785250a3e 0x1e0c34689250e72 0x187459687850ef6) (w 0xe345d847138baa 0x4cc389474381de 0x22c04f471389ba 0x8b411886448117))) (q (q (w 0xca40f6409f838a 0x1e143588b1116da 0x238c126830b1712 0x2d0a596c61d0ef6) (w 0x219c43b845f093a 0x2b9c59684cd0ce2 0xc2c0f6809f0382 0x1bac1c7824d16da)) (q (w 0x1a421c87110e1e 0x1de447b898d00c6 0x10243c286b11622 0x14945c58b890a3e) (w 0x1dec47187830e72 0x6840f6409f8c3a 0x10e40d0808a8383 0x4b40e0867d0e22)))))) (q (q (q (q (q (w 0x11c0bc8b6d049a 0x44408981cb0392 0x2c44340868d013e 0x147c20487850d62) (w 0x1ce42928b8b1712 0x18743bd88e30f06 0x1e0c39c851f09fa 0x16342a940478c3a)) (q (w 0x3dc163408b8b12 0x4cc2ea8046813f 0xfec276404789ba 0x1d443c0412d890a) (w 0x11a0e0c61b0267 0x6c1b540478e26 0x19f61f286348ce3 0x13742928b190a3d))) (q (q (w 0x1a3436d846b16c6 0x1ce43bc898d0f0a 0x169a375c61d0f06 0x844387c6bd0eaa) (w 0x149412686350cfa 0x1c3a388cb3109aa 0x18d427a821107ca 0x131c292851f049a)) (q (w 0x2e9c388888d0dd6 0x1dec4718873116a 0x1e0c39c877911ee 0x1d7c2e046eb8c3a) (w 0x1c4e37b87048e23 0x1baa3afc0110e29 0x2772023c5d5008e 0xc5c5c880f501e2)))) (q (q (q (w 0x95c12886e90d1a 0x19f420486968dd7 0x149428f84c91706 0x944375873d0f2e) (w 0x17c2375c4d504ae 0x2cb631a8b198b2e 0x3c4190830313b9 0xd0418b8b9101ea)) (q (w 0x1cf4374868d067e 0x44218bc4d50a3e 0x13cc077851f11a2 0x117c24e848f092a) (w 0x94412b86b88643 0x4400b872c9687 0x28025b1c8a10036 0x1c1410383af1676))) (q (q (w 0x147c27a8a5d1716 0x21ac3ff8ba709ba 0x1e14358868d113e 0x1de447b877b11c6) (w 0x226c30e87830e72 0x1ba41194047808e 0x2e0c4e28bb694bb 0xcfc4e581c8938b)) (q (w 0x2e0e18289e69397 0x5fc0338b73005d 0x149450083e107ce 0x1d1439c8b29075e) (w 0x1e4c3ca86db0d1a 0x168c31a87970f22 0x94412b86b70d2e 0x95e2d183c8805f))))) (q (q (q (q (w 0x238c3568635163e 0x1b7c37086e311b6 0x13e427a802f067e 0xbe5c189c5063e) (w 0x2214464881b09ba 0x271602388651176 0xa5c0738a5915d1 0xdec1dd4ae991fe)) (q (w 0x2e2e374833c96e7 0x11c25d8c91f0679 0x1a345214bbb88ae 0x19be33781129487) (w 0x2ef619f87990dbd 0xf1a5dfc74b0391 0x295c0e343c791c6 0x2f062a281a70aae))) (q (q (w 0x169419383290d75 0x236c3578635163e 0x1a14341868911c6 0x1d2e3a581c68d13) (w 0x192c33f875d0b81 0x1140d381a10112 0x236c47b814314ce 0x3dc08886830d36)) (q (w 0x168c51140458656 0xcc444b83c9172a 0x3bc0798107169e 0x22644288c91036) (w 0x2cec31a833104ad 0x1cf4399868d11c6 0x156c2fa8b7c84af 0x1e4436d87450aa6)))) (q (q (q (w 0xf941f086350f2e 0x22412b852516ee 0x2214464881b09ba 0x226034806300ce) (w 0x18d42e0caa70aa5 0xf942a2867f87c2 0x184429288c316ee 0x232440d808904ae)) (q (w 0x1a40318067110a 0x95a044c8bb09ba 0x1a3408983af01aa 0x1ed419042578e7a) (w 0x1e4444b8745093a 0xf941f0863512de 0x26c12b852516ee 0x137444288c91036))) (q (q (w 0xf2458d889684af 0x18d407785a3169e 0x1ccc34688e30222 0x2214464881b0e7a) (w 0xdd406e894a8643 0x3e45a78a01112e 0x221440d80ef01e6 0xc9c14882c48ebb)) (q (w 0x236c1e38b850d72 0x44434286830d12 0x1c141e486bd0eba 0x1d7644288c91036) (w 0x1d7421982570f89 0x95e26e83210a4a 0x15ca190c5a30cfd 0xcc41c7817f0e96))))))))) (q (q (q (q (q (q (q (q (w 0x69c2a280f301f2 0xb2419386b88cff 0x1a2446d83c7170a 0x19fc08886850d06) (w 0x1c141e486bd0dee 0xc8447243c7834e 0x230c2a283c70b46 0x206c26e82570c22)) (q (w 0x95e45288851192 0x263416486411609 0x69c088868311b6 0xf2437b867e878f) (w 0x13cc12b46418e0a 0x13d404484f509f2 0x229445d84f309f2 0x15ca044c5d5008e))) (q (q (w 0x69c2a28b050822 0x2dc459d866284af 0x191c2d283270652 0x1a3447188f70c6a) (w 0x147c39e87330e62 0x2214464881b09ba 0x2de2331c3351176 0x198a33fc49d08be)) (q (w 0xca435c466380d2 0x191c33385a5064e 0x238c47b8b1d0c6a 0x1cf439987310d1a) (w 0x232440d84dd0a3e 0x16c43214689910a 0x15cc37f838e8e97 0x1a344c68b1b04ae)))) (q (q (q (w 0x69c2a2873d0e62 0x271404486628ebb 0x2a22eac5d5008e 0x1242057c0af028e) (w 0x15cc331c0ef071a 0x1cc4346898d0222 0x237453347b58e7a 0x1ed450b49c58222)) (q (w 0x19fc4618545034e 0x2e4434447b5893a 0x285c39e868d075e 0x271607b89c48d13) (w 0x1cf43ae868d075d 0x1a263448896963b 0x22ec2ea88a50f6a 0xf023dac089008e))) (q (q (w 0x16c43254b1f872e 0x271447b819f0b06 0x4443f286830656 0x23fc24a80ef15ee) (w 0xe5c308845f093a 0x287450b4b7d8d12 0x12741bd8485019e 0x1f945a2868908be)) (q (w 0x2df446181a7138a 0x2243da88bb0baa 0x2382023c047114a 0xc5a044ca670daa) (w 0x13b218bc4fd0dd6 0x70c53345d587aa 0x1a2637486db067e 0x2ca2375c4d5005d))))) (q (q (q (q (w 0xf245008b1b11ba 0x17142c147b58e0a 0x201c45a831691bb 0x19bc19f431790e6) (w 0x3c45c88a008cdf 0x282c19e40f181ea 0x13e427a86bc81eb 0x13e427a8704938b)) (q (w 0xdd41b987b49417 0x2c6e1ef87b4943b 0x1a6c39a8bab0285 0x3dc08886830af2) (w 0x1cd626b84f68d37 0x1142bc825d14bd 0x11607b869b0222 0x155a34dc95d0d51))) (q (q (w 0x5940b58b8f14ae 0x22dc00b875e92bb 0x117c24f84828ebf 0x143c2888b4894af) (w 0x69c5df857294bf 0x1a2c0844b7d8a8a 0x2c1c19f4bab8db2 0x97c291873d0dd2)) (q (w 0x2cce06c8b32960f 0x23c54d824914a1 0x1ed2047c157159a 0x1ed6598851f09a6) (w 0x134c54dc4330a49 0xf1c07c86410eba 0x2c7428f84f909ea 0x9e41378200878f)))) (q (q (q (w 0x5c40b682b284f3 0x1d7646885228c83 0x224c3ea808f0f6d 0xe643384b1d8ffa) (w 0x15dc3e746718722 0x10e437e86b8977f 0xa442d185a5081a 0x50c5c486350a42)) (q (w 0x1a844718739058a 0x1e943ce87a30db6 0x22446981670342 0x103619580f709fa) (w 0xc5e42d83171119 0x231c00d80170e4d 0x148c2058b3e8873 0x1a2439e87a50f6a))) (q (q (w 0x2254022806700c6 0x13f444088c5102e 0x97c5de46898656 0x1a2619584fd0d12) (w 0x2c945808b551645 0x1a3454b46fd8656 0x96437e873d0db6 0x2c9c42d46fd84a6)) (q (w 0x217c42a88630dfa 0xcac34487ef10a2 0x1b7c46d82c48d13 0x103626e840c8dfb) (w 0x1b7c3dac305119d 0x216a54bc4fd0f32 0x10362e68a97081a 0x196a580c0e706d5)))))) (q (q (q (q (q (w 0x103628b8bbf081a 0xf0a59fc45f11fd 0x123a5aac44906fe 0x19c25dfc3910a22) (w 0x2d3c24a84c106f6 0x39c07d80cd090a 0x2f0e59f845f052e 0xefa5e2c06d0781)) (q (w 0x28ea5e3c9750716 0x2f2618f87990dbe 0x125427980fb0e4a 0x1c925e5c60f091e) (w 0xf442764bcd8aee 0x2f0c52b8b4f0982 0xa5c07380fb019a 0x2cfc28b8bcd0032))) (q (q (w 0x183c252845f12f6 0xd7c38586ea9787 0x1c5c39287150dba 0x114403883c0979f) (w 0x15ec12289a297a3 0xbc3d84bd38b02 0x1edc3d987bf09aa 0x2f3c5e887a90f7a)) (q (w 0x204443e86ea805f 0x1c45aa46eb8b0e 0x5c036897496ab 0xf023dbc8930f6e) (w 0x2f460368bcf88a2 0x1ec45eac31f0e69 0x2b8c39b4bd797a2 0x1f0c3de87b30f7e)))) (q (q (q (w 0x2f1c03687b10f52 0x13cc28887b717ae 0x3f44bd849108ca 0x1294307800b0732) (w 0x342338bca8f6f 0xbe3db84a5005e 0x6a3dec57710a9 0xf0c22884470f82)) (q (w 0x44c23c805f06e2 0x1cf4399868d124a 0x124c279850f0a3e 0x423dfc46701f6) (w 0x11945a4875f0dd6 0x147c07784f30926 0x24943468733021a 0xf0c1b884790e46))) (q (q (w 0x2d56228807116aa 0x2f345aa85770f61 0x1ef426b80d90f7e 0x1294307802f0722) (w 0x249c23c402f8f6e 0x2f0c017865a8f63 0xbe0238517081a 0xf0425c843d0a29)) (q (w 0x152c305440d891e 0xe5c1ed875b0f6f 0x295c1bd840d09da 0x6414b80e7090a) (w 0x183c28b8077179a 0x1d6e2528b3f08be 0xabc1ed84bf0f6d 0x177c52b85150b06))))) (q (q (q (q (w 0x15c1e0840d087a 0xe642478495009a 0x183c0de85170eb6 0x103622f809b094a) (w 0x196a25fc5930a95 0x2f1a206c517081a 0xd41dc454b80ee 0x145421e875b8782)) (q (w 0x3fc24a849108ca 0x1123dbc54b001a 0x1163ee831d09fa 0x11218bc3170fb5) (w 0x116034825d16fa 0x1f3c42e81a70111 0x1161c68397008a 0x10f43dfc38b0771))) (q (q (w 0x124423285150796 0x2c5e3804d092a 0x173418b80450f6e 0x129430781bd0a2e) (w 0x135452940458136 0x1f5412e8736862f 0x1f443ef87c70fc6 0x11434487cf0fb6)) (q (w 0x1160178047081a 0x13cc206c31f1779 0x69c4e54689891e 0x1ede4478737863e) (w 0x2f4c3af80110dd6 0x974344860508ca 0x1a260068069037a 0x297c5a48465091d)))) (q (q (q (w 0x1d6c21e84470d12 0x1a2604d81bd0a96 0xf1a375c25d0819 0x215442e83c789aa) (w 0x216c3f7885110be 0x13cc2c086eb1397 0x2f1c2488605009e 0x1a2400580fd12f6)) (q (w 0x2874238468980d2 0x21dc45e880b09aa 0x2c6c3af4a1d96fa 0x287445a880710e6) (w 0x124c22a846708ca 0x4441d78b9101de 0x1b8437189250af2 0xc7c27c84f5067e))) (q (q (w 0x97437587b709e6 0xe5c1c889cb00d2 0x12943078689071a 0x974577468980d2) (w 0x4445da85228dd7 0x1b8c37385790e72 0x1d6c214831f067e 0x2c1a2a5c1bd0a96)) (q (w 0x23023afc069086a 0x13cc2c0875f0e6e 0x2f1c2488605009e 0x152c00580fd12f6) (w 0x152e37580690136 0x218c21a8b0b164d 0x1fbc428885f10aa 0x1cde375806910b6))))))) (q (q (q (q (q (q (w 0x21dc45e880b164d 0x22e23afcb7d1182 0x22d440388731646 0x1b9c2bc87390ebe) (w 0xc7c19f8b250dc6 0x152c1c683970f6e 0x2f0c34486eb0e6e 0x183c0178069008a)) (q (w 0x1212017c047094a 0xbc57f404581ce 0xbbc31f402f808e 0x147c49384728a97) (w 0x1bae43682b48d13 0xeea39bc1a70389 0x1b24248475f809a 0x1ede18e8a848d93))) (q (q (w 0x1c41bf84490775 0x11260d3876486ff 0x1294307802f0c49 0x12ec318402f808e) (w 0x1a540df85d890db 0xdb2493c7670aaa 0x245c32149cb88ce 0x1e8432149178a3e)) (q (w 0x28762d98a370ea2 0xbc529c2cf0c55 0xbe02384a50c1e 0xbc52fc57710ad) (w 0x112612f844895df 0x1a425583c71111 0x2243eb808f0f72 0x18b4306889d034e)))) (q (q (q (w 0x1ffc40088a10c4e 0xbc44d889f10d6 0x193c0238aef059e 0x1f5a1e3c04715de) (w 0x2c844444b0781ee 0x28dc44e860d12d2 0x1e54346898d0e72 0x137431a87970f16)) (q (w 0x166444f886b0ffe 0x228c0238aef059e 0xbe017889b078e 0x2a821e3c4190b91) (w 0xbbc5d74aa181b2 0x2c6e112833e9617 0x148a590cb0f10cd 0x12c1c74b23972e))) (q (q (w 0x2c9e0d782c68097 0x1ae435b866704ee 0x102c203856e96ab 0x148a591cb2316fb) (w 0x83c0c244fb89f6 0x1a1e07b8686972f 0x2ef61ba80dd08f1 0x18da5e1c90b0a3d)) (q (w 0xf3c2754bcb85fe 0x1ce43c144eb89e2 0x2f5e1c0819a89e3 0x18b25ecc64f0c59) (w 0x10ec29f4bdb8956 0x25a5efc50d17bb 0x25e0a7814d048e 0x1e72123c3d50a0e))))) (q (q (q (q (w 0x106c1d14be18e06 0x26562cc899497c7 0x26ea093c2e7024d 0x13c56942e785de) (w 0x2b4e26e8bc29377 0x2d4a5f2c9e50f39 0x242c4754be789e6 0x2fae553863e97d3)) (q (w 0xde25ebc38317ad 0x66a376c65d0dda 0x158252cc2b714b2 0x15f25f6c5ab032a) (w 0x1582063c57b018e 0x15242af4bef8a92 0x12525f9c59717e3 0x39c3864bf588be))) (q (q (w 0x4642b84bf781d2 0x18342a480c697f3 0x2d5e2a28b5697f7 0x12945fec3970771) (w 0x25864b085d697ff 0x1202600c5b3153e 0x12943154c0388be 0x129c1c08480980b)) (q (w 0x302622685f0980f 0x1912095c12b0281 0x15142aa4c0b8232 0x303e4838644981b) (w 0x5c21d875f092d 0xe64272847f09ce 0x3046226853e8ebf 0x304e25884b308e5)))) (q (q (q (w 0x30560b381690585 0x138460bc93f08e1 0x250260cc36106ca 0x306e1b0836501be) (w 0x2c5e3bd8925162d 0x186460ec8db0ef1 0x308614582c5183f 0xa92611c5490c15)) (q (w 0xc7c1624c258516 0x30a6328853a984f 0x30ae24080390905 0x135c49cc9390219) (w 0x13841d54c2d81b2 0x2144618c305185f 0x514616886f1852 0x219c077836101fe))) (q (q (w 0x124c061835f1856 0x130c25e860f0982 0x13545874145894a 0xad414b8bac9853) (w 0x2d042414c338576 0x36432f4c358952 0xcec50d86448cbf 0x1dbc370879d0f16)) (q (w 0xd9414582ff0e06 0x2fea50dc31f06ce 0x13845874c378b62 0x5160a2886a961f) (w 0x1dea49fc93f1851 0xd9461cc6190e06 0x24fc4334c3b86ce 0xbbc26e824c927f)))))) (q (q (q (q (q (w 0x120c24d886a987b 0x130c60c88671682 0x128429b4c3f897a 0xe40754c41889a) (w 0x130c2418481017e 0xa2c61d4c43897a 0x30fc622c83b1877 0x310a61fc145110a)) (q (w 0x306c433886b093a 0x306e0a28885053a 0x120c621c49d10d5 0x249432f4c479682) (w 0x312e30c877b1893 0x306c41d8c4710ce 0x21bc25e84c306c2 0x5160a28885187e))) (q (q (w 0x18643c286e91361 0x185c5c985529837 0x16641b38361187f 0xc7c3b789c2988f) (w 0xbfc145836706ca 0x2c3e4928b0e9387 0x21ca626c3930af5 0x1dbc4fc4c4f8aae)) (q (w 0xd9c1b2828b05fe 0x31463088ba493f3 0x314e00d801106bd 0x25e41524c558882) (w 0x131c182824c92f3 0x31665c9855698af 0x66262dc8730c36 0x18444974c5d843a)))) (q (q (q (w 0xd9c1b18b3c925f 0x31562258c5498bf 0x18c2630c3810909 0x1524308860b05d6) (w 0x1de44c68c5f10ee 0xbae41181450c36 0xd7c06580c910d6 0x2202318c1970322)) (q (w 0x31963298c63988e 0xd840ba863118b5 0x11343ad463186ce 0x21dc43784a1072e) (w 0x317c440886b005e 0x1de446a898d16b2 0xb34411861b0ef6 0x316e1af81270576))) (q (q (w 0x319e13e82cd03b9 0x2b9c4408823033e 0x23544c68b5918be 0xd8c30d877b0ef2) (w 0x24fc4374c6990e6 0x21dc49784a1093a 0x32c061886b18d2 0x49c15c40c398b6)) (q (w 0x30e2065c60908ce 0xd9409382b90512 0x49e0a2863106ce 0x32415b82cd05d5) (w 0x18c406180cb024e 0x219a061c86b028a 0x30c0678b411282 0xefa061c36106ca))))) (q (q (q (q (w 0x30c62240c9872e 0x32e3ad87be8187 0x26c2093c3051835 0x2142175c6e9060a) (w 0x2742061c0c3024e 0xe042b346318a92 0x24fe60c88668f7f 0x1baa4a0c0d91271)) (q (w 0x110c29f49b1859e 0x30e633a87488887 0x316e249841b0929 0x31ae307849f0925) (w 0x243e152890f0261 0x24da636c2cf0569 0xa2c5a849378946 0x31c6306862498df))) (q (q (w 0xd841b280e512f1 0xcf462486e092f3 0x35c4874c49863e 0x1212487c28b0612) (w 0x127c0964c7387f6 0x120a63ac45f14ae 0x4b42414c7398e6 0x2d0463a886a825b)) (q (w 0x137408a890f1076 0x27e44284c7590de 0x31e63cb863898ef 0x30c442814518e9) (w 0x1c0c145883a98eb 0x31f637e833c98f7 0x26c463fc30510a1 0x31b463f49b185de)))) (q (q (q (w 0x20ec4d8835f017e 0x18e4144828b05de 0x1c641b383650ede 0x30a426a87210f2a) (w 0x25d24d8c86710de 0x26c44424c6d872e 0x31524d8cc750186 0x2f844a34c5590fa)) (q (w 0xa2c1b3836509e6 0x46608c856e97c3 0xd9c1b185b311e2 0x31d448d887698eb) (w 0x16cc08c8a9e98ff 0x31ea08cc36706c6 0x1e844a38851059e 0xd9c1b2874d0ea2))) (q (q (w 0x20ec5f0885098f7 0x317c41182d105a6 0x21aa640c4f318f6 0x32163168c838946) (w 0x1892640c64d1902 0x21dc3068c87895a 0x2142640c64d1902 0x20ec644c2cf14ea)) (q (w 0x45429b84c7121e 0x2bec641890f8c9a 0x31fa62acc551902 0x32143288851063e) (w 0x31c443b4c7f9906 0xa2c381874d18be 0x194416788231076 0x32061b3836505a6)))))))) (q (q (q (q (q (q (q (w 0x2d643a486e9067d 0x32161cb886a96b3 0x97c5ac854917a6 0x21dc168860d1046) (w 0xc7c4e18c751076 0x320c63f8c8110a2 0x5144d88c551102 0x208a061c0c3110a)) (q (w 0x1e9416886e9140e 0xc7c5f089471076 0x13cc2568c8110a2 0x26c61958c6e828b) (w 0x1b6c435850b0fa2 0xd9c1b2828b0e0e 0xd9414585f89387 0x16424945f986ce))) (q (q (w 0x110400b4059891e 0x112e43e890f0896 0x2202487c50b0249 0x127c02c41198232) (w 0x1892503c60f08be 0xbfc46c4c55894a 0x2604169883b10a2 0x6446274c7f8c4e)) (q (w 0xa2417782b302ea 0x17e43b786391076 0xd841b28c7f0c46 0x1c8c33a84d506ce) (w 0x1c843ca871f0e8e 0x1c644c68c5f1046 0x128c38fc86f1852 0x1c842fc47238c1e)))) (q (q (q (w 0x30a650d88508bf3 0xd9406f85f908e9 0x263462f45f986c2 0x21bc26a8b210e32) (w 0xc7c63a88810896 0x1642328a0710ce 0xb3c41188510c1e 0x18ac2fc883b05a2)) (q (w 0x281c43387230c1e 0x17e634f86d88897 0x3dc343831d0282 0x142c5ea886e8e47) (w 0x69c27987230fa2 0x2a6463d8c5e8e47 0x1c8e279872310ce 0x128c38fc71f10cd))) (q (q (w 0x20ec168862b1532 0x1c8c411860f17c2 0x46208ac44b022a 0x46630786250c9e) (w 0x464251849f0e3d 0x13cc307811510a2 0xc7c63a41158896 0x45608a80c28233)) (q (w 0x15ec0db84210b91 0x119400b444b8b02 0x25d424a8491082e 0x15c30784a50782) (w 0x3f424c471f809e 0x2f8632686248e47 0x1452627c60f0946 0x15c26085830842))))) (q (q (q (q (w 0x129424a805901fa 0x31ee30283a10c1e 0x18ac02c81451101 0x181463d84a3189e) (w 0x313c22541458c1e 0x160402b84a30922 0x1602225c60f0742 0xe840a2871f8e3e)) (q (w 0x30c43e811510ee 0x15c24a41158c1e 0x154c46b85d6828b 0x97c18f8b5891af) (w 0x31ee1e383c096b3 0x2a8c4dd857b036e 0xb444118b590a92 0x2204306839b15fa))) (q (q (w 0x2c00980ea98ff 0x322e1c0855e9903 0x21aa646c0cf0549 0x13f43e84115822a) (w 0x131c28f84f316a6 0x323e24e845f0906 0x1ce46478c2d10cd 0x30c1b086190f06)) (q (w 0x1a3408680cf10d6 0x22145dc8115110a 0x2d4c3e84bb9822a 0x323e32388e109e6) (w 0x127464782bf0e05 0x1dec49f836706ca 0x2ee430c877911ee 0x30c08a888510d6)))) (q (q (q (w 0x130c25e8482857f 0x2ee6144860a8987 0xefa647c907128d 0x13044874c918736) (w 0x5042fc82c4921f 0x1e143748a3a8283 0x49c44245f98c32 0x32562858b529927)) (q (w 0x264a649c1151925 0x13844a044c18982 0x264e077894186c2 0x13046328c0710e5) (w 0x404092845f097a 0x21444c988670026 0x221415f886f1926 0x21aa260c0c3022a))) (q (q (w 0x30c260814916a6 0x319448a88808293 0x12f46038873188e 0x404092845f121e) (w 0x264c433814902b6 0x21bc64988510026 0x45444280c3057e 0x5264c5886a822b)) (q (w 0x494435890f16a5 0x21bc00981150292 0x26b2061c0c3057e 0x49627981158656) (w 0xcac0a4c5b3181d 0x243e250886a8983 0x30e15f886f0186 0xee4231805106d9)))))) (q (q (q (q (q (w 0xe0460389d10066 0xafe3fb844d0eee 0x1ecc06c806914c9 0x5661b0836502b2) (w 0x5643e880f71281 0x219a0acc2bf10ce 0x208c0c88c1913a2 0x21420acc90f02b2)) (q (w 0x15042798653191e 0x243c0ac844d0a72 0xd841b28b1682b3 0x30646038866857f) (w 0x317a0acc1590c0a 0xb6c10049158382 0x1a8c13a826b0cc2 0x16c411881850bd6))) (q (q (w 0x15bc2b98597041e 0x23544c685570aa6 0x208c30a877b0ef2 0x21ac58f8877122a) (w 0x1fcc43e87f706c6 0xd9c1b0800510f6 0x120a002c44d053a 0xd7c49f8b4108c6)) (q (w 0x1401a806f04d7 0x9d6487815910e6 0x3bc435845f125d 0x1a3415f811110ce) (w 0x245430d88770f0a 0x1402f82751046 0x16487815910e6 0x245443b8c850771)))) (q (q (q (w 0x9aa0acc44d1046 0x5641e1806f00e6 0x16487844d000a 0x2144634867f10ed) (w 0x155c0ba886b18ae 0x1dec49288d51642 0x131c1b383610c36 0x566002854d0a52)) (q (w 0x1dda135cc570009 0x1a34433811100be 0x18644878785057e 0x21440ad87d101ee) (w 0x5660ac887304d6 0x2b24135c01718a5 0x2c8427284e710d6 0x194c30b877b124a))) (q (q (w 0x21f40ac8c5710a2 0x1600284c7121e 0x16b20acc87d04d5 0x118c630426b8442) (w 0xafe2a4856284eb 0x21ac22f875f0901 0x277a16dc87d1682 0x122463084e70c0a)) (q (w 0x3064433838105b6 0xb6e002890f10fa 0x1416d8c6310e5 0x14142848158800b) (w 0x160028c4485b7 0x14a6263830912f1 0x19443afcc291101 0x14a4433487b8c9a))))) (q (q (q (q (w 0x270c29b452989ce 0x2214145887b0a52 0x31d44404529800a 0x21ac3078624921f) (w 0x142c3da87d0922b 0x251c3d286e910d6 0x13cc48a865110a2 0x25061818a14927f)) (q (w 0x219c503845f1869 0xeac43584c709c2 0x24fc3288851060a 0x1444285291076) (w 0x14a60028885122a 0x21aa48ac28b184d 0x3dc5d542db85b6 0x1f4406b8069013e))) (q (q (w 0x69c0ae815b0f66 0x20ec145882305aa 0x214426389f88f67 0x1444287b305a6) (w 0x14fc2638c891076 0x31c443b82db0a6e 0x18b400288850a52 0x16b2294c005110a)) (q (w 0xe5c5e947b3843e 0x2d642a4844b127f 0x220431582d11046 0xc7c48788770c1a) (w 0x21ac326887b1076 0x2214294865110a2 0xe945e9444b800a 0x2d6443b89df18fe)))) (q (q (q (w 0x194442882d50232 0x113444086250c56 0x112c002888510fa 0x10ec0ac4119837a) (w 0x1314297862482b3 0x30c08c86030c0a 0x14442844b02b2 0x317c587874c8233)) (q (w 0x131443b84e510ce 0x30c2fd85ff0c1a 0x56408c8005110a 0x221208cc2db0896) (w 0x20ea0acc00517c2 0x56416882d30ebe 0x4644118005110a 0x56600288850c52))) (q (q (w 0x56443d89051075 0x4644118005110a 0x464307886a8233 0x112c2228005110a) (w 0x1600288851906 0x46630784a50c51 0x21ac0acc60f18a9 0x112e4b6886a85b7)) (q (w 0x21bc16789ab1075 0x1294225865b000a 0xb6c2e6800510d6 0x183c38f8bd285b7) (w 0x2464324444b872e 0x14be2a4844a8a53 0x18ac167857710a1 0x1294307800510de))))))) (q (q (q (q (q (q (w 0x214426a89f88c53 0x1443786250c9e 0x31da38fc2db1102 0x183c38f475f8c9e) (w 0x1c7e314883b094a 0x131c33a8c8d14ad 0x214417f875f0e0e 0x1c7c4338a050c9e)) (q (w 0xd94314883b0516 0x21ac16d888106ce 0x18a6167862685b7 0x1c7e16d8c191109) (w 0x21ba3afc739142d 0xb6c442800515a6 0x310c5a9485189e6 0xd7c6218b3e90ef))) (q (q (w 0xa2443b8b411626 0x30ec3b787d11076 0x117c47b88e110a2 0xd9430c886b0ef2) (w 0x1443780c306ce 0x1c7c43382db110a 0x30e0cf81dc800b 0x10f4144c3810771)) (q (w 0xe0460142db8722 0x1f4623284928e3f 0x21462b18c5d0abd 0x11341e148778c0a) (w 0x18fe17e863e90f7 0x14f627984290a79 0xcf2470c3cf0a29 0xff41c5490f85fe)))) (q (q (q (w 0x1c5a48cc3b90eb6 0x224c00b80110036 0x124c1d089ca92f3 0x17221d0c6110922) (w 0xa54159498b847e 0x9a44aa49938322 0x107402883a284d3 0xe2a4aac3b90786)) (q (w 0x2d924e1c03908fe 0xca434b49cb8c22 0x12a431249f9864e 0x23a626a88e8942b) (w 0x30fa532c03b0331 0x135448b4ac98b32 0x2c4e26a89e4961f 0x2c5e23180e70cd1))) (q (q (w 0x2c8621d8445002d 0x10e646380110871 0xabe06082af0535 0x24ea4d9c3091365) (w 0x2d06302893b89ce 0x2c425acc2970db9 0x205c12f89bf0da2 0x1b460b481670c9a)) (q (w 0x1534368802f1005 0xb443f382cf0fde 0x2d9626e8b828da3 0x2e0e15a80bd0db9) (w 0x1d7e323875f0f45 0x19be034825d0cdd 0x2cfa41ec0e91079 0x1bac5c14b3f893a))))) (q (q (q (q (w 0x2f8606c8b7e9707 0x206a601c2611621 0x4cc2b84c198c3a 0x2e6408941338c2e) (w 0xc1431b4b998c32 0x30a60348112984f 0x5a40b38c1f137d 0x5a40b389be986b)) (q (w 0x310e0ac87fe9877 0x311622f849d18c1 0x2b6a623c60513a1 0x15245d24adb8322) (w 0x314e35a845c974b 0x59c47885b317f1 0x2aec2b84bf982d6 0x1b4429788069577))) (q (q (w 0xb4430788110c4a 0xc7c5fc46d18946 0xb3c3f7864d102e 0x128c368880b0c4a) (w 0xe345e746d18c1e 0x1ea40e3857300be 0x1b5c12e86af0ea2 0x2a0440b89bf1382)) (q (w 0x5940b481670c4a 0x1fbc368860f02d6 0x129416887e7059e 0x2a0636a864484bb) (w 0x5a40b389bf063e 0x9744058bfb0b62 0x1fbc368880315de 0x25b416882cf0fce)))) (q (q (q (w 0x33c513425d894a 0x25b62798a9e8da3 0x202a577c65115e5 0x2f3e3218a9f186e) (w 0x2b460b5816715a1 0x149212ec25d0ffd 0x30d440d4bf989ba 0x97460c4c3584ba)) (q (w 0xacc5658b589833 0x7940da81b314a2 0xb34408816303ba 0x2372565cc350fde) (w 0x2a0460a48dd8366 0x1154077849896b3 0x1dec36d8703058e 0x245c30c84f30f0a))) (q (q (w 0x1f1c0ad880309ba 0x2d64189832b06a6 0x5ac0b481670b62 0x206c3088c350fde) (w 0x200a5acc39704ba 0x12843fd84f317d2 0x2e0c49789cb0932 0x2d642bd86070c0a)) (q (w 0x9f44cb88dd14a2 0x206c308881102c6 0x1fbc166839704ba 0x2e4c5a648dd986a) (w 0x206c40385990c2e 0x9cc2d6499784ba 0x15842b18acb06fa 0x205c4cb85490322)))))) (q (q (q (q (q (w 0x9ce61a87ef11ba 0x1ea40ab83c70159 0x2c4460187c7049e 0x9144dd8055013e) (w 0x15ec5e986db0d62 0x185c2a487850b02 0x5a40b38817132e 0x206c3088c350fde)) (q (w 0x9cc3f3839704ba 0x11544eb8642813f 0x1dec3bc870311ee 0x2f4c2d880570c32) (w 0x5ac0b485810af6 0xe5c12e881b0c22 0x17c4ae47a984e6 0x11341dc894f06e2))) (q (q (w 0x201c02388030942 0x1f9c04f87a90a92 0x1ffc12e839704e6 0x27e2318ae8808f) (w 0x9ce40385991699 0x1ea6166830d1325 0x1b723e3c05f16cd 0x13c3d58add15aa)) (q (w 0x1ea413481dd03ca 0x1fbc166881102c6 0x1f1a36ec191186a 0x1f1e30d87850d1a) (w 0x79436e825d1036 0xb340c887a904d2 0x30d43f7881102c6 0x1b0c568826682c7)))) (q (q (q (w 0x1a4208838f0dfe 0x2c445c785710ae6 0x1e143bc86b1131a 0x5ac00381671832) (w 0x1f9c61a81e903ce 0x58e023880b02c6 0x1bbc359845706ed 0x168c208838f0df2)) (q (w 0x2d342ab85710ae6 0x1de446a8703131a 0x5a40b386170ef6 0x5ac0b280070006) (w 0x58c403880f0fe6 0x97440d80471016 0x11e06b82a6800f 0x1faa0b1c381090d))) (q (q (w 0x5940b48007008e 0x79e1fc855e82d7 0x255a0f4cad11015 0x1c3f5816502d2) (w 0x1c53887ea84bb 0x97606b825c84cf 0x1b0e22684a70a81 0x1ffa36ec9b51811)) (q (w 0x135463c46ef894a 0x99c401867505fe 0x1c3f58c430c9a 0x19344ea88029017) (w 0x1c3f5816502d2 0x1ffc40587fb140a 0x1fbc3278c429017 0xe5c0f4480b9016))))) (q (w 0x17c1398381077e 0x205c0b28167038e 0x26343ff849f1016 0x1b2c3a386af0d8a) (w 0x59c4d4416582d6 0x1fbc00387eb02d2 0x1f9c3ff8a9905a6 0x16582ca)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1482787),(4,14499438098204019703812),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(23,125356473065513),(34,7969952822025031950483),(35,169328347856932),(36,1612345298024325127),(37,179225630400551),(44,9076798002144061571207),(66,4683300787035300457974142303339290828661227537),(67,7674638256169192398983),(68,6509871135),(69,195720251220036),(71,633896029395834130855070261393),(75,549707643026093256057979797638),(79,65289853400927224217223315),(87,62870636590030026458628232),(93,1531274456545288211),(97,828759099802157095),(99,9187586565073077551201),(100,1040450275608395912),(101,8412688191693260423366),(104,2150158270771006118228631750754308),(120,119996218156275477900443679),(122,59377990484028),(128,14362591383),(130,5192876282482411811793592086970527),(138,8120942623),(139,2150128559605231334346751276736539),(140,140754200223928),(146,14966267935),(147,991297),(149,86441664509200697687007254),(150,8265123248502197600404),(151,3579051193653119844364),(153,544996034964373542),(156,8634103167071704154212),(160,3468267136524163956758),(162,74356907868128918665224327),(164,66528037625918),(172,17181909207),(177,1031445275242807444),(178,16711852067),(194,10773132750418941878276),(195,10773348923201055662084),(196,10773348927599370608644),(204,810742502202318980),(205,1026915284316102788),(206,1026919682362613892),(220,27985281116),(221,126455515504774),(224,2941049),(230,21542699068),(243,1031448573509214404),(246,14499618255385133416482),(259,1333121018260430853),(268,77380144857965164662227148),(274,1612345298225864751),(276,10551960975468025602070),(279,170427658133519),(281,21475369008),(284,128452426897000134244352014),(291,557139212270719285252192338054),(294,8120926268),(299,1612345298226110505),(302,8120606755),(307,20670226467),(308,8633945523490613698722),(309,131957301805197),(310,8633945523490613641361),(314,1031443076219043987),(315,1787965338231693316),(316,8892384591956164354210),(324,1031443076219535558),(333,102266662445202),(343,102266997989525),(351,127008962543780),(365,8892362086604357673167),(371,25503178941),(372,67102467322050530428240014),(373,3547201),(374,208914793013293),(395,4169450602750133534768),(400,454917444608860237),(406,8633945526239057166495),(407,1612349146651205702),(408,15089733908562725355524),(412,1391648023146627120),(431,80273342496835),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(443,1459212463857246212),(444,1459221259950268420),(447,972890232742617221),(453,1026937276964839556),(455,179225630400518),(464,69823657410009289765077124),(465,1035945575865442438),(469,6174548028),(471,18790817799),(483,131957436063918),(484,15053020595190753755202),(486,923326993851793540),(489,932334193106534532),(492,986377388634980484),(494,119860593524899),(505,126034501605920164077404172),(518,6308765744),(540,1080983771162443888),(545,77379554490087314904318097),(548,508963389520224297),(549,9187532518028922773672),(558,1801489334609272850),(566,15385025961370243866674),(567,15200626079025605287977),(584,999917878962077846),(587,123709488226454),(603,15495688410864638640154),(607,15436906723),(608,66528037625887),(609,986407079945396372),(612,1585320401255964703),(614,23623114843),(629,15034196180),(632,3088737),(635,53332622934078),(637,1585320400517718047),(660,495449291633590334),(663,9187532518029124100264),(670,9445746396612466040913),(675,1819510331262394434),(677,208919893737564),(699,794689),(700,3449113),(723,13429734148748914294828),(726,131957301805228),(727,130307430383788),(736,1715930838434857028),(739,131957436235982),(740,131957436039342),(741,131407076245678),(746,123160135065804),(764,8120705086),(783,2433145),(788,1153058410314866869),(792,127008962683044),(799,1711427238203236405),(800,103366442524835),(814,14351864145614343290884),(815,186923486978116),(816,14352044302795457003554),(817,999917878961037335),(818,170428463366175),(819,14942159955973048942596),(820,7748447747163028619411),(821,636376444459064147031975338120),(822,229255758520412),(823,292768063391170577),(824,70730204196258027511496836),(825,3514653),(826,3547445),(827,227052506890262),(829,3350797),(830,208913383956557),(831,127008492937429),(832,3547409),(835,170428664692767),(836,3579091739247865643028),(837,3514649),(838,3547417),(841,3350811),(842,1612349146651205670),(843,2150158270771006118241827568320546),(844,3547421),(845,163281637883942),(846,1040450275138142343),(847,3514655),(848,3547423),(850,3252517),(854,3449129),(855,3481897),(856,3547433),(857,14499618272979467206722),(858,14794766178158820032578),(859,14610298719827390726178),(860,14905446625006743552034),(861,15089914065743839068194),(862,14942340130748496445506),(865,9445818456959310536864),(867,35738154868756),(868,93699942347398218380722214),(871,14056905428455328612372),(872,8449626689444713824341),(874,3137847),(877,3547447),(878,96723511387633340935315516),(884,3547457),(885,846777897163571333),(886,247610979993596671374374518788),(887,16711884835),(888,3252549),(889,3318085),(891,3252551),(893,3318087),(894,176475777417238),(896,15385007946422381330458),(897,229254751731762),(898,14610298737421724516418),(899,237501088940082),(900,3318111),(901,80273342496875),(902,756685010740740136),(903,2271899778577775274351287710793772),(904,15053047628335000698926),(905,12064648055249806393410),(906,1026900988382969956),(907,954843394345042004),(909,2793793),(910,101716705206406),(911,1031445275444175061),(912,3514709),(913,74357129229057803179778183),(914,864771401797632064),(915,1080944183911415920),(918,117657543164036),(919,1035908187637710950),(922,53332622876734),(923,1333122117772058660),(924,3514721),(925,1008886589873487968),(927,810728206269186100),(929,972895723387936791),(930,3449189),(933,25637544030),(935,3449191),(936,3481959),(940,2271904730338006202848682145497134),(941,118761216065669),(942,154487894032464),(943,6510329918),(945,508967238280904784),(946,508963389520085030),(947,3481969),(948,4169455102501000355844),(951,227055728476210),(952,107605761626495690282967060),(953,1031448572636463213),(954,66524816048176),(955,8892362091552227106952),(958,8120868924),(959,186922681647157),(963,1117012568181407864),(964,508962287257034793),(966,25502253153),(967,66524480446484),(972,27716730945),(973,828761848245551251),(980,1031430430090764457),(981,8449437547607555735699),(984,1589821251701473300),(985,131957301805245),(986,21475368991),(987,292760366608539670),(990,116561118240852),(991,129757741752484),(995,10000343161),(1000,9076798003793396162710),(1001,711649014467035166),(1018,66524816064572),(1020,8120705055),(1029,16712081443),(1042,1080990366486618164),(1054,7859141737249454235781),(1064,8449626707038980866180),(1065,193528878342238),(1076,25637543998),(1078,16846135482),(1080,1747442840008957956),(1082,508962287592636464),(1083,8449559153044570308740),(1084,508962287592636457),(1085,1085491219751534728),(1087,2150145892881844370974053398265860),(1089,53332018856004),(1091,1116972980930379896),(1127,175926223011871),(1128,2892057),(1129,25636356127),(1130,3416421),(1131,34156213174253781957345348),(1132,169330495422517),(1133,3383607),(1135,46733405364246),(1136,1008928925903593630),(1137,3416445),(1138,59380138213456),(1139,153940821983252),(1140,59380138229845),(1141,193520556818517),(1142,421967749281312230811522458248172875595780),(1143,131401304367238),(1144,210014305050686),(1145,186923486978130),(1146,170428463489046),(1147,3383679),(1148,3137917),(1149,6936791021115222950025),(1150,972894631594459269),(1151,972894631594729605),(1152,169328817643570),(1153,126456656355462),(1154,1121531561642467497),(1155,3137657),(1156,3448953),(1157,2891897),(1158,9150310206077084893214),(1159,175926223028277),(1160,9076770979996205498463),(1161,12950091770787864870978),(1162,170428664815638),(1163,60479649857628),(1164,8744783630414852522182),(1165,136904701575352),(1166,27716730942),(1167,21542715454),(1168,3121461),(1169,2548021),(1170,3416405),(1171,70622499260159227230391533803200593961),(1172,1108012517094514854),(1173,176478126571600),(1174,2398355985748044693540),(1175,1040450275608510614),(1176,28723347516),(1177,11363433067675541118981),(1178,3449173),(1179,75264709082523058977366166),(1180,414377899525849108),(1181,1013428677710069965),(1182,2531449),(1183,9076838540038265700486),(1184,208914793111597),(1185,6863004042621361627236),(1186,999917878961684615),(1187,25636356161),(1188,1153058408301502633),(1189,414377899525832712),(1190,66524816064560),(1191,1085491219751551112),(1192,508963387104280624),(1193,2629943),(1194,8818579613909079687364),(1196,66524010545172),(1197,8120705072),(1199,169330495365156),(1200,1724940787072729168),(1201,3023207),(1202,1153058408905760952),(1203,959370087072440467),(1204,136905708183736),(1205,968383332164452484),(1206,210021687107687),(1207,53332018757640),(1208,18790916104),(1209,1720437186975481918),(1210,118761014739080),(1211,3416373),(1212,981901280825409620),(1213,9076770979996205572231),(1214,508966138433732688),(1215,508963389520445520),(1216,1153058410314768553),(1217,8892199939422498881672),(1218,3449209),(1219,25635987503),(1220,544986138151632916),(1221,131957436039345),(1222,3383655),(1223,2941285),(1224,15384967400829514850324),(1226,508967237810896944),(1228,131407076188334),(1229,8892402623948336406704),(1230,9445818464105330745541),(1231,633896030576569881606447734944),(1232,1860047126156558406),(1233,95668787273862),(1234,1279075624513863692),(1235,8892199939422498898056),(1237,794677),(1238,8120942654),(1239,414377898989232148),(1240,20804182047),(1241,25502162997),(1243,9076816019291618558130),(1244,25503309884),(1245,1108012517093875847),(1246,9076816020390525943983),(1247,170428664791078),(1248,35737483739174),(1249,1026942224767164565),(1250,14942340134597927993410),(1251,50581897461820),(1252,1715904446934171684),(1253,127008023158934),(1254,170428664815654),(1255,554661822473859659052858130574),(1256,125909249728676),(1257,9076816018191502762162),(1260,175926222913567),(1261,66528037314601),(1262,2150098843603384418178676142686212),(1263,8855491123602639126724),(1264,8855504620654807031944),(1265,486442092378947664),(1266,27985150012),(1267,53332622934076),(1268,53332488618044),(1269,169328817643556),(1270,262473514794756239832709087236),(1271,170430946590758),(1272,170428463489062),(1273,13134536697924198768681),(1274,23690199102),(1275,1531278304836354068),(1276,262470492037476332793527369762),(1277,9445602264932790042685),(1278,2398355985748044693524),(1279,27917451272),(1280,14647012050793696116740),(1281,127006949146676),(1282,140754200223957),(1283,1121518367436087431),(1284,109413085282471),(1285,14610298741271156064322),(1286,59377990467632),(1287,59377990410288),(1288,170427859386390),(1289,9076816018191838306482),(1290,1153058410315129045),(1291,23623114846),(1292,3121433),(1293,62126903795765),(1294,508963389520461865),(1295,1585329197751713809),(1296,140754200355000),(1297,22885007452),(1298,193528073035868),(1299,8449626689440888561684),(1300,140754200477909),(1301,102770058275970783453151252),(1302,18791604246),(1303,50583239663669),(1304,208913383923781),(1305,972894631594459229),(1306,153934379532305),(1307,1612350795918647337),(1308,117658348167263),(1309,21475369022),(1310,1531305793096949828),(1311,238048428572710),(1312,70730683680981960566825122),(1313,29058834440),(1314,25503309916),(1315,1711493767650377820),(1316,1878126953862234181),(1317,486439342995816468),(1318,27649736796),(1319,972894631594008597),(1320,8633945525140149616802),(1321,1121531561642565813),(1322,186923151433810),(1323,1121517267924459668),(1324,68915560935102388437680260),(1325,1387155418031472676),(1326,29058670640),(1327,14362869857),(1328,436899746758688776),(1329,210013231210558),(1330,887308094182588581),(1331,20804059167),(1332,1531277205324840980),(1333,18791178271),(1334,216195324518236168),(1335,414377900465373204),(1337,12987016795678822875185),(1338,753729),(1339,1031448573777313925),(1340,208914793406524),(1341,208914793406556),(1342,9076811516241478590614),(1343,1441187618913329169),(1344,20871757886),(1345,12886450351),(1346,292768063861080086),(1347,20871036948),(1348,68010194893611054251901087),(1349,1031448573240713380),(1350,125909249663140),(1351,972891881876004997),(1352,972895731307806868),(1353,696373),(1354,123314603042287727034376258),(1355,6510092319),(1356,136903627808952),(1357,1585320401323008017),(1358,62870636662092569238446216),(1359,210014305050718),(1360,22817710162),(1361,1121523316177813670),(1362,1121520016703365304),(1363,3121509),(1364,74357239914028594649227462),(1365,9076811514592278274246),(1366,9076770979995400192147),(1367,633893310382804295846721093836),(1368,131957435981998),(1369,274853821881965740856030101538),(1370,25502064700),(1371,34156213174254881468891184),(1372,136905708282040),(1373,4058747620860099018790),(1374,1612350795918647366),(1375,1657386792527913008),(1376,9445746396616225038496),(1377,187473981046844),(1378,5192893616363044919269152202686623),(1379,77379554463065167451390111),(1380,544997684097597508),(1382,633896029395852146902847185041),(1383,1080990368634101844),(1385,8120967262),(1387,5213094309532466471032427897823368),(1388,1022420481855627428),(1389,8707894630472018731177),(1390,1022418282630906004),(1391,1153054011731746992),(1392,130303671771268),(1393,1080943079768596521),(1394,8302021240249378193558),(1395,1612345298226036774),(1397,14228299911),(1398,1108016365720871110),(1399,136904298733752),(1400,8855301925678172479529),(1401,140754200305848),(1402,66524815949855),(1403,9150553421901131186296),(1404,77380144655275690485457056),(1405,136905372737720),(1406,136904701649080),(1407,16711868600),(1408,64382642513860942950875268),(1409,18790547461),(1410,1612349146651205673),(1411,14362591255),(1412,1585329197751640141),(1413,815249400095285269),(1414,1441214007528095785),(1415,60479649857621),(1417,229254684647484),(1418,7932901679850289528979),(1419,959366236768223379),(1420,1153054009718079597),(1421,108210667235642776568184879),(1422,633889380303826250389373829136),(1423,1040450275608494216),(1424,1053966022494265479),(1425,13209454080476299665487),(1426,53332421550142),(1427,1396172512689307655),(1428,20804255763),(1429,544961945942654984),(1430,14020678550028977307740),(1431,193520556802139),(1432,193520556793941),(1433,50583239639071),(1434,1026918033095172228),(1435,18790735880),(1436,1612350795918647334),(1437,2293779),(1438,1612345298024710185),(1439,118211795656837),(1440,1022440824968487117),(1441,122105418783587037975224354),(1442,9150589481488032718968),(1443,14942159955973250269188),(1444,981897982156210240),(1445,202317723689040),(1447,1108007568553975958),(1448,170428463464479),(1449,999917878961758343),(1450,421967749342159459622477478531063248732164),(1451,1603343596663906372),(1453,193520556744784),(1454,9445818463005818880111),(1455,66528037609569),(1456,9445602263833278414911),(1457,119861130412236),(1458,6510329921),(1459,18791702536),(1460,175926222913583),(1461,7969961827575153287318),(1462,25502122043),(1463,208914793332781),(1464,2271892338242268744948661323317264),(1465,7969952820926124441736),(1466,12433582936723997425730),(1467,277330608654923736974124138512),(1468,1040453574210543826),(1469,1878056576125411405),(1470,1612345298024800335),(1471,8120352788),(1472,1612345296145506342),(1474,170427591024662),(1475,1396143375564267558),(1476,25502244956),(1477,238048629997628),(1478,10000211990),(1480,153937332477957),(1482,56494340006368608041272482465790869508),(1483,10773389459995748507652),(1484,8120336392),(1485,8120352776),(1486,1603340847884836932),(1487,1603336998922854436),(1488,10920756240954983374856),(1489,14966267966),(1490,1108016365720871127),(1491,210030344020047),(1492,208913987674157),(1493,170975534678024),(1494,108312969494662),(1495,846776247694688277),(1496,51681409089596),(1497,10920657160112907026437),(1498,972895730300346391),(1499,21475369019),(1500,1126035161941164083),(1501,1531274456948449348),(1502,1531279404817883141),(1503,9076770979996205965471),(1504,3800484180132679155720),(1505,66526963810396),(1506,972891882010058887),(1507,8412688191692588777604),(1508,770113),(1509,208914457567285),(1510,864771401797632097),(1511,115461603283132237126287395),(1512,1085486270740832391),(1513,9076838540037124849798),(1514,53332622876737),(1515,959375034069352613),(1516,1121528812863496376),(1517,140754200207544),(1518,9445746397715736682656),(1519,9445746394416597434527),(1520,8120868886),(1521,1035950524204638342),(1522,25703448636),(1523,972895727683428447),(1524,66526963810389),(1525,196270074069052),(1526,1085493419445756077),(1527,129757876101284),(1528,129757876101316),(1529,127008962543725),(1530,9076770979996407218326),(1531,7859128219301800099880),(1532,23623114832),(1533,1121527164602982497),(1534,1040450275608494276),(1535,1121523315238371524),(1536,508966138433749072),(1538,136905708200120),(1539,1031448024491663570),(1540,1153054011597529264),(1541,24092983358),(1542,1603340847884836900),(1543,8121073726),(1544,9445818456959444779168),(1545,1531276106215890964),(1547,544986138151632964),(1549,8120705084),(1550,3088695),(1551,2547833),(1552,66524614664214),(1553,9224480049372071608498),(1554,169328817643540),(1555,25502253121),(1556,153934379515921),(1557,990910679573217413),(1558,53332018757654),(1559,5704785980),(1560,696385),(1561,7268863942938726662278),(1563,1121523316177100897),(1564,2924853),(1565,20804280355),(1566,12684566625),(1567,544994935318528068),(1568,9445818456959444811991),(1570,125908511531156),(1571,125908377297060),(1572,436895897663053884),(1573,66526963736644),(1574,1108016365720846543),(1575,136905372737751),(1576,130857387704535),(1577,262470492258868793473375944722),(1578,140754200477911),(1580,1697912591433105444),(1581,9076770979996205965462),(1584,1031443076219551892),(1587,8892199937773231456420),(1589,9187478466036428849302),(1590,1040450275608469640),(1591,170428463489055),(1592,140754200355032),(1593,972894631594926228),(1596,28991782972),(1597,8855513634452071104648),(1598,292768064666484758),(1600,12080816263),(1603,140754200477921),(1605,129757741859029),(1608,1040450274332835975),(1610,1013428677843869831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687981,get4 s2687981 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687981 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ea0b3c4d5135d 0x282a0b4c6c511b6 0x11e45e783790de2 0x16642cf880701be) (w 0x194440184d50c6a 0x205c40787f30006 0x1fac0b287fb1016 0x1c8436288f7000e)) (q (w 0x1fbc33a87970d9a 0x1ffc307862502d2 0x99c3fd40038dde 0x172a001c00302ca) (w 0x5962f485f10832 0x206a0b4c5970bcd 0x1c3f5800304ba 0x1e1b385468007))) (q (q (w 0x270a0b5c40304d5 0x117c63541e987f6 0x99e2508c9484bb 0x2d02135c49d0e3d) (w 0x129c3bb4273894e 0x31e30680c686cf 0x31b2201c60d1809 0x183c49b4547894a)) (q (w 0x1c7e3068c228ddf 0x27a16dc49d05b5 0x137c5bd409f8032 0x1dde1f183208e8f) (w 0xc822eac3cb0ba9 0x17f42c1432189be 0x137c33e457f8afe 0x20dc03788868b07)))) (q (q (q (w 0x1fae05e8aac8fcf 0x2d1a3f7c54513e5 0x1dea3f9c00301aa 0x27723fdc61b1322) (w 0x89c16e80b30092 0xb1c0e282a70546 0x1b6c358867513e2 0x1ffe00181a70516)) (q (w 0x1ffc0e282050545 0x69c14586b10cea 0x8d434d81c48fff 0x89658281a7044a) (w 0xac02480b30ccd 0x236c1538557058e 0x1aac354897711aa 0x5f42a280050516))) (q (q (w 0x1ffa015c003034e 0x1414586751266 0xddc22c87068d37 0x155401283eb0cce) (w 0x10c34d87490aae 0x1ae4379802b038e 0x15140d38573000a 0x162c0be828b044a)) (q (w 0x1c1a379c003160a 0x21fc383445b88b6 0xfac38286f106ee 0x115c43843778006) (w 0xddc22d87070cba 0x1d242ab855507d6 0x162c12b80050d36 0x15cc0e38043160a))))) (q (q (q (q (w 0xdde0018545034e 0x1bb222dc183054d 0x30e42ab469b8006 0xb7c16146ed854e) (w 0x27bc2b846f185ba 0x89e11582270e0f 0x14da09cc8b70271 0x1492401c44d094e)) (q (w 0x2c02278c61509e2 0xe9c241480781d2 0x11c2243c807090e 0xcc434d83c9099e) (w 0x28c4238480b8006 0x203e471892509be 0x30320c4c2030311 0x6c00e481197d6))) (q (q (w 0x205e3e080170022 0x18e23b8c8d50ee1 0x1bf419d481b8606 0x124237ec31f0516) (w 0xe82438c04d00a2 0x64006850b01f6 0x18441cb8aaa91bb 0x14e426389889267)) (q (w 0x45e0018116926f 0x2aca042c0030109 0xc32e49578006 0x2600180088cbb) (w 0xcc243fc00310fd 0xc50043318006 0x199e001866692bb 0x1aea35cc0030d71)))) (q (q (q (w 0xc35b46bb8006 0x198600186608d6f 0x2e520f6c00303d9 0xc34b49898006) (w 0x26460018b428d2f 0x3c24c9c00316e1 0xc06840f18006 0x9de001827681a3)) (q (w 0x27e24cbc00316a9 0x16f446040038006 0xe0c1df49a98b72 0xc9427e8646935f) (w 0x226c318889c936b 0x275633386b89387 0x20a24ebc0df13f9 0x17aa4eec89b02fa))) (q (q (w 0x2e2c3d249ef8b96 0x26d619289b513e7 0x27e610e82130bd5 0x28062a285b31575) (w 0x1ae035865d0cf1 0x61e0c386670d4d 0x6c00880170e75 0xcc41e44679915a)) (q (w 0xd0418a89908d4f 0x17d42b84991867a 0x1b6c538c98d058e 0x2ace3c28779155b) (w 0x16fc1948a8113e1 0x5f41534a81835a 0x29060b78a409597 0xa8c1528029030d)))))) (q (q (q (q (q (w 0x303c11889f0830f 0x137c26780030d2e 0x175a568c30705ee 0x16e43218ad58812) (w 0x1e043b3877911ee 0x2c064718ab495d3 0xeea588c953119d 0x2d061c184890062)) (q (w 0x19140e286ad0f3d 0x1582356c5b3034e 0xbc33c4b4382ea 0x19d44928a2a968f) (w 0x322a515c7850ef6 0x231a5a6c5930b1e 0x22825aac7c104fe 0x2d662c9859118a2))) (q (q (w 0x16442be805b0af5 0x12845b14b718b26 0x2e0e30086ea96f7 0x19925c5c1a713e1) (w 0x1a45aa4665834e 0x69c60781c90b66 0x1e143588313049e 0x20cc5ac88bf0c36)) (q (w 0x23dc47888c704fa 0x22fc18986150ef2 0x16cc4ca4b5596b2 0x2e4e27f8956971f) (w 0x22825cac6450c8e 0x189e3138bcf8c1e 0x2d5446583470686 0x163c5a181c48687)))) (q (q (q (w 0xec431643478b26 0x15842f38a65059e 0x16440fa864f0abe 0x13c21d8c5930b1e) (w 0x1ac439b4b4389ae 0x15840ba86150f0a 0x20cc2c9858f049e 0x23c21d8c3b11196)) (q (w 0xd1c4194b558656 0x10de5ba843697d7 0x22dc12781a717d5 0x2bfc5b14b759066) (w 0x1abc3c0861d1196 0xf6c1eb83d116ea 0x55c3f0434f869e 0x190c17784fd06ae))) (q (q (w 0x23dc26a85b3049a 0x232c44986150ef2 0x2fae173835696eb 0x16cc2ed853d0c85) (w 0x238c47b876717d6 0x186c3bd87790f02 0x232c5ba88ad02ba 0x13cc5bd853e8a7b)) (q (w 0x16cc2ed86430852 0x23dc1ed83d707a2 0x186c3c087670ef2 0xe3a5bac8cb118e) (w 0x68c0e4857500c6 0x13d450586970dee 0x167c2d082dd0856 0x2afc12685db0c86))))) (q (q (q (q (w 0x21f42c385b311e2 0x2dd433c84d50347 0x1ac44c688f70ece 0x186c3c287790f02) (w 0x93c449853d069a 0xd0c1ed83d707a2 0x231c0fd81f5050a 0xd3c41988b70762)) (q (w 0x14640d143439196 0x23dc3b386430bb6 0x1de43c086b1131a 0x14fa0d1c5b30f0a) (w 0x176c2798429094e 0x1e0447b87670c86 0x231c0ae86170ef2 0x68c30b434d9196))) (q (q (w 0xd0c2d9834d0cf2 0xf5c1e8824f1196 0x7ec0fa828507b6 0x20cc45b83b1118e) (w 0x168434b41a3869e 0x103c27a8431050b 0x190c2ed85d9064e 0x23dc3b68b8b0aea)) (q (w 0x1aa435888db131a 0x212c0d38a81068e 0x93c5b18119059e 0x161c1ed83d707a2) (w 0x68c1a7883310fa 0x22dc1d888c70b66 0x15d43a186428687 0x236c4c688f7058e)))) (q (q (q (w 0x69c14583470d52 0x259425182cf1096 0xd0c45688a10b66 0x68c1a78833049e) (w 0x68e45b83b1118e 0x1ffa1a1c1a70391 0x1ac44c6817d040e 0xbc3c287791096)) (q (w 0x21f42c3824f0c2e 0x68c41985450a9a 0xf041c68abc840f 0x1f0413f844f118e) (w 0x68c419805f00d2 0xd0a1a3c4a10382 0x81c45683470c3e 0xf6c5b18833049e))) (q (q (w 0x1ae2103c3d107ae 0xac112821105ee 0x23544c682a30aaa 0x71435586a912ee) (w 0x212c0d3828b02fa 0x15142c3824f059e 0x1bca015c8330346 0x2e2c15183270422)) (q (w 0x263446d89770516 0x1aac46a85550d52 0x20cc112c54502fa 0x93c0be87370346) (w 0x231a1a3c8330346 0x2d1a1a6c64f0eca 0x15340d3834d12ca 0xf441eb83db16c6))))))) (q (q (q (q (q (q (w 0xd341a3884a869b 0xac0d18833049e 0x712015c2071196 0x68e0be81a7044a) (w 0x236406f8ad108f1 0x159c4e883711126 0x176c2178599116e 0x19d44928767157e)) (q (w 0x1e143bd87810db6 0x163c2c385b30c2e 0x212c465887d0b26 0x93c0ea82cd05a6) (w 0xf6c1eb827b102e 0xac13e88c707a2 0xd1e25288a0840f 0x10d445684a11141))) (q (q (w 0x18543c087670bb6 0xd3631388cb0b66 0x22dc4568b4d155d 0x13cc2cc8429086a) (w 0x1d9c54f8abf0bb6 0xf443bc878111ee 0xd3430b85b307b6 0x231c10386271196)) (q (w 0xf5c13d881704fa 0x93c01583d107b6 0x149426a8892869b 0x1dac5b187391532) (w 0x194433c84350bb6 0x16cc1ed83d707a2 0x140c09e8b7e869f 0x37c60986b30e52)))) (q (q (q (w 0x2d3456d88931096 0x16642cf842f116e 0x2a7c3228abf0bb6 0x1e0449288f70ece) (w 0x185428b877b0ef2 0x161c1a788cb0caa 0x231c2d9887d0b1e 0x205c103834d0696)) (q (w 0x93c015827b04fa 0xae1ed83d707a2 0x72209ec15d0a81 0x131c31a420780d2) (w 0x133c26a84368697 0x268a1a6c87d0b0e 0x2d6445f434f96e2 0x19e2015c02b0763))) (q (q (w 0x29942af43d1818e 0x163c0fa83d78ac2 0x15c4d143db8b26 0x10de1778ab4885f) (w 0x22b432684530bcd 0x164c2c78591018e 0x187e127895a8a7b 0x14f446586ab90c2)) (q (w 0x7d401582810506 0x2fc1b5453d83f6 0x102435347378072 0x1ffe4ad88ca8ed7) (w 0x93c2c98591018e 0x205e0158861115a 0x253248ec91d0ef1 0xac3554a65849e))))) (q (q (q (q (w 0x15f40e88ab88d57 0x164435588cb0c1a 0x74640b853d0b26 0x155229ec0290309) (w 0x232a40bc20b0422 0x18aa557c6ab068e 0x116c4cb4ab5979e 0x3cc0d688db12ee)) (q (w 0x1b7c37082f105f6 0xcfc4eb88df1382 0x22fc127887d0b0e 0xa2c015886103a2) (w 0x158442588b701be 0x163c55a81d505a2 0x214c52b41d18b26 0x13cc14d80c1115a))) (q (q (w 0x117c12e860b0dde 0x1ce445087e10c1e 0x1bf437380ef01ee 0x165442582fd0676) (w 0xc7c127859303fe 0x2282178c02b10c2 0x224c17882d11532 0x2abc430831f03a2)) (q (w 0x74601586ab1196 0x1894326802f1159 0x7ec0fa828305aa 0x2ad45e788330056) (w 0xbee1cc8bd085e3 0x182c450846706da 0x2ad401d82ad179e 0xbc42af856107b6)))) (q (q (q (w 0x164c2c788150b2a 0xac0fa82830502 0x135451741f583f6 0xd1c0e881f48503) (w 0x69c5c089be83a3 0x1de44c687850db6 0xe3c19886fe83eb 0x74430f88ca8507)) (q (w 0x18d2015c02b10c2 0x180415941d1899e 0xd1e60f82c885e3 0x253a0a2c05b0289) (w 0x16dc34b445b894e 0x164c2c785608c3f 0x18341a7857c8d57 0x30344c786f2869f))) (q (q (w 0x16441a746f382fa 0x1bca1a7c59303f6 0x16643c4830705ee 0x22fc1ed88b70de7) (w 0xb4c4258833069e 0x281445046fd859e 0xa2c18f89d71126 0x2184168884b05fe)) (q (w 0xac2f488c70dfa 0x1aaa40ac58f0b22 0x1d9435688b702ea 0xd3c12f88bf034e) (w 0x218418f88151066 0xac2f488c70dfa 0x189e313858f0b22 0x231a40acaff1141)))))) (q (q (q (q (q (w 0x2054313864f0dfa 0x214e06b89fc8dfb 0xa9416280b3030d 0x29e40d7828b1716) (w 0x1b6c17f89cd1282 0x1e7447187a50cea 0x27320c3c31f11e2 0x164c2c8857d033e)) (q (w 0xb44017883291bf 0x28cc1d5498f902a 0x117c30581ff055e 0xbfc14088931142) (w 0x16542a6898f1096 0x218440a86230c42 0x263e37e86270b26 0x224c5d68be717a9))) (q (q (w 0x22422f84670fc2 0x20cc30581a71142 0x21842ca82d1055a 0x205431186210dfa) (w 0x164406388bf0c4e 0x1aac2c785930abe 0x24b2311c98f116e 0x212c17f831f0516)) (q (w 0x22dc35581750c46 0x188e37e8861131e 0xc7c45f825f171d 0x2184168834f1066) (w 0x193446388150dfa 0x24b63138623115a 0x237c4c7c187117d 0xbfc53c87970db6)))) (q (q (q (w 0x218443e892d1096 0x231c40a86210dfa 0x189c31188ad0c9a 0x22fc12f86ac91bf) (w 0xb441a78833063e 0x231c40a86fd10c2 0x189c31188ad0c9a 0x237c45b86ab02ea)) (q (w 0x73c2be898e869f 0x1aac1a7884b07b6 0x193446388df116e 0x20543108623115a) (w 0x164431386fd10c2 0x1e220e7c87d0b26 0x1d14493434f8612 0x1e2c3c88793131a))) (q (q (w 0x2a4c42543db8a8a 0x188e16e86968c43 0x29e42ec833711e1 0x1d4447187610f42) (w 0x16cc2cc874d131a 0x16742cd8696866f 0x1aae1d786668c4f 0xa8a356c3371579)) (q (w 0x137427846fd82fa 0x163c2c885e88f13 0x232a3d0c8c70056 0x17ac21481cf0f12) (w 0x22b42c785910056 0x205646388610ca6 0x18543bd88e31365 0x155c5cb855291bf))))) (q (q (q (q (w 0x73c61e88ca924f 0xa3614682a2925b 0x263e27c85bd0c85 0x2eea40ac8150f41) (w 0x19843a949c1899e 0x17ac22686588ea7 0xcd4015858f0b22 0xdd42ab49cd839e)) (q (w 0x273446349d782fe 0x1e123d0c7a1102a 0x1fea40ac61d1486 0x128454447fb81be) (w 0x97c0e787fe918f 0x303a3ffc7a11066 0xd324e6c69705ba 0x1a5c10581cb00d2))) (q (q (w 0xf8c43e8587099e 0x133c26f8622869b 0x16e42e886350c6e 0x21f42c389ad0c86) (w 0x232a311c1cf1196 0x304a4fec1cf0efa 0x28ce34b8a2f81b2 0x290e43e858705ba)) (q (w 0x2284544c6111749 0x137c31a45918b22 0x27f255ac59f155f 0x4a42394a439486) (w 0xb7434b8457096e 0x161c2d089fd0c66 0x16ec4d6898510fa 0x1dec49286430b72)))) (q (q (q (w 0x232c30e877911ee 0xd32094c7a1039e 0x18d431b85dd05ba 0x167c094434d8f42) (w 0x190c2dd85b9069a 0x23dc47186b1135a 0x1dec3c087670ef2 0x73c465861d0f0a)) (q (w 0x2db451941298f42 0x16842dd89fd0c66 0x21f42c385dd0bb6 0x24943c0876711c6) (w 0x232c3d0861d0ef6 0x28ca1a6c129039e 0xb74194887d0b0e 0x16842e78c0f13fa))) (q (q (w 0x1e8430e877b124a 0x18d225bc1cf1196 0xd3425b89fd89c2 0x232c30e877b11c6) (w 0x176a1a6c129039e 0xd3225bc4090b72 0x238c09484b7156a 0x18743bd87810ece)) (q (w 0x4a63d081cf1196 0x16641a6cb4d116d 0x134434b4a338f42 0xf8c185887d0b0e) (w 0x18d431b85dd05ba 0x190c2dd85b91466 0x1de447b88e3135a 0x18743bd87810ece)))))))) (q (q (q (q (q (q (q (w 0x224c3d081cf1196 0x28ce519889295a3 0x1a5a56dc8330252 0x16ec1f182f90616) (w 0x18dc2ec85dd0962 0x2b4425b8adb0c6a 0x238c43e85870252 0x18743bd87810ece)) (q (w 0x20cc3d081cf1196 0x11c4069869a8253 0x17cc0d484c7126e 0x15d422788c70942) (w 0x22843f088bf0ade 0x290c20785010b22 0x17442cf88b7181e 0x5744c6887d0b32))) (q (q (w 0x188c27982610f82 0x2494430825904a6 0x1dec471877911ee 0x1e840e788cb0c3a) (w 0x238c3468b9113fa 0x232c30e87850ef6 0xa0d4c8ad039e 0x21f42c3824d0962)) (q (w 0x190c607859f04b2 0x1de447b81290ba2 0x232c3d088330c3a 0x19c3334623839e) (w 0xebc3f98b3b0226 0x161c31182dd0d72 0x964129868d10fa 0x1e1409485d1181e)))) (q (q (q (w 0x232c41987a10c3a 0x70c5b34623839e 0x117c24d857518c2 0x103c2c888a1117e) (w 0x174445b86430c46 0x23dc4c6868d0b32 0x22b430e87850ef2 0x224c3d081cf1196)) (q (w 0x20cc3ff81290352 0x238c26886348b23 0x73c465861d0ef6 0x188c27186bc8c47) (w 0x161c4d682dd0d72 0x2ba412c825310fa 0x1dec47186370c6a 0x1e840e788cb0c3a))) (q (q (w 0x113c29c46239066 0xd2c31184f3094e 0x5740d488930b22 0x218409482610f82) (w 0x18743bd88e30ffe 0x73c46587a11066 0x1aec54a4129915a 0x135418c832309e2)) (q (w 0x1dd419f8b310422 0x1e14374887d0b0e 0x1e8430e87830e72 0x190a0d4c1cf1196) (w 0xd2e3d0851b0b9e 0x232a2c8c3270c89 0x2d82311c1cf09e2 0x173c3e08c0f02ae))))) (q (q (q (q (w 0x6a44308623086a 0x173428b86550056 0x13f43f0824d05de 0x1e0c39c84d50696) (w 0x1e8430e877911ee 0x27320d4c1cf1196 0x13e40d482530ba2 0x1354126834b09ea)) (q (w 0x1de447b887d0b0e 0x232c30e87830e72 0x1e842cf85a1039e 0x1dec471878d1466) (w 0x232c41981290c3a 0x12c431a4129839e 0xd2e10286968353 0x29f40778bb90589))) (q (q (w 0x16562c9859508be 0x173e45b89430ac9 0x2a7a068c0dd01a1 0x18743bc862391ee) (w 0x22fc3d081cf1196 0x9dc16247c196b2 0x16641b885ce8fff 0x7ec25881a91776)) (q (w 0x4a42c9858f03fe 0x175a2c7c7a10f82 0x238c2cf863507c6 0x164e3c087670ef6) (w 0x140c3948ab50d65 0xccc32281370b72 0x163c21b83530626 0x21f42c381ff03f6)))) (q (q (q (w 0xb343d087c10056 0x184445f41fb8252 0x1a5a0ffc8f10b2a 0x253412a85d1155e) (w 0x250443e85870b1e 0x10de3d081cf1196 0x184421b85951125 0x191447885b9117e)) (q (w 0x1f042798bb7063e 0x29ac3f044378f42 0x7ee45681fb02b6 0xd4c1778a790699) (w 0xc4c19587e102b6 0x1dec47187a10056 0x224c0ff8129059a 0x23dc21b886103f6))) (q (q (w 0x1b6c346892511c6 0x1e143bd87790dd2 0x1e843e084f30c2e 0x228445681cf1196) (w 0x18e452782a483f7 0xd360fd862083ff 0x117c145830903fd 0x238c1a688930936)) (q (w 0x185c3c2877b0cea 0x228445681cf1196 0xd520fdc1fb1096 0xc7c43082cd125a) (w 0x1954094802b0626 0x1e842e681cf0a2e 0xac47883b08057 0x7ec30e877911ee)))))) (q (q (q (q (q (w 0xae0e788cb0f42 0x4a619183190d71 0x73c46588df03f5 0xb22015c02b1096) (w 0x114c2f641cf833e 0x7fe26c8a9a83f7 0x8d611682350ae1 0xeea1a6c31f1841)) (q (w 0x104432143b18852 0x18c0874411881e 0x161e1b0869a886f 0x7222c7c31f0c89) (w 0x1a6a0c4c1c70312 0x18cc15541c9804a 0x173e22683b88b2b 0x72a310c0211765))) (q (q (w 0x191a0e5c0210052 0x5dc476469b864e 0x1dba3d0c17d0516 0x133c3824007800e) (w 0xbdc14647c189be 0x1f860d38574851b 0x802003c5b3000d 0xac4cf42018056)) (q (w 0xcb6015832c9067 0x277a335c02b0cd5 0xac528484b8056 0x866015821890c3) (w 0x2b3243ec02b1589 0xac08248938056 0x460158010820b 0x5a136c02b04d9)))) (q (q (q (w 0xac00d40178056 0x23e015808e8037 0x19c213cc02b04f1 0xac22546718056) (w 0x9a601582688897 0x2c82297c02b0a5d 0xac52048a18056 0x22b6148876e8057)) (q (w 0x1cba45bc0110e7d 0x22fe008801b002e 0x22da465c5b10bdd 0x158245bc01b002e) (w 0x1c320c6c18d0b56 0xada476c0110036 0x155a496c17102da 0x16642ad45578a8a))) (q (q (w 0x25060c882be926f 0xec24a1c3e908e9 0x44c29183b180be 0x23b600b88ec8a47) (w 0x6443d4826903c9 0x1ea62dd864484d3 0x2b0a4cfc5bb0bb1 0x1dfe3bf84e10612)) (q (w 0x211a4e6cab10af9 0x277e54f8643186e 0x27f627080d91495 0x91a519c5c50af9) (w 0x19343164247823e 0x267e4c3899e9483 0x30a521c2030bb1 0x1eca061c24f02ea))))) (q (q (q (q (w 0x158c528c56106fa 0x2ae457d85fd05e2 0xed43354a6b8322 0x16dc0d68570876b) (w 0xa162cf82848b6f 0x159a12ac255067d 0x28ca335c5a906fa 0xe8a015c2010056)) (q (w 0x2a6e1df83c3082a 0x159a557c5d11795 0x158a55ac193070a 0x302c34a4ab98bfa) (w 0x2b0e11d81ba8d2b 0x2b1626f84cf0d2d 0x169a23ac54f08e9 0xdc45f9454f8ea6))) (q (q (w 0x2b3621a85248ea7 0xef2568c4ad1821 0x77256dc05f071a 0x2752590c16d02de) (w 0x98c19f4b3b835e 0x2d3604880ac968f 0x7924fdc31313f5 0x18040664b5980ea)) (q (w 0x2d863a580c6819b 0x1e825b3c98d06ed 0x17d42b747a182f6 0x1d043588b6696e3) (w 0x15140be85550e92 0x170c2bf4b678516 0x2dee0ad87ca96eb 0x2e061c281970ac5)))) (q (q (q (w 0xafa5c5c0570b01 0x2a7a5cbc3850326 0x27342c04ba58f4a 0x2dd61c98b74939b) (w 0x3132138c2711539 0x8ec2f44a9d8b86 0xc7c5d8423b848a 0x190c18c89569767)) (q (w 0x180c5b04bb98c8e 0x16d62da861e96c3 0xa920bbc1770545 0xa8e145831f0672) (w 0x2b4219cc4a11265 0xd9443f461f8c9a 0x7261b181c886cb 0x91a134c2cd04d1))) (q (q (w 0xd844f642478026 0xa162c4828486c3 0x16d21b1c5890c4d 0x6b411345b58b16) (w 0xdde0be8376844f 0x722313c3651015 0xb4453541c98086 0x1e942fa8a3e9017)) (q (w 0x21fe2d989731576 0x24ce4c686af06ed 0x424b9c98d0fc1 0x1a0a4f6c4450876) (w 0x24ac5a346778cee 0x1b54164492b886a 0x29ae1f08586947f 0xdba090c1210989))))))) (q (q (q (q (q (q (w 0x2aee00b801b0022 0x2d223b8c9770ee1 0x23440864ad186f6 0x2eee01b8488968f) (w 0x120a5e7c38914ee 0x8f41004beb81d6 0x2fce2638bc2847b 0x802601c25b0251)) (q (w 0xc0435c4c0b8436 0x300c1a04c1185e6 0x18345144c03867a 0x5c00d8368982b) (w 0xe261c4838707ba 0x118c23083dd06d5 0xe4c1cd838306f6 0x12ac1e083c30906))) (q (q (w 0x26ec0b7836c9833 0xea430284630b02 0x30642418489006a 0x27c201ac60d0956) (w 0x1eb260cc3290342 0x5a60fc25f04c6 0x1a610c3f50832 0x1aec3884c238cce)) (q (w 0x30d623084808e23 0x1d4456580e106ed 0x1b4c36b89770d5e 0x30de1b88b9c81c3) (w 0x30ee13e82cd06a9 0x186a61ec4f30a39 0x62c1594ab39566 0x7cc1994c43859a)))) (q (q (q (w 0x188456541f383de 0x30343a486b10cea 0x69c145817d16ce 0x1d2603481088667) (w 0x30925b3c43d0781 0x1a344b84c4d81ae 0x14da4b8c61b0f0a 0x2f40754c578876)) (q (w 0x129c222853698bb 0x318e118869698bf 0x2642632c0d50219 0x136c29249919822) (w 0xc6c128833e89b7 0x1fb24c8c99104a3 0x69c5594c698c82 0x10c426d4ab38b66))) (q (q (w 0x2c0e0338b0289b7 0x300c608831b04a9 0x300e26d82558d7a 0x1c9a21fc43f1699) (w 0x269a5a6c06f00e6 0x441b6423b8476 0x5b40b989d098d7 0x2dee5bd882098db)) (q (w 0x30420e0c1c10fc1 0x1441dc4c758fe6 0x13cc3114c778786 0x10f4223801098ff) (w 0x32166238c069907 0x1afa644c1d90785 0x4ca645c2650cc2 0x2bb2099c58d0b16))))) (q (q (q (q (w 0x23e45e5458d8b86 0x323e4838642991b 0x13b2649c0df0219 0x1814230855f0b52) (w 0x32561c08c610912 0xf2c22385cb13f1 0xb543154c9783de 0xdc2d581989933)) (q (w 0x32642fe8ab90abe 0xe8a64ccc950702 0x12e425d825d0e3e 0x30424084ed07aa) (w 0x1441b58463017a 0x16a41dc83c300e6 0x193464a83810bc2 0x12e424940c198da))) (q (q (w 0x1054223801b0746 0x4c05e83bf0786 0x18ac24080eb03b2 0x159c2fe86050322) (w 0x30455a8bf10abe 0x3063268c950702 0x17f431582b11931 0xe04327855f0ace)) (q (w 0x306060864d192a 0x23dc3cb8aaf0c89 0xa9415186c50cea 0xe045f842a38516) (w 0x141c27285388e3f 0x32561f585a6955f 0xc1c17681811391 0xca40d6869485db)))) (q (q (q (w 0x15f4504857a8d2b 0x2726490863c8afb 0xc2407284e1054a 0x9e6186827881cb) (w 0x41657c887d020a 0x57a152c5fd1095 0x7f4091430d889e 0x28260348b9890fb)) (q (w 0x182a64cc8290f72 0x21f264dc17102e6 0x36464c487d8032 0x32761c8848e9933) (w 0x327262bc50918ad 0x2f7264ec5090942 0x173a5eec4a10a12 0x4421c83690ce2))) (q (q (w 0x327e25080170036 0x184424786050b09 0x328e302848e9943 0x110a1a3c32b068d) (w 0x142c07f44438a12 0x1844497848f194b 0x329424a4ca78942 0x13e42dc8648994b)) (q (w 0x32ae01284789953 0x1cf434680dd0226 0x3132656c733124a 0xfc4c44c4d8612) (w 0x32be5de810d0226 0x1202576c60d15d9 0x5da658c38909ce 0x82c34b4177860e)))))) (q (q (q (q (q (w 0x82e2ee81c507c6 0x9641f1c4e30d2d 0x941b2420b8416 0x44c23c8473007e) (w 0x30745c2403f821a 0x27524a6c94d0c32 0x319408882910082 0x1a344a682c50592)) (q (w 0x18643c286db1652 0x44648389868083 0x241e3008609091d 0x25361b5836d091d) (w 0x242648487910c6d 0x190a5c2c2ff1369 0xfd44f74c1d89e6 0xbc41443f58796))) (q (q (w 0x5bc0b985809967 0x20043088397196b 0x32e63268c70996f 0x1ada65dc27d1641) (w 0x8240e24cbd8dee 0x1e143588179181a 0xa0a0bcc77b11aa 0xb2416180430172)) (q (w 0x69c11382350686 0x303a021c6b10db6 0x244c28140b98b62 0x1a5a489c5bd0507) (w 0x11642394cbf881e 0x248649089b29983 0x2b02661c4c714f5 0x23dc5aa4ac189ce)))) (q (q (q (w 0x5cc0b68a8c998b 0x221a546c5610b5a 0x7c45464cc78c2a 0x146a546c17302da) (w 0xca414247b18f62 0x332e47a873e9993 0x204c3fb8713071d 0x15c4025856e8e27)) (q (w 0x238c26e863a8097 0x3c443861d0ef6 0x18ee2cc80150032 0x1fb431d82ef0571) (w 0x18ee067816d02e2 0xdc4244849d1001 0x1c5c0dc855b098e 0x235400a8019001e))) (q (q (w 0x156c15089088ab7 0x18ec06f861d0ef6 0x6400788870b32 0x2002150c0cf002a) (w 0x6406f8717188a 0x156e0678015001e 0x5cc1c089b90ac9 0x5b40b882b905de)) (q (w 0x18ec58987fc8c77 0xbbc30e877b11c6 0x20242ad87ed0572 0x5b40b880cf0542) (w 0x5400c800f110e 0xdc43b986348543 0x5cc0b684d508f2 0x18ee2cb878c8ab7))))) (q (q (q (q (w 0x156c38b83810aca 0x18543bd892511c6 0x3c443817302da 0xa8615080150032) (w 0x6e630e81b90ef5 0x1e32150c2a11011 0x156e30e877b11c6 0x3c4438b5f0541)) (q (w 0x292150c0150032 0x1a343408113004e 0x7421a85dd0eda 0x2c8402f8075049e) (w 0x3c00c82d303c2 0xa840b7816d002a 0xacc26e854a804f 0x27fa052c16d02e2))) (q (q (w 0x173454687150ee2 0x6400a800f0e1a 0x1e5c3468b028567 0xacc3f682cf014a) (w 0x9c386806701aa 0xa8400a800f0032 0x21e45858a6c804f 0x5c4033817f04be)) (q (w 0x1734546871502da 0x29600a800f0032 0x7845908075050d 0x2943f482d101ab) (w 0x5bc0b681f10b9a 0x6439282a103ee 0x18da052c015001e 0x36c17f81830d9e)))) (q (q (q (w 0x9c39280a50e7e 0x642e68a8d0e2a 0x1fa2013c015001e 0xbc252860f120a) (w 0x5400780190e5a 0x5cc0b68560814b 0x5fc2cc871482ff 0x165c00a800f0032)) (q (w 0x352013c02702ff 0x7dc0b7816d03e2 0x1b1449986ca81ab 0xa2c02342b38516) (w 0x31c5588bd2808f 0x1c34199880d0c1a 0x5cc00a800f0032 0xc5c3fe45dd83ee))) (q (q (w 0x1cb400e8a99086a 0x7845908075049e 0x29439f85dd05a6 0x1734546817f0e2a) (w 0x5b400a800f0032 0x77a052c2a102de 0x93c3468277145a 0xc6c18a87970d6e)) (q (w 0x3d431b82ed141e 0x204c3fb816f02da 0x354168873f0516 0x5fc01388790fd2) (w 0x17341508a8d0e2a 0x5400780a50e4a 0x29439283050032 0x9e00a800f0032))))))))) (q (q (q (q (q (q (q (q (w 0x29632882d315e5 0x1cfc65b86f30e5d 0x2014052870d059e 0x6400a800f004e) (w 0x201432884ad0c5a 0x3c00c8715004e 0x56c56340d5802a 0x173454680d482ff)) (q (w 0x5bc2e689cc81ab 0xa8630681f702e6 0x7f40f8831118d1 0xb44224870c85db) (w 0x1c94150872f05da 0x54007801901aa 0x1fdc0c342ed853a 0x35439282a10e5e))) (q (q (w 0x1cfc00a800f0032 0x54007801905da 0x354546880881ab 0x93444340d58b9a) (w 0x1ff427082ef01aa 0xa860078019002a 0x14ea176c26b1011 0x131c176431189ca)) (q (w 0x238c177824d14f2 0x221c15086170ef6 0x5400c800f01aa 0x1cbc2d981c08543) (w 0x142c248838d072e 0x3bc07b87c90942 0x221c013880516fe 0x5400c800f01aa)))) (q (q (q (w 0x5b40b88bae804f 0xb34013870c85db 0x1cb415082ed0c82 0x9e00a8019001e) (w 0x2422150c397194d 0x221c13587150b32 0x5400c800f01aa 0xc5e26383aa85db)) (q (w 0x9c392830505da 0x3c00c80150e5a 0xbb43be87fc85db 0x221c0138725060a) (w 0x5400c800f01aa 0xbb61958b50804f 0x313218dc6111251 0x177630b87850cea))) (q (q (w 0x35444380270e7e 0x9e00a8019001e 0x35630784a3091d 0x16cc0cf85850e5d) (w 0x3bc32282c90b62 0xdb41b5836f0932 0x1d41df4585804e 0xa2c17f8c7c8c83)) (q (w 0x1db6252894c8de7 0x97c206877189e6 0x1dc23b9c60f004e 0x19023c6c60f004e) (w 0x1034131801d094a 0xda43b9870d0f1a 0x331c206c02706d6 0x192453986788c83))))) (q (q (q (q (w 0xe3a3b9c4f30a16 0x23c4397478d881e 0x1f4c3b984990c22 0x96c02080ef01ee) (w 0x1ba447b8739067e 0x19043c287790f06 0xf641af870b063e 0xdb41e683d306d6)) (q (w 0x10362068887004e 0xfac02585f308e1 0x82435c80030df6 0xca419385d70bb6) (w 0x36401f44718b66 0xd7c38584710862 0x1dec49287850d1a 0x1e043b38779131a))) (q (q (w 0x13e427a872f0c3a 0x221c308849d0e2e 0x82434b44718c1e 0x146426985d70bb6) (w 0x13e424e871708e2 0xc9c1af870b09ea 0x1e043b385b30652 0x221c308872f0c3a)) (q (w 0x37433344718c1e 0x128433c40d381a6 0xf341ec83d308e2 0xda41df4471804e) (w 0x28b401384d386d6 0x3bc30e87850d1a 0x13cc013836b0922 0x11c6307888708e2)))) (q (q (q (w 0x11c430886230e5d 0x183c443861d0ef2 0x15ec12285c888e3 0x127c24246418b02) (w 0xdbc1b586408ee7 0x9c1e984710b9a 0x1fde1678aa48f93 0x1de424788f71839)) (q (w 0x1fdc443861d0942 0x10345a4836d06d6 0x9c1e683d907a6 0x1f2439785b308e2) (w 0x13e410480028fef 0x175c2ed84b107de 0x1ce43b38acd143e 0x16cc30e87830f02))) (q (q (w 0x4643c343ef886a 0x1f4c047801d07de 0xd7c38582cd0656 0x1f24397840d1692) (w 0xf341e987f70cf2 0x4621f7c02707b2 0xf4c2068b49059e 0x1ff601383d9079a)) (q (w 0x3bc3bc8c7f0931 0x1ff44438ab30c3a 0x9c238836d06d6 0x1f2439783ef0e1a) (w 0x1734309865487df 0x294a1f7c3ef0fee 0x2d241f78787094a 0xf341e98471081a)))))) (q (q (q (q (q (w 0x1dea1f7c02707b2 0x1bdc02547f78cda 0x127464987168ffb 0x1cfc30b87850d1a) (w 0xdac24c80ef07de 0x9c238894d06da 0x1cbc30b877918fe 0x25b439748098f92)) (q (w 0x11c43b688f70f92 0xf641e988090f0e 0x3012409c027079a 0x11c42068b4905a6) (w 0xf641e988090f0e 0x2e92482c027079a 0x296c38b49338db6 0x3cc24a87a1093e))) (q (q (w 0x1c2c16380ef01f2 0x24ca4dcc28b06be 0x69c4dc876d09e6 0x204c36289050e1a) (w 0x11c41b6836b064e 0xfbc39f87c90e5e 0xf641e988090f0e 0x1c5a1f7c027079a)) (q (w 0x128c65244718e6a 0x9c1b6836b01aa 0xb3c66547358c1e 0x191c3d286db0c56) (w 0xdb41b5849501de 0x183c1f7840d1692 0x9c1ec83cd07a6 0x1db424f84708edb)))) (q (q (q (w 0xf4c39a867907de 0x1dc401383d9079a 0x1202238c0270c1e 0x1b6c2c247358936) (w 0x23c439786110f0a 0x13cc30a877911ee 0xfbc2388887135a 0x11c614e80ea87df)) (q (w 0x2f4a2c2c60d0c81 0x12ac240476d8c1a 0xf641f78b628ee3 0xfbe01383cd07a6) (w 0xbe4185899f0d2d 0x1f2653c84e309a2 0x162404c50900b1 0x79c42548138a0a))) (q (q (w 0x4f2482c3b903cf 0x1f2209ec65308a6 0x238c2cc863515d2 0x1d9c3bc88f70ef6) (w 0x8d458d44538f02 0xe4c06547c98a8a 0xc2c26883e29267 0xe742c643e385f2)) (q (w 0x26e61c0819c933f 0x26e24e6c1a71421 0x2eea4dcc4811856 0xe0443b403b8076) (w 0xec0ce89b913ff 0x6762d4855e8077 0x1f424dcc9ff18c1 0x117c3b949ff8a1e))))) (q (q (q (q (w 0x148c5da810c8ee7 0x2e2c5e945238732 0x18441ce8aa89423 0x117c2728482943f) (w 0x29b62a28c5894a7 0xd4a539c5450dd9 0x8243ba4a8d865a 0x118c0224aa58422)) (q (w 0x29ce0be8a72808b 0x173a554c5050fa1 0x17841e145cf872e 0x3184302856295e7) (w 0x120a585c4ab0702 0x131258dc46301ce 0x2aa428280bf0bf6 0x1dfa529c45f14a6))) (q (q (w 0x161a072c0e50bee 0x11e405d806307da 0x4345818113026a 0x36434586730e42) (w 0xc7c14588528177 0x294c07543ed860a 0x126c2418c2b18ba 0x13c2339c46509ca)) (q (w 0x1ae23bfc4d50b06 0xa244224853938a 0x19c41c8801094a7 0xf2c20c89328ce3) (w 0x22da499c57b0c82 0x2c8625c841707ee 0x16643ce88e3184d 0x2e2e4718cc296bf)))) (q (q (q (w 0x2e961828be5128d 0x17f449d83811095 0x12c41054baf8bfe 0x1d9c3d28a7b128e) (w 0x1b5c36d88e30d5e 0xbd42cc82c90da6 0x26542dc85bb10ea 0x262105c31f04be)) (q (w 0x23e453d40998496 0x251a5dac8d310eb 0xc7c5004b5f96be 0x2eee12482009403) (w 0x2f9637b8a0b153d 0x25323fec7fd0d6d 0x25361d080fd01f6 0x1c1a488c4551221))) (q (q (w 0x283260ec6db0e9e 0x22da506c25f060a 0x12b422f893b193a 0x13cc5af4c278c1e) (w 0x15344998605091e 0xe5c30784ad0b9a 0x29441c8339184e 0x6cc0e98c7a96bf)) (q (w 0x211457f8aa31512 0xe5c25685cd16be 0x2bf432882d496bf 0x183c2568b5f0c4a) (w 0x2a7c52e87a495fb 0x297640f825f108e 0x167c14184d10c71 0x238c3b385d9096e))))))) (q (q (q (q (q (q (w 0xc1411986e10dca 0x209428b88491076 0x297440f825f0b9a 0x12dc1928950896f) (w 0x12de40f884704be 0x128c30786510c49 0x6761be819c8dcb 0x2eea52ec6e51081)) (q (w 0xb942f885ef043e 0x179c13785ca96bf 0x211c034834284df 0x21121a1c24f103e) (w 0x238c47b8a7b13be 0x2f6a5ddc7330e62 0x29ec5294c278c9e 0x294e5dd851b0852))) (q (q (w 0xe341cb8abd108d 0x28d421a875c9777 0x1e5c556878a8ebb 0x3e40d28676946b) (w 0x81a556c5f7075e 0x193c312420784c2 0x154c2a1844a84c3 0x28743c888470e8a)) (q (w 0x316640f859914f6 0x3164426864f1451 0x1dcc1b88c45108a 0xb4c06780d9107e) (w 0x31ee42788410c1e 0x982137c26f0be1 0x213c4208c7f8c1e 0x26345dd83b89927)))) (q (q (q (w 0x278c3c583710852 0x21342cc8a7b18b2 0x210442782d31926 0x294c239883e93c7) (w 0x1f842b8838d0be6 0x14bc4238825034e 0x1e7c49288e30e9e 0x98442689df0f3a)) (q (w 0x207c63d89e3108a 0x213c420860f05a6 0x123c302844a93bf 0x277c30784f3072e) (w 0x213c169884109ba 0x1e9460e879e93c7 0x9642ec4a538c8a 0x10c43c980030ece))) (q (q (w 0xca4142897d0c6a 0x21344128a53064e 0x278c42381a704c2 0x13744ef84f509f2) (w 0xb4c40f88410c1e 0x98642788491076 0x9844278aff1081 0x277e5f2804a84c3)) (q (w 0x21124f1c98d11ee 0x12944204be594f6 0x2132130c261109e 0x19446434c1d95fa) (w 0x210c52e884e98b3 0x32c445b426184c2 0x267e308899e94bb 0xee263dc5a917e1))))) (q (q (q (q (w 0x324e33f83971642 0x13c204cc4250131 0x210a212c4c70852 0xce445b4ca589e2) (w 0x19fc4204ca78876 0x15245f24b219642 0x18743bd88e30c82 0xf543088397098e)) (q (w 0x2c844208ca709d2 0x2c8622683f7109a 0x2c8659084251085 0x2e625f2c32b181d) (w 0x167c2da856f0392 0x17cc22c863514f6 0x2db45b7847308f2 0x12bc272883f01b2))) (q (q (w 0x1094421843b116e 0x1de449288e3131a 0x20ec42686150ef6 0x2c8442383f7098e) (w 0x7242268ca48393 0x29d20e4c4c70852 0x98441c8425898e 0x117c24741c98392)) (q (w 0x212a2dac60f093e 0x12ac63083810c0a 0x10542da84e89643 0x2b22274c3f707aa) (w 0x1245934ac98a8a 0x13f419286488093 0x143c28888b6964f 0x32c607d873e994b)))) (q (q (q (w 0x330e2d88a891049 0x15ba663c0f717c1 0x11542f9848f071a 0x152412285809997) (w 0x171c2e48611072e 0x333627e81148b8f 0x32c2470c3cb11c1 0x1f32667c49116a6)) (q (w 0x2d46294cd1999a 0x194c0fd44b38966 0x334442741fb84fe 0x12741cc85b516a6) (w 0x32940758c7298a7 0x213c4d6832b0f9a 0x1254248860f09e6 0x12741cc800b0026))) (q (q (w 0x116c4124cd188be 0xcac6298c0f1086 0x183c308848d109e 0x3f43e6804d0732) (w 0x31943334c5399a2 0x2ca418182290d72 0x1a8419e833f176e 0x1e9436f86830db6)) (q (w 0x98441c89470f32 0x212441d832b135a 0x3f43e680ef007a 0x314c02c84f319a2) (w 0x175a114c45f093a 0x307432d496392c6 0x3076502861304c2 0x1b6c3a78b710589)))))) (q (q (q (q (q (w 0xc7c2c787a50f3e 0x35412e838d01de 0x98432d883908be 0x211c4128a050c26) (w 0x23545ab4b71983a 0x12043ce884506e2 0x14242938a9f14ba 0x211c5b884f30a0a)) (q (w 0x117c426865b183a 0x2976502861304c2 0xdec24084c71749 0x184c130883908be) (w 0x2a5c3e64b7189e6 0x98441c8b71194a 0x297432688430c26 0x175445b4a97940a))) (q (q (w 0x31cc5028a5d0c9a 0x1cfa5b8c45f0906 0x12ec3058383018a 0x117c242848316e2) (w 0x97450384bf0c1e 0x7241e144bb952e 0x317461580390062 0x117c54b825d0976)) (q (w 0x317425c87d08073 0xf0c200803109da 0x9ac1c081c90182 0x306326860f188a) (w 0x281c12e80bd06d5 0x30401c44bb8b6a 0x272a01cca0514ba 0xe422f8c2b18ba)))) (q (q (q (w 0x30423f8c928183 0x29d441c40398072 0x120c263861304c2 0x213a01cc45f0072) (w 0x306279803917e6 0x210c28484e7116d 0x32c2060c4b90182 0x47458a4a5d81fa)) (q (w 0x117c0608482823b 0x124c25e80cc8183 0x1f346678a5d0ce2 0x8a41c1873f199a) (w 0xe4427845f0fda 0x117c24188430182 0xb241488c628183 0x13d40018c0f058a))) (q (q (w 0x30424240cd8a3e 0x311442240c188be 0x2b1c329884d14f6 0x18543bd88e302b6) (w 0x1912114c039109e 0x168c4ab8697046a 0x20ec62288450a8a 0x1de447b898d1092)) (q (w 0x12f601c884f0c2a 0x1ebc2f6827d0685 0x16c441281fb0ca6 0x1f3425e84ff0c86) (w 0x20e431a85970452 0xc2c35888e311ee 0x1dec3bc830505f2 0x213c30a824d0f0a))))) (q (q (q (q (w 0x287c42384050072 0x72427288b708be 0x117c24180c1098e 0x22b2060c45f18e6) (w 0x16cc4ab85a70a8a 0x1844607845d108e 0x1ad4001875501e6 0x13d44e280cd0926)) (q (w 0x18d428f821109e6 0x117c23588491076 0x1dec47187850db6 0x18543c187390ef2) (w 0x13741268039109e 0x2b4a114c039109e 0xf7c114434389e6 0x23dc39c8ba71086))) (q (q (w 0x210c30a87790f06 0x117c49d8039109e 0xe45bf884e897b 0x30425e80ef019e) (w 0x17b63f68670897b 0x13e431a83e50451 0x238c263851f09e2 0x33c5bf80ef0ef6)) (q (w 0x18743c187390182 0x1312114c039109e 0x8a439bc4810e6e 0x124424985fb0bda) (w 0x3bc25e845f0fda 0xe442780cf16fe 0x213c1a180c11902 0x142445b42298072)))) (q (q (q (w 0x3bc24b45ed8a0a 0xe445b884f171a 0x12f411488430182 0xe611488430ce6) (w 0xcfa060c4530c2d 0xc7c0208c1b040a 0x8a630e87850dd2 0x2e6201cc49d0071)) (q (w 0x12ec52b433f819e 0x12f622f849f1856 0xafa124c2490b91 0x74c0ec85810752) (w 0x8f2339c60d0a92 0x3fa10ac2e5042a 0x11a44db423d88ce 0x22b623489d28eab))) (q (q (w 0xda245bc30510a9 0x1c9a4e9c56314ee 0x274c0cb872787de 0x9e013881893a7) (w 0x20d44318a7f0f85 0x29de5718af09033 0x2a5e2308c810909 0x2b1e27284e711d9)) (q (w 0xdec569c4470785 0x110e0ae844295e3 0xc0c19d82090c6d 0xc140e6833a96e3) (w 0x32ec013433b863e 0x47614c811c971b 0x317a5f9c30f1885 0x129c49d4c1d89ce)))))))) (q (q (q (q (q (q (q (w 0x310e2508c569277 0x15ea4c1c2d31305 0x11944094c538c1a 0xa2625582889027) (w 0x61a2e7c4a10b9d 0x12ac01d41879436 0x2536308894c8077 0x329a10ac21516bd)) (q (w 0x105c2744a1b888a 0x1c462c5871089d3 0x4121bbc28b06ed 0xf7464f41058ca6) (w 0xfd61fe83f496bf 0x24ca5d7c4ab175d 0xdf463d49338c1a 0x16bc0f785ca98af))) (q (q (w 0x26764ce821898bf 0x1c9a220c441084d 0x83c4f54c638022 0x1e1433a83070c6e) (w 0x932632c77b11c6 0xdf45af4c7b89aa 0x17342e7899f0672 0x183c1688c048b9f)) (q (w 0x327e32786289927 0x712652c4b10c71 0xc244804b87970e 0x329e1c285629203) (w 0x32c616f82dd0589 0x24a630885491251 0x5c425839f0b19 0x114200846106da)))) (q (q (q (w 0xe7e2a48489090a 0xacc01280210dd9 0x69c11289eb038e 0x860be85450516) (w 0x163a159c8690bd5 0x246a2c6c31f13e6 0x374087486985a2 0x102432149eb80ce)) (q (w 0x319430c44098816 0x2d6613d8b588817 0xf02188c5070621 0x108462f450783a6) (w 0xa240ed82191812 0x11342548c7108b6 0x86650a85ff1276 0x32a131c2630465))) (q (q (w 0x294a1fdc3b907f6 0x317e0d3845b8b66 0x1b5c033875106ed 0x5f411282c7038e) (w 0x3196419887a86ef 0x197414880b50e05 0x83c49386a30cc2 0x15142ab8b9d0052)) (q (w 0x1394603492791aa 0x182447f4cbb88c2 0x47c096483d907a 0x19a62318669199f) (w 0x199c3f980f316fd 0x1a3458186e91322 0x300a668c61d0f0a 0x2e6403282651952))))) (q (q (q (q (w 0x198433387f30d7e 0x8cc53181111822 0x3cc37488f70e72 0x1e0c179830101f2) (w 0x306c11487850ef2 0x3e4668831f0c3a 0x30fa088c0050452 0x5d440842298a8a)) (q (w 0x166415a82b705de 0x169440b86368603 0x3023f9c8e311aa 0x2832408c83b1092) (w 0xe6c5e248178b32 0x20e44088260941b 0x1fdc30d4811902e 0xbd41488c7c8fef))) (q (q (w 0x300e6278840978b 0x184c13084b71071 0xcea25bcc03109a 0x34c35c433b89c2) (w 0x29743da87cc9823 0x10342f684670926 0xe64422838506fa 0x1d41e083c31776)) (q (w 0x1d3c13187af089e 0x163c3d2879f0dd2 0x213457e8825096e 0x210430784a31806) (w 0x98e30982611072 0xe14206c0730785 0x9842bb8838896f 0x98613188430c26)))) (q (q (q (w 0x98e19284fd09ed 0xee3b8803b188d 0x181443b803313a1 0xf242d381d08bdb) (w 0x2a9431b41d18eae 0x194c0ad86c28f5f 0x1ed651d88388d87 0x1ed2078c0f10e09)) (q (w 0x19f428d47b5866a 0x1144043467d89b2 0x1aec0e8408784fe 0x1c1413b80cc83a3) (w 0x21245e184f51076 0x1c3c5de8261109e 0x2f0c27c84f51076 0x213c41f84d51092))) (q (q (w 0x1dfc42740cd84c2 0x1b6c06688e304c2 0x1e0c39c89250f0a 0x238c31c86350422) (w 0x98442786190ef6 0x210c2e6883f09aa 0xca42c98852819b 0x135431a85a10c86)) (q (w 0x21246618c0f0b22 0x2114420883f1076 0x23dc3bd88e31022 0x334426861d0ef2) (w 0x984427881f1086 0x940168b2a819b 0x204601c88408e0b 0x2fa442740cd819a)))))) (q (q (q (q (q (w 0x1dfc001485384c2 0x18d4108883b1092 0x135430c877b11c6 0x13d4130884f18f6) (w 0x17aa3bfc85309f2 0x210c41c827d144a 0x330c42240cd819a 0x17a2429c5cd14f6)) (q (w 0x33419a865914ca 0x18d42cb8853109a 0x303c47187390b62 0x18643bf877b0f06) (w 0x204441f84d51082 0x3364218261109e 0x1ed2110c22115c1 0x18643c286e9063e))) (q (q (w 0x17a6130884f1072 0x69c0fa86630591 0x1dfe3c286db063e 0x6ea3dacca318a1) (w 0x31044204843809e 0x21de06685e90ca6 0x234c3e6850b1081 0x1de447b887709e6)) (q (w 0x98442780cd0c2e 0x16c40b4863490ef 0xcac3bd8c0f11c6 0x12840bf87cd0c32) (w 0x3342f486531082 0x7242638261109e 0x1384429416990ee 0x213430b877b11c6)))) (q (q (q (w 0x20fc130884f02d2 0x25320e4c8410072 0x1fb42508a1b0eb6 0xcac3e68841019a) (w 0x23dc32184f3181e 0x213c0e486170ef2 0x204441f41c984c2 0x1ae40698b7e8bd3)) (q (w 0x15d42d082c1035e 0x28bc141841115d2 0x263447b86430bd2 0xc9c1958329124a) (w 0x303c2c9877b0ef2 0x72442388250c2e 0x33428b883b1092 0x9844278169109a))) (q (q (w 0x2aa22f4ca030393 0x2ad4152867114ba 0x21042508445074a 0x165c322832b0f9a) (w 0x1d9c55e85d7108a 0x1e0440f898d11ee 0x1fb430e81c10ef2 0x7241c6884d019a)) (q (w 0x5a42f48825108e 0xa962148261109e 0x305c23980e30b0d 0x1cfc26385930162) (w 0x128425b8267118e 0x24940e0881f054a 0x6bc55e88450ef6 0x1f340ad85f30aea))))) (q (q (q (q (w 0x163c41c80cd0656 0x19144208039107e 0xe3447b898d0ade 0x1de442388250392) (w 0x5a442685e90c3a 0x19c201cc261109e 0x2b5c43040cd87ba 0xd5c13c835a81c7)) (q (w 0x10545b141698c9e 0x2e1a130c3f90393 0x6860d086db0d62 0x28c213cc4e11665) (w 0x69c52942a587d2 0x202400b4357863e 0x15245f643e99026 0x12de622802e882b))) (q (q (w 0x18441cb84a10f69 0x1a5c3d4870e8baf 0x17a632386450826 0x1cfe58d8c2b0e49) (w 0x120c244846115a1 0x226451c875e8f6b 0x2be40b4832d0626 0x12b425282cf0c9e)) (q (w 0x3b20b4c2cf17b2 0x3c4968bd90956 0x5a616781690032 0xb3c3afcaff1145) (w 0x24020b4c03902d2 0x1b9445147cd92ee 0x202616981188fdb 0x2622408c0691325)))) (q (q (q (w 0x22ba409c4d5177a 0x31340b487ed1242 0x90460547ed82d2 0x8541db89a71306) (w 0x18b41ad835d05ca 0x193c169827d171a 0x59e06f8166842b 0x24945268c9508f1)) (q (w 0x1d5c16386d311b6 0x2a0435b86bb04ee 0x289c2a4889d034e 0xbdc0ba89dd02f6) (w 0x30944af8acb02ee 0x20a444f84d501be 0x2cb20bbc28b042a 0x30a43dc827f08a2))) (q (q (w 0x1b3433a868b0f2e 0x193c26a882902ee 0x5de06f8005042a 0x22220bdc1a706ed) (w 0xdc428417782ee 0x12ac1c08c6113a2 0x93c4fd80208483 0x69c0d180e113e2)) (q (w 0x226c414889d0516 0x28a42fe85ff0482 0x193c14e8177182a 0x5de0b487ed042a) (w 0x82460c86f11021 0x38401081c70b12 0x5f419981a3044a 0x3152010c1a70516))))))) (q (q (q (w 0x1fb40bb860f0c9e 0x5de13b8a0a81c3 0x21ea0d1c4f90a39 0x11344198be300a2) (w 0x4e401088be8413 0xa244ce842111da 0x12e460a82090772 0x187c256844d0a82)) (q (w 0x1004638826e8273 0x193c22685410796 0x17c5d54209895a 0xf0406f80f71362) (w 0x2f7c20d88890fae 0xcd41048b630272 0x11342a084b9042a 0x313c30f84ad0c9e))) (q (w 0x82663f88988273 0x82410ac4a51131 0x5a43f680e10272 0x240449189b081c3) (w 0x17dc53741398516 0xa2c3e6868482d3 0x44b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,32039854985043497655459884),(2,67),(3,124836496353389807105884210),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,4132534598802191327273),(19,1966243),(21,609139345632452554493869236386),(23,125356473065513),(26,9187519001181854236820),(28,1474612),(29,75264081870705454264778920),(31,841883855432555732500256227348),(32,36573917050359472655269910),(33,71951726629541948572311092656905461764),(34,972894630655205523),(35,20669964324),(36,13209264929291949719559),(37,13209336990734614282318),(44,9076798002144061571207),(53,19948751844240868136501252),(66,571691990604895075436296667886447153545233),(67,8892199926227688104071),(68,6509871135),(69,195720251220036),(71,77378373727310567179542673),(75,549707643026093256057979797638),(76,131402243891334),(79,7969952807730374049939),(82,136904298733737),(87,62870636590030026458628232),(92,16040009790),(93,15827756825788771958825),(96,544997684433166402),(97,828755243457372197),(99,1121527164602957921),(100,1040450275608395912),(101,8412688191693260423366),(102,981902930092851399),(104,262470492295739762522475110406),(105,1824004582758588422),(106,9187491980683735875782),(112,136902150979696),(113,42705668583689965552067585973433802888),(114,7248453685),(120,5679337159514763458467752835358751),(122,59377990484028),(128,14362591383),(130,596755108134178589692453453983),(136,66527567814721),(138,8120942623),(139,262466865186185465618499887131),(140,140754200223928),(142,968376734893375635),(144,75566055071195379099197599),(146,14966267935),(147,991297),(148,1819512527936544812),(149,86441664509200697687007254),(150,8265123248502197600404),(151,3579051193653119844364),(153,66527634972710),(156,434207),(158,8892344074404938391697),(160,3468267136524163956758),(162,9076770979996205637767),(164,66528037625918),(172,17181909207),(177,1031445275242807444),(178,9445818463007295275182),(179,53332018692149),(180,414377898384998420),(181,16108069005),(187,32040113316021723254153220),(188,13909308957866978517030),(189,3800484171886945968150),(191,77379554463065167451660447),(194,10773132750418941878276),(195,62129319714869),(196,732948758531360015135107252228),(198,1085493419445690537),(204,810742502202318980),(205,1026915284316102788),(206,132506520928461),(208,1950086129596571684),(209,1585320401323032655),(212,208914457813083),(220,8121057372),(221,126455515504774),(224,544996034964144169),(228,981902380538364103),(229,1333091880732368901),(230,21542699068),(231,170435509993494),(232,517247809061950484974035898784748176523308),(243,1080989819818614980),(244,125359158239381),(246,1769972931565568044),(249,12819210398),(250,1697913689065660457),(253,8892402629996791210129),(255,193520556679185),(256,102266259734690),(259,1333127614860410897),(260,9187564039377352400992),(261,279806489139255306001947344918),(266,136904231821408),(268,5192913425520474418941801348407465),(272,15905955972),(274,2302005),(275,1612459097813557295),(276,544994935452770372),(279,170427658133519),(281,21475369008),(282,1612345298024652847),(284,128452426897000134244352014),(285,633898146602478980841933709448),(286,968389928965824646),(288,75264081897727052968525992),(291,68010157747890537482051728),(292,131957436039359),(294,8120926268),(296,175926222905385),(298,792315781208162599688567537729),(299,1612345298226110505),(302,1121518367436087446),(304,1067472972817244359),(305,53332488495135),(307,123709487833223),(308,8449478080004202184840),(309,125908847091925),(310,869296994543485073),(312,72845455265533977341075592),(313,124809670992077),(314,1031443076219043987),(315,218257487486980),(316,5704761375),(320,53332018733109),(321,262472306053458110236139733022),(322,34156176199688194714189870),(324,1121522215592526022),(326,169328750534692),(333,102266662445202),(336,8523409190181565251718),(337,4169256928723025174548),(338,25501999173),(343,102266997989525),(345,14094397969580625887294),(351,127008962543780),(365,1085493418707820751),(371,25503178941),(372,67102467322050530428240014),(373,3547201),(374,20804157471),(376,1112492474403037348),(381,1085486271881683079),(384,455616644918064988247804387420),(390,1013424828009685150),(392,77379554476576516424859807),(395,14831591484),(397,127008761372838),(400,454917444139098189),(406,869299742987010207),(407,1612349146651205702),(408,1842008532686258180),(411,1616854395546017857),(412,127008694296791),(413,5704785968),(415,10000211976),(417,14966268001),(419,66523003871254),(421,2150158270771006118243477641109550),(422,66524815990806),(423,62129185398825),(427,60480052273193),(431,80273342496835),(432,32040223973969267557703684),(433,279807395833728110513388732462),(434,32039670540121858879045636),(435,1085493419378909320),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(444,1459221259950268420),(447,972890232742617221),(452,1031444175731146949),(453,1026937276964839556),(455,179225630400518),(463,334877232115382236452077416065158914146436),(464,69823657410009289765077124),(465,1035945575865442438),(469,6174548028),(471,18790817799),(472,972886384317177865),(474,636376444274583190549269225641),(483,131957436063918),(484,15053020595190753755202),(486,923326993851793540),(488,616566079173800146065191190732),(489,932334193106534532),(491,8707894651362471149736),(492,986377388634980484),(493,115154353777909426801123369),(494,119860593524899),(497,3911128621277153566766),(500,74357239914028594649202823),(502,532533),(503,80273342496881),(505,126034501605920164077404172),(506,8892366584155462828206),(509,8412710711890688999622),(513,136904701567160),(516,25636249679),(517,8120606765),(518,972891881876037765),(520,25636233287),(522,1085494519158710445),(530,1810497),(535,95668787273879),(539,1261030437128667143),(540,1080983771162443888),(543,7637744768021773295752),(544,72846562295392469364818062),(545,77379554463065167384551569),(548,508963389520224297),(549,1121523315976626344),(553,1697919189040013378),(557,62129319690278),(558,1801489334609272850),(566,15385025961370243866674),(567,15200626079025605287977),(568,81923415244853),(570,102762421355449467036540948),(579,66498779337645340180627590),(584,999917878962077846),(587,123709488226454),(601,262472003416143311759844327445),(603,7933059317931472330793),(605,75263823593770421912248452),(606,9187478468785342161058),(607,15436906723),(608,66528037625887),(609,986407079945396372),(612,1585320401255964703),(614,23623114843),(617,7969723103255637049476),(621,193521630584909),(628,9187487476534352683215),(629,15034196180),(632,66526963794000),(635,53332622934078),(637,1585320400517718047),(643,7969930297429087035559),(657,871594420434242559094823854100),(660,495449291633590334),(663,1121523316177952936),(670,10773132750418941878293),(675,1121523315238346888),(677,208919893737564),(679,277331515939669825596911108140),(683,1603338098971279396),(685,8121057377),(699,794689),(700,3449113),(702,9076870067985174610088),(703,130857387475110),(705,208912914194509),(706,9187559539626686922950),(707,3689691126247949647876),(710,7382507580),(711,25636487233),(712,25636487227),(713,207265526038605),(714,11363685292895314935828),(723,13429734148748914294828),(726,131957301805228),(727,130307430383788),(730,1121518367436087494),(731,1612350795918622767),(736,1715930838434857028),(739,1080995317578129614),(740,131957436039342),(741,131407076245678),(743,1085494519159070935),(746,15034196175),(747,1071983720008499415),(750,991285),(756,63472847843850045757980224514203009068),(758,69218862436280206116585609),(764,8120705086),(784,1333088032240345093),(785,227056735281246),(787,56494340003890612084253989675800248324),(788,1153058410314866869),(792,127008962683044),(797,25503309921),(799,1711427238203236405),(800,9076879075184429613254),(814,1751936540138848260),(815,186923486978116),(816,1751958533056086060),(817,999917878961037335),(818,1396172513494769695),(819,1823994134176776196),(820,554662427453237767484306784403),(821,132506520756388),(822,229255758520412),(823,292768063391170577),(824,981902929958592674),(825,9187519006127777194121),(826,3547445),(827,154484739457046),(828,1008926177124515936),(829,3350797),(830,1711561378957606989),(831,127008492937429),(832,3547409),(835,170428664692767),(836,3579091739247865643028),(837,3514649),(838,3547417),(841,3350811),(842,60480052568111),(843,262470492037476332793191841836),(844,3547421),(845,25636356155),(846,1040450275138142343),(847,3514655),(848,3547423),(850,3252517),(851,262470492037476332790507159556),(853,14943123743887035875332),(854,508963389520265281),(855,3481897),(856,3547433),(857,14499618272979467206722),(858,14794766178158820032578),(859,1783483730447679532),(860,1819512527466643500),(861,1842030525603495980),(862,14942340130748496445506),(865,8892344074404737065119),(867,35738154868756),(868,93699942347398218380722214),(871,14056905428455328612372),(872,8449626689444713824341),(874,3137847),(877,3547447),(878,96723511387633340935315516),(882,136904298913985),(884,3547457),(885,846777897163571333),(886,30528992813381748808515604),(887,9187491976835109216406),(888,170428396429350),(889,35738289086486),(891,3252551),(893,3318087),(894,11363649245956354228265),(896,15385007946422381330458),(897,229254751731762),(898,544973491284549637),(899,13209264933140576059430),(900,3318111),(901,80273342496875),(902,756685010740740136),(903,2271899778577775274351287710793772),(904,33854018585804027250196524),(905,6014043934881831510022),(906,1026900988382969956),(907,954843394345042004),(909,2793793),(910,101716705206406),(911,129757876101333),(912,3514709),(913,74357129229057803179778183),(914,864771401797632064),(915,131951194325124),(918,117657543164036),(919,1035908187637710950),(922,8302025743299115630788),(923,340319257460493890709275695937201821098118),(924,3514721),(925,1008886589873487968),(927,544758907139085347818329653312),(929,972895723387936791),(930,3449189),(931,229254953082957),(932,1261030437128667153),(933,25637544030),(935,3449191),(936,3481959),(937,127008961830981),(938,9076816019291618295955),(940,2271904730338006202848682145497134),(941,118761216065669),(942,4169401061502011752465),(943,136905305292912),(945,508967238280904784),(946,508963389520085030),(947,3481969),(948,4169455102501000355844),(949,2150170653798360943369593620054020),(950,9187519004479382159494),(951,227055728476210),(952,1121517267790217412),(953,1121514519011033236),(954,66524816048176),(955,55531914534989),(958,8120868924),(959,113949449825943250681733161),(963,1117012568181407864),(964,8120967248),(966,179226771251206),(967,66524480446484),(972,27716730945),(973,828761848245551251),(976,6287809440369762416709180925820934),(980,210014304714799),(981,8449437547607555735699),(983,1711434383216836653),(984,29319919527918515213860884),(985,131957301805245),(986,66498890031624430348828736),(987,292760366608539670),(990,116561118240852),(991,129757741752484),(992,14610298739071461736514),(995,10000343161),(996,13209309965288424874031),(1000,9076798003793396162710),(1001,711649014467035166),(1008,1612349146650951721),(1011,9150242661430939549736),(1013,9076770979995400183955),(1015,13134545706772720951337),(1017,229254953189421),(1018,66524816064572),(1019,66528037609564),(1020,8120705055),(1021,544982288719904821),(1022,7261375016956275485896099393552428),(1023,14648110946697913712644),(1025,9445818456959444811989),(1027,7859209291242790887558),(1028,1153058408234492073),(1029,1121522216397611177),(1031,229253879316557),(1033,841831266974957573392197386246),(1034,8120868872),(1035,62129185497129),(1036,96722920871109211657732156),(1037,208913383825453),(1054,7969952807730374058117),(1057,126455515504777),(1061,1080989819818574020),(1076,1121523315305259177),(1078,16846135482),(1080,999917878961578119),(1082,210564060848220),(1084,508962287592636457),(1085,1085491219751534728),(1086,10940039323),(1087,508963389050437670),(1089,53332018856004),(1091,1116972980930379896),(1097,77378373745326614956466321),(1104,123709689569415),(1110,9076816018189959184531),(1115,116561118134333),(1119,1035947774888738918),(1123,8302025743298779676831),(1125,1153054009718079599),(1127,175926223011871),(1128,2892057),(1129,25636356127),(1130,3416421),(1131,34156213174253781957345348),(1132,169330495422517),(1133,3383607),(1134,8523409190731656716435),(1135,8120967221),(1136,123160269267102),(1137,3416445),(1138,59380138213456),(1139,153940821983252),(1140,59380138229845),(1141,193520556818517),(1142,981897982156013608),(1143,131401304367238),(1144,210014305050686),(1145,186923486978130),(1146,170428463489046),(1147,3383679),(1148,3137917),(1149,6936791021115222950025),(1150,972894631594459269),(1151,972894631594729605),(1152,20669964338),(1153,126456656355462),(1154,8855468603954563694788),(1155,999917878962077875),(1156,8121057340),(1157,2891897),(1158,9150310206077084893214),(1159,175926223028277),(1160,9076770979992178516051),(1161,2251609940427045975506724713938974),(1162,170428664815638),(1163,60479649857628),(1164,8744783630414852522182),(1165,136904701575352),(1166,25300811838),(1167,21542715454),(1168,20737433653),(1169,2548021),(1170,3416405),(1171,567608602384407780810456659000732302876678),(1172,127008962699430),(1173,4169401060404111065105),(1175,1040450275608510614),(1176,28723347516),(1177,616566683636718961678410744006),(1178,3449173),(1179,1603343596529418276),(1180,414377899525849108),(1181,123709354033357),(1182,2531449),(1183,9076838540038265700486),(1184,1040457421158785193),(1185,12544204851622588293140),(1186,999917878961684615),(1187,25636356161),(1188,1153058408301502633),(1189,414377899525832712),(1190,69823657410009289765150852),(1191,1085491219751551112),(1192,508963387104280624),(1193,2629943),(1194,8818579613909079687364),(1195,33551491928950896100589612),(1196,66524010545172),(1197,8120705072),(1198,1787965337157812228),(1199,169330495365156),(1200,1724940787072729168),(1201,1616854396015837264),(1202,1153058408905760952),(1203,959370087072440467),(1204,136905708183736),(1205,968383332164452484),(1206,210021687107687),(1207,53332018757640),(1208,8120606728),(1209,1860047126156329001),(1210,118761014739080),(1211,3416373),(1212,981901280825409620),(1213,9076770979996205572231),(1214,508966138433732688),(1215,508963389520445520),(1216,1153058410314768553),(1218,3449209),(1219,25635987503),(1220,6896281739058667973788143892611076),(1221,131957436039345),(1222,3383655),(1223,210013633912911),(1224,1819630178432196649),(1226,508967237810896944),(1227,51509735027119074660946957828498800644),(1228,131407076188334),(1229,8892402623948336406704),(1230,9445818464106672947397),(1231,1085494519158989007),(1232,1860047126156558406),(1233,95668787273862),(1234,1279075624513863692),(1235,8892199939422498898056),(1236,131956831281231),(1237,794677),(1238,8120942654),(1239,972894630789054597),(1240,20804182047),(1241,25502162997),(1242,53330676514847),(1243,9076816019291618558130),(1244,69218973125743050730143876),(1245,1108012517093875847),(1246,9076816020390525943983),(1247,170428664791078),(1248,186923084324932),(1249,963887429252333668),(1250,14942340134597927993410),(1251,50581897461820),(1252,169881795002428),(1253,127008023158934),(1254,1396172512890789910),(1255,554661822473859659052858130574),(1256,125909249728676),(1257,594280438199043157025853948038),(1258,262463237744553761983627837444),(1259,13134536697925339521029),(1260,175926222913567),(1261,66528037314601),(1262,1026938374059368485),(1263,520010941900190011218965077561158903889986),(1264,8855504620654807031944),(1265,68623687467060343554891078956504154178),(1266,27985150012),(1267,53332622934076),(1268,53332488618044),(1269,1261054627659563013),(1270,123709689569413),(1271,72846488530926476014780590),(1272,170428463489062),(1273,210560839303228),(1274,23690199102),(1275,1531278304836354068),(1276,1085498366040055973),(1278,7248453714),(1279,9076784491345179041942),(1280,4169428086951623794726),(1282,140754200223957),(1283,1121518367436087431),(1284,66523205107729),(1285,14610298741271156064322),(1286,1040450275138216071),(1287,59377990410288),(1288,9076838540037124849815),(1289,9076816018191838306482),(1290,1153058410315129045),(1291,23623114846),(1292,3121433),(1294,508963389520461865),(1295,8523409190731657134287),(1296,140754200355000),(1297,22885007452),(1299,8449626689440888561684),(1300,140754200477909),(1301,13909259409475521249300),(1302,18791604246),(1305,9076883578784056729766),(1306,1715931938080210966),(1307,1612350795918647337),(1308,117658348167263),(1310,1531305793096949828),(1311,210560637779990),(1312,1121528813467664568),(1313,13577312605488510509093),(1314,25503309916),(1315,1711493767650377820),(1316,1878126953862234181),(1317,486439342995816468),(1318,27649736796),(1319,972894631594008597),(1320,8855468603953288552612),(1321,60480052248614),(1322,186923151433810),(1323,1121517267924459668),(1324,68915560935102388437680260),(1325,1387155418031472676),(1327,14362869857),(1328,436899746758688776),(1329,210013231210558),(1331,20804059167),(1332,1531277205324840980),(1333,3689713644246086500356),(1334,1697913691146059812),(1336,15238406781248626540566),(1337,31133566403653505653219348),(1338,753729),(1339,1080969473349263401),(1340,208914793406524),(1341,208914793406556),(1342,9076811516241478590614),(1343,1441187618913329169),(1344,6912647215),(1345,12886450351),(1346,292768063861080086),(1347,20871036948),(1348,130857387729111),(1349,1031448573240713380),(1350,477901681466873220910678278303),(1351,972891881876004997),(1352,972895731307806868),(1353,696373),(1354,123314603042287727034376258),(1355,8080646798915438805127),(1356,136903627808952),(1357,8486475169086804394118),(1358,1108018014988288207),(1359,210014305050718),(1360,22817710162),(1361,1121523316177813670),(1363,3121509),(1364,9076811514592278274198),(1365,9076811514592278274246),(1366,5570371591),(1367,68010158000121807321170079),(1368,131957435981998),(1369,544997684231348246),(1371,34156213174254881468891184),(1372,135805055565988),(1373,124809201172684),(1375,1657386792527913008),(1376,9445746394417000456352),(1377,126455716831366),(1378,262471398990104467996261335084),(1379,8302030245798761267240),(1380,544997684231839812),(1381,11363649242107862130708),(1382,1585329197751697425),(1383,1080990368634101844),(1385,1085486271211012232),(1386,13577312605488510918735),(1388,1022420481855627428),(1389,114362363207689),(1390,1022418282630906004),(1391,1153054011731746992),(1393,1080943079768596521),(1394,8302021240249378193558),(1395,1612345298226036774),(1396,207265526022223),(1397,14228299911),(1398,1121527164602982598),(1399,136904298733752),(1400,1085486271747956872),(1401,9482711951703530832008),(1402,66524815949855),(1403,9150553421901131186296),(1405,136905372737720),(1407,16711868600),(1408,27985092668),(1409,18790817797),(1410,1612349146651205673),(1411,14362591255),(1412,1585329197751640141),(1413,1121522215592165524),(1414,1441214007528095785),(1415,60479649857621),(1416,170978420686879),(1417,229254684647484),(1418,7932901679850289528979),(1419,959366236768223379),(1420,1153054009718079597),(1421,990910679572979859),(1422,633889380303826250389373829136),(1423,1040450275608494216),(1424,9187559538526302863508),(1425,13209454080476299665487),(1426,53332421550142),(1427,1720435537305149471),(1428,20804255763),(1431,193520556802139),(1432,193520556793941),(1434,1026918033095172228),(1435,18790735880),(1436,1612350795918647334),(1437,2150190453584585906418744278794244),(1438,1612345298024710185),(1439,118211795656837),(1440,8117540287063663362181),(1441,66526963736656),(1442,9150589481488032718968),(1443,23689609236),(1444,981897982156210240),(1445,202317723689040),(1446,1080956829100482672),(1447,1108007568553975958),(1448,170428463464479),(1449,999917878961758343),(1450,210014305050655),(1451,1603343596663906372),(1452,869295894495002769),(1453,193520556744784),(1454,9445818463005818880111),(1455,8302016736099391078512),(1456,14094443012725268029534),(1458,6510329921),(1459,1085486271345246344),(1460,175926222913583),(1461,7969961827575153287318),(1462,25502122043),(1463,208914793332781),(1464,1711543784623816749),(1465,7969952820926124441736),(1466,132506654990502),(1467,277330608654923736974124138512),(1468,1040453574210543826),(1469,8301791526421677801502),(1470,1612345298024800335),(1471,8120352788),(1472,125909249466501),(1473,1112492474403037317),(1474,53330676457503),(1476,25502244956),(1477,229263006376037),(1479,508963389520199728),(1480,153937332477957),(1481,274853822066433181593125617695),(1482,945817322658087977592191025183),(1483,127008962322565),(1484,8120336392),(1485,8120352776),(1486,1603340847884836932),(1487,1603336998922854436),(1488,10920756240954983374856),(1489,14966267966),(1490,6308986945),(1491,210030344020047),(1492,208913987674157),(1493,170975534678024),(1494,108312969494662),(1495,9187591069772082323669),(1496,51681409089596),(1497,6308765756),(1498,508962289539055647),(1499,21475369019),(1500,945817323322278858333910212652),(1502,1531279404817883141),(1503,9076770979996205965471),(1504,3800484180132679155720),(1505,66526963810396),(1506,35738289135638),(1507,8412688191692588777604),(1508,770113),(1509,208914457567285),(1510,864771401797632097),(1511,8449626720235536687237),(1512,1085486270740832391),(1513,9076838540037124849798),(1514,53332622876737),(1515,959375034069352613),(1516,1121528812863496376),(1517,140754200207544),(1518,1153045214095073440),(1519,9445746394416597434527),(1520,8120868886),(1521,1035950524204638342),(1522,8121073695),(1523,972895727683428447),(1525,66498890031626628566761604),(1527,129757876101284),(1528,129757876101316),(1529,869294245831614633),(1530,9076770979996407218326),(1531,7859128219301800099880),(1532,23623114832),(1533,1121527164602982497),(1534,1040450275608494276),(1535,1121523315238371524),(1536,508966138433749072),(1538,136905708200120),(1539,1031448024491663570),(1540,1153054011597529264),(1542,1603340847884836900),(1543,8121073726),(1544,262468980437398880948345544710),(1545,1531276106215890964),(1546,140754200355029),(1549,8120705084),(1550,1153045214564884685),(1551,756683909819277361),(1552,1076480171736342663),(1553,68623687469534409469825025436112961540),(1554,169328817643540),(1555,1121528812662169784),(1556,153934379515921),(1557,990910679573217413),(1558,53332018757654),(1559,5704785980),(1560,696385),(1561,7268863942938726662278),(1562,990912329042010308),(1563,1603389776487833701),(1564,2924853),(1565,77380144655278989490167977),(1566,1585389670891225168),(1568,9445818456959444811991),(1569,1153045214430683343),(1570,125908511531156),(1572,436895897663053884),(1573,66526963736644),(1574,2523189),(1575,136905372737751),(1576,130857387704535),(1577,1121527164602958022),(1579,132506655170765),(1580,136905708282049),(1581,9076770979996205965462),(1582,98966181159044),(1583,62129319690281),(1584,1031443076219551892),(1585,8855419053362740609158),(1586,633898146196754207207503167624),(1587,8892199937773231456420),(1588,103366442377268),(1589,65894242622850079749456006),(1590,15369674915),(1591,170428463489055),(1592,140754200355032),(1593,972894631594926228),(1594,32038969482772916761436166),(1595,118761216049287),(1596,28991782972),(1600,12080816263),(1601,132505782591621),(1602,1031448024491663524),(1603,140754200477921),(1604,7969930296329575407781),(1605,277330607474187983474303238160),(1606,210563725008949),(1607,8121073758),(1608,1040450274332835975),(1609,136903627546793),(1611,1085493967792218277),(1612,963862688898687061),(1613,137455463973027),(1614,1108009217821393103),(1615,1121531563320287413),(1616,71939609662750368669941926),(1618,208913585365052),(1619,125909249327237),(1620,1720437186572705854),(1621,12544200348018799616005),(1622,194069977014277),(1623,841883855432596268745663037460),(1624,170428396429334),(1625,1026938374932725857),(1626,135255433986211),(1627,1892515),(1628,1121528813870391512),(1629,125909182669013),(1630,1472735356159115308),(1631,2150170653798176453410861072367660),(1632,1531274456545263635),(1634,227056735281183),(1635,8120868895),(1636,34156176199688194714230842),(1637,886439425257565840973453123667),(1638,8120967199),(1639,554662427453368371873836073107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687981 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc3dc81570fad 0x37c112810d1852 0x189425288291112 0x2222112c64f1452) (w 0x904307826f9526 0xa7411285fd0bfe 0x26cc44c422581c2 0x1e5c4d887d702b6)) (q (w 0x296c362867511b6 0x8944ee88890516 0x906327815901c2 0x822172c9570e21) (w 0x26c43ee89b302b6 0x1b1433a88db0f2e 0xa2c19a80210dfa 0x281460a84ab1136))) (q (q (w 0x281441483090c9e 0x193c07082250482 0x1e5c33a8c248043 0xc2444c89b30413) (w 0x2024052822581ae 0xedc11d42418c9e 0x59613e85f102ca 0x1a12010c2410041)) (q (w 0x1a4614894b1492 0x1f5c04787b901b2 0x69c01784d50112 0xb3c510889d1002) (w 0x193c31485fd1112 0x1a442c8811a8477 0x17bc35a81310b62 0x116421484330d32)))) (q (q (q (w 0x13e44f488f70f2e 0x293431a8a4b09ea 0x36426b88e905de 0x23c19687b91876) (w 0x21ac44f8801026e 0x23a2120c27d1112 0x2fcc2cb82411472 0x180411d882902ca)) (q (w 0x2bec31488891132 0x288408c8bdb17b2 0x193c0108039059e 0x46649080468043) (w 0x183c57f83510c49 0xa2c0bd4165894a 0x840b288a282f7 0x89c11c40e181c2))) (q (q (w 0xca411785bf035a 0x6b44c3823882cb 0x89e194822f0b7e 0x8be4d886d511a5) (w 0x233211cc4a11145 0x2cea11dc0e10bba 0xa2c47a82c7045a 0x191c5b68b92845b)) (q (w 0xcac47188f70c8a 0x16942d1877b0ef2 0x3ec11486170fc6 0x10e450f84971182) (w 0x131c27283711172 0x2c6c02282751276 0x906233888101ce 0x225413cc32b04f1))))) (q (q (q (q (w 0x1d5c2d343338482 0x89c4cb86bb177a 0x11e423982a50bee 0x1b6c49288e311ee) (w 0x1de43c0821105f2 0x6e43be87850ef6 0x230406c84e10c32 0x225419987e311ba)) (q (w 0x220446280b10482 0x230411389968483 0x17dc22a84590542 0x1b6c49288f708e6) (w 0x1de43c0821105f2 0x6e43be87850ef6 0x7c44088c50c32 0x225427080d90e4e))) (q (q (w 0x228c1208727167e 0x384466823b0072 0x6b40d38926844f 0xdc430b83470ef6) (w 0x33c6228a911172 0x230407b8881118a 0x1ddc03e83f28483 0x199c27182a50b46)) (q (w 0x22e43f986b912ae 0x20d402f84ff04d2 0x19140d6856b0522 0xb14332810911a6) (w 0x238c47b8a671652 0x1dec3bc86db0d1a 0x220446280270f0a 0x90430b832b01ee)))) (q (q (q (w 0x1f601e80391182 0x1f449d861107d1 0x1f8c13c889508be 0x8ec11388a304ce) (w 0xee203ec0e1119a 0x8e403e4227872a 0x8e61a18b5280fb 0x90601c8b3f0e4e)) (q (w 0x90407380fb0cd1 0x32ba120c039115e 0x24944c687391646 0x1dec3bc87830d1a) (w 0x23042a2861b0f0a 0x1eac07d88b9125e 0x135c06c88c508ce 0x1c9c1cc8bc684f3))) (q (q (w 0x9c13482bb031e 0xcce177877c8543 0x225413c8b4d0542 0x29a4488851c84f3) (w 0x249439c8989085a 0x3bc07980f900d6 0x2dfc5cc877b0f06 0x3b400f8b830c36)) (q (w 0x25a150c0cf09ae 0x2fc2028b7d187a 0x230404d82a1195e 0x9a4497806b1172) (w 0x17c22a85f3004a 0x29a432f80f301f2 0x24944c6810d0226 0x1e143bd87790d1a)))))) (q (q (q (q (q (w 0x33c44088c5004e 0x20d413c84d715d6 0x225445780390666 0x8ec03e88a30482) (w 0x43407780e1119a 0x1a3441a8279019e 0x18643c187390f0a 0x8ec01c88a30482)) (q (w 0x384466807d115e 0x149422c8a6a812f 0x29a432f83af1606 0x1e1434684d701b2) (w 0x1e0c39c877b124a 0x26e017854d0c32 0x228c1208895012e 0x384466823b0072))) (q (q (w 0x20d204bc07d115e 0x233404b82cd0136 0x22bc11d803901c2 0xec4278409b80fa) (w 0x131c39383991732 0xe0413580cf01ce 0x26c44a8b3f096e 0x25c1668835005e)) (q (w 0x22bc451823b0072 0x25e07088cd00fa 0x19422b83e10ed5 0x23ac29280f301f2) (w 0x4340898a690cbe 0x1e0c34689250e72 0x36430c87850ef6 0x1f0c120889509ae)))) (q (q (q (w 0x2204462809702ae 0x1f445788a30476 0x1daa04bc0e1119a 0x115c01283e101f2) (w 0x434292811308b2 0x364534865f11d6 0x24943c2868d09ae 0x18643c187390ef6)) (q (w 0x25c24e88950137 0x3844668881118a 0x25e451807d115e 0x22bc04b8ccd0fc5) (w 0x1f607088cd00fa 0x25e0a784230295 0x11ca120c93d008d 0x10042d74279958a))) (q (q (w 0xcce1cb875a8543 0xd0e1c88509084d 0x165c1adc3091211 0x9060ba824086bb) (w 0x15021bbcc991111 0x28aa1d8c53f0972 0x1fcc34b43b781be 0x108e01883d287e7)) (q (w 0x2fc221cc64f0b91 0xe045c082b1073e 0x246c2a4860d0c62 0x15241da8940873f) (w 0x12de456801a876b 0x32228ec5ad07ad 0x2a4c42a40c9894a 0x12443028a108ad7))))) (q (q (q (q (w 0xe761ce8509143e 0x1aea2d3c6cf14f5 0x307c119461f8606 0x19a601780388c53) (w 0x3192348c605125d 0x165c36e46cf889a 0x19d437087971796 0x15fa36ec2ff12ee)) (q (w 0x1bc0da83c10bbe 0x1d5e14088568dfb 0x243a3b5c2810cd1 0x177c1e34777923e) (w 0x91402783c78782 0x1eae2a48aa30eda 0x1f0e1bd83f70771 0xae210fc21f0b5d))) (q (q (w 0xb523e6c29701ce 0x31c23f6c48901d2 0xb4c48d48098c9e 0x2b2c61c89369023) (w 0x127c240481f82fa 0xc545e2482588be 0x20ce61083c0862b 0x20ee1df88398afe)) (q (w 0x2452151c31f0545 0x13cc07786490daa 0x16c418f848f092a 0x18341cb84a50afe) (w 0x20fe5538a7a8dab 0x18342be8ab10f55 0xcea2becc710a92 0xcac27b484184be)))) (q (q (q (w 0x12ac1cf484589fa 0xafe54582be873f 0x31c234ec9bb0d39 0x3bc0e748478cb6) (w 0x112a0e7c4950afe 0x802348c4a50d22 0x105462b85c5096e 0x1db414b841d0cb6)) (q (w 0x2004167860d0e5a 0x1eaa20ec5491702 0xbc5fd841d0736 0x31c443485171052) (w 0x107601c860d0c56 0x228a3d5c7ab15d9 0x22244148cb91082 0xb3c434889910ae))) (q (q (w 0x1d6a424c60d0c56 0x10ec5a4484d93da 0x1eac065484f888a 0xe420e884890a3) (w 0x1cec6418332883b 0x3f407d850f0cb6 0x177c36d81ce8667 0x23844a388510f4a)) (q (w 0x1f6418e84f30cb6 0x112c302848f0666 0x2164348860d072e 0x20845ea88269093) (w 0x14bc31582cf005e 0x112c302848f09e6 0x214e306839710d2 0x262c2e4824b0155))))))) (q (q (q (q (q (q (w 0x1c7412180aa90c3 0x1dc430857f085e 0xf0442883ff009a 0x14ac296884d17fe) (w 0x212465c8339073a 0x1a44302848f10a6 0x21a420e844b072e 0x183431582cf18e2)) (q (w 0x6c07f40ab8072 0xe74139850b07d2 0x117c348867f0672 0x422139c60d0896) (w 0x190c3d2868d160e 0x17c027857f0b62 0xe6c00b83c1155e 0x2c6c2418727019e))) (q (q (w 0x13cc293852b0a5a 0x226a1cec8ff1276 0x20a444f88a30416 0x67c583800510ae) (w 0x48c0fc85c90afe 0xba2091c39b0026 0x6dc02a83c10a6a 0x6de1cd8057009e)) (q (w 0x218c42d859911ad 0x18a418288188417 0x82c2c787a50dd2 0x2652105c429089e) (w 0x228c44d831f15c6 0x82c50688571052 0x48c0db857f0b62 0x180c2a18371098a)))) (q (q (q (w 0x5c32084e5186a 0x24ec013839f0736 0x32e44348273073a 0x183431582cf0156) (w 0x6a091c03918e2 0x48c3938b1b09ca 0x2ac47f893b1972 0x24c4d141238072)) (q (w 0x1632049c57f084e 0x170453d41b7860a 0x6dc431885b0b32 0x131c29380930b62) (w 0x1db403b8b1b0a86 0xb3c63888690e4e 0x9c1cf860d0c56 0xee41b883c11972))) (q (q (w 0x215a049c3930876 0x15fc2d881b7836e 0xe4c1e08093009e 0xb3c47f81230876) (w 0x2ac139860d0c56 0xdb2027c03910d2 0x183434e803501d2 0x31aa01ac4630c0a)) (q (w 0x24e222843b1142 0x1db427383930021 0x24c34e803506da 0x13c302846108c6) (w 0x21a43068cb9004e 0x211a01ac0ab0072 0x13e306862b059e 0x48e1cd89bb077d))))) (q (q (q (q (w 0x82e22385df07a1 0x23bc1748a39122d 0x1cb42d8807102c2 0x58608180c70b8a) (w 0x584139ca7510b1 0xe4c289820b0786 0x11ec091876d009e 0x1814230845f08c6)) (q (w 0x18ac1678c7110d2 0x1cb2027c4c70c1a 0x21a46594123808a 0x48c1c0827302c3) (w 0x18ac16783970736 0x13c47f84c70c1a 0x82e21288588247 0xba6306862b059e))) (q (q (w 0xe763e689f917ad 0x1a6c10285d30e21 0x2a145d98223164e 0x67c4d187a50a42) (w 0x73c2bf86db13ea 0x6c18e84050842 0x3ec27984b90f96 0x20a4348867f01de)) (q (w 0x21a42b4802f1042 0x131c306862b059e 0x1141c0837b0026 0x73e091804f05d2) (w 0x12e42bf88330191 0x1a4433f8145009a 0x1eac01788290e1a 0x183447f8c7110d2)))) (q (q (q (w 0xd40e78123009e 0xb3c10580390156 0xd401c860d0c56 0x1eec18f866e809f) (w 0x2f4443c88ae8247 0xe6c41583050246 0xe041b480cf114e 0x118461a88ff0906)) (q (w 0xb3c42c88051636 0x48e434860d0c56 0x514412804d1071 0x73e306845f0d22) (w 0x82e02680571075 0x48c43481cf1131 0x1cec30288fe8247 0x2c6c43481230eda))) (q (q (w 0x88e1c187ec8247 0x2c6c39d839b0245 0x183431582cf0446 0x73c42b412390d2) (w 0x18c401741cf87aa 0x20840e787b50562 0x183431582cf10d2 0x1184610857a839f)) (q (w 0xba624184890c0a 0x233c3d286a10255 0x27d436f86490a42 0x15fc18f87990b62) (w 0x51407784f30f96 0x117c348867f12f6 0xac4318802f1052 0x21a421481cf05d2)))))) (q (q (q (q (q (w 0x582017c60d0c56 0xa241e0804d0d22 0xbe0918869005e 0x2c6c017836f0ed9) (w 0x183431582cf0446 0xe6c396402f90d2 0x2c6c111802f072e 0xb3c0558035009e)) (q (w 0xe4434860d0c56 0xd61828820805f 0x202027c30510ad 0x20605680a7042e) (w 0x29e00d801718c5 0x1a9a055c5b90a51 0x2b65c883af1612 0x2602091c549057d))) (q (q (w 0xbc01c860d076a 0xebc5c889d48257 0x1a345db82511652 0xc7c00286e90db6) (w 0x29e41f18a7a82c3 0x12b410a802e839f 0x12946594215805e 0x85e10a802f0072)) (q (w 0x129410a80e114bd 0x16e41424223805e 0x38c0c58a8c857f 0x2d6403a827b02ae) (w 0x2b3429287b90852 0x21143ca87d70e72 0xbc252889b14f6 0x196c09582d1004e)))) (q (q (q (w 0x145c30680391302 0x137411185cd042a 0x2ec49840e3842a 0x18d466486448177) (w 0x4ae00287950f46 0x1c8439c84db007d 0x2ec17c812b0d16 0x36458784f909ea)) (q (w 0x1294444889f1052 0xbc255822309ba 0x85c5fd85b10a9a 0x4aa017c21501c6) (w 0x1c6447b87210b22 0x856252882881c7 0x85e25584a51111 0x24a433981b3078d))) (q (q (w 0x246c1cb852f1512 0x2a3c0cc422398e2 0xf5c1be812307f2 0x20442be81ef0a3a) (w 0x1524017829d0cb6 0x2bcc5f8412398e2 0x202416a867318e2 0xba648d802f053a)) (q (w 0xc761d285df15d9 0xac14cc299096d 0xc7434e872d0032 0xb545cb818d05d2) (w 0x48c4048c57153a 0x152448d8c710446 0xae017829d0c1a 0x48e2638a5f04e5))))) (q (q (q (q (w 0x21620c6c8090906 0xe5c52f82e987da 0xf0218ec809005e 0x314c2c081d30bbe) (w 0xa7440482d5063a 0x18343158c71005e 0x24021cfc585063b 0x226c18285991392)) (q (w 0x229a1d2c8a310ae 0xbc1a7c82b069e 0x1b6c4d887d6875f 0x182c51c8b610f4a) (w 0x2f415780bf0296 0x1f5a0a5c02f0c1a 0x5441daca39045e 0x52c24184c30972))) (q (q (w 0xebc0638ab10496 0x20441a283510476 0xc741cf83970cb6 0x18ac015802f0716) (w 0x183414c800d18e2 0x1d520a5c01b08d2 0x18ac3b88485055e 0x2222157c4690c1a)) (q (w 0x32218ec02f0eae 0x2262064c31b03a6 0xb54064831d863a 0x1f2a064c02f053a) (w 0x23dc3ea87db08de 0xe7e51c8643045e 0x273c0a880c51379 0x10e4125839f023e)))) (q (q (q (w 0xbc30680c70b62 0x24cc225889908d2 0x20441a283510476 0x52c15780c91012) (w 0xac017801b0532 0x326638860d0c56 0x30aa08fc02b075d 0x273c1cf8461136e)) (q (w 0x10e40fc824b0536 0x40c08f80c70b62 0x1904225839b06d6 0xd4411d8027014e) (w 0xa744048811068a 0x1834315802b005e 0x32a081c0c918e2 0xc720a5cc530bbe))) (q (q (w 0xac32d814b072e 0x196a0a5c10318e2 0x31c13941f98bbe 0x11843b884c703f2) (w 0x1cc00883830786 0x31c41cb839b0e5a 0xa7408182d50192 0x52c306862b005e)) (q (w 0x74c4d784d2818f 0x31c65a8581036a 0x32408182d50296 0x1834315802f053a) (w 0x32634e8bd2818f 0x196c62988110832 0x31c40638a9d0726 0x16642d340c78c1a)))))))) (q (q (q (q (q (q (q (w 0x215c40880e113ba 0x226c06f84d50502 0xac01788991112 0x143c11787d88207) (w 0x52e279802f0cf2 0x25e4287822f0fa9 0xefa0fcc4f3005e 0x1cf41b8868d11ce)) (q (w 0x37c26a851b0f62 0x10a420b814b03f2 0x123c06580ef09e6 0x18340818397125e) (w 0x31c302802b005e 0x1b4c5c580e08297 0x1f6c16382d50906 0x8bc0cf81d30fd6))) (q (q (w 0x82c2bf83c101fe 0xf545df8421082e 0x18ac017828b053a 0x123c279892f01de) (w 0x1f2a0fcc60d072e 0x1f3c40880e1103e 0xda43ed81450daa 0x8bc06780bd06e2)) (q (w 0x12e452b88251856 0x13cc0fc8abb0a1e 0x18341cb892f091e 0x18140b9802f0516) (w 0x2aec25c8bea828b 0x2c063814b0c0a 0x82e017829d0026 0xe6c16a86fd0cb5)))) (q (q (q (w 0x1e9c3ae87ca84e7 0x1b45838a39045e 0x1724125805d02a6 0x1f5a02ec39b0afe) (w 0x67c02a808902a6 0xd141a883af00ba 0x9cc404881101c2 0x514638860d0c56)) (q (w 0xbc14e814b0056 0x54202ac20b018e 0x130c139824906a2 0xf042bf80eb0bbe) (w 0x404026805700a6 0x2c1cd820b00aa 0x18ac017829d0026 0x52c0a28c710c1a))) (q (q (w 0x1560638abb0056 0x30ac26280bf06d1 0x2e9442b405d8902 0x40426e82e88203) (w 0x634091805d09e6 0xba080c02f0cb6 0xbc1a781239356 0x15408080e11022)) (q (w 0x31c40a581451576 0x31c30181730c0a 0xed444c40558056 0x31c0a58145005e) (w 0x10f428341018056 0xb54451839316ea 0x18ac017829d01c2 0x31c0a581450c1a))))) (q (q (q (q (w 0x211a015c0550056 0x402015c02b0b9a 0xac1a28351012e 0x30ac07580bd017e) (w 0x1541ea85d5025a 0x31c4302802f053a 0x52c30680c70c56 0x1f0c1cb8a5e8057)) (q (w 0xfdc5ff40558ee2 0x151a04bc37b104a 0x297c063c31b03a6 0x3ae01588111236) (w 0x2044015837b00a9 0xdbc07d851480ab 0x24bc247807300de 0x15408183970a8e))) (q (q (w 0xf3c1e5860d0c0a 0x226402ac0eb0056 0x3ac063891a81d7 0xccc47040c78056) (w 0xac1cb892f091e 0x1834638860500aa 0x1dc2075c0c71022 0x3ac081837b062e)) (q (w 0x1814408885905fe 0xbc0158055018e 0xb5420188988057 0x156015802f053a) (w 0x154070802b023d 0x193436e402b8246 0xbfc44488a311b2 0xa8a02ac02b005e)))) (q (q (q (w 0xbfc02a888901be 0x1c7a02ac02f10ae 0x29e431b885b0b2e 0x240418486750f2e) (w 0xbc65c828b10c6 0xbc02a83ed0056 0x7e465c80a680ab 0xce4111809708be)) (q (w 0x8bc3e740978056 0x1b5406a88dd09e6 0x74c037860506de 0x18ac65c82d51266) (w 0x2f1c017829d0c1a 0xce44268223012e 0x15602a83970056 0x31c204bc445014d))) (q (q (w 0xae01580550ca2 0x135442b8a7b01c1 0x19d43cb88990ed6 0xac25284ad12be) (w 0x85c017817d0a9a 0x2d643dc40558056 0x1ce44af8acd02ea 0x29ec3cb87950cea)) (q (w 0xa0442b80e105a6 0x2264444882909aa 0x129425584ad005e 0x18d202ac0550056) (w 0x1c843cb84790ea6 0x5d415386cd0cea 0x37c26a828b144e 0x222402a889b0a92)))))) (q (q (q (q (q (w 0x12b444c802f0956 0x2d6a015c02b094a 0x2344566402f968e 0x82431b40559852) (w 0x1bca063c0d70612 0xb4401c40d5863e 0x40647c8a7881d7 0x3222081c3ed0071)) (q (w 0xe046428969109e 0x138442a8baf1976 0x29e431c885b098e 0x2a7c184879d11c6) (w 0xac01c810310ba 0x73a08fc4ad014a 0x3004471874f16fa 0x16643ce879f0d2a))) (q (q (w 0x216c2d98a9f0a8a 0x48e002885d10be 0x22ca096c5b3036d 0x4b4182814594f2) (w 0x48c4a3879d11c6 0xac08f880b1926 0x218a08fc0a509e6 0x13cc052811f1792)) (q (w 0x1f6c285889a823f 0x30340618b8e8247 0x235418f85991402 0x215a061ca9f0f3a) (w 0x15740ef824f141e 0x313c4a480390b2e 0x1bc4a7805b10f6 0x173407084ad0c9a)))) (q (q (q (w 0x7542b0412d823e 0x2bec1c5812d0be2 0x193431285fd089a 0x12b4037887b0016) (w 0x8fc4cc412d823e 0xdf41fe899d0be2 0x1bc43d894f025a 0x1134256864d0056)) (q (w 0x3234321412d823e 0x19344a4803909e6 0x165c42b84ad023e 0x76c56f8c090b62) (w 0xac0968be3129e 0x313c57d85cd01c2 0x4b6256811f0c9a 0x8fc0f785af1811))) (q (q (w 0x26740ed887a8297 0x172a0a8c44d0bde 0x1bc1b381510296 0x17fc5f1841b1276) (w 0x4b45148a050432 0x193401584ad15f6 0x80c094411f823e 0x23c460685d90df6)) (q (w 0x23dc3a287670096 0x1e2c3c8879316fa 0xcdc2a28a7b0ec6 0x1f02096c5990b66) (w 0x52e207804b0dee 0x54625e84e50ce1 0x5ce16880e70f35 0x63623380fb0925))))) (q (q (q (q (w 0x6de063859910b5 0x52a0e7c29f08d9 0x4b42d986ad066e 0x227445180c30a8a) (w 0x1442b889b113e 0xb444058c931482 0x2940158a930072 0x61c44a40c3895a)) (q (w 0x324c01c8c870c9a 0x215444788890c1e 0x30e052802b0186 0x313c49d802702a1) (w 0x215a0a5c45f0b6a 0x29408f814b0206 0xa1c0f141038186 0x2a0c10d80810376))) (q (q (w 0x121461981730752 0xb4441e880707a6 0x12b4052802b0206 0x107c1ca843b004e) (w 0x30c27384e5014e 0x40e0db88628103 0x40c0a8c2ff0755 0x252450a8039175e)) (q (w 0x29425680810a62 0xe92040c0c3098e 0xc0442d41738516 0xbbc1d5885d10c6) (w 0xe4168829712ce 0x1bc0f483d302e6 0xf041dc82890eb6 0x5ce26380270056)))) (q (q (q (w 0x118c23d840d0e4d 0x10ec0b983950102 0x29427384e5014e 0x47c061814b095a) (w 0x5ce17f86c68103 0x120c6038103019e 0x1c9c58d84630072 0x24a0c3c07300de)) (q (w 0x32ec60383c308c6 0x23c445140938702 0xc7c19e86df11ee 0x6dc0a288c0836f) (w 0xc7c19e86e111c6 0x24c42b802b060a 0x9c0a584ad030e 0x47c0618081014a))) (q (q (w 0x131c53a88568103 0x294040864d1006 0x20608f80c30296 0x24e07d80fd0e49) (w 0x111c1be8c890cd5 0x1e2c21889e2814b 0x16cc2cc8a7b0ec6 0x258c4ef40c38a8a)) (q (w 0x263c06184d90a32 0x16cc2cc8545153e 0x235461b83c28187 0x2a7c600879d0852) (w 0x183c555411f8b32 0x52e28288ec828b 0x486232850f0241 0x255a0c3c2cf0071))))))) (q (q (q (q (q (q (w 0x26ac01c41b785f2 0x862e6802083a7 0x75656383890901 0x32720edc6e51051) (w 0x1d020f4c60f08be 0x7be2cc8b9d198a 0x2c220fccaff1051 0x13d434b812b0e72)) (q (w 0x16cc48b8a8109f2 0x59c18382f709aa 0x208c0fc82cf0072 0x20ac015882f1062) (w 0x4ae010883503b6 0x3ec1f78b3f03a5 0x183c22f80590f96 0x13cc41484fd04ba))) (q (q (w 0x16cc41584dd122e 0x4ac413802b105e 0x8441a81db042a 0x30e43a80c28043) (w 0x3042095c6eb0071 0x20da0b3c1ad035e 0x30720e9c02117c2 0x74c413832b1746)) (q (w 0x1f2c010883701ee 0x194c22684a102fe 0x52c40141db9052 0x74c4138ac703b6) (w 0x12840bf87cb01ee 0x52e4148653089a 0x45c3508083027d 0x168c2d287850686)))) (q (q (q (w 0x6e430b85b10b7e 0x19fc416882f181e 0x208c0e9882705b6 0x5fc3e5832b1062) (w 0x10140108837089a 0x3bc62184c70a12 0x1284329814b092e 0xcac48e40839052)) (q (w 0x1874041882b09fa 0x26a09fc021106e 0x20c41588311046 0x191a0a5c021106e) (w 0x6dc02541d38006 0x13cc33f882f0a8a 0x1c3c35986f903a6 0x8442e688311046))) (q (q (w 0x2d3a0dbc14b104e 0x2fdc2fe803718ba 0xe04622855f0ace 0x168c279882d16a6) (w 0x20a424e81b70cfa 0x52c413813f0f96 0x1ce43bc88f7131a 0x18d42cb824d0f06)) (q (w 0x1dec47180831056 0x4fe01088370c32 0x20ac3c18739165d 0x8441b86190106) (w 0x4fc20481a28297 0x23dc041882b0296 0x18643c187390ef2 0x20ac26e8021106e))))) (q (q (q (q (w 0x148c5fb40838106 0xe0462282d7019e 0x1eb4177882d1126 0x1fa4566824d14f6) (w 0x1e1434685170caa 0x1e0c39c877b11c6 0x20d466687cb0c32 0x137401088370106)) (q (w 0x20b209fc829093a 0x20d441888230182 0x125a0a5c021106e 0x31140ea804518ba) (w 0x1c340a58cbb0702 0x4fc41584a70106 0x177401c414b88be 0x8441b814b167e))) (q (q (w 0x31bc4918c4c8297 0x20dc0a4882e8347 0x2dca0dbc8350042 0x272c45088ed009a) (w 0xcac0db8339143e 0x20c13383990f96 0x117c09f882b094e 0x6de2cc835a827f)) (q (w 0x4fe414813f0295 0x296a0a5c3391099 0x19d42fa85f308ea 0x37c3bd89250f0a) (w 0x1674521855483a7 0x4a63d7812883ab 0x76e3bc88f70b1d 0x7e64108035185d)))) (q (q (q (w 0x932101c619106d 0x5cc410420b806a 0x117c63980cf0042 0xa044134173893e) (w 0x5ce010882102e6 0x2cfc4bd80450e19 0x209a10cc45f06f6 0x183c10c821b83f2)) (q (w 0x233a10cc0210072 0x191c3d286e9006a 0x20843e5832509fa 0x85410c42238042) (w 0x5ce41481730446 0x247a0fcc02103f1 0x143c3e588cf064a 0x97462d84f311da))) (q (q (w 0x117c30780211042 0x2fdc06a80388433 0x3bc4da87cb01fa 0x8401a88210432) (w 0x8540b981f9104e 0x19c45b541f99052 0x8563f489ff11da 0x3bc49c83e1005d)) (q (w 0x36413187cb042a 0x135430780211042 0x2082017c173094a 0x86601084d504c6) (w 0x255c0d68a3f0b1d 0xeac1e483030d76 0xc7c5928b6509f2 0x208c10a80ef062a)))))) (q (q (q (q (q (w 0x2084015882f1062 0x129426a860f0042 0x85410c87ca842b 0xbe0b98827005e) (w 0x85625c851111d9 0x1c3433880c50ea9 0x1fa412e8a070b6a 0xbbc1ce40c58c1e)) (q (w 0x1344e380390e1a 0x10841e08325170a 0x19c43e58c5b09d2 0x31425c821511da) (w 0x20b425f812d106a 0x295c2638c450706 0xbc24f845f0ee6 0x20bc3f488310c1e))) (q (q (w 0x145c01088210056 0xe2017c1f902e6 0x132c4f340c5852e 0x16ec4c385da825b) (w 0x77c15881e282e7 0x31e434c813483c7 0x62c01c413589c2 0x7e615b80388317)) (q (w 0xe210ac2b50071 0xae401c4219861e 0x8be15d80388447 0xe2073c0e70071) (w 0xac401c40e981d2 0x9261668038847f 0xe20c7c18f0071 0xab401c424b91f6)))) (q (q (q (w 0x9ce14a803884bb 0xe20c8c1910071 0x65c01c4195832a 0xa1e14e82d4832f) (w 0xe20ccc29d0331 0x2b7401c429595b2 0x27e04f8038852f 0xe214cc8ff0071)) (q (w 0x23c01c429b963a 0xa7e6198038811f 0xe2151cb170071 0x121c01c42a7967e) (w 0xabe4038038855b 0xe2158c2f10071 0x2e0401c426984d2 0x4160828038856b))) (q (q (w 0xe215bc29d18b9 0x296401c42b99636 0xb3663380388577 0xe2022c0450071) (w 0x324c01c42cf93a6 0xb5614e8a9685a3 0xea16bc29d1901 0xa742f6403b853a)) (q (w 0xbc664f803885d3 0xe2180c73f0071 0xa744dc43078f9a 0xc3e20a8038853b) (w 0x2dfa01cc1e30071 0x223a0f1c8a5160e 0x78a18bc8970056 0x3e421b41e381b2))))) (q (q (q (q (w 0xc762a48ca68637 0xcce44e8a81132d 0x22240ad861303c5 0x15142d9804a83c7) (w 0xd165f088888097 0xdc40c882950ac9 0x11e4177889b0b2e 0x13843be84530c6a)) (q (w 0x238c492886b113e 0xa0a1a7c6190ef6 0x191432383518826 0x3641a788a286b7) (w 0x9241a28b07020a 0x22240f1880104de 0xd16270888884df 0x1a34435889f01e1))) (q (q (w 0x104c13788290f0a 0x23dc32384ff0c8a 0xd3e44486190ef2 0x4ec05181c30141) (w 0xfc42fb82c50586 0x1b6c1a78583101e 0x9bc41487850d02 0x16c40fd87b90c8e)) (q (w 0x228c3bc88f70c8a 0x238c1a286350b2e 0x28644486190ef6 0x17dc39580dd0ffd) (w 0xa94407850308f2 0x28e4718925078a 0xd6c06ec4571541 0x227c28b80a10146)))) (q (q (q (w 0x24943c286db10d6 0x191c209877b068a 0x18643bc88f70c8a 0x9fc1bb40a19112) (w 0x194c050831306b2 0xbbc13781e31146 0x1dec47183450c72 0xb45d040a18c32)) (q (w 0x199c016c9eb00ce 0x2a8423c831b08b2 0x1ac4346886b01b2 0x9bc41489250f0a) (w 0x84444f83270d72 0x238c1a286390c6a 0xca444486190ef6 0x4ee13b810e8147))) (q (q (w 0x21ac44f80dd0bd1 0x308a06ec8f70422 0x16e40e580b306ca 0x304c38287688167) (w 0x1bc40d280b308f2 0x16e406e8cb105be 0x28c32286470ba2 0x18d40508a7b0b3e)) (q (w 0x21ac44f83450c72 0x24943c286b10db6 0x1de447b877b11c6 0x9bc41488890c32) (w 0x28e60982828143 0x265a059c3270f41 0x9641298067064e 0x227c07081c5038e))))))))) (q (q (q (q (q (q (q (q (w 0x27c436586af10d6 0x1b1446d82c701e6 0x20a40d381870516 0x2cc015889d05a6) (w 0x27c416380f301f2 0x21ac44f86c511b6 0x20a40d381870516 0x2404015889d05a6)) (q (w 0xd2a059c1870516 0x17640d482dd130e 0x1dec471890915d2 0x190c60787810ece) (w 0x185c2c9877911ee 0x70e0e68b0c81bb 0x88a04bc43b012d 0x71631e817505de))) (q (q (w 0x31820e5c4a1163d 0x14415782cf0c0a 0x73602283b90786 0x13b20f1c2f50c3d) (w 0x94e28b84b911c2 0x12741298c731689 0xee2129c8a508be 0x39c15388870732)) (q (w 0x229424e83f71356 0x236c332425988fe 0x272c08488c30d06 0x20741e987e7009a) (w 0x26c2137c05f01ee 0xc413780e71756 0xeec19580f700be 0x1e1c33887e5082e)))) (q (q (q (w 0x33c23f8259168a 0x12e4452849d103a 0x110a129c25304b3 0x117c49d426f8ca6) (w 0xb3e2cc80dc855f 0xb7e5af85cd014d 0x200c32980d510b9 0x23021a2c3390a0a)) (q (w 0xab40778345036e 0x12841f48aab0fa2 0x230c13588b308be 0xce4282880d097a) (w 0x154c2808362836f 0x17d414886470f52 0x1b6c46a88f7058a 0x185c3c2877b0ef2))) (q (q (w 0x253c19588b31182 0xe643ee849101de 0xdc402e826710e2 0x6dc2fd84810906) (w 0x141440684bd1186 0x117c25084af0672 0x2e202ec00504d6 0x14c3ee83430656)) (q (w 0x2f405cc72f04ce 0xe444618b410906 0x7a424b843b143e 0xb7a0dbc45f0942) (w 0x117c49d81b700ba 0x29f461582b680bb 0x6439b801a836f 0xadc23884970922))))) (q (q (q (q (w 0x117c25085fb1856 0x12840db82ad855e 0x6de13384f308be 0x1b0c44381270601) (w 0xae41a2c727189e 0x128413381b7054e 0x1fe418041b788be 0xbea180c2b90fa6)) (q (w 0xc0444342fb8942 0x14e4329815f05f6 0x13cc2268c4f1006 0xae422f82a7036e) (w 0x7bc3f243018942 0x12a0f7c8bb119a 0x1de4359898d0df2 0x8a430b85890b36))) (q (q (w 0x2b2426087da8697 0x76c30b434f80fa 0xd8e42d88b90b66 0xcac1a585f910c5) (w 0x76a1a5c50109fe 0xd2c3e787e30b66 0x141a783630c2e 0xc0401384bd03de)) (q (w 0x117c250848106e2 0x6dc279805d04d6 0x29f405e80fe83df 0x6dc0f782d7055a) (w 0x33424a41b789e6 0x32741f480ff1552 0x141426240cd8942 0xda424b887d07ba)))) (q (q (q (w 0x7be06685fb01fe 0x128424b8ae5002d 0xbec0af43018732 0x113440185390ca6) (w 0xc3429d415f8942 0x1f6a17dc6570a6e 0xc3603e811f022a 0x1f4186811f1175)) (q (w 0x1234026815f05f6 0x30ac24081ef0602 0x117c25080cd0c1e 0x6dc157805d04d6) (w 0x141415687d080bb 0xae405e84970036 0x33615784a10026 0x99c25082a70689))) (q (q (w 0x30ac238411f88be 0x1284066805d023e 0x117c250848308be 0x162436d822c80bb) (w 0x185c11482f70f0a 0x1bb40c081830f1e 0x33606b828b0a8a 0x1406681390fb5)) (q (w 0x33409c87e4819b 0x192c11b8116819b 0x168c25981410286 0x156208fc32b0b4a) (w 0x4e647188d5038a 0x2e5208fc11f0e05 0x1e94543811f0522 0x101436c86db0d3e)))))) (q (q (q (q (q (w 0x1514464849701de 0x47e2d185a50656 0x45c34b84ff0e01 0x299c2fb8291035a) (w 0x16942d1811f058a 0x1014002846b0272 0x12141b880cd120e 0x19c4284845f01de)) (q (w 0x232425084c70162 0x2f462288bb0a8a 0x125c07d87e50656 0x139c272801b03d2) (w 0x253a08bc01900ba 0x128408b8685145a 0x6c24b80ef0ce2 0x6402e84e709ca))) (q (q (w 0x194c13e8c08822f 0x306c5f287ce823f 0x2a0c04a83430b62 0x92c177821f023e) (w 0x241c009894f00ea 0x12141b880cd022e 0x142422f80ef01f6 0x2c433881e90876)) (q (w 0x125c05e8c450942 0x139c00c84e50036 0x1a45e0409580ba 0x5d41a387db0f4e) (w 0x69c29f8349060e 0xb6409f865304de 0xdc40668095013e 0x117c07780fb090a)))) (q (q (q (w 0x2c40f4843b0a12 0x2f462281170942 0x139c272801b092e 0x29b430b409580ba) (w 0x27e1b8830702ea 0x14fc1a4811f0575 0x87c1d5885d0ca6 0x8745ae40b185de)) (q (w 0x9240cd8b35181e 0xc1c53a885d0ca6 0xcac0d180b1053e 0x131c04a88c30fba) (w 0x10ec0f48013001a 0x311407d8907143e 0x643388509090a 0x6c24b80bd0942))) (q (q (w 0x117c02e84e709ca 0x22cc3fb88c0801b 0x8ec08140139186 0xbbc04f866d069a) (w 0x185c3bd88e30c72 0x1f6c5aa88b8812b 0x185c3bc88f7012a 0x233441f8b56812b)) (q (w 0x3400980951176 0x3ec622848506e2 0x125c50f80ef017a 0x117c250801b03d2) (w 0x17427384e5098e 0x16440ea8cbc801b 0x23dc3a287670096 0x1e2c3c88793131a))))) (q (q (q (q (w 0x16cc2a28a7b0d2a 0x22ec1c089048097 0x101446488cd0096 0xeec43884228097) (w 0x117c1c08c61012b 0x25623f8094813f 0x218a058cbe50fb5 0x76c2cc807d80fa)) (q (w 0x12c05886170452 0x12141b88027013e 0xd0c2d8801308be 0xe0c393826700a6) (w 0x17f404f8095090a 0x125c2848a1f193a 0x29c04b867103d2 0x131c22f84a1004e))) (q (q (w 0x3402e84e709ca 0x12141c180b88027 0x174461880d012a 0x4c627844d001a) (w 0xe442848a1f092e 0x253a013c45f0942 0x4c00680ff009a 0x12e2508391092e)) (q (w 0x1dc1ab826f0fe1 0x27e250800f0fd2 0x117c04a88fd07a5 0x47c3f840958722) (w 0x253c607809f063e 0x7c42d780270722 0x12c133809509ce 0x174006844d0a12)))) (q (q (q (w 0x207400982db0942 0x12840258267012a 0x313c226800d00ba 0x24a013c5090026) (w 0x185c329878505d6 0x51c007881d17be 0x110402980ff012a 0x3402e80270b62)) (q (w 0x142424b8c4f089a 0xb7c00983910942 0x3602e84e509ce 0x26342b785f314a9) (w 0x18543bd8779124a 0x22dc19e40138b66 0x18643c286e9066a 0x1134329817e804f))) (q (q (w 0x1344489404b8942 0xb0c2fa8b3c80a7 0x1e143bc86db131a 0x9e18f802680bb) (w 0x1f3a049c5c71511 0xac432850b024a 0xe342b686c8812b 0x19c45b38b48813f)) (q (w 0x69c02e40a78fe2 0xdc10e819880bb 0x17fc55c855f090a 0x25544fc40b18bfa) (w 0x29fc45187b908a2 0xaac4bb86e1161a 0x2e641481750332 0xaac1c681bf0ae5))))))) (q (q (q (q (q (q (w 0x17841a086750512 0x228c370874d0f2e 0x165c0e189e50c7e 0x22744e885670a86) (w 0xbf426383810056 0xdc05c40cd9112 0x20a401580cf019a 0xbf410b80b10c4a)) (q (w 0x2e644483810076 0x2c2c00580331535 0x85c01580b9053a 0xa2205cc8890702) (w 0x5c590843d072a 0x65c2af872d0802 0x2c2c244860508c2 0x22241c0804518c2))) (q (q (w 0x13c1d540cd842e 0x17fc07fc481098e 0xe0419a821712d2 0x181407f41039112) (w 0x334081823f13a2 0x22241c08335042e 0xbf4104863e819b 0x120426380b310ae)) (q (w 0x159c302862b0b2e 0xe0410b89d11572 0xfdc0e440ff9112 0x2a6c1e183bf05aa) (w 0x2e4315802b03b2 0x18ac05988570173 0x33c07f88890702 0xefc130855e8207)))) (q (q (q (w 0x1dc40ec86050786 0x3fc081803b186a 0x22241c0862b019e 0x2c2c05c84888077) (w 0x18ac05988570076 0x215c06688890702 0x2ee201dc62b0166 0x6442b340b98506)) (q (w 0x3fe08088f0819b 0xe2a080c31f08b5 0x56c082410387ea 0x45e1fb84ec820b) (w 0x7645ed89711149 0x17c2af89d10bc2 0xec45241398702 0x17f44b8803b88d6))) (q (q (w 0x1dc15b84910272 0x118425c8c610062 0xfdc226845109da 0xe041df83b900be) (w 0xe8c120863080ef 0x9d209cc0770baa 0xd9c636836b0f8e 0x31820a0c0770272)) (q (w 0xe04039803105d2 0x4e41b381410287 0x31e2cb80c68273 0xe045a785fd0abe) (w 0x13cc3a585ea8283 0x84c0eb8198828f 0x11c36288f7028e 0x13b4335840102ea))))) (q (q (q (q (w 0x50c15b81410972 0x3403b8c45075a 0x2f40a040478272 0xd742b340bd988a) (w 0x12e405e83d9006e 0x3402383c3022e 0xe046368139188a 0xdc0638566808f)) (q (w 0x22c201bcc450702 0xdc25d80bd9356 0xde0068c4518da 0x13b433581750231) (w 0x662063c00d0972 0x19ac3158c97014a 0x29406388b0814b 0x45c33583c30066))) (q (q (w 0xdc25c848b09da 0x1dc1c0800d072e 0x11c4524037808e 0x2c45144047806e) (w 0x17541c080810c9a 0xdc023802b0746 0xd9c276403780ee 0xa74302806f033a)) (q (w 0x2c16b82d518c2 0x11c201bc381006e 0x12243028463179e 0xde1c080370902) (w 0x11e00b843d044d 0xee4240844d09d9 0x31b41b583cd06da 0x1de1c08037008a)))) (q (q (q (w 0x11e023844718ed 0x20615a86050531 0x2041c0804700ed 0x28244154047806e) (w 0x10a427880778f76 0x31840678cbb0076 0x16463b8451098e 0x31b404083d90bfa)) (q (w 0xdc24084b9008a 0x29602384610702 0x29406685e50071 0xf6463b805100b6) (w 0x31840228c6d0102 0xe0401b804708c2 0x33c5cc803a8073 0x17f424084b900b2))) (q (q (w 0xefc02f846118c2 0x20402383d90072 0xe0401b804518da 0x20dc0348a608073) (w 0x1da028c8b10f8a 0x17845ed805111ca 0x157c0c8823f0b2e 0x10a4228803913a2)) (q (w 0x120406784c718ee 0x32ec23083d918c2 0xdc0228081008e 0x1e2201bc38118da) (w 0x127444c40398852 0xdc2538039008f 0xdc25380468073 0xcca023c5970ab6)))))) (q (q (q (q (q (w 0x2d4145800501b6 0x102c1468b890ede 0x19d44718163098e 0x1dec3bc80cf0db6) (w 0xa2c30c89590f0a 0x2fc401b849d019a 0x5d42af85430c0a 0x1461c080470ace)) (q (w 0x26340e38adb0ae5 0x18743c287790d62 0x144414889d034e 0x2fc42b3854302ea) (w 0x12741c080470abe 0x2a201cc039006e 0x127445240478442 0xde01b80390956))) (q (q (w 0x12741c089ab0089 0x94c4384039914a 0x127401880390e4e 0xdc4528c4504d6) (w 0x22c400688a48063 0x21fa018c0310073 0x1f940d3832b09fa 0x229449480fd1186)) (q (w 0x20dc01b88cd00ae 0x1160188c6d04d2 0x311415380e70e4d 0x1144528051806e) (w 0x1441298944808b 0x114452826b093a 0x25c0e640398072 0xe0463684a71976)))) (q (q (q (w 0x9ac4524045806e 0x3bc3db87e480af 0x9640d3849116a6 0x1441cc8c911186) (w 0x97c4528c45093a 0x11445880310702 0xe44328037119a 0x10044f0403980ae)) (q (w 0x15c01c8837019a 0xe601880370702 0x221c1df83990075 0x88c18380e908fa) (w 0xdc1c08ab90f66 0x16b2018c4010062 0x100401b8031032a 0x181c12e89d08063))) (q (q (w 0x8fc62288a48077 0xe0401d80310ace 0x4a2018c0570072 0x1ba419e877b11c6) (w 0x20a201cc6190f0a 0xd431c403b801a 0x20ac4188110808b 0xee09f88210076)) (q (w 0xd426383ab1041 0x20dc01087e9097a 0xd44f940578076 0x142c3e583250c8e) (w 0x84410805709e6 0xec41b802f1056 0x2c043ce403b9052 0xd401d8827153e))))) (q (q (q (q (w 0x15c010820280af 0x15e54f879f130a 0x20a4627802f1055 0x20d44c28619106e) (w 0x2b14022402f80ae 0x209c19a88231062 0x138440d40598076 0x209c18c832300b2)) (q (w 0x191c32185bd0076 0xbe01787910f3e 0x208402b80831069 0x23ac415402f805e) (w 0x209c01a877c80af 0x15c41340598076 0x25c06440578076 0x152419c84a10b9e))) (q (q (w 0x15a02dc3970c22 0x16c01588371216 0xbe017882f1052 0x1dec22a892511e5) (w 0x20ac50886190932 0xbc279839700b6 0xac41b86110a92 0xeda02bc03b104e)) (q (w 0x1e1433a80df0b2a 0x206207850280ef 0x29601d84e1104d 0x15bc2f9816708e5) (w 0x12bc281840f0aea 0x208c5bd88c7012e 0x1de44c6877b124a 0x173401d88270c2e)))) (q (q (q (w 0x20ac41881ed0e52 0xf22054c31f0f96 0x2a4058c4ff0a02 0xca435c86bb138a) (w 0x16cc2c988f105ba 0x1de447b88231062 0x238c31a86390422 0xd2054c6170ef6)) (q (w 0x18e405488350106 0x1dec471802f014a 0xbe02b882f0c2e 0xd6010803b0435) (w 0xbe414802f106e 0x15e01d851709d6 0xfe23c83e1007d 0x332a052ca3d0445))) (q (q (w 0x112054c5b312da 0x20da022c79d11c6 0x131c62780830416 0x20a402b882b005e) (w 0x4c6098080816b 0x1ae4384832b01b2 0x323c16e89250652 0x934607877b0b42)) (q (w 0x131c41886190372 0x16cc01d8827005e 0x20a402d882f106a 0x163a009c0571056) (w 0x20dc0108821008a 0x2d441a85b30026 0x16c417802f098e 0x4e02b882b1052)))))))) (q (q (q (q (q (w 0x1fd432381e30161 0x1de4115874711ee 0x186457a8c0f0ef6 0x33c1114021864a) (w 0xee3198478805f 0xd441b808300b1 0x15e182877c808b 0x20dc02280c11069)) (q (w 0x208c009882d006a 0x1d3c19740139062 0x1163318574806b 0x1663c3802b117d) (w 0x18e202dc0cf0d8d 0x3e432e4081949e 0x97c4a8408381e6 0xc7c015889d1146))) (q (q (w 0x2d64b086448163 0xe40f1898716d1 0x7fc26686bd0792 0x1de447b87850dd2) (w 0xe630c87830e72 0x742063c1e50025 0x181c10a40c9901e 0x3a60c88012819b)) (q (w 0x3f63f284dd1089 0x25dc47180811849 0x4460f080128103 0x19e208bc9a70025) (w 0x1c42094c5110a1e 0x27a209cc58f0826 0xac44e413f89ba 0x50e1b889c08283)))) (q (q (q (w 0x51e00688150e2d 0xf720afc611127d 0x1fc20b1c5050a12 0x131c62086530efe) (w 0x221c30d81630372 0xda439384a1189e 0x13540dc416386fa 0x38453a87f082cf)) (q (w 0x1c5c26a8167103a 0x165c1fe85af006e 0xda40f8872707de 0x29cc0838bc082cf) (w 0x19a40be828b02f6 0x59c2b0817b8e2a 0xdbc0af872f0026 0x1220afcbad06e2))) (q (q (w 0x10c38986bb0522 0x95c57389d70792 0x1c543a3854502f2 0x23544c689c10ac2) (w 0x1dec3bc86db124a 0xdbc385861b0f0a 0x69c5d6837106be 0x1c5c1b48cb70e5e)) (q (w 0x313c40e4043801a 0xda400987270086 0xff40b185ae8087 0x1cbc0f880430b2e) (w 0x10e0098369196e 0x2e44ab8411065d 0x83c4e08021176e 0x263447b85570aa6))))) (q (q (q (w 0x1de4374892511aa 0x1fc430d87850ef6 0xdc41af870b023e 0xf7c38a85450a2e) (w 0x1c5c397838b07fa 0xda43938cb7001a 0x172c4ce40218086 0xf2c010881d0c9a)) (q (w 0xda465b81f70716 0x86393844d001a 0x13840dc85970ac1 0x1c5c0108c4f110e) (w 0x2eb41b78727001a 0xb4400940218e5a 0x1fc4140872d0ed6 0x1cec1b483ef01c2))) (w 0x19a2021c7170042 0xdc462540b98fde 0x8439d8043110e 0x438e2e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,32039854985043497655459884),(2,67),(3,124836496353389807105884210),(4,1769950938648330244),(6,15101255893),(8,119860593524869),(9,1376296),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,1013418227852689540),(19,116556353404993),(21,2040039),(22,89470841211007741983006725),(23,846774597486805013),(24,1117018615964434484),(26,1896075923175546950),(27,16175112405),(28,36573917189978208197943313),(29,12544276909215686565908),(31,841883855432555732500457570324),(32,36573917050359472655269910),(33,8412670169044252409988),(34,886432171481282662989432143895),(35,71636529450414700315607172),(36,13209264929291949719559),(37,1085491219684401311),(39,14362869821),(40,1031442526463115316),(41,2251609940427045975508373981380638),(42,4169401060402500108305),(43,8120868929),(44,981897982155620454),(45,81917978837045),(46,1697913689065635881),(53,19948751844240868136501252),(59,1697916988607078436),(62,16107044928),(64,15385557452105359786037),(65,213859440975876),(66,571691990604895075436296667886447153545233),(67,8892199926227688104071),(68,6509871135),(69,195720251220036),(71,77378373727300121617637428),(73,1080990919531618510),(74,8523409194579947683904),(75,131956496613585),(76,131402243891334),(77,544993835538358338),(79,767589927709886157148872302654),(80,1013427578131193977),(81,56494339993990114342783413781512044564),(82,841856052795360005665344487476),(83,596752993362684115716882366528),(84,945894397951657019323762663507),(85,4169401061504629465150),(86,479164097896708586432722261472236378857490),(87,62870636590030026458628232),(88,1121528262972416041),(89,136903560536249),(90,508967238280806462),(92,107602810124925901570867241),(93,450410545976672297),(94,136354475212853),(96,544997684433166402),(97,34156065577783194077069378),(98,12013690932),(99,828759099466383400),(100,4650222621702696875495171443328927911104593964),(101,8412688191693260423366),(102,1022420481855356980),(104,262470492295739762522475110406),(105,1824004582758588422),(106,4362510358),(110,4464621033075992510530),(112,16711688304),(113,12581188425507121348686),(114,7248453685),(115,117107988783156),(116,125905154768936),(117,136901614182452),(120,5679337159514763458467752835358751),(122,59377990484028),(126,136350046027873),(127,508963389520199740),(128,62129319714854),(129,596756620582851302725189484676),(130,72846082535910471099473972),(136,828753601908244520),(138,8120942623),(139,8892199939422297325608),(140,6509994020),(142,968376734893375635),(144,9224362949183750496415),(145,1026944425064693790),(146,14966267935),(147,991297),(148,8265145765949974241376),(149,846777896961876020),(150,53332622925884),(151,3579051193653119844364),(153,66527634972710),(154,46733270876172),(156,945820043700543408379192000556),(157,14647975838706273681412),(158,8892344074404938391697),(159,6510215228),(160,16711860326),(161,186930197913685),(162,9187491979034535583942),(163,68010010110873807918931976),(164,66528037625918),(165,8523409190731657035909),(168,6174548021),(172,17181909207),(175,64987031578136370444533857),(176,15975357796126579589161),(178,15681344921750932439087),(180,414377898384998420),(181,16108069005),(185,1720577375378997295),(187,32040113316021723254153220),(189,564544788650871282855209107497),(194,10773132750418941878276),(195,136902151184436),(196,732948758531360015135107252228),(197,95119098552372),(198,9076798002144061153427),(199,92919806599220),(202,125905692565556),(203,125905155432500),(208,1950086129596571684),(212,208914457813083),(220,8121057372),(221,126455515504774),(224,544996034964144169),(229,1040455223410819208),(230,594280437830108290397351723060),(231,1032471614878064949296198230053),(233,1697912591500353589),(234,111234309995293603084910637),(243,1080989819818614980),(246,1769972931565568044),(249,12819210398),(250,1697913689065660457),(252,828760198978109492),(253,8892402629996791210129),(256,102266259734690),(259,1333127614860410897),(266,846777896961998900),(268,106115557072948),(273,846774597487591476),(274,15034138677),(279,846777896022474804),(281,21475369008),(282,1612345298024652847),(284,7969961801182646050913),(286,968389928965824646),(287,101715899752500),(291,68010157747890537482051728),(292,106115288604724),(294,8120926268),(296,175926222905385),(298,792315781208162599688567537729),(305,53332488495135),(307,123709487833223),(309,125908847091925),(310,869296994543485073),(312,72845455265533977341075592),(313,12550823988),(315,218257487486980),(316,56494339966751504211282830064504635412),(320,53332018733109),(321,262472306053458110236139733022),(322,34156176199688194714189870),(323,105565532782645),(330,1022420481855488052),(331,1022418281489924148),(333,633889380303826197060912398352),(336,130307430523052),(337,959351393092788276),(338,25501999173),(339,118211795263540),(344,1112492474402897972),(345,14094397969580625887294),(346,125909249073204),(351,34156250072239479542202414),(358,8892199931175960346676),(359,4464621033075858251842),(370,2271904725501417417617634327117868),(371,25503178941),(374,20804157471),(376,1121531563320287284),(391,1085494519158644788),(392,77379554476576516424859807),(394,4362559510),(395,116556286443604),(397,153934379515911),(398,127008962281605),(400,454917444139098189),(406,869299742987010207),(407,1612349146651205702),(408,1842008532686258180),(411,1616854395546017857),(412,127008694296791),(413,5704785968),(415,10000211976),(419,66523003871254),(424,274854728797776962300693463070),(429,945818230090430545600629424158),(431,80273342496835),(432,32040223973969267557703684),(434,32039670540121858879045636),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(444,1459221259950268420),(447,972890232742617221),(455,179225630400518),(464,69823657410009289765077124),(469,6174548028),(472,9445746396066469249184),(484,15053020595190753755202),(486,923326993851793540),(489,932334193106534532),(492,986377388634980484),(493,115154353777909426801123369),(502,532533),(503,80273342496881),(505,69288159465800236891168511194678378542),(509,8412710711890688999622),(520,25636233287),(543,7637744768021773295752),(548,508963389520224297),(553,1697919189040013378),(558,1801489334609272850),(568,81923415244853),(584,999917878962077846),(606,9187478468785342161058),(608,66528037625887),(612,1585320401255964703),(614,23623114843),(621,193521630584909),(629,15034196180),(632,66526963794000),(635,53332622934078),(637,1585320400517718047),(670,10773132750418941878293),(677,208919893737564),(679,277331515939669825596911108140),(683,1603338098971279396),(693,116561117970485),(699,794689),(700,3449113),(707,3689691126247949647876),(710,7382507580),(711,25636487233),(712,25636487227),(713,207265526038605),(727,130307430383788),(731,1612350795918622767),(739,1080995317578129614),(743,1085494519159070935),(746,15034196175),(747,1071983720008499415),(750,991285),(756,63472847843850045757980224514203009068),(784,1333088032240345093),(785,227056735281246),(787,56494340003890612084253989675800248324),(797,25503309921),(815,186923486978116),(816,1751958533056086060),(817,999917878961037335),(818,1396172513494769695),(819,1823994134176776196),(820,125350835552297),(821,132506520756388),(823,292768063391170577),(826,3547445),(827,154484739457046),(828,1008926177124515936),(829,3350797),(831,127008492937429),(835,170428664692767),(836,3579091739247865643028),(837,3514649),(838,3547417),(841,3350811),(842,60480052568111),(843,262470492037476332793191841836),(844,3547421),(846,9076838540038333137031),(850,3252517),(853,14943123743887035875332),(854,508963389520265281),(856,3547433),(857,14499618272979467206722),(858,14794766178158820032578),(859,1783483730447679532),(860,1819512527466643500),(861,1842030525603495980),(862,14942340130748496445506),(867,35738154868756),(871,77380144799408471955210376),(872,8449626689444713824341),(877,3547447),(882,136904298913985),(884,3547457),(887,9187491976835109216406),(893,3318087),(899,13209264933140576059430),(901,80273342496875),(903,2271899778577775274351287710793772),(904,33854018585804027250196524),(906,1026900988382969956),(907,954843394345042004),(909,2793793),(913,74357129229057803179778183),(914,864771401797632064),(915,131951194325124),(918,117657543164036),(919,1035908187637710950),(922,8302025743299115630788),(924,3514721),(925,1008886589873487968),(929,972895723387936791),(930,3449189),(931,229254953082957),(932,1261030437128667153),(936,3481959),(940,2271904730338006202848682145497134),(941,118761216065669),(943,136905305292912),(946,508963389520085030),(947,3481969),(951,227055728476210),(953,1121514519011033236),(954,66524816048176),(955,51681409089589),(958,8120868924),(966,179226771251206),(985,131957301805245),(990,116561118240852),(991,129757741752484),(996,13209309965288424874031),(1008,1612349146650951721),(1011,9150242661430939549736),(1017,229254953189421),(1021,544982288719904821),(1022,7261375016956275485896099393552428),(1031,229253879316557),(1033,841831266974957573392197386246),(1035,62129185497129),(1056,62128111755305),(1057,126455515504777),(1061,1080989819818574020),(1062,1013429777422925957),(1078,16846135482),(1080,999917878961578119),(1089,53332018856004),(1091,1116972980930379896),(1123,8302025743298779676831),(1125,1153054009718079599),(1127,175926223011871),(1129,25636356127),(1130,3416421),(1133,3383607),(1135,8120967221),(1137,3416445),(1139,153940821983252),(1140,59380138229845),(1141,193520556818517),(1144,210014305050686),(1147,3383679),(1148,3137917),(1152,20669964338),(1153,126456656355462),(1156,8121057340),(1157,2891897),(1158,9150310206077084893214),(1163,60479649857628),(1164,8744783630414852522182),(1170,3416405),(1172,127008962699430),(1173,4169401060404111065105),(1178,3449173),(1185,12544204851622588293140),(1187,25636356161),(1190,69823657410009289765150852),(1193,2629943),(1195,33551491928950896100589612),(1197,8120705072),(1198,1787965337157812228),(1202,1153058408905760952),(1205,968383332164452484),(1207,53332018757640),(1209,1860047126156329001),(1210,118761014739080),(1214,508966138433732688),(1215,508963389520445520),(1219,25635987503),(1220,6896281739058667973788143892611076),(1222,3383655),(1224,1819630178432196649),(1229,8892402623948336406704),(1231,1085494519158989007),(1232,1860047126156558406),(1233,95668787273862),(1234,1279075624513863692),(1236,131956831281231),(1237,794677),(1238,8120942654),(1241,25502162997),(1247,170428664791078),(1248,186923084324932),(1249,963887429252333668),(1250,14942340134597927993410),(1254,1396172512890789910),(1259,13134536697925339521029),(1260,175926222913567),(1261,66528037314601),(1266,27985150012),(1269,1261054627659563013),(1271,72846488530926476014780590),(1275,1531278304836354068),(1278,7248453714),(1279,9076784491345179041942),(1282,140754200223957),(1285,14610298741271156064322),(1289,9076816018191838306482),(1290,1153058410315129045),(1291,23623114846),(1292,3121433),(1294,508963389520461865),(1297,22885007452),(1299,8449626689440888561684),(1305,9076883578784056729766),(1306,1715931938080210966),(1307,1612350795918647337),(1312,1121528813467664568),(1314,25503309916),(1315,1711493767650377820),(1320,8855468603953288552612),(1321,60480052248614),(1327,14362869857),(1328,436899746758688776),(1329,210013231210558),(1331,20804059167),(1336,15238406781248626540566),(1339,1080969473349263401),(1340,208914793406524),(1341,208914793406556),(1345,12886450351),(1348,130857387729111),(1352,972895731307806868),(1353,696373),(1354,123314603042287727034376258),(1356,136903627808952),(1359,210014305050718),(1360,22817710162),(1366,5570371591),(1369,544997684231348246),(1371,34156213174254881468891184),(1372,135805055565988),(1375,1657386792527913008),(1376,9445746394417000456352),(1377,126455716831366),(1382,1585329197751697425),(1383,1080990368634101844),(1385,1085486271211012232),(1386,13577312605488510918735),(1399,136904298733752),(1400,1085486271747956872),(1403,9150553421901131186296),(1407,16711868600),(1410,1612349146651205673),(1412,1585329197751640141),(1415,60479649857621),(1416,170978420686879),(1417,229254684647484),(1418,7932901679850289528979),(1420,1153054009718079597),(1425,13209454080476299665487),(1426,53332421550142),(1428,20804255763),(1432,193520556793941),(1435,18790735880),(1436,1612350795918647334),(1441,66526963736656),(1442,9150589481488032718968),(1445,202317723689040),(1447,1108007568553975958),(1448,170428463464479),(1449,999917878961758343),(1453,193520556744784),(1462,25502122043),(1463,208914793332781),(1464,1711543784623816749),(1467,277330608654923736974124138512),(1468,1040453574210543826),(1470,1612345298024800335),(1471,8120352788),(1476,25502244956),(1479,508963389520199728),(1480,153937332477957),(1484,8120336392),(1485,8120352776),(1486,1603340847884836932),(1487,1603336998922854436),(1491,210030344020047),(1492,208913987674157),(1494,108312969494662),(1496,51681409089596),(1497,6308765756),(1498,508962289539055647),(1499,21475369019),(1502,1531279404817883141),(1505,66526963810396),(1510,864771401797632097),(1518,1153045214095073440),(1522,8121073695),(1523,972895727683428447),(1527,129757876101284),(1530,9076770979996407218326),(1532,23623114832),(1534,1040450275608494276),(1538,136905708200120),(1540,1153054011597529264),(1542,1603340847884836900),(1543,8121073726),(1545,1531276106215890964),(1555,1121528812662169784),(1556,153934379515921),(1558,53332018757654),(1559,5704785980),(1560,696385),(1568,9445818456959444811991),(1572,436895897663053884),(1575,136905372737751),(1576,130857387704535),(1579,132506655170765),(1580,136905708282049),(1583,62129319690281),(1588,103366442377268),(1590,15369674915),(1593,972894631594926228),(1594,32038969482772916761436166),(1605,277330607474187983474303238160),(1613,137455463973027),(1614,1108009217821393103),(1616,71939609662750368669941926),(1618,208913585365052),(1620,1720437186572705854),(1621,12544200348018799616005),(1622,194069977014277),(1627,1892515),(1631,2150170653798176453410861072367660),(1632,1531274456545263635),(1635,8120868895),(1638,8120967199),(1639,554662427453368371873836073107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687981 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b208fccb706d1 0x99436086b3194a 0x1ba43e483050eea 0x26343bd88e30f0a) (w 0xcc2096c6150ef2 0x2e641e480f30052 0x1e0c39c84cd1736 0x1244f784050c2a)) (q (w 0x77c145805f0766 0xd7c38582cd04fa 0x1b6c0fb816f175a 0x18543bc898d0f0a) (w 0x1c9c010873b0e5e 0xe4096402986d2 0x168c01487f11646 0x2e7410780130b2e))) (q (q (w 0x263439c85570172 0x1dec3bc878311aa 0x47c39785450c2a 0xdc41af870b07de) (w 0x1c54010873b06d2 0xbfc02d84828053 0x193c075886d0fe2 0x7f43938a051532)) (q (w 0x183c22f8c9b093e 0x5ec009403986d2 0x8439d83710072 0x2074021802b0e5e) (w 0xa61b4872d0052 0x7e4075815f0e59 0x5c451380cf01be 0x1cec38b84d506d2)))) (q (q (q (w 0xdbc5d680290042 0xe41c080288073 0x11e4177802e8073 0xbe26a89251626) (w 0x249401780df08f1 0x5c426a86150ef6 0x1cec5d683710e2e 0xda401c88870042)) (q (w 0x86014836918da 0x512014c44d012d 0x18bc090402f8946 0x10e28581288073) (w 0x2b02024c157010d 0x16242a7405b894e 0x25e2df8694810f 0x1c3a05cc58b0eb1))) (q (q (w 0x16ec15f411f8b12 0x4a60c580128243 0x4a096c27b0025 0xb4c009414584fa) (w 0x58e124801282bf 0x4a03ac0750025 0x63c009406f80de 0x5be0d8801282cf)) (q (w 0x4a0b8c1b30025 0x64c0094179836a 0x1ce039801282f7 0x4a075c0eb0025) (w 0x6f44d1401383ba 0x6060de828682ff 0x1020c1c5890bd1 0x3dc4ec88cf040a))))) (q (q (q (q (w 0x1354523418b863e 0x63e30b877b11c6 0x64625080290771 0x64433c836f031d) (w 0xf4c1ec802106d6 0x1c9c01b8717079a 0x64e0748562831f 0x129431285e10771)) (q (w 0x63c443855f0c1e 0xdac393802106de 0x131c0678a60831f 0x2d0c38b84811522) (w 0x204a067c36d0042 0x3e4598892501a2 0x242c30c8b9b0ef6 0x7438b842d0866))) (q (q (w 0xee402f8075093a 0x1c2c2788429077a 0x19e40c7871506be 0xf341e983d90322) (w 0x33a00ec02106d6 0xefc1dc805f0852 0x7426a8717093a 0xdac01081910cf2)) (q (w 0x761e983d9079a 0x5b4396818f0cd2 0x392067c8870e76 0x63c0b685670b2e) (w 0xec3fd40d18042 0x249406f80770aa2 0x73c484403b8ef6 0xec2aa85530372)))) (q (q (q (w 0x18643bd81d311aa 0x1c9201dc0d10e2a 0x1de1f7828101c2 0x1dc068cc4f0e75) (w 0xee01d88870e4e 0x1c5c01084710ee5 0x237c44340778076 0x131c4f240df80ee)) (q (w 0x8423884890612 0x1cec30d877b0936 0x221c01d871701be 0x301201dc72d00ee) (w 0x1cb4307803b01d6 0x5b42b14077910e 0x1cb41b78021031e 0x37c33480d081bf))) (q (q (w 0x1c9c443872d00ee 0x3460a380778076 0xf0a06fc9871915 0x84393844d0942) (w 0x72068c0d100be 0x1594334816318d2 0x6e4126859705de 0x184c1b78021019e)) (q (w 0x34439d803b09ba 0x2f3439d401d80ee 0x76396801d01a2 0x199a010c44d0395) (w 0x124a01dc0d31982 0x17f45a28499074e 0x2bdc2b3856106fa 0x22f203bc567070a)))))) (q (q (q (q (q (w 0xd52067c8c90056 0x5cc34b40d182c6 0x34e26c84f90a32 0x396444850b0fa9) (w 0xd520a3c45f0e69 0x1a0b6c3530a66 0x138c31a40078522 0x1a743ad801c82e7)) (q (w 0x2a242a485c70832 0x2fd20c7c3970c22 0x18aa026c399009a 0x3e43c6419181d6) (w 0x7342fe81e68333 0x8520cdc3810c56 0x1dba0cec48305ce 0x2a64c688f70152))) (q (q (w 0x4420d1c37d15a5 0x1912088c0c71586 0x4020d6c3230b7e 0x8d465f4101834e) (w 0x255c322832f0c86 0x5c451941b18a8a 0x1b6c0d3870682e3 0x27c3bc898d0f0a)) (q (w 0x1e1436d832b00ba 0x14242e185d6813f 0x5c008801c8367 0xc4428680118036) (w 0x14ec2728028802f 0x4200dc4a70a7e 0x2f741d885410802 0x10ac27d41b58942)))) (q (q (q (w 0x6f601488c6836f 0x15841b886070149 0x6fe2cb80a58ace 0x6400780150039) (w 0x4b403a80c6801f 0x6617781be802b 0x2c240db84c901e1 0x1c9c4b5872281e3)) (q (w 0x9cc509412d801e 0xa4c22c876e836f 0x41c3518188837f 0x21a041c6210106) (w 0x3dc3ee410787d6 0x93410886348387 0x1cc0bd80c6838b 0x7262c5858e82f7))) (q (q (w 0x5da055c4f90155 0x1b1c06a877701b6 0x18b206ac2ff063e 0x5de32780db82be) (w 0x2d20e7c4e11115 0x1ce407840b58b66 0x3c63d287a30d1a 0x1f520e8c5010d2d)) (q (w 0x57c4b241d389c2 0x150c55b41d78ca2 0xcc2b385630b2e 0xe143ad83c3071a) (w 0x1d841c689a08067 0x79c2ed802f0a86 0xe1401984290052 0x16dc3fe402f8946))))) (q (q (q (q (w 0x4660be81188067 0x2cc41f084f9023d 0x11e431a88eb0a4a 0x1a3449288e30e7a) (w 0x2a4c44b417d8d0a 0x80205ec0bd001a 0x3c19641d9801e 0x776007826c83b7)) (q (w 0x25320efc00f0741 0x3c25e41e1801e 0x23e007808e83c7 0x732082c00f0209) (w 0x3c4b541cd801e 0x3e007819a83cb 0x2bfa0a5c3970295 0x57e4d5885902be))) (q (q (w 0x57c0eb800d0ad5 0x2d3a0afc0bd07da 0x188c4e684f301de 0x6fc38c419b91b6) (w 0x6fe002803b12ba 0x24020ebc0f9071d 0x34454819b0d8a 0x66e145860f0056)) (q (w 0x2a4c4458c5910a9 0x26ac03e860f0336 0x2bfa0cdc15f017a 0x2f40af83350302) (w 0x210c063415f8336 0x313c42c419b8026 0x57c2e680e11356 0x229405ec3ed017a)))) (q (q (q (w 0x556121815482bf 0xaa20f4c7391599 0x4147807f041a 0x2a54349867b0236) (w 0xc245fc8acd09b6 0xb8c25a84fd09ba 0x26940988a9f11e2 0x19d434c88f70e72)) (q (w 0x26cc3cb878b0f2a 0x227444f886b1146 0x2f426e83090056 0x2f444c80d702be) (w 0x12b432880da8003 0x215c0598aee80ff 0x40af80bd01af 0x1bc00e400187da))) (q (q (w 0x12a411240db80e6 0x405e885702ee 0x13640a8413182be 0x4c444f886b01aa) (w 0xcf206ac0bd1112 0x17fc18f80810dc2 0x226432684a9142a 0x57c17f800101aa)) (q (w 0x20605e88890262 0x309a06ac0e110ad 0x222400088570166 0x226a059c15f017a) (w 0x2f44448001006e 0x290208cc0810232 0x12a40af80010302 0x226404080b3066a))))))) (q (q (q (q (q (q (w 0x2f40af88890232 0x1b3c1e040019526 0x2ce13b868e8103 0x2f62dc84f90c85) (w 0x123c1e0846701b5 0x128419c8029012a 0x72a04ac3970c22 0x1f7208cc3390052)) (q (w 0x4c642e88a90096 0x5a0a8c00d1129 0x5e253801b00b6 0x298c09080d30371) (w 0x1de447b86450c8e 0x6e30c87810ece 0x5a02dc27716fd 0x21340f0401782b6))) (q (q (w 0x62ee800081a7 0x48642a804b0fa9 0x57e15285a31739 0x215a0bbc1451335) (w 0x215a04ac85d012a 0xe5c06941818142 0x34e28584a10672 0x24c0c784671939)) (q (w 0x2e20c7c4a10c22 0x133c1ad41cb8462 0x40db41ef89be 0x7320f8c1d9036f) (w 0x15241c084a703ce 0x175404941cd8002 0xefa0f3c00d04d6 0x14424e839900de)))) (q (q (q (w 0x6420fbc0010702 0x1341df41918002 0x127c1c080510732 0x228a026c0010c1e) (w 0x3720fcc03703ee 0x1efc0fb8597113e 0x407480050b66 0x7f40fb89c283fb)) (q (w 0x40fc80e90a9a 0x5460a888a283ef 0xc20fccb110d0d 0x251a0fbc00103ee) (w 0x4e61288bb70272 0x1f208fc3e5023d 0xc0c141fd806e 0x18d45c481c516da))) (q (q (w 0x2e9c26d84dd099a 0x1dec47180050a9a 0x1e0c39c877911ee 0x22a20c1c1fd0c36) (w 0x2a7a0ffc4c1001a 0x1f64028849d17ce 0x7fc00680011152 0x186c3bc88f70306)) (q (w 0x1be40eb405183fa 0x10442fa81ed058e 0x3742ba85710b42 0x5242d983270652) (w 0x1444f889d034e 0x23dc4c687850db6 0x7f4028861b0ef2 0x7f42e681e680a3))))) (q (q (q (q (w 0x18ec2af418380a2 0x17341c081cd1132 0x7f430d877b11c6 0x7dc09380510a92) (w 0x1460fb81270306 0xc20b9c59f02e5 0x134018c00100a2 0x1ecc2f1819a809b)) (q (w 0x2ae42b083871506 0x644158862d0bfa 0xc401580e901d6 0xdc05840518002) (w 0xc4026833500a2 0x3a028c0310956 0x12ac0008031030e 0x14401b804d10ae))) (q (q (w 0x236c538400f8062 0x93400c86348063 0x68c05340198002 0x17140f88010806f) (w 0x47a026ca8918ae 0x2e9c28f852509ea 0x84447b873900a3 0x9340dc87790f06)) (q (w 0x13742e6854d0c32 0x2e2404d40a7800a 0x1e0c26e81e88137 0x145c32a86190536) (w 0x2c60008163112a 0x303c00d845d000d 0x271435a80031652 0x7145e1859f09ea)))) (q (q (q (w 0x153405e84dd0372 0x238c3c286db1122 0x18743bc88f70ef6 0x14053800f112a) (w 0x1426e809a800f 0x6e30c877b11c6 0x29140524007800e 0x26e000892511c6)) (q (w 0x261c06f843305c9 0x1e741198b5b0b1e 0x13e404d86e10e66 0xbd418184f7164a) (w 0x3a41d5831f05de 0xa5436840a58002 0x14431a40a7845e 0x58439e87970f4a))) (q (q (w 0x29a028c3ab0606 0x29444b40a78002 0x2ca05ec8c9001e 0xb8405b811b00ce) (w 0x4bc4b78c2d1892 0x13e45bb83e707c2 0x135c131851f0a4a 0x2ce18f866f164a)) (q (w 0x1a344c88b290d55 0x1cf465686e90db6 0xc7c46480bd0166 0x2ce007889709ae) (w 0x6ec57b80bf02a9 0xa5c03780db1206 0x4c0bd8b450a92 0x58c3358a27018e)))))) (q (q (q (q (q (w 0x3c44b80e9028a 0xc2c58940b78002 0x2f626b868502fa 0x16ac008803903b1) (w 0x5fc49489ef0b52 0x124228843f04e2 0x17c3e2827f02ae 0x219427581131852)) (q (w 0x1444b80d90166 0x3c28b8007119a 0x153407e80b7017a 0x2cc43284d7119a) (w 0x225c06c88a5000a 0x19da01cc007001e 0x952059c10d02d2 0x94584865f0e36))) (q (q (w 0x3cc07c806b195a 0x9626b810d0226 0x1b9c39e8b0904a9 0x96012868b0d1a) (w 0x24ac012842b0155 0xc7c59280d909ae 0x2324007889710ca 0xa542cb854a804b)) (q (w 0x197c1b881930ace 0x2b34399892511c6 0x58c00a84d70f8a 0x4074800f112e) (w 0xe40038005004a 0x13f407888d2804b 0xdf45a2812c80d7 0x2ae0008563056a)))) (q (q (q (w 0x2324007806b112d 0x2e4426d836080d7 0x15e439c8ca90cbe 0x1b8c37388f7124a) (w 0x8cc59286df0dc2 0x2aa05bc25f063e 0x18043038609018a 0x1cc2055c0010b9a)) (q (w 0x1be426d838f12e6 0x3e413b80091416 0x245c05984f901e6 0xc7446185b3034e) (w 0x225c26b88c9003e 0x317c4614009801e 0x53418980910126 0xd92048c5cd029e))) (q (q (w 0xf7c65685b9155a 0x2d1450b8b0f0d12 0x37e26b88c909e6 0x2bdc07680bf0121) (w 0x1f1405580090446 0x135c03587e500aa 0x4007889701b2 0x24608e801c8013)) (q (w 0xd640a981dd011a 0x65c11f81db15ee 0x23c0ab8009032a 0x1ac3f280550f8a) (w 0x3c44b80d909ae 0xbbc05d40098002 0x145c32a80df0012 0x135c03587e50b9a))))) (q (q (q (q (w 0x232406c80b710ca 0x142a6800f112e 0x22940038039004a 0x3c3de4007800e) (w 0x135444f80a48013 0x38400480eb15fe 0x23e40e440258002 0xe626a80511712)) (q (w 0x15340708009004a 0x3ac57f8856804b 0x27fc01b40518002 0x2cc08980ef00be) (w 0x13542a680d9017a 0x183c25280890f9e 0x21740048051034e 0x215c070802b004a))) (q (q (w 0x29a004c0e1004a 0x14004402585de 0x941d54009800e 0x4075875e804b) (w 0x22542a6807d0072 0x1c0048005001e 0x407480a68013 0x3c0808316806f)) (q (w 0x457f80eb0c26 0x2bfc08080ea8073 0x32a405640518002 0x23dc2bc87391652) (w 0x1b7c37186e711b6 0x97c18f8233164a 0x3ac01c8051019e 0xe6000861315fe)))) (q (q (q (w 0x2401c800f1111 0x92028c007000a 0x3a4075805109aa 0x72012c001000e) (w 0x92028c06d00e2 0xe444e80090202 0x24003802b000a 0xe60c6801c804b)) (q (w 0x3c0c38aff1111 0x15600788550002 0xbbc3dc8435027d 0x3a442b8037002a) (w 0x40758aff09aa 0x1c004802500aa 0x2bfc0c3865a806f 0x42e6851702b2))) (q (q (w 0x25f450c803e80d7 0x13d414280e30c6a 0xc9c194891709f2 0x16cc44f8a5301b2) (w 0x1ac44e84d5034e 0x1401b80550056 0x1e0128009000e 0x862004c001030d)) (q (w 0x411740258002 0xfe00080e6806f 0x61202ac0010189 0x40cb406b8002) (w 0x1c6000829480db 0x4aa044c0010cd1 0x4151408d8002 0x29e00082a6814b)))))))) (q (q (q (q (q (q (q (w 0x622055c0010561 0x415a40ad8002 0x2de00082f08167 0x23a05dc001061d) (w 0x4082408f8002 0x2fe00080ea817b 0x58a062c00101d1 0x406640cf8002)) (q (w 0x37e0008166819b 0x342071c0010251 0x40ce40d18002 0x3a6000853c81cf) (w 0x27a000c0010105 0xa440644083824a 0x6b42088b710bee 0x69c0fa831f137e))) (q (q (w 0x238c3c286db0dd2 0x185c3bc88f70ef6 0x32600480bc813f 0x3ae0558a511571) (w 0x21a078c94308e5 0x11e42fb83eb02ca 0x2a840dc81c516da 0x1b6c3c080d909c2)) (q (w 0x1dec47189250f0a 0x21e30c8779131a 0x17dc148800104f1 0x21a079c2c30592) (w 0x3c003888b0a9a 0x2ec2a4804c810f 0x21c4548611133e 0x1c44c8007115e)))) (q (q (q (w 0x233c4a98664809b 0x30c44454087863e 0x183c05b8859001e 0x1c457804d1162) (w 0x62026c0071132 0x23dc2c5818b03de 0x303c374892511c6 0x18643c2877b0ef2)) (q (w 0x1c002800f004e 0x30c444b4019863e 0x313c0078019016f 0x162082c0c5009a) (w 0x2fbc0ec85a9036e 0x2ec4cf861102e2 0x16606288c30a92 0x162c5b8809f0271))) (q (q (w 0x303c37488e311ee 0x18643c2877b0ef2 0x14007854d004e 0x3c05b8105063e) (w 0x3ca013c04d189e 0x1b6c2c581a7035a 0x238c5b889250d62 0x104c3c286e90ef6)) (q (w 0x18643bc88f7128e 0x222204fc31f181e 0x9e013800f1862 0x5dc0cd82450025) (w 0x2cda009c0cf028a 0x2f406387d500be 0x3c42a80cf028a 0xbbc04d40bb818a))))) (q (q (q (q (w 0x162c1ad409b849a 0x33c05e40c7981e 0x104c0e58a66817b 0x3ce3238c0f018e) (w 0x31404dc4e10135 0x1e1434680bb0ef6 0x2ee02680270c32 0x1642b4844d0025)) (q (w 0x9c06280bb10ca 0x172009c04d189e 0x23dc32382c90e86 0x1de43c286db034e) (w 0x11e40e2810680b3 0x48406c84e10372 0xc9c194892511c6 0x185c02c877b0106))) (q (q (w 0x176250800f0a9a 0x1744478cc70261 0x13400385cf001e 0xa0a02ec013004e) (w 0x57404040bb8286 0x1d2408487c500be 0x299c36c868b01b2 0x230c3f281a701ee)) (q (w 0x173c22684a10096 0x194c627800f112e 0x174009802710ca 0x602009c04d189e) (w 0x384452405d801e 0x9c009885700ba 0x30c444a4013809a 0x642013c00f0026)))) (q (q (q (w 0x1f2026c60f0946 0x2bfa009c013004e 0x1764588027817e 0x22a2040c9db0025) (w 0x4160cf81a71252 0x103c2f980f10505 0x188c0e085711826 0x299c000898d0b66)) (q (w 0x1dea000c1a71566 0x222c078c6190136 0x1740628007001e 0x164c05d405d800e) (w 0xf2c202884b0c86 0x2a240498a670b62 0x152447b85cd020a 0x1dec49280011152))) (q (q (w 0x1de43c286db0d62 0x222c455805d0c32 0x15340028013001e 0x2457f4093800e) (w 0xac454810110b2 0x4c02e80931162 0x1760038899000e 0x165c17780710ac1)) (q (w 0x2152038c6350c72 0x91a049c00f0136 0x4440de80db01f6 0x131c0e9826702b6) (w 0x24c067801500e2 0x2f9430b877b11c6 0x174009800f0b66 0x223a049c0c50032)))))) (q (q (q (q (q (w 0x314007809301e2 0x12441d48ab88127 0x1cc06d8af7031a 0x13cc3f282670222) (w 0x12844788a9f0656 0x3146188865019e 0x4c00788971186 0x1ce049805d009a)) (q (w 0x1cc3ce88e300e1 0x30c443280cf09c2 0x3140078093112e 0x17340c7805d009a) (w 0x204026c05d0026 0x69c1958a5280e3 0x1c419d831680e7 0x134007825f0202))) (q (q (w 0x27ac31340718026 0x6942fb8293101e 0x22f40e18347058a 0x4540a48501111e) (w 0x3c2a681370656 0x1e1434686db000a 0x4c30d877b124a 0x198c0184081809a)) (q (w 0x3940d387e10942 0x24e4c6888f159e 0x204dc0450061 0x28a05dc1a70266) (w 0x28e60789ad0b72 0x330423c802d0b0d 0x13840b9831b0146 0x24c05d88bd01b2)))) (q (q (q (w 0x1c002800f0a9a 0x1ac434686db0b9a 0x1dec47189250f0a 0x13430d87790102) (w 0x189a003c01300ba 0x27ac2fb81a5101e 0x2d445338b290a02 0x2494195811501ee)) (q (w 0x1740c78006805b 0x225a003c0130b9a 0x230a040c8550dca 0x15d2049c85d0dca) (w 0x263431180310332 0x5d403b40318b66 0x11da03bc5ff038e 0x19c1bc866708b2))) (q (q (w 0x7c01c406380c6 0x1c6403180ad00ee 0x1bfc35180310d52 0x19842cb859f0dea) (w 0x2dbc31a86bb0d72 0xca419380050a9a 0x128446481a714a6 0x138406c82670a16)) (q (w 0x1342d980730fca 0x1c400380810026 0x11200fc00f00ba 0x7c3c58a35131a) (w 0x69c3f284a10a16 0x1c00985b300e6 0x1bba00fc04d00ba 0x5ac2278051015e))))) (q (q (q (q (w 0x159c1278a770c0a 0x1b41c2802f0166 0x142c133818d003a 0x183c25186e50f9e) (w 0x17342d98073003e 0x1740388013009a 0x7c0c78092803f 0x1c402e80130b9a)) (q (w 0x263404d4007800e 0x3c00c8180803f 0x66062800700ba 0x2fc0c885fd01d5) (w 0x1c452402f818a 0x12b401740198032 0x17400985cd0032 0x3c0c089db0033))) (q (q (w 0xbe003805d0026 0x215432880090c59 0x225c18b84ad0202 0x5044524009801e) (w 0x644208008801f 0x26017801300ba 0x35c003802f1149 0x1e004800700ba)) (q (w 0x72004c2070f89 0x4e053849d16a6 0x31d413280650225 0x198407c82770d7e) (w 0x81417980410d6e 0x8cc19e89870392 0x1de4374868d11ee 0x179a00cc31f0f0a)))) (q (q (q (w 0x168c0018c0f0b62 0x7140dc84290b2e 0x2e9c26e84cd17f2 0x1dec471885f0cb2) (w 0x1e0c39c877911ee 0x1c432885b0c32 0xbe002857710c6 0xbc458812710b1)) (q (w 0x15dc09388b0805f 0x217c229885a8073 0xe44328617000e 0x45a017c02f000a) (w 0x1bc0b78039819e 0xfc6678b148083 0x25c3ee404580aa 0x168c33f86bd0d72))) (q (q (w 0x13d427c830b05f2 0x6e43ed87df09e6 0x13746668bc3049a 0x72026c005000e) (w 0x127411c8045808a 0x136026845f014e 0x165c028c0030565 0x2e9c266842907ca)) (q (w 0x13745fc81b9038a 0x1e0c47188f70e72 0x18640a2877b0ef2 0x22444338ccd0162) (w 0xe2026c02f009a 0x114c59b88af00be 0x22ac4378a67033e 0x18643c2868d0db6))))))) (q (q (q (q (q (q (w 0x10a02ec007114e 0x12740378b5315e2 0x15401f80e680c7 0x29c24e8063003a) (w 0x1f6422988af08be 0x18643bd88e300ba 0x229c445886f1156 0x1c01780cf009a)) (q (w 0x1360038089003b 0x1994279867f1151 0x1b6c445832b11a6 0x185c3bc88f70f0a) (w 0x1a419f8c7280ab 0x1245a987bb0086 0x22bc022849d08be 0x21bc053849d08a6))) (q (q (w 0x229c30b845f1156 0x222c02a87d9000e 0x7600e804d005e 0xe603781790071) (w 0x37c0b8809103b1 0x184401b80cd01c6 0x126407d80ec806f 0x10e3038605011a)) (q (w 0x116185807b0269 0xfca00dc01b0039 0xa442fa877b0e8e 0x234c27f850116a2) (w 0x1de447b86450462 0x1e1436d8a670656 0x16c35b40498c32 0x2ef422b80c70652)))) (q (q (q (w 0x13845508b6d0616 0x229c3a380d90efa 0x238c49288ab10de 0x18643bc88f70ef6) (w 0x1c00e801b198e 0x15440d086b88037 0x275a00ec5f70cce 0x142026c37513ee)) (q (w 0x7140a285970b46 0x133421488a30c6a 0x2fe422984dd174e 0x2264044889f10d6) (w 0x1de447b877b11c6 0x226c30c87830e72 0x6e003802f0036 0x4c0f289751689))) (q (q (w 0x292009c0a70fce 0x2bdc009803f199e 0x3f422f80a7093a 0x18408540139162) (w 0x11440df82770f8a 0x17ac35c86b7177a 0xc9c194868d124a 0x165c2d285b10be6)) (q (w 0x1a2427b873d0e66 0x221450b88e9161e 0x1c26e88bb1192 0x10408183bc807f) (w 0x2c03783990072 0x27f2005c007028a 0xe62d183210be6 0xe5c6288043006d))))) (q (q (q (q (w 0x16fc2d888c30c22 0x221400186970c8a 0x1ac2aa40379192 0x151403c87450b2e) (w 0x2e409a87910bd6 0x7ac17c8b6d0b62 0x11400180370c8a 0xe45058b770d4a)) (q (w 0x232444284290016 0x137407e80cf1176 0xfc27c84f509e6 0x23340a2889701b2) (w 0xf44c44039800e 0xc2c17c8925006e 0x4fc1b983750e66 0x232401c888316b6))) (q (q (w 0x137407e80cf1176 0xfc27c84f509e6 0x23340a2889701b2 0x6ac1654037800e) (w 0x9dc2fb86970006 0x26245b68a0b0616 0x1d1c5898bbd1542 0x1e7436d892511c6)) (q (w 0x13e427a84dd0f4a 0x168c511865e8073 0xda01ec4dd06e6 0x36401f88bb0072) (w 0x23244668145112e 0x4ea01bc007110a 0x2ddc04e80790d0a 0xbbc09f81351626)))) (q (q (q (w 0x13d427c8a0b006e 0x5144648885007e 0x225c01e80d9119a 0x22c400980071176) (w 0x1f140f487948027 0x3f426e808f14f6 0x22ec00985cd0caa 0x22400380cf1162)) (q (w 0xbc00d88a51162 0x2640234013800e 0x17bc00585f101be 0x33c03a8451002a) (w 0x9c009400b828a 0x30a00dca5f002b 0x9c44c402f89ba 0x4c070801b0026))) (q (q (w 0x3c435802e8037 0x1c44f889b0c26 0x4c00a88990036 0x1c00dc089002b) (w 0x2ecc2d18052805f 0x3d41d5808714a6 0xde0d3831f060a 0x22a4455886f114e)) (q (w 0xbc42c80130056 0x4c0708007002a 0x131c0f181ce8073 0x166427983db14f6) (w 0x229c45485b3143a 0x4c0158039005e 0x2262009c007002a 0x4e00380130036)))))) (q (q (q (q (q (w 0x22ea00ac85f08a5 0x34009401b989e 0x21cc04f8018805f 0x226c017888d0c32) (w 0x232c3224019800e 0x1f6c041832b028a 0x6442d86530096 0x23dc45c84a1089a)) (q (w 0x4c44d86190ef2 0x13cc4694019800e 0x270419580f28073 0x441b887db07be) (w 0xce45fe81b30096 0x21cc28b84a1089a 0xbc446877b124a 0x64459812710b6))) (q (q (w 0x1e1436d877911ee 0x22e444d80130c32 0x22e4009801b000e 0x2a82008c0071136) (w 0x2fc316401988aa 0xf60af86968037 0x34201fc44d02ed 0x223a012c02503e6)) (q (w 0x13cc01f85d700b2 0xcac5f281150b62 0x1284006812110aa 0x162c02440418026) (w 0x6e2021c00517ca 0x194c27081451632 0x217c0d840458026 0x13845508b6d08ae)))) (q (q (q (w 0x11404a85450fe6 0x23dc4c688e3124a 0x1d1c009844d0ef2 0x72022c6170ef6) (w 0x6e46608479038a 0x2a845b6831b009a 0x1e1434680d909c2 0x1dec47188d5124a)) (q (w 0x1430b8041008a 0x217c02587de803b 0x4c0208043003a 0x760088617024e) (w 0xa443f9803d0e21 0x140427f82310bea 0x45453382ed0b16 0x1e1436d800517ca))) (q (q (w 0x185c3bd88e311aa 0x13c19e403d8022 0xc7c30b87850dd2 0x1f5a020c01d10ae) (w 0x2843298017007a 0x5e00e80130082 0x5c0a8805700f9 0x21c411e40178026)) (q (w 0x2da00ecb7903be 0x21201ec013001a 0xe5c27988c3006a 0x246462083df071a) (w 0x16c43e282a10b5e 0xfc00580251812 0x12844648005028a 0x225c32984e1089a))))) (q (q (q (q (w 0x12c3f2832b001a 0x7ea005c0070026 0x16c43e2815d036a 0x1d443458b050e92) (w 0x113433286d70db2 0x3444b865301b2 0x9602587e501ee 0x13cc3e285790109)) (q (w 0x741ef813d0212 0x8406583fb00be 0x94049814b072e 0x138407b832b0016) (w 0x219402580d90fca 0x12842268897007a 0x23240028013001a 0x8c40e8400b800e))) (q (q (w 0x2ec427184d10b4a 0xeac07a81f90b1a 0x42010c315060a 0x4c62780170016) (w 0xcac07b80208017 0x138c26883508043 0xc7c1d5858d1762 0x23240098517060a)) (q (w 0x8406a4025910a 0x227c43580110fae 0xd60058017114a 0x215c0278c2f1111) (w 0x193400d80bd0952 0x145c01b401b8026 0x32442b40378026 0x4401a801b006e)))) (q (q (q (w 0x2294007889f10d6 0x2e0058013002e 0x231444080210021 0x5c46686e510c6) (w 0x1f8c00588a30026 0x26a414140118016 0x16345d884e309a2 0x4c28b831f0756)) (q (w 0x218c4628881060a 0xac45180130dca 0x4409b8017119a 0x22cc080800b8016) (w 0x205c0054011800e 0x140108024802f 0x49c00388bb1192 0x8620380328037))) (q (q (w 0x42012c0270035 0x6c0158025002e 0x8c0748b988023 0x19845cf86a300d6) (w 0xbd4181869711aa 0x12c42dd85b90ef6 0x303c0dc86171212 0x227c43588a5135a)) (q (w 0x226c0058599063e 0x8200bc0070022 0x3fc05a825b05ea 0x15143568337171e) (w 0x5c015889d0b66 0x227c44d800b0b32 0x5e003831f0022 0x97c224895b001d))))))))) (q (q (q (q (q (w 0x4444d800b002e 0x2ce40054011800e 0x216c42f82ce802f 0x6e003800b0b66) (w 0xb0401d8cab021d 0xc427080d9035e 0x1ae437d802f111a 0x3742c883290b42)) (q (w 0x1e143468149116a 0x1de447b877b124a 0x1400585b30c2e 0xaf40544021800e) (w 0x93c0ba816d0156 0x5c55f8c0d05de 0x842cc854514f2 0x26343b3801b019e))) (q (q (w 0x1de43c088d511c6 0x52418986170ef6 0x1400580110026 0x1f6c01c801c802f) (w 0x128406981190296 0x1de447b80070026 0x1c00b88b30c32 0x5c060800a802f)) (q (w 0xdc40a3401b800a 0x4c00d808b1122 0x23542cc81b9098e 0x2c00b86170ef6) (w 0x2c2cc81b909c2 0x126c00f4017802e 0x40d384f3111a 0x1de428b85b30c46)))) (q (q (q (w 0x24943c286b10db6 0x22d4005861b0ef6 0x2de2000c0070026 0x223401681230032) (w 0x1a3436d84a1001a 0x186c3bd89250f0a 0x44598013116a 0x600b8005000e)) (q (w 0x186c00280110029 0x1422940158016 0x5e000800b0c36 0x10a43ef815b118d) (w 0x5c2c58b4b17ca 0x453d84c7002a 0x1dec3c088e30ece 0x600580130c36))) (q (q (w 0x216a00ac4e10101 0x5e00388bb0dca 0x66008802710c9 0x6e0ea85910065) (w 0x56009802f0029 0x1d143b38b7d0035 0x1e443c9898d11ee 0x5453d897f0f16)) (q (w 0x15142d986e51192 0x2c0098011002e 0x13cc2708bb4802b 0x2040a587e5003a) (w 0x128400680d30232 0x4c37280170016 0x400c80150126 0xa00ac0130022))))) (q (q (q (w 0x2ea43b084e315aa 0x1d940d4898d14f6 0x69c50e8a3707b6 0x24c001c5b318be) (w 0x1442f88650056 0x2c00980170b32 0x2c2cc80028033 0x67c1bf80088007)) (q (w 0x7844638ca109de 0x1f9448685b10a16 0x128428b8bb50c86 0xce40148397001a) (w 0x1e2c47b87970d62 0x2c009801714f6 0xdc447383ba8013 0x124422a80ef08ee))) (q (q (w 0x36400484f316f2 0x1e5c3c8868d126a 0x20401484e114f6 0x12840068339072e) (w 0x232400180930016 0x1400b80190dca 0x4400080150026 0x227c43580c08003)) (q (w 0x1c00580011136 0x3c001807e800b 0x227c42b8005114a 0x4c000886b1136) (w 0x70022 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h43 h44 h52 h58 h59 h62 h63 h64 h100 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687981 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u43 43),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4095,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1229,(R Z2164 u122 122),Z3399⟩,⟨(R (R Z561 u76 76) u91 91),(R u14 Z1514 14),(R u63 Z2402 63),Z3661⟩,⟨Z901,(R u100 Z1752 100),(R Z2644 u116 116),Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),(R u101 Z1998 101),Z3085⟩,⟨⟨(R Z375 u16 16),(R Z4128 u43 43),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1305,(R u100 Z2254 100),Z3467⟩,⟨Z660,Z1561,(R (R Z2459 u16 16) u64 64),Z3713⟩,⟨(R u27 Z941 27),Z1811,(R u62 Z2768 62),Z3884⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4040 u43 43),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),Z2045,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u27 Z1358 27),(R u101 Z2317 101),Z3546⟩,⟨(R Z747 u16 16),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2487,Z3775⟩,⟨Z992,(R (R u100 Z1869 100) u116 116),Z2829,Z3913⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4074,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1201,(R u121 Z2096 121),Z3319⟩,⟨(R u14 Z476 14),(R u21 Z1455 21),(R u62 (R u14 Z2348 14) 62),Z3615⟩,⟨(R (R Z829 u76 76) u78 78),(R u37 (R u1 Z1666 1) 37),(R (R Z2589 u116 116) u122 122),Z3826⟩,⟨(R Z1039 u116 116),(R u37 Z1906 37),Z2899,Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨⟨(R Z323 u5 5),(R Z4114 u43 43),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1235,(R Z2169 u122 122),Z3436⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u62 (R u14 Z1519 14) 62),Z2413,Z3668⟩,⟨Z908,Z1758,(R u37 (R u21 Z2710 21) 37),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4024 u43 43),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1132 21),Z2011,(R Z3101 u122 122)⟩,⟨⟨Z402,Z4134,Z402,Z402⟩,(R Z1313 u58 58),Z2261,Z3508⟩,⟨(R u14 Z677 14),(R u63 (R u27 Z1571 27) 63),Z2465,Z3752⟩,⟨Z946,(R u100 Z1848 100),Z2791,Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u100 Z2050 100),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2330,Z3566⟩,⟨Z763,Z1644,(R u121 Z2516 121),Z3783⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),(R Z2856 u127 127),Z3962⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4082,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1213,(R u121 Z2109 121),Z3327⟩,⟨Z505,(R u85 Z1487 85),(R Z2376 u126 126),Z3619⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),Z2594,Z3830⟩,⟨(R u21 Z1049 21),(R u37 Z1910 37),(R Z2907 u116 116),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u121 Z3039 121)⟩,⟨⟨Z335,Z4118,Z335,Z335⟩,(R u57 (R u27 Z1248 27) 57),Z2218,Z3446⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z1550 u78 78) u126 126),Z2426,Z3690⟩,⟨Z924,(R u100 Z1796 100),(R u101 (R u85 Z2742 85) 101),Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),Z2025,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,Z1328,(R u37 Z2278 37),Z3515⟩,⟨(R (R u14 Z694 14) u16 16),(R (R Z1601 u91 91) u127 127),Z2477,Z3758⟩,⟨Z968,(R u100 Z1855 100),Z2806,Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4065,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,(R u100 Z2056 100),Z3309⟩,⟨(R u14 (R u12 Z460 12) 14),Z1435,(R u62 (R u14 Z2339 14) 62),Z3572⟩,⟨Z774,Z1651,Z2560,Z3789⟩,⟨Z1020,(R u101 Z1892 101),Z2863,Z3967⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4086,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1218,(R (R Z2138 u44 44) u58 58),Z3334⟩,⟨(R u12 Z513 12),Z1501,(R (R Z2381 u78 78) u126 126),Z3635⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨(R u85 Z1061 85),(R u37 Z1915 37),(R Z2911 u116 116),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z352 u69 69),(R Z4124 u43 43),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1280 121),Z2222,Z3458⟩,⟨(R u14 Z622 14),(R u63 Z1557 63),Z2437,Z3707⟩,⟨Z930,(R u100 Z1800 100),(R u62 Z2764 62),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4035,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1154,(R Z2034 u36 36),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4144,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3524⟩,⟨Z740,(R (R Z1627 u16 16) u28 28),Z2483,Z3762⟩,⟨(R Z983 u91 91),(R (R u100 Z1865 100) u116 116),(R u63 Z2814 63),(R Z3908 u43 43)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1195,(R u57 Z2074 57),(R (R Z3313 u126 126) u127 127)⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R Z1445 u76 76) u91 91),(R u62 Z2343 62),Z3578⟩,⟨Z812,Z1656,(R Z2566 u58 58),Z3820⟩,⟨Z1029,(R u101 Z1898 101),(R (R Z2881 u52 52) u64 64),Z3972⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4090,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1223,(R (R Z2143 u44 44) u58 58),Z3351⟩,⟨(R u27 (R u12 Z520 12) 27),(R u62 (R u14 Z1510 14) 62),(R u63 Z2390 63),Z3644⟩,⟨Z896,(R Z1735 u36 36),Z2639,Z3858⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3999,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨⟨Z300,Z4096,Z300,Z300⟩,Z1230,(R Z2166 u122 122),Z3432⟩,⟨(R (R Z562 u76 76) u91 91),(R u62 Z1515 62),(R Z2404 u43 43),Z3663⟩,⟨Z903,(R u100 Z1753 100),(R Z2645 u116 116),Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u101 Z1999 101),Z3097⟩,⟨⟨(R Z377 u16 16),(R Z4129 u43 43),(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1310 u28 28) u58 58),Z2255,Z3488⟩,⟨(R (R Z665 u69 69) u78 78),(R u63 Z1562 63),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3715⟩,⟨Z943,Z1817,(R u62 Z2770 62),Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),Z2046,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2320 101),Z3551⟩,⟨(R Z749 u16 16),Z1637,Z2488,Z3776⟩,⟨Z995,(R (R u100 Z1870 100) u116 116),Z2838,Z3914⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4075,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1202,(R u121 Z2100 121),Z3321⟩,⟨(R u14 Z477 14),(R u21 Z1461 21),(R u62 (R u14 Z2349 14) 62),Z3616⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),(R (R Z2591 u116 116) u122 122),Z3827⟩,⟨(R Z1040 u116 116),(R u37 Z1907 37),Z2900,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z326 u5 5),Z4115,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 (R u27 Z1239 27) 57),Z2213,Z3437⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u62 (R u14 Z1520 14) 62),Z2415,Z3670⟩,⟨Z920,Z1763,(R u37 (R u21 Z2716 21) 37),Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),Z2019,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R (R Z1314 u28 28) u58 58),(R u100 Z2263 100),Z3509⟩,⟨(R u14 Z681 14),(R u63 (R u27 Z1572 27) 63),Z2469,Z3753⟩,⟨(R u27 Z953 27),(R u100 Z1849 100),Z2792,Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),Z2051,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R u27 Z1367 27) u59 59),(R u62 Z2332 62),Z3568⟩,⟨Z771,Z1647,Z2537,Z3784⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1889 101),(R Z2858 u127 127),Z3963⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4083 u43 43),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1215,Z2117,Z3328⟩,⟨(R (R Z506 u76 76) u78 78),(R u85 Z1490 85),(R (R Z2378 u78 78) u126 126),Z3620⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),Z2607,Z3831⟩,⟨(R u21 Z1050 21),(R u37 Z1911 37),(R Z2908 u116 116),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u37 Z1972 37),Z3052⟩,⟨⟨Z336,Z4119,Z336,Z336⟩,(R u57 (R u27 Z1251 27) 57),Z2219,Z3449⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1553,(R Z2429 u127 127),Z3691⟩,⟨Z925,(R u100 Z1797 100),(R u101 (R u85 Z2745 85) 101),Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1143 21),Z2026,(R u62 Z3178 62)⟩,⟨⟨(R u1 Z408 1),Z4141,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1336 u122 122),(R u37 Z2287 37),Z3517⟩,⟨(R (R u14 Z695 14) u16 16),(R (R Z1605 u91 91) u127 127),Z2480,Z3759⟩,⟨Z969,(R u100 Z1857 100),(R u63 Z2811 63),Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4066,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,Z2057,Z3310⟩,⟨(R u12 Z463 12),Z1438,Z2340,Z3574⟩,⟨Z775,Z1653,(R (R Z2562 u52 52) u58 58),Z3810⟩,⟨Z1023,(R u101 Z1894 101),Z2869,Z3968⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4087,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1219,(R (R Z2140 u44 44) u58 58),Z3337⟩,⟨(R u27 (R u12 Z515 12) 27),(R u14 Z1503 14),Z2382,Z3639⟩,⟨(R u85 (R u65 Z875 65) 85),Z1729,(R (R Z2618 u52 52) u59 59),Z3840⟩,⟨(R u85 Z1062 85),Z1931,(R u57 Z2926 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4011,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z353,(R Z4125 u43 43),Z353,Z353⟩,(R Z1282 u91 91),Z2250,Z3460⟩,⟨(R Z644 u5 5),(R u27 Z1558 27),(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨Z932,(R u100 Z1801 100),Z2765,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R u100 Z2042 100),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1340 u122 122),(R u101 Z2310 101),Z3525⟩,⟨Z742,(R (R Z1628 u28 28) u64 64),Z2484,Z3763⟩,⟨(R Z988 u91 91),(R u100 Z1866 100),(R u63 Z2815 63),Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,(R u57 Z2083 57),(R (R Z3314 u126 126) u127 127)⟩,⟨(R u12 Z473 12),Z1447,(R u14 Z2344 14),Z3579⟩,⟨Z813,Z1657,(R (R Z2567 u52 52) u58 58),Z3823⟩,⟨Z1032,(R u101 Z1901 101),(R (R Z2884 u52 52) u64 64),Z3973⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4091,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1225,Z2148,Z3380⟩,⟨Z551,Z1511,Z2391,Z3645⟩,⟨Z897,(R u100 Z1749 100),(R Z2641 u116 116),Z3859⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),(R u121 Z2935 121),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4000,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1078 21),Z1958,(R u121 Z2942 121)⟩,⟨⟨Z308,Z4097,Z308,Z308⟩,Z1231,(R Z2167 u122 122),Z3433⟩,⟨(R (R Z563 u76 76) u91 91),(R u62 (R u14 Z1516 14) 62),Z2409,Z3665⟩,⟨Z904,(R u100 Z1754 100),Z2646,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R Z379 u16 16),(R Z4130 u43 43),(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1311 u28 28) u58 58),(R u100 Z2257 100),Z3491⟩,⟨(R (R Z666 u69 69) u78 78),(R u63 Z1563 63),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3735⟩,⟨(R u27 Z944 27),(R u100 Z1845 100),(R u62 Z2771 62),Z3886⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1168 85),(R u100 Z2048 100),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2325,Z3563⟩,⟨Z751,Z1639,(R u57 Z2490 57),Z3778⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1875 37),Z2839,Z3915⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4076,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1205,(R u121 Z2102 121),Z3322⟩,⟨(R u14 Z478 14),(R u85 Z1475 85),Z2356,Z3617⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3828⟩,⟨(R Z1041 u116 116),(R u37 Z1908 37),Z2901,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1082 21),(R u37 Z1962 37),(R u121 Z3027 121)⟩,⟨⟨Z331,Z4116,Z331,Z331⟩,(R u57 Z1242 57),Z2215,Z3439⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1527,Z2417,Z3672⟩,⟨Z922,Z1765,(R u37 (R u21 Z2719 21) 37),Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),Z2020,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,Z1316,(R u100 Z2266 100),Z3510⟩,⟨(R u14 Z688 14),Z1582,Z2471,Z3755⟩,⟨(R u27 Z954 27),(R u100 Z1851 100),(R Z2803 u126 126),Z3900⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,(R u100 Z2054 100),Z3307⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,Z1431,(R u14 Z2333 14),Z3569⟩,⟨Z772,Z1649,Z2541,Z3786⟩,⟨Z1016,(R u101 Z1890 101),Z2859,Z3964⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4084 u43 43),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1216,Z2122,Z3331⟩,⟨(R (R Z507 u76 76) u78 78),(R u85 Z1493 85),(R (R Z2379 u78 78) u126 126),Z3632⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),Z2613,Z3832⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),Z2909,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z347 u69 69),Z4120,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u121 Z1268 121),Z2220,Z3454⟩,⟨Z618,(R u27 Z1554 27),(R Z2432 u127 127),Z3694⟩,⟨Z927,(R u100 Z1798 100),(R u101 (R u85 Z2746 85) 101),Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),Z2031,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4142,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1337 u122 122),(R u37 Z2291 37),Z3519⟩,⟨(R (R u14 Z697 14) u16 16),Z1606,Z2481,Z3760⟩,⟨Z972,(R u100 Z1859 100),Z2812,Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,Z2064,(R (R Z3311 u126 126) u127 127)⟩,⟨(R u14 (R u12 Z470 12) 14),(R (R Z1441 u76 76) u91 91),(R u62 Z2341 62),Z3575⟩,⟨Z776,Z1654,(R (R Z2563 u52 52) u58 58),Z3816⟩,⟨Z1026,(R u101 Z1895 101),Z2875,Z3970⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4088,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1221,(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨(R u12 Z517 12),(R u62 Z1504 62),(R u63 Z2385 63),Z3641⟩,⟨Z883,Z1732,(R (R Z2619 u52 52) u59 59),Z3841⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),(R u57 Z2927 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z366,(R Z4126 u43 43),Z366,Z366⟩,Z1288,(R u100 Z2251 100),Z3463⟩,⟨Z656,(R u27 Z1559 27),(R (R Z2457 u16 16) u44 44),Z3710⟩,⟨Z933,Z1808,Z2766,Z3882⟩⟩,⟨⟨⟨Z88,Z4037,Z88,Z88⟩,(R u85 Z1157 85),(R u100 Z2043 100),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1352 27),(R u101 Z2311 101),Z3540⟩,⟨Z743,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2485,Z3764⟩,⟨Z989,(R (R u100 Z1867 100) u116 116),(R u63 Z2823 63),Z3910⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,Z1199,(R Z2086 u43 43),Z3317⟩,⟨(R u12 Z474 12),(R u21 Z1449 21),(R u62 (R u14 Z2345 14) 62),Z3613⟩,⟨Z823,Z1658,Z2586,Z3824⟩,⟨(R Z1037 u116 116),(R u101 (R Z1904 u69 69) 101),(R (R Z2885 u52 52) u64 64),Z3974⟩⟩,⟨⟨⟨(R u14 Z265 14),Z4092,(R u14 Z265 14),(R u14 Z265 14)⟩,Z1226,Z2156,Z3384⟩,⟨Z556,(R u14 Z1512 14),(R u63 Z2392 63),Z3649⟩,⟨Z898,(R u100 Z1750 100),(R Z2642 u116 116),Z3860⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),(R u121 Z2936 121),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4001,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1079 21),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨Z309,Z4098,Z309,Z309⟩,Z1232,(R Z2168 u122 122),Z3434⟩,⟨(R u12 Z567 12),(R u62 Z1518 62),Z2412,Z3666⟩,⟨Z906,Z1755,Z2700,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4023,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1131 21),Z2009,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,(R (R Z1312 u28 28) u58 58),(R u100 Z2260 100),Z3495⟩,⟨(R (R Z669 u69 69) u78 78),(R u63 (R u27 Z1566 27) 63),Z2464,Z3737⟩,⟨(R u27 Z945 27),(R u100 Z1846 100),Z2776,Z3897⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R u100 Z2049 100),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2329,Z3564⟩,⟨Z755,Z1641,Z2511,Z3780⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1879 37),(R Z2853 u127 127),Z3961⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4081,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1206,(R u121 Z2106 121),Z3325⟩,⟨Z495,(R u85 Z1481 85),Z2366,Z3618⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R (R Z2593 u116 116) u122 122),Z3829⟩,⟨(R u21 Z1045 21),(R u37 Z1909 37),(R Z2906 u116 116),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u121 Z3028 121)⟩,⟨⟨Z334,Z4117,Z334,Z334⟩,(R u57 Z1245 57),Z2217,Z3445⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1537,Z2421,Z3689⟩,⟨Z923,(R (R Z1787 u36 36) u43 43),(R u101 (R u85 Z2736 85) 101),Z3875⟩⟩,⟨⟨⟨Z61,Z4027,Z61,Z61⟩,(R u21 Z1141 21),Z2021,(R u121 Z3150 121)⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,Z1317,Z2276,Z3512⟩,⟨(R (R u14 Z693 14) u16 16),Z1587,Z2475,Z3756⟩,⟨(R u27 Z956 27),(R u100 Z1853 100),(R Z2804 u126 126),Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u100 Z2055 100),Z3308⟩,⟨Z459,Z1433,(R u62 Z2335 62),Z3570⟩,⟨Z773,Z1650,Z2551,Z3787⟩,⟨Z1017,(R u101 Z1891 101),Z2862,Z3966⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4085,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1217,Z2135,Z3333⟩,⟨Z512,Z1500,(R (R Z2380 u78 78) u126 126),Z3633⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),(R Z2910 u116 116),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4009,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),(R u101 Z1986 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4121,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),Z2221,Z3456⟩,⟨(R u14 Z621 14),Z1556,Z2435,Z3703⟩,⟨Z929,(R u100 Z1799 100),Z2753,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4031,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1145 21),(R Z2033 u36 36),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1338 u122 122),(R Z2299 u61 61),Z3521⟩,⟨Z724,Z1608,Z2482,Z3761⟩,⟨Z981,(R u100 Z1862 100),Z2813,Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4069 u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,(R u57 Z2070 57),(R (R Z3312 u126 126) u127 127)⟩,⟨(R u14 (R u12 Z471 12) 14),(R (R Z1444 u76 76) u91 91),(R u14 Z2342 14),Z3577⟩,⟨Z811,Z1655,(R (R Z2565 u52 52) u58 58),Z3817⟩,⟨Z1027,(R u101 Z1896 101),(R (R Z2880 u52 52) u64 64),(R Z3971 u43 43)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4089,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1222,(R Z2142 u58 58),Z3341⟩,⟨(R u27 (R u12 Z518 12) 27),(R u62 Z1507 62),Z2386,Z3642⟩,⟨Z894,(R Z1734 u36 36),Z2636,Z3854⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),(R u57 Z2928 57),Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z374 u16 16),(R Z4127 u43 43),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1293,Z2252,Z3465⟩,⟨Z657,(R u63 (R u27 Z1560 27) 63),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3712⟩,⟨Z936,Z1810,(R u62 Z2767 62),Z3883⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4039,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),(R u100 Z2044 100),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1353 27),(R u101 Z2316 101),Z3545⟩,⟨(R Z745 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2486,Z3773⟩,⟨Z990,(R (R u100 Z1868 100) u116 116),(R u63 Z2824 63),Z3912⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,Z1200,(R u121 Z2093 121),Z3318⟩,⟨(R u12 Z475 12),(R u21 Z1452 21),(R u62 Z2346 62),Z3614⟩,⟨(R (R Z824 u76 76) u78 78),Z1659,(R (R Z2588 u116 116) u122 122),Z3825⟩,⟨(R Z1038 u116 116),Z1905,Z2893,Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4093,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1228,Z2161,Z3388⟩,⟨(R (R Z559 u76 76) u91 91),(R u62 Z1513 62),(R u63 Z2398 63),Z3651⟩,⟨Z899,(R u100 Z1751 100),(R Z2643 u116 116),Z3861⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),(R u121 Z2937 121),(R Z3997 u43 43)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
