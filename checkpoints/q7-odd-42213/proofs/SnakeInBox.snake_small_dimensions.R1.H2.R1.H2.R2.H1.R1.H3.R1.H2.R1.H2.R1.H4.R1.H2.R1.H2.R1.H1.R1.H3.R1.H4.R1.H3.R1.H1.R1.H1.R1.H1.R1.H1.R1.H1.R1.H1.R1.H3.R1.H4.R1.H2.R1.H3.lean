import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 990910679573102740) (lf 141304291885304)) (node (lf 95118293082253) (lf 99517816152213) (lf 139103053717709) (lf 3522881)) (node (lf 1237015) (lf 811075) (lf 1612349146651181094) (lf 3424627)) (node (lf 10805813393) (lf 7315496973) (lf 811059) (lf 12080021534))) (node (node (node (lf 4630814725) (lf 138552693194836) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 972895731106496662) (lf 3293453)) (node (lf 1543675923) (lf 101167016493206) (lf 14967038159) (lf 3342667)) (node (lf 14429642899) (lf 125907840311429) (lf 136904835899561) (lf 3506559)) (node (lf 55528088969221) (lf 6375989319) (lf 140754200232120) (lf 1597475))) (node (node (node (lf 1543626759) (lf 15772467302) (lf 1543626759) (lf 1543626759)) (lf 12819226767) (lf 8255152219) (lf 3277083)) (node (lf 46730922074131) (lf 12819325083) (lf 17248788641) (lf 3293533)) (node (lf 101715094446217) (lf 127008023044231) (lf 7315693613) (lf 10939990040)) (node (lf 1368103) (lf 1712209) (lf 8389501021) (lf 16912769148))) (node (node (lf 22541666164741) (lf 97318457409680) (lf 68725718556701) (lf 3195179)) (node (lf 99516339626131) (lf 4228341791) (lf 1603340847750594628) (lf 3506535)) (node (lf 102265051635858) (lf 1679555) (lf 110621361574202983892762670) (lf 10940022812)) (node (lf 1333088032240467976) (lf 14295916691) (lf 141304358985919) (lf 13087703092)))) (node (node (node (node (lf 1597573) (lf 2031683) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 1540282755446358038) (lf 3227907)) (node (lf 1171471) (lf 828761849185206420) (lf 9298154428528259072156) (lf 3211591)) (node (lf 47830836387863) (lf 1859779) (lf 131407277777095) (lf 3375485)) (node (lf 319523) (lf 14027432077) (lf 2056403) (lf 14362001438))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 136903762043093) (lf 3358995)) (node (lf 82814444134824463330082835) (lf 12416622745) (lf 140202699579599) (lf 3424597)) (node (lf 1261021641035644936) (lf 1630279) (lf 136355080077480) (lf 9663922192)) (node (lf 88255274378863047984037892) (lf 7449731087) (lf 8389615707) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 2031723) (lf 9597689991) (lf 9597689991)) (lf 3288719401) (lf 14832853203) (lf 3178789)) (node (lf 29139004497941) (lf 1126004372998078618) (lf 1153043565163249872) (lf 3514795)) (node (lf 7969822190145161576596) (lf 4765294601) (lf 110016824868412175078228012) (lf 13087473688)) (node (lf 10847144907794593103878) (lf 14027448465) (lf 140754468946156) (lf 11274838056))) (node (node (lf 2751602697) (lf 1482931) (lf 12839492372788570325020) (lf 3326251)) (node (lf 99516339658901) (lf 8523341855) (lf 130307766132933) (lf 3211631)) (node (lf 1286173) (lf 1794255) (lf 1076488969238724782) (lf 13087506460)) (node (lf 128104447402121) (lf 8043744303020015894674) (lf 140204578824383) (lf 126455917625396)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 122610110882003) (lf 3318163)) (node (lf 10035389090457605734408) (lf 12416606359) (lf 69825364451359) (lf 3424585)) (node (lf 10256524826167014998022) (lf 6778691653) (lf 1071984270166999238) (lf 3473789)) (node (lf 1368227) (lf 15906611405) (lf 1728691) (lf 1925150))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 136903762043033) (lf 3293463)) (node (lf 10403111059) (lf 16711622809) (lf 14967087265) (lf 3359063)) (node (lf 153933305790472) (lf 5839052807) (lf 1007723) (lf 117657408552976)) (node (lf 125906229469349) (lf 16040730831) (lf 16980599003) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 17046683755) (lf 10134610055) (lf 10134610055)) (lf 401453) (lf 14698569883) (lf 3227943)) (node (lf 46732801155093) (lf 434221) (lf 1153043564894748832) (lf 3424613)) (node (lf 1269787) (lf 180324605132808) (lf 1067481769849749676) (lf 126454038577176)) (node (lf 11745419399) (lf 5839167571) (lf 2089087) (lf 125355600674856))) (node (node (lf 92919001325703) (lf 1466515) (lf 139103053766869) (lf 3506485)) (node (lf 117110136316053) (lf 17114325179) (lf 1062977070778040516) (lf 3408241)) (node (lf 990879889489084556) (lf 1053962173398220994) (lf 202317522370608) (lf 126454307012636)) (node (lf 6789194545579406164104) (lf 1531274456545771540) (lf 1153061709118554302) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 118211661586583) (lf 3449251)) (node (lf 7674638256168252850316) (lf 12819259559) (lf 69825364353055) (lf 3195211)) (node (lf 118207768879251) (lf 55531042021381) (lf 1071983720075411622) (lf 3383707)) (node (lf 29140078370853) (lf 1695823) (lf 141303956054201) (lf 11274616867))) (node (node (node (lf 1006706695) (lf 16644866148) (lf 1006706695) (lf 1006706695)) (lf 11879702671) (lf 16711884953) (lf 3473689)) (node (lf 7748434236364146507923) (lf 136901614182553) (lf 17248805025) (lf 3490135)) (node (lf 101715631349911) (lf 98531217821735768159698950) (lf 2056427) (lf 139647641436176)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 9372081034554964132026) (lf 1925283))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 401425) (lf 68725718605909) (lf 3424553)) (node (lf 83418980840616371454885892) (lf 1024045) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 10404369013426366930962) (lf 745549) (lf 7449927759) (lf 138548666662936)) (node (lf 1384489) (lf 5839151123) (lf 1720444884831944766) (lf 16644374568))) (node (node (lf 92919001391241) (lf 3557187605) (lf 14832803997) (lf 3408193)) (node (lf 117110136283269) (lf 21475344432) (lf 1062977070777794724) (lf 3506545)) (node (lf 10551960982613777399822) (lf 7315529805) (lf 1007715) (lf 139648446742556)) (node (lf 8560118009301034123400) (lf 990910679573217476) (lf 141304359002361) (lf 14362001475))))) (node (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 1761367) (lf 3162371)) (node (lf 112710479126669) (lf 101716973625493) (lf 121510330736797) (lf 3547567)) (node (lf 17044108140563) (lf 1614019) (lf 13208364209366475784230) (lf 3252619)) (node (lf 10805780625) (lf 14027432133) (lf 679987) (lf 548894))) (node (node (node (lf 9463472261) (lf 139652204838996) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 999917878962077846) (lf 3293455)) (node (lf 3422724115) (lf 104465954029718) (lf 17114587351) (lf 3359055)) (node (lf 14429642887) (lf 125908377182341) (lf 136355080093924) (lf 3539327)) (node (lf 55528894341157) (lf 7449731143) (lf 136904768684216) (lf 1597603))) (node (node (node (lf 2617434119) (lf 16644882534) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 6241869851) (lf 3359007)) (node (lf 29139004465171) (lf 16845889723) (lf 17248755921) (lf 3342685)) (node (lf 119309428007061) (lf 963883583311200390) (lf 8389501005) (lf 92369177608216)) (node (lf 56628003282983) (lf 663631) (lf 1711436586065690716) (lf 17046683683))) (node (node (lf 1677795333) (lf 1466419) (lf 12839492372788973043740) (lf 3244331)) (node (lf 117108525670547) (lf 8523341883) (lf 1603340847750594596) (lf 3539303)) (node (lf 119857237680274) (lf 1794253) (lf 140203773452495) (lf 92369446043676)) (node (lf 1333091880732508168) (lf 14698602707) (lf 141304358887647) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 2031811) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 1540278906820018198) (lf 3252619)) (node (lf 9961593105863934074886) (lf 99517749035156) (lf 1826911) (lf 3342663)) (node (lf 47830433718279) (lf 1613893) (lf 128108608413863) (lf 3391869)) (node (lf 417827) (lf 14832738501) (lf 2056371) (lf 15301640222))) (node (node (node (lf 10000375941) (lf 15772336214) (lf 10000375941) (lf 10000375941)) (lf 3288719375) (lf 119311441764505) (lf 3178773)) (node (lf 10134659219) (lf 16711622837) (lf 1144036915530088654) (lf 3473749)) (node (lf 1261021641035644936) (lf 5839118407) (lf 893035) (lf 92368640737296)) (node (lf 88255274414894044026257412) (lf 100949364644900102929432590) (lf 8523833435) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 2031851) (lf 10134560903) (lf 10134560903)) (lf 401455) (lf 16846135515) (lf 3227941)) (node (lf 46731190542357) (lf 483381) (lf 999920078052524192) (lf 3342691)) (node (lf 7969822186296669536392) (lf 5436399625) (lf 139104127590605) (lf 116558433779736)) (node (lf 11745435815) (lf 14027432081) (lf 140754468946140) (lf 13087604776))) (node (node (lf 2751668233) (lf 12550840499) (lf 14832853205) (lf 3522863)) (node (lf 117108525703317) (lf 69823216705567) (lf 130307766132901) (lf 3285391)) (node (lf 51129237069845) (lf 1925327) (lf 1144045712696787118) (lf 116558702215196)) (node (lf 128104984289445) (lf 1744981) (lf 140204578693311) (lf 12080472116)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 401453) (lf 119311441748119) (lf 3326211)) (node (lf 6493974569610265067656) (lf 12819308711) (lf 69825364418639) (lf 3457353)) (node (lf 10256777027746147745798) (lf 5704818693) (lf 1071984270166999206) (lf 3506557)) (node (lf 1466531) (lf 14832738445) (lf 137454121795762) (lf 2031646))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 16711885013) (lf 3375385)) (node (lf 12013723795) (lf 101716973658265) (lf 14967054545) (lf 3408215)) (node (lf 153933305774088) (lf 6912794631) (lf 1941739) (lf 126453501706256)) (node (lf 125905424130181) (lf 14027448463) (lf 16980598971) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 17047576702) (lf 11208417415) (lf 11208417415)) (lf 3288670225) (lf 16846119067) (lf 3309863)) (node (lf 46732801187861) (lf 434205) (lf 1153042465383121056) (lf 3457381)) (node (lf 17044376608787) (lf 180325276237832) (lf 1135037413930401964) (lf 10201423896)) (node (lf 15503581351) (lf 6107603027) (lf 69826438225983) (lf 126455112319016))) (node (node (lf 84122371432581) (lf 12550824083) (lf 121510733455517) (lf 3522869)) (node (lf 99516339626117) (lf 17114325167) (lf 1062977070778040484) (lf 3441009)) (node (lf 990878240020267148) (lf 1679437) (lf 1657385143260282928) (lf 10469859356)) (node (lf 8560118009301034123428) (lf 1531270608053633044) (lf 1153061709118423230) (lf 139650057355316)))) (node (node (node (node (lf 1409392645) (lf 14227955796) (lf 1409392645) (lf 1409392645)) (lf 892973) (lf 122609976533143) (lf 3482023)) (node (lf 7674638256168252850312) (lf 12013854871) (lf 12913288357382577569822) (lf 3244363)) (node (lf 10268893319) (lf 97926681115943859833552900) (lf 136904835916005) (lf 3408255)) (node (lf 55528357437477) (lf 5436465223) (lf 136904835801273) (lf 11275624488))) (node (node (node (lf 1543577607) (lf 138553766936676) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 1117012018962530456) (lf 3490073)) (node (lf 1220629) (lf 1116994424494424216) (lf 14832836817) (lf 3539287)) (node (lf 119307817394327) (lf 127008023109831) (lf 1941613) (lf 85772107743256)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 2072701) (lf 2031651))) (node (node (lf 22541666164743) (lf 97318524493969) (lf 51133398294557) (lf 3457321)) (node (lf 86321931657363) (lf 1024029) (lf 15504023779) (lf 3408231)) (node (lf 102814874558611) (lf 745551) (lf 7449927727) (lf 139648178307096)) (node (lf 26940786663461) (lf 6107586579) (lf 1720444884026638398) (lf 138549740404776))) (node (node (lf 756688309476966532) (lf 29140480991253) (lf 16980353229) (lf 3440961)) (node (lf 6641530511650192507012) (lf 565315) (lf 1892455) (lf 3539313)) (node (lf 10551960982613777367054) (lf 6241755205) (lf 1007699) (lf 286750)) (node (lf 385069) (lf 990910679573217428) (lf 17249067261) (lf 14362894422))))) (node (node (node (node (node (lf 1204357) (lf 1597547) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 52232641372183) (lf 3187075)) (node (lf 112710479093893) (lf 101167217918116) (lf 139103053717661) (lf 3178821)) (node (lf 47830433718291) (lf 1630403) (lf 1612345298024710182) (lf 3449251)) (node (lf 1335331) (lf 14832771277) (lf 1666398938913718322) (lf 1597470))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 999917328870719638) (lf 3375377)) (node (lf 3422740499) (lf 104465551376534) (lf 17114587343) (lf 3375445)) (node (lf 963853893275631750) (lf 954875284410613892) (lf 128108541542568) (lf 83572547584016)) (node (lf 55528894275589) (lf 5302181903) (lf 2056315) (lf 14227767331))) (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 104576584825608357357961242) (lf 3440927)) (node (lf 46732801122323) (lf 12550824091) (lf 17248755873) (lf 3211615)) (node (lf 6789122479188201341064) (lf 1035941177349128326) (lf 8389500973) (lf 98966247473176)) (node (lf 56627600613383) (lf 663629) (lf 139105067180253) (lf 17046986878))) (node (node (lf 22541666230281) (lf 3959857203) (lf 12839492372788972978204) (lf 3260715)) (node (lf 117110136283283) (lf 4228243487) (lf 1603336999258325028) (lf 3309933)) (node (lf 119859250954395) (lf 1925325) (lf 140203773452463) (lf 98966515908636)) (node (lf 1333091880732491784) (lf 14430134419) (lf 141304358887615) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 1540282755446259734) (lf 3260675)) (node (lf 113809185431687) (lf 101167217803412) (lf 69825364451415) (lf 3375433)) (node (lf 47830836371475) (lf 5704884293) (lf 127008828350631) (lf 3416479)) (node (lf 811043) (lf 15906480325) (lf 1859795) (lf 15435874334))) (node (node (node (lf 11074117765) (lf 16644751446) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 16711885015) (lf 3277077)) (node (lf 10403094675) (lf 12416524441) (lf 14967087321) (lf 3490133)) (node (lf 153933305790484) (lf 6912860231) (lf 909419) (lf 98965710602256)) (node (lf 99517413531813) (lf 14027448519) (lf 8523833403) (lf 15301640227))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 3288703017) (lf 14967070931) (lf 3309861)) (node (lf 29138736029701) (lf 483357) (lf 1153043565163249824) (lf 3375461)) (node (lf 7969822190145161576584) (lf 5436383241) (lf 139104127590573) (lf 117657945423896)) (node (lf 11342766215) (lf 114912791199888) (lf 139105000063196) (lf 116559507521576))) (node (node (lf 84122371432583) (lf 12148170899) (lf 16980353243) (lf 3391797)) (node (lf 99516071190661) (lf 69823216607263) (lf 128108474179749) (lf 3309935)) (node (lf 1946329101) (lf 1794243) (lf 7449976913) (lf 117658213859356)) (node (lf 128105521160357) (lf 51132995510293) (lf 140203773386943) (lf 15772057652)))) (node (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 122610110881991) (lf 3350935)) (node (lf 7674566190327676371080) (lf 12819308695) (lf 52232641437727) (lf 3490121)) (node (lf 10256777031044682629126) (lf 6778560517) (lf 1044962122311188646) (lf 3539325)) (node (lf 1859747) (lf 15906480269) (lf 141303956185305) (lf 16912449566))) (node (node (node (lf 13221798021) (lf 15301697636) (lf 13221798021) (lf 13221798021)) (lf 91277957943850287122137102) (lf 14564368537) (lf 3408153)) (node (lf 14161207443) (lf 136901614280873) (lf 17248805081) (lf 3424599)) (node (lf 88520954929301) (lf 56630687948871) (lf 1958123) (lf 16644177936)) (node (lf 125906229502117) (lf 14966972615) (lf 17114816731) (lf 1925155))) (node (node (node (lf 13355901063) (lf 16913465468) (lf 13355901063) (lf 13355901063)) (lf 401449) (lf 9224371956933029675162) (lf 3375401)) (node (lf 46732801122309) (lf 1024053) (lf 1859683) (lf 3506533)) (node (lf 32437673631771) (lf 180325276221448) (lf 1957999) (lf 15771828248)) (node (lf 15503515783) (lf 5704933395) (lf 1720444884832075870) (lf 11275165736))) (node (node (lf 92918464454789) (lf 1482805) (lf 14832804045) (lf 3277119)) (node (lf 117108525670533) (lf 139650796044462) (lf 1044961022799544484) (lf 3457393)) (node (lf 990879889489035404) (lf 5436448837) (lf 202317522141232) (lf 16644276252)) (node (lf 8560081976655523119240) (lf 1531274456545656852) (lf 1153061708313116862) (lf 14227767363)))) (node (node (node (node (lf 2483200005) (lf 15772319828) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 999917878962176198) (lf 3547567)) (node (lf 7674638256168252833928) (lf 104465954128038) (lf 14967070935) (lf 3260747)) (node (lf 118207768879239) (lf 125908377247941) (lf 128108608659625) (lf 3441023)) (node (lf 29139809902597) (lf 6376005711) (lf 140754200363224) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 139653278580836) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 1794139) (lf 3522841)) (node (lf 15944596496403) (lf 1531963) (lf 14832836769) (lf 3391835)) (node (lf 119307280507017) (lf 118211393151111) (lf 8389501029) (lf 10200793112)) (node (lf 8412526037914533249156) (lf 14966972559) (lf 68727732019293) (lf 2031779))) (node (node (lf 1677795335) (lf 97318390276241) (lf 68725718556749) (lf 3506473)) (node (lf 99516071190675) (lf 8389042205) (lf 8634112179769926238370) (lf 3424615)) (node (lf 120407060603027) (lf 12175328519692063703106) (lf 8523735119) (lf 10469228572)) (node (lf 22542605918217) (lf 14430150867) (lf 14093884496544365527102) (lf 139649252048936))) (node (node (lf 9887797121271134789636) (lf 3557072917) (lf 14832738461) (lf 3473729)) (node (lf 7822122132367603810436) (lf 581699) (lf 61029808136231) (lf 3359091)) (node (lf 88521223381137) (lf 7315497029) (lf 1007667) (lf 1335326)) (node (lf 10994736881380318609442) (lf 972894631594852500) (lf 17249067257) (lf 15301640259))))) (node (node (node (node (node (lf 1335429) (lf 1925315) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 1540282755446358086) (lf 3195139)) (node (lf 918828892453707908) (lf 101167217918100) (lf 139103053652125) (lf 3342661)) (node (lf 17044108140551) (lf 1728707) (lf 1612349146650951718) (lf 3219847)) (node (lf 303139) (lf 15906513101) (lf 2056419) (lf 14227767326))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 14564384981) (lf 3490065)) (node (lf 5570224147) (lf 12416622761) (lf 140202699612375) (lf 3391829)) (node (lf 1253401) (lf 1026932878448541828) (lf 136355080093864) (lf 85771570872336)) (node (lf 88253503491431971867082756) (lf 7449862223) (lf 8523849851) (lf 14228414548))) (node (node (node (lf 4765048839) (lf 139653412798566) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 14967087323) (lf 3522847)) (node (lf 15944596496389) (lf 16845856923) (lf 17248690337) (lf 3318163)) (node (lf 7969714099905612644488) (lf 5436399685) (lf 68726792429645) (lf 10201096216)) (node (lf 10846892702916925472774) (lf 663569) (lf 1153060609606910172) (lf 98967321215016))) (node (node (lf 1677860873) (lf 3557187603) (lf 105181121517887267174711324) (lf 3309867)) (node (lf 86321931657349) (lf 8523341871) (lf 1603340847750348836) (lf 3342701)) (node (lf 119859250946194) (lf 1695939) (lf 131407143362735) (lf 10469531676)) (node (lf 128104447402149) (lf 14698569875) (lf 140204578824415) (lf 125356405981236)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 12617996332616565440534) (lf 3293443)) (node (lf 113261375774854) (lf 12416606375) (lf 52232909938719) (lf 3408201)) (node (lf 47830836371463) (lf 6778626117) (lf 131407143297191) (lf 3441021)) (node (lf 1351843) (lf 13758931085) (lf 1859763) (lf 876574))) (node (node (node (lf 13221601413) (lf 138552827412566) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 14564384921) (lf 3211543)) (node (lf 14161191059) (lf 16711622825) (lf 17248805085) (lf 3539285)) (node (lf 1261021641035644936) (lf 6912925767) (lf 876643) (lf 116557896908816)) (node (lf 99517145063557) (lf 14966989007) (lf 17114833147) (lf 15302156388))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 3288703017) (lf 14967070875) (lf 3211559)) (node (lf 46730922074117) (lf 1024059) (lf 1153043565163184288) (lf 3391845)) (node (lf 7969822190145161560200) (lf 180325276237892) (lf 130307497500845) (lf 125354526933016)) (node (lf 15503532199) (lf 1728595) (lf 140754468831452) (lf 117659019165736))) (node (node (lf 92918464454791) (lf 1532083) (lf 14832853149) (lf 3473717)) (node (lf 117108257235077) (lf 11732696719070832476190) (lf 130307497435301) (lf 3375473)) (node (lf 990879889489084564) (lf 1925339) (lf 202317522370640) (lf 125354795368476)) (node (lf 101716705222793) (lf 1531274456545771588) (lf 1153061709118554334) (lf 16644472884)))) (node (node (node (node (lf 1089541) (lf 125358553464916) (lf 1089541) (lf 1089541)) (lf 368677) (lf 119311441649815) (lf 3416479)) (node (lf 7674638247921714299016) (lf 12416508055) (lf 69825364418591) (lf 3539273)) (node (lf 10268893331) (lf 55531042086981) (lf 1071984270166769830) (lf 3359103)) (node (lf 1351717) (lf 8707854109071898083468) (lf 141303956185273) (lf 17046683678))) (node (node (node (lf 1105927) (lf 15772450916) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 136903762026649) (lf 3424537)) (node (lf 14161240211) (lf 136901614280857) (lf 14967054497) (lf 3473751)) (node (lf 119307280507029) (lf 56630687883271) (lf 1925347) (lf 138548129792016)) (node (lf 125906229436549) (lf 16040714439) (lf 17114816699) (lf 1335403))) (node (node (node (lf 13356032135) (lf 17047683198) (lf 13356032135) (lf 13356032135)) (lf 3288670225) (lf 1810525) (lf 3408169)) (node (lf 83417800140907063963435012) (lf 368669) (lf 6913040483) (lf 3539301)) (node (lf 50029859676187) (lf 647245) (lf 8523735143) (lf 16644243480)) (node (lf 8486285992611741450374) (lf 6107619411) (lf 1720444884832075838) (lf 15771959336))) (node (node (lf 92919001325701) (lf 3557187621) (lf 16980353237) (lf 3375425)) (node (lf 117110136348821) (lf 516145) (lf 1062975421309026468) (lf 3482023)) (node (lf 10551960982613777399830) (lf 6241787981) (lf 202317387923504) (lf 138548935098396)) (node (lf 8560118005452542083208) (lf 117112149942421) (lf 1148555359906676926) (lf 14228676692)))) (node (node (node (node (lf 4630683653) (lf 16644735060) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 999917878962176150) (lf 3383707)) (node (lf 1204243) (lf 104465954128022) (lf 17114587355) (lf 3293515)) (node (lf 14429659287) (lf 117111747289221) (lf 136904835915945) (lf 3473791)) (node (lf 55528894308389) (lf 7449747535) (lf 140754200363192) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 15435915366) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 6376104027) (lf 3244315)) (node (lf 29138736029715) (lf 483355) (lf 17248788689) (lf 3277149)) (node (lf 101715631349909) (lf 127007486173319) (lf 7315693645) (lf 10200834072)) (node (lf 8412526040113556504708) (lf 16040714383) (lf 8389615725) (lf 16912449571))) (node (node (lf 2751537159) (lf 97318457409704) (lf 51132995575837) (lf 3522857)) (node (lf 117108257235091) (lf 1564735) (lf 1876069) (lf 3457383)) (node (lf 120409073885339) (lf 1695949) (lf 8523735087) (lf 10469269532)) (node (lf 1333091880732508196) (lf 14698586323) (lf 141304358985967) (lf 12080144436))) (node (node (lf 86321394720901) (lf 1387137825643986964) (lf 16980353181) (lf 3506497)) (node (lf 7822230218758660702340) (lf 680003) (lf 1612349146651181126) (lf 3391859)) (node (lf 10805813401) (lf 7315628109) (lf 811091) (lf 11274616862)) (node (lf 1433773) (lf 990909030104334484) (lf 17249050873) (lf 15302418532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd242dc32f080d 0x9a414f485d890a 0x21860d7828c90bf 0x1022431c5a70bb1) (w 0x15ec1f7486587a2 0x1c3c35588678b86 0x1b4436986190c36 0x186e29e831109ce)) (q (w 0x1b3a434c57b0bb1 0x21b6378886b8e1a 0x18cc30f86b10819 0x1072438c13110df) (w 0x1c6435848738952 0x1c2a43bc68d10eb 0x163c289470b8e1a 0x21ee2ab85d690f3))) (q (q (w 0x18ca43ec5890bdd 0x2206204887f90ea 0xfc2441c5af0b8d 0x1c6438b488587a2) (w 0x222638586f0910f 0xfea445c4d709fd 0x1c64352488d81e2 0x1c3433c488f8d62)) (q (w 0x224e2d785ca9123 0x161244ac88f07e5 0x1f6230fc61f0dfa 0x224a37ec2b3056e) (w 0x1bdc35b48978bf6 0x15fc27248998dbe 0x227638686a69137 0x227e30b866d04fd)))) (q (q (q (w 0x1752450c7050d51 0x229620388a38af6 0x1bf43e382b90fdd 0x229e2d785c88dfb) (w 0x442454c7190ced 0x3c43b541118c5e 0x1c6437748ab8eca 0x18c2457c6d9115b)) (q (w 0x3c43f846118c22 0x3c441146319042 0x1c3437848b18fe6 0x22d643685769167) (w 0xd7433386c70d3d 0x73415048b783fa 0x22ee13682869173 0xea445248bd81ca))) (q (q (w 0x185433443a5874a 0xf741fd466983fa 0x22fe16f82f8914b 0x22ac07480eb0fc5) (w 0x230624283fa9157 0x52461c70d0cd9 0x19c2405c7bd1016 0xfcc13f86ad0d92)) (q (w 0x1b4c37b86aa918b 0x232627283f3118f 0x83a465c1cf0a2d 0x22a438b42f185e2) (w 0x1ab2467c2f9119b 0x17e42cf46ad8d92 0x234e15a859e91a3 0x172a46ac5910841))))) (q (q (q (q (w 0x14ec2e748d78972 0x236e38c86d891b3 0x164415048dd8d9a 0x238622b85ca91bf) (w 0x7f2471c58307e5 0x11dc44b46678cce 0x22b6456871691cb 0x11fc2e548e78bae)) (q (w 0x23ae07b828691d3 0x5761f3815d08a9 0x521f3c8cd10f5 0xa823c2c77d0f0a) (w 0xa1a476c1910326 0xaac3a248ef84d2 0xac43a548f18562 0x23d6386865691e7))) (q (q (w 0x19ea47bc0e7029d 0x168a47cc6590e0a 0x1c1435a48fb8556 0x101c47fc71d11fb) (w 0x240e17482f89203 0x17d2482c7050d21 0x16bc2f749078526 0x242e03487249213)) (q (w 0x198c486c7030c11 0x88c2a9490f8002 0x1962488c4f109ea 0x244e37986598e0a) (w 0xd74000890d0d35 0x24561918910921b 0x1a3a48bc2690511 0x13ca48cc6a70e1a)))) (q (q (q (w 0x67c272491b8a96 0x184e30a8612923b 0x138230ac26d0171 0x1b3c1f7891f8afe) (w 0x52367c6170d4e 0x9a414380f301c2 0xb6c3a288f10e76 0x9bc2c9492185aa)) (q (w 0x1ae636486b89247 0x5ba45dc0e11175 0x67c0ef4925816e 0x24a6137820e924f) (w 0x164a495c0f311dd 0x1054483492d8b62 0x241a20ac59d0b3e 0xc142cf8343076a))) (q (q (w 0x167220ac41500ae 0x95417c49078852 0x143c2858414925f 0x143e2db820e882b) (w 0x1a52498c61d0d2d 0x24d632e89338d92 0xd4a31ec61d0c79 0x404098493780d6)) (q (w 0x24ee18883ee9273 0x1c3a49ec0cb0ec9 0x182400048a19142 0x23d435346098c16) (w 0x23d629e85c28c17 0x186635486190e1e 0x1382354c06b0265 0xaac3f9493f8a7a)))))) (q (q (q (q (q (w 0x250e03583509283 0x170a4a2c3110fcd 0x24a414f437d86fa 0xfd24a3c19103a6) (w 0x9a414249498176 0x253616185929297 0x175a4a7c61d0cbd 0x1874339495185be)) (q (w 0x19ce48781fc8c3b 0x252a487c53b0b85 0xaac48b4953836a 0x65c18584f4922f) (w 0x255e16a87c692ab 0x1382331c66303f9 0x1a6c1ae49598af2 0x1bd637b86f48d37))) (q (q (w 0xa2a4adc311069d 0x257e2e5895d8b16 0x1a3a4b0c1cf0fb9 0x954493496390d6) (w 0x1a9c471827e924f 0x195a30bc6170cda 0xc4143466d90d6 0x1ee013807a92cb)) (q (w 0x1a4a4b3c0d104fd 0x25a631c86938dee 0x4b249ec0d11279 0xfca4b5c95b12d2) (w 0x1fc0ba496d9232 0x25c6155894a92df 0x1caa4b9c67b05f1 0x217a4bac06b00ce)))) (q (q (q (w 0x153427949778556 0x13d418583f292f3 0x25f644e863492f7 0x180e30286030001) (w 0x196a302c06b03c1 0x260631c897f8dee 0x259a4c1c1090f29 0x14e428749858c3a)) (q (w 0x261e16d87788a1f 0x26261f8897d0259 0x262e0c3818b12cd 0x19ec31bc7050c6d) (w 0x263e17c812d131b 0xbe44c8c2e90f01 0x24be174892e9327 0x1a9a4cac5af0be1))) (q (q (w 0xc141a148919122 0x22a645486b0932f 0x107a4ccc2e90f0d 0xc8c27a499b87ba) (w 0x267e4c68130933b 0x4c24d0c2ab11dd 0xc8c20049a392d2 0x269e1698776934b)) (q (w 0x26a61f082710b25 0x168a4d5c0730129 0x1c6432a49ad886e 0x26c617485d8935f) (w 0xb1616382c50b25 0x168a4d6c2b11359 0xadc2d149b38562 0x26de05a83e8936b))))) (q (q (q (q (w 0x26e62ea88ad0ae1 0xbe24ddc2b10b3d 0xaac2cf48919122 0x1bdc31c8132937b) (w 0x9544dfc1e30cb6 0x10cc41180d100d6 0x1f744de87f30b3a 0x26ec20a875b039e)) (q (w 0x244220ac50b0382 0xd441a1830b06be 0xd0e1828329085a 0x17fc4ddc2d510b1) (w 0x13ca4e1c4151383 0x26ca4e2c4f5071a 0x10e44da49c78872 0x78c49a83509393))) (q (q (w 0x1fca49ac06b0622 0x272e28589c311f6 0x20f432f89310685 0x954035893503c6) (w 0x10cc41188530652 0x27243ad89cb12c2 0x15c0e089c30fe6 0x10542ff850d0a16)) (q (w 0x4c21a1c4150bfa 0x105632d86f70c72 0xf741fe450d83c6 0x197e38c86cc8cb7) (w 0x138a498c4971361 0x258613f89358b02 0x78a4d8c06b137d 0x239c2b849bf80d6)))) (q (q (q (w 0x13fc2bc85dc91cf 0x201c4db85928bbb 0x201e29c836f0a6e 0x26de008800d0249) (w 0x102c4e1c57f09fd 0x273621685a09397 0x1c5a4e7c5570ba9 0x22b42ba47178cbe)) (q (w 0x274e4be812a93a3 0x16824eac7050e39 0x80c17a49d78866 0x136c28a49d983fe) (w 0xc09249db8a36 0x159410749dd800a 0x246648c835493bf 0x32c4e9c9d307e5))) (q (q (w 0x278e250841c93c3 0x2596134896512e1 0x27961f1849d0839 0x279e09083e50841) (w 0x27a6188889b07e5 0x1ac24f5c1211015 0x223c1f849ed935e 0x4243c349ef90ca)) (q (w 0x27ce36486e093e3 0x102a4fac63d0255 0x1a524fbc5071132 0x6ec142469593e6) (w 0x1b6a4f9c20304d6 0x15c15049f98e1a 0x65c14649fb80aa 0x27fe1db856a93fb))))))) (q (q (q (q (q (q (w 0x5d24b1c96306a1 0x22bc27f4a018442 0x115c2644a038ae2 0x21de43b8350940b) (w 0x1bca503c4db0a25 0x8f40eb4a098e0a 0x282e2c888df053e 0x532506c6ef0ae9)) (q (w 0x223c2054a0f809a 0x28461e8832f110a 0x3b40a780270511 0x285643685709427) (w 0x1b4250bc57909fd 0x231c27046d18e0a 0x27564ea86dc9433 0x1a9a36fc6f70dbd))) (q (q (w 0x25141f949f993f2 0x47c4764a1b87a2 0x127423784cc943b 0x1b664d786d8943f) (w 0x20bc42c84970f29 0x108428582a0935f 0x70408082a09443 0x1b4e37b86d29447)) (q (w 0x1bde0a680250291 0xa32512c51b0b45 0x28243484a2781d2 0xf1c1aa85770d23) (w 0x162c1434a0980d2 0x115c05d85cb1453 0x2192515c3ef07e6 0x109c4cd4a2d91fe)))) (q (q (q (w 0x27f605d89fc945f 0x2062518c6d90a0d 0xf444134a338aae 0x197c3584a359032) (w 0xc4420584e50cbf 0x145251bc4d7065e 0x3c41fe4a39809e 0x170c44485769477)) (q (w 0x28f601484f49113 0x134a51fc3c706a9 0x184c0004a41870e 0x290e2d388888c27) (w 0xd52522c4a30845 0x7541504a4780d2 0xbc617982f09493 0x5da525c1b70511))) (q (q (w 0x19141f983ef02d6 0x1ad438c87050d4a 0xf4418884090d62 0x191611f829c82d7) (w 0x1ac62d782f30be2 0x9a442f823d0541 0x233646685da8d6b 0x29362d986b5041d)) (q (w 0x155c2ba869106a5 0x135c2804a4f878e 0x1a9e45986a694a3 0xd42459c4a3083d) (w 0xb7c151496d92da 0x155c2b84a538382 0x295e25c814c94ab 0x53a2fbc5550bed))))) (q (q (q (q (w 0x1a0c3404a598982 0x296e1e385768d03 0x141252ec2f110bd 0x173252fc32f09ae) (w 0x23fc2044a618b4a 0x169c531c4971262 0x155c19789f694cb 0x29a6057859294cf)) (q (w 0x176a535c0530539 0x155c2838a6d93aa 0x1c1436e4a6f865e 0x29c623b83fa8dbb) (w 0x14624f7c3d113dd 0x1a0c3234a738aaa 0x29d627485c68c8f 0x1dc253bc5a71261))) (q (q (w 0x233a53cc84505b6 0x13da53dca7705d2 0x29fe2e38a7d8b0e 0x218a540c3111075) (w 0x8840dd4a83892e 0x16e2542c18f005a 0x14d42b445b98a72 0xd1618283448ad3)) (q (w 0xfa226ec30909b9 0xc0c19243e9860e 0xc9e1818326864b 0x15aa0ebc19103ad) (w 0x14cc2a8456b8a6a 0x154e29985528aa3 0x6e20ddc18f0375 0x63c0de41b9831e)))) (q (q (q (w 0x6fe0c781be837b 0x15224ffc53513fd 0x6240e345498a56 0x7260c481c8838f) (w 0xce218dc2fb0635 0x61c0d3433985fa 0x15862968560834f 0x6a226cc52f09b1)) (q (w 0x61c0d541a9830e 0x259615589648357 0xe924f9c20d13e5 0x95c50443a58926) (w 0x24863a489209413 0x2307c60f0001 0x183400046078c0e 0x2a631480a88003))) (q (q (w 0x7f2306c66103f9 0x19ac11a41fd8cca 0x18a634c835c846b 0xd72330c69d06b9) (w 0x1a841ae46658d3e 0xeae35183aa86bb 0x1362222c6bd0889 0x1bfc2c244d98d96)) (q (w 0x161638085848cd7 0x2a2321c7190c85 0x1c641d540a98e32 0x111638684448757) (w 0x1612335c70d0cd5 0x1b2431345858e0a 0x18ee364863a8c4f 0x181a11ac6830469)))))) (q (q (q (q (q (w 0x1c1c30646078e0e 0x18a638386288c1b 0x1942325c7030c95 0x1bac00046518e06) (w 0x7f637581fc8003 0x1882330c6eb0cc1 0x1b1c31146218d8e 0x1a0e36386c08c47)) (q (w 0x1992307c6c70c1d 0xd9c00a46658d8e 0xc1e183801486cf 0x52181c3030029) (w 0x201400a46998f42 0xc1618280148d3b 0x52184c3090029 0xdb400a436186c2))) (q (q (w 0x1a7e3e5801486db 0x52350c7ff0029 0x203c00a46a38fee 0x1b0640980148d7b) (w 0x52363c7fb0029 0x1d2400a46c99006 0x1bae3f080148d97 0xdc200ac7690029)) (q (w 0x1e8c1b840138026 0x2600483708dff 0x1bfa007c00f06e1 0x65426e43718f72) (w 0x1a660c2869889bb 0xc2234ec7b70d39 0x63426c4309832a 0x1a7e3cd869e89b3)))) (q (q (q (w 0x1a8a350c7af0d41 0x1f0435e46a38f4e 0x1b063e286c08d7b 0x1b22363c7ab0d8d) (w 0x1d0436546c98f66 0x1bae3cf86ea8d97 0xa8a00ac7610029 0x1d0449046ff928e)) (q (w 0x1c0e0cf89608e03 0x1dda382c19f09cd 0x202a383c2d305aa 0x212c004800f0026) (w 0x1c6643584e28e1b 0x1d2608d81171015 0x172a3b4c1cf0a29 0x11dc3d0c3fb0b12))) (q (q (w 0x98611b82608f47 0x1ebe0d8826d0511 0x1a7a3d9c2f1053d 0x296a3dbc0df01de) (w 0x1fa23dcc2590a7a 0xcc430447cb865e 0x1f86204840d07b2 0x1fde24a848f0cc9)) (q (w 0x20f23fdc5570fd1 0x6bc14447ff8622 0xb5416d87649007 0x237c0e68306900b) (w 0x99c0a980a8901f 0x46c08b86ea8153 0x244e48985769027 0x9ac490c0310509))))) (q (q (q (q (w 0xf4c486494793e6 0x32c1fa490d87aa 0x25f64be83f492c3 0x65c27249f38266) (w 0xfbc05d857f051a 0x88c2a84a5b87ea 0x22744358a5a950f 0x2a2621485a094b7)) (q (w 0x19ce0e181c50ce5 0x6ea545c5af0be5 0xa1414380310446 0x2a362e785cb0b16) (w 0x2a3e1358947050d 0x1732548c0590139 0x16242104a938b16 0x31e0638132952b))) (q (q (w 0x2a5e295852d0ae1 0x2a660c4818703bd 0x152254dc63d0df5 0xfca372c6650dca) (w 0x4b254ec89d0176 0x172a54fc0c10206 0xba43c94aa18b66 0x18b6000862c9547)) (q (w 0xc9a552c55714a1 0x3dc1fd4aa7806a 0x2aae1c885ca9553 0xbe2556c69106a9) (w 0x13fa551c6811546 0x2ac626b8aaf8aae 0x2ace035831106a9 0x214c004800f0d81)))) (q (q (q (w 0xbae17585d8956b 0x4c2548ca910265 0x1eb255bc05b020e 0x2ae60c3818d09c6) (w 0x27aa55dc2db0ee9 0x9a414549eb8246 0x7e00f84e6957b 0x2afe09181210d79)) (q (w 0x2b062a383170d9d 0x3624acc9590b85 0x11428240d98c5a 0x1840678132808b) (w 0x11602180448c5b 0x5e2561c4d709c1 0x68400f4ac582b2 0xdec1bf84e6803f))) (q (q (w 0x30405e8466958f 0x1a6c33086090d7e 0x14c429685d4817b 0x2b261bf84e088cf) (w 0x171a565c3dd07fd 0x28406c4acd8a76 0x2b3e01a830281b3 0xfc2115c22b1589)) (q (w 0x1a82053c0c1014e 0x2b160048013001e 0x2b460d0806103c9 0x2606099898103c9) (w 0x2b3a569c2df0bb1 0xde43674acf831e 0xb9417c4ad586ea 0x14ac29784e095af)))))))) (q (q (q (q (q (q (q (w 0x2b6e2d685d695b3 0x219e1ba837910cd 0x4c004800f0d8d 0x221c2ec4add9056) (w 0x19d41774adf8cee 0xbe447c81e285df 0x2b864f5841e8ceb 0xbe2571c3d307dd)) (q (w 0x16cc2e648cd919a 0x2b9e36c81e295cb 0x2ba631c869306a9 0x79218ac31506a1) (w 0x2a3c2dc4aeb92fe 0xff41c5832695db 0x140728aef87f6 0x251e4a382f495e3))) (q (q (w 0x2bce4bb86b511de 0xaac4a589650375 0x2bde0cb897095eb 0x2adc54f862d0c11) (w 0x2be61858350956f 0xe2c57dc009064d 0xfca57ec3fb07fa 0x4c55a4aff913a)) (q (w 0x1a4c4a14ab590a6 0xf7421483fa9603 0x2c164358ad89607 0xa82583c5f9114d) (w 0x19ec0e086371272 0x19d2584c2f90cea 0x63c1424b0b8382 0x3e400a4b0d8326)))) (q (q (q (w 0x21ac2704b0f81ee 0x21ac38589589623 0x2c4e072830492b3 0xdc2587c0e5161d) (w 0xc241828193125a 0x2c5e31b8972962b 0x282a26ec53709b9 0xa1a505c41911da)) (q (w 0x90c2b449219242 0x2c6e54589091633 0x2c1a555caab160d 0xf9c17c4b1d8aa2) (w 0x76c2b843e78b4e 0x2c7e37a84e314a2 0xc1a590c1230845 0x169c2ea4b2387ca))) (q (q (w 0x24e631e8938964b 0x2bd42e4822312e1 0x2332593c5f90b5e 0xec42b54b2985d2) (w 0x1a2e34583389657 0x151e187854709c1 0x1072596c38d064d 0x8640d34b2f894e)) (q (w 0xd0e1a18512834f 0xd12598c5d10a22 0x2cd62848b33876e 0x11ac05580090609) (w 0x1541fc83fd08ea 0xed420d8996966f 0xb0c2dc441b80aa 0x2d41f445e18bc2))))) (q (q (q (q (w 0x2ce621885a0816b 0x26e259dc0e9050d 0x16824dcc5570b4e 0x17f42d04b3d8bfe) (w 0x14f42d388e6967f 0x12c625888d691cf 0x5ae174849702d5 0x1ee246bc4391679)) (q (w 0x1dfa556c3c7155a 0xcbc5274b419506 0x2d0e0278344949f 0x2cfa51cc04d1471) (w 0x29cc2ed4b458872 0xa84026814a94e7 0x2d262bd8408968f 0x10825a5c11f083d))) (q (q (w 0xd125a6c11f11be 0x108420f8b4f876a 0x176a5a9c3e516a3 0x12c0a74b558aae) (w 0x39c34f4b578292 0x136c2784b5981b6 0x90c3224b5b8a36 0x2d761ee84208c8b)) (q (w 0x2d7e07c80e50d3d 0x25da5b0c1d513b5 0x172a535c26914d6 0x25825b1c5af0bf2) (w 0x14c0eb49618622 0x2ac029869e96cb 0x17525b3c29f053a 0xe941d54b698aba)))) (q (q (q (w 0x221c43a855d0656 0xeae44c84fe874b 0x135c49f4b6b881a 0x273c456856e927f) (w 0x19142874b6d8aae 0x2dbe17885f50be6 0x2dc626b83111191 0x22925b9c067149d)) (q (w 0x19c51f48a5884e 0x21d446d89ca96eb 0x2dde34683529397 0x175a5bcc4770b9d) (w 0x28641f94b7b93aa 0x2dfe0798a4a96fb 0x2bca5aec12316b9 0x247c1f94b818246))) (q (q (w 0x2e1626b84e29707 0xfea5c3c4db0b25 0x18e25c4c3f90066 0x25f40964b019602) (w 0x23de03b88f692fb 0x5d25c5c0c90259 0x13bc1ff4085810a 0x2e3e24285cc971b)) (q (w 0x39c0ba8023028d 0x2e4e2ff88e89723 0x4b25cac3c909a1 0xed42104b9790fe) (w 0x10a420f4b99883e 0x2e765cb840a9737 0xa1a588cb110d65 0x1c5c2704b9f856e)))))) (q (q (q (q (q (w 0x2e862198a708e2f 0x2e8e1fd838b07f9 0x2e9633786d309c9 0x17ca5d3c25305f1) (w 0x250a163c2c70582 0x16725d4c6e11266 0x17f42ce4bab8a36 0x2b9e0358ae6975b)) (q (w 0x2ebe20e8055083d 0x1542227c44f02cd 0x22c0bc4bb1871a 0x2ece19e84228117) (w 0x2ed61ee8429175d 0x10825dbc32509e9 0x5fc2664bb980a6 0x1384436856e9777))) (q (q (w 0xbfc06883f2977b 0x122c2644bbf85f6 0x17bc58c85f29783 0x2f162c882869787) (w 0x3ac4604bc79476 0x2f2e1ee842b1793 0x2f362d9845302cd 0x173a5e7c589175d)) (q (w 0xf9405c4a419482 0x2f4608c80dd04da 0x11525d9c11d1765 0x17d222ac49f0b6a) (w 0xc125e9c3af0762 0x16242e34bd5975e 0xe0c1c38bd787f2 0x2f6e36f8ab097b3)))) (q (q (q (w 0x2f7612c83c70ae9 0x168a5efc3e3175d 0x241433d4be18a3e 0x2f9612a857497c7) (w 0x107a5f3c3450839 0x11d41fc4be987c6 0x2fb613882a097d7 0x2d1a5f7c1cf03ed)) (q (w 0x5fc0a44b478236 0x22fe45f82a497e3 0x16825f9c27d03c9 0x2f6c35b4bf58bf2) (w 0x2fde21b85a097b7 0x2b3627084571599 0xd125fcc27b0cd5 0xed42858bfb80ae))) (q (q (w 0x23ba5fec41f0842 0x1f7c3b38bff81d2 0x235c40682d505b6 0x11dc1fc4c018562) (w 0x300660088089807 0xa22602c1cf0541 0x3c44774c0781e2 0x1340278b4c9813)) (q (w 0x30360bf88049817 0x17ba604c2a91811 0xbf45574c0f8946 0x19440e44aaf8602) (w 0x304e11081b89823 0x3c00480130d45 0xd045914c15903a 0xd42591c423083e))))) (q (q (q (q (w 0x77652f832f03ba 0x6e260bc4330b39 0x8c40e34c19806a 0x1da260dc4ff0a0a) (w 0x2b941074c1d89b6 0x31406a861295cb 0x3c00986ca983f 0x1852610c7550012)) (q (w 0x2652611c3e101ca 0x940f8499585e2 0xf8c59741f18062 0x30960768286965f) (w 0x309e08f842f0845 0x30722a7c54f09ed 0x1b6454c4c1d8a3a 0x1ec419782550a0a))) (q (q (w 0x30a60c681890a36 0x1f2615c2d50f39 0xb6c3af407d8702 0xbe447c8a988703) (w 0x30b63cc88f984aa 0x30be2ff82d50f7d 0x30bc3ce8269173d 0xf4451b4c2f8176)) (q (w 0x297c44c840c946f 0x115c4f74c31865e 0x30d6084877a9867 0x23ba61bc2551531) (w 0x7c44304c398176 0x30ee61887b083e3 0x148428f84970f5a 0x12c09181f90f52)))) (q (q (q (w 0x30ea61ec1010312 0x167a61dc1890a3e 0x125c1558c3b0bfe 0x1ebc3d487ad1877) (w 0x30f434c81210156 0x30b408082ab03e2 0x8dc179877b0f86 0xb7c15586b5047a)) (q (w 0xbd461d8a8e83e3 0x1ea43bd81010f5a 0xa1c05586990246 0x7c44b282ab04d2) (w 0x6b459347af8ba2 0x6143da828505e2 0x29a261dc2ab04d2 0x1a6426e8a698586))) (q (q (w 0x6b40e681cf041e 0x30f613487b5030a 0x1f0c3d782a1128e 0x7c41438965050a) (w 0x7c661d82ab04d2 0xa140f881b11859 0x7c6155826905be 0x29ac05589650d31)) (q (w 0xa1c15581f112ee 0xfca0f8c2ab04d2 0x251e44e87af8622 0x254c3d6812d0c6a) (w 0xf4453287c305e2 0x29ac091877b0f52 0x3dc07987a50d32 0x1efc15587b5030a))))))) (q (q (q (q (q (q (w 0x2ac05d810103e2 0xa1c0f887bf0702 0x30f20c2c2690556 0xb7c47c43818362) (w 0xa1415083810f32 0x1ad4134828712ca 0x6160c289770556 0x6340c4832f0a09)) (q (w 0x1cfc1558b448703 0x29dc3bd4699830a 0x155c28086df0e3e 0x2ae23bdc18d0312) (w 0x95429e8a990cda 0x147c28d87990f5a 0x1c7c4a889768cdb 0x14043d486df023e))) (q (q (w 0x19b43d885570ef6 0x1cfc0c681891392 0x1a643e185a7030a 0x10820c2c1f10f7e) (w 0x155c28041f1823e 0x1eb429e8ab88cdb 0x61c0c486048d33 0x1dee07c88028c0b)) (q (w 0x23ba3dac1231171 0x128c6134803854e 0x23e618884e49173 0xa124a8c18d030e) (w 0x6143dd49c98362 0x30b64a887ac830b 0x272615382691391 0x218615380ed10c1)))) (q (q (q (w 0x7da61dc2a71295 0x21a2012c1af004a 0x74c5034869910e 0x228e4518408940f) (w 0x19b60c681890cd9 0x25e261ec5910511 0x25fc61b4979836a 0x29b65368500986f)) (q (w 0x2cfa61fc38d0649 0x17f42cf4c41885a 0x1c6638c86569887 0x311628983b7132d) (w 0x311e08d80710289 0x1a62615c1851855 0x23744a846998a42 0x312615785a292a3))) (q (q (w 0x312e1ca82250aa1 0x19b43d8851b1859 0x187c3e186db0d9a 0x62c2d285af0cd6) (w 0x25441c04c4d831a 0x147c29087b10f5a 0x4b21c0c2af0b3e 0x19c431d80d1186a)) (q (w 0x1cfc0c2879d1316 0x19c63dd859f0562 0x172429d8c291571 0x313454c865710d6) (w 0xe043cc867104aa 0x30ac3df87bb07a2 0x9fc617873e8703 0x1e740c3818b1316))))) (q (q (q (q (w 0x17fc1c04671830a 0xe0661587bf0f76 0x305a4a8c2b111ad 0xe043d28c298bfe) (w 0x4c2626cc2b0f7e 0x30d6035863b186a 0x181661a865d0c09 0x12145c7858907fd)) (q (w 0x18743714b8f8ebe 0x147c3d8866d04fe 0x6143ce81870316 0x227c32b466d989a) (w 0x19b43cc82551532 0x2fd42d087c3185e 0x61c0c584370562 0xe043d281850f3a))) (q (q (w 0x1cfa336cc2b0f7e 0x2e3a302c66d0c0a 0x2ec064853b0616 0x21ac13f8ab909ca) (w 0x297c37186db0c3a 0x148428f87ad0f62 0x6340c3818b0312 0xe043d281850f3a)) (q (w 0xe066268c2b0f7e 0x1cfc1c086050f31 0x10d43d143818cda 0x19b61d784d28c0b) (w 0x19aa1c0c3810f75 0x11e43af489f8b56 0x1e7405d80c907f6 0x1ea421483dd030a)))) (q (q (q (w 0x61c0c5827f0702 0x19ba0c5c1850f3a 0x62e0c58a99986e 0xe043d484291891) (w 0x1efa55cc18b0f32 0x30ae2fc8b8f9856 0x1ea461582af1511 0x30ae0c587990702)) (q (w 0x13943df830b1805 0x140436d886b0d32 0x1ec461587c30aae 0x2ae4290851f0f5a) (w 0x61c0c4818b0f32 0x1ea421483dd031a 0xb4c3ce41878702 0xf745e4875f030a))) (q (q (w 0x1cfc1c087a90852 0x1e620c3cb8f030e 0x30b20c4ca991892 0x62e0c387a50a42) (w 0x6220c6c2af0b3d 0x62c1c087a9085a 0x19bc3698a990f32 0x61c33887a48313)) (q (w 0xac439f418b8312 0x1e940c2879d1316 0x1e72337c189030e 0x61c3d281851316) (w 0x19bc59c41858312 0x1cfc0c583810f52 0xd41924185830a 0x62623d8a40830f)))))) (q (q (q (q (q (w 0x62e1ee842714e1 0x273a1c0c38f064d 0x6143dd466f93aa 0x19c66008746830b) (w 0x29aa26cc30109b1 0xf745cd46998556 0x1d1e5df86708e7f 0x311a3afc38517b1)) (q (w 0x30c0544799855a 0x30e0058b528153 0x1b923cec5af1555 0x124c1d246e58a56) (w 0x1e961558af2874b 0x1e723d4c3e115e1 0xddc56a479d8bf2 0x1ec622e88668f5b))) (q (q (w 0x2e021d2c3c30749 0xe3c0b847bb8556 0x135c48e47bf8716 0x257c2c48b8c8f87) (w 0x3dc24285cb0b9e 0x88c5d883fe90cf 0x172c4af85cf0b12 0x257e24280f7123b)) (q (w 0xfca485c06b1215 0x312c0ba498b97f2 0x9fa535c5cf1483 0x24641f74a99834a) (w 0x2422555c3d10622 0x13742c94ab98bf6 0x2bc64fc8a5e95ab 0x1a4c36981dd09c9)))) (q (q (q (w 0x24ec35286ab11b6 0x173a579c4d707a2 0xaac2d04b39871a 0xf64082840a96a7) (w 0x2e9413f43d9865e 0x2e3643f88649703 0x13b41934b8f825a 0xcbc27f4b9b806a)) (q (w 0x2b125dfc4d7174b 0x16bc2c94ac5906e 0x11b423d8ac49793 0x2f6601e81c6958b) (w 0x300603881cd03ed 0x30ae31486c50935 0x1382616c32f0815 0xc3e2bf830f0a7e))) (q (q (w 0xfba589c0f91625 0x1c2c44e845d06fa 0x1586118856086fb 0x614301862b01ad) (w 0x18ae2ef859281af 0x277e28c853513bd 0x2422336c66d0999 0x11fc2e64c2f8bf2)) (q (w 0x30de2518424986b 0x311e11482310ae9 0x300a5b4c57b16d1 0x21ac3814c4d884e) (w 0x14c02b8422989f 0x27464e885da98a3 0x17562d5848d0ba9 0x228e08484971145))))) (q (q (q (q (w 0x314e084848f0811 0x6142468493116d 0xf2c1e4800898ab 0x3166084813098af) (w 0x180a339c1850ce5 0x6140004603830a 0x181e0c286068003 0x184a486c1851219)) (q (w 0x6143044613830a 0x183e0c2860e8c13 0x19a2333c1850ccd 0x6143314669830a) (w 0x18360c2860c8cc7 0x1f820fec18503f9 0x61445b47e1830a 0x2ade0c28ab6916f))) (q (q (w 0x36205ec1850179 0x61460f40d9830a 0x307e071869e830b 0x202a62dc5211891) (w 0x5e262ec0db01ce 0x71a020c1770082 0x284022860f0ca6 0x317e087840882f3)) (q (w 0xa82630c51f1891 0x14742894c6390f2 0x1f3a632c4db039e 0x2a92633c825033e) (w 0x59c0b94aa58382 0x31a60028031005a 0x31ae26b855714d9 0x1824333863f0455)))) (q (q (q (w 0x19440e3422b8c1e 0x124c2ed463f8cc6 0x31be2168b3c98db 0x1d2440580710299) (w 0x184c1ae4c7191ee 0xf94090841e98e7 0x2ce61c58b3898eb 0x31de0fc802703e5)) (q (w 0x1daa63cc58b0b8d 0x8940ba4c7b8192 0x258e4b184e0844b 0x266a63ec2a90d69) (w 0xeb41e6499b823e 0x446303811098ff 0x35a640c109171d 0x72c49440d78142))) (q (q (w 0xabc151829f1253 0xa8c49487b29907 0x3b41548a4a9253 0x321e1868c72990b) (w 0x10223bdc2a70ef5 0x1722644c4970212 0x13ca645c5330a72 0x14cc1b284f1030e)) (q (w 0x70428c41878a6e 0x14ce0cf81e486cb 0x14d428980570a21 0x322c4274c8d8a6e) (w 0x534055814e991f 0x324e2d3887a9923 0x4ba473c55711cd 0x151445b4c9581a2))))))))) (q (q (q (q (q (q (q (q (w 0x155c5738506992f 0x32660eb829c95cf 0x2d9614e8b65053d 0x326634c82691931) (w 0x53a579c31115e5 0xcc1924c9b81de 0x13cc60c84f0993b 0x327e07381449833)) (q (w 0x1e42029c053141d 0x47c0a64a0f85d2 0x323e16a8c8e9943 0x3132651c42d132d) (w 0xf745c44c4d87ba 0x237c20f4ca588ee 0x21ec2bc8ba4994f 0x32ae134829c9953))) (q (q (w 0x32b610b821b09c5 0x303e29a8539181d 0xa82657c0d11901 0x213a403c269100e) (w 0xb443344cb185aa 0xb6445b4cb38596 0x1f0a65bc2cf196b 0x76412f4cb98622)) (q (w 0x32ee325866284bf 0x32f62d484590b85 0x17c265fc2d50fd9 0x17c629a853905be) (w 0x1e42660c10910e1 0x1ac0f24cc3892e 0x10845a18146998b 0x331e33981de9687)))) (q (q (q (w 0xfba5dcc0571771 0x156c45b4a05940a 0x323e64787ec9993 0x33362ff8ccb937a) (w 0x194a665c5fd1995 0x334660d8ccf8c1e 0x14d46468ca30a21 0x138229ac53706d6)) (q (w 0x155c26b8bbf11ba 0x14f418885351082 0x10cc40e842d1056 0x332c4298ccd109e) (w 0x10cc0c345358b46 0xaac2d18535106e 0x61e666884f197e 0x2c7a29ac6d309c1))) (q (q (w 0x1c3c38888db0da2 0xfa246ec4d70e12 0x201c2c981d70016 0xdbc105853904d2) (w 0x61c28d85210a6e 0x216c2bf8ba486df 0x14de38e88fd0dba 0x75a403cbfb194d)) (q (w 0x2c444324b1f9772 0x1e4440e81090622 0x135c60789d71056 0x322c427853d1082) (w 0x2f0c2458521106e 0xdac0c3851f0a72 0x303e5a2875497f7 0xbdc43d4bfb97f6))))) (q (q (q (q (w 0x1b7c377871f0ae2 0x169c2ab853d11b6 0x324c1888716991b 0x20ac5448a0f103a) (w 0x214c2ab8c8d177e 0x322c427853d17f6 0x2104290883709ae 0x2e9238bc1870a3e)) (q (w 0x16a445b481d915e 0x1f5c2fe8716915f 0x1f5c2ff87169513 0x13841a3856e8e2f) (w 0x1c6c38f886b0dea 0x32345588a0f1926 0x155c38b884f0a7a 0x20dc26b8a8910a6))) (q (q (w 0x1f5c28f85211082 0x2bd43f64717830e 0x14fc45b47d785aa 0x1f5c42748378a82) (w 0x7641028b3d0faf 0x263462c4a898e2e 0x9542f8879105f2 0x165464545f18e2e)) (q (w 0x81454487d7030e 0x1fb2102c71703b2 0xb7c64c8b3d1962 0x2cfc4298557119a) (w 0x1c5c0ec82550416 0x294c466420b9082 0x214c080855715ce 0x20ac19785f110e2)))) (q (q (q (w 0x9541058595085a 0x814035851b1082 0x2f0a2f8c717030e 0x14e61b585390bfa) (w 0x40409889cb0c65 0x213c1f382df0546 0xcbc57381c1167a 0x155c38b806b04aa)) (q (w 0x146c420853910a6 0x61c2f8848b040a 0x213c50783e68f23 0x9543c8882b18de) (w 0x14e442988410e2e 0x122c0c382050a36 0xdbc64745398be2 0x14e42ca8433085a))) (q (q (w 0x24ea1b7c187040a 0x273a29cc5c31142 0x323455845f19202 0x1e461b78c0e8e2f) (w 0x1c742bf86dd1749 0xcbc2ab89cf0be2 0x169c4208cc30be3 0x61c28d820a8faf)) (q (w 0xdbc3aa8439040a 0x47c4038c268417 0x146c1b5820b0916 0x1d5421c8187040a) (w 0x1f5c415420b86de 0x10e459e884f0416 0x1e44429836f0eaa 0x8160c382050a36)))))) (q (q (q (q (q (w 0x8142cb82ab191d 0x69c2704187830e 0x116457141a789ca 0x9340f242058622) (w 0x304097419b8336 0xb8c56d420b820a 0xe6c5b48406849b 0xdbe0e0829c86d7)) (q (w 0x15da3aac55d0ae9 0x61c425479184aa 0x16a421f85c2830f 0x41408586128faf) (w 0x201e2d389ce8fdb 0x199a415c3770aed 0x21ea420c2e705c6 0x213e2ab884b942e))) (q (q (w 0x53a1bec3d106f9 0x3d44d248538052 0x26962bc85009203 0x327a507c557139e) (w 0x86c2bb4a8980ee 0x226e188889a95c7 0x15d2159c2b317fd 0x2a2a1cec3a7073a)) (q (w 0x2b241f743a78bf6 0xe8c5924ac9862e 0x1192573c493080e 0x1192330c6610d7e) (w 0xf443d7435b86b6 0x42c02d8130964b 0x2fee084877e96d3 0x2ffe309820506b9)))) (q (q (q (w 0x7840f282290391 0x303e03281e48453 0x722645c04703c1 0x85c0d54c8f83f6) (w 0x327e0358c589933 0x1aa2651c0d10f01 0x4243c04cb18c7a 0x330e62c8780997f)) (q (w 0x2942665c32b06b9 0xaa447741db83b6 0x334e15482a0999b 0x3356189832b18e5) (w 0x2d52608cc110cc5 0x2932529ca0f14a6 0x75428a4a4d830e 0x1694569829e99af))) (q (q (w 0x33661348cd295a7 0xe6e1cd83a30add 0xd72175c5ad05d5 0x176c2ec83a30b56) (w 0x187e13b861e8747 0x93c124c2490cc5 0x117422c869a849f 0xb441658cc68d37)) (q (w 0xb841728662998f 0xd6e1ab835a99b7 0x335266ec47f0ee5 0x322a66ac30d0662) (w 0xec0f04c8b807e 0xee645840b0086 0x786330837f1055 0x13dc415c02d1825))))) (q (q (q (q (w 0xe7421f81e09827 0x64c0c8829c83c3 0xcc402f8350873b 0x322e2a681b8887f) (w 0x2452107c187041d 0x61c37f4915830e 0x24460c389108dff 0x2972178c18705e1)) (q (w 0x61c3d94a5d830e 0x260c380088f67 0x4a007c187001d 0x61c57e4013830e) (w 0x2bee0c38afa95fb 0x2dba59bc187166d 0x61c4ca4b6f830e 0x2b960c38ae4932b))) (q (q (w 0x320a62bc18718ad 0x61c4944c83830e 0x24a610c81aa830f 0x28633880a10221) (w 0x35a088c0090dd5 0x139a06bc671021e 0x125c39e4cdf8a7a 0x338e00986bc99c3)) (q (w 0x24009800f0d91 0x223e4478c2c99cb 0x446009800f0221 0x339e0c9818f0511) (w 0x1a7a674c6f50ae1 0x171a675c0090026 0x328c39e4ced870e 0x33be0228c1a9947)))) (q (q (q (w 0x338a678c03f0815 0x199a671c009001e 0x1d8a679c2cb05a2 0x2ec6664cf585b6) (w 0x33e6198840a99ef 0x172267dc4d709c9 0x34c3a24cfd8a9a 0x1d3a67fc93d0e76)) (q (w 0x224a680c7e701a2 0x34162fd8d0388fe 0x26dc1504d0799fe 0x7346694d098322) (w 0xca460e87ca99a7 0x3436084812c9a17 0x1de2087c10f19f1 0x3540504cf985a6))) (q (q (w 0x61e17881868143 0x24009800f0029 0x1e5408487589a1f 0x11162d484449a23) (w 0x3352689ccbf0e89 0x9c46024cd588b6 0x5fc0c187269a2b 0x11fc11288828e4f)) (q (w 0x3c67548838bf6 0x345e18c8c7299d7 0x301268cc1090f2d 0x2ac3754d1b84d2) (w 0x347e164820e9a3b 0x1dfa643c313190d 0x33c3094d21892e 0x157c2eb4d238182))))))) (q (q (q (q (q (q (w 0x227e26c889e9a4b 0x349e60e89ff18c9 0x101a694c55f0ae1 0x19aa43bc32f10ee) (w 0x88c10744d989b2 0x9fc10b81a89a57 0x321c309889e9a5b 0x136244fc3130622)) (q (w 0x220c0c344d98c26 0x34be47787809107 0x63c3cf89170f79 0x30b444c8a5e9a63) (w 0x342c3fd89f69a67 0x34cc3f349f78fd2 0x14524fbc7e913ee 0x34d628f8c45988a))) (q (q (w 0x34de28a89ff0a25 0x34e63ba80cb0ead 0x34ee05d84971a5d 0x33fc69ec9510fe1) (w 0x22646164d3f8fde 0x22663f487cb1116 0x14f426b8b111859 0x14843f487e7128a)) (q (w 0xf440808c430a3e 0x10e40a44b118fde 0x14846214d4182fe 0x1fa40e08d329a87) (w 0x22626a2cc050542 0x17bc62185550a3e 0x1d140848d450b16 0x350c3f38b111a82)))) (q (q (q (w 0x1fbc3f987810bfa 0x1fc26a2c3d11006 0x351440187f31a0a 0x2d143f74d458916) (w 0x351461c87f319fe 0x1d2269dc0bb1a76 0x2994697486190c2 0x1af2697c10107a2)) (q (w 0x351e08d811712a2 0x183a6a4c7cb080d 0x73c33389f70216 0x320c15182110382) (w 0x1f7c16f82e705c6 0xcac5ff87e68423 0x2194203810b1a16 0x1c7444e837d11fa))) (q (q (w 0x33c10888630e36 0x34bc6a087450182 0x2ec69883d10b4e 0x30e43f787df1a76) (w 0x1f9c5ed84068423 0x147c29087e90f96 0x8443f885ff031a 0x30e43f78d3b07a2)) (q (w 0x2f6e53287808423 0x34fa5ffc24313fd 0x30e4108876505b6 0x1746678bd88423) (w 0x226469988770462 0x33c08487df0fd2 0x10e428f87450182 0x1e044a28b3f1886))))) (q (q (q (q (w 0x7641e88d430fce 0x84461c87f30fde 0x42453242119a76 0x1e4a667c7931907) (w 0xdec3304d0b892e 0x176c1d484431a5f 0x1c840bd817707e6 0x29941748647113a)) (q (w 0x1e4c35d86b30d72 0xf4408089ef10ca 0x1c845294d339012 0x294e35b86b90dbe) (w 0x210c3c9810910ca 0x5a46858d331a36 0x84447780e90eae 0x20e40cb8b709a67))) (q (q (w 0x346c42189c91876 0x4aa430c3d110c2 0xe46394bd997b2 0x176c00c81530752) (w 0x4ac0bb817b07e6 0x18f4323889d0e42 0x116c35d86b30d72 0x4244f7886508be)) (q (w 0x1d5c3c9849705d2 0xf44699877510c2 0x2ab200cc8090422 0xa1201cc31100ce) (w 0xa741788153835a 0x384079880b039a 0x215c3de82691006 0x334c405445b8032)))) (q (q (q (w 0x23bc07680dd0e92 0x277407e445f84d2 0x100c1f580ab10c3 0x2ab40a98186955b) (w 0x215c22d845f1006 0x6613487bd0032 0x232428f84d50a29 0x27ec5b883110f1a)) (q (w 0x2994092878b039a 0x40413483d10806 0x2dc43c64153832e 0x34ba22dc3d10f16) (w 0x176c22183a905f6 0x1c840bb817b07e6 0x1acc35c8647113a 0x125c4f788650d76))) (q (q (w 0x17fc4de43a987a2 0x1e5422d851f08bf 0x49434c82df0752 0x25c44e4819702a6) (w 0x100c08088ef01c2 0x6415981690422 0x203c184894c82a7 0x23bc07080f305ea)) (q (w 0x1ad41508191039a 0x9a42e8815312ee 0x1ffc46441538032 0x211c28f851509aa) (w 0x27ec178883d16e2 0x6b40928699039a 0x100c4b889c9032e 0x26dc070826907a2)))))) (q (q (q (q (q (w 0x6b452e445b8806 0x6440e686c112e2 0x384079845b0542 0x844159815311de) (w 0x338a0a9c01904d2 0xd9c2d082db0bfe 0x4dc00a836d06c2 0x2184055811b01da)) (q (w 0x100c1f588ef0156 0xe72159c1530032 0x81c106839d85ea 0x338a159c5d10566) (w 0xd841b382db12a2 0x3b406e801506da 0x324c4ea850688b7 0xb6c3b8832f0aae))) (q (q (w 0x41464383f2901f 0x124c28386db113a 0x155c430c10b091a 0x21141978a6714de) (w 0x203c1e88759101a 0x2bc5268592901f 0x272407e81ad09ba 0x116c407896512e2)) (q (w 0x7040c881cd11de 0x346c4bb82a105be 0x9a410883eb0566 0xbc2159c1530032) (w 0x25944b886c1035a 0x116e0558269053a 0x1b2435e84611421 0xc241838bc9002a)))) (q (q (q (w 0x116c0e789650d82 0x23bc055810104d2 0x84400c81530566 0xc08d80fc88b7) (w 0x2c3422d480f8156 0x54c1f588ef101e 0x83c53486c082a7 0x27240d684dd030e)) (q (w 0x734143896512e2 0x25dc35a82a10322 0x6415981531a36 0xba41d4401984d2) (w 0x25120a9c1010f02 0xace44e83f31a86 0xea608083d117b5 0x319445b8cad0fcd))) (q (q (w 0x15742af85790882 0xbac1bd85550ff6 0x1c841f985db0bb2 0x1acc35c889d10d6) (w 0xf4424b89ef10ca 0x84416f87810fbe 0xea40a942eb8032 0x54e0b480190422)) (q (w 0x2194159c2b30d65 0x35143f983a987a2 0x643f7821102a6 0x17fc0c644418202) (w 0x4dc4ee80fe88b7 0x1fcc58887f117ea 0x1fbc20183eb02a6 0x54e22080ab0032))))) (q (q (q (q (w 0xbae0a982eb0545 0x147c43c8bff0ed1 0x1106150858f0546 0x125c38e88fd1a91) (w 0x11041e8878114ee 0x643f781530ba2 0x26de4a88d12929b 0xbac4db894d0fe1)) (q (w 0x2262175c0190fde 0x17f43f385ef0aaa 0xf441d4848b1a86 0x2d143a243a98fde) (w 0x1fcc3f783a90212 0x17940c643a98f02 0x1fcc1d4851f10f2 0xa84151858b05d6))) (q (q (w 0x54c00c87ef0422 0x1f9c5788a1a82a7 0x7041e889f685d7 0x21842f84899839e) (w 0x168c21c87fb0e8a 0xf443e582eb0a42 0x7043f787df0422 0x22642d381cf0fd2)) (q (w 0x148422d48618032 0x1fbc3f481c105d6 0x84443087f1039e 0xbaa22dc01902a6) (w 0xbae3f487ef1a86 0x7040e7845b0fe6 0x54e00c821102a6 0x286c22dc9f91561)))) (q (q (q (w 0x14843f487cb0fce 0x1fc42ff818d0a3e 0x162c1d4486185b6 0xacc61643a98542) (w 0x70417542b387a2 0x1fcc15981010752 0x1d943f487ef10c2 0xace108801902a6)) (q (w 0x1fcc159851f1885 0x8440a9876510c2 0x167a00cc0190fde 0xa9c3f741538a3e) (w 0x6600c8211855e 0x1c32159c0670e69 0x83a175c3c90796 0xc5c33043a982b6))) (q (q (w 0x1d5c69c898890c3 0xf44447893a9133 0xe941958b76911f 0x25362a6820e8657) (w 0x14d230cc6191275 0x24ec30c86ab0af2 0x1c435e45358a7a 0xe342a9461980ee)) (q (w 0xfca4dbc4f509e6 0xcbc558445b88b6 0x27de2b6834e93bb 0x2c72532c6810df5) (w 0x15542894a678f3a 0x246c1924a698bae 0x27d64fa86ba9237 0x13d42798033187d)))))))) (q (q (q (q (q (q (q (w 0x9ac0d6820e94df 0x325a135c287051a 0x28641f74aad8a86 0x2b3656683ee9433) (w 0x2bc62bb839f0ae1 0x2c4635d863d18b1 0x19c12c8b170261 0x2c7612582f8962f)) (q (w 0x2442574cae90261 0x4243c94b77864a 0x234e29088d297b7 0x2ffe24f84a50e19) (w 0x44250cc3111431 0x262a61dc46d08f6 0x30b451b86b3113a 0x262e26b831107a2))) (q (q (w 0x19ac1f9827b09c9 0x6213dc89d10d6 0x28de42a866b85aa 0x101a61fc24b1a51) (w 0x36c30c4c978652 0x5fc21c814d1a82 0x1c1c0bf88f71a8e 0x320230cc0190872)) (q (w 0x3442018795135e 0x19ac30c87590032 0x145a30cca370bfa 0x73c22045178aaa) (w 0x232430f86a4995b 0xcd45b5461f87e6 0x1fb41ae4cd38926 0x28dc15786189a27)))) (q (q (q (w 0x2d5c08b86a08c33 0x10e40bf88f71a82 0x2ec0698d010ede 0x2fb44054d2984ea) (w 0x5143cc807703d2 0x2154667885697db 0xb5442a4ccf8eae 0x34ee0e78d349a67)) (q (w 0x7040e78a5f1085 0xa8c2f288789a7f 0x14d26a1c1cf180a 0x27ec18245358622) (w 0x352628f8d429a8b 0x22da6a5c51d17dd 0x202a6a6c45d08b2 0x15e41d54d4f84e2))) (q (q (w 0xeae2f8832f10b6 0x6325cbcb971859 0x45c1504d518a42 0x35561578b449aa7) (w 0x1d6415c84390b41 0x355e51b86190cd6 0x2df26acc2af02a5 0x135c1978bbf13ee)) (q (w 0x236c3498d59108a 0x2a041f986a50d56 0x19ac1e88d511076 0x186400c8d5701a2) (w 0x14842cf4619946e 0x27de230873a8cd7 0xcde19b833518e5 0x16ac2ae8ac90cc1))))) (q (q (q (q (w 0x24ec49885db0af2 0x1ae444e886b0e42 0x125c17488650d66 0x5fc5f681010f26) (w 0xf4405d80d30eea 0x202430c85bb0032 0x30142c78518946f 0x176c08083290aaa)) (q (w 0x125c1748865080e 0x1a9443a88870f26 0x148c0e78a3707e6 0x215c18884df07a2) (w 0x2d52291c6190bf6 0x24c251bc9dd13aa 0x21ac39084e50af2 0x2fbc35986b9032e))) (q (q (w 0xc44080813d10ca 0x353c60244e5892e 0x13946384a899512 0x5fc3cc8a89022e) (w 0x139605d80d30eea 0x101c2ed83290a2d 0xfcc3528875110e 0x28dc42181cf09ca)) (q (w 0x148c3c9849705d2 0x641e885fb10ae 0x13963ab83110c32 0x145e1978a53080d) (w 0x319469382430545 0x215c28b8843039e 0x1c845aa88428a2f 0x1dc0d986b91a96)))) (q (q (q (w 0x145c080874910ca 0x215c3c9849705d2 0x20e43ab83d10bf6 0xfca272c61909ca) (w 0xab427245238042 0x21841f844e58eae 0x218644e82d307e6 0x215a18bc3171a2d)) (q (w 0x28de30c85fb1a16 0x15f62c0857d0c3d 0x30fa133c267062e 0x18241ae86630a7e) (w 0xb2c30e8a990c26 0xc5c1f986af05a2 0x1acc678812e862f 0xfc230fc10b0c6a))) (q (q (w 0x2102529c3f31a5e 0x18c6894ac98c1e 0x1a4c1a78351078a 0xf4464383f30d56) (w 0x3445c74bed820a 0x1bc418b4b8f8032 0x1192133c26710c2 0xc643f686c305a6)) (q (w 0x3441e883f307e2 0x31b417b8574862f 0x21d444386f506d6 0xd5c18b86a50d56) (w 0x41408582670aba 0x18642dd80d1171e 0x2c92133c3d10032 0x2b242ec42f781a2)))))) (q (q (q (q (q (w 0x187444382d11532 0x34417b86af0d4a 0xbde2d5810b020a 0x92c18bc55f1199) (w 0x183c16886671082 0xbdc132857d0632 0x2e3c082810b04ce 0x99600c80d107a2)) (q (w 0x640688c810f25 0x1dd2133c4e5146e 0xd5e68282f785a6 0x186400c8d0b10ae) (w 0x110c165815886d7 0x19043c982e902ee 0x24ec1a783310002 0x1adc323889d0d26))) (q (q (w 0x215c43286bb0d66 0x3141b5880907a2 0xc4426783c101aa 0x1dd40bf861908fe) (w 0x99c3ab801901a6 0x34c3ba86191a0a 0x21dc42140018032 0x2b320acc0591512)) (q (w 0x186449885a50af2 0x1e4c1e8831104ce 0x1ae444e886b0e42 0x139642b88650d66) (w 0xab444180850e91 0x1c340bf847f0f7a 0x427284a5093e 0x6405d80d30eea)))) (q (q (q (w 0x61b587570c32 0xf4443289470d65 0x512000c36b0002 0xf44156879902b2) (w 0x1dd40bf80bb06d6 0x4080831101a6 0x29ca0a2c0190eae 0x210c16f8c050b1e)) (q (w 0x34fc194832f0546 0x21d446d8887080e 0xf4418883f30d4a 0x1d5c08082ad10ae) (w 0x60a2800106d6 0x34143ba82d30031 0x1772000c0010c32 0x215a0a2c2e90aae))) (q (q (w 0x1dd419781451a0a 0xab46a5884301a6 0xba45aa41458eae 0xbc45ff8a8a82b3) (w 0x152c2a6815910ae 0xfcc22b830b14fe 0x22743de83d113de 0x219435c87210d66)) (q (w 0x1ae436f8721028a 0x352c42188650d6e 0x1d243c980770366 0x31920a2c757055a) (w 0x56442185db0aaa 0xba443286b90e42 0x171c0698c3289cb 0x61c682854d0eea))))) (q (q (q (q (w 0x1e4c27288570b5e 0x1d5c15687bd028a 0xf442e88516828b 0x158c42d884289cb) (w 0x1a9425288751572 0x11b423d83f10e1a 0x1dd42e380d308ae 0x16bc0c38d050a9a)) (q (w 0x51408084e510ae 0x1d5c3de83d1055a 0x20e4133801906d6 0x3202000c6190002) (w 0x12546974145892e 0x22741f98c81091e 0x42409689890c6a 0x16ec1e881690f26))) (q (q (w 0x406888090c32 0x600c82f70032 0x262431a8d2f15fd 0x17fc30c4187825a) (w 0xabc65642678002 0x13961e2866086d7 0x1a94346834f07de 0x18644a880008a2f)) (q (w 0xcbc46d85168afb 0x1d3c3a8831113ba 0xf442be8d511ab2 0x99c00086190b76) (w 0x64068867101a6 0xeaa2bec48d0926 0x35643a843ab8aae 0xf441d585d992a2)))) (q (q (q (w 0x34413380010c32 0x2e5a2bec57d0032 0x135c69645dd87a2 0x19343298c1b0b02) (w 0x1a4c1a880630c1e 0x1a94355861d11b6 0x190664383f30d5e 0x35443a7831108b5)) (q (w 0xf442ec832f12a2 0x1e666ac878c88b7 0x218624b82670002 0x19043a389f9155d) (w 0xcbc2ee81050216 0x124c246845b10c2 0x186400c81d907a2 0x116e2be82670002))) (q (q (w 0x3564419880104c9 0x176413380011aa2 0x18641e8845b0756 0x1682132c2670002) (w 0x21ac566445b855e 0x262c35985a5113a 0x135c18883d1185a 0x9ec2d28acc8afb)) (q (w 0x5e213dc89d10d6 0x1b6c52f888b0ab6 0xc4426b857d04f6 0x5e606a832f07a2) (w 0x5e41578d511a51 0x5e62ec867103b2 0x1b6c4ad856d1115 0x135c5be827b0d1e))))))) (q (q (q (q (q (q (w 0x2d143a7456d8622 0x15b41578d51107a 0xf442ec832f02f2 0x123c5c5818682f3) (w 0x3564400878d0212 0x18f406885bb07a2 0x2f0c1f983990d5e 0x20cc42383110b5e)) (q (w 0x3441e88d511ab2 0x194c67741878916 0x414085860f0db6 0x135c2be81a504f6) (w 0x3441e88b710622 0x4242ee427b865e 0x35443c5457d81a2 0xcbc2b6857d0bb3))) (q (q (w 0x5e406883d1030e 0x1864000826704ca 0x9ec2ec41878032 0x101c359889d0e8e) (w 0x61c6578799065e 0x640ec83d102f2 0x99413386190002 0x61e23685ca82f3)) (q (w 0x2312132c8d70e85 0x1c1213dc19f0622 0x115c1f685cf0a76 0x15b61dd8a8a87db) (w 0x9ec2ecc5811191 0x794328824e84f7 0x10145f642298452 0x67c188827a849f)))) (q (q (q (w 0x19064fa8c2c8c33 0x1c0a3a3c2fb190d 0x2a144ae470391b2 0x20d41888b7c8f33) (w 0x21de0ea880a90c3 0x13c62788c8b09e9 0x220e46d8887141d 0xfa211dc23b140d)) (q (w 0x5143c944498892 0x1d3c0a2878a92bb 0x306410e84f29317 0x27be0a2877e843b) (w 0x1dfa4fac9510ea1 0x28de31e8a0f9a1a 0x15c22d0c2b10b41 0x25443ad4a738de2))) (q (q (w 0x2a2650a8b84950b 0x2602545c9510e85 0x182c1f94aaf80ca 0xea305c31915a2) (w 0xea564c6570d66 0x1c8c38e894f11fa 0x25362d9894c8077 0x2b362a584870b8d)) (q (w 0x171e2e385871831 0x2f942b883790dc9 0x2274470888495ff 0x83c2b38a0696e3) (w 0x16cc2a5854d156a 0x1f142e585cf0b62 0x146c169877908fe 0x2ad61e88619107a))))) (q (q (q (q (w 0x11fc0bf8bab14d5 0x34c3ad87790872 0x2ad655a80bb01a2 0x278443880a919a9) (w 0x343408486331312 0x25443c5874f00d6 0xf4430c88350ffa 0xf4430c8d050ede)) (q (w 0x274c4aa89808153 0x1d7439d806b0212 0x10e4169825507a2 0x2eac28d84db1a0a) (w 0x2e4a054c0a90ffb 0x254467f49e18b5e 0x10e467f4b7d93c2 0x2ad45be80a8970b))) (q (q (w 0x2b1656285ca8153 0x172c236847b1a1d 0x2b1430c80d313c2 0x1ff24f0c5af07a2) (w 0x27845d58d05170a 0x2a42458c2f0ac6 0x25342e740a9956a 0xb2c33947fd8b96)) (q (w 0x95403589bf0416 0x1aec168894f0c7a 0x1acc44e83f30626 0x2a141e8832f080e) (w 0x1e5a4a6c8511022 0x15f605488470afa 0x15f43ad84391775 0x211c23f894d0916)))) (q (q (q (w 0x2a122beccf90152 0x1aca2bec57d01a2 0x1534178494d96e2 0x253420349e1960e) (w 0x32043c6494d865e 0x16bc1e8894d0ea2 0xb4c3b8494d92a2 0x6740828672956b)) (q (w 0xb4c13f873b0596 0x141c2c0852f0602 0x187446d82d1174a 0x221450886af0d4a) (w 0x115c4a88ab5065e 0x122c6178555112e 0x15f45be8d03129a 0x23844c440a98152))) (q (q (w 0x16bc1e8877f0212 0xc0605487dd1516 0xc042bec0d11515 0xb4457f40a98152) (w 0xc0612a86ab0dea 0x23861e886191315 0x1c0c7891b09e1 0xc19284f09237)) (q (w 0x276c2b3854b132e 0x7fc0e98a070b8e 0x136c48d84f18ffa 0x100c1f588e10a36) (w 0x171e4a8847f0152 0x1d723fec2d30edd 0x246e0a288e185a6 0x246c4a6c2d30e75)))))) (q (q (q (q (q (w 0x7044df491b8872 0x1ff448d8baa9317 0xf4430c80a90b8e 0x12341808a528b8f) (w 0xeac3c643018926 0x20fa3fec14507a2 0x14b42978a97103a 0x187c127812e903b)) (q (w 0x294c357889d0c7a 0xbec4b6424f87a2 0x124c246824f05fa 0x16ec1e8806b0ffa) (w 0x93e12a881d02d2 0x1d442ab83010755 0x95440e824f0ce2 0x5a41e886190b76))) (q (q (w 0x4143a3424f92a2 0x1ac2ee896d0216 0x123439e832f07a2 0x2ad41d584970926) (w 0x25441e88255103a 0x93e05485c7049e 0x150429f8cdb0745 0x1c140c286090142)) (q (w 0x1b4c564840710ca 0x1aac44e8875110e 0xc440cf83d10d4a 0x314068867101aa) (w 0x61643583ec8143 0xd2c3298c470391 0x249c0f284070c1e 0x195c35986f11592)))) (q (q (q (w 0xf44050893b030a 0x34433880c501aa 0x328a0c2c19f04aa 0x34040c283ed892e) (w 0x13c20c2c0d10ea6 0x11fc0c2851b09b6 0x100c1f58cff0e82 0x13ec12780d10152)) (q (w 0xfb41d5418592a2 0x254406883d10ea2 0x616054824f030a 0x2a40c289ef0e85) (w 0x2a60c2857d12a2 0x2b1a0c2c1971301 0x2f92127c53f142a 0x1bd40f284070696))) (q (q (w 0x1c7438f894f11fa 0x93c33085d50e46 0x21b43c8424f84aa 0xfb629f83c5158e) (w 0xf0c1d2855d1419 0x13c61258cf2874b 0x286a054c5ff0151 0x34343c0457d89be)) (q (w 0x1ac65f86408b8f 0x23c45a245dd8fd2 0x1774382c7450c3f 0x171c38245dd8fe6) (w 0x1fcc2be86af0c7a 0x158c61d85ca8afb 0x1f9c28d84db1662 0x1f1c1e885dd0afa))))) (q (q (q (q (w 0x2a43f985f90b5e 0x171e093861e8afb 0x2a43f9857d1a0e 0xf1442083a28afb) (w 0x82c30784050fda 0x274c55989430336 0x9541e8806b0c16 0x1d12105c311087e)) (q (w 0x2e3462c43a392a2 0x1ac3c084970212 0x15f405487c70746 0xe8e2b28a068153) (w 0x331a2acc5591991 0x39c4b7457d84fa 0x16ec1e883008bbb 0x215c1ab87ee8603))) (q (q (w 0x50c524460b8152 0x36c492414398ba 0xfa2226c44d07d2 0x1e420afc0b702be) (w 0x10f41e08a530d4e 0x36c0a183e90996 0x9bc491815f02de 0x16ec1e8840307d6)) (q (w 0x5fc23f88091092 0x50e3ba8c350a76 0x2de05b845107d1 0x1aac1e286f50f21) (w 0x325a0afca53116e 0x159c38e851911fa 0x10f42d5870d1262 0xf4411381d302be)))) (q (q (q (w 0xe9440488490b76 0x46c62e415f84aa 0x113405b814302de 0x152c0af820f1246) (w 0xfac61a853b0a9a 0x9541d287bd0806 0x1dd40bf84db08fe 0x227c13b82288287)) (q (w 0x101c62f810d0692 0x227447e83f310ca 0x1c8c38d871d129e 0x1d5c0a185a51262) (w 0xe9441c8793028a 0x182c16582d105a6 0x1f6412a83d10c32 0x2a442488090fde))) (q (q (w 0x174c448414389f6 0x16ec246830114a6 0xf4430c82d3074a 0x182c0a1815f84aa) (w 0x212440487ef0fb2 0xeac42141438152 0x21241e8815f0286 0x182c3ec87ef1012)) (q (w 0x2dc16441438152 0x183a0afc26f1246 0x16ac67989310076 0xfb412786610abe) (w 0x1e4c24b80a11276 0x21242dd83d11072 0x9f406280d51012 0x34c3ec8255074a)))))))))) (q (q (q (q (q (w 0x43c43a85168143 0x22dc307830d0662 0x59c113843d19e6 0x164c2a68271041e) (w 0xb442dd83d10b9a 0x100c05b82c50596 0xec26c416787d6 0x59c2d289310e36)) (q (w 0x28426f84db0f26 0x1ef4404884907a2 0x9f413c80c501aa 0x5fc0b78255074a) (w 0x1f6423f80d10eae 0x13ec06987750176 0x15f43398a308077 0xec421832f0aae))) (q (q (w 0x212416882cb0c16 0x3543ec82551012 0x2a43f78143018a 0x2862a588388077) (w 0x266a062c2690ef5 0x9a464240d38856 0x8a62138ca482cf 0x3002127c2a71a35)) (q (w 0xbfc4864277855a 0x9f61eb8c5284f3 0x35a17fc1931a11 0xabc6a440d78212) (w 0x9ae673826a8603 0x20da1a4c52b1559 0xbf419b43d78a56 0xfb62968558866f)))) (q (q (q (w 0x2b4a226c2ad18e1 0xf0c19544518b16 0x78654b81e08657 0xffc27782231761) (w 0xa1c2c585cd0b22 0x121607b828d090a 0x257a26cc5ff13ad 0x1ac4c044ef90ce)) (q (w 0x2c9c12a8a850a2f 0x1566155894b032e 0x117e2ac851b08bd 0x1f74468851b164d) (w 0x117e05482ab08be 0x15660e08255137d 0x34c4476813705fd 0x4dc4f08b26826f))) (q (q (w 0x17e45fa86b116ca 0x4de13482ab04ea 0x1d6c0358d190c81 0x4dc42387dd12a2) (w 0x117c05483d10806 0xbfe23f8a8c826f 0x82a22fc53b19d1 0x253c443869308ce)) (q (w 0x1aac17e84050c7a 0x274c4b686af0d4a 0x1ac1e883110f5e 0x26f40a2851b0f16) (w 0x253c4df420b8bfe 0xa841a881c10d2e 0x404082810b0e8e 0xcbc1d58641091a))))) (q (q (q (q (w 0x954195881d0f1a 0xf4415582690416 0x5aa0a2c14500d6 0x1cec3d2873d0202) (w 0x174428d82ff0e9e 0x9d447885ff137a 0xeaa0b5c951028a 0x25440b589f519c2)) (q (w 0x9920a2c14507a2 0x5160a282ab13de 0x4da0b5c3c919d5 0x6209bc0a9028a) (w 0x1d4c0bc41458fd6 0x14ac29788608417 0xf442ff8d5102f2 0x19c0994137826e))) (q (q (w 0xcae24b815884cb 0x1d8a0c3c5b1030d 0x215a202c2d31726 0x119e09b875712ba) (w 0x50a2bec58b0549 0x50e09b88490002 0x21da305c6a90fb1 0x23bc150892101ba)) (q (w 0x102442d81011086 0x15c230cc2a904d2 0x70445f461f8436 0x2f941e28c548c83) (w 0xb8c17385d3042e 0x260437a867f05f2 0x95403586390c76 0x202442487d90c16)))) (q (w 0x3740ea8306842f 0x114447782a10b26 0x20e40b384db0e92 0x210c44e87210f5e) (w 0x18641d586b30d72 0x215c13487bd07a2 0x4dc0a184670552 0x114609b88571a16)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116985623434682453),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,761166616981053492),(15,13134568224769045602309),(18,70124486754712069675851909),(28,563005484462972945),(29,1139509673046237269),(32,10551960982613777399815),(34,1612345298024325127),(41,7969822193993922060423),(61,756695457309204614),(62,9887945740058838016004),(66,8117490718327281188997),(69,47525377332660032134062992879830302726),(80,1139547061073059940),(83,12544200348019135275027),(84,9335173996571569872981),(90,981902380739747991),(91,117661972979867),(94,168797668150216573936684183442075429158916),(97,1035946675980648595),(98,117110136447109),(99,1261023840260128773),(105,122060220833945),(107,26296055177628833498177540),(108,207993875794555024665588318212),(135,1540278906819698695),(136,981897982156111924),(155,1139547600761561108),(161,1139509667610402836),(162,810740847498403892),(169,1153058409308160169),(172,1720444883556876319),(174,9224371956933029240979),(175,9224389968032534347963),(179,125906229338245),(181,8043721780620946448424),(188,92915846799445),(194,6087641739647932071944),(195,17181941979),(196,1153060607324954784),(197,139102651064468),(198,140754200363177),(205,1333121018059104264),(211,881501563282706316697627066372),(212,10773348923201055662084),(213,10773348927599370608644),(220,810742502202318980),(221,1026915284316102788),(222,1026919682362613892),(223,1026919682631049348),(227,1324083581899038726),(228,1324114368627269638),(235,1035923583082487942),(237,108202919603131817482592293),(238,886464203846024866999950450725),(240,111225750624969260362235932),(248,972895731106496665),(254,1806001728584532012),(258,1531292599561445461),(261,761191905748492312),(263,102266259734690),(264,12416524340),(267,74959599494125160558174228),(270,71335183677961894102442152),(274,8744747577974843482260),(276,139102651064453),(277,214020291254243630300654520572190951052600703864324100),(282,130870278536229392593764366),(285,1044962122512343215),(292,14610298719827592052777),(294,210015244632123),(295,127005741097110),(303,97318457409577),(304,105015240130704),(306,153933305774097),(307,1157518020081016917),(309,828761848916811924),(315,1044928033289609351),(316,32039670540121858879045636),(317,250089580634885928402423152660),(318,1540281106178498585),(345,136349105725449),(354,124258908332187),(355,1153061707239088283),(373,136354073288849),(375,14757962747159198941214),(376,140200551743650),(379,16644276277),(383,77380587534759446472622237),(384,9482775008696390197398),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,124804368744580),(391,195719848419405),(394,1477236207812411397),(395,572008833883701295),(397,11953940565911115702276),(402,116561924366468),(403,125358017388676),(405,1720444883556818975),(411,262474421489161483201370275844),(412,12027736550504854511622),(417,75264413966151874183225470),(418,126457663250566),(420,37782953658532082238308398),(427,140204713115701),(429,1567320846287626268),(430,15053020595190753755202),(432,923326993851793540),(434,1071983720075411495),(435,932334193106534532),(437,1144051210053296278),(438,986377388634980484),(439,104465954127911),(440,119860593524899),(446,15385147574503235821645),(448,125357547167876),(461,202317387915335),(462,1144016572282945699),(465,1148545463832322223),(466,69824827482160),(467,140204712902846),(468,6420241645857810899091),(469,572013783833829458),(491,32946955232168386186657838),(492,1540287703248216083),(499,572025879065509936),(500,981902380739747986),(502,33551491928950896100589612),(514,9335178538104348123176),(522,163279154626568),(525,14966907031),(543,1477228511097069575),(544,76775977064510340285644950),(546,126035128804232467466305562),(548,995413179621859474),(550,74961370570743159851262098),(551,122608030015634),(552,1144053399412187156),(554,1148538865957093530),(557,140754200232105),(559,233662126604336),(578,1139527816062607517),(600,139104999956641),(620,139104932765880),(622,15436906723),(626,307041169708493862060008423452),(631,1153060607123431581),(632,222108462784561),(646,1771072099553237975048),(647,1148555905367113890),(651,216195324518277140),(657,12544168821173281521669),(665,10920927384338698674184),(666,563005484933226578),(667,1724939137335410775),(668,37783433354955438108090450),(675,1603350193599430733),(676,13429788191944442740780),(679,8449626711987856973988),(680,130307430383788),(681,138554371571884),(684,162738928427033),(688,13503584176538181550119),(692,131407076245678),(693,139654017433774),(694,9445881522748531531966),(702,138001461330070),(706,1896082519909613618),(720,140754200232089),(732,1144052860663316666),(739,140204443902004),(746,1720444884026613847),(748,30528513261094473547677716),(750,8117288054694513614981),(752,1157563659545428159),(760,572024229798330455),(763,1148555358832672879),(769,1751936540138848260),(770,1153060607123202196),(771,1769950938648330244),(772,1787965337157812228),(773,1261144246380077076),(774,1769972931565568044),(775,1823994134176776196),(776,3318039),(777,1842008532686258180),(778,7748447747163028619411),(779,15384967400829044949012),(781,563005484933226532),(782,3547445),(783,202317521879085),(784,3318029),(785,3318031),(787,3514641),(788,14499618272979467206722),(789,9482775003198496850098),(790,1261054627659587589),(792,9297848145814540156980),(795,3449113),(797,3514649),(798,3547417),(799,32038674249289998237229062),(800,1441249747360153639),(801,3383583),(802,131403989008559),(803,3547423),(805,3252517),(808,3252519),(812,3449129),(813,972895731307806868),(815,2924887),(816,307041169708493860410606764060),(817,1783483730447679532),(818,14942340130748496445506),(819,1819512527466643500),(820,1842030525603495980),(821,1153058409173942441),(822,1153042465383112864),(823,1616862093402497118),(824,548888),(825,2150190453584585897409895756611588),(826,279249567927812104),(832,3547457),(833,3318109),(837,15053002578593220976646),(840,3023177),(841,3481929),(842,2941257),(844,136901949825159),(845,119688268305299409180672066),(846,80273342496875),(847,756685010740740136),(848,1026900988382969956),(849,954843394345042004),(852,153934379556884),(854,3514709),(856,9445881522744840306863),(858,101167217893526),(860,3514711),(862,1134987379439861884),(864,1143994578694602878),(867,963850593599782998),(868,1035908187637710950),(869,684627416702812184),(871,15385071001765033975876),(872,3449189),(873,3481957),(876,2941225),(878,3449191),(879,3481959),(882,307042076661112988414421516332),(885,810728206269186100),(890,3481969),(891,7969822190145161576581),(894,101715093651496),(895,1040435979876663446),(896,1121479879092576280),(897,7221300467344781963859570448474132),(899,16912711733),(901,3416445),(902,136354073264332),(907,572025879065829446),(908,1337628469735735332),(915,88520953921552),(927,1121518367436087446),(931,32039855016569794759639046),(932,136349710737540),(938,1657394487230062640),(943,9445872495206566863053),(948,1044962122311188649),(962,80273342496798),(968,202317387923497),(972,9261292445234313199757),(974,140204713124045),(976,9445872497405791477908),(977,1153060607325020308),(978,9372067511108141121686),(980,1026939476591943827),(982,1878056575655616589),(983,1531279404348096532),(984,14021056788617746849869),(985,9408668237791386419350),(986,968375086901174407),(987,7859069664260307075112),(988,202318528946193),(989,76775977051016584639086727),(991,923346236244992154),(993,13134545706772720951337),(997,1035926876180766772),(1003,1711436585126060123),(1008,119998505593084561080893444),(1014,15089828501747556081668),(1019,122407650373614628820762655),(1021,1035926878865449012),(1023,1144039658134085701),(1025,12148088980),(1026,12080873597),(1027,1720444885033345118),(1029,136349240836228),(1031,954848893044170887),(1033,810732055700734004),(1045,98967322140813),(1056,1819524075560099884),(1061,115465624213971494951764030),(1063,14094924830806597222462),(1065,65289263105105319632732293),(1069,1540287703718486098),(1070,1139547059999383580),(1071,104465954152598),(1073,1720444885033271358),(1074,1540282755446382614),(1076,1860056471401291838),(1077,3416421),(1079,1265563178176659478),(1080,3468379737509561810952),(1081,9408812373322977894598),(1082,3383639),(1084,1071984270166614182),(1085,1720444884832018494),(1086,1153061708313116883),(1087,2810137),(1088,1265563178176757782),(1089,1860056472005361702),(1090,1531274456680013844),(1091,3383679),(1092,4612235516961729675312),(1093,1612349146651205702),(1094,8117540287063797440665),(1095,3800484193329906098198),(1097,140754603188444),(1098,1544781406935744532),(1099,17114833116),(1100,74959156884855732812005398),(1101,1603336998386032676),(1102,3416405),(1104,3121493),(1105,115465033918161135172050969),(1106,120960709206164),(1107,140754603188460),(1108,2810177),(1109,689132662241525788),(1110,3137905),(1111,2535605765745535260714062871642156),(1112,9371635122109512581172),(1113,1148536666665402518),(1114,196270073970736),(1115,262470492037476332793191841836),(1116,140202162569369),(1117,101167217746067),(1118,117110337872019),(1120,9335025395928627650708),(1121,3416373),(1122,25692699239112873404039188),(1123,2924885),(1124,30528992889958886600376340),(1125,1071984270166769833),(1126,572017632124321840),(1127,25703202864),(1129,1153058409173917865),(1130,972895730301034646),(1131,139104932528281),(1132,140754468700269),(1133,3383655),(1134,14056914439506230026281),(1135,116010826121366),(1136,10469416990),(1137,1531270607113969684),(1138,17114833109),(1139,4686036001307274756144),(1140,140754468946077),(1141,959367887847833757),(1142,12349366422),(1143,12349513876),(1144,136901613223960),(1145,1121512867863625752),(1146,1711436586065633372),(1147,65288783422205409042309253),(1148,1603336999258464292),(1149,136904768684213),(1150,3449175),(1151,3137879),(1152,8449599696438547423365),(1153,175930383663135),(1154,3449161),(1155,1153058409375523029),(1156,1153061709319880926),(1157,83572547723273),(1159,1711498158918287452),(1160,9298203974172413624516),(1161,163284725137456),(1162,76170886956420413016080517),(1163,136901345706132),(1164,187472101801992),(1166,77380587534779239829512340),(1167,1603340847750471748),(1168,101167217918085),(1169,137454121795771),(1171,1333121018595975206),(1172,10773389486384832880644),(1173,101167217746053),(1174,1139534965237235890),(1175,175930383605791),(1176,1720444884831887391),(1177,3514697),(1178,1603340847750209572),(1179,1477224662940590105),(1180,238054401056776),(1181,1531279404817883218),(1182,810733700538114069),(1183,1603350193733673028),(1184,1144051206965936180),(1185,1477219165248233497),(1186,1026919676791791668),(1187,1878056575655624724),(1188,1531305793096949828),(1189,12349513892),(1190,85772107948056),(1191,3547433),(1192,16980582553),(1193,125906430894253),(1194,1044961022798503973),(1195,98967321813032),(1196,15385147566807594008644),(1197,1477236208819634246),(1200,12544240884268098887705),(1201,3984951637364395507720),(1202,16711590021),(1203,11363577184513824161817),(1204,2695449),(1205,30528513252088372059619348),(1208,16711590052),(1209,28186230832),(1210,92368640614409),(1211,136901949825174),(1212,9335097462319832539309),(1213,841869352861222924863956205588),(1214,3394583752915957235732),(1215,3481897),(1216,1771072098453726330888),(1217,1134975281656963095),(1218,15975263202941212065817),(1219,139648446742653),(1220,3394583760612538630164),(1221,1333157302144147481),(1222,2629913),(1223,279249566853939220),(1224,98964569841716),(1225,1441250845328310320),(1226,9445881522748464136354),(1227,117661570228358),(1228,116556756058175),(1230,8560320698775009263749),(1231,176473294159880),(1232,16711590036),(1233,180871340670984),(1234,1612356293946564646),(1235,138548935098421),(1236,137454121820307),(1237,62870046267194771252543621),(1238,136904768659609),(1239,1144052858179518559),(1240,216195324652494868),(1241,136904768684185),(1242,1121523865061073049),(1243,9298203974172413362340),(1244,4686036004056188305456),(1245,139654889193525),(1246,140754200363189),(1247,1333091880732508185),(1248,1157564758922084405),(1249,1612349146651058246),(1250,1044961022799618212),(1251,16712007833),(1252,15369412777),(1253,15237506057473788264470),(1254,140754200223928),(1255,1720444884832018526),(1256,4685968442363652587568),(1258,3137895),(1260,17047216301),(1261,1121523316177813670),(1262,1612358492500041815),(1263,631419243840446821342454792354),(1265,972895731106570438),(1266,120411020517574),(1267,118761685827731),(1268,13135613059885548470292),(1269,136353871487108),(1270,2810153),(1272,954810955395702807),(1273,3394583752915957219336),(1275,5756068766866458976280),(1276,2941269),(1277,109413756452999),(1278,101167216762901),(1279,139654017376430),(1280,8117346605888185802900),(1281,4058770141607283441712),(1282,841876606157841183800052826180),(1283,1071984270167023791),(1284,59378191638545),(1285,69521167678161807784345734),(1287,10330933333846187515924),(1288,3800443658184345960468),(1289,65288783476258500376731781),(1291,1612356293946564678),(1292,3984951637365872042066),(1294,118209849352345),(1295,9445719372819370082461),(1296,576949881743031782161312530582),(1297,101167015452695),(1298,1121523316177961144),(1299,828761848245624985),(1300,138001058799764),(1301,841876607301395186338562195524),(1302,1724930340168572950),(1303,122060220833942),(1305,1035944471051493460),(1306,1035945576267300947),(1307,15975637020401310310420),(1308,1044962122310688903),(1309,7969952822025031950489),(1310,8560320698771720708229),(1311,180324470497288),(1312,8744783632610385698964),(1313,4686036004055449993264),(1314,1148536666665304214),(1315,1477224662806372369),(1316,1040432680938946695),(1317,8449437547608159715461),(1318,76473819184912146277613718),(1319,4685936913315822444552),(1320,1612349146651205670),(1322,1657394489109307440),(1323,77681712130975483785560200),(1324,77681638343999188947337352),(1325,126037305911851280644087876),(1326,9408668239440653861014),(1327,1612345298226176038),(1328,139104060407931),(1329,4686022481711024300054),(1330,3023169),(1331,1148557009912365228),(1332,945856316234981845352651374654),(1333,77380587534779236272545940),(1334,38387453520385336395939878),(1335,8560320698774942154901),(1336,1139529467276443796),(1337,228705801437232),(1338,77380587633865579531305157),(1339,1720444885033213983),(1340,138553901416550),(1341,572025877991653407),(1342,1130533264211607716),(1343,77380587570812985120686244),(1344,1135032458745126981),(1345,14093884498192089202719),(1347,130307430383781),(1348,4058770141607484588068),(1349,1139547606197010456),(1350,77380587534779237883355304),(1351,1026923531727184040),(1352,693309292636407484270724194324),(1353,139104060407987),(1354,1130522268155822230),(1356,11363649242107861958661),(1357,3023129),(1358,1878082963934691396),(1359,1261054626988498963),(1360,140754468700347),(1361,238060911452208),(1362,1612380484343226469),(1363,125358017388709),(1364,8117540287063797440669),(1365,3726656681889508229128),(1367,1771072098453726330897),(1368,1612358492500041798),(1369,12101519022650443505689),(1370,126454307012661),(1371,119996218156275477900419097),(1372,140204713033950),(1373,16644276349),(1374,12148048020),(1375,1135025313731870844),(1376,15385147562958699274317),(1377,1603340847884836932),(1381,990910129817288852),(1382,9445872513899338244253),(1383,108312969494662),(1384,10920927381589449711621),(1386,1126026365982359730),(1387,175925082054687),(1388,195720251220036),(1389,1720444884026376251),(1390,981902380337037398),(1391,1445725307562344510),(1392,9150584978438899777668),(1393,202315508613165),(1394,9335115471767049961634),(1395,115465033918169381509677135),(1396,360325355262885896),(1397,1914056232663285768),(1398,628949711544901366863113920680),(1399,8412688192243149996164),(1400,202317387915312),(1401,3800484193329906098217),(1402,1121521663688933544),(1403,16711589925),(1404,180333127974920),(1405,1026940575633998021),(1406,68916815471344631917691028),(1408,1265549982761820185),(1409,1121517267924459668),(1410,229255355867204),(1411,140204713124076),(1412,55617155022412750564565000),(1413,752135225852895240),(1414,12349513891),(1415,959366236432547868),(1416,1544782503024467976),(1417,7859209291242790887558),(1418,626461136084909589234153734276),(1419,34086538362897),(1420,131407076245695),(1421,9445881522747927675086),(1422,21475344431),(1423,69521204589670400355795111),(1424,999917878962077831),(1425,69823657410009289765077124),(1426,1531279404482338836),(1427,9408979025202096021672),(1428,572017632124207135),(1429,139654017458350),(1430,130307430326404),(1431,1148538315999994054),(1432,9408961004756541432034),(1433,131407076188294),(1434,131407277514886),(1435,534854480019739119655786397847),(1436,140754468577477),(1437,828761849185149081),(1438,139104932790456),(1439,140204444418232),(1440,115458614451231730585550888),(1441,4665489063924366846413394807013524),(1442,140204444156057),(1443,7969822200040766210183),(1444,1540298698834763798),(1445,999917878962176153),(1446,7969961822626411495577),(1447,126458804101254),(1448,8486475169637499846790),(1449,140754200232117),(1450,1720444883556876350),(1451,7969822190145161560199),(1452,6198813158030546354216),(1453,1121526065091354820),(1454,972895731307823239),(1455,7859128219301800099880),(1456,1121523316177813639),(1457,140204713124060),(1458,8486358059002610696360),(1459,57430765635247113562521640),(1460,1261055727171215367),(1461,33249260510085932839911446),(1462,4686022493257306194000),(1463,77380661294714143345311906),(1465,4685936913315822510097),(1466,180324470562833),(1467,76170886956420412948971652),(1468,140754468831445),(1469,1616862093402554430),(1471,8449437547608159789189),(1472,30528992813381748808515604),(1473,107606942218116409841975316),(1475,1126026915805282482),(1476,990910679573217413),(1480,66498889792906709446082693),(1481,139105000169629),(1482,9445732883617715323025),(1484,972895731106570390),(1485,128106796458149),(1486,3210102802479491235860),(1487,1121495824964198548),(1488,1139547609218302100),(1489,972894631594926228),(1490,1612349146651181143),(1491,175926021529617),(1492,1616830753696718873),(1493,1153058409308528856),(1494,140204444549336),(1495,999917878962176135),(1497,8191327264457945718919),(1498,1121518367436087431),(1499,70126147164364328817426564),(1500,972895731106242695),(1502,4058770140507771895876),(1503,1612349146651205719),(1504,1153042465383120991),(1505,9445881521098660233422),(1506,116010826244244),(1507,65289853454972069885452436),(1508,1148557008368713906),(1509,1139528917520195737),(1510,139105066508434),(1511,1130525566757953671),(1512,968373436022988947),(1513,1153061706366836926),(1514,549710667370013849059780083844),(1515,77380587570808037050065092),(1516,727993369604457245891442688020),(1517,136345280520215),(1518,24696963089),(1519,999919528296767623),(1520,1121523315305283753),(1521,2695489),(1522,202317522141225),(1523,69521425955105635693084806),(1524,999919528296767638),(1525,972894631594926276),(1528,7969822188495894134932),(1529,10920711208807335895048),(1531,1153058408100200601),(1532,126035018141776923609833493),(1533,756652568838610967),(1534,8597155634079757295766),(1537,1139529467276443844),(1538,1040432680939102358),(1539,7859141737249454194841),(1540,14295670937),(1541,7969961814927749488775),(1542,98966852280445),(1543,10920688686960572833809),(1544,32040297616812779986280454),(1545,71335072983970160288530573),(1546,981901280825409620),(1547,140754200363221),(1548,71335183677961894102401192),(1550,127008962560169),(1551,64381498707634834069553192),(1552,981897982155882520),(1553,959366236768223379),(1554,828761849185116293),(1555,122060220711065),(1556,139104932921557),(1557,311992929939422357805041467422),(1558,1540287703248683030),(1560,3800484194429417340950),(1562,139105000063133),(1563,1148536116573946006),(1564,12349513749),(1566,950360688592978068),(1567,202318663221295),(1568,140204444410040),(1569,140204444549304),(1570,8560329705974331129990),(1571,202315508604967),(1572,136904768684201),(1573,15906668685),(1574,139102651064516),(1575,126041880375618785197236244),(1576,999917878961823879),(1578,2576128491667288936085707345477676),(1579,119860794368133),(1580,1261055726500126728),(1581,136904567357609),(1582,1116979029519540358),(1584,136904701575337),(1585,8781695141205238923414),(1587,8412679160296561352741),(1588,8117549279416625111173),(1589,4685936921015491215398),(1591,139104932782264),(1594,122060287959187),(1595,8560118009301034123397),(1596,1153060608667254963),(1597,7822122094977765023765),(1598,99517547618454),(1599,114912656941200),(1600,3468379745756301697044),(1601,4686035992509906411545),(1604,12618144951404268347417),(1606,1616862093603823717),(1607,1324114368560160774),(1608,7969822190145161552008),(1609,1720444885033345086),(1610,10330559516384411435016),(1612,1315106070263537668),(1613,65289853400915678338285701),(1614,116561924366485),(1615,1261055727171264537),(1616,7969961814928219381896),(1619,8191327264456402321558),(1620,115465624213971494951903294),(1621,104465954152614),(1624,238047019081748),(1625,224857241853998),(1626,309517049676330112222436474926),(1627,37782842978067640652152878),(1628,13134545706773861802025),(1629,1319612968828518444),(1630,1711436585126027349),(1631,810695765172363287),(1632,3468379737509964488712),(1633,10330987377042521268232),(1634,1333091880732491801),(1637,123314344715807602564980802),(1638,12147957908),(1639,9372081032900192690258),(1640,7261357683376656222098046144528388),(1641,38387453520385335926317078),(1643,1044962122311188615),(1644,99516943638678),(1645,1783483730783207455),(1646,139103052849180),(1647,1603350193599184932),(1649,1135026966690889852),(1650,1035947774888738918),(1653,981897982156013608),(1654,9445872513898734297293),(1655,108209708004949294739423255),(1657,222108462784558),(1658,92369446740008),(1659,12147957781),(1660,139648446742581),(1661,1603338098971279396),(1662,1153060609606852781),(1663,810733705034899477),(1666,17114833053),(1669,136347965448279),(1670,1261055726500126740),(1672,1134990677303287831),(1674,1040432680334966931),(1678,6641507992001781465140),(1679,75564874290398735776366746),(1680,756674562762661928),(1681,15089819494548301324294),(1682,1720444884831682607),(1685,1067455377946484898),(1686,762659319474213650280250245124),(1688,10939957300),(1689,16913465397),(1690,75264155684703894810968198),(1691,9371990951566763212966),(1692,1116978479696093205),(1693,9187519004480455909510),(1694,1121495273530425396),(1696,9187307297360724541588),(1697,77682892794679635838574742),(1698,7342632901535245418628),(1699,1121480429989298300),(1702,2535563671855448907461402672087084),(1704,140754200338601),(1705,828760199112368275),(1706,140204444033177),(1708,140754200354985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173426e84491791 0x202c0da822303aa 0xa1c61280dd050a 0x1d5c1548cd914ba) (w 0x100c13487930212 0x50c09b87bd07d6 0x112608084510b5e 0x119e09b8c810ead)) (q (w 0xa144538a8f1a55 0x137c23382a90d62 0x50c13481370f7a 0x297230cc4510bf6) (w 0x59c3a48285036a 0x186441c84670552 0x50c13481370f7a 0xaa444c446788a2))) (q (q (w 0x115c45382231296 0x122c2f982f10b96 0x1e4c2fd88e908ce 0x16bc0a187bd07a2) (w 0x50e224813708a2 0x50a224c1ad1295 0x4de09b88490002 0x26820a1c5ab116d)) (q (w 0x4dc05484518176 0x119e67b81368153 0x1d8a30cc073028d 0x30d2353c7430196) (w 0x11fc52081750f32 0x1e4c0848a628d63 0x172c68285a510ae 0xf443ab8d3908fe)))) (q (q (q (w 0xec23380a9026e 0x1c16454886488cf 0x42424b82e905f2 0x17ec42b87570f26) (w 0x2a423387d904aa 0x119e4d2887a8153 0x4dc05d8ccd0151 0x2a6105803b8076)) (q (w 0x4dc05480d10289 0xae446b40a98076 0x1b6a054c03b0152 0x20d45df8311160a) (w 0x54c0bc852d107e 0x2a415a85ff11a6 0x154457240a98076 0x2124000803a826f))) (q (q (w 0x2a8410740018152 0x2a62c385ca8077 0x51668681091101 0x54e461886b0e05) (w 0x82e42083170ccd 0x18ec33f89030f15 0xb2c168820a862f 0x199e174877e8aa3)) (q (w 0x1542381c86f0259 0x230c627455189e2 0x1dee0cf89808e43 0x1ff612a879980d6) (w 0x1c84539481d907a 0x1f6461487cc8e43 0x145e12a8516906f 0x207218bc3170265))))) (q (q (q (q (w 0x11dc0358317112e 0x412a87fd102e 0xfe40c483268ffb 0x1d8c2c4818101ea) (w 0x17fc21982d3080a 0x19c202c72b08ee 0xbe2033c0010f9a 0x4cc31d867f0cce)) (q (w 0x964202406780ce 0x19e00087cd00ce 0x1e8c03388e50fb9 0x1f643e684330bfe) (w 0x264a033c0010ffa 0x954099863b0cfe 0x225c3f9440580d6 0x1f8c3e38477080a))) (q (q (w 0x722033c00100ce 0xf6306864f007a 0xf20e4cb630eb5 0xbe416582d1045a) (w 0x195c49381e504aa 0x17fc23b81530cf2 0x1d4c3a5819f04aa 0x1d5c3a287430e9e)) (q (w 0xf600084fb00ce 0x13d4033c32915f1 0x7040cb869313b6 0x4cc4d889810c72) (w 0x954035851b09b6 0x4043f04405807a 0x215c1518663042e 0xb2c1ab82df045a)))) (q (q (q (w 0x67443a867f05f2 0x18cc31d81c10332 0x212430589b11302 0xaec12a806b1012) (w 0x146c41b4199880a 0xf400081990fb2 0x85e28d8c288333 0x40cc87ef0fc6)) (q (w 0x85c3a54199807a 0x401e81990eae 0x38c1f088c0807b 0x85e01884008333) (w 0x83a1abc323133a 0x13c417c440583a6 0x13da305c84109e3 0x2c2a3f0c54b063a))) (q (q (w 0x125c5a447fd85be 0xc04220481d9262 0x1da2220c1cf055e 0x218628f8d3b00aa) (w 0x3562177c1fd05dd 0x24c442b48658bfe 0x11dc2e588970b4a 0x18cc4438001103e)) (q (w 0xf142b748679a1a 0x2194433879290db 0x514434863290cf 0x51617484971a1a) (w 0x17ec434c8570f26 0x219e01e886510ce 0x21be23b847f0ed5 0x21de18483050ed1)))))) (q (q (q (q (q (w 0x21b2440c055132d 0x21b62ea835d0a7e 0x33ca1c1c383064d 0x1d5a305c60b03f6) (w 0xf601e886710ca 0x219e2c385a514d1 0x224643a88871039 0x197431d8c590f25)) (q (w 0x4c181489983ca 0xc8c18e8371001e 0x4c18383fe913f 0xdc4007800915f6) (w 0x1741988870914f 0x182c44886768663 0x1e4c08483310c1e 0x33442488091a16))) (q (q (w 0x207a05fc03d017e 0x2fc3f740cd8002 0xcc640e8792817f 0x110628f84410319) (w 0x1e8a40ec865017d 0x2fca432c5ff0866 0x22a6098863912fe 0xf445fc0bb10c9)) (q (w 0x95445448c1817e 0x22a400089f091a3 0x43e6825500d6 0x207640e803d1182) (w 0x2ec00088650fc5 0x2fe40e803d017e 0x2fc40ec8e510ad 0x2306682876a9153)))) (q (q (q (w 0x2fc00088a91046 0x2342454c03d0192 0x219445448d180d6 0x1f3246bc03d0176) (w 0x4242fc8d5911a2 0x2fc411803d0f0e 0x22a646b80011152 0x1fcc00088e50fc5)) (q (w 0x1d5c05fc8a9017e 0x4432874a9153 0x2fc01e88a90176 0xf407582f6807b) (w 0x26ac1de84ca817f 0xbc1918c57114e 0xfec1ef8401063e 0x5fc226431f886a))) (q (q (w 0x227c1dd84ca877b 0xd5429485190782 0x51c02c8a39009e 0x1004185811b03aa) (w 0xbc0ba444d886a 0x155437c8be4914f 0x1cd428c8933078e 0x754036804f089a)) (q (w 0x1d2440587d9028e 0x5fc45383bd0b1a 0xfec1f083df0eea 0xef623b84350802) (w 0x113612a82590e55 0x34521dec2d30779 0xf237cc2ad022e 0x2fe3f780bf077a))))) (q (q (q (q (w 0x300a130c9d904c1 0x1d7c2c483bd864e 0x4fc28d84d30b96 0x30a423b85ff01de) (w 0x4fe21b886509b2 0x33405fc03d017e 0x10e44798b3c819b 0x49c00080bf019a)) (q (w 0x21742e540cd807a 0xf7c1fc485d85a6 0x58c16448a788e2 0xb261ef859282c7) (w 0x3c18380fb07fd 0x227c1b880130012 0x40461848a98a96 0x234614e829f0382))) (q (q (w 0xfe246bc9a306a5 0x2e241de48e98b12 0x2ac07d43bd88ee 0x23ce21b85a081f7) (w 0x300a486c5890779 0x172c596891b8b12 0x24c607c892596f2 0x242e12a890b03c9)) (q (w 0x2432498c4771261 0x257623b85cb0ebe 0x229e2d88a75114d 0x2de42e584e91235) (w 0x22a45eb491b88ee 0xc1a454c477113e 0x1624566800f06e2 0x22a460181991202)))) (q (q (q (w 0x30a2454c477113e 0x3302480c4331236 0x2d42c9495f892e 0xb9c12382f8816b) (w 0x17c42bd83aa848f 0x17c647485ca8757 0x31a474cb0d0f3d 0x136c293406180c2)) (q (w 0x14ec0cb84f709f2 0x291c2bb81e50616 0x1a12063c25700d2 0x155c2ea46858c06) (w 0x25be125863e92db 0x18124cdc32f1285 0x1fb4343460581e2 0x18603081310636))) (q (q (w 0x283a343c58d1805 0x3e436547ed8176 0xeac24b878a9347 0xc560318314934b) (w 0x274e19783d919a1 0x32a24ebc2510ae1 0x27862ab88db110e 0x1ea4f7c257181d)) (q (w 0x1ee04e80990092 0x27d60e782a71955 0x28360db832309ed 0x792507c3ab0fb9) (w 0x12aa36cc9dd0db2 0x13242c483bd06be 0x11dc4ae81870b96 0xd345f244ab886a))))))) (q (q (q (q (q (q (w 0x21ac37781e50f86 0x1b8c36d88db129e 0x67c2ab825513ba 0x17fc41c87d910ae) (w 0xd3620188e50956 0x14941a68c290ead 0x224c5588856869b 0x9540f2865511b6)) (q (w 0xcbc23b8839033e 0x441b8c1700d6 0x67c03586d88f87 0x20e43ec885704aa) (w 0x14943e185ff0bf6 0x1494614434d869a 0xd361a688430db3 0xd361a686d90fdd))) (q (q (w 0x1e4a36cc4371369 0x1ac44b885712be 0x210c19786050eae 0x1f0e1a684770fb2) (w 0x1f0c21989310f45 0x29842eb434d869a 0x14ec2a086651082 0x15c42ea83c50786)) (q (w 0x1b7c377871f17ca 0x9542ab89dd11b6 0x20e43ec884310ae 0x17fc2fd88091092) (w 0x2a321a6c477069a 0x2e8c55345d588ae 0xa345cf85911476 0x2c223d1c0f1086e)))) (q (q (q (w 0xadc3d147c384aa 0x24c409f803c8f47 0xd342ff843310ca 0x2ec44b8868827f) (w 0x247241bc75708ee 0xd3401e883708ee 0x21743f74837827e 0x20dc25586050b5e)) (q (w 0xcc2255c13f0806 0x4c43198875110e 0x26fa198c7570202 0x18ec4bf867f0c82) (w 0x327c302c2550c72 0x1ac13483310f26 0x17ec42b87d90eae 0xd3401e813f0956))) (q (q (w 0x2fe1a680bf1812 0xc0628f83010319 0x15c2198c2950be5 0x160c464434d84aa) (w 0x12ae0cf83111702 0x206a2c1c42d1759 0x3e452546418622 0x1e742758a86906f)) (q (w 0x1e764de8971160e 0x21444148c411091 0x24009869c90bb 0xb543f54869801e) (w 0x3c004869c923b 0x31d45f485cb08f6 0x2122498c4a30b5e 0xedc4984a15885a))))) (q (q (q (q (w 0x29142518ab90bf6 0x247415588489263 0x2854498884d1437 0xf74213841c9263) (w 0x286c1d3884c942b 0x21742518931052a 0x26ca42ec8511052 0x47c14f859117fa)) (q (w 0x2b62498c4310562 0x288441a83dd0c82 0x14bc536883f144a 0x14b42ed871b10d6) (w 0x19044da891c8c83 0x70421882b1023e 0x2134498829905be 0x2dec281429992a2))) (q (q (w 0xca44d9850b107e 0x14c414c848b0846 0x10c408f852f0a5a 0xa6649882df0382) (w 0xa6415082691239 0x47c1588951109a 0xb4c3f542999092 0x3374424842d16a6)) (q (w 0x108c49c86fa8a07 0x1ac12a83ad0ae2 0x116c28187d50992 0x14b4295842d0bfe) (w 0x217414c87531092 0xc4456c45039052 0x65c4b887ea8a5f 0x1bec4a781e505aa)))) (q (q (q (w 0x1f5403582550ae2 0x1a72298c52d0a56 0xabc13487b51242 0x31d44268531123a) (w 0x1d4c2818849085a 0x140e414885d0532 0x2134298c9651239 0x329c155891c8c83)) (q (w 0x31d434e812318a2 0x2124426842d0c82 0x11ec43446419052 0x33b4434491d88da) (w 0x107c5f4858910d3 0x16241f188689263 0xca403588d690d3 0x24c40808869083a))) (q (q (w 0xabc26487d50782 0x2124637842d0bfe 0x1d4c2818641123a 0xa66414885d0532) (w 0x1f5417482551199 0x21242968c6f055e 0x22ec3da869c8a07 0x14c43f5877304d2)) (q (w 0x1f5415782d505b6 0x14b417488cd04aa 0x1e3c4248503109a 0x20a442e82990916) (w 0x140e12a8a028533 0x2c6a296c53d0ae1 0xa5c28945318bf6 0x25145c187e68c83)))))) (q (q (q (q (q (w 0x1f8c00087e490bb 0x285463a8bd490d3 0x109c11488a90942 0x21ac561491d87ba) (w 0x24e61888ac29263 0x88627982211831 0x173c1f9853b123d 0x217248fc89d10d6)) (q (w 0x26d644e886b02a6 0x136c28c81910809 0x280e00087a6880b 0x460a4a1b8f56) (w 0x287450d4a2195ba 0xeb40078344943b 0xdc41818c4c9463 0x315c60a800f0026))) (q (q (w 0x12845ca4a398796 0x48c09083029483 0xb641678c54948f 0xe9e25183a694a7) (w 0x298626d851b0a21 0xf4449c865f10b5 0x1b740ed84e28cbf 0x26e438d871d10d6)) (q (w 0x14f426b88070aae 0x298e44f8bea83b7 0x2e2452c0f71149 0x29a61f282710242) (w 0x1072539c5910839 0x31a53ac305060e 0x1b9c2a440c7878e 0x22ac14345498cd2)))) (q (q (q (w 0x2a1664689dc8dcf 0x1b9e13a82db0dcd 0xac413489511042 0x2a5e16a8820950f) (w 0x318a550c51b09e9 0x7fc0e986ff0486 0x2a9e4a88a968dff 0x1f8a556cb451045)) (q (w 0x2302543ca87154e 0x230616a882105a6 0x1126134844916dd 0x7042f580b50541) (w 0x122c24f8c3111a2 0xaac4de85250892 0x1e9c46087e304d2 0x13742fe8403102e))) (q (q (w 0x2a1c3a589f109f6 0x112601e8a96816b 0x4922f5ca8704ea 0x25dc34c82870156) (w 0x1f0a460c2ab04d2 0x9a415588c105be 0x17ae20185eb0fc6 0x1f340358a870e96)) (q (w 0x17f405a88191ab2 0x1e1a05aca870e96 0xcbc03587c392be 0x1d2c03585ea9183) (w 0xcbc3e145eb950e 0x1d2c03585eb1032 0x17ae05a8823150e 0x1e1c3a580bb0289))))) (q (q (q (q (w 0x200c3e64145950e 0x2d441181450bd6 0x135c5198b6a828b 0x1e1c24b8819065e) (w 0x40405a8823102e 0x5143f18a870892 0x2a1c098874a828b 0x18c02e86128893)) (q (w 0x30b4187835d0892 0x18cc36686b907b2 0x334c4e586e1091a 0x1fd451989dd16d6) (w 0x135c543874b1036 0x21b2187c819065e 0xc541d586130926 0x1b7c49986ef0e3e))) (q (q (w 0x28cc4ee86e111b6 0xcbc18781050216 0x1fd40a2836b1032 0x2a1c3a588171036) (w 0x17ac3e680b51046 0x9dc03b8876816b 0x1be415681cf03ee 0x12ac2bf87ae8217)) (q (w 0x6440ca8514828b 0x13646378a1a83ef 0x81c158839c84ef 0xadc586420d841a) (w 0x1ef42e8820c861f 0x17e45fb8a1c841b 0xb543e0436b8562 0x1bac10686c106d6)))) (q (q (q (w 0x1c00687bd061e 0x3112106c7410022 0xc3e0ca8191001a 0x1df21b5c4a31571) (w 0xaa4603439d85d2 0x34c5a784208893 0x34e21583dd023e 0xdc2215c54b09ed)) (q (w 0x115c47a437187c6 0x184e16a88e88bd7 0x1ae60ca818f1389 0x2c523a0cbe305f1) (w 0x4428c833b06e2 0x6540c8800d000e 0x4fe09f8a0286e3 0x1e7a0a2c0d10289))) (q (q (w 0x64c05d80d10516 0x24d454c47bd831e 0x1f0e0d288c310d6 0x28ba3fac4790801) (w 0x2eb44ff486d8946 0x146c4ed851311a3 0x144c468851491d3 0x10b410381950322)) (q (w 0x24d616a86ea91a3 0x251a4e2c5fd16a5 0x250c4b1868f0afe 0x2ec58787a70622) (w 0x63c0c982db0516 0x1e7c106806b001a 0x250a4a3c53d05aa 0x95410683110e82)))))))) (q (q (q (q (q (q (q (w 0x1a8c59c8c4c8e83 0xdac3e2839d0e82 0x251c3e085ff06e2 0x147c34f8329166a) (w 0x10b447486a111a2 0x440c88195040e 0x26221b8c00d000e 0x4041e784570f7a)) (q (w 0x108c20e84c90f4e 0x15ac59584a1142a 0xa545224741840e 0x9dc2ff8741074e) (w 0x65428c842d041a 0x10b45a947418322 0x184a4b1c2d50f3e 0x1d043e089630b2e))) (q (q (w 0x1df21b8c8d106e2 0x1bec31e806b18b2 0x83434f82550a5a 0x1a842aa83710f56) (w 0x6440ca820711d2 0x34d400680070022 0x340c8819506e2 0x1f0469a813e8b2f)) (q (w 0x64400688e90b2e 0xdc43d58207032a 0x1bc454e8288840f 0x14f416a85710f3e) (w 0x95435087c10622 0x146c2cd800107a2 0x34d418787a70d3e 0x64c2aa82070866)))) (q (q (q (w 0x440ca8191031e 0xdc43d5800d000e 0x1a7c4a387c08327 0x147c19486a1027e) (w 0x64c28985190a36 0x6540c883710f56 0x4fe00680070022 0x64e38786d11271)) (q (w 0x24d43e082ab0c25 0x3400380110f82 0x81e2ff8900832b 0x11dc492430f832a) (w 0x17fc003830f06e3 0x1d82187c433032a 0x14ec16985cf08fe 0x299c3e285570e42))) (q (q (w 0x4fc364820104aa 0x1e9c10687bd0bfe 0x1a843758195061e 0x80600680070022) (w 0x9dc10082af0f35 0xb4c3754201832a 0x9de008800d000e 0xe742b888ad10f5)) (q (w 0x16943e2853b0aae 0x1b245c98d050b9e 0x148434f8255027e 0x1b1c216859d0402) (w 0x17fc18787a70002 0x11fc00680070022 0x2d4c0ca82770ec2 0x1e9c00086c7085a))))) (q (q (q (q (w 0x440ca85ff061e 0x229209fc00d000e 0x2364270419588f2 0x202a100c57f08ae) (w 0x340088007027e 0x4fe216841c801b 0x202a13bc5190d91 0xc1c18284a3027e)) (q (w 0x17e4483430f801a 0x165e2a185c2873b 0x23342aa855704ed 0x116c14b869f04aa) (w 0xba41848c6f0bfe 0x108418786c10f0a 0xc1c09f848b085a 0x146213bc00d060a))) (q (q (w 0x155432c86139316 0xf9c466867b0d92 0xc14184825505f2 0x147c43b4721801a) (w 0x2db41a384e08e83 0x1a8429e8ab109ae 0x1b742d185a70a42 0x56438d871d10d6)) (q (w 0x1a7c15787410d92 0x122c13b86bd0e42 0x1e14174842d027e 0x1b040068307060a) (w 0x308213bc80b061e 0xd9c1b08277085e 0x7c2350c00d06da 0x9dc6108307060a)))) (q (q (q (w 0x341b6836706c2 0x33c30741f18d42 0x8fc2b542778182 0x325211fc5150a22) (w 0x128c09f46a180d6 0x1d0623c83f88e43 0x2c3a3b0c433167d 0x10cc35e83fd05b6)) (q (w 0xad400c86a309b2 0x2b7418383030d3a 0xdb41b0836703e2 0x2d9234ec275001a) (w 0x164c2f085b90412 0xaac1348b53167e 0x164a2f0c30909f6 0x9a45128b3f15da))) (q (q (w 0x300c2f086c90556 0xc1c34e83090866 0x1786006836d0606 0x14945478c430b71) (w 0x8241618b648d93 0x254c0928a5c8efb 0x1b243be85b9168a 0x7c42f08a210d3a)) (q (w 0xaac1b3836106da 0x3418382690b26 0x181468646c98612 0xa1c05d8785024a) (w 0x1a7434f8b450d96 0xd841b381f115ba 0x9a4155800d06da 0x16e428d8a8e8d97)))))) (q (q (q (q (q (w 0x164c36486cb047e 0xc1418482ab04d2 0x1784510869d060e 0xd9c1b0836d03e2) (w 0x280427b45e1801a 0x10e42d04225844a 0x1af42f089348d3b 0xd9c0f88add0002)) (q (w 0xdb6006836d06c2 0x1af2364c2b11689 0x1d04601801505ba 0x3418383030866) (w 0xdb435185e10dd6 0xdb62ab8ba4802b 0x14a200ac0151015 0x14a628c8511039e))) (q (q (w 0x2eba2f0c4350fe9 0x12745d746cb8942 0x164c22980128efb 0x2af23c2c4db0676) (w 0xf8416247a7836e 0x95457547bd9846 0x1f1664f806b0c72 0x34ca164c5b50591)) (q (w 0x20b409387ef007a 0xc2c58047f5854e 0x1fd43ec84f5193e 0x1fd6194882d09b6) (w 0x842b089290ae1 0x26fc1a8864d0dda 0x25fc34986f50fee 0xf14438895f0786)))) (q (q (q (w 0x1ac46b863904aa 0xaec64f87c504ea 0x21243fa851d0fb2 0x49c27d84df1012) (w 0xaee194882d0212 0x6aa376c5fb030d 0x183c3248653191e 0x10c00e81050c06)) (q (w 0x26fc0f281330262 0x286200ec25500d6 0x4162e1857b0af2 0x170e06e80ed0d8d) (w 0x194e08b811b0d8d 0x1fd6039806d0d8d 0x1fde5d18b9b07f9 0x2274435889b07dd))) (q (q (w 0x2f1c27687a29137 0x1b6621b82b70db2 0x1b6239cc1830e71 0x1b663f988231162) (w 0x2bba3d1c31513a5 0x2162452c2b5178a 0xcbc3d148ad89b2 0x76440887b51062)) (q (w 0x236c499803709ae 0x138c36686d510ea 0x135c0cb88ad0a7a 0xa043608be1108e) (w 0x6bc15a88a501ca 0x208c21981b1107a 0x215c36c875b0fe6 0x19ec32c8cc48503))))) (q (q (q (q (w 0x105620a81e489c7 0xa1c05d85170fb9 0x25043ad819704d2 0x215c3f986d90502) (w 0x27045bc89ba8503 0x9d401881b90446 0xd427681bc8a2f 0x100423c8cf8837b)) (q (w 0x145c4e08c17037a 0x6f642b843304ea 0x24a10bc035042d 0x85a049c09d0766) (w 0x9e077802714b2 0x17fc0c681ed09b1 0xa044dd81bd10ae 0xeec21141bd9046))) (q (q (w 0x10c09841ed876e 0xcec4f1421780ba 0xc6e1ba831a8503 0x31341148b2d16f1) (w 0xece1e184e486eb 0x2a82272c49d17d1 0x11cc1fd44ed89b6 0x145e07585e088e7)) (q (w 0x178615884370291 0xd0e26d834314c1 0x2ab421b8b3f1159 0xff426088528d83) (w 0x145c38343fd9712 0x5fc4d340298052 0x245c3f88029029e 0xa626c8439004e)))) (q (q (q (w 0x16441f08b47060d 0x49c106802915de 0x1c1a014c4390b42 0xa4106c63101d6) (w 0xa621c84d9144a 0x103c080820d0291 0xdb439b857f0306 0x1bbc47e86dd17ba)) (q (w 0x2d542ab89e10e3a 0xba40148845065e 0x136421c86c1092e 0x1cfc6058a568053) (w 0xa43ca420d8872 0x16846a3820d105e 0x37c35e83eb0872 0x237a06fc4d901de))) (q (q (w 0x1641fd86750382 0x16842f0814b0982 0xa441740ef8872 0x1f6c12a80ef023e) (w 0x1e541f586c105d2 0x34a06fc4d901be 0xa4417811f041a 0x16843ca80df17c2)) (q (w 0xa626c83eb0872 0xc0c05987f7180d 0x28ec260814916ae 0xff2059cbc507f6) (w 0x9e0598027187a 0xfec5c480fb09c9 0x2ce1f1846b084e 0x2912069c2af1881))))))) (q (q (q (q (q (q (w 0x17cc2f782950a12 0xa542fa40df8946 0x2f3c4598721166a 0x17f406f80ef8b12) (w 0x37e62084a3085a 0x128c21685fd01dd 0x33fc4f940ef9882 0xa540f685688297)) (q (w 0x3bc2f985ef05e6 0x10b42fe8c4101be 0x442077c5830946 0x83622383af070a) (w 0x145c0ba831f0701 0x201439688ab0e4e 0x1c7c37a87b905b6 0x1e0218fc7e707d6))) (q (q (w 0x1c2c2f5436d94ee 0x169c1b6871b063e 0x1f943f385c70fe6 0x11ac088431f87ba) (w 0xe06504872c86db 0x4420d5ccbb0355 0x108a1d7c3cb0792 0x19b42648139075a)) (q (w 0x9541f343fd8942 0x26441f3440f9322 0x148420787c68a2f 0x17f43f984391366) (w 0x15a634e85ff0fe2 0x2892042c47d0109 0x10e42b487e90562 0x53c015809c8ad3)))) (q (q (q (w 0x60c47b88048057 0x95412c87c70e5a 0x20122d0cd3d0872 0x2d143f945c781ce) (w 0x1cc39683c71486 0xac42d08439029e 0x115c3f3853d0b8e 0x34f460685691a7a)) (q (w 0x39c01181748b43 0x8c478814e8047 0x5fc2d08439024e 0xc7c5c4402381ce) (w 0x15a42d08d3d0872 0x13842bf8538863f 0x169c47a870f0da2 0x14e63f3853d128a))) (q (q (w 0xc7c3f184610ad2 0x171e01187651a7a 0x1f9439680691555 0x127c25183c118ae) (w 0x1fcc2fe84cd09a6 0x1f8c60684610b8e 0x10e40118765063e 0x34f42b487e70b42)) (q (w 0xca461387e48047 0x1f9c6468ab113ba 0x147c3f48d3d0ad2 0x1f1c6aa87f3138e) (w 0x60c01540698046 0xf041e382450e5a 0x1a42458b6d1372 0x1fa46aa87f30b4e))))) (q (q (q (q (w 0x1f1c37e851f00ee 0x1f9c21c853d0046 0x8e69e89c70ad2 0x1f1a015c0190fc5) (w 0x28243e340698032 0x1b4038872d128a 0x53406d88ab0dd6 0x10e40b4817f1a82)) (q (w 0x204c09388f10ad2 0x1f9c29e88050046 0xb646a640238ad2 0x8e0118d3c863f) (w 0x17e444984770fe1 0x3bc43445698fe2 0x285a2b4c7f10ad2 0x221c211887b0652))) (q (q (w 0x233433b848b11b6 0x235415245a185f2 0x140427f81c10652 0x15c40e183d68b8f) (w 0x221c37a8a5115b6 0x19f4248849911b6 0xba417c88cd0cee 0x26443f945e184aa)) (q (w 0x1bfc4ff8c628bd7 0x2ea42824631882e 0x11fc0a5450589ae 0x14942ce414b88ae) (w 0x17fc1f58869085a 0x76426f84fb0fe2 0x2fc1ba87e48d83 0x17fc0ec86c10fc6)))) (q (q (q (w 0xdd2360c4df0fe2 0x10b422d43758bfe 0x1b043e387f10bfe 0x25745e083aa8d83) (w 0x1f94434843308ee 0x15a43f984df0d82 0x2dca360c7f10bfe 0x13241d7872d04b2)) (q (w 0x11dc1d5848b030e 0x1fcc3f288690866 0x1d143f885ff0ad2 0x61c48e46d18046) (w 0xd1c1e08a048db3 0x141c2458be50afe 0x236c44186fb0a02 0x195c32a894f113a))) (q (q (w 0x6aa37fc255137e 0x52c16682d70626 0x11fc3b28cff1302 0x6ae3a2806b0fd6) (w 0x65c31c845f14fd 0x1682166c9810266 0x1054080811505d2 0x181c326862f1932)) (q (w 0x100c16680c104ee 0x13a42e7411584aa 0x31e43024115822a 0x33c16684e9148e) (w 0x6ac08a80170c5a 0x95437f81c50386 0x13ec3f987fb0fbe 0x1f8c3a287c700d6)))))) (q (q (q (q (q (w 0x10b42ce85210db2 0x17fc36087e70da2 0x1e7c3f885690046 0x18d446c89b4822b) (w 0x6041c041ab8266 0x33fc2e78a6b0a76 0x1f9c0a581ab0176 0x1f1c03587e3128a)) (q (w 0x16741ba851f0e8a 0xf43f2842d1756 0x8c2ff81150fd2 0x12741d741158fe2) (w 0x4420a5c4cd09a6 0x52c2378a4108fa 0xe439688050302 0x10841a080148297))) (q (q (w 0x2e2452380e30357 0x201423c87411606 0x14940a587e307ba 0x8c3a2879f03b2) (w 0x1f1a166c1150fce 0x1f8a166c2cd08b6 0x1f9c16689070296 0x52e0118745022a)) (q (w 0x95407785170fe5 0x16743f485210f8e 0x52e08a814b1756 0xf9a166c6910f21) (w 0x103c08a42d785d2 0x1c82189c7c70fd2 0x10b42c48bcf166a 0xac3f243818946)))) (q (q (q (w 0xae3f5842d0866 0x6860d0871915a1 0x44205cc2730171 0x2e2468e427394c6) (w 0x11ac272877d07f6 0x109c1ee828104e6 0x2cbc5ef8344881f 0x71e10b81c688bf)) (q (w 0x13a6031805d0c11 0x145e199832d0e8d 0x21ca2b4c46f1009 0xf7420e45a190fa) (w 0x1f9c29e88888c0f 0x9645b987e91756 0x115c1e083af0e5a 0x8c3a284bb097e))) (q (q (w 0x15a43f781150b4e 0x1f92317c7ef022a 0x12fc3f7862f0296 0x15a408a462f8976) (w 0x32fc58b45698fde 0xebc5e9872d05be 0x12fc1c285690222 0x18bc3f980230e8a)) (q (w 0xeb42d045698fde 0x2cd45d645a18762 0x112c5ef8b2f0bde 0x15a43f285a10222) (w 0x12fc25d862f0fe6 0x8363f78385041a 0x212a25dc4290c0d 0x12fe2ab88db110e))))) (q (q (q (q (w 0xce2298c4a30a61 0xfe1a78355007e 0x836268820d0999 0xd5613881210541) (w 0x14f42b4c9310de1 0x8c3f746078f72 0x1a46646888a8c5f 0x188c3dc80370115)) (q (w 0x190c37a81f102a2 0x15742af81710416 0xb3c33b867d01c6 0x240c40288cd05b2) (w 0x1f9c3f587c704aa 0x31841748115081e 0x1e045c483f9071e 0x12bc25c811115fa))) (q (q (w 0xf74140848b093a 0xd82045c14b081e 0x2e2458183270156 0xe2c1b6420b87ba) (w 0x2ed439f8b370416 0x103c140808b027e 0x1f9a045c3dd0f3e 0xc4c194869118b6)) (q (w 0x1fec08a83dd027e 0x24fa105c08b0fd2 0x1c6c3f3830b10d6 0x12bc403827307f2) (w 0x82c245849d0942 0x4541ee808b0fd2 0x2ac182408b8296 0x82e25d8bb50e7e)))) (q (q (q (w 0x1fba115c0630455 0x1284088408b8116 0x109c0454273893a 0xa062da8bc28117) (w 0x32d21b6c3231595 0xe2e16782f905ca 0x103e04584a30fe5 0x2e241fd80ab061d)) (q (w 0xf7421388b3175e 0x2e241058b02861f 0x1fca1fdc3dd0852 0x115c207808b061e) (w 0x103e0c084ca861f 0x31fa120c241011d 0x179426484cd0302 0x90c2b545ed8bda))) (q (q (w 0x155c2b485708c47 0x5fc07380848ad3 0xbc1c78324810b 0x1f9c29e885c805f) (w 0x2e0a348c86b113a 0x21ac44e83110a7a 0x5644ea8ab08d83 0x147c01289168da3)) (q (w 0x960d781cf054e 0x205236cc971103d 0x1a8c09186ff816a 0x93c153826b0156) (w 0x8dc36c81b1035e 0xd920d8c81f13ea 0x9545f281e30aaa 0xa9e6098396849f))))))))) (q (q (q (q (q (q (q (q (w 0x33ba1b2c975025d 0x21d420684070afe 0x9a4490440d91b6 0x40c08386088db3) (w 0x11a41ac84628e33 0xbc4311851286b3 0x9a40af82870526 0xa1c14b861488c7)) (q (w 0x90c152446984d2 0x1e8e0e98a070e4f 0x136c28a83b708c5 0xf842c482030022) (w 0xa1a231c0af07ca 0x57a149c2690526 0xf941f0858909b6 0xa4c231851282bf))) (q (q (w 0x57e26d80af02be 0x57c2c9850f1a6d 0x82400884db04d2 0xa0c4db42938406) (w 0xa4c23480ab10be 0x164c16285b30586 0x9a426d820302be 0xa4e16d876a82bf)) (q (w 0x6d414580e514dd 0x9a426d81d3041e 0x188a161c15f0022 0x2bc15285930bd2) (w 0x14541db82690156 0x2be26d82c30a26 0x265a1f0c1b50515 0xf8410787a30242)))) (q (q (q (w 0x145428983b7015e 0x2c008815f0586 0x15aa008c26909b6 0x144c02a833f0f46) (w 0x136c13481d50a2a 0x1a8c00086c6815f 0xa2a057c011015e 0x2bc0afc1b714de)) (q (w 0xc12057c26909b6 0x6440ea815f82be 0x9a426d85130a22 0x2dc68f41918022) (w 0x2f242d7856505e2 0x9a426d8979015e 0x6dc19240af8322 0xd8c2a9891109e6))) (q (q (w 0x136c287859307d2 0xb0e057801104d2 0x136c0da8a6f07c1 0x27fc28a433f84d2) (w 0xede0c884db03aa 0xedc1828367047d 0xcfc161801109b6 0x13cc19085528587)) (q (w 0x136c16181b709ea 0x1452057c33f015e 0x74c2b387a31102 0x64413484db015e) (w 0x267418140af801a 0xc140db819189ea 0x136c289851103aa 0xb0e057800d0022))))) (q (q (q (q (w 0x6460c881b70029 0x6d41f083f709e9 0x27fc2f482f10b26 0x145402a87a3054a) (w 0x9a426d819103aa 0xb0c057800d0022 0x136c0088190815f 0xd0466b4191801a)) (q (w 0xcc567828a8587 0x6dc0f843038606 0x9a40fb830309ea 0x136c05782c30022) (w 0x44134815e83ef 0x7dc26d82c30322 0x1ae45db4011815e 0x6440088007031e))) (q (q (w 0x1e26d80af0586 0x24b2008c28314d1 0xc8421540af87c6 0x1a5a0afc1b70012) (w 0x95403583511546 0xc2c42b87570fb2 0x9542718902831f 0x215c3ab87d90f26)) (q (w 0x63c27b81970323 0x4c1548bc90a96 0x57c0f8835507ca 0x146c13484db015e) (w 0x1c28583290a3a 0xbc20c7c33b0682 0x164c0ad85b907c2 0xf940708615054a)))) (q (q (q (w 0x3413484db0242 0x6dc079828a83ef 0x3413481f7060a 0xd8c1a080070a16) (w 0xc0e55d885483ef 0x63c0fb80070a36 0xd544908d4483ef 0x1c285800d04d2)) (q (w 0x13dc019828a867f 0xce13484db036e 0xf943c2801109ed 0x136c01981f1064a) (w 0x7dc19f834104d2 0xce07083028023 0xcc18280f30605 0x9a400884eb0516))) (q (q (w 0xd04003800d0a36 0x354c6a24011831e 0xce13481670552 0x23bc05589210609) (w 0x142c13489fb0542 0x1e4a0c7c007001a 0x20b43ab87d90f8a 0x1e4a0fbc51d0a36)) (q (w 0x146c15dc7570576 0x1c006850b0066 0x7da0c7c011031e 0xcc0c781f7832e) (w 0x44003800d0a16 0x142c01981f68023 0x4ca0c7c007001a 0xaec4a543038c0a)))))) (q (q (q (q (q (w 0x142c019851b031e 0x3512019c007001a 0x63e13483551496 0x283422583910011) (w 0x120c0b242bb86da 0x1e14229831d07fe 0xc140908c230f7a 0xf7458985930576)) (q (w 0x4401983410676 0x46006826909b6 0xce008842713cd 0x188a0b2c1b70515) (w 0x146415283bb0bce 0xaee09181d5084a 0x7c20b2c0f902c9 0x164c15d81650066))) (q (q (w 0x4413484db07ba 0x10140e987268067 0x440068269041e 0x9a43de83e102cb) (w 0xa2a15dc4db01ca 0xcc13481f783ee 0x39400382bb022e 0x16e41b4856a8577)) (q (w 0x1c15481f6860b 0x9a414382690066 0xd060da854e867f 0x58a1a6c34d0e85) (w 0x8242b585b705e2 0x20b20b1c00d04d2 0x16e42c983cf199e 0x83c32282830fc2)))) (q (q (q (w 0x75428c816313be 0x3e407880f706c2 0x3428d8269067e 0xaec0198011000e) (w 0xc741a0836306be 0x233c2eb416389b6 0xba424b88cc8507 0x215c3c98255067f)) (q (w 0x155428e882d0fb2 0xcc00884db0a32 0xce0ea80070a36 0xcc2b182c9001d) (w 0x58c00881d50a32 0x2922019c4db04d2 0x3e43d341638236 0xce15d8033002a))) (q (q (w 0xb142298c370b71 0xaee1f28a690b26 0xaa40b1c1630029 0xaea164c26902ce) (w 0x4413484db0242 0xb2606e82c88577 0x38607080f30029 0xb2615482c911dd)) (q (w 0xb2413482bb03ed 0xbc40c841f7800e 0x6d400a81d5054a 0x341348197036e) (w 0x1c28d851d0592 0x9a40fb828b0323 0xaee4cf890283ef 0x40455e81970829))))) (q (q (q (q (w 0x1d5c035825503ee 0x146c28e87d90592 0xbc27b41f7800e 0x1442b880950a76) (w 0x3842aa81810096 0xf040cb87750a32 0x331416d87350382 0x1bd406389bf049e)) (q (w 0x4bc31c897f0d26 0x1ac12a84db0202 0x1812063c0bb0fb2 0x2ec063813304d2) (w 0xb243ab806b03ee 0x147428d87d910aa 0x31e0198011000e 0x2ec0fbc06b0605))) (q (q (w 0x14743ec8269049f 0x1c28d82c90eae 0x164c1f281908607 0xf840b285b30516) (w 0x20b413484db0606 0x31c019881f0002 0x184a0b2c0070a36 0x215c31c856312fe)) (q (w 0x1e4c0af82bb0262 0x4040908123002a 0x20b403580af02ca 0xb2400082550eae) (w 0x9a426d881f0fb2 0x44003851d0a36 0x1d32003c0c70066 0x1f3a008c74b0002)))) (q (q (q (w 0x20ba019c7cd0002 0x441640c785aa 0xb543ed415f903e 0xe3c1c482a682cb) (w 0x11120c8c393072a 0x33aa153c3d308b2 0x268a164c46b08ea 0x146c1a1430381ca)) (q (w 0x205406f85828683 0x9b400a40b5816a 0x6de14681b7050e 0x180c13b83d50f5d) (w 0x17403186490c9a 0x9de08f865284db 0x1772181c0f10605 0xf8c3be434382fa))) (q (q (w 0xe26219874086c3 0x229a1c9c4a90b41 0x17e43ce439588e2 0xfde1e48a38876f) (w 0xff21ffc52b0a91 0x136c47443fd885e 0x10ae188889a880b 0x2d0a222c253155d)) (q (w 0xbec030444b9732 0xbee068891e80c3 0x27404a8239011d 0x125c5168a82811f) (w 0x1d6406887f08473 0x11a600682f088c7 0x1e32235c0090029 0x7045a6448394ee))))))) (q (q (q (q (q (q (w 0x93431f44e38652 0x128c2fd84cc89eb 0x142e1e58ce489ef 0x10b450f8a4109a6) (w 0xe54454452b8302 0x3d43368c1706e2 0x440c843301d6 0x11fc2ff852b104e)) (q (w 0x287c1fb43718302 0xfde0c0847f09a6 0x287c295c5ff1085 0x15260c08001104e) (w 0x134a285c3c90a15 0x11fc2a4850b0a56 0xffc2b7450b8302 0x142c21688428a57))) (q (q (w 0x132a285c001104e 0x1e822a4c3c90942 0x17fc21984ef06e2 0x11fc28588191086) (w 0x81c59c832686e3 0x11fc2ff80f50be2 0x440c88430866 0x20644218865104e)) (q (w 0x240a193c8270002 0x132412c848b15be 0xe1e17485ff070e 0x12842648a31027d) (w 0x1694423838719ca 0x2e4c2e788970b12 0x17fc21681870f1a 0xc9c1b8873308fe)))) (q (q (q (w 0xd7c5e78be6864f 0xc9c42143718b12 0xdee1bd8596864f 0x8b611682330a0d) (w 0x8ce1a9831b06a1 0x58218dc39309a1 0x17cc16380b10bda 0xf8c2da84550bde)) (q (w 0xe4c6718be913ca 0x17f421684a30992 0x31042c483308163 0x17f421684230e42) (w 0x14245e141618946 0x128c2f7835f0b06 0x3102163c1610bfa 0xd12198c7590562))) (q (q (w 0xb1c5e7858301be 0x128c216835f02c2 0x78c0e2827882c3 0xc3444e897f07e2) (w 0x27cc31a8639033a 0x37c4228265088a 0x49c2318399109a 0x1f6c129833100ca)) (q (w 0x10b45a987f101a6 0x60439b859d0bfa 0x2084671839309a2 0x17f4216847908de) (w 0x1222032c4570946 0x34e216873f09ca 0xa542f983810be9 0x128c2fe85831882))))) (q (q (q (q (w 0x2c4251806501a6 0x13341c284d080cb 0x1960b080648163 0x34e1e888951859) (w 0x586410884d02f1 0x1f6a0bcc9af0755 0x20ba0b0c82f02c2 0x2cfc42c817982f2)) (q (w 0x5842198be1108a 0x11e44d341618fb6 0x10b40628b890fe2 0x291c21040c587ba) (w 0x12bc36883f90652 0x314577820b0916 0x21643e083dd0f2a 0x2f8442289cd00ca))) (q (q (w 0x10b42d185211076 0x2f2062c7db02c2 0x1ebc49d81770886 0xdcc13c8647113a) (w 0x5c17487230e36 0x7c43ca815919c6 0x404091848b0942 0x2794210813f13ce)) (q (w 0x2134194832d0666 0x19442c842d101a 0x69c06887ae802f 0xf0c02e826d04f2) (w 0xc544ad83510a7e 0x227443589331272 0x135c44586db0dc2 0x118c0d78916817b)))) (q (q (q (w 0xd2c09541a78176 0x237c31f8101188e 0x93449c81c10a82 0x221c36986f514a2) (w 0x1a94355863d11b6 0x7c40d387af0d5e 0x279c2c883cf0f6a 0xccc1948127002e)) (q (w 0x3144108a81017a 0x20ec03288590aae 0x213440685a30a42 0x5842168be1108a) (w 0x138c55840178fb6 0x2f7437788db14a2 0x1e465040bd8aae 0x1d6405e87370306))) (q (q (w 0x1484422883b002e 0x1942d18be110b2 0xabc3ed8161085a 0xb3455940178fb6) (w 0x3164f681e2817b 0x58639b8705174d 0x45415b86d91a8d 0x69e0bf87068307)) (q (w 0x1cc0b0426d8306 0xba438380e7029e 0x351c3ca882f135e 0x216421c82b1023e) (w 0x40400b869d0bfa 0x2312039c26d0306 0x2d8441d8a81033e 0x98c1e88a4f108a)))))) (q (q (q (q (q (w 0x302c39b82a1105e 0x164036804d009e 0xac40a480bb029a 0x1af406d8706809b) (w 0x9540a486f7009a 0x216421c81a70562 0x1cc00b869d0bfa 0x155c19f882e809b)) (q (w 0x12e4422879518a2 0x3b435e805303aa 0x9a447782a101ba 0x9542fe88590872) (w 0xadc03980170d3a 0xa2026c04d022a 0xa602688210562 0x1e52026c9030f29))) (q (q (w 0x2fac671404f8576 0x114408a4073913e 0x4042ac82a082c3 0x1abc31e894f025e) (w 0x1ac41d8161164a 0x20bc0148759002e 0xaac2198821085a 0x1e520b0c11504d2)) (q (w 0x21d4319818398b2 0x1c4228d11185a 0x5c035811502c2 0x20bc1e880290eb2) (w 0x5862198821085a 0xf44616887f0d41 0x20bc00b88451306 0x20840148759085a)))) (q (q (q (w 0x22744bd41a78866 0x4cc4c08635032e 0x2e1c2298c6884db 0xc40b980b7058a) (w 0xb4c0dc82630eee 0x65c415822304fe 0xc2c22b84ed16b6 0x230c44e83f3110a)) (q (w 0x69c26d81330c6a 0xf4400b806b03b2 0x34413a842d105e 0x20840b080290eb2) (w 0x67c13d40318866 0x344018883b1502 0x20bc41083d102c2 0x1d6400b842d0866))) (q (q (w 0x16044c240318052 0x67c0a284ab0d5e 0x21ac4f440b781a2 0x5166628657113a) (w 0xaac0a281971295 0xa43ac80b7022a 0x13a0a2c01704aa 0x30e40a2404f8202)) (q (w 0x5c05b81150556 0x51641d80290eb2 0x18ec5818183105d 0x14cc3bb865d08f2) (w 0x9544d087f10192 0x20ec014875900d6 0x2ec0a28821002e 0x2d4c3bd87f082c3))))) (q (q (q (q (w 0x20ec014875900d6 0x60e0b08031002e 0x95401487990eb1 0x13c52441a7802e) (w 0x168c07c85250d7a 0xaac13487a91342 0x17f442c81a7022a 0x1ac0ec82550306)) (q (w 0x20ec0148759002e 0x58401881451042 0x12ec105818e809f 0x233433a848b0382) (w 0x1ac3e0879505d2 0x5c12a80290eb2 0x155c13482ab106e 0x21640278007108a))) (q (q (w 0x21140bc8031138a 0x13c4e2800710b2 0x1a1411941458062 0x211419783d9038a) (w 0xaec42c85fd1756 0x21d44bf8693137e 0x10543198639033a 0x20343ca810918b2)) (q (w 0x137c014875900d6 0x5c018804f04aa 0x5860a287f107d6 0xc74250849d19c5) (w 0x1f0423c838907f6 0x2e64039417987ba 0x2cc06481290202 0x19ec31b81790eee)))) (q (q (q (w 0xf7442c87951206 0x1fc40b0882f00ca 0xa43ac806b028a 0x5c018804f04aa) (w 0x45457b898080e7 0x1ac3bb87070196 0x2afc12788ee8167 0x4a6155826916fe)) (q (w 0x4cc31d867f0099 0x2164059812908c6 0x13c12a806b00ca 0x1d640398821002e) (w 0x2684231404d8052 0x216c42240658176 0x221413681e10a36 0x95440681f70b1e))) (q (q (w 0x21d431a889d07a2 0x4cc31c86f50c66 0x265c11f412980d6 0x2ce12a80b2828b) (w 0x5865d58c2d1089 0x19405981690251 0xa43ac804f002e 0x1cc410804d105e)) (q (w 0x21d42fe816080cb 0x316415d863310b2 0xc4027825500d6 0xf440148759002e) (w 0x1cc410804d105e 0x5e3ca80650202 0x2152014c5d91189 0x16c2864031802e)))))))) (q (q (q (q (q (q (w 0x3b406e8d44809b 0xca425f404f84d2 0x1d1a02dc48b0846 0xfd41f883d307aa) (w 0x1ce13482a080cb 0x27ca059c46113e5 0x137c41785ff0baa 0x1f9421d806b0622)) (q (w 0x7641f58127016e 0x2ce03583110166 0x1ab431487131979 0x9e419c87af0d12) (w 0xf141e1804309fa 0x15c40978ad11286 0x1a3c3788577137e 0x14f412a86350cae))) (q (q (w 0x20a403583110d82 0x17fc54640438ff2 0x137c021882f08fe 0x49c05b87e50876) (w 0x1db2094c1d907d6 0x1f9415581290166 0xfac093843b016e 0x1f944d0882c8167)) (q (w 0x4cc094c0bb016e 0x1cc20b0c63d00d6 0x1a5c3588181147e 0x32c3f2876d02c2) (w 0x137c0ec80bb01a2 0x2d4a0b0c06b0622 0x584059882d0bfe 0x10c05b87e5105e)))) (q (q (q (w 0x2ce691868a8087 0x1e02021c1290085 0x1fba094c7e514f6 0xc3c0944161822a) (w 0x1fcc0b082550fc6 0x1d1431e8cc282f3 0x60440241838046 0x1ee41e0872d09a6)) (q (w 0x1ac0c186fb0f22 0x8c2fe84330e8a 0x115c18787e502f2 0x1f8c3f781610a7a) (w 0xe7c1e288ae82f3 0x14b43c888f50462 0x60c28686fb0e2a 0x1f9416c8109059e))) (q (q (w 0x2eb43c080df00d6 0x10cc12a87df0fd6 0x14f43f780230e8a 0x22c094418f82c2) (w 0x9540b0818f0fe6 0x4a63f481790fc6 0x241455980230e89 0x58429e85770de6)) (q (w 0x89c1d486ea82f3 0x19a401b807f0102 0xb64304816f02ea 0x115c34d835d059e) (w 0x81405d801f0182 0x227443586c10d9e 0x14f43ef87eb0f3e 0x35341f7401f82c2))))) (q (q (q (q (w 0x138436a86ad059e 0x8c428c827909aa 0x70419480470aaa 0x26fc0cd89430a5a) (w 0x195c34786f115a2 0x20603582550a7a 0x1b0449e8181003d 0x1cb401187450102)) (q (w 0x5e41e283c3078e 0x137c3ef87eb128a 0x1fbc094825502c2 0x2adc66d401f8fd2) (w 0x156c0e185008103 0xe841bd86648253 0x76c46e88410fae 0xb6455887fb11ce))) (q (q (w 0x14f43ef87eb0b4e 0x9540b0801f09f6 0x58429e8569191a 0x151a0b7c255003e) (w 0x5e629e83c5116a 0x161405280a3025d 0x60c3f740a389ae 0x23d43f1830f0fca)) (q (w 0xf6c051870f197a 0x18f44a789bf0ce6 0xfb42d4806b0fd6 0x135c0d081790fbe) (w 0x7c317874504aa 0x305a051c1610a7a 0x24e43f187ef0bfa 0x3bc3f740a58dae)))) (q (q (q (w 0x1bbc43a83d90fca 0xb3c05186730a5a 0x2944a789bf0336 0x6843f9806b0a4a) (w 0x18bc3a2825502de 0x14f400f84fb09ae 0x137c3ef87eb02c2 0x1c5c3f3401f83b2)) (q (w 0x318429087e90f96 0x72051c1151892 0xf9c33d86590c6e 0x1f1c00f825505f2) (w 0x10cc08a87df0146 0xf1403080d8803b 0x24dc09881330042 0x266c0358cc516d2))) (q (q (w 0x1f2c48286590c6e 0xbe45d5867b0fd2 0x1f1c00f82550fce 0x743f985fd08b6) (w 0x763ef83eb0866 0x65c4ed806709d9 0x19640f18cc50382 0x25ca010c06b120a)) (q (w 0x18dc661406184aa 0x8c3a2806b00c2 0x1fac00e87e300d2 0x116a00ec0230e8a) (w 0x1f2c38b87f30bfa 0xac62d87e7022a 0xae0158c610fd2 0x874110818100f5)))))) (q (q (q (q (w 0x14ec39683c109e6 0x9542b88bdd0aea 0x1863e3801f0fce 0xca40e080c5080d) (w 0xd0453085130ba6 0xb6c3b280610aaa 0x136c28d80210de6 0x7c3f38255003a)) (q (w 0x8c3a2811500d6 0x1f8c1e8802b0f8e 0x2c443c040678866 0x17f42fa848b10b6) (w 0x1d14035801d05be 0xf4401587c70046 0x19c3f484330fc6 0xdf416c8c5480d3))) (q (q (w 0x1fec1d580610de2 0x1fac2d382e705c6 0xac011801d0fbe 0x1fa408a84330fc6) (w 0x25544cd407b80ce 0x1bcc4a78905198a 0x155403440a38df6 0x28c03d80610fe6)) (q (w 0x7c3f380670fd2 0x1d1401587c704aa 0x33fc13640618046 0x7c3f3825500c2) (w 0x1f1c011874500d6 0x10cc3f183d10056 0x1ee402811480c3 0xeac281854518a9)))) (q (q (w 0x1fac17382e30ff6 0x28e3f481150fbe 0x1e04245810916d5 0x17f403485f30aaa) (w 0x8c3a2801d05be 0x161c03387cb0fd2 0x150c28140a589aa 0x2943f987fb0146)) (w 0x1f1c08a801d09aa 0x19c3f487cb0056 0x147 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(3,15504023733),(4,119860593524869),(6,163),(7,119860593524871),(8,1139528367697231896),(9,119860593524883),(10,9798992004),(11,16913473660),(12,761166616981053492),(14,1121495269100732468),(15,98962824921129),(16,127248630033445839220056089),(17,136901278507060),(18,1121523312956350597),(19,5213156213486639687089770386890900),(20,30528513261094473681895444),(21,1121495274603864116),(23,14228693133),(24,2064508),(25,1139528367697362984),(28,563005484462972945),(29,9445872497402972569762),(30,1139537711398584407),(31,99143944944950097314693188),(32,10551960982613777399815),(33,7895661374394757095449),(34,1612345298024325127),(38,1771072099553237975047),(39,7342632903184512917653),(41,7969822193993922060423),(45,1022603762376758858507224866878),(48,75264192578193692235063348),(50,102762605791365006471888902),(51,9187518999530371211316),(52,77078208550957337650323508),(57,101167217819798),(61,136901278531636),(62,9887945740058838016004),(64,5679337158002905140103077129609241),(66,112710479192197),(69,968391029953650740),(71,62871743399174749788635270),(73,7637744768020833730696),(80,1139547061073059940),(81,9187500985131861729332),(83,12544200348019135275027),(84,140754468757724),(87,1139534965237276850),(88,1153043564894724256),(89,2069018730951779147328130038013958),(90,9408961000907982143572),(91,454910295165706265),(92,7748474768760792842387),(94,3984951630218240794649),(95,1139536064345866327),(97,1035946675980648595),(99,138552827101237),(102,139103724535895),(105,3800421139085556629524),(107,26296055177628833498177540),(111,1148554809815392471),(112,99516339626118),(119,17114800343),(125,6641530511650326749316),(130,14020088505353087189077),(133,8560329674634894262425),(135,1540278906819698695),(136,981897982156111924),(138,136901278269492),(148,1612345298024521769),(155,76472970796826986741596322),(159,1121518367436062918),(161,2576170584952838601561957374214188),(162,76775349875234926925299846),(165,9445854480808191361076),(169,1032519373351505834276999733268),(172,1720444883556876319),(174,9224371956933029240979),(175,139104865665236),(177,8523224522252052742276),(178,138549739823144),(179,125906229338245),(181,8043721780620946448424),(194,6087641739647932071944),(195,17181941979),(196,1153060607324954784),(197,139102651064468),(198,140754200363177),(200,8449626711986783191181),(201,1715930838569099349),(202,118211795656861),(204,1139529467276009619),(212,10773348923201055662084),(213,69823436044574056038678660),(216,8523350624692497358932),(219,1031425481885515910),(220,810742502202318980),(221,1026915284316102788),(222,139649050722388),(223,1026919682631049348),(227,10847946548528332202009),(228,9335174018560729006104),(235,1035923583082487942),(238,886464203846024866999950450725),(240,111225750624969260362235932),(246,1076479072627450006),(248,118207298977924),(254,1806001728584532012),(256,107603843818133973143019588),(258,1531292599561445461),(259,139104932896981),(261,75263823593770421912248452),(262,9445732883615903383604),(263,102266259734690),(264,12416524340),(267,153934245339143),(274,567044850418962585529831628948),(276,139102651064453),(277,1753254225954763819422961832527388271022904969905639071750),(278,1612345296145604655),(282,130870278536229392593764366),(284,38388006850642804671242262),(285,1044962122512343215),(287,9371990951566763475142),(288,113262516625542),(291,175930383654953),(292,14610298719827592052777),(294,210015244632123),(303,97318457409577),(304,139650795970704),(306,153933305774097),(307,1157518020081016917),(309,828761848916811924),(313,1004420928095289396),(315,84122774044758),(316,32039670540121858879045636),(318,1540281106178498585),(320,9445881510103007060174),(321,572024230267830320),(329,116558702551124),(332,876630),(339,15385147559110341468186),(345,136349105725449),(349,4685689184548448026632),(353,1044962122311327879),(356,995412629463040040),(363,572025879065395231),(373,136354073288849),(375,38085074311363110877102110),(376,140200551743650),(379,16644276277),(381,8458398706495535794414775813185561),(383,77380587534759446472622237),(384,1148554809680666774),(385,959366236432547864),(386,9372081034555299414190),(387,950348591616016516),(388,124804368744580),(393,9187514475588973748276),(395,68913457641414937878364168),(397,77380661294731738014671008),(399,309517049787042102961597005870),(402,116561924366468),(403,139103657238630),(405,1720444883556818975),(411,262474421489161483201370275844),(415,572017631654445087),(417,990878239953133701),(418,126457663250566),(420,37782953658532082238308398),(422,13577560326557894803480),(426,118209849376915),(427,70126147164368727669645445),(428,1567320846287667228),(429,1567320846287626268),(432,120411020517511),(434,10330933365181262250004),(435,932334193106534532),(437,140204713033943),(438,8449599695888791535749),(439,104465954127911),(440,9261301474976778084557),(442,1139547610224976085),(445,1711436586065436741),(446,15385147574503235821645),(449,125358352932996),(453,6490680590218210865775342847918111),(457,9445881502405955821775),(458,77380587557302186171629781),(461,202317387915335),(462,9408979025202364735701),(465,1148545463832322223),(466,69824827482160),(467,140204712845502),(469,69825901346903),(471,981899629812654132),(473,37480611536681379645898780),(475,140204713124021),(478,9335079440773625299148),(491,32946955232168386186657838),(496,1031423832416952468),(499,572025879065509936),(500,981902380739747986),(502,33551491928950896100589612),(507,77380587480733291763605588),(509,9187478468785342161058),(510,9445723875868704972953),(511,37480722248663321169739820),(514,9187519006129857609894),(518,124832438024648248009474088),(519,8191345279406278156433),(522,1771072098453726347272),(525,14966907031),(533,1878056576125411364),(543,1477228511097069575),(544,136904701190294),(548,959366238378950809),(549,569517707998579912017085382804),(550,11275468849),(551,122608030015634),(557,140754200232105),(559,77077507502626044578029774),(563,115465624213971494951698470),(564,17114325164),(565,981897982155833478),(569,8080646798916378140820),(577,14094348370055770456151),(578,1139527816062607517),(597,3726683702385613021204),(600,139104999956641),(620,139104932765880),(622,15436906723),(626,120411020517526),(628,1787965337627672585),(630,1121523316177797284),(632,1819630178432172085),(634,7748194938614287544873377897701382),(635,9408979009258372391072),(642,31133566412668950641164313),(647,1148555905367113890),(651,32040334654437557770166290),(657,12544168821173281521669),(660,9150657044280147460294),(661,7464233776522707238867563194990636),(663,195720251220053),(664,1148557008637190350),(665,10920927384338698674184),(666,563005484933226578),(667,1724939137335410775),(668,68915413117926276724334644),(676,8117540288163107569809),(680,1819524075560353845),(681,138554371571884),(688,13503584176538181550119),(692,4685959440113609506864),(693,139654017433774),(694,9445881522748531531966),(702,138001461330070),(705,140204444549335),(732,1144052860663316666),(737,7896021699202881994838),(739,886430358055547184898269569122),(752,38387453520386983784161311),(757,139650056839220),(760,9445872497405791477956),(763,1148555358832672879),(771,563006585048694801),(772,1787965337157812228),(773,1819630179841818677),(774,1769972931565568044),(775,1823994134176776196),(776,3318039),(779,15384967400829044949012),(780,65287897906426778783719557),(781,563005484933226532),(782,3547445),(783,202317521879085),(784,3318029),(785,139654017433791),(787,3514641),(788,14499618272979467206722),(789,9482775003198496850098),(790,1261054627659587589),(792,628943666177883989524696465574),(795,3449113),(798,3547417),(799,32038674249289998237229062),(800,8781695141208057651351),(801,3383583),(802,131403989008559),(803,3547423),(805,3252517),(808,3252519),(812,3449129),(813,972895731307806868),(815,3984960646214528458837),(816,307041169708493860410606764060),(817,1783483730447679532),(819,92367500075048),(821,1153058409173942441),(822,1153042465383112864),(823,1616862093402497118),(824,548888),(825,2150190453584585897409895756611588),(832,3547457),(833,3318109),(835,1139535514791747780),(840,126038929220839361126760468),(841,3481929),(842,2941257),(844,136901949825159),(845,119688268305299409180672066),(846,17181909145),(847,756685010740740136),(848,10330559516385485201430),(851,6198808653876867432469),(852,153934379556884),(854,3514709),(858,101167217893526),(864,1878069770868924436),(868,17114800281),(869,972895731106570375),(872,4685936921015491280927),(873,3481957),(878,3449191),(879,3481959),(882,307042076661112988414421516332),(883,6789217068524472606804),(886,17114833115),(890,3481969),(891,7969822190145161576581),(892,127004935659667),(894,101715093651496),(895,1121521665903853652),(896,1121479879092576280),(897,3468379737509561810964),(901,3416445),(902,136354073264332),(908,14647012049144898576388),(924,1144002826306830352),(931,32039855016569794759639046),(932,136349710737540),(938,1657394487230062640),(943,9445872495206566863053),(944,140204444393656),(948,1044962122311188649),(977,8560329707621182726294),(978,9372067511108141121686),(980,1026939476591943827),(982,1878056575655616589),(983,1531279404348096532),(984,14021056788617746849869),(985,9408668237791386419350),(987,7859069664260307075112),(989,76775977051016584639086727),(991,923346236244992154),(993,15385071001762416197637),(997,1035926876180766772),(1014,10330933367934202216473),(1018,7895895594564756512854),(1021,1035926878865449012),(1022,860279341270245384),(1023,1144039658134085701),(1025,12148088980),(1026,12080873597),(1027,1720444885033345118),(1029,136349240836228),(1031,954848893044170887),(1038,139104865656958),(1051,8449568153646822473861),(1063,14094924830806597222462),(1071,104465954152598),(1072,9187519004480455909527),(1073,1720444885033271358),(1074,139104932765844),(1075,115461677083684206663426110),(1077,3416421),(1078,140202162692246),(1079,139103052660764),(1080,3468379737509561810952),(1082,3383639),(1083,70126220694607953212260484),(1084,1071984270166614182),(1085,1720444884832018494),(1086,1153061708313116883),(1089,1860056472005361702),(1091,3383679),(1094,8117540287063797440665),(1095,3800484193329906098198),(1096,1860056470931103766),(1097,140754603188444),(1099,17114833116),(1100,74956610765771158812041224),(1102,3416405),(1103,1031444175731146949),(1104,3121493),(1105,115465033918161135172050969),(1115,262470492037476332793191841836),(1116,140202162569369),(1117,101167217746067),(1118,117110337872019),(1119,139104932765717),(1120,64077754376488664497987609),(1121,3416373),(1123,2924885),(1124,30528992889958886600376340),(1125,1071984270166769833),(1126,572017632124321840),(1129,1153058409173917865),(1131,360326454774513672),(1132,140754468700269),(1133,3383655),(1136,10469416990),(1137,1531270607113969684),(1138,17114833109),(1139,4686036001307274756144),(1141,959367887847833757),(1142,12349366422),(1143,12349513876),(1144,136901613223960),(1145,140754200207513),(1148,1603336999258464292),(1149,136904768684213),(1151,3137879),(1153,175930383663135),(1154,3449161),(1155,1153058409375523029),(1156,1153061709319880926),(1157,1333149062249390116),(1158,9335183030162325938380),(1159,1711498158918287452),(1160,9298203974172413624516),(1161,163284725137456),(1162,76170886956420413016080517),(1163,136901345706132),(1164,187472101801992),(1165,9445872504553489498325),(1167,1032519373351505834279147438100),(1168,101167217918085),(1169,137454121795771),(1171,1333121018595975206),(1173,101167217746053),(1175,175930383605791),(1179,1477224662940590105),(1180,1603340847884836949),(1181,1531279404817883218),(1182,810733700538114069),(1183,1603350193733673028),(1185,1477219165248233497),(1188,1531305793096949828),(1189,12349513892),(1190,85772107948056),(1192,16980582553),(1195,98967321813032),(1196,15385147566807594008644),(1197,1477236208819634246),(1200,12544240884268098887705),(1202,16711590021),(1203,11363577184513824161817),(1204,2695449),(1205,30528513252088372059619348),(1206,1720444883556851799),(1207,32038674262800797119340550),(1208,16711590052),(1210,92368640614409),(1211,136901949825174),(1214,3394583752915957235732),(1215,3481897),(1216,1771072098453726330888),(1219,139648446742653),(1220,3394583760612538630164),(1222,2629913),(1223,279249566853939220),(1224,98964569841716),(1225,1441250845328310320),(1226,9445881522748464136354),(1227,117661570228358),(1228,116556756058175),(1229,12101528030948404568089),(1232,16711590036),(1234,1026890540941869143),(1236,137454121820307),(1237,62870046267194771252543621),(1238,136904768659609),(1240,216195324652494868),(1244,4686036004056188305456),(1246,140754200363189),(1247,1333091880732508185),(1249,1612349146651058246),(1250,140204444418229),(1252,15369412777),(1254,140754200223928),(1255,1720444884832018526),(1256,4685968442363652587568),(1259,202317522370605),(1260,17047216301),(1261,1121523316177813670),(1262,1612358492500041815),(1266,120411020517574),(1269,136353871487108),(1271,1333088032106160145),(1273,3394583752915957219336),(1275,5756068766866458976280),(1276,2941269),(1277,109413756452999),(1278,101167216762901),(1279,139654017376430),(1285,69521167678161807784345734),(1287,9371702650813008240680),(1288,3800443658184345960468),(1289,65288783476258500376731781),(1295,9445719372819370082461),(1296,9335034403677772824780),(1297,101167015452695),(1298,1121523316177961144),(1299,828761848245624985),(1300,138001058799764),(1301,841876607301395186338562195524),(1303,122060220833942),(1304,1035947775090065607),(1305,1035944471051493460),(1306,1035945576267300947),(1307,15975637020401310310420),(1310,8560320698771720708229),(1312,9445705861470195286161),(1315,968382232652865668),(1316,1040432680938946695),(1318,76473819184912146277613718),(1320,1612349146651205670),(1321,314474552821487180410968883246),(1322,1657394489109307440),(1325,126037305911851280644087876),(1327,1612345298226176038),(1330,3023169),(1334,38387453520385336395939878),(1336,1139529467276443796),(1337,999917878962077875),(1338,67103352950414751847989380),(1340,138553901416550),(1341,572025877991653407),(1342,1130533264211607716),(1346,572025879065829463),(1347,136903425990740),(1348,4058770141607484588068),(1349,1139547606197010456),(1352,693309292636407484270724194324),(1353,139104060407987),(1354,1130522268155822230),(1356,11363649242107861958661),(1357,3023129),(1359,1261054626988498963),(1362,1612380484343226469),(1364,8117540287063797440669),(1368,1612358492500041798),(1370,126454307012661),(1371,119996218156275477900419097),(1373,16644276349),(1376,15385147562958699274317),(1383,108312969494662),(1386,1126026365982359730),(1387,175925082054687),(1389,1720444884026376251),(1390,981902380337037398),(1391,1445725307562344510),(1392,9150584978438899777668),(1393,202315508613165),(1394,9335115471767049961634),(1395,115465033918169381509677135),(1396,360325355262885896),(1400,202317387915312),(1401,3800484193329906098217),(1402,1121521663688933544),(1403,16711589925),(1406,68916815471344631917691028),(1409,1121517267924459668),(1411,140204713124076),(1420,131407076245695),(1422,21475344431),(1423,69521204589670400355795111),(1424,999917878962077831),(1425,69823657410009289765077124),(1426,1531279404482338836),(1427,9408979025202096021672),(1428,572017632124207135),(1429,139654017458350),(1430,130307430326404),(1432,9408961004756541432034),(1433,131407076188294),(1436,140754468577477),(1437,828761849185149081),(1438,139104932790456),(1440,115458614451231730585550888),(1442,140204444156057),(1445,999917878962176153),(1448,8486475169637499846790),(1449,140754200232117),(1450,1720444883556876350),(1451,7969822190145161560199),(1452,6198813158030546354216),(1453,1121526065091354820),(1454,972895731307823239),(1455,7859128219301800099880),(1456,1121523316177813639),(1457,140204713124060),(1458,8486358059002610696360),(1459,57430765635247113562521640),(1466,180324470562833),(1467,76170886956420412948971652),(1471,8449437547608159789189),(1475,1126026915805282482),(1480,66498889792906709446082693),(1481,139105000169629),(1484,972895731106570390),(1486,3210102802479491235860),(1488,1139547609218302100),(1491,175926021529617),(1493,1153058409308528856),(1494,140204444549336),(1495,999917878962176135),(1497,8191327264457945718919),(1500,972895731106242695),(1502,4058770140507771895876),(1505,9445881521098660233422),(1506,116010826244244),(1509,1139528917520195737),(1510,139105066508434),(1511,1130525566757953671),(1512,968373436022988947),(1516,727993369604457245891442688020),(1517,136345280520215),(1518,24696963089),(1522,202317522141225),(1528,7969822188495894134932),(1532,126035018141776923609833493),(1533,756652568838610967),(1537,1139529467276443844),(1538,1040432680939102358),(1541,7969961814927749488775),(1544,32040297616812779986280454),(1547,140754200363221),(1548,71335183677961894102401192),(1550,127008962560169),(1551,64381498707634834069553192),(1552,981897982155882520),(1555,122060220711065),(1557,311992929939422357805041467422),(1558,1540287703248683030),(1562,139105000063133),(1567,202318663221295),(1568,140204444410040),(1569,140204444549304),(1572,136904768684201),(1573,15906668685),(1574,139102651064516),(1578,2576128491667288936085707345477676),(1580,1261055726500126728),(1581,136904567357609),(1582,1116979029519540358),(1584,136904701575337),(1585,8781695141205238923414),(1587,8412679160296561352741),(1589,4685936921015491215398),(1591,139104932782264),(1594,122060287959187),(1595,8560118009301034123397),(1597,7822122094977765023765),(1598,99517547618454),(1601,4686035992509906411545),(1604,12618144951404268347417),(1606,1616862093603823717),(1608,7969822190145161552008),(1609,1720444885033345086),(1613,65289853400915678338285701),(1614,116561924366485),(1615,1261055727171264537),(1616,7969961814928219381896),(1619,8191327264456402321558),(1624,238047019081748),(1625,224857241853998),(1627,37782842978067640652152878),(1628,13134545706773861802025),(1630,1711436585126027349),(1631,810695765172363287),(1634,1333091880732491801),(1637,123314344715807602564980802),(1638,12147957908),(1644,99516943638678),(1647,1603350193599184932),(1653,981897982156013608),(1657,222108462784558),(1658,92369446740008),(1660,139648446742581),(1661,1603338098971279396),(1662,1153060609606852781),(1666,17114833053),(1669,136347965448279),(1670,1261055726500126740),(1680,756674562762661928),(1681,15089819494548301324294),(1682,1720444884831682607),(1686,762659319474213650280250245124),(1688,10939957300),(1689,16913465397),(1691,9371990951566763212966),(1692,1116978479696093205),(1697,77682892794679635838574742),(1698,7342632901535245418628),(1702,2535563671855448907461402672087084),(1704,140754200338601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c4378837d14a5 0xe941d5848d0692 0x2962d382e705c6 0xb64167822d05dd) (w 0x1bbc31e88db18b2 0x31612a85710df6 0xe5a06cc64516c9 0x12b408881910f7e)) (q (w 0x127c25284b70966 0x9c413785f3089e 0x31429d80d90b16 0x1fac05287f300d2) (w 0x1f9c00e82df0fbe 0x1f2c3f4806b003e 0x10cc3f1807b00ce 0xac3e382550e8a))) (q (q (w 0x166c2ca8023022a 0x1fca030c0a300c2 0x1842aa87fb00d2 0x264400e406180ce) (w 0x1a61e388d680cf 0x6043c0872d0212 0x122c65f887080f7 0x83403d88048147)) (q (w 0x17f43e5806b0146 0x1d1408a80670fe6 0x18401587c70046 0x146c5d685ea80cf) (w 0x1f1c00f87e700ce 0x7600e80610056 0x52a015c3130fe5 0x18600e87e5085a)))) (q (q (q (w 0xae03085fd0055 0xac010867b1325 0x17f43f987c704aa 0x316c011874500c2) (w 0x8600e87e5085a 0x349443184991a99 0x1a3444382d9059e 0xebc4f2832912b6)) (q (w 0x169c3ef87eb0782 0x1cb429c878105d2 0x1d1401087e70072 0x10b404587e30046) (w 0x1fcc08a801d0fca 0x5d2015c0610bfa 0x1fea033c6910176 0x19c38d85db18c2))) (q (q (w 0x132c24582730106 0x6043c082e90056 0x14e422b84610eca 0x7c01c87c70e5a) (w 0x8c3a280210fce 0x22c3f18115085a 0x1f9403085fd0fe6 0x64c082401d803a)) (q (w 0x861c78094803f 0x8e18084171839 0x309a015c12103e1 0x248a01cc33b0942) (w 0x1862030c20f0a1e 0x743f7406781ce 0x1ee1b48280803b 0x22e236847b15b9))))) (q (q (q (q (w 0x1f2051c0431029 0x6e10d816d0036 0x112203eca290039 0x129c03d40a584d2) (w 0x3d4071801480f7 0xae091802a818b 0x36600e893d18f5 0x72071c24719e5)) (q (w 0x2a1c3a5411185aa 0xc8c1c88b5a822b 0x146c26d8357122a 0x136c4d48015025f) (w 0x52e43084408263 0x17ca0b0c5531831 0x104c208829f0b32 0x18428782f10b22))) (q (q (w 0x5be28d84db0746 0x18c2030c3a300c1 0x316c60e814b0046 0x146c26d82af039e) (w 0x5e614b81ec8047 0x2b3c13883e5170d 0x60e28d84db0586 0x6e41af80030289)) (q (w 0x2d6c27689110446 0x5a0a2c51b09b6 0xb5400b418f8222 0x64e003818e8323) (w 0x240c3c5ff030d 0x2d6c11181b90a96 0x64c19d84ed000e 0x178c14b84228337)))) (q (q (q (w 0x14540b78bab144a 0x5be26d851b0a22 0x8fc21681791449 0x66c28a851102de) (w 0x136c5ad84ed0446 0x5820b7c51b001a 0x18ac05789ff03fe 0x276c19d84190012)) (q (w 0x2eac5128291052e 0xac003851b09b6 0xc842168a250c82 0x5bc28d84db0056) (w 0x5e61908008815f 0x306410185ff0b71 0xc941f2838d0b26 0x139444f8179002a))) (q (q (w 0xb0c5d58a25051e 0x144c057816f000e 0x146c288833b1662 0x27fa0bcc42d09b6) (w 0x60c0ff8a950bbe 0x146c26d84f31832 0x27fa0c1cbab000e 0x2eb40b0823f03fe)) (q (w 0x7b40c1838d0bfe 0x2bc0bc842d1756 0x1c28d84db02de 0xfa40028b76815f) (w 0xda40b7c1310b26 0x15ac1828b61051e 0x7fc10189ff080a 0x289426d85ff02c2)))))) (q (q (q (q (q (w 0xe345d580070a36 0xd7c0988b7682f3 0x27fc2b5830516c2 0x306401a81ff0406) (w 0x136c2ff817909e6 0x17f4003851b1756 0x1840a240359756 0x2444097836307d2)) (q (w 0x14006851b09b6 0x1c5ad82230372 0x29ec39e406189da 0x80c2dc816e825f) (w 0x265c1af836902c2 0x144459881d5051e 0x17fc03080350a26 0x146c26d8bab144a))) (q (q (w 0x2f340b94035800e 0xc9423f8b93000a 0xb4c59c876d193a 0x6142764061805e) (w 0x2054068806b00c2 0x1f3c3a682550866 0x64c21c803d0bfe 0x1c00e80af006a)) (q (w 0x105c0a540238046 0xa7401ac58f0ed2 0x73c1578d430bca 0x18628f818d1892) (w 0xabc14e80350545 0xd628f8c49039e 0x163431183bb027d 0xd412189ff0ed2)))) (q (q (q (w 0x1e2a057c51f00c2 0x23e4412883d1146 0x18cc4358875110e 0xf4464141318c6a) (w 0x4fe412883d0f16 0x51618883d11191 0x186c22e82791191 0x18c18881450532)) (q (w 0x4c6098812b027e 0x4c43a982670e99 0x2ac0cb8309006e 0x6c413582850176) (w 0x40426a8399004a 0x17fc00b8433180a 0x27fc3b4858f015e 0x155403082430c46))) (q (q (w 0x6341578c49006a 0x63a012c51f0046 0x2be28f818d0bfe 0x9ac0df4025804a) (w 0x12c43b80ab13b2 0x9463b81f303f2 0x163c60281cf001a 0xd412189ff0ed2)) (q (w 0xabc28f802300c2 0x98401689aa804b 0x4f408d81f910ee 0x9408586f90276) (w 0xefc3b4858f180a 0x90c31189ff1656 0x73c157800d00c2 0x9601a851f1892))))) (q (q (q (q (w 0x7e4016809504c1 0x1be409d813d1a8a 0x1860e7800d0216 0x4940558803015d) (w 0x265c1d683b900c2 0x312401a8055082e 0x21e4621851f055e 0x73c01288cb18c6)) (q (w 0x412012c51f055e 0x244c4f740359142 0xf2c269405584ae 0x2be23f85ce80c3) (w 0x27cc31a8457123d 0xb3c18f41058266 0x1bc438d8c3f15ce 0x42e36085350d66))) (q (q (w 0x9a092c2d30039 0x4bc3a6402781e2 0x1d6c4d083030f76 0xaac5a985a3004e) (w 0x1d0c12a89c5001a 0xaac5a985a3004e 0x4440128023001a 0x4be477801c804f)) (q (w 0x37413b8a490029 0x1c02098c26901da 0x4c6098874d0f76 0x19c43a9810b0eb5) (w 0x58a085c3d10a7a 0x4c408580ed01ba 0x9a44e2812f0176 0x8c16a801d11e2)))) (q (q (q (w 0x9e0138115004a 0x2cec085c2db0edd 0xac416a801d04d2 0x9e01180270e9e) (w 0x1ba42b08af703bd 0xd342bb839f0c52 0x1d4c33886570de2 0x245a098c74304aa)) (q (w 0x1b0466f80bb032e 0x32da09dc31110d6 0x1bc40988c3f074a 0x14d422e84590276) (w 0x1d0c3a9867104aa 0x1d3408883d10a7a 0x10e421681150e9e 0x8c27d80270866))) (q (q (w 0xaac4754027804a 0x2d043e7413184d2 0x3845b387bb05be 0x9a43ee89a101e6) (w 0x1fb4143413d8556 0x1c6c09e8c410f9e 0x1f443e6813b0c6a 0x4c609882ab04d2)) (q (w 0xb7c05d8255131d 0x292408080e10d32 0x9a409889a101c2 0x8c16a801d0556) (w 0x2582098c027004a 0xd629e8461006a 0x4ee34c89d915e9 0x4ec00a80f911dd))))))) (q (q (q (q (q (q (w 0xaac21987a9138a 0x4fe3fe82a0827b 0x259407e80ab12ee 0x95409e89a100d6) (w 0x9c09380250046 0x4f615582690262 0x1aac3698af709cd 0x1f34188846112c2)) (q (w 0x4ec5af88ee828b 0x14f40a28433138a 0xaac09e87d10ec6 0x4c401380250046) (w 0x195c29940278222 0x2dc437825502a6 0x6a088c5ff00d6 0x24407180550c42))) (q (q (w 0x1cbc313867d078e 0x14cc1fb865d12fe 0x9540358823085a 0x34406c80b5102a) (w 0x742ff819f0222 0x20f200dc951007a 0x10b42ce80df062e 0x2094068825500d6)) (q (w 0x742ff801b102e 0x33aa00dc951007a 0x60452084d30796 0xbec31a82650e56) (w 0x34421681870622 0x1d8c3e6803308fe 0x742ff801b0fa2 0x134c1e58c208037)))) (q (q (q (w 0x139a02ac1811482 0x242c32b886b11b2 0x67c188847f00aa 0x45439d842d030e) (w 0x6c00887430e9e 0x8c00e803d0532 0x5c2ff8951004a 0x43b6401b804e)) (q (w 0x31bc17f80558ed6 0x94011801b0556 0x6e01380170bfe 0xa1c07e80ab0f49) (w 0xaac134816912ca 0x205205acb2712a2 0xcc4128011016e 0x6c05a812481b3))) (q (q (w 0x9c00b80250046 0x95432b8cc48037 0x20943a68c6702a6 0x2ec00e83750f9e) (w 0x219423b80bf16a6 0x25442ff801b0866 0x940118027002e 0x250c6918cca8037)) (q (w 0xac0d54023887e 0x9e1698762804b 0x2d6255857f0051 0x2d205fc27512ad) (w 0x22da05ac311033e 0x1b418340df8f62 0x2562033c14700ce 0x10a41fc406d8a7a))))) (q (q (q (q (w 0x43c440e387ba 0x49608e80148223 0x3c00981f11441 0x2623d84770012) (w 0x2c8a092c1251645 0x11ca092c1250232 0x121c0ba413187be 0x4f667a87da8277)) (q (w 0x26c04a821f010d 0x3e007846a828b 0x3a051c0a31049 0x604030400f8026) (w 0x287c520800e8027 0x103a009c1810026 0xe6c1a740618796 0x52e378868f0786))) (q (q (w 0x21ac36089fd19bd 0x12a448441618622 0x120400741638ac6 0xad400e416f88e2) (w 0x5e6023896e82e7 0x15c42bb837707d9 0x6162ff859c8307 0x9442a081a31511)) (q (w 0x1f7469083aa831f 0x6c3e9869d0bfa 0x102c51b86ba8327 0x1f4c19783d117f6) (w 0x268400e419b8036 0x66c05d80d1033b 0x1b8c427419b8e86 0x227c1fc41a18e46)))) (q (q (q (w 0x38a0d3c2c90347 0x72071c16f113e 0x3d460f416f9242 0x4c6098816a8357) (w 0x720d8c32f0819 0x3dc00e4195832a 0x16ec09e82d501ef 0x155c00d87d2837f)) (q (w 0x282a0e2c7dd0c02 0x2d2c653842300ae 0xa1c00e4057823e 0x3a6074801c83ab) (w 0x117a0edc9770039 0x720efc369094e 0x2f1444641f184d2 0x7ce00e86fd086e))) (q (q (w 0x15a0cec2d50339 0x259400e40578562 0x6b60d6801c83ef 0x720fcc2890039) (w 0xaac00e41ff90be 0x3c6078801c841b 0x7210dc28b0039 0x9d407f421d851a)) (q (w 0x3ce079801c81ff 0x7206ec0dd0039 0x3b400e40e581ca 0x3e607c801c81db) (w 0x720d7c1af0039 0x6d400e421f8552 0x6e613a81b8836b 0x72110c94b0039)))))) (q (q (q (q (q (w 0x24ac00e422392e2 0x8c64de801c845b 0x72119ca2b0039 0x284c00e42438d6a) (w 0x95e52d801c849f 0x72130c7a90039 0x23ac00e426396be 0x9a634c801c84cf)) (q (w 0x72135cbd10039 0x31f400e426d96fe 0x59e0b3801c84e7 0x7213cca4d0039) (w 0x272400e427b99b2 0xa06513801c84ff 0x72142c8bb0039 0x121400e428791a6))) (q (q (w 0xa2e666801c8513 0x72066c2750199 0xedc00e428d8dce 0xa465a9801c851f) (w 0x3ea01ec2750079 0x22f400e40fb84ea 0xa5e1f0801c84eb 0x72070c0e10039)) (q (w 0x20dc00e41b7836e 0x1e003801c8553 0x72039c0730039 0x29400e404f809e) (w 0xaae47d801c814b 0x7215ac5c30039 0x2aa400e416182c2 0xc644718a98803b)))) (q (q (q (w 0x207c00d8818856f 0x24e44638960858b 0x17242e5853b08ae 0x9641e389d0858f) (w 0x14c0f481d6859b 0x1e1a0f4c14d0542 0x441341118222 0x2b0445b42c5858a)) (q (w 0x14f43858cbd1a9a 0x109c1ee81a285df 0x2ac5d78a748347 0x128c1ee822914e2) (w 0x7fa17fc42710da 0x401841ff843e 0x2e64272889e8603 0xc0e1ee8427189a))) (q (q (w 0x29cc211813903f1 0xc16251831a8273 0xa6c0e881d316a1 0xb5c41841d18b22) (w 0xac45a281d38f12 0x2544417801b104e 0x1fd439887cf04a6 0x20ba129c00500ee)) (q (w 0xad43b682dd12a2 0x20ba073c00301ce 0x5fc3b6895105b6 0x10e415c80e7029e) (w 0x1db4057882e81cf 0xb5a057c2d305aa 0x2d143c4883104aa 0x209c4a8882f0562))))) (q (q (q (q (w 0x39c0a7c7cf0036 0x31e4a880c681cf 0x20b2073c25301cd 0x2b6c0a140c7818e) (w 0xf0c1e2888710f6 0x2ef4366824b04a2 0x135c18889390ad2 0x323455241438aae)) (q (w 0x9dc0f8882f0542 0xac45a2883112a2 0x39c00d8827018e 0x20b2063c825105a) (w 0x10e40638c5b029e 0x14f400f40c7905a 0x39e169876c803f 0x5161af83c90289))) (q (q (w 0x4f20a7c1971131 0x3ec061425388f2 0x6ac13187b70d3e 0xf7400d8ba10452) (w 0x69a061c7d90852 0x10a41ee81870d96 0x2d7207dc0c30fb2 0x3ec3e886d10652)) (q (w 0x122c3bf801b0fa6 0x1f6421480c3175e 0x38c29240fb87ba 0x1f740ef839d0952) (w 0x6c0618baf01f6 0x30e3ec842907ba 0x1f643cd825307f5 0x6fc57e40fb8186)))) (q (q (q (w 0x3ec250849d034e 0x30c3ed842907ba 0x3c40f940c38fb2 0xcbc4ba88d681f7) (w 0xf043af8ceb0792 0x1f4c2ff81870992 0x4243ec84330036 0x69e3bf80c30f9e)) (q (w 0x1a6395897500d1 0xcbc03481810279 0x4243ec801b0fa6 0x1dfc0d380c30f9e) (w 0x3ec0bf802680d3 0x9e3ec80690e86 0x6fc09e83cb0261 0x1f3c219833f089a))) (q (q (w 0x1f743ec87db0186 0x13342ff85fd038a 0x1f6421980270996 0x11dc12940278efe) (w 0x22fc3814027804e 0x9c245877f0212 0x1f6400d87d3065e 0x1f6454580c30f9e)) (q (w 0x305c00d852480d3 0x155c29b40fb8fb2 0x1f3c00d87d3100e 0x1f6c013848b0186) (w 0x1a63ee87d900d2 0x23cc3a181090e05 0x227c200832f0176 0x129424f877f0592)))))))) (q (q (q (q (q (q (q (w 0x6c3e980fb00d2 0x9c24580c30f9e 0x283a034c7d90866 0x9c24580690bfa) (w 0x6c3e980c30f9e 0x2d5c0db40278fb2 0x10e40bf86fd01d2 0x30e0ce87d880d3)) (q (w 0x2a7c09982a70455 0x1dfc0a882e91206 0xd84675808302e2 0x2f743e7872b0a92) (w 0x2ec07080370756 0x155c3e487d50186 0x1c8c323863d0d02 0x1c6c16c871f0dea))) (q (q (w 0x1a43a182db059e 0x1f642dd813d05aa 0xde01387cd100e 0x6043bf844d1205) (w 0x10b41d587ce80d3 0x1f6409e8069006e 0x201c39186810b76 0x1a60ac877e806f)) (q (w 0xa7c0eb85991771 0x173c2c4858b0afa 0x89c61f853b0b9a 0x259c2918d2c8187) (w 0x1604331864b01a2 0x74458f40fb8afe 0xac4151829f0b22 0x1f542e380fb0e86)))) (q (q (q (w 0xc043e784fb09be 0x4c60ed80270f9a 0x5463e7842d0fb1 0x30c0a882cb0261) (w 0x1f642ab84fb03b6 0x2274391861d0f9e 0x1bd438e86dd0e36 0xc043ed80690e3e)) (q (w 0x30e01b80270f9a 0x3443288bd914d9 0xafc0fb866301f6 0xba4481824b02ee) (w 0xac08f877f0e86 0x1f642ab87d50202 0x9c3e683010f9e 0x1874323863d0d02))) (q (q (w 0x1a438d889d0e46 0x11e023863e8263 0xa420ceca6d09fe 0x1f643ed80fb0bfe) (w 0x1c6c44e87230c3a 0x1c7436e819d02a2 0x1f542ab84df00d2 0x2a2c01387cd0602)) (q (w 0x88a07dc7d90fb6 0x834121820f036a 0x1f643cd82bd0596 0x54458e80fa82a3) (w 0x1a0409880c305be 0x137c01b80690e46 0x30e128861e806f 0x1c7c37a8557006e))))) (q (q (q (q (w 0xdc4675403780d2 0x1ec26483931786 0x1f64034c4a3085a 0x17f43ec40fb89f6) (w 0x3ee01b87dd01f6 0x1f62098c0d104c9 0x5462fe819b0d3a 0x1f7407d87cf0fb2)) (q (w 0xde01387cd006e 0x1f4c07dc01b0fb1 0x10bc5a54037806e 0x69e24c877e833b) (w 0xd1202bc43100ad 0x10b40d5c9e506c2 0x61c0b584c8836f 0x22dc3ed83730bfe))) (q (q (w 0x8543bf84910692 0x2f742ba856f0e56 0x10b424587c90faa 0x16942ff85ca82d7) (w 0x155c64985d70fb6 0x6fe33386ef110e 0x6040e2c5ff0279 0xf040e8c4cb0992)) (q (w 0x6fc5ee816b0e56 0x122c3ec842d034e 0x3ec3e98557006e 0xf240db8cea82d7) (w 0x2f7439581d10796 0x1c7c37a87d9085a 0xb8c3e9855715b6 0xf9c37241a78916)))) (q (q (q (w 0x1f240df824b187e 0x7ec07d87d309be 0x126424883c50fb2 0x69c0b5877f05da) (w 0x15d20e8c03701f6 0x7443ec81bf0496 0xdc2ab81a702d6 0x28c20b5c0fb0fa6)) (q (w 0x162420e84c906e2 0x3ec2fe8068834f 0x1a63ec816b0fba 0x1f643e681510f9d) (w 0x1f7207dc02700d2 0x1a43e780fb1a42 0x6c02b4037806e 0x1f3c16d830080af))) (q (q (w 0x1d8c01387cd00ae 0x2c41828cea80af 0x10b400d85fd00f6 0x1ee54d8bdc80d3) (w 0x2904080872b06ca 0x155c5188ceb0846 0x6c3e980690fba 0x1a621680b109a2)) (q (w 0x2c600d8369036d 0x1a605881c500d1 0x9c03480330279 0x1f3402b87430d4e) (w 0xb741484033804e 0x9c3e687cf0602 0x2409e40578ec6 0x12b425780570942)))))) (q (q (q (q (q (w 0xa4202bc037088e 0x12f4260876305a6 0x1f6401b80570066 0x2d6416a828a8067) (w 0x1f6c250842f1766 0x11f42378ceb08fe 0x1f6202bc033006e 0x15c3e740698326)) (q (w 0x484212405780d2 0xcf4590406987ca 0x1f3a07dc4a1085a 0x11bc67580fb0336) (w 0x9c3e6803708fa 0x9c0cd87cc81f7 0x4f602b87d90f9e 0x83463a826d0d3d))) (q (q (w 0x4f4250842d03e2 0x15c05f87d901f6 0x11bc675847f0fb6 0xce01b803308fa) (w 0xada01bc9490435 0x10b4155405781aa 0x1f64019801b0a4a 0x10b40c28164817f)) (q (w 0x1f64019801b0a4a 0x64c0cd4033817e 0x1f3c01387cd0fb2 0xb3c17740278066) (w 0xce38d824b04a2 0x1c32004c46d0011 0x14bc41a40bf893a 0xd9c07e8d3081ab)))) (q (q (q (w 0x2e4c163805481f7 0x8ca07ec01b058a 0x227418882570402 0x2ce4486413d90d6) (w 0x54623b85f10b96 0xa2a0b2c5570599 0x19bc55840f181e2 0x2654178856c82d7)) (q (w 0x236c44384668327 0x5e427f419b8aae 0x9fc01341798a02 0xa5443e841e836f) (w 0x17f42168c410946 0xa540f68b18837f 0x6c2168c41037e 0x208c0008830837f))) (q (q (w 0x215c1d588428003 0x203c07d41c5905a 0x9e423f808b0156 0x8c427585c90b9e) (w 0x7c40ea81f70f56 0x17fc1068221036a 0x66c32a40ab824e 0x22c2a6819281f7)) (q (w 0x1eac06c8b63160e 0x22e06383eb0bfe 0x1d3452a8cb10df5 0x14ec00d8827018e) (w 0x3440458831015e 0x9c063874d04aa 0x81c292408b8bfe 0x20542ff8c170036))))) (q (q (q (q (w 0x2ac292408b8116 0x6c118820d09b2 0x22c2ff80c70e9a 0x172c23f80e68117) (w 0x2ae14785af0bf2 0x366045817309b1 0xa1c3b682c71049 0x209c06c881508fe)) (q (w 0x22c063874d0036 0x4f438d40e78b96 0x209406c881510f6 0xb7c07385a50cd6) (w 0x2ac418801b104e 0x88206cc08b02e6 0x6340f8829d03ce 0x17fc04580d902e6))) (q (q (w 0x3f42e280ae81b3 0x209422d8433102a 0x1d3406c85ff1aa2 0x2942057c08b018e) (w 0x1bc438d8c3f09ea 0x173c17d853b0db6 0x20a4082805d015e 0x3442ab818f03b2)) (q (w 0x116c21988150622 0x22c2ff8d51104a 0x1d3406c80ab1062 0x22e00d8827018e) (w 0x202a055c11f04e5 0x207a057c119023a 0x1c401340d9822a 0x39e1238cb280e3)))) (q (q (q (w 0x1d8207ec01b104d 0x136402a4105841a 0x1e5463787928233 0x4741068792823b) (w 0x1e4c10684d8823b 0x4463ca811d0222 0x266a08eca7d0b99 0xc4417d413d8d1e)) (q (w 0x18623e806082e7 0xc0208ccc6f0231 0x87c027418d86fa 0x4960068124809f) (w 0x14a20c7c2d50519 0xbf405941938036 0x19e0be80668167 0x1eca0bec5570bc1))) (q (q (w 0x2fe20dac1f111da 0x135c44789390b7a 0x1a4c0ee80270032 0x137c06a86b70dbe) (w 0x1acc4358cfb01a6 0xc4418083d1185a 0x34e12e80268033 0x9a06ac1ad004d)) (q (w 0x147401341ad8a42 0x776157802683a3 0x9a0efc1ef004d 0x7ac01341e784b6) (w 0x1e603c802683d7 0x9a03bc077004d 0x1bc013407580ea 0x6be0d7802680df))))))) (q (q (q (q (q (q (w 0x9a0f6c2ad004d 0x72c01341ef8422 0x73e0e780268397 0x9a0d9c1b3004d) (w 0x7d401341cd839a 0x75e0ec81d6804f 0x6e20ddc1d90375 0x76429341b983b2)) (q (w 0x7660ec852483e7 0x20fa0faca230a09 0x2420fbc8490036 0x128405f409182da) (w 0x5b668583aa817f 0x12604e80490131 0x52016c02d0371 0x6e6648814d0236))) (q (q (w 0x7ee0dc80710029 0x52460580db0029 0x52100c11f029a 0x2e208dc11b022e) (w 0xc8c32d40b982b6 0x221c02d8b5482b7 0x6e664d81b880b7 0x872108c65503c5)) (q (w 0x5210ac0ed035e 0x19da113cd4516ba 0x8f40eb422b80b6 0x9c40908355053e) (w 0x846441821083af 0x3ee12a80fb03c5 0x78e35586d3127d 0x9bc15181cb041d)))) (q (q (q (w 0x63a119c7b305e2 0x9a20c7c21f03e2 0x6bc06a801505e2 0x90e027828a847b) (w 0x58e0b180091125 0x1c603880770029 0x4ba03bc0d50441 0x93c0fd424781ba)) (q (w 0x13c20fdc1f10dfa 0x48c039424f8c1e 0x1da129c1ef039a 0x84c571407783de) (w 0x2f3c599841c8427 0x95e2f985f50b12 0x133a12dc1ed1941 0x14c41b5847f0762))) (q (q (w 0x2ad212ec4a30bf6 0x2340074263864e 0x236024809b0106 0x2341e583c9001d) (w 0x33cc02b860e811b 0x3412188b880af 0x11642e081828487 0x2bc406f85768307)) (q (w 0x163c01b40df997a 0xde27c84f30616 0x14aa0b1c5fb02c5 0xb7c1d3426587da) (w 0x7fe08f81fe84db 0x5202fc05f0e8d 0xdb2037c06f00ea 0x3417f407581ea))))) (q (q (q (q (w 0x894016811c81eb 0x17340ba8587005e 0xd3c02f8352805b 0x17e0cf842a805f) (w 0x4760ee81ed0ead 0x1040bb81030c1d 0x6b42cf422589e2 0x38c1da8b5c84df)) (q (w 0x6c48381d9072a 0x2c0c06285ff0852 0x39a071c00d07f6 0xf1c5198be514ca) (w 0xfdc682872f1046 0x38c40d842d0bfe 0x77463740e38036 0xd6436180e301cf))) (q (q (w 0x6440b484570b76 0x9ce4c6890281c7 0x1ca403dc07b0261 0x59213fc8cd05d2) (w 0x9fc392873d05d2 0x69c2e541658aae 0xa1e26f81d8834f 0x6c0d3848b02c9)) (q (w 0x10b40098255030e 0x152c2e741658bfe 0x1284251800f107a 0x6c0d385ff030e) (w 0xa2e2ff842d030e 0x61400d8165050e 0x6240074165885a 0x31bc0b2817f07fa)))) (q (q (q (w 0x77421685ff030e 0x6c22b832718de 0x2c0eb40e381c6 0x38c0c841658036) (w 0x233417488e081c7 0x115c2ab81a70916 0x10b40c385ff0036 0x33e400d8ab504aa)) (q (w 0xb5422b801716c6 0x39e0738016830f 0x38e07182d5030e 0xf7411481990049) (w 0x61e071881f084e 0x122c19486d11071 0x2b845ae87930606 0x8a421383dd0056))) (q (q (w 0x62642180f510ae 0x8a40cc8015030e 0x34cc071881f084e 0x7840ac418781c6) (w 0x18dc35441d784aa 0x1e4c48182878cf6 0x9543ab828d81a2 0xbe214ac0e3030e)) (q (w 0x18f45484287850e 0x2d544668723048a 0x1c3426580830916 0x6042a481ab05d6) (w 0x13ec2ab807b0e6a 0x106c3d141ab81a2 0x136c5498d37047e 0x8fe0e7854b03a2)))))) (q (q (q (q (q (w 0x69434086470449 0xc443d780290d5e 0xf4c221823f1072 0xdcc2a8868308ca) (w 0x115c24584a1017e 0x174406888091092 0xa607182e90b76 0x8ec0d98a3d004d)) (q (w 0x136c1618d37002a 0x25aa013c1cf03a2 0x279427283290202 0x184265800f0782) (w 0x25a45ba40618302 0x152403041a58262 0xc440d287350302 0xa463a80271072))) (q (q (w 0x3440b481ab1086 0x1e4c17482950ba2 0x38c22b8757030e 0x173c0b980a080c3) (w 0x12d43c981590e36 0x286421848b017e 0x520b9c57b10f5 0x604049808d00fe)) (q (w 0x19f437a81e080ff 0x2361748903119a 0x68203fc06f00fd 0x13a419481330c7a) (w 0x3a049c09f00d2 0xbac03f809d0106 0x66a04ec06f0302 0x1bec377863d038e)))) (q (q (q (w 0xecc330837f0ade 0xd6c049809d087a 0x183433186bf0c9e 0x914128824b03fa) (w 0x1e4c17482cb011a 0x155c03d87350142 0x5a440488491086 0x61c2dd875701a2)) (q (w 0x38c030829508ae 0x79c069813680c3 0xcec034807f004e 0x3fa034c00d0e1a) (w 0x1bc09d808f0006 0x262001c08306be 0x23c15281df0482 0x2c090827106aa))) (q (q (w 0x1a41af80830006 0xe0c081cf05d6 0x1f0c31e87190259 0xfc1eb86970d1e) (w 0x198c35f868906b6 0x94412581fd0c1a 0x227402b400b8766 0x157c08381031186)) (q (w 0x240c046898f0cf2 0x9c41c83110016 0x100c21e85b102ba 0x16ec2e888091092) (w 0xb2c0b4802909f6 0x1843c980d105d2 0x61c22b8757052a 0x9cc098400b81c6))))) (q (q (q (q (w 0x2c001873504b2 0xa5403087930052 0x61c1f5816908ae 0x34cc2e880e30eae) (w 0x225c42b400381c6 0x38c22b80030017 0x122001c0e31a66 0x3174101820904be)) (q (w 0x5c40ba80ad089e 0xbac22b800302fe 0x38c05f8083093a 0xa403c825a8053) (w 0xa6001817f085e 0xfe01285891869 0x44c41c809f0a96 0x15446088611124e))) (q (q (w 0x5dc02082d10596 0x100c2dd86610886 0x49c0b488091092 0x2fc0428373085e) (w 0x1964321855d0abe 0x23342ab88430cf6 0x1cd45d3867704b2 0xc3c982e90052)) (q (w 0x38c25188570916 0x802014c0e31a66 0xa4020c127023a 0x5fc21780bf010a) (w 0x672014c0e30006 0xf32024c2eb07c6 0x210c09280850072 0x19f444386f503ae)))) (q (q (q (w 0x12439a8ba70cee 0x174417486010b76 0x132c3c981691012 0x10bc0bf8029099a) (w 0xa622b80e30006 0xa442b84f71a65 0x38c001842f02fe 0x1bdc020402988ae)) (q (w 0x106093811d023e 0xc217817f0052 0x68a001c0e305ee 0x2b82014c49d0942) (w 0x1261ee842700ea 0x145a02bc9f70e95 0x83a030c3d507a6 0x345724069801a))) (q (q (w 0x1d6006827880df 0x291a01dc00d0075 0x341054079801a 0x1fe0068d4480f7) (w 0x19a027c00d009d 0x341134067801a 0x23e006823c811b 0x122006c00d0465)) (q (w 0x12623f881f0052 0x2274443817307e1 0x185a049c6350c66 0x19e424884990e8e) (w 0x193430585510352 0x2a7c02e80630c1e 0x17616880d10266 0xf3c13888670b25))))))))) (q (q (q (q (q (q (q (q (w 0x9c0e884db039e 0x2274443884307e2 0x17431a86330126 0xc2e8879305d2) (w 0x34426f88091092 0x215c17b80490eae 0x622013c2f71a0a 0x8a40cc80c5004a)) (q (w 0x1761ee84270316 0x41c0818063049d 0xba44be89f30d02 0xc441fa87930d5e) (w 0xc02e881f01a2 0xbdc3ab88091092 0x11fc00580271072 0x215a005cd3305ee))) (q (q (w 0x1d5c6828049051a 0x9e005825505ee 0x20e405b805d103d 0xbdc0058757004e) (w 0x36c038400b9a66 0x34ca013c14d0292 0xbdc005881f1796 0x112c1f280668093)) (q (w 0x5fc217804080bb 0x8d2020c2f70016 0x25439181c30112 0x504041815907fe) (w 0x804386848b1972 0x1742a484cb103e 0xf1423f8bcb1722 0x215416587350782)))) (q (q (q (w 0x30c5d38a5517ca 0x19dc36686ef05aa 0x13943c982e900b6 0x10bc42b8557023e) (w 0x210c00582f702fe 0x34ca02dc04104aa 0xbdc0bf805b04ba 0x2bc0a3405b8016)) (q (w 0x10bc06d803e80bb 0x1c34042854b005a 0x20e408f803909ca 0x1241f5817f085e) (w 0x2c23f805b0082 0xd0c02e402d85ee 0x2e9c0f2873500b2 0x17c05d86790cae))) (q (q (w 0xba4016819f016a 0x11fc0b188570f26 0xbdc0bf842f0006 0x954024800b00b6) (w 0x992005cd330082 0xfc4126821307a6 0x18e444e88870dea 0x4cc18686350c66)) (q (w 0xb62ab80d113e6 0xfc201cc91907e9 0x18cc44e88db1386 0x27cc09983470c6a) (w 0xfc40308936807f 0x18d431c889d0d26 0xba01cc06b0072 0xf4c19980450d2a))))) (q (q (q (q (w 0xfc405380650afe 0xc440f183f4805f 0x116216800a8083 0x2cf2024c1ad0b39) (w 0x644005804503ba 0x6fc12b40598016 0x1ea02dc4a30bfa 0x29c411484770052)) (q (w 0x3a02ec19107ba 0x3e250802908ea 0xa6005804500b9 0xa40ec81850321) (w 0x2c00d8059008a 0x17600d82628053 0x69c2458b290f0d 0x9542ff801b10de))) (q (q (w 0xe6444e802e80bf 0xe400486f10d42 0x1ac01f81a717ca 0x1d9c01f802c805f) (w 0x84400481c30026 0xbc24584a104fe 0x1ac00d82d300be 0x100c14c85ff0b76)) (q (w 0x2612a805d0aae 0x2406880c900bd 0x2c001805d0aae 0x1de423f828a8007) (w 0x137c005800305a6 0x2c400d818503b2 0x2c02280590052 0x1cf2001c00b0322)))) (q (q (q (w 0x1d442ab848b1652 0x2532004c00b0036 0x17fc00481a708fe 0x16402282550162) (w 0x1d6c0c8800b0036 0x16a001c00b0006 0x2c02280030036 0x2611582f88007)) (q (w 0x2c00189510321 0x2e159812a8007 0x169c19a849302d5 0x322447f88068027) (w 0x210a014c3d1092e 0x215401e802d82da 0xb54001882d10ae 0xc02017cd3311ca))) (q (q (w 0xbc40f803985aa 0x15ca017c003105a 0xf62d285bf0bee 0x169c12a8adf05f1) (w 0x1d7c17583cc807f 0x11623b84d30cda 0x9c0dc811700e1 0x207c21a82f702fe)) (q (w 0x20b401c802f03da 0x33442a40278006 0xba424b81c5007e 0xc4168857004e) (w 0x1bb402240278f26 0xbdc0bf8d330bf6 0xbc40f8435004e 0x9e001882d0072)))))) (q (q (q (q (q (w 0xbe24b82e9007d 0xd2201cc0c70e99 0x136437f403f8926 0x17fc0ee826f008b) (w 0x5c0ee811880b3 0x61448d81d880b7 0x17600d84330bfe 0xc00b805500b6)) (q (w 0x15616a82d3004e 0x4202dc08b105d 0x1240a84011950e 0x174024c4330bfe) (w 0x202ec027002e 0x16400b400196c6 0xc013805b0602 0x11fc460800080b3))) (q (q (w 0x5c02a801b064e 0x9c02d830100ba 0x722000c0590006 0x54c38d873d0656) (w 0x2ec07582070e9e 0xc9c23f88650092 0x4400b85ff0036 0x16c18080170002)) (q (w 0xb5402a80270006 0x25b401f8a548003 0x1c4444386f5100e 0x72c14e40038e12) (w 0x8a403c83028023 0x72c17a4027989a 0xf941aa80b9053e 0x4078403f84e2)))) (q (q (q (w 0x15600081b68093 0x56a02cc1650119 0x9c018405d81f2 0x20b4003802c804f) (w 0x215440e8001004e 0x9c1038030804f 0xb6000805c804f 0x109c51784e5001d)) (q (w 0x3c016802a801f 0x3c43ab400f884e 0x3c416402b8002 0x3dc0a7821a801f) (w 0x9c12a82db0eea 0x3c02a806b03e2 0x652007c0010056 0x11e400e402b8002))) (q (q (w 0x3dc097401d8002 0x209a016c001041a 0x16202ec01b03a6 0x410681f10852) (w 0x41412a805c80b3 0xaa402a8059004e 0x4007820d03e2 0x95453d898680b3)) (q (w 0x17c16d875c80bf 0x9c0078059005a 0x4007810500aa 0x1c2c4878036801f) (w 0x16a013c001113a 0x40fc402d8602 0x16600081d4806f 0x87202fc0010435))))) (q (q (q (q (w 0x407b40618002 0x19600080dc80c7 0x3b2033c00101c9 0x407c40718002) (w 0x1ee00081f080f3 0x88a041c0010441 0x40ed40858002 0x22e000822c8113)) (q (w 0x1f2046c0010461 0x4130407d8002 0x26600082668127 0x5ba04ec00104d1) (w 0x4135409f8002 0x29e00081668143 0x9ea03ac00100e9 0x409740ad8002))) (q (q (w 0x2c600080d6815f 0xa1205ac0010501 0x414740b78002 0x2fe00082908173) (w 0x1a061c00104e9 0x403940078002 0x13e000804e80e7 0xaaa052c0010149)) (q (w 0x414440c58002 0x326000821e818f 0x3a2066c0010419 0x407040d18002) (w 0x35e000816081a7 0x4e206dc00101e5 0x408840dd8002 0x38e00081ae81c3)))) (q (q (q (w 0x7ba072c0010369 0x406a40e98002 0x2ae00080aa81ab 0x63a075c0010429) (w 0x40fd40ed8002 0x3ce000824681e3 0x23a03bc00100ed 0x4129408f8002)) (q (w 0x3e6000829681ef 0x7fa07fc0010485 0x65c01340018002 0x6341bd813c804f) (w 0x4161e187548207 0x41e018802d02bd 0x315207ec0fd1059 0xb6416781c3031a))) (q (q (w 0x169c43d80fb0e36 0xc0818a5281f7 0xeac07d82e705c6 0xe03582550b4e) (w 0x2207dc2df0111 0x9dc000842f05be 0x15412a8403014e 0x40e007881e8013)) (q (w 0x208408180cd18dd 0x26641f34111801e 0x33412a8c411046 0x3c40c81110206) (w 0x3312081c055000e 0x15d41bc88b70432 0x196437a812914aa 0x16ac2d6849911b6))))))) (q (q (q (q (q (q (w 0x19dc33d867d0af2 0xba44818283119a 0x1d5c3c9855704aa 0x1c40488430012) (w 0x2602a84030532 0x17ec1d38cfd08d1 0x2442a88570b5e 0x32403f8c268223)) (q (w 0xbe203fc07b014e 0x20455b82cf0492 0x2bc0688aba8227 0x2ec07c41178192) (w 0x19cc4df40f980f6 0x18b454f82d9059e 0x202408184030532 0x3fc3ab80071086))) (q (q (w 0x18dc32c800910ae 0x95408882f90cf6 0x331208cc79300aa 0x60c2df81f3004e) (w 0x1c2c4bf86f501be 0x44c31a8639113a 0x40c201829905b2 0x210c08882551012)) (q (w 0x3fc3ab8055000e 0xb84172800910ae 0xb6404040278232 0xa64013867b0c6e) (w 0x202408181110806 0x215c07f875700aa 0x263c981190012 0x2ac03f84b903d1)))) (q (q (q (w 0x1c03d80a70236 0x1d4416b875a804f 0x2060cb808480ff 0x95403f806b1302) (w 0x310405780bb000e 0x3140138c6f002e 0x1540b2842d139a 0x26c203fc009019a)) (q (w 0x1e5c1f382df06de 0x9c03f873d0f1a 0x10b44e68017018a 0x2bc05d8c6f1882) (w 0x24066816504aa 0x2602a800700f6 0x29ec19f83011465 0x2401c8007001e))) (q (q (w 0xc02013c05504aa 0x3c40f8757022e 0x261a03fc0090072 0x33436480af01a2) (w 0x125408687468207 0x43c61683f3091e 0x19e443a889d080e 0x43619783d10cee)) (q (w 0xbe438082df0139 0x1d4405780bb021a 0x45418081030ea6 0x954013807f019a) (w 0x154003800f0072 0xf9c08340278012 0x3c174881f1086 0x15412a8009000e))))) (q (q (q (q (w 0x1c2c37a80de80ff 0xb842e082d9113a 0x262431a863905ca 0xf440848d0d131e) (w 0x6343d8803c8207 0x102420583370916 0x227438586f504fa 0x19dc33c867d10ea)) (q (w 0x182201ec3d10212 0xb643318673009a 0x11a401e8ad7059e 0x40c06780c101f2) (w 0x215c40488431092 0x207c41681070212 0x1c007825500fe 0xf602a80270012))) (q (q (w 0x222026c0810829 0x1ac12a807b027e 0x9c02a803d019a 0x1fc080804c80ff) (w 0x15412a802700d6 0x243c44027807a 0x9c3c34009804e 0x9c3c9400f801e)) (q (w 0x46c07d83e6807b 0x1c39e878d014e 0xc0401e8255004e 0x13602a8009001e) (w 0x1e3c3c180030f19 0x1541808027000e 0xe004800f009a 0x9c39e86c90f2d)))) (q (q (q (w 0x26c2001c003007a 0x2bc05d8b9d1446 0x1c03d878d065e 0xf40668255004e) (w 0x3c001805507a2 0x1e400a40038012 0x38c01b400780ce 0x30c00a400980f2)) (q (w 0x1ec07480f70012 0xb0406a8068801f 0x5403280a100c2 0x4055802781d6) (w 0xf64ec81ba806f 0x13605b808b0029 0x5402ac0e300c1 0x5403c805480cb))) (q (q (w 0x196069806480ab 0x13202ac0c300a9 0x1a026c1dd01ee 0xda033c2a1039a) (w 0x18d4089403781ee 0x3a40e6805480d3 0x1fe001810a80f3 0x1dd2040c0cd015d)) (q (w 0x3b43ab40898132 0xf601e80848117 0x19e03d8067015d 0x26606e81350845) (w 0x2aec050c0d117e1 0x29e217811f0192 0xd5403a81cf15a9 0x27c00a83e50242)))))) (q (q (q (q (q (w 0x1ec07480f700ee 0xfc00a40758006 0x3dc06980e913d6 0x22616d8088807f) (w 0x309c54a84b100a5 0x1cc038804f002a 0x10bc08f80af01e6 0x14e3ab80390192)) (q (w 0xc401c80a70ead 0x6ec04c405380a6 0x13c01b89d90972 0x2ac05781e900e2) (w 0x6c2e8811f0002 0x31405f80cd00f6 0x1c0201bc003085a 0x29440e082a10246))) (q (q (w 0x1d3c3a88557191a 0x33459e8017006e 0x6c01c842d00f6 0x1e4a01bc00300a6) (w 0x13e0188075125e 0x109c04982290049 0x250a012c00307ba 0x1aa418882170166)) (q (w 0x20e44218025103e 0x5f43c940258006 0x9544df8105004a 0x196431b86f500ea) (w 0x13c33d867d120a 0xdc41c88090062 0x1403240258006 0x3dc16d8775007e)))) (q (q (q (w 0x37a002c5d101d2 0x1c2c37a881f187e 0x19e433e802b113a 0x202416d892f0eea) (w 0x1412a82cf05b2 0x1e4c00188390a7a 0x2fa002c299004a 0x9621680170bfe)) (q (w 0xa4c53c87670285 0xfe29e85bb05b6 0xba43ae80350f0d 0x3c026807f007e) (w 0x312007c0250036 0xa64007842d03b2 0xc01b80050036 0x1402d882c800b))) (q (q (w 0xb3c16c8178801f 0x70414e82df11ce 0x155c26b8c8d14a2 0x2094074800f01fa) (w 0xc03d80051052 0x3c02e882c804b 0x1744002802504aa 0x742c88058800b)) (q (w 0x1e2a007c43300c6 0x6c40b88330052 0x275c023401d800a 0x55c0aa822f07ae) (w 0x191c37a817702f6 0x31ac391871f066a 0x210c2ab832b0da2 0x1dd441c88091092))))) (q (q (q (q (w 0x4241748497018e 0x3a43c980490eae 0x140188301103e 0x2a40c940258006) (w 0x1dc01d864513f6 0xc074807b08ee 0xa400380ae8053 0xf1c048402981d2)) (q (w 0x1cd4159800b04b2 0x18cc31280c70eea 0x1243ab81091122 0xc0440f80e90f26) (w 0x82005c0050062 0x163460183bd0706 0x17440a286230326 0x16340c940218006))) (q (q (w 0xe3c0378c030c8a 0x11dc03d8c4b010e 0x34da01bc003018e 0x1bc0f58b2d0d0e) (w 0xdc04b82370106 0x2423b8021098e 0x1e414e80c700ee 0x144025807b13f6)) (q (w 0xc2e880e900ce 0x8dc625806e8043 0x130c262809b012a 0x11dc02580510042) (w 0x1e403d829d00ee 0x15400180e900ce 0x3a401280290016 0x14180881f0062)))) (q (q (q (w 0x1408482ba8017 0x2c12a806b01c2 0xc0440f80490eae 0x1ec044800b800a) (w 0xcc4dc402181d2 0x20244248497139e 0x14009853d0b4e 0x1e4c00188390016)) (q (w 0x12009c021103e 0x8440f800b0472 0xa7416f82a10202 0x210c03d80e9039e) (w 0x12009c7930026 0x1e4c009800b005e 0xc0402280308017 0x2c06680050806))) (q (q (w 0x269441940138006 0xc005801b000a 0x4c54280048043 0x840078a79004b) (w 0x16ec00580cd0036 0x2774241400f8026 0x8406b86db0e36 0x33400d800501b2)) (q (w 0x8600780130016 0xc009801d0015 0x28d4641878c803b 0x3c010801d004a) (w 0x2c00d80050806 0x1f44d440058026 0xbcc008400b802a 0x2a007c0e900f6)))))))) (q (q (q (q (q (q (w 0x3540414007800e 0x1c0e6829d08d2 0x1e074807b0012 0x3dc3ab80270001) (w 0x1442b800f01d2 0x38c4f5800c8003 0x1442b80e901aa 0x2e06980608013)) (q (w 0x49c69c80411071 0x2c3ba84610002 0x215407480f70012 0x1c40f882d00ea) (w 0x1427d84dd10ae 0x27e449d40018006 0x2d43ba846114be 0x2b407281c101aa))) (q (q (w 0xc0441c80e90e92 0x1374003881f07a2 0xc002885709f6 0x4074875701d6) (w 0x20e400c80008013 0x137442b8007103e 0x424001800509f6 0x600080090f26)) (q (w 0xa7442b807708d1 0x3a403d8843039e 0x2e07480828013 0x600280010011) (w 0x140018c431079 0x21405b808e8013 0x2a006c00103ba 0x2082005c005037a)))) (q (q (q (w 0x2e4003800d0526 0x400d84dd0016 0x1ce407840078006 0x3cc01884390c0e) (w 0x6c42381dd12a2 0x1c3ff883d0002 0xb2005c003000a 0x3e003800101ce)) (q (w 0x6406780b10935 0x20c459286c50362 0x13435686290ca2 0x52c22c845d0d36) (w 0x7c3bc86cd0daa 0xd429e893f01ae 0x1ffc005875b001e 0x21444238811107a))) (q (q (w 0x1c00081dd0036 0x7a005c003000a 0xfac3a7875100ae 0x4243c5400f8006) (w 0x209423080cb1422 0x4600188330ede 0x116422e81091855 0x1db400f80190cbe)) (q (w 0x52c3b387710ee6 0x14f4188803501ae 0x1b24620800f0022 0x2c05c800d0062) (w 0x400d81dd000e 0x1b243a54001800a 0x2943ad4007903e 0x2e0028823037a))))) (q (q (q (q (w 0x6c2fe81d9182d 0x208a006c0010006 0x65c02f4007800e 0x3e0008255082a) (w 0x4600289ad0eb5 0x4e42a80f51059 0x56416802b1575 0x2c04588e50061)) (q (w 0x1442b400b903e 0x207c00a8013003b 0x215c47288548027 0x2f6c0074015800a) (w 0x5455d807b00c6 0x207c005806b0026 0x34008400b8002 0xc000801b03b2))) (q (q (w 0x1e002800b000e 0x5c02d842d0309 0x20c40158986801f 0x6c0ec800f001a) (w 0x360018001000a 0x76441185830145 0x4003800b0036 0x2c00680050006)) (q (w 0x76421980c4800f 0x1bfc00180010036 0xc00580070806 0x1a6a005c3eb000f) (w 0x19ec0368637156e 0x3600080070cf2 0xb3c16c82ef00d1 0x412a800d15ae)))) (q (q (q (w 0x2f41e18793000e 0x14f407f800d8eae 0x20244248d050062 0x400e88390622) (w 0x2152007c003000e 0x34e401a828704da 0x3c3ba80ff0eae 0x400e883904aa)) (q (w 0xe2a007c003000e 0x35c3c986790296 0xc4440488490192 0x441c853d04aa) (w 0x11640068003000e 0x212429e853508ba 0x41c41c83111012 0x4007882d07a2))) (q (q (w 0x2e001800b000e 0x1a4c59282050045 0x18d431c87ad113a 0xf404e400d95d2) (w 0x1de404080d301b6 0x334637801705b6 0x1400180010016 0x2092007c00b01de)) (q (w 0x400780390086 0x1de2008c003000e 0x2bcc08084610142 0x1b2421c82b10032) (w 0x14005800f005a 0x7d2009c001000e 0x1ec0668019065e 0x1400380010ffe)))))) (q (q (w 0x33400440158006 0x543ad40098016 0x17f40464015800a 0x7640048013002a) (w 0x4008800b0036 0x3464f40098006 0xc44035878d0212 0x20cc42386c90ea2)) (q (w 0x44004880103ee 0x2c007802d0036 0x140018001000e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h112 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R Z2169 u122 122),(R (R Z3312 u96 96) u120 120)⟩,⟨Z287,Z1322,Z2372,Z3619⟩,⟨Z512,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3837⟩,⟨(R u112 Z818 112),(R u37 Z1915 37),(R u57 Z2927 57),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R Z2220 u123 123),Z3378⟩,⟨(R u1 Z408 1),(R (R u91 Z1391 91) u123 123),(R u112 Z2413 112),Z3670⟩,⟨(R u91 Z554 91),Z1757,Z2688,Z3885⟩,⟨Z899,(R u37 Z1969 37),(R (R Z3101 u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4149,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1169 85),(R u37 Z2284 37),Z3446⟩,⟨Z463,(R u85 Z1487 85),(R u112 Z2477 112),Z3747⟩,⟨Z605,Z1811,(R u56 Z2766 56),Z3921⟩,⟨Z936,Z2011,(R u30 Z3178 30),Z4014⟩⟩,⟨⟨Z155,(R (R Z1232 u96 96) u120 120),Z2348,Z3519⟩,⟨Z491,(R u32 Z1556 32),(R (R Z2562 u52 52) u58 58),Z3791⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1890 101),Z2832,Z3942⟩,⟨(R (R Z1013 u28 28) u52 52),(R u121 Z2100 121),Z3241,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4097 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨Z300,(R Z1338 u122 122),Z2380,Z3644⟩,⟨Z519,(R u101 (R u65 Z1704 65) 101),Z2626,Z3873⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1935 101),(R u121 Z2940 121),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),Z2252,Z3401⟩,⟨Z429,(R u91 Z1423 91),Z2425,Z3710⟩,⟨(R (R Z586 u16 16) u28 28),Z1765,(R (R Z2699 u100 100) u120 120),(R Z3897 u79 79)⟩,⟨Z906,(R u37 Z1974 37),(R u57 Z3111 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4156 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1189 56),(R u101 Z2307 101),Z3488⟩,⟨Z471,(R Z1496 u94 94),(R u112 Z2482 112),Z3763⟩,⟨Z614,(R u36 Z1822 36),Z2778,Z3927⟩,⟨(R Z962 u27 27),(R u112 Z2046 112),(R (R Z3206 u94 94) u122 122),Z4020⟩⟩,⟨⟨(R u36 Z160 36),(R u121 (R u91 Z1265 91) 121),(R Z2355 u48 48),Z3525⟩,⟨Z497,(R u32 Z1563 32),Z2579,Z3820⟩,⟨Z671,(R u101 Z1895 101),(R Z2855 u120 120),Z3948⟩,⟨Z1025,Z2112,Z3252,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2197,Z3326⟩,⟨(R Z379 u16 16),(R u91 Z1370 91),Z2398,Z3654⟩,⟨(R Z533 u27 27),(R u36 Z1726 36),(R Z2641 u123 123),Z3877⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1939 101),(R u121 Z2944 121),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),Z2259,Z3428⟩,⟨(R u65 Z443 65),(R u91 Z1430 91),(R u112 Z2465 112),Z3716⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37),Z3908⟩,⟨Z924,(R u101 Z1987 101),(R u121 Z3137 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4160,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2320 101),Z3501⟩,⟨Z475,(R u32 (R u30 Z1511 30) 32),(R u112 Z2486 112),Z3778⟩,⟨Z618,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2802 u120 120),Z3933⟩,⟨(R u91 Z979 91),(R u57 Z2067 57),Z3211,Z4026⟩⟩,⟨⟨Z175,(R u121 (R u91 Z1277 91) 121),Z2361,Z3569⟩,⟨Z501,(R u91 Z1592 91),(R Z2588 u122 122),Z3827⟩,⟨(R Z721 u94 94),(R u101 (R Z1904 u69 69) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3954⟩,⟨Z1036,(R (R Z2140 u44 44) u58 58),(R Z3259 u123 123),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4117,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),Z2211,Z3333⟩,⟨Z403,(R u91 Z1378 91),Z2402,Z3663⟩,⟨Z542,Z1732,(R Z2646 u123 123),Z3881⟩,⟨Z894,Z1958,Z3097,Z3981⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4145 u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1158 85),(R u112 Z2268 112),Z3436⟩,⟨Z455,Z1440,(R u112 Z2471 112),Z3722⟩,⟨Z597,Z1791,(R u101 (R u85 Z2746 85) 101),Z3917⟩,⟨Z930,(R u101 Z1997 101),Z3155,Z4008⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R u56 (R u32 Z1202 32) 56),Z2335,Z3510⟩,⟨Z484,(R u32 (R u30 Z1515 30) 32),Z2511,Z3784⟩,⟨(R Z643 u5 5),(R u37 Z1875 37),(R u56 Z2812 56),Z3938⟩,⟨Z989,(R u57 Z2080 57),(R (R Z3234 u59 59) u64 64),(R Z4031 u60 60)⟩⟩,⟨⟨Z184,(R u30 Z1294 30),(R u112 Z2368 112),Z3615⟩,⟨Z505,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2593 u122 122),Z3831⟩,⟨(R Z748 u16 16),(R u37 Z1908 37),(R u57 Z2923 57),Z3960⟩,⟨Z1040,(R Z2164 u122 122),Z3291,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),Z2170,Z3317⟩,⟨Z288,Z1328,Z2373,Z3620⟩,⟨Z513,(R u101 (R u65 Z1692 65) 101),(R Z2617 u52 52),Z3854⟩,⟨(R u112 Z821 112),(R u101 Z1932 101),(R u57 Z2928 57),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4123,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R Z2221 u123 123),Z3388⟩,⟨(R u1 Z414 1),(R (R u91 Z1392 91) u123 123),(R u112 Z2414 112),Z3680⟩,⟨(R u91 Z558 91),Z1758,(R (R Z2694 u100 100) u120 120),Z3886⟩,⟨Z901,(R u37 Z1970 37),(R (R Z3102 u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4151 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),(R u37 Z2285 37),Z3460⟩,⟨Z465,(R u85 Z1488 85),(R u112 Z2478 112),Z3749⟩,⟨Z607,(R Z1813 u100 100),(R u56 Z2767 56),Z3922⟩,⟨Z943,(R u56 (R u36 Z2017 36) 56),(R (R Z3179 u58 58) u64 64),Z4015⟩⟩,⟨⟨(R u36 Z156 36),Z1235,(R Z2352 u48 48),Z3521⟩,⟨Z492,(R u32 Z1557 32),(R (R Z2563 u52 52) u58 58),Z3792⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1891 101),Z2849,Z3943⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2102 121),Z3245,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4098 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨(R Z323 u5 5),(R (R Z1339 u94 94) u122 122),Z2382,Z3651⟩,⟨Z521,Z1712,Z2630,Z3874⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1936 101),(R u121 Z2941 121),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4128,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1132 21),Z2253,Z3412⟩,⟨(R u65 Z434 65),(R u91 Z1424 91),(R Z2434 u79 79),Z3712⟩,⟨(R (R Z587 u16 16) u44 44),(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37),Z3900⟩,⟨Z908,Z1983,(R u57 Z3117 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4157 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2310 101),Z3491⟩,⟨Z472,(R u32 (R u30 Z1501 30) 32),(R u112 Z2483 112),Z3774⟩,⟨Z615,(R u36 Z1825 36),Z2796,Z3929⟩,⟨(R u91 Z967 91),(R u112 Z2052 112),(R (R Z3207 u94 94) u122 122),Z4021⟩⟩,⟨⟨(R u36 Z161 36),(R u121 Z1268 121),(R u112 Z2356 112),Z3543⟩,⟨Z498,Z1569,Z2580,Z3823⟩,⟨Z678,(R u101 Z1896 101),(R Z2856 u120 120),Z3950⟩,⟨Z1028,Z2117,Z3253,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u30 (R u21 Z1078 21) 30),Z2200,Z3327⟩,⟨Z400,(R u91 Z1372 91),Z2399,Z3656⟩,⟨(R Z536 u27 27),(R u36 Z1727 36),(R Z2642 u123 123),Z3878⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1940 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z3978 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4141,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R u112 Z2261 112),Z3432⟩,⟨(R u65 Z446 65),Z1434,(R u112 Z2466 112),Z3718⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u36 Z1775 36),(R u101 (R u85 Z2736 85) 101),Z3911⟩,⟨Z925,(R u101 Z1988 101),(R u121 Z3138 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1199 32),(R u101 Z2322 101),Z3505⟩,⟨Z478,(R u32 (R u30 Z1512 30) 32),(R u112 Z2487 112),Z3780⟩,⟨Z619,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2803 u120 120),Z3934⟩,⟨(R u91 Z980 91),(R u57 Z2070 57),Z3231,Z4027⟩⟩,⟨⟨Z178,(R u121 Z1280 121),Z2362,Z3570⟩,⟨Z502,(R u91 Z1597 91),(R Z2589 u122 122),Z3828⟩,⟨(R Z722 u94 94),Z1905,(R (R u56 Z2883 56) u64 64),Z3955⟩,⟨Z1037,(R (R Z2141 u44 44) u58 58),(R Z3260 u123 123),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4118,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u30 (R u21 Z1085 21) 30),Z2214,Z3335⟩,⟨Z404,(R u91 Z1381 91),(R Z2406 u48 48),Z3665⟩,⟨(R u91 Z546 91),Z1737,Z2675,Z3882⟩,⟨Z896,(R u37 Z1959 37),Z3098,Z3982⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),(R Z2273 u100 100),Z3437⟩,⟨Z459,(R Z1446 u96 96),(R u112 Z2472 112),Z3724⟩,⟨Z598,Z1808,Z2753,Z3918⟩,⟨Z932,(R u101 Z1998 101),Z3158,(R Z4011 u60 60)⟩⟩,⟨⟨Z149,Z1214,Z2336,Z3512⟩,⟨Z486,(R u32 (R u30 Z1516 30) 32),(R u121 Z2516 121),Z3786⟩,⟨Z650,(R u37 Z1879 37),(R u56 Z2813 56),Z3939⟩,⟨Z990,(R u57 Z2083 57),(R (R Z3236 u59 59) u64 64),Z4032⟩⟩,⟨⟨(R Z191 u100 100),Z1296,(R u112 Z2369 112),Z3616⟩,⟨Z506,(R u37 (R u1 Z1666 1) 37),Z2594,Z3832⟩,⟨(R Z749 u16 16),(R u37 Z1910 37),(R u57 Z2924 57),(R Z3961 u79 79)⟩,⟨(R u21 Z1044 21),(R Z2166 u122 122),(R u112 Z3293 112),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),Z2188,Z3318⟩,⟨Z291,(R (R Z1336 u94 94) u122 122),Z2374,Z3632⟩,⟨Z516,(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u59 59),Z3861⟩,⟨Z830,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R Z2222 u123 123),Z3392⟩,⟨(R u1 Z420 1),(R (R u91 Z1393 91) u123 123),(R u112 Z2416 112),Z3707⟩,⟨(R Z560 u79 79),(R Z1760 u100 100),(R (R Z2696 u100 100) u120 120),Z3895⟩,⟨Z903,(R u37 Z1971 37),Z3105,Z3995⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2299,Z3463⟩,⟨Z469,(R u85 Z1490 85),(R u112 Z2480 112),Z3752⟩,⟨Z612,(R Z1814 u100 100),(R u56 Z2768 56),Z3923⟩,⟨Z946,(R u56 (R u36 Z2023 36) 56),Z3192,Z4016⟩⟩,⟨⟨Z158,(R u57 Z1242 57),(R Z2353 u48 48),Z3522⟩,⟨Z495,(R u32 Z1561 32),(R (R Z2565 u52 52) u58 58),Z3816⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1892 101),Z2850,Z3944⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2106 121),Z3246,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨Z333,(R (R Z1340 u94 94) u122 122),Z2394,Z3652⟩,⟨Z525,(R u36 Z1723 36),Z2636,Z3875⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),(R u121 Z2942 121),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4130 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R u112 Z2255 112),Z3417⟩,⟨(R u65 Z437 65),(R u91 Z1428 91),(R u112 Z2462 112),Z3713⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u36 Z1771 36),(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨Z920,(R u101 Z1985 101),(R u57 Z3118 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1193 32),(R u101 Z2313 101),Z3495⟩,⟨Z473,(R u32 (R u30 Z1503 30) 32),(R u112 Z2484 112),Z3775⟩,⟨Z616,(R u36 Z1831 36),Z2797,Z3930⟩,⟨(R u91 Z970 91),(R (R Z2060 u100 100) u120 120),(R (R Z3209 u94 94) u122 122),Z4023⟩⟩,⟨⟨Z172,(R u121 Z1271 121),(R u112 Z2358 112),Z3564⟩,⟨Z499,Z1573,Z2583,Z3824⟩,⟨(R u30 Z688 30),(R u101 Z1898 101),(R u56 Z2862 56),Z3951⟩,⟨Z1030,Z2135,Z3257,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),Z2201,Z3328⟩,⟨Z401,(R u91 Z1373 91),Z2400,Z3658⟩,⟨(R Z538 u27 27),(R u36 Z1728 36),(R Z2644 u123 123),Z3879⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1941 101),Z3095,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1154,(R u112 Z2262 112),Z3433⟩,⟨(R u65 Z447 65),Z1435,(R u112 Z2467 112),Z3719⟩,⟨Z592,Z1782,(R u101 (R u85 Z2742 85) 101),(R Z3915 u60 60)⟩,⟨Z927,(R u101 Z1995 101),(R u121 Z3143 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4165 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2325,Z3508⟩,⟨Z479,(R u32 (R u30 Z1513 30) 32),Z2488,Z3782⟩,⟨Z621,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2806,Z3935⟩,⟨(R u91 Z982 91),(R u57 Z2074 57),(R (R Z3232 u59 59) u64 64),Z4028⟩⟩,⟨⟨Z179,Z1288,(R u112 Z2366 112),Z3610⟩,⟨Z503,(R (R Z1603 u79 79) u96 96),(R Z2591 u122 122),Z3829⟩,⟨(R Z723 u94 94),(R u37 Z1906 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3958 u60 60)⟩,⟨Z1038,(R (R Z2143 u44 44) u58 58),(R Z3262 u123 123),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4119,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R Z2217 u123 123),Z3339⟩,⟨Z405,(R (R u91 Z1389 91) u123 123),(R u112 Z2409 112),Z3666⟩,⟨Z547,Z1755,Z2677,Z3883⟩,⟨Z897,(R u37 Z1960 37),(R (R Z3099 u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),Z2276,Z3439⟩,⟨Z460,Z1447,(R u112 Z2474 112),Z3735⟩,⟨Z600,Z1809,(R u56 Z2764 56),(R Z3919 u79 79)⟩,⟨Z933,(R u101 Z1999 101),Z3166,(R Z4012 u60 60)⟩⟩,⟨⟨(R u36 Z150 36),Z1220,Z2346,Z3514⟩,⟨Z488,(R u30 Z1519 30),Z2537,Z3787⟩,⟨Z651,(R u37 (R Z1888 u5 5) 37),(R u56 Z2814 56),(R Z3940 u79 79)⟩,⟨Z992,(R u121 Z2093 121),(R Z3237 u59 59),Z4033⟩⟩,⟨⟨(R Z272 u5 5),(R u30 Z1305 30),(R u112 Z2370 112),Z3617⟩,⟨Z507,(R u37 (R u1 Z1672 1) 37),Z2613,Z3833⟩,⟨Z814,(R u37 Z1911 37),(R u57 Z2925 57),(R Z3962 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2167 u122 122),(R u112 Z3296 112),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨(R Z298 u69 69),(R (R Z1337 u94 94) u122 122),Z2375,Z3641⟩,⟨Z517,(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u52 52) u59 59),Z3868⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),(R u121 Z2939 121),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u112 Z2250 112),Z3397⟩,⟨(R u1 Z421 1),(R u91 Z1422 91),Z2420,Z3708⟩,⟨Z565,(R Z1761 u100 100),(R (R Z2698 u100 100) u120 120),Z3896⟩,⟨Z904,(R u37 Z1972 37),(R u57 Z3106 57),Z3996⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1187 32),(R u101 Z2304 101),Z3467⟩,⟨Z470,(R u85 Z1493 85),(R u112 Z2481 112),Z3756⟩,⟨Z613,(R u36 Z1819 36),Z2770,Z3926⟩,⟨(R Z957 u27 27),(R u56 (R u36 Z2030 36) 56),(R Z3205 u122 122),Z4017⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1245 57),Z2354,Z3524⟩,⟨Z496,(R u32 Z1562 32),(R (R Z2567 u52 52) u58 58),Z3817⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1894 101),Z2851,Z3947⟩,⟨Z1019,(R u121 Z2109 121),Z3251,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2196 u59 59),Z3325⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1369 91),Z2395,Z3653⟩,⟨Z530,(R u36 Z1724 36),Z2639,Z3876⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),(R u121 Z2943 121),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),(R u112 Z2256 112),Z3424⟩,⟨(R u65 Z441 65),(R u91 Z1429 91),(R u112 Z2464 112),Z3715⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1773 36),(R u37 (R u21 Z2719 21) 37),Z3907⟩,⟨Z923,(R u101 Z1986 101),(R u121 Z3132 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1195 56),(R u101 Z2317 101),Z3500⟩,⟨Z474,(R u32 (R u30 Z1504 30) 32),(R u112 Z2485 112),Z3776⟩,⟨Z617,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2798,Z3932⟩,⟨(R u91 Z971 91),Z2064,(R (R Z3210 u94 94) u122 122),Z4024⟩⟩,⟨⟨Z173,(R u121 (R u91 Z1274 91) 121),(R u112 Z2359 112),Z3568⟩,⟨Z500,(R Z1579 u27 27),Z2586,Z3826⟩,⟨(R Z720 u94 94),(R u101 Z1901 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3953⟩,⟨Z1032,(R (R Z2138 u44 44) u58 58),(R Z3258 u123 123),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4116,Z35,Z35⟩,(R u30 (R u21 Z1081 21) 30),Z2205,Z3331⟩,⟨Z402,(R u91 Z1375 91),Z2401,Z3660⟩,⟨(R u91 Z541 91),Z1729,(R Z2645 u123 123),Z3880⟩,⟨Z883,Z1957,Z3096,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z88,Z4143,Z88,Z88⟩,(R u85 Z1157 85),Z2265,Z3434⟩,⟨(R u65 Z450 65),Z1436,(R u112 Z2468 112),Z3721⟩,⟨Z595,Z1785,(R u101 (R u85 Z2745 85) 101),Z3916⟩,⟨Z929,(R u101 Z1996 101),(R u121 Z3144 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4166 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1201 56),Z2329,Z3509⟩,⟨Z480,(R u32 (R u30 Z1514 30) 32),(R u57 Z2490 57),Z3783⟩,⟨Z622,(R u37 Z1873 37),(R u56 Z2811 56),(R Z3937 u60 60)⟩,⟨Z985,(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64),Z4029⟩⟩,⟨⟨Z181,(R u30 Z1293 30),(R u112 Z2367 112),Z3614⟩,⟨Z504,(R u32 (R u30 Z1608 30) 32),(R Z2592 u122 122),Z3830⟩,⟨(R Z747 u16 16),(R u37 Z1907 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3959⟩,⟨Z1039,Z2152,(R Z3263 u123 123),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4121 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R Z2219 u123 123),Z3341⟩,⟨Z406,(R (R u91 Z1390 91) u123 123),(R u112 Z2411 112),Z3668⟩,⟨(R u91 Z548 91),Z1756,Z2682,Z3884⟩,⟨Z898,(R u37 Z1961 37),(R (R Z3100 u122 122) u123 123),Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4148,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u37 Z2278 37),Z3445⟩,⟨Z462,(R u30 (R u21 Z1455 21) 30),(R u112 Z2475 112),Z3746⟩,⟨Z603,Z1810,(R u56 Z2765 56),Z3920⟩,⟨Z934,(R u101 Z2000 101),(R u30 Z3167 30),Z4013⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1230 u96 96) u120 120),Z2347,Z3515⟩,⟨Z489,Z1553,Z2541,Z3789⟩,⟨Z654,(R u101 Z1889 101),(R u56 Z2815 56),Z3941⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2096 121),Z3239,Z4036⟩⟩,⟨⟨Z284,(R (R Z1312 u28 28) u58 58),(R u112 Z2371 112),Z3618⟩,⟨Z509,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3835⟩,⟨(R u112 Z816 112),(R u37 Z1913 37),(R u57 Z2926 57),(R Z3963 u79 79)⟩,⟨(R u85 Z1060 85),(R Z2168 u122 122),(R u112 Z3302 112),Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
