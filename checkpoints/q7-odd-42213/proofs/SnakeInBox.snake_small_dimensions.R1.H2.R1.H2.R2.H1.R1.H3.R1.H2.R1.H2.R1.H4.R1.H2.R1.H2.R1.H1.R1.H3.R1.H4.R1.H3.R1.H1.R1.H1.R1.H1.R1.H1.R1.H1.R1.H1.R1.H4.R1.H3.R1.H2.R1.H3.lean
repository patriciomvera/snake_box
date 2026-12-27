import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2751906 : Store4 := (node (node (node (node (node (lf 57349) (lf 139100906021021) (lf 13429788191944442740780) (lf 3375485)) (node (lf 12013756563) (lf 13758931085) (lf 68727732019261) (lf 126458065109076)) (node (lf 55528088969221) (lf 9076798001593970114710) (lf 3260709) (lf 55528088969221)) (node (lf 16040468655) (lf 15101321423) (lf 3490135) (lf 16040468655))) (node (node (lf 11074183301) (lf 55531042021381) (lf 202317522370640) (lf 85772107743256)) (node (lf 46731190509573) (lf 16040714383) (lf 17249001711) (lf 138553901154406)) (node (lf 2751782919) (lf 6376104027) (lf 3260715) (lf 2751782919)) (node (lf 434227) (lf 1859683) (lf 3490145) (lf 434227))) (node (node (lf 1140924421) (lf 12027736550504854511622) (lf 2056419) (lf 123155772080156)) (node (lf 117110136348821) (lf 1728595) (lf 3227907) (lf 117110136348821)) (node (lf 101716168335525) (lf 68725987057749) (lf 3408193) (lf 101716168335525)) (node (lf 103915996881045) (lf 1044961022799544484) (lf 3506535) (lf 103915996881045))) (node (node (lf 112710479126669) (lf 745551) (lf 3080313) (lf 117659019165736)) (node (lf 1286173) (lf 1531274456545771588) (lf 3490067) (lf 1286173)) (node (lf 3288703013) (lf 123709890928797) (lf 3539273) (lf 3288703013)) (node (lf 16845873339) (lf 9076843046387410583718) (lf 3539313) (lf 16845873339)))) (node (node (node (lf 1204357) (lf 139100905906333) (lf 130307430383788) (lf 3473789)) (node (lf 29138736029715) (lf 5436465223) (lf 1711436586065690684) (lf 125358687682646)) (node (lf 10773348923201055662084) (lf 16711950551) (lf 3227943) (lf 10773348923201055662084)) (node (lf 1450033) (lf 1843297) (lf 3277149) (lf 1450033))) (node (node (lf 2617319431) (lf 116561924366468) (lf 202317522141232) (lf 116558433779736)) (node (lf 83418980732527781374738436) (lf 6510223437) (lf 140754267521246) (lf 83418980732527781374738436)) (node (lf 1324114368224616454) (lf 8255168603) (lf 3391797) (lf 1324114368224616454)) (node (lf 12148170899) (lf 15436906723) (lf 3309923) (lf 12148170899))) (node (node (lf 1677860873) (lf 126457663250566) (lf 1728691) (lf 138548935098396)) (node (lf 18790686740) (lf 6107619411) (lf 3318163) (lf 18790686740)) (node (lf 6789194545579406164104) (lf 68725987057693) (lf 3522881) (lf 6789194545579406164104)) (node (lf 846776247694688404) (lf 56631493189671) (lf 3342701) (lf 846776247694688404))) (node (node (lf 113809185431687) (lf 1794255) (lf 16712016057) (lf 136350717116456)) (node (lf 103914386137229) (lf 14295916741) (lf 3326229) (lf 103914386137229)) (node (lf 7315234853) (lf 139103053717709) (lf 3260747) (lf 7315234853)) (node (lf 4094074925) (lf 128108608659625) (lf 3252619) (lf 4094074925)))) (node (node (node (lf 2483101701) (lf 21475328048) (lf 201218077802574) (lf 1179664)) (node (lf 46732801122323) (lf 7449731143) (lf 141304224653533) (lf 125359358771296)) (node (lf 99517145063557) (lf 15101239449) (lf 3408169) (lf 99517145063557)) (node (lf 401453) (lf 193520556818524) (lf 3277151) (lf 401453))) (node (node (lf 11208302727) (lf 6912860231) (lf 1007667) (lf 126454038577176)) (node (lf 99516339626131) (lf 53331750395921) (lf 17249050849) (lf 99516339626131)) (node (lf 127005338427527) (lf 9224371956933029675162) (lf 3522869) (lf 127005338427527)) (node (lf 29140480991253) (lf 59930162274341) (lf 3424613) (lf 29140480991253))) (node (node (lf 92918464454791) (lf 5436383241) (lf 16712130775) (lf 1753174)) (node (lf 10805780629) (lf 14295916691) (lf 3449251) (lf 10805780629)) (node (lf 8560118009301034123400) (lf 105180088500219139439820828) (lf 3293509) (lf 8560118009301034123400)) (node (lf 101716973658265) (lf 1612345298024710182) (lf 3285391) (lf 101716973658265))) (node (node (lf 7674638247921714299016) (lf 7315529805) (lf 207816020156506) (lf 123157382692916)) (node (lf 88521223381137) (lf 1761367) (lf 3473689) (lf 88521223381137)) (node (lf 15906250925) (lf 9298167940976811278492) (lf 3391829) (lf 15906250925)) (node (lf 8389107757) (lf 1941613) (lf 3449251) (lf 8389107757)))) (node (node (node (lf 4630814725) (lf 5167947781) (lf 131407076245678) (lf 117657408552976)) (node (lf 29138736029701) (lf 14966972615) (lf 1153060609606779068) (lf 126459138850916)) (node (lf 125906229436549) (lf 136353804877976) (lf 3522857) (lf 125906229436549)) (node (lf 97318390276241) (lf 15101321437) (lf 3375457) (lf 97318390276241))) (node (node (lf 1122313) (lf 6912794631) (lf 1666398938913718322) (lf 92369446043676)) (node (lf 117108525703317) (lf 6510223377) (lf 3162371) (lf 117108525703317)) (node (lf 1333091880732508196) (lf 53332555816989) (lf 3506487) (lf 1333091880732508196)) (node (lf 1387137825643986964) (lf 1603340847750348836) (lf 3359079) (lf 1387137825643986964))) (node (node (lf 92919001391241) (lf 180325276237832) (lf 2039929) (lf 2031736)) (node (lf 102814874558611) (lf 981902380739747986) (lf 3383707) (lf 102814874558611)) (node (lf 1532077) (lf 123709890977949) (lf 3408201) (lf 1532077)) (node (lf 101716906541208) (lf 131407143297191) (lf 3441009) (lf 101716906541208))) (node (node (lf 3422724115) (lf 14027432133) (lf 2056411) (lf 138550545711156)) (node (lf 29140078370853) (lf 188022797295686) (lf 3326235) (lf 29140078370853)) (node (lf 15906349229) (lf 1576312652513886286) (lf 3539285) (lf 15906349229)) (node (lf 68723570810909) (lf 8389501005) (lf 3187075) (lf 68723570810909))))) (node (node (node (node (lf 155655) (lf 103915996946589) (lf 139104127590605) (lf 3391869)) (node (lf 14161240211) (lf 15906611405) (lf 68727731888189) (lf 136353669906516)) (node (lf 55528894341157) (lf 15101255893) (lf 3309861) (lf 55528894341157)) (node (lf 11745419407) (lf 14967070935) (lf 3539287) (lf 11745419407))) (node (node (lf 13221666949) (lf 11953940565911115702276) (lf 202317522370608) (lf 1245208)) (node (lf 46732801187861) (lf 6510223439) (lf 1153058960071049438) (lf 138555109113976)) (node (lf 6912548903) (lf 6241869907) (lf 3309867) (lf 6912548903)) (node (lf 3557187603) (lf 6913040483) (lf 3514795) (lf 3557187603))) (node (node (lf 22541666164741) (lf 127008023109831) (lf 2056403) (lf 125354795368476)) (node (lf 117110136283269) (lf 5839167571) (lf 3252619) (lf 117110136283269)) (node (lf 128104447402149) (lf 53332555767837) (lf 3440961) (lf 128104447402149)) (node (lf 846777897163571364) (lf 1062975421309026468) (lf 3539303) (lf 846777897163571364))) (node (node (lf 112710479093893) (lf 181425459019852) (lf 3080313) (lf 123156577386536)) (node (lf 51131384569883) (lf 1531274456545771540) (lf 3178773) (lf 51131384569883)) (node (lf 4094042157) (lf 139103322218701) (lf 3162443) (lf 4094042157)) (node (lf 12550824091) (lf 9076870068535266164902) (lf 3359091) (lf 12550824091)))) (node (node (node (lf 1204359) (lf 1135011022429913260) (lf 138554371571884) (lf 3506557)) (node (lf 46730922074131) (lf 6376005711) (lf 1711436586065559612) (lf 126458199326806)) (node (lf 10773348927599370608644) (lf 15101255833) (lf 3260711) (lf 10773348927599370608644)) (node (lf 3288703017) (lf 53332690051153) (lf 3342685) (lf 3288703017))) (node (node (lf 4764803079) (lf 125358017388676) (lf 202317387923504) (lf 117657945423896)) (node (lf 83418980840616371454885892) (lf 663629) (lf 140753999085790) (lf 83418980840616371454885892)) (node (lf 96218610196615) (lf 6376087579) (lf 3424565) (lf 96218610196615)) (node (lf 12550824083) (lf 1876069) (lf 3342691) (lf 12550824083))) (node (node (lf 2751602697) (lf 5436399685) (lf 1126035161941164210) (lf 1376296)) (node (lf 153933305774088) (lf 5839151123) (lf 3326211) (lf 153933305774088)) (node (lf 8560118009301034123428) (lf 68725718556749) (lf 3547567) (lf 8560118009301034123428)) (node (lf 846777897163456660) (lf 61029808136231) (lf 3211631) (lf 846777897163456660))) (node (node (lf 97316510998665) (lf 14631420108) (lf 1153058410315186360) (lf 138549740404776)) (node (lf 8117288054694580748428) (lf 14832804037) (lf 3375385) (lf 8117288054694580748428)) (node (lf 7315365933) (lf 139103053717661) (lf 3293515) (lf 7315365933)) (node (lf 4094074909) (lf 136904835915945) (lf 3375481) (lf 4094074909)))) (node (node (node (lf 4630585349) (lf 1613893) (lf 16040911055) (lf 92368640737296)) (node (lf 15944596496389) (lf 7449862223) (lf 141304224653501) (lf 126458870415456)) (node (lf 125906229469349) (lf 16711852185) (lf 3424553) (lf 125906229469349)) (node (lf 401449) (lf 1585320401457348688) (lf 3293535) (lf 401449))) (node (node (lf 13355786375) (lf 5302181895) (lf 811091) (lf 136349643374616)) (node (lf 117110136283283) (lf 794705) (lf 17249018081) (lf 117110136283283)) (node (lf 95668787273862) (lf 1810525) (lf 3359031) (lf 95668787273862)) (node (lf 33538661720085) (lf 1603340847750594628) (lf 3457381) (lf 33538661720085))) (node (node (lf 92919001325703) (lf 180325276237892) (lf 2023655) (lf 1835104)) (node (lf 10268876937) (lf 14698602707) (lf 3482023) (lf 10268876937)) (node (lf 8560118009301034107016) (lf 105181121531399715726917660) (lf 3211591) (lf 8560118009301034107016)) (node (lf 136901614280873) (lf 1612349146650951718) (lf 3309935) (lf 136901614280873))) (node (node (lf 7674638256168252850316) (lf 6241755205) (lf 2072827) (lf 125356405981236)) (node (lf 123705863938201) (lf 1540282755446358086) (lf 3490073) (lf 123705863938201)) (node (lf 12684992677) (lf 1826911) (lf 3424597) (lf 12684992677)) (node (lf 8389107741) (lf 8389501029) (lf 3473785) (lf 8389107741)))) (node (node (node (lf 13221568645) (lf 6778691653) (lf 7449976913) (lf 123154966773776)) (node (lf 46730922074117) (lf 16040714439) (lf 1139548160517701820) (lf 136354743648356)) (node (lf 810742502202318980) (lf 136354475983000) (lf 3162411) (lf 810742502202318980)) (node (lf 97318457409704) (lf 17248821471) (lf 3408225) (lf 97318457409704))) (node (node (lf 22541666164743) (lf 56630687948871) (lf 2056439) (lf 98966515908636)) (node (lf 99516071190661) (lf 123709085573265) (lf 3187075) (lf 99516071190661)) (node (lf 1333088032240467976) (lf 68725718605909) (lf 3522871) (lf 1333088032240467976)) (node (lf 1387141674136010772) (lf 130307497435301) (lf 3408231) (lf 1387141674136010772))) (node (node (lf 756688309476966532) (lf 180325276221448) (lf 3080313) (lf 2064508)) (node (lf 120407060603027) (lf 1744981) (lf 3211529) (lf 120407060603027)) (node (lf 1532079) (lf 139103053766869) (lf 3424585) (lf 1532079)) (node (lf 136351858360472) (lf 9076870068535266394310) (lf 3457393) (lf 136351858360472))) (node (node (lf 10109185075051814354963) (lf 15906513101) (lf 2056379) (lf 117661971955796)) (node (lf 55528357437477) (lf 14430134471) (lf 3178789) (lf 55528357437477)) (node (lf 15906218125) (lf 1576312102422495310) (lf 3359063) (lf 15906218125)) (node (lf 68723570745373) (lf 8389500973) (lf 3219847) (lf 68723570745373))))) (node (node (node (node (lf 141838207991812) (lf 139100905971885) (lf 139104127590573) (lf 3416479)) (node (lf 1220629) (lf 15906480269) (lf 68726792364093) (lf 138552693194836)) (node (lf 55528894275589) (lf 16711868629) (lf 3326245) (lf 55528894275589)) (node (lf 16040452263) (lf 14967038159) (lf 3178845) (lf 16040452263))) (node (node (lf 13221798021) (lf 125908377247941) (lf 1657385143260282928) (lf 92369177608216)) (node (lf 46732801122309) (lf 663631) (lf 140754267586798) (lf 46732801122309)) (node (lf 56627600613383) (lf 8255152219) (lf 3326251) (lf 56627600613383)) (node (lf 417811) (lf 194620404039779) (lf 3539297) (lf 417811))) (node (node (lf 1677795333) (lf 127008023044231) (lf 2056371) (lf 126454307012636)) (node (lf 83573018345606) (lf 6107603027) (lf 3260675) (lf 83573018345606)) (node (lf 101716705222823) (lf 68725987057741) (lf 3473729) (lf 101716705222823)) (node (lf 846777897163571348) (lf 1062977070777794724) (lf 3244397) (lf 846777897163571348))) (node (node (lf 918828892453707908) (lf 1695949) (lf 17249018089) (lf 125355600674856)) (node (lf 51131384569877) (lf 1531270608053633044) (lf 3195157) (lf 51131384569877)) (node (lf 7315267629) (lf 123709890863261) (lf 3195211) (lf 7315267629)) (node (lf 1126003273486450842) (lf 9076870067985174806694) (lf 3391859) (lf 1126003273486450842)))) (node (node (node (lf 9798992004) (lf 1135011022429847708) (lf 1957999) (lf 3539325)) (node (lf 29139004465171) (lf 7449747535) (lf 1711436585126035516) (lf 136353804124246)) (node (lf 99517413531813) (lf 16711868569) (lf 3309863) (lf 99517413531813)) (node (lf 3288703017) (lf 1585320401457348688) (lf 3211615) (lf 3288703017))) (node (node (lf 4765048839) (lf 1630279) (lf 1007715) (lf 123155503644696)) (node (lf 86321931657363) (lf 5436448785) (lf 137455464202462) (lf 86321931657363)) (node (lf 127005338443943) (lf 14967087323) (lf 3473717) (lf 127005338443943)) (node (lf 102266662445202) (lf 59930162520133) (lf 3375461) (lf 102266662445202))) (node (node (lf 2751668233) (lf 4765294601) (lf 2040055) (lf 1474612)) (node (lf 18790686728) (lf 14430150867) (lf 3350935) (lf 18790686728)) (node (lf 8560081976655523119240) (lf 51132995575837) (lf 3178821) (lf 8560081976655523119240)) (node (lf 417831) (lf 1612349146651181126) (lf 3244399) (lf 417831))) (node (node (lf 6493974569610265067656) (lf 5436448837) (lf 2056315) (lf 116560312827956)) (node (lf 8117414155484147122316) (lf 14295802005) (lf 3408153) (lf 8117414155484147122316)) (node (lf 11879686309) (lf 139103053652125) (lf 3342667) (lf 11879686309)) (node (lf 8389107765) (lf 136904835899561) (lf 3408249) (lf 8389107765)))) (node (node (node (lf 2483200005) (lf 5704884293) (lf 16040911023) (lf 98965710602256)) (node (lf 29139004497941) (lf 14027448519) (lf 1153060609606910172) (lf 136354475212896)) (node (lf 125905424130181) (lf 16711950489) (lf 3457321) (lf 125905424130181)) (node (lf 401425) (lf 193520556818512) (lf 3318163) (lf 401425))) (node (node (lf 11208351879) (lf 6912925767) (lf 811059) (lf 138548666662936)) (node (lf 86321931657349) (lf 6510223377) (lf 141304224751841) (lf 86321931657349)) (node (lf 126455515504774) (lf 53332555817045) (lf 3408183) (lf 126455515504774)) (node (lf 1387141674136125476) (lf 1603340847750594596) (lf 3506533) (lf 1387141674136125476))) (node (node (lf 84122371432581) (lf 1477224662940811272) (lf 2023639) (lf 1867876)) (node (lf 6789122479188201341064) (lf 14430134419) (lf 3514795) (lf 6789122479188201341064)) (node (lf 2441260) (lf 105181121517887267174711324) (lf 3342663) (lf 2441260)) (node (lf 136901614280857) (lf 128108608413863) (lf 3375473) (lf 136901614280857))) (node (node (lf 7674638256168252850312) (lf 7315497029) (lf 16980599003) (lf 126455917625396)) (node (lf 123705863938193) (lf 188022797295698) (lf 3522841) (lf 123705863938193)) (node (lf 11611185293) (lf 53332690034775) (lf 3473749) (lf 11611185293)) (node (lf 33538661785629) (lf 7315693645) (lf 3506553) (lf 33538661785629)))) (node (node (node (lf 11074117765) (lf 5704818693) (lf 7449976881) (lf 126453501706256)) (node (lf 46732801155093) (lf 13893165199) (lf 1153060608667254972) (lf 138553766936676)) (node (lf 1026915284316102788) (lf 136354475966616) (lf 3195179) (lf 1026915284316102788)) (node (lf 97318457409680) (lf 17248821457) (lf 3440993) (lf 97318457409680))) (node (node (lf 1677795335) (lf 56630151012359) (lf 2023651) (lf 116558702215196)) (node (lf 117110136316053) (lf 123709085556881) (lf 3195139) (lf 117110136316053)) (node (lf 1333091880732508168) (lf 51133398294557) (lf 3350935) (lf 1333091880732508168)) (node (lf 101716973740197) (lf 1062977070778040516) (lf 3424615) (lf 101716973740197))) (node (node (lf 86321394720901) (lf 647245) (lf 3080313) (lf 98967321215016)) (node (lf 120409073885339) (lf 46734814781461) (lf 3293449) (lf 120409073885339)) (node (lf 12483674284) (lf 139103053766813) (lf 3457353) (lf 12483674284)) (node (lf 12685107379) (lf 9076870068535266394278) (lf 3482023) (lf 12685107379))) (node (node (lf 10403111059) (lf 14832738501) (lf 16846119099) (lf 123159530176596)) (node (lf 29139809902597) (lf 14967038151) (lf 3195173) (lf 29139809902597)) (node (lf 11879702695) (lf 15101321435) (lf 3408215) (lf 11879702695)) (node (lf 103916399665309) (lf 68726792429645) (lf 3309947) (lf 103916399665309))))) (node (node (node (node (lf 1106053) (lf 139100905971869) (lf 130307497500845) (lf 3441021)) (node (lf 15944596496403) (lf 1695823) (lf 1711436586065690716) (lf 123159664394326)) (node (lf 10773132750418941878276) (lf 14430150809) (lf 3211559) (lf 10773132750418941878276)) (node (lf 16040452239) (lf 1008928926708973774) (lf 3244381) (lf 16040452239))) (node (node (lf 1105927) (lf 125908377182341) (lf 1657385143260282928) (lf 98966247473176)) (node (lf 83417800140907063963435012) (lf 6510223439) (lf 140754267586782) (lf 83417800140907063963435012)) (node (lf 6912532487) (lf 6376087635) (lf 3375413) (lf 6912532487)) (node (lf 12550840499) (lf 15504023779) (lf 3228003) (lf 12550840499))) (node (node (lf 2751537157) (lf 117661570228358) (lf 1859763) (lf 136349911810076)) (node (lf 1253401) (lf 5704933395) (lf 3293443) (lf 1253401)) (node (lf 128104447385737) (lf 53332555702301) (lf 3506497) (lf 128104447385737)) (node (lf 828761849185206420) (lf 1892455) (lf 3309933) (lf 828761849185206420))) (node (node (lf 96216999387271) (lf 1794253) (lf 17249018041) (lf 126455112319016)) (node (lf 86322065875085) (lf 1531274456545656852) (lf 3277077) (lf 86322065875085)) (node (lf 4094009381) (lf 139103322218653) (lf 3244363) (lf 4094009381)) (node (lf 1548349) (lf 136904835916005) (lf 3424627) (lf 1548349)))) (node (node (node (lf 1409359877) (lf 499761) (lf 7449927759) (lf 3383707)) (node (lf 46731190509587) (lf 6375989319) (lf 139105067180253) (lf 138552827412566)) (node (lf 125905692598437) (lf 16711950549) (lf 3375401) (lf 125905692598437)) (node (lf 3288702993) (lf 1585320401457348688) (lf 3244383) (lf 3288702993))) (node (node (lf 9597689991) (lf 5839118407) (lf 1007699) (lf 125354526933016)) (node (lf 99516071190675) (lf 6510223437) (lf 17249050873) (lf 99516071190675)) (node (lf 127004935774343) (lf 14832853203) (lf 3506485) (lf 127004935774343)) (node (lf 1482805) (lf 55531981545509) (lf 3391845) (lf 1482805))) (node (node (lf 79790579942186610048679940) (lf 5436399625) (lf 16712130791) (lf 1736788)) (node (lf 153933305774088) (lf 14698586323) (lf 3416479) (lf 153933305774088)) (node (lf 8560118005452542083208) (lf 68725718556701) (lf 3227973) (lf 8560118005452542083208)) (node (lf 20804157478) (lf 1612349146651181094) (lf 3260783) (lf 20804157478))) (node (node (lf 7674566190327676371080) (lf 6241787981) (lf 8389615707) (lf 117659824472116)) (node (lf 8117414157133615890572) (lf 990909030104334484) (lf 3424537) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 9298167940976811344076) (lf 3375445) (lf 12685025453)) (node (lf 4094009373) (lf 128108541542568) (lf 3424633) (lf 4094009373)))) (node (node (node (lf 4630683653) (lf 6778626117) (lf 131407143362735) (lf 116557896908816)) (node (lf 46731190542357) (lf 16040730831) (lf 1153060609606910140) (lf 138553498501216)) (node (lf 125906229502117) (lf 123159665344664) (lf 3506473) (lf 125906229502117)) (node (lf 97318524493969) (lf 193520556802128) (lf 3342687) (lf 97318524493969))) (node (node (lf 13356032135) (lf 5839052807) (lf 679987) (lf 1277980)) (node (lf 99516339658901) (lf 663569) (lf 141304157634784) (lf 99516339658901)) (node (lf 1384489) (lf 68725987057755) (lf 3473719) (lf 1384489)) (node (lf 1387141674136125460) (lf 1603336999258325028) (lf 3539301) (lf 1387141674136125460))) (node (node (lf 92919001325701) (lf 180324605132808) (lf 16577781975) (lf 1884262)) (node (lf 155037179543579) (lf 14698569875) (lf 3547567) (lf 155037179543579)) (node (lf 1433773) (lf 139103322218715) (lf 3375433) (lf 1433773)) (node (lf 136901614182553) (lf 127008828350631) (lf 3408241) (lf 136901614182553))) (node (node (lf 7674638256168252833928) (lf 7315628109) (lf 16980598971) (lf 136351522422836)) (node (lf 1351717) (lf 188022327492678) (lf 3293467) (lf 1351717)) (node (lf 15906218149) (lf 53332690001999) (lf 3490133) (lf 15906218149)) (node (lf 68723570810925) (lf 7315693613) (lf 3539321) (lf 68723570810925)))) (node (node (node (lf 13221601413) (lf 55531042086981) (lf 7315529777) (lf 138548129792016)) (node (lf 29139004465157) (lf 16040845519) (lf 17249034479) (lf 136354877866086)) (node (lf 1368103) (lf 1794139) (lf 3244331) (lf 1368103)) (node (lf 1466419) (lf 9445746397716005126304) (lf 3473761) (lf 1466419))) (node (node (lf 2751537159) (lf 56630687883271) (lf 2023603) (lf 117658213859356)) (node (lf 99516339626117) (lf 123159329751244) (lf 3219847) (lf 99516339626117)) (node (lf 1333091880732491784) (lf 53332555767885) (lf 3375425) (lf 1333091880732491784)) (node (lf 103916265447589) (lf 1062977070778040484) (lf 3457383) (lf 103916265447589))) (node (node (lf 95118293082253) (lf 745549) (lf 3080313) (lf 116559507521576)) (node (lf 119859250946194) (lf 51132995510293) (lf 3358995) (lf 119859250946194)) (node (lf 1417261) (lf 139103322218709) (lf 3490121) (lf 1417261)) (node (lf 12685107355) (lf 8781695141208057757862) (lf 3506545) (lf 12685107355))) (node (node (lf 14161207443) (lf 15906480325) (lf 2072701) (lf 125358553464916)) (node (lf 55528894308389) (lf 16577650887) (lf 3227941) (lf 55528894308389)) (node (lf 11879702671) (lf 15101321431) (lf 3473751) (lf 11879702671)) (node (lf 139100906021045) (lf 68726792429613) (lf 3342715) (lf 139100906021045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbca352c23505e5 0x98a353c23b06ee 0xe5c1c882af06ea 0x13bc2f8859c8d53) (w 0x2fc08881ca8d57 0x1abe16182f48d5b 0x1ac6243842f05c1 0x134426986070aea)) (q (w 0x86c1dc85b10b66 0x18142d746b387e6 0xbe235bc5d70d6b 0x33427584d90af6) (w 0x68404e81b68d73 0x1af6307857a8d77 0x183c29946bf8aae 0x1b0e30286028d83))) (q (q (w 0x1b1e24386c58b36 0x1b2601d80430009 0x3ac07781df01bd 0x1b2e35e84ea81bf) (w 0x1252366c43705e9 0xb0c17146cf88e6 0x2bc05d800c8da3 0x1b5616182f68da7)) (q (w 0x108424386c30bad 0x1b6604a81b68daf 0x1b3a285c5d10a15 0xe8c1e646cf895e) (w 0x15ec307856e8db7 0x1b7e30285408dbb 0x1262370c5fb0ac9 0x183c2cc46e388e6)))) (q (q (q (w 0x13642f184388dcb 0x7440ea86688bc7 0x1ba62fd851c8dcf 0x1bae2df85dd0afd) (w 0x15c2376c433076d 0x1bc62cd86ef8c0a 0xe3c372c6e50af5 0x1bd62d185a08de7)) (q (w 0x1be61ca86f78a8e 0xe4a37dc6df0a51 0x166c1c946fd8dea 0x1bfe2f885728727) (w 0x1b9c32e81d70ced 0x1c0623984968dcf 0x572381c4b10dc5 0x6840dc4705821a))) (q (q (w 0xccc1f8849a8e0f 0x16e430785d48e13 0x1c3635b842a8e17 0x168422f84d50be9) (w 0x148c2ca856a8e1f 0x712388c15504c6 0x2cc00647138352 0x55426685248167)) (q (w 0x14a430285ec8a4b 0x1c1c38bc45f0e2b 0x1c6e2cd83968e33 0x126238ec435076d) (w 0x1814294471f840e 0x1c8e2d1852e8e43 0xb940dc87258aee 0x16cc2ee85748e4f))))) (q (q (q (q (w 0x1cae1db82e50e53 0xb9c378c6f1072d 0x1cbe2d185768e5b 0x1134398c4af08d5) (w 0x1cd60e9846a8e67 0x17ba39bc3f10939 0x11742a187398be2 0x1cf637785ec8e77)) (q (w 0x16b439fc60f0b71 0x1d0e23a83308e83 0xb923a2c3330931 0x148c0aa4747886e) (w 0x1d2e0af84c90e93 0xcc23a6c3670e3d 0x116a06dc2d701b6 0x14cc0e742d78e7a))) (q (q (w 0x17c4303433189b2 0x2ce06180b28e9f 0x842061c3f30919 0x62410847518326) (w 0x1d561df867e8ea7 0x2b605a80ad0019 0x84205ac6df0c05 0x9fc20546df832a)) (q (w 0x136429f87508eaf 0x1d6e0f982108eb3 0x16743aec5f10ab5 0x1d8622784aa8ebf) (w 0x1d823b1c4730945 0x17a4260476188ce 0x1d9e002851f0ecb 0xef41e081770815)))) (q (q (q (w 0x5c40bb81528ed3 0x364076476b8816 0x3b6102815c81b3 0xbba102c5f10a25) (w 0x7fc07645138666 0x143b2856681db 0x1b1c1c6476584c6 0x133c301848a8d8f)) (q (w 0x1b16362848a8edb 0x1c140e3476f872e 0x1dce0d081b48ee3 0x5523bac5e90acd) (w 0x172c25fc4bf0a3a 0x10b41da451d8822 0x15c430285588eef 0x1dee0d3815c8ef3))) (q (q (w 0x5723bec403077d 0x132a100c2010412 0x5c43ab4209899a 0x44c1df81530782) (w 0x11e422544cb83a6 0x242058159035a 0x9ac3b482d30452 0x11ec22544cd8996)) (q (w 0x214396477f8356 0x1e0e21983b28f03 0x133c2b885af05c2 0xb8410983bc8f0b) (w 0x16062d185808f0f 0x16641c847898a72 0x13642bd82f28f17 0x1c4e05887128f1b)))))) (q (q (q (q (q (w 0x4e23c7c6ad001a 0x13643c5479181fe 0x1aca3c5c2f30af6 0xbf4123479381fe) (w 0x1e5e1b9878a8f2b 0x1e661a180a305c5 0x12aa3cdc2b30729 0xa643ca479d85fa)) (q (w 0xf6401b87958956 0x11cc252479f889e 0x1e8e0f681b68f43 0xe5a3d2c2c305e5) (w 0x1ea62cd87a78566 0x19ca3d5c603099e 0xfc41f983bd03da 0xe423d6c4870916))) (q (q (w 0xbf425147af8d8a 0x1ece23d815c8f63 0x7b410880b50911 0x5160a2819a8f6b) (w 0x145c3dbc1930279 0xacc12c855f09aa 0x19843dcc04d0a2f 0x1e263c481ce8f77)) (q (w 0x7b43dec3fb0911 0x1f062d1855e8f7f 0x33c27ac4d709e9 0x47c11685168f87) (w 0xae41ca47c5809a 0x1f2610d82e08f8f 0x181a3e5c0970c75 0x10bc17147cd8dfe)))) (q (q (q (w 0x135430385770916 0x14ae295852f09a2 0x2741a081ed0d76 0x130c26080048f9f) (w 0x13442b982e28fa3 0x122c0db8607086e 0x1f560f687d38a56 0x134430383f3090d)) (q (w 0x1ee433245738ae6 0x1f6602680ce8faf 0x10cc3edc3f30765 0x133c2b885af05c2) (w 0x1f7602682568b5f 0x1f523efc21b0ce5 0xad430a47d5813a 0x146626b85188c2b))) (q (q (w 0x95229dc4d70a75 0x323f0c3970ebe 0x71435687e38352 0x1f96096815c8d5b) (w 0x1c1a3f3c2b304b1 0x135c29847e9813a 0x1d9e3b381548a63 0x6c3f5c27f0451)) (q (w 0x44c26583bf0782 0x1fbe3af83968fdb 0x184c15980490fc1 0x60c0be80710f72) (w 0xa04225847b02ba 0x16c16a81a904f2 0x44c08b800d0452 0xef41df8213004a))))) (q (q (q (q (w 0x16e01b811f045a 0x112c23687ab090d 0x46400682d50352 0x102a038c3f1006e) (w 0xf0413f813302ae 0xdc02d87ed00e2 0x14ac0db405b88fe 0x2740c1c43100e3)) (q (w 0x197416ac7d503da 0x1eb2295c3410f72 0x1cb41718213085e 0x166c26786030ae2) (w 0x3623d6c341072e 0x12340ae800d03ce 0x5dc08a8283050a 0xef41e0876907e2))) (q (q (w 0x10dc0e740d988fe 0x36410982e10fab 0x1eb404280970c76 0x133c29985710c06) (w 0xe5c2cc859b09b2 0xd0401b87cf0566 0x4b4116811f0a56 0x113c116805b0a56)) (q (w 0x188c1eb83d5023e 0x188a02dc34105b6 0x55206cc34105aa 0xf43b342d58a3e) (w 0x5ac067821d0a3f 0x10bc16384870916 0x15c430184ef05c6 0x166c2ce84cf09a2)))) (q (q (q (w 0xd04159872d072e 0x14ae27680c889a3 0x98a31dc42d0765 0x134431145678ace) (w 0x80c0fe815c89a3 0x74c356c6ad0f5b 0x71408887e28fc3 0x2d424647e38396)) (q (w 0x11140f08770816b 0x1f8c3b8c4ad03c3 0x113c09681d305fa 0x122a3f8c3d9006e) (w 0x180c17087f3885e 0x176a3fac4cf0ae2 0x1fde2cf85db8bba 0x1f9a3fcc3970856))) (q (q (w 0x1fee02682b30fde 0x1d7e1cb875f04a5 0x19943fec2b30436 0x8b43f883410ff6) (w 0xacc3af47f1810a 0x36426887f10fbe 0x188c116834100b6 0x36610d825280b7)) (q (w 0x1ff4268c4af0d39 0x1ec623987b08fe3 0x8b43d887fd0d39 0x7223f8c22d0fe2) (w 0x113c3ce47fb888a 0x1ab433c479d87b2 0x4b40648085013a 0xdc32484670cd6))))))) (q (q (q (q (q (q (w 0x3642ae84d309e2 0x8b408f87b90566 0xd0c3ce84d1095e 0x13461ec844f0fe2) (w 0x1332269c407077d 0xf0413f82290036 0x1dfc0ae44cd877e 0x133408a810f001a)) (q (w 0x19ac09682fb85f6 0x47c227822d0f72 0x90c1eb83d5006e 0xb6c26884af099b) (w 0x14a430284ec8d5b 0x133435687b08eff 0xb6c1ec844f09a2 0x134635a8558899b))) (q (q (w 0x1782356c1930f21 0x135e2a4842b09ae 0x16e311805b0999 0x6e2266c1730389) (w 0xd0c3fe4791813a 0x15762ee855c8f3b 0x2743e547f189e2 0x20604081ac8f97)) (q (w 0x1343f387f1019d 0x130c26086c88fcf 0x130e20283be8983 0xb82364c6ef09d9) (w 0x12e400247ff867e 0x74c3c744b98976 0x1e3e2a082108977 0x149a03fc07f0895)))) (q (q (q (w 0x177428a48018d7a 0xbda402c4f11007 0x201e16180c90d96 0x6843c4c78905ed) (w 0x1e5e3cb84ac9013 0xb8c405c6c90191 0xb6c1c48316901b 0x1f84099405b80b6)) (q (w 0xfc421787868fc3 0x30c246848b0d12 0x13ba2b8c6030ae2 0x1e1e2a184ef8be2) (w 0x1ee432f480f8192 0x20463bf81b88f73 0x1d8a409c045019d 0x205e12388158532))) (q (q (w 0xf641c487b1062d 0xc1440b47b1889e 0x113c1ec80370f62 0x205e0d081ce8f63) (w 0x91a3d8c4af0f61 0x6c0064819860a 0x54c22481a905de 0x1f8c086816f038e)) (q (w 0xb44006481b8166 0x2cc0e3844b0222 0x1f841b8881b0ef6 0xc14123826504d2) (w 0x4b40e987e303c2 0x2cc1eb83d5089e 0xdc09941e1806e 0xe240f0864a85a3))))) (q (q (q (q (w 0x1f5417b43718f62 0x89e11383c08fab 0x1f523f0c4450959 0x1d64299c5330af6) (w 0x188c08f822d0f76 0xdc41c487b103c2 0x1d820f0c30503ce 0xdc123829907b2)) (q (w 0x1d663f081c486e3 0x2cc1ec844f06e2 0xc14123829903c2 0x1e1c06640b3806e) (w 0xdc602681e18422 0x135626a85a10f4d 0xa2c35447618a8e 0x13642cc83970722))) (q (q (w 0x11b43b746a98a66 0xbf425687878566 0x13242b586a90cf6 0x8440c881550a46) (w 0x8b41a481f30ec2 0x1a141ec811f089e 0x13263d8805b0166 0x12ee09687ad0975)) (q (w 0x8b4264863d0f72 0x2cc3118037023e 0x3dc3aa40b380b6 0x12240da83f107e6) (w 0x13640f685270c02 0x684404842f0a66 0x148e0f684888993 0xf5c3d884c90d09)))) (q (q (q (w 0x19b4116811f07aa 0x33a264c05b0166 0x3fc09d46a98132 0x1ee63e286228eab) (w 0x166217dc03705f5 0x12b41b983950662 0x16323e2c1a108da 0xa4c1bd81550dd2)) (q (w 0xe541cb84210642 0x180c267859b0bae 0x1f143da84890322 0xbec33f83f303da) (w 0x1ee432f812d0566 0x19b4264867b0486 0xf5408f844f0d0a 0x1ec402d83d707b2))) (q (q (w 0xdc123405b8166 0x6dc218848a85f7 0x133c29486030993 0xbee18282fa899f) (w 0x1f5a294c7ab0915 0xfc40a983bf07e6 0x122401c80f70312 0x180406681b50422)) (q (w 0x136427585270a7e 0x13660f681a10a66 0x4b42b5874b0f65 0x119c26c87bb04c6) (w 0x11b42948345066e 0x47c227822d095a 0x188c1eb83d907aa 0xa64121828703da)))))) (q (q (q (q (q (w 0x6da17dc05b05f6 0x136606484f30e46 0xbee3d882fb0cb5 0x14a617c86e50729) (w 0x1932299c7f10199 0xa6425580b305f6 0x1692059c3d9089e 0x2cc40c42fb8f86)) (q (w 0x132202dc03700b6 0x16a059c60b0a5e 0x1bdc1cb44c98626 0x1ba625786788c07) (w 0x1d2391c05b03aa 0x83430f874b81e2 0x145c3ac80390096 0x19ac0ab815b02fa))) (q (q (w 0x187e369811f0266 0x1fb4324879d0d39 0x8b4227861f0976 0xf641eb83d5006e) (w 0x1ba4257868500b6 0x91c14c8295053a 0x16c01b8723061a 0x205433c44bb8992)) (q (w 0x11ac18681d5048e 0xf5401b844f0976 0x14a225dc05b07b2 0x16d41dc44c98566) (w 0x154037461f8b46 0x12e025851680ab 0x16a374c60f0a1d 0x12bc3b14723861a)))) (q (q (q (w 0x1c8c12382990f3b 0x1ec61ec8037089e 0xc4c34282c30f11 0x16c0d0822d023e) (w 0x1ec4391868f0976 0xd0c37887988977 0x28c03846f18586 0x168c059407183f2)) (q (w 0x1e6405180b38aee 0x98c370858c8f33 0xd043d346e186f6 0x15602e80548f63) (w 0x15c4302859b0f61 0x82a02ec34103da 0x3ac0b781df83be 0x1fa105c07301de))) (q (q (w 0x5743d980d50356 0x1ae0be806b028a 0x16432a87930c95 0x102c1de806b00ea) (w 0x34114820b00be 0x6bc23f80ad00aa 0xacc378405585b6 0x1e62035c0f10c6e)) (q (w 0x1fe0f682c30682 0xa54132803700a9 0x1ac03f8637053a 0x91c132826906de) (w 0xb6c23f8389006e 0xf5c02d805d0682 0x15625d844f07aa 0x16842d185470421))))) (q (q (q (q (w 0x184203fc39700d7 0xd042d083970572 0x122c2368796815b 0x15405685a30c16) (w 0xd041ec822d03da 0xf5c25d805d0586 0x193a02ac44f07aa 0x15402d805d8626)) (q (w 0x2b621782f280ab 0x15206ac1930c95 0x156326805b061a 0x145c30b80390e95) (w 0x4b4106865f0096 0x47c0ab815b02fa 0x182c061867e8097 0x168409985a30fda))) (q (q (w 0x79c1eb82b3072e 0x12c3d6863d0692 0x12ec23f8295053a 0xdc3918247045a) (w 0xf5402d831300aa 0xb643c3844a8097 0x4720a2c3410626 0x51400482290ed2)) (q (w 0x55c09687e1038e 0x79c134831307ae 0x99414c87590096 0x16c3698723048e) (w 0xf6423f846700aa 0x12ec227803707aa 0x12c3b881328097 0x1b4c12382990eb2)))) (q (q (q (w 0x113c391846700aa 0x1e5402d83d9006e 0x12e1ec8037089e 0x14542ee84f1019d) (w 0x9fc1df4055827a 0x12343e682e080b7 0x146409c41458436 0x12cc02586528357)) (q (w 0x13c4066420b8f3e 0x4f414ac5150bba 0x84214cc193009a 0xd3c038429d901e) (w 0xdbe30785ac80e3 0x1521eac4350769 0x13409e4055809a 0xf6621983cc87af))) (q (q (w 0xd3c17144bb85ee 0xf9c1d383e08a2b 0x10540ae4517889e 0x16863bc825a8ae3) (w 0xee4244874f0b61 0x86c37682e48c2f 0x1bc62d185c08da7 0xbda391c2130785)) (q (w 0x1d661e9874b8dd6 0x72a2afc6f10abd 0x134412b46f181ee 0x1e1e21983d08ee3) (w 0x108c3c9c5f10bb1 0xbda2dec3cf0b7a 0xb0c11a86d10dba 0x16c62f885b08f2b)))))))) (q (q (q (q (q (q (q (w 0x125a3ccc7290765 0x17742df449787e2 0x16e637485b88b7f 0xf92374c3f30911) (w 0x185a3cfc40d045a 0xee230bc21b07e6 0x187c2bb425184a2 0x16ce2ee85b28aef)) (q (w 0x156a2eec0b70395 0x96c215855b8f26 0x1e4e22281c48c3f 0xb9419980850932) (w 0x125c1dc47b585c2 0x72c0e280f7088a 0x122c3a785ee8f73 0x1e1c17b45ef88b6))) (q (q (w 0x1eee35e85ea8e9f 0x1f16161845b05ea 0xb8a3ebc0850de1 0x1a2a39ec45b0e7a) (w 0x15ea3f0c6810586 0x86c17b83b706de 0xf821b7c3a3046a 0x110425240338066)) (q (w 0x1f8e22381c28af7 0x96a3f6c45307c1 0xadc12d47f18426 0x203e22381c69013) (w 0x832104c2090009 0xe8c1e7481582b6 0xb5e16b8514879f 0x1bc2266c4cd038d)))) (q (q (q (w 0x152c2a446f183ce 0x152e15b842a8a93 0x8d440cc3a307a1 0x207605185149037) (w 0x153a2bbc57705c1 0x12aa3bac2630eea 0x1a7221dc4a90876 0x5d408e44a98436)) (q (w 0x78c040401d803a 0x5d626380048103 0x120f1c4bd0009 0x137c03d4005898a) (w 0x1ee270807a8957 0x55225ec51b02a9 0x158c13141558a42 0x131e2b28262898b))) (q (q (w 0x98a26fc56904c5 0x15b413144e18ad6 0x146e2d383a484c7 0xe92290c5ab0749) (w 0x179421c43a58b52 0x10e62f384388ac7 0x11c22b2c5ff08e1 0x183c25544718bfa)) (q (w 0x158e30285628957 0x13ca21cc5f10871 0x168c03d44f38b46 0x12f62fc84bc80f7) (w 0x1392262c5f90989 0x17ec27e44e58bf6 0x78e2fd81e289fb 0x13fa263c5fb098d))))) (q (q (q (q (w 0x17a428444ff8bd2 0x153e2f4854e8a13 0x140228dc5e90a35 0x17442e745018ba2) (w 0x162e880048ad3 0x137a0aac5d102a9 0x165426e44df8ba2 0x13de2ca84f689bb)) (q (w 0x164a2a8c5950aa1 0x16540ba456b8b2a 0x13862ca84e082eb 0x13e2282c53d0a09) (w 0x14f427444f98a7a 0x132e1f684ca89d3 0x6d229ec73b0421 0x20722b6c0ff0e3a))) (q (q (w 0x2ce051834f0166 0x3f42c9c1a30ecd 0x15b22cac1bb036e 0x6d22b6c7210d6a) (w 0x181c29885b107aa 0x3fc1f984890c1a 0xdf41c0826a87ab 0x10240bc84988b47)) (q (w 0x117438a81b68b4f 0xfcc2a545a98342 0x8d433a454b832a 0x173e23984a68b57) (w 0xbe416582370fa1 0x169c24a45d185ea 0x14b42d983b48b4f 0x3fc1ea81b5085a)))) (q (q (q (w 0x84c17745e587e6 0xf5421885e48bcf 0xed4216848687ab 0x1d922f2c6b50d86) (w 0xb9a2f4c2c7058a 0xd0c3d345f1812e 0x17ee159825a8bf3 0x17f61a180970e59)) (q (w 0xb9a2ffc7ab0919 0x183e06786058d92 0x6da38ac7ef04b5 0x1c7639086ef0e8e) (w 0x4720c1c1830fa5 0x70c0e2802102ee 0x8624e8499088a 0x47615382af04c5))) (q (q (w 0x10aa1e7c123079d 0x128a384c3970e12 0x332251c40d06e6 0x171c200473b89ea) (w 0x22c06445c789c2 0x118c40185f28e8f 0x1f4e19a82e08f57 0x10a23f7c4550b9d)) (q (w 0xacc384481f881a 0x17d437a84731043 0x208e23185f30bb6 0x196223bc4770931) (w 0x1427348239046 0x1961408064800b 0xb52115c0250455 0x8aa260c73b0982)))))) (q (q (q (q (q (w 0x48c1e8422b84fe 0x1cea413c3a3104b 0xa0c24c4829809a 0x20b62ad825a9057) (w 0x10aa417c08702e9 0x96c418c13f0762 0x14f2419c04d0566 0x1a6a41ac82303ce)) (q (w 0x8143ae85db1066 0x20d410885430a8a 0x96a411c82303ce 0x73a41ac04d0436) (w 0xfc421048378242 0x20ee15783969073 0x33201dc03b0199 0x214289483d809a))) (q (q (w 0x96c06783970426 0x208a41fc04d0566 0x149408e48238326 0x2106243839708de) (w 0x98c21482930729 0x1d1c2604843823a 0x152432d821103e2 0x130623185f709ea)) (q (w 0x149442083371085 0x84421581f1055e 0x1304342867f07e6 0x1b0c2fb85490326) (w 0x17cc2ed85f50dea 0xabe41184630bda 0x14642fa87c11065 0x118c2f985db0bee)))) (q (q (q (w 0x1d1e22a84ac8983 0x13d415782cd107d 0x17d437a87c10bee 0x64c26042af88c6) (w 0x1fe2157c2af0d12 0x1a8c34d83f30566 0x13060c98823055e 0x84c02682b30c3d)) (q (w 0x191c16680c105de 0xccc1a083490d06 0x1a8c1f981930982 0x208c157869b0d1a) (w 0x13060c280ec855f 0x1e120b1c1630919 0x121a30fc3fd043e 0x1a8e1fe826d0c76))) (q (q (w 0x33a002c0050155 0x17ca021c0430136 0xa4c1e640ab8b66 0x13d42fb4823851e) (w 0x118441fc0cd1067 0x210e1d183b29083 0x211613982770771 0x211e0e484450931)) (q (w 0x118a424c2770765 0xfc424a484b9066 0x213e1ff83b8909b 0x4ea244c63b0911) (w 0x5940b1463b802a 0x214627980c882c7 0x20160678805027d 0xbba3d5c7ab027d))))) (q (q (q (q (w 0x1ac2166c2cd0182 0x332429c26d04e2 0x62c3a448558d56 0x216616282e090af) (w 0x96a2dcc5b90279 0xf4242dc4f10aba 0x48c1d183cf0522 0x217e109825690bb)) (q (w 0x1f4a430c53b0b85 0x16e41e847d3858a 0x1c022dcc3a30246 0x12bc3f74701895e) (w 0xfc419987848fdf 0x218e23987010932 0x1a14432c3f30855 0x19fc39d87ef0bc2))) (q (q (w 0x20d2433c2b30326 0x1a72434c2b30a66 0x1cec3f785a50f62 0xabc182886710d2) (w 0x21541ca47b1809a 0x1ec41b982b310cf 0xac41cb47b1809a 0x21a61a483908563)) (q (w 0x16ba435c445038d 0x1ad41d945af8682 0x21be237848690db 0x7c41fd80b50421) (w 0xf6c0c28132816b 0x20ac380487187c2 0x21ce20487009057 0x178224bc1e7092d)))) (q (q (q (w 0x1a3c1f9842b0e76 0x207c21d4875895e 0x219c39d83730bc2 0xabc159819310ea) (w 0xabe3d88689009a 0x902359c3410d65 0xa3c1ca473b8aaa 0xe5a3d8c2a304a6)) (q (w 0x93c066470f8e1e 0x85c1fe83b2849f 0x94c01e8240903f 0x208c1ca487584b6) (w 0x21de09381ce9047 0x21e614682890799 0x63c29e48239046 0x21ee1f8848c831f))) (q (q (w 0x117a43ec169020d 0x10bc2f7487f8bda 0x82e10583dc9103 0x17d2441c44d07b6) (w 0x2dc0e248858dea 0x1cf6161873c910f 0x20b615b882d0a95 0xca444c21b04ad)) (q (w 0x1b9417a40338062 0x22141ca46e58722 0x1fe2442c2b308b6 0xf32445c1950572) (w 0xe5a446c40f0462 0x2246214888f8fee 0x11aa3c3c7870d49 0x86c2bb4893889e))))))) (q (q (q (q (q (q (w 0xf6c02583dc8aef 0xf9c1d383bc8097 0x17c244bc3f1112b 0xe9c02545f18436) (w 0x11aa44cc44f07ce 0x1f6a44dc44f07ce 0x11342e7489d8746 0x1af439f84ba913f)) (q (w 0x22863cc82e48977 0xed2451c21b05cd 0xb2437248a58746 0x229e19b83750dcb) (w 0x17fe1a283f90bfd 0x58e0f881630421 0xc9e190832705c5 0x1eee17b87bb08bd))) (q (q (w 0x112a454c6c10bd5 0x6840db48ab874e 0x2146428852e915b 0x322106c1790419) (w 0x1fd438d46058c0a 0x22be37782e08e37 0xeca458c725036d 0x72a055c45d0156)) (q (w 0x37a459c1d10226 0x22bc2f6406380c6 0x28c0db40df88be 0x22d61dd82ee915f) (w 0x1d3245bc36b0935 0x6ac2db48b988e6 0x22ee25a874c8357 0x227a45ec86d0af9)))) (q (q (q (w 0x16cc1db48bf895e 0x1b0c06148c18a5a 0x1ea2061c7a70b36 0x9fc20447a98dde) (w 0x231624083b29187 0xbda463c4070235 0x332464c2570d7e 0x113425348cb8092)) (q (w 0x233e04281b6919b 0x14f2468c17b0815 0xe9c1e048d38326 0x22c645882e491ab) (w 0x10a23dec1f10f79 0x102a15bc195056e 0x64c21448d782f2 0x236e0f6848c91b3))) (q (q (w 0x8a424980230395 0xc141e083bf0efa 0xf1246ec1d30226 0x4bc0a748df81ee) (w 0x37e1a080de91c3 0x238e0c981ed0a79 0x21361d983331099 0x71a472c1b10ac5)) (q (w 0x13a473c113015e 0xdcc1cf44dd89ba 0xbb617683c091d3 0x23ae1b2806101d5) (w 0x70e08981a70385 0xf6a3ddc2c30f75 0xc8413148ed88a6 0x9408d48ef84ee))))) (q (q (q (q (w 0x2ae1f980aa804b 0x23c604880a50411 0x6da479c3410fe9 0x20dc08445938b26) (w 0x1d2416a817509fe 0x23d60b4848c906f 0x61e0c382a10831 0x1c840fb88f50369)) (q (w 0xb417b42a18d86 0x17ac29d86bd039e 0x212c06448f58bee 0xdbe161836e9097) (w 0xf4247bc1f30f5d 0x86c1db474b8e96 0x117c41980ce91f3 0x23ee22481c69067))) (q (q (w 0x22a623088a9039d 0x76a47ec1170985 0x79c24d48ff826e 0x10ac29e833307e2) (w 0x65415c8901872e 0x240e29d81ce8573 0x241622684b308d5 0x91a15ac2b5072d)) (q (w 0x24261ee89078536 0x1022287c3310a1d 0x20ea485c28502f6 0x1c5c0da483b867e) (w 0x234614288d0921b 0x22aa025c44f0095 0x3d4475490f889e 0x239e0e888e691d7)))) (q (q (q (w 0x20aa488c34b0c3d 0x7e4059482b88e6 0x2d60c880b48167 0x218a46ec3ed11b9) (w 0x10f41f14863895e 0x6a447343df87be 0x10f6257882a87c7 0x214a351c26f0d45)) (q (w 0xcfc131482b8696 0x24c4174853866a 0x211c22188b48127 0x81c1b58499093a) (w 0x230c177482f8182 0x211c24e844302ee 0xdac06082070e3e 0x211e47282e482ef))) (q (q (w 0x240a45ac90b01dd 0x143a461c1230342 0xed2287c1230342 0x4e446185b7083a) (w 0x3fc1d181230a1e 0x4140dc43cf879e 0x86c2d082e0883b 0x12c43b1450f8586)) (q (w 0x11d41ae871e8b43 0x230e47888528e3f 0x8d4472c2cb05ed 0x230646081b891cf) (w 0x1b2e06486cb0d5d 0x240e1d182350799 0xbcc12982c10bcd 0x17d43e085eb0d7a)))))) (q (q (q (q (q (w 0x221e0e888868bcf 0x242e263858d06f1 0xeca489c23505ed 0x10cc10b891587ea) (w 0x24660d281ce922f 0x246e25c84e3014d 0x42a48ec1610215 0x10541ef491f89f6)) (q (w 0x128424f844a9243 0x12863bb86e8893f 0x15c6229857107c9 0x171a3bbc3670935) (w 0x248e210842902ca 0x17b2492c1f10915 0xc1c34647858f0a 0xc4c31549278c66))) (q (q (w 0x1a62493c927060a 0x18a2494c3eb07da 0x4a2495c67b061a 0x1622496c1750a1a) (w 0x249c495492f89be 0x5d4281492b88b2 0xacc21449318212 0xdb41ae826a9267)) (q (w 0x24de42b8210926b 0x24e6151822f04a5 0x125249dc3fd0e21 0x25431e493d888a) (w 0x5e4077493f813a 0x1f941ef417b82f6 0x1dc63b883b29283 0xd46262858506a1)))) (q (q (q (w 0x6d40db80151261 0x4bc12283e09263 0xdd42b3445788ae 0x7ac457494386ee) (w 0x251610a8764915f 0xde1ee803707b5 0xed24a3c3fb0e21 0x1bac35241ab8356)) (q (w 0x252e11a82529293 0xef24a6c4530949 0xb9a012c3bf004a 0x274365494f8366) (w 0x1e1e11a878692a3 0xb523a7c23f0e9d 0xcec243495389fe 0xb0c3e4495588de))) (q (q (w 0x2566026813e92af 0x1e1e35e873f0f0d 0xf3a0d9c1b30421 0xf3e07f88a50e82) (w 0xeca3a0c6bd1225 0x27438e495b8b66 0x1346268825292bb 0xfd4388495f8766)) (q (w 0x1f343e4496187ee 0x259607f81b492c7 0xb9217dc2fb0f4d 0x21f41d949678436) (w 0x86c38e487d876e 0xcec42c4969813a 0x4fa4b5c21b10b3 0xeda0c5c0fb0316))))) (q (q (q (q (w 0x2062110c1010442 0xe5a40cc125047e 0x25b6154825b04e6 0x1f424b7c04d04b5) (w 0x10aa4b8c2d50242 0xc8424349738326 0xcdc08e497588de 0x10824bbc391072a)) (q (w 0x25ee214897982ca 0x1f524bec02b0fa1 0x141a3eac02b0052 0x9bc215497f897e) (w 0x25fe4bf81289303 0x24624c1c1ed0ea1 0xdd438849858246 0xac61a282b0930f))) (q (q (w 0xb9a3a7c1270e9d 0x86c3764989843a 0x262e05287d08ddb 0x2636149828b0851) (w 0xbda4c7c4b10b9d 0x1eea4c8c209047e 0x22e43504993847e 0xb824cac6930c8a)) (q (w 0x178a4cbc21f1092 0x16241a94325864a 0x9841a944df89be 0xcec23785ee84c3) (w 0x8244b582628b13 0x48c48c87649333 0x2676016813a9337 0x17da4cfc4710bc5)))) (q (q (q (w 0x268e23089a19052 0x4f24d2c21504c5 0x32a48ec13b123a 0xb0c17282f7049a) (w 0x13d412680cc934f 0x17ac35e82f70bee 0x3324d4c2c308c2 0xa3c13182090056)) (q (w 0x26ae19086bd05ee 0xd2c33582070e05 0x26a417083331356 0x1bbc2fb84f50cc6) (w 0x18e4045809b0bda 0x1af4357884b012e 0x268c16184610bd6 0xb84136870e9353))) (q (q (w 0xac104826310a6 0x13d44d48375019a 0x26c2f686ef0bee 0xbdc147884b0116) (w 0x17ac35e86af0586 0x8bc13149a988c2 0x26b604e884a9357 0x26a64d489a30cba)) (q (w 0x188431a84b11171 0x9aa45cc6270c5a 0x8bc3b249af86fa 0xd343b249b1843a) (w 0x18ea3b2c0a1067a 0x5409f463b801e 0xa4421049b3801e 0x7a40dd49b58512))))))))) (q (q (q (q (q (q (q (q (w 0x266429049b781f2 0x8bc26249b98412 0xd4e13983530b0a 0x8bc11a84e10749) (w 0xd4c24185e30b0b 0x13844cf435384e6 0x159a241c22f0b0a 0x9822c2c34b0676)) (q (w 0x48c0e7426184ba 0x29407e8706933f 0x26f60f482d49377 0x27060d089bf836a) (w 0x24da4d2c9a505c1 0x9d424649c383da 0x26c40d18482938b 0x26c24e3c2370586))) (q (q (w 0x26724d8c215046e 0x26024cec2f70056 0x263419084df04ee 0x9cc4e382f69303) (w 0x1bbc17182e5064e 0x11842f586bd0bda 0xca42b249c78586 0x14ec4cf85210bc6)) (q (w 0x23d44e388f10bd6 0x11842fb82c30342 0x1f444e0499f8f8a 0x267c07f87070122) (w 0xb0c0d089bb11ea 0x267e23085f70a62 0x2706145829311b1 0x95a4e3c3290bc5)))) (q (q (q (w 0xbda4e4c237007e 0xc9c0db834106a6 0x207435e82e305ca 0x17dc29885ed0dde) (w 0xb0c23081a10bd6 0x207609183d286a7 0x2440ba85491385 0xb0c0d088f506a6)) (q (w 0x11842fb85311376 0x1d9a1a9c99f0f8a 0x1c1c0da809103ee 0x26ec47a835301fe) (w 0x17dc298899f0342 0xbda1a9c2c308c2 0x8dc17b4767851e 0x26ee0f38708933f))) (q (q (w 0x2602480c1931201 0x23c3b24981869a 0x270e13683968ecb 0x17cc2ed89c11215) (w 0x64009813a9397 0x272a09dc9190412 0xb8c1728273064e 0x11842f686ef0586)) (q (w 0xbdc015891c9397 0x273627e81e30242 0x19324e7c4050235 0x73448e49d186a6) (w 0x12e429084fb0bc6 0x18da0e6c0170412 0x12c43a681cd011e 0x8dc2fb851908e6))))) (q (q (q (q (w 0x11842f586bd1226 0xca4329824d0586 0xd4c3e282c305ee 0x73623085eb0d7a) (w 0x1f140e682151215 0x11842f985db1382 0x7364e887c51396 0xc840c989811215)) (q (w 0x1bbc17085f30bb6 0x270416184610bda 0x11842f985db039a 0x29a0e6c65b0f8a) (w 0x98a31dc9190c76 0x267c00b82091386 0x139c280810a923b 0x42e0b4810a89cf))) (q (q (w 0x268c1a989931235 0x26061a0873c8a03 0x17dc29d89850a01 0x42c246450188c2) (w 0x215c12681f1027e 0x250c270871109fe 0xbdc4e1837506ee 0xb0c1a080df002e)) (q (w 0x17dc28c83530f8a 0x17ac35e85ed0d86 0x37e23085f50dea 0xc4ce84e7014d) (w 0x9b413a897289cf 0x16343b3837890af 0x2840f989cd0b12 0xd4c3e282c3011e)))) (q (q (q (w 0x17ac35e85f70a32 0xde24c2c0df08c2 0xb542c8851b138e 0x139c48d807902aa) (w 0x55635e82f7051e 0x162424682751215 0x17dc28c815503e2 0xa3c28086c301be)) (q (w 0x1bbc170801705ee 0x268c4c283530bda 0xb0c23085eb0d7a 0xa3c48541558f8a) (w 0x139e161827585ee 0x140623085eb0d7a 0xd2c3e2832101be 0x1af413a40df82aa))) (q (q (w 0xd2c4c083270bd6 0x17b437782c305c6 0x37e3e280df08c2 0xb8c170808f1239) (w 0x17b437782c30686 0x17d437a85eb0d7a 0x1f141ba837708c2 0x120a0aac0df039a)) (q (w 0x1af417b89b100f2 0xb0c17182e10bd6 0x1f141ba85ed0dde 0x215c06f8461039a) (w 0x17b437782c305c2 0x9d623085f30bb6 0x174c09184111245 0x267c09d432789c2)))))) (q (q (q (q (q (w 0x13a4193863b05ca 0x9d41c5833f10a6 0x7341bb837502aa 0x1bbc35e85db01be) (w 0x17ac2f9853b0a32 0xb0c23085f70bda 0x37e4d183530f8a 0x4ee2f286f10919)) (q (w 0x213a0aac3f30771 0xa3c10d871101f6 0x244435a82c305ee 0x11742f586bd0bda) (w 0x7363e2832101be 0x11742f686ef12ad 0x734193c0df04eb 0x265c110899a839b))) (q (q (w 0xb0c1d1885d1032 0x1ad437785f70a76 0x11742f5873f0bda 0x5ec20440df81be) (w 0xd4e077849b050a 0x13842e9841111b1 0x37c193838b067e 0x176c3e2837706ea)) (q (w 0x196a204c4610be6 0x11cc1a941cd839a 0x1d3431b4353840e 0x13a622985ce8907) (w 0x102432984b10cae 0x734193832101be 0x189206fc7c506e6 0x4ea0e6c0df1352)))) (q (q (q (w 0xfcc22d85ed0d86 0xc9e0d088f48277 0x1026147828b04a5 0x244a28dc32711e1) (w 0xacc38745d38dba 0x18ee15089308bcb 0x97612e825f06f1 0x146a12fc43f0b9d)) (q (w 0x58c3a4451b8586 0x82401582f68dbb 0x1bc6161808b019a 0x17dc2a486dd0cb5) (w 0x138422d85ed0d86 0x1bd44e1837506ee 0x17b437782e10bea 0x6d236ec2c308b6))) (q (q (w 0x9b413148198862 0x17dc27a870f0de2 0xb8400b85eb0d7a 0xb0c22d85ed0dde) (w 0x934170426d8e7a 0x33416182f70dde 0x1af42fb84f50c46 0x93622d85ed0bd6)) (q (w 0x116c2f586bd0ecd 0x12f427147678586 0x148242bc0a7109f 0x158c1d683c90a4a) (w 0xbdc42b80791232 0x25d42c4892503e6 0x1b743b3890b0652 0x1b0c2fb853b035e))))) (q (q (q (q (w 0xb8400b85eb0d7a 0xb0c22d85ed0dde 0x93432d80c70e7a 0x1bbc10a82e0849b) (w 0x116c2f6824d0586 0xeb61f488d4849b 0xa840da83b11261 0xc9c0d088db03da)) (q (w 0x1b0c2fb85310122 0x17b437782e105c6 0x116c06f864d0586 0xf240944589849a) (w 0x58429e43c9839e 0x1b760d081b51262 0x1b7439ec1e90e91 0xc9c0ba84a90756))) (q (q (w 0x37c2c486790122 0xb8400b85f70a62 0x116c2f686ef05c6 0x18e2126c2c3049a) (w 0x2064245458983e6 0x13a625884e890af 0x9b61bb837504d9 0xb82241c4b10905)) (q (w 0x11842f686ef1362 0x244c318485d8586 0x1af4126837309d2 0x18b416184610bd6) (w 0x67c2b148d58bca 0x8d40e48175074a 0x19040898207046e 0x11cc19484830d22)))) (q (q (q (w 0xbdc42e82c305ee 0x17ac35e826d049a 0x22c04b8017010a 0x17b437782e105c6) (w 0x9d446a82c308c2 0x11c42b141cd839a 0xc03c82f70792 0x97c0e34079814e)) (q (w 0x100212fc113014f 0x103421084290322 0x199c2e284530b42 0x92c11b82350fa2) (w 0x17ac35e86d508fe 0x37c23085f30bb6 0x1d3431c808f042a 0x37c33184730962))) (q (q (w 0xf0a136c01706e6 0x22cc12f880f0926 0x9b432a81d10226 0xb84109808506e6) (w 0x11842f686ef05c6 0x93416185e504ea 0x28c31341cd839a 0x18ba126c7cb0c42)) (q (w 0xb5212fc673013a 0x26fa136c98d0322 0x242c1948563075e 0x176c29881a104da) (w 0x165c12e87d10be6 0xb8400b83270a36 0x17b437782e30122 0x179423085f70586))))))) (q (q (q (q (q (q (w 0x1bbc17087df0caa 0xb0c0e684610bda 0x9b6206843a84bb 0x1b720e6c1cd0c99) (w 0x1f4429880df137a 0xb0c23083270bee 0x9741d581cd0122 0x1bbc17182e1002e)) (q (w 0x73616184610bda 0x97631b80f10c21 0x1bc213ac2010dc5 0x17dc27a86230136) (w 0x214c22d85eb0d7a 0x1842194c1cd06ee 0xe9623980f10572 0x22cc32543c38c6e))) (q (q (w 0xf0c103835386a6 0xca432d8637010a 0xd0c1a0833301be 0x17cc2ed85f50dea) (w 0x18d2194c1cd08b6 0x64429243c39096 0x188410387090793 0xd041e184731096)) (q (w 0x17d437a838b0686 0x214c22d85f30bb6 0xd4a1e1c1cd06ee 0x18dc10380b7074a) (w 0x37c19483c30cb6 0x1bd41a183410666 0x116c2f985db0bea 0x1af436a4329839a)))) (q (q (q (w 0xd2c190850086a7 0x10421d2c65b039a 0x15a404d808b1322 0x16442cb842105ca) (w 0x1af42ed826f04e6 0x17cc26f83790dde 0x116c14785ed0bd6 0x22e424d87bb07e2)) (q (w 0xccc16180e1040e 0x11fc19481cd0642 0xd3428043c388e6 0xc841e1863708e3) (w 0xe9619483a5039a 0xb9403c800f04b5 0x14ec37786bd0f82 0x17dc2f685eb0bea))) (q (q (w 0x15ac272850b08c2 0x9bc139858d0b22 0xb0c48583790696 0x31c0e6832101be) (w 0x11c43b383a50652 0x1e619481cd0642 0x1612194c1130759 0xc8427343a589fe)) (q (w 0x1af40e6834b0682 0x19321d6c45b0bd6 0x16ac36a407980f2 0x9d625882748787) (w 0x11c60e683410ca5 0x643e880d700f5 0x68428d81b905ca 0x14c42fa82c3064e))))) (q (q (q (q (w 0x13e42f686ef0bee 0x214c19f85670907 0xc841a1845b06ee 0xb92272c079039a) (w 0xde4139859711e2 0x161a273c3211216 0x139c130858b0906 0x1bbc16183270642)) (q (w 0x14c445782618bda 0x139422e81a10bee 0x11c603c81cd08e2 0xe240e683ad04c1) (w 0x98603c845d08e2 0x13ec2f183af0211 0x1ec10484b90aca 0xb9400c80e303ea))) (q (q (w 0x28c1a78707036e 0x17d429886ef04c2 0x6842fb85ed0bd6 0xb0c03c845d064e) (w 0x1f140e6832101be 0x1ee0b9849c80f3 0x6d206fc0ed0931 0x842071c1e90206)) (q (w 0x4a448c417382c2 0x1d9410489a4839b 0x5220fac0a1011e 0x2512130c12b00a6) (w 0x26c104421d843a 0xfa40a743ad8116 0x1f442c24471825e 0xb941708091014a)))) (q (q (q (w 0x13960b381088907 0xf82273c1b9036e 0x244a27cc3eb1212 0x19d42d586db0dd6) (w 0xe8c45e89128a03 0xfb4482450b87e6 0x1a7425483b68a37 0x188c04b86368acb)) (q (w 0x190404b862c8ad3 0x86c024882c8b0f 0x162e1f588928093 0xde22c8c0790cb1) (w 0x165e17b8975051e 0x1716161880b05c9 0x93e17b824f072d 0x1f222f1c7a90f91))) (q (q (w 0x269a2e9c2c30ba6 0x1bbc27985818b02 0x7d236ac5350a72 0xcf448546dd933e) (w 0x177610385dc8dc7 0x70c3f184c302b9 0x53c0a9817d01da 0x1bae4b1848a8387)) (q (w 0x256a2b9c5730f91 0x1f242b98575085a 0x1bc61a7857387e6 0x24ea384c3150b21) (w 0x1bac0a2846f07fe 0xffe05b81cb03ce 0x1bae1f584151105 0xd4e1d983530b59)))))) (q (q (q (q (q (w 0x1bac34983a3046a 0x24e23a6c21b07e6 0xd0447983ff0ab2 0x203c161821b0e9a) (w 0x2dc0e587ad03ce 0x65c0a843ff8b22 0x186c1f5812d00b2 0x1eb43a6854b0752)) (q (w 0x1d340ae43a98756 0xea40e28447034e 0x2dc0aa86b50bae 0x3dc08686b30436) (w 0xea6384859107fe 0xffe10d86f10c81 0x86c1a082c30ae5 0xea416183ff0a97))) (q (q (w 0x14c00643a98e12 0x1d042ab43ff80ae 0x1bc6161823504a6 0x72c40786eb0f59) (w 0x5740d388868e83 0x8b4268474d8f5a 0x4b41d089210aca 0x3dc086874d0dd6)) (q (w 0x1bc435083eb0e82 0xeac25480b70566 0xd0c2f144d18d2e 0x1a5c26886490acb) (w 0x164416187090752 0xf043ab83be8753 0x1d3634884d187da 0x54a3b2c1810f2d)))) (q (q (q (w 0x5240c284a508ca 0x1d94130800d00ae 0xb0c3a08699046a 0x10fc0d48341088a) (w 0x2dc0e587ad038e 0x203c101874d09a2 0x19520c2c0b70396 0x164418a81850226)) (q (w 0x69c10641858752 0x22cc40781c7077e 0x1452106c11307da 0xddc37786bd0dba) (w 0x1e2c2cd859906ea 0x9861a782c3072e 0x1454245846f03e9 0x8bc11b86ef0d86))) (q (q (w 0xacc1cb82610b36 0x190c1a783150d22 0xb0c0e5820d03ce 0x1b763f583be89a3) (w 0x1a441a787a90a29 0xf423a0c2c30c86 0x47c26582350742 0x11c40a7873f0d26)) (q (w 0x3428a80530ade 0x14561f682c30c82 0x8a4032827900dd 0x12340ce83f1078a) (w 0x4ac01a81e702de 0x54c0a787e3001a 0x2bc06980d10996 0x1cbc30583ed0176))))) (q (q (q (q (w 0x1d0428a834105c6 0x21405780bb062a 0x61416182db09a2 0x23da01ac5910752) (w 0x1bbc0fa837508de 0x9842cd822f046e 0x1d0434882b3072e 0x44c321834f062a)) (q (w 0x16441618185006a 0x1eb40e540358752 0xe842654065816e 0xb8c2b7873f07a2) (w 0x8d418a86970686 0x2ec00684710d42 0x194324820d010a 0x54c0a7811f02fa))) (q (q (w 0xfb408983e307fe 0xb0c1d480350d3a 0x159432240358b22 0xdcc3c685ac81a3) (w 0x12541f888cd0766 0xccc2e940d3895e 0x34e1d1823501a6 0x111416186930436)) (q (w 0x106c1d9412b838e 0x616481816f84a6 0xb0c10d80d301a1 0x17741f580d38256) (w 0x4ae0e38315088a 0x4b40a7805309f1 0xc5409580d3033b 0x71c076843f088a)))) (q (q (q (w 0x177417881cb101e 0xe8c11a818481a7 0x34606886928257 0x1cfc2ae85b30256) (w 0x86c172856f0aea 0x1cc2095c0850586 0x177409581f587d6 0x34e0698315089a)) (q (w 0x1a62095c2c31225 0x1af40958929033a 0xd0c15983970b32 0x3b421f83150d22) (w 0xbc40e5880f038e 0x1a620cec5dd0c86 0x4aa106c92911c2 0x9861cb85990d7a))) (q (q (w 0xc5434883430566 0x14c10685dd0c86 0x67405780bb001a 0x1ca43da40d381a6) (w 0x81c257819d8f72 0xdbc10d82c301a2 0x34607b80350b22 0x342106c43d10e5)) (q (w 0x164401a80d3062a 0x3462c8803503ea 0x346068844d0b21 0x43406881c10419) (w 0x19542c8803501a6 0xffc08981c281a3 0x164406883ed07c6 0x65c0a54035806a)))))))) (q (q (q (q (q (q (q (w 0x47c0a740d1825a 0x8d41f9835281a7 0x70610d86570746 0x1ad42ae85bf0309) (w 0x8d4489857d0afe 0x86c0e086a10746 0xfac48241858586 0x6162c88655030a)) (q (w 0xc5a0e0c3410bc5 0xd417882db030a 0x70e1d68262830b 0x6720fac7c30b05) (w 0x25c2e2419d840e 0x86c23f8631132a 0x83625a858b0712 0x2141f8893d038d))) (q (q (w 0x1bbc35a82e50766 0x174c2be80f70666 0xe8c11a82f706de 0x164416184b5041a) (w 0xb6c18b821b006a 0x8360c2803505e2 0xd4e45d82070f25 0x201c406823b0dc5)) (q (w 0x190a1d4c2c30d96 0xd4e042809706a6 0x11cc45d83a90c85 0xe243ca82e504e6) (w 0x1a64489857d0dde 0xd4c16184b50b16 0x614106862f062e 0xd42c882f105b6)))) (q (q (q (w 0x8360bc8756830b 0xf041df80230fd5 0x61428d83168047 0xd42c882f105b6) (w 0x11342578734806b 0x72c0d38704830b 0x3321a9c7ad038a 0xfe44a343a98faa)) (q (w 0x19dc18a867087c7 0xfac1e143ff80f2 0x24ca1e1c0790cee 0x5f409a804b081a) (w 0x5f60a781530312 0x47c097881b0ce9 0x143a0a7c14f02fa 0x5f601c80590c2a))) (q (q (w 0x19dc35980f7029d 0xf0c2ed873f00f2 0x1f242b786bd0aea 0x189c1a0817d0586) (w 0xe843ed414f806a 0x1f242ba85b3029e 0xb0c31383ff0682 0x53e01a87df0ce6)) (q (w 0x5f61f5850b0ce9 0x34a1e1c03309f1 0xd9413540d381ee 0x2414338435986b2) (w 0x19e433987df02fa 0xb0c01a80790cee 0x1af42cd824e82fb 0x15e42b786ef09ea))))) (q (q (q (q (w 0x53c0be83410f92 0xd433c82c30ce6 0x10341f18420829f 0xe3433a83751132) (w 0x176c2cd89390256 0x15d437786bd0aba 0x19dc16182e10ade 0x4ae159834100f2)) (q (w 0x5f633a834104c1 0x10341f8888f0841 0x84c0be8899112a 0x19c41a082b30256) (w 0x53c33c8627062a 0x4ae03c80350cee 0xd403c851b0ced 0x4ac0638317029e))) (q (q (w 0xb82095c2f105b6 0x5bc280414f8f32 0xb0c33987df0746 0x157428d85ab0cea) (w 0xbdc2be857f0d6a 0xb0c25a858b0b56 0x1e401a86770256 0x19d415986f082df)) (q (w 0x4ac3ef84af0b16 0x5bc33880790cee 0x103441c416f806a 0xb820bec899112a) (w 0xfb4399424f909a 0x1e433b812b02de 0x86c2b94035806a 0x10ac14684228257)))) (q (q (q (w 0x74c178831882df 0x1e401a86e705b6 0x216c0664035826e 0xa36114876884c3) (w 0x168201ac0350c99 0x6721f1c41308a6 0x86c0a7419d816e 0xd5c1b1826a829f)) (q (w 0x15f4377884687ff 0x86c161891306de 0x6c41db436f8746 0x1bbc35a856305ca) (w 0x8dc04889b88363 0xbdc17283b3136a 0x1af437f85b10bb6 0x41430086070c12))) (q (q (w 0x86c30b86e906de 0xb0c1f981450696 0x26d411b899886df 0x1af439785d705ee) (w 0x2942d685b50d6a 0x10b445083b30122 0x86c0a2834b06de 0x5160f683f30586)) (q (w 0xf4065436f806a 0x120c0148758876f 0x94c12b82a50836 0x7b4291848b05be) (w 0x15f436186ef046a 0xb0c489857f0aba 0x10fe446821c8837 0x1bbc2df888d0905)))))) (q (q (q (q (q (w 0x15f42bf842d024e 0x8d4489841b0f12 0x10fa238c1a10586 0x10b423781270b7e) (w 0x106c23887890afe 0x68416182351226 0x1c8431d441b8122 0xa8441b81b4887f)) (q (w 0x160c2be853b0a62 0x269a238c1a103da 0x14bc35e84f30e5e 0x120e04e86bb0a4e) (w 0x1642268c0190e39 0x142e25b85018966 0x51601a81450d21 0x1c421b7c36f0ca9))) (q (q (w 0xdbc32d450f9272 0x145635f825286df 0x243a280c5010ca5 0x106c32b451b85b2) (w 0xd41a081ed0306 0x158e08f81ce8837 0x8b421f85170a6a 0xeac23882f7133e)) (q (w 0x29420d81a103da 0x4dc16181830122 0x14041a0803503da 0xdbe32d836f0a16) (w 0x1c4221fc8d101dd 0xb92238c34b0676 0x1bcc35243af875e 0x84c44b45018566)))) (q (q (q (w 0x1c24311450b8842 0xd40f684828ae7 0x512241c65b0ae6 0x11aa0a2c54b0756) (w 0x18b41f681d7089a 0xfb423545738d22 0x51420d85728b43 0x162a0a2c36f0b22)) (q (w 0xb6c18b841b83ae 0xdbc2c8814505e2 0xdbe42886ba828b 0xd40f68145013a) (w 0x250a0a2c65b0906 0x113c27c44838a12 0x15ce4a9810889f3 0x1e2227ec4fd09b5))) (q (q (w 0x9d22d5c127047e 0x12bc2c8427586ce 0xc5434945c5828a 0x137a2e9c1d70b16) (w 0x94c17085e38556 0x93a2b7c56f0aae 0x1bbc35a81b108da 0x93e10084988363)) (q (w 0x1e722e9c5d30c45 0x1e944818373081a 0x86c0d8857d0b76 0x8d422682c30746) (w 0xc542d086908c03 0x1804311844d03ae 0x162c32b45d38ba6 0xe2416d831703ae))))) (q (q (q (q (w 0x5142c885c50ba6 0x19522c5c2f1006a 0xc5c22681d70b42 0x174c1c4858b0c02) (w 0x17142c88035028a 0xe522c5c2db05e2 0x227a2d0c4210fee 0xd42c5895106e6)) (q (w 0xd62e28591028a 0x5161d1821b0361 0x6c631283150cc5 0x162e07f821b0e4d) (w 0x173a1e6c4350799 0xa7e23984a5053e 0x10341b989491039 0x8d423984a50b9e))) (q (q (w 0x17164838870894b 0x1caa2e9c5db1265 0x1aba2c5c58b086a 0x59c2b941f583ea) (w 0x3fc10d858a8c03 0xcb6196826a8b17 0x1fea305c4030929 0x273c1e0401d803a)) (q (w 0x139435d4615877a 0xd7424c44e58fd2 0x189e1cc87028c2f 0x46a1c7c375071d) (w 0x5b41df463b800e 0x3fc2bb416d804a 0x1c0424c83f10666 0x79c456457788e6)))) (q (q (q (w 0x19d62b6878e8ce7 0x1dc037817f0335 0x66e28c86ac82ff 0xdb6201836d0929) (w 0xcb621e832d0931 0x8440f388bf053e 0x1b4234bc44d08e6 0x14c437786730e8a)) (q (w 0x14ba356c5e10bae 0x125433983330dfa 0x1ab421583f10e02 0x19ce159819308e6) (w 0xe32356c0070b89 0x166c4e489391186 0x15dc0f3856d0ab2 0x15b615982c30436))) (q (q (w 0x195235fc40d0f41 0x24e4461456d8ada 0x1bd41c682df1392 0x23642ec85df0eba) (w 0xacc2b68899081a 0x1a9416f85148adb 0xacc1618501046a 0x1456339856d0cae)) (q (w 0x14542b6c373117d 0x9ac10086168a2b 0x19ce20787108c2f 0x195228ac5150c95) (w 0x185a2c5c2c30b16 0x1054209847306da 0x185e1f383a71106 0xbcc1f8824b0849))))))) (q (q (q (q (q (q (w 0x84c35e85db112a 0x22bc45885270a5a 0xb0c32081eb0342 0xe64305826a8497) (w 0x185c12585cf06fa 0xe9c441840d0826 0x64c227858b07ce 0x10543d0424b88e6)) (q (w 0x1a442bb82010733 0x188a293c44f0586 0x274293852d862a 0x93418a86408a4f) (w 0x149e05185270aef 0x28c29386170aed 0x92e2b685150496 0x165401f81250279))) (q (q (w 0x1b44199849903ce 0x146429886ef136e 0xbca293c5830afa 0x1a4c11a85270ada) (w 0xbca2bbc2c308e6 0x1b2c31882350a4e 0x15b423981930586 0x149e0c98577062a)) (q (w 0x1094152821d0add 0xf4c24a812507e2 0x9ac206831f06ba 0x1a441b6829f0f42) (w 0x1af40a285bf0bb6 0x11fc161857d0afe 0x8d40c9844d08e6 0x28c16186931226)))) (q (q (q (w 0xa7c4d741258122 0x97c1b6844d117e 0xb0c352857d028a 0xdcc466414588e6) (w 0x2742398631028a 0x149c0928315024a 0x92c29380a30c6e 0x15b44a840a38a2a)) (q (w 0x49418a8624824b 0x28e05185150cc6 0x130a092c2290c29 0x22ba03dc40500f6) (w 0xcac06b41458342 0x87635b897281af 0x2362051c4af0145 0x12bc2ba85db0d7e))) (q (q (w 0x28c326424b889a 0x97e1cc82748147 0x6d213ac6f90421 0x64c14e431f81f2) (w 0xd7601f813c8657 0xe041be836d04d5 0x73600181cc8733 0x8aa1e9c2070e25)) (q (w 0x126c22482ef0776 0x72c1b581c5088a 0x5da115c2070182 0xdcc2e74177905e) (w 0x12bc227804d03ea 0x259c32a41f58c46 0x194c16182b30496 0x189a0fac1f5062a))))) (q (q (q (q (w 0x105418b84e901da 0xe9c399888303aa 0xb6c0fa824b87ce 0x159431c41f585e2) (w 0x18940ea819d0362 0x259c2bc84f50192 0x67625782c30436 0x7d40ce824b0cc9)) (q (w 0x67605182f105b6 0x12bc22682c30949 0xd40ce864b0cae 0x6c613e8494833b) (w 0xf420cec19d0b21 0xcc427541f590c2 0x5ac117851c8497 0x1a943d2893312e6))) (q (q (w 0x152435e85db0422 0xe542d285990b3e 0x9f615981930586 0xeee3a584350f11) (w 0x192c45f837304f9 0x104c441427d8cb2 0x194a1e8c3a707ce 0xc542b4427d84fa)) (q (w 0x67405184731176 0x743bb40a384fa 0x81c1b388b501de 0x28e0518658803b) (w 0x1b0435e84ef0751 0x28a0cec53f0a86 0x572051c079006a 0x6e213ec0ed08ee)))) (q (q (q (w 0x20120d1c1a310a2 0x217a0dcc04d01fe 0xda41354367845a 0x1aac06443a986b6) (w 0x11160268832884b 0x11260b481610855 0x89a23bc3730f35 0x1d22113c3a7022a)) (q (w 0x245c2b3449583de 0x129617a85d10592 0x22b43ea816712fd 0x14c435e81cf0196) (w 0x17dc2f5853b09ea 0x14560d0871908be 0x28c32c830f0c9d 0x8dc13982548a4f))) (q (q (w 0x14241548129072e 0xdd41bb82d50e22 0x7a40b981ba84ab 0x1f5412a85d082e7) (w 0xb5428481290002 0x6840e783c702e6 0x151c2d282558ca6 0x1c8436086bd0aba)) (q (w 0x13ac27884f309ea 0x149c09b80c909da 0x11dc2e7456f9096 0x32427a85a5095e) (w 0x19b4227830f0ce2 0x28c425856f0cee 0x64c0dc867e8adf 0xc3c449865f07ce)))))) (q (q (q (q (q (w 0x11cc4dd41b9896a 0x9540c9832b0566 0x157435e84ed0e42 0x13cc2a384f10bb6) (w 0x13ac36084f50b4a 0x19640dc86530192 0x28c425856f03b2 0x12bc2a386968373)) (q (w 0x19dc0c980c909e6 0x15bc0dc865d1096 0xb417c41b98c46 0x14240e64255839e) (w 0x93a195c2d502ea 0x6cc09f424f86d6 0x4fe14a813e8367 0x88a2b7c22504d5))) (q (q (w 0x3e441b45778a9a 0x64428f458381fe 0x13d40f38211019a 0x12c42fb84990a92) (w 0x190422f847306be 0x10544a6451f8c8e 0x160e0d085828b17 0xc6c22984b104bd)) (q (w 0x26404a82f10a3e 0xbc418c81b90112 0x36e06d826a84bf 0x147e1c482f10635) (w 0x97a2c8c7d51259 0x14640d9425f8a3e 0x99c1c341b38a92 0x1054127438784ca)))) (q (q (q (w 0x169c23984af1132 0xdac2e78653070e 0xc3c23984af0c6e 0x113c0dc809505e2) (w 0x6e6051864f04be 0xb2417a424f8c9a 0x12e427180a884bf 0x165616582f489c7)) (q (w 0x1c422dfc23705f1 0xddc1ba860b868e 0x221429e839702c2 0x14c40d081eb036a) (w 0x117c2fa86f50bee 0x93c31146178566 0xacc0c98274849f 0x169c1c385ce84eb))) (q (q (w 0x64c0ca8612870f 0x169e188824e832b 0x22b2309c3f10e45 0x1362312c0c90efe) (w 0x48c3c34095812a 0x112e167844a89b3 0x6841e7849712c9 0x125e2998258879f)) (q (w 0x2560d081eb0129 0x1e240e7843303e9 0x14ce2b183e083eb 0x7d61dd843703e9) (w 0x7d21ddc1231035 0x8d40fa45638246 0x9b425d46278246 0x20443ec426d8bd6))))) (q (q (q (w 0xea4226829e8cbb 0x19b604280ca8753 0x9aa1c0c38107c5 0xdcc17c43e38806) (w 0x9b62f5826d0d7a 0xe5a338c495126d 0x212a1a3c2a9068e 0x165427146978126)) (q (w 0x8440c8874889c7 0xd5649783548d4b 0x22d445b46ab908a 0x8ec36d46b786d6) (w 0x1bd448046cb881e 0x117c2f985db0bea 0x1b4632582b308e6 0x176c46981e71041))) (q (q (w 0x117c2fa86f50be6 0xa9c1ca46e38326 0x1bc611a84108dcf 0x138424ac4950d49) (w 0x129611784a48de7 0x79c19384dd0d49 0x1adc082896d122e 0x97435583550172)) (q (w 0x185c15c83970c6e 0x11fc32a84730566 0x31c36881370146 0x1524442837506ee) (w 0x1f042f686b50bee 0x17cc2ed85f50dea 0xb988c6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(14,626466576951970530033482834068),(16,633901773084911518939671339176),(17,8560320698774942154901),(18,71335183677961894102401192),(25,9076843046387410083975),(26,11342110805),(27,9076870068535266394247),(29,153934379556871),(33,1261054627659587589),(36,563005484462972945),(37,9187550532977523703905),(42,216195324652494868),(45,8560320698774472663204),(46,16711360596),(49,544759511306622050728527675525),(50,6789217066326187810969),(53,23689920560),(56,562996686222671901),(60,8120885333),(61,77380587552798587014054061),(63,436899746759016496),(64,12081062043),(73,1823973793681547270),(74,3557007385),(81,16979255381),(83,77380587507737848708366484),(85,563016480653590596),(86,1540298698834763846),(89,562996688168853533),(90,8389361709),(92,626466576509122545632135536693),(97,563005485268828220),(104,70126220762169095992148113),(105,8560118005450527793189),(106,1376305),(107,155037515087899),(108,1477236208819634246),(109,75566055071188231870718099),(111,9445872513898734067886),(113,1387164214124494893),(118,139100905971886),(133,10773389486384832880644),(142,224306882363473),(146,5132024103121443089840328007811204),(149,563005484933226578),(157,55617266090229097342738524),(159,216195324518277128),(162,169330495365149),(167,3984951637365872042066),(170,1603350193599184932),(177,1711543788650594349),(182,71335183677961894102442152),(183,202317387915312),(185,1441321209106374676),(186,222652312633348),(187,1153060607123431581),(189,8744747577974843482260),(190,111230362923552012587769936),(191,62870489056614781230874760),(193,4612100396326377136148),(194,1139547610493132969),(195,16040902799),(197,1333121018059104264),(199,66524480380945),(202,11275468849),(205,1950114167545733158),(206,176477454934023),(209,238710573137821715),(213,32644723813277031559643172),(216,9445872513899808006341),(217,15975119085003753037832),(220,76473081297118850762317849),(224,563005485268770898),(225,27203967239144241109311494),(230,1396277519539568659),(239,1135011022027194523),(240,32988570263560),(241,216055242866692),(250,56630687875110),(256,139100905914525),(258,3449129),(260,224851335888900),(261,75264709141079201391853767),(262,138554371514557),(270,196270073970729),(272,13134536697925339521029),(275,8560329707623531487365),(277,1139527816062607517),(293,18858000422),(294,810733705034899477),(295,1139537711398584407),(296,13134568224771730079753),(298,12618969113984703545351),(303,188022797328471),(304,43985028718600),(305,224306412503116),(310,1697997803919958086),(314,53332622671913),(318,9445872497403442348204),(326,76170886956420412948971652),(330,19931537416),(332,2751774745),(334,32988570263572),(335,140754468913359),(336,15385147558008279416877),(343,8412530502476195242009),(344,1585335794821341201),(346,193520556802065),(347,24696963089),(358,8117535783463230546077),(360,109413085282471),(362,3244076),(363,4612231000717047078932),(374,8560320698775009263765),(381,436899743067701256),(399,11363464594523139973161),(402,15237452008780970213426),(404,1040457421158785193),(405,122415176676698257793007620),(406,77380587633874375221559484),(408,27716370470),(419,193520556679197),(424,29017651170518961356374044),(425,6789217066326523355284),(428,123709890871453),(430,1333091880732508167),(435,180333263233032),(438,9445872513899338244253),(439,382838957232300052),(440,32988570394649),(448,139103724904655),(451,633901773896685373766120472790),(455,12986944727639021772880),(457,1873550777609060432),(460,77380587633863380239638685),(466,1319623416538112078),(468,1153060609539678421),(470,1842018978516606982),(471,102762421355449467036540948),(475,153933305774087),(477,1612345298226176041),(481,5050929127934815293999836757803145),(484,3350577),(486,1612349146650951731),(487,762648444787428043440544718889),(488,136904701681871),(489,1139511872942481555),(490,563005482785480745),(491,1333091880732508185),(492,1612349146651058246),(495,1071984270166769830),(497,1139541013222342862),(511,139103322218702),(516,180326282944580),(525,1153058409308037273),(526,11363649242107861958661),(530,23689633812),(540,1896082519909613618),(541,17181819102),(542,139104932700348),(543,76171071383307859187179668),(546,66523205148692),(548,202315508588581),(549,9224480046622621474994),(555,8560329705974398263431),(568,563001086416896044),(571,23624147041),(577,1328615222764298316),(580,114861087508179586625601596),(586,27114602525),(587,43985162936328),(591,1157556511042060466),(592,114861087508179586625536036),(593,1153058960070008927),(594,107607015973563659132133380),(596,1135032458745126981),(597,15237379927543069704211),(604,213856219611140),(605,1860047126156468294),(606,3186732),(607,3219500),(608,1139542110049312935),(609,9335097462319832473764),(610,213861052039244),(611,216060075294796),(612,53332622893126),(613,76171514145718916993065096),(614,828761849185280148),(615,15385147558008749203476),(616,126033652911562739270451205),(617,8560320698774472466596),(618,28790497372),(619,176478864670768),(620,1860043277261791273),(623,37480242601799905253621788),(624,222657145061452),(625,6936816843473492692218193844944900),(626,762659319474357767117593583620),(627,762659319474213650280250245124),(628,139103724904670),(631,3449113),(633,3514649),(634,3547417),(635,3318043),(636,75264155684703894810968198),(638,2400521),(639,3252517),(640,3800466180031243804754),(642,3350821),(644,3252519),(645,111230362923552006816268357),(647,99135496282121692298903596),(649,959382182505381981),(650,36573769570975876607320084),(651,1121523316177813670),(652,3547433),(653,5071218964876397398796687138766994),(654,61029741084716),(655,136349643186263),(656,224307217989731),(657,1711436586065690677),(658,3350572),(659,139103321391191),(660,436900846740570182),(661,27917492244),(662,16711950360),(664,3547445),(665,93700827863180148450312242),(669,3547447),(670,8120664112),(676,3547457),(677,563005485268787285),(679,3252549),(680,3318085),(685,3023177),(686,3481929),(687,2941257),(689,56630687875113),(690,454916894383292445),(691,217709342736460),(692,85772108210197),(693,3318111),(694,16980582495),(695,1031444175731146949),(696,8523413684433733386406),(697,450384154677518340),(699,14315123807345938309124),(701,140753999085795),(704,129669839200694831606341652),(705,11437220039022644183044),(706,1783494178157273166),(707,8264843990133075779605),(708,756690507694317608),(709,140754267463855),(712,6937351638104046534567693593419780),(713,93089501958330262447243268),(714,188022797295635),(715,7708182310782904276803149391126610),(720,495455339148984400),(721,15101321420),(723,9335092956520309489751),(724,66524480446484),(725,463918595878305799),(727,15385147562959034818628),(728,3449189),(729,3481957),(732,3800484181232660586504),(734,4058770141607283261478),(735,188022797295623),(738,609138741206458775317888958598),(739,37480722248671019093557292),(743,140754468913374),(744,1788117074863382532),(745,233653603672112),(749,3481969),(750,9334881263145278742681),(753,37480242601799905454964764),(754,8120967260),(755,933473288400235091706553958470),(756,3136320334185749331972),(759,563017031751532604),(760,12544240884268098887705),(764,193520556744733),(765,180326417072136),(766,3579051200253008257049),(767,68725986926652),(768,450393500526354436),(769,176478126571600),(770,414377899525873684),(773,3579087234548256571421),(775,3394583752915957219336),(777,1031448570488528965),(778,626467786025566774630070681732),(783,15385147562958699274317),(786,32988905807892),(787,6912925737),(797,810742502202318983),(814,1955580074336985489428),(822,153941627314184),(824,222122823983133),(825,499956189527375916),(826,3726548580652896616489),(843,1824024371484893190),(849,14021128846212858519629),(850,27114602556),(851,12618036870511105556559),(852,1261037034399662085),(854,609138741206458775317888958597),(855,188022797295701),(856,114860497212369227316109380),(857,563005485268770852),(858,3416421),(860,423386198426460168),(861,1387155418501259289),(862,3383639),(863,140754468913263),(864,3383607),(865,3416445),(866,1589839396126556220),(867,37783433354953239219109968),(868,2793753),(869,1612345298226176079),(870,188022797295667),(871,139104932954332),(872,139099496194145),(873,13135613059885548470292),(874,1400667318572490772),(875,4612235518062315143248),(876,11363464594523139842073),(877,1612349146651205702),(878,70126147164364328347664516),(879,21475328017),(880,427891448395448396),(881,1139548152799174697),(882,436900847076204631),(883,193520556818511),(884,1711436586065633340),(885,1121523315976298665),(886,1603336998386032676),(887,3416405),(888,1648378492352053319),(889,1441201364016922653),(890,3514721),(891,2892097),(893,2629941),(896,139104932954300),(897,139103322210492),(899,169328347742228),(901,3023207),(902,196270073970736),(903,66526963794000),(904,49483258363948),(906,436899746759081992),(907,2531449),(908,66524010545172),(909,37782510945685361694113852),(911,1153060607526084765),(912,3416373),(914,2793781),(917,30528992889958886600376340),(918,3579082728199984545812),(919,3514709),(921,139104932921528),(922,9445854497302006636713),(923,1153060607593250925),(924,3449209),(925,15053002578593220976646),(926,27112480821),(927,3383655),(929,9335052421375286984858),(931,137454927200471),(932,3309612),(935,1612476689999912967),(936,21475328041),(937,21476286524),(938,10920927384338228887560),(941,175930249445405),(942,3449161),(943,436899746759098436),(944,21542740060),(945,1153060609338491102),(948,9298203974172413624516),(949,76171071437359852419358856),(950,1878069772278267964),(951,4612235510914415722556),(952,3984951637364395507720),(953,169328817643556),(954,178676679950412),(956,2793801),(957,99517816225964),(958,9335097462319832735908),(959,2531609),(960,5497566633712541106244),(961,1603340847750471748),(962,13909331475868269846596),(965,3579091739247999860806),(968,11363577184513824161817),(970,463921344993206292),(975,9076838540034976899143),(977,1387177408264028180),(979,23623114844),(981,544961945942654984),(982,103915996954781),(983,4612235510914550038588),(984,1585447395251576900),(985,16845750444),(987,162730472685576),(990,208915598884909),(991,1711436586065240109),(992,3514697),(995,193520556818449),(996,1531279404817883218),(998,3121493),(999,563003285439946777),(1000,218254266122244),(1001,1531277205727518788),(1002,1540401502701559815),(1003,846777897162416149),(1004,153934379556884),(1005,1603350193599430724),(1006,1477219165248233497),(1008,1035945576267300947),(1009,1022420481855627428),(1010,1040433780048076967),(1011,436887649513578516),(1012,1387155418031357977),(1014,1044962122311188646),(1015,139104932839639),(1016,180333128056840),(1017,1711436584052219964),(1018,15385147558010427047996),(1020,486442092244631600),(1022,454916894853079110),(1023,12544222866021097775172),(1024,2810165),(1025,3481897),(1027,391859901523238932),(1028,180324470497288),(1031,1022418282630906004),(1033,153933305774085),(1034,1135011021691650204),(1035,20804182054),(1036,1387176309222187044),(1039,1603350193599430733),(1041,13209454080476299665487),(1042,1612345298024710185),(1043,1612345298226036777),(1044,29058474009),(1045,14021056788617746849869),(1048,911213333151293993680575471624),(1049,66522131365896),(1050,12101519022650443505689),(1053,193520556744781),(1054,18790817817),(1055,25300246536),(1056,8120377352),(1057,1603340847884836932),(1058,1603336998922854436),(1060,13134536697925876686916),(1061,8120377364),(1063,2269228),(1066,23689633800),(1067,114859316620739711664037924),(1068,1531292598890307652),(1073,126039851868826056583192644),(1074,1657393389127729200),(1075,436900846270357512),(1076,1585335794821480477),(1077,1130504673687797908),(1078,1878060425020194884),(1079,1711436585126035547),(1080,74357498236005667501834374),(1082,812187196989031197201966596121),(1083,170431214927879),(1084,1612345298024800335),(1085,1711498158918041660),(1086,881501563282706316697627066372),(1087,3407993),(1088,563016480049487932),(1089,1121527164670107874),(1090,8120967262),(1092,1477236208819552264),(1093,59380138213393),(1094,196819494387791),(1096,495449291499372592),(1097,1153058409375654072),(1098,1121526065091354820),(1100,1121527164602982497),(1101,1153058409308528824),(1102,1603350193733673028),(1105,1531279404817883156),(1106,1603340847884836900),(1107,68725987041367),(1108,8120582182),(1109,9224480049372071608498),(1110,169328817643540),(1115,9335178530960543547549),(1119,16980582622),(1120,30528992813381748808515604),(1122,107599010185718710017753149),(1123,71637304344289428509073540),(1124,391858252256149512),(1125,18790686737),(1127,1387190602873348146),(1128,16913375373),(1129,8120664105),(1131,138554371571901),(1132,202317522141225),(1133,1711436585126035509),(1134,636377653938286083874718392489),(1135,1062977070777794597),(1137,68727597342761),(1138,188022327394323),(1139,188023401275411),(1140,9445746396615687798879),(1141,8301958157414907936913),(1142,1071984270166999238),(1143,1837528577726980174),(1145,15385147560759206117436),(1146,1697904893777821703),(1148,1603336999258464292),(1149,950360688592978068),(1150,9335097462319832539309),(1151,136351858229289),(1154,136904768757944),(1157,432397797070323788),(1158,544968543817842724),(1159,9224493560170953719986),(1160,1878069770868924493),(1161,188023401275474),(1162,1603336999258398788),(1163,195719848419405),(1164,20804059155),(1167,14315123789751604518916),(1168,1044962120431952038),(1169,911161349673182041492402323532),(1171,117106042126360),(1173,136894969708568),(1174,3763315956463528099844),(1176,6247229764068414440926157362839558),(1177,202317522280496),(1178,139103053660317),(1183,954848886466486293),(1184,71939646596761015184359593),(1185,1783478785128718412),(1189,1477237308465479748),(1191,102762089250996398223433765),(1193,2400300),(1194,1711436585126027349),(1196,1333091880732491801),(1198,15384967400829514850329),(1199,3984951637365066612804),(1200,59930162446414),(1202,11363649245956354228265),(1203,1531279404348096532),(1204,15385039467769401614361),(1205,1531292599561445461),(1206,1585447395251560456),(1207,1477224662806372377),(1208,198180926210064388),(1209,202317387923497),(1210,1711436585126060123),(1211,1837662170403053662),(1212,1657385141380980781),(1213,202317522141229),(1214,1787968085936906244),(1215,459391353932275718),(1217,175930249486377),(1219,3579096240098244132908),(1220,1531274456545263621),(1221,14647097629632178044934),(1222,202316515500080),(1223,139104731537630),(1231,188022327492615),(1232,25300377625),(1233,8120508441),(1237,1837518131829506119),(1238,66526158168089),(1241,1333091880732368901),(1242,202317387915335),(1250,14020088496555383365692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751906,get4 s2751906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18dc12ec3470de5 0xae632681d10456 0x15242fa86f50172 0xddc1ba84630bee) (w 0x88a05cc6d1110a 0x88e12c82530026 0x153c2e589230de2 0xdd41bb8943098e)) (q (w 0xfa43f643278566 0x73c32b811f074e 0x9cc129822d046a 0xeac19382b3072e) (w 0x17cc2ed80a308fe 0x14ec2fa87c10dea 0x2e40d0845d0bee 0xae205cc6d1110a))) (q (q (w 0x17dc2fa85490dea 0xddc36880b908c6 0x250a05cc88506ea 0x78a15cc2230a9e) (w 0xc9e02784db11ca 0xc9a1aac22d0a65 0x1d3c12982590026 0x1cf43524327846a)) (q (w 0x22410444dd89c2 0x116428f45338132 0x9e41de40b98172 0x33213cc2bf04f6) (w 0x13d435e81cf0b22 0x2242fb85eb0a76 0x68428a845f0132 0x2e605c865284f7)))) (q (q (q (w 0x12c411a826d08bd 0x24c24a426d8172 0xc4431142bf8192 0x8640228256892b) (w 0xde4485858d03c6 0x12ec17c82c90526 0x8d439f874f05ee 0x204a10cc6bd11ce)) (q (w 0x141c28681e30126 0x9b6136865686f3 0x9b2252c4a505f1 0x5d228ac0b90b4e) (w 0x3b228fc0931026 0x1c0c23984b10b16 0x145405c835f04da 0x6060c0814c8173))) (q (q (w 0x170c2988473079d 0x19a434f86770776 0xc4c136c0b90d36 0x48c0cd85c2879f) (w 0x19a434f86770776 0xf3c0cdc4af0d36 0x87445243cf8172 0x15240ba8670843b)) (q (w 0x7641f787328a2b 0x2e40cd83cf04da 0x19c448c81748337 0x11c01f85490a76) (w 0x48c1dd85b90b86 0x19a434d82350326 0x9b60bb80b90c8e 0x198c159856d0a51))))) (q (q (q (q (w 0x66c1368563046a 0xec44b9426d846a 0x1f042ea813904a6 0x170c2e0873f0a32) (w 0x64c11a81230776 0x1a5434d86690566 0x9b613684af0172 0x13cc10b85470de5)) (q (w 0x334130837706ea 0x18c402682b310ce 0x66c0bb83130c8a 0x1a6434980b90d3e) (w 0x1a7c257826d0cce 0xafa0cdc0b904da 0x1a7a130c53f09d6 0xc3c05c86690c4e))) (q (q (w 0x2e432c419b8336 0x64c41885fa84db 0x176c2ae88030566 0xea423983868763) (w 0x66c136844f05e2 0x84437d89648753 0x12bc1d443bb83d6 0xf3e18783a984da)) (q (w 0x64c1b841db83b6 0x18cc0ed802103ce 0xea41af819b049e 0xc441e780b90cd2) (w 0x861d484b10752 0x1caa0cdc21b0b5d 0x3fc10d88c1086e 0xd7e1f8852283b7)))) (q (q (q (w 0x30a1d4c1930775 0xfcc21143bb8692 0x2644b881ce879f 0xf6a1f7c1a10112) (w 0x1602168c3dd05a2 0x8422b1c4f30e5e 0x86c42144d789ae 0x162e02688548b03)) (q (w 0x90e209824311d9 0x1636066800f0191 0x49e093823f03e9 0x263a0fac16305a9) (w 0x126a11fc45506fe 0xf9c1ed449b88e6 0xc7a2c8c44f074e 0xcdc131431f83ee))) (q (q (w 0x14942e484008b4f 0x106e257841a8803 0x13222d7c3e70781 0x128c17c44c9846a) (w 0x1daa251c6bd0976 0xd7c1e244bb8036 0x6ec0db80f70862 0x7b4486435f83da)) (q (w 0x170615786608b73 0x76e0ed843312cd 0x94a2e1c2250815 0x185e43c85c98462) (w 0xb8a319c0911315 0x66c1c94647858e 0x76a0cdc2b30682 0xfe435841db813a)))))) (q (q (q (q (q (w 0x3141804393842a 0x199e40082f6818b 0x3fc0ed87250fd1 0x181c2d8858083b7) (w 0x181e09183d68b63 0xb5e1a7888105ad 0xeca334c2df0919 0xcec24546778e6e)) (q (w 0x1a940f887488d2b 0xc7622c831c8d3f 0xe4a355c3f9090d 0x26c0ba43938696) (w 0x40c40c46b78116 0x1fe2368c7bf03ee 0x1322061c0c3041e 0xec4278456d8ada))) (q (q (w 0x1b244b343b1819a 0x17aa378c2c30fb2 0xe242fa87c10432 0xe3e159838e8df3) (w 0x112a37dc42f05ed 0x1de44a5444b88f2 0x53a37ec2c305c2 0x53e243842f085a)) (q (w 0x1aea243c08903c5 0x215a333c2c30cce 0x165237fc7210d86 0x68a241c1cd0906) (w 0xb8207fc08901fe 0x68e37786b50dda 0xb861bb822f0d71 0xaa42cac345072d)))) (q (q (q (w 0x48c1d181aa8ddb 0x64c026813e8357 0x1c1609188168e07 0x33232ec1a10cb9) (w 0x1dca384c7730efe 0x64c09c471381ee 0xddc15185288273 0x1c7621886e88a53)) (q (w 0x16cc2988609036a 0x1c8e1f988a50b6e 0xa5602682950ea9 0x5ae0b581650a79) (w 0x1232392c03d1081 0x16e20fdc1fb07f6 0x77c07745b98342 0x10cc33b40eb81d6))) (q (q (w 0x1ad44ae82e503ce 0xa942f140ef8dde 0x16be1d385ae83bf 0x16422f1c42d1189) (w 0x82e1d3844d0416 0x18a2c8c58b0729 0x21b2031c26706ca 0x108436b85d7085a)) (q (w 0x1bd42da436587e6 0x156e2ad89728cef 0x12ea12bc23904ad 0x4541df83c104fe) (w 0x12ee362838c822b 0x15ee226857b0095 0x10dc01d81210495 0x6360c6842a8497))))) (q (q (q (q (w 0x1f42212c425072d 0x1c42362c045007a 0x1bdc36f46a78d4e 0x1bde10a87fe8daf) (w 0x12b2393c479094d 0x122217fc2fd05fe 0x8a2244c6b50d86 0x259a00fc01f0502)) (q (w 0x1bbc10d83f30f06 0xa9438847298d6a 0x121a398c96f0e57 0x1edc33044878132) (w 0x104c225826a8e6f 0x2c405f800c8897 0x197c05186608e7b 0xef62b783bc8e83))) (q (q (w 0x19bc34780710c7d 0x231c2d740718cf6 0xf9c1d3856f077a 0xa1414088948adf) (w 0x86c3c284628503 0x12341388710850b 0x14ec3ea427182c6 0x1d162f586bd0bee)) (q (w 0x73a105c3e70415 0xb1c4b341298252 0x13ec28184b90d6e 0xb9225cc03d008a) (w 0x155426383ad058a 0x26c3e8474b8aa6 0x89a3a6c5850116 0x24031422787d2)))) (q (q (q (w 0x18e11785288013 0x3ba0d1c21b0345 0x27433c40ef813a 0xfc446f45298c6a) (w 0x84c16f88db0dfe 0x3aa16fc1ed0d86 0x17b20bdc8d102f6 0x44c36e46798fea)) (q (w 0x205236ec3a70652 0xc84245474f82ae 0xeb4064475588de 0xed23abc0cd007a) (w 0x7e436c43b582c2 0xbd414787108db3 0x9aa3acc6bd05ee 0x2e43404765857a))) (q (q (w 0xaec3b247678146 0x1d9620084208577 0x1e9a355c2730d55 0x1b1412b458b8b16) (w 0xb1c30b85670bd2 0xb0c4b34257858a 0x1dde04e89668ed7 0x1eca2adc55b1069)) (q (w 0x1d2c1204779882a 0x1bbc35a86d28e97 0x1e0e4ac85110da7 0x21c23c2c1e912a5) (w 0x43c0754787848e 0x5ec44a83bf003e 0xd54403410f874e 0x1bd42fc43558daa))))))) (q (q (q (q (q (q (w 0x14522fcc45b0bea 0xe5c38a85a5007e 0x259c13b85e88a2b 0x32a36ac21b05ce) (w 0x1e26026872909da 0xa24110c2210bd1 0x20d43ee84330496 0x1bbc35a855d12ce)) (q (w 0x183c27684f1069a 0x92e026821b019e 0x1f0410d83930e61 0x1cbc4b585b30c12) (w 0x202430c47318b6a 0x1584343801d01ea 0x19bc31f8829055e 0x4dc042809d012e))) (q (q (w 0x1e36026821b0756 0xb1414482ad09bd 0x15744b388350fba 0x183c27684f10dde) (w 0xe24026821b019e 0xab634780e10f1a 0x404144826f0bd1 0x20d43ee896705ce)) (q (w 0x64c2b085790f06 0x7439e80271052 0x19bc156861901ea 0x86c1d5813703b6) (w 0x18fa00ec68f0f1a 0xabc343801d0496 0x19bc1d5868f0f1a 0x76e3c4801d83b6)))) (q (q (q (w 0x886219881f0441 0xe8c11c881f0385 0x9be1d6873a8387 0x73c29b88030e6d) (w 0xb40268137086a 0x15e44b581c304de 0x20d4144801d0b6e 0x76c41485610fba)) (q (w 0x20a42db87db0436 0x165200ec21b003a 0xddc1ba8263023a 0x7c4292411d92ee) (w 0xe8439883b28387 0x47c116840d07ca 0xf5c0c587dd079e 0xfcc28885590bae))) (q (q (w 0x207a0edc04d0326 0xab61f982ab0e1a 0x3dc28b83670b5d 0x81409e8959023e) (w 0x7d21b3c04d0eba 0x324066808b0d8a 0x166c2a484f50d86 0x53a0fac7a70b4a)) (q (w 0x7c414e43b38b62 0xd14270429d8322 0x150c2ce869f0f4e 0xeee0f983ba879f) (w 0x1fe0f9834900fd 0xf962cd842f0ed9 0x103446c83670bb1 0x137e0c982b31132))))) (q (q (q (q (w 0x14de15182310ebd 0xb261ba82c90f15 0x844215816704a1 0xe5a128c19107ee) (w 0x11cc25b45958692 0x9c613883968b63 0x4e00980190f55 0x120a0c6c3fb0319)) (q (w 0x183e10482cb1226 0x41a018c0310269 0x7433d41358972 0x19be12285708973) (w 0x72a34fc4530e4d 0x1a12176c7e305da 0x542b9470d8686 0x1c5e38b86ba8e63))) (q (q (w 0x1cde129879f0851 0xb8a39dc3830e4d 0x54271475d8682 0x18fc03c863c8ebf) (w 0xd041a4863c8edb 0x1d9e3b3868a8f07 0xe9c2d785c3077d 0x922e1c11b07ce)) (q (w 0x102c11483bf0232 0x4c412382650ed2 0xb441ee83db02ae 0x84c38d4025874e) (w 0xf9c36e41198682 0xacc28585fa8263 0xf9c1d3804b081a 0x91e141889482af)))) (q (q (q (w 0x1a1a141c4310a45 0x243a127c24f096a 0x2482168c47d065e 0x1f340a7432f825a) (w 0xec602683b08863 0x6da23ec2130a25 0x10c42f842838506 0x18fa218c3f3069e)) (q (w 0x26aa285c63d0146 0x18c2b34513875a 0x193238dc0890d8a 0xacc03f4769855e) (w 0x18823c4c6430326 0xec63c483b10776 0xfcc35a86c30941 0x96c01f82208943))) (q (q (w 0xfe10d855d0b66 0x1e8a110c82b0e21 0x11c28a47898342 0xd0c2b28715058e) (w 0x6c26540478566 0x1cd436e832911ba 0xca61f383a7089e 0xbb212fc37504bd)) (q (w 0xefc2d7822511ae 0x149408e44cb874e 0x6d410881610a2b 0x1b0439086f50a7e) (w 0x15960f685350a72 0x149429188ef0915 0xddc36186bd0df6 0x1ae427684eb02c2)))))) (q (q (q (q (q (w 0xb4066870903c2 0x15940e7892d0052 0x26404481a103da 0x6bc0dc865a8053) (w 0x4dc0148565818e 0x1e242b24029878e 0xa406484ed0e42 0x13d42d285148053)) (q (w 0x82214ec29d0192 0x123408e83450906 0x1b0435e86c30dea 0x15042a3819d001e) (w 0xfec10881e10a7e 0x4dc1e381f10322 0x7861958748833b 0x1af4066858d0faa))) (q (q (w 0x16942cc853b09ea 0x4dc1e382098a2a 0x196a09bc29d033a 0x193409b83eb030a) (w 0x45409840298052 0x12ea098c3eb074e 0x188a09bc33708de 0xc4c311419d80ba)) (q (w 0xcae3df8710853b 0x1a1c241c0350339 0xc5401a862a8977 0xad201ac4bb033a) (w 0x45225dc1ed0dae 0x11fc0958689074e 0x43c08c8246822b 0x45434483a7051a)))) (q (q (q (w 0x68403883eb0256 0x60c042847f05b6 0xacc1a0864d03da 0x73c0698772821f) (w 0x23cc30685350a62 0x68421782dd0916 0x3c408783410306 0x1c425d861900b2)) (q (w 0xfac32681a103da 0xd0423f81d705b6 0x1864068806480b3 0xeec44580f70c7e) (w 0x4c434483f30d66 0xd0423f81d705b6 0x674241805907d6 0x28c3284035806a))) (q (q (w 0xd420d865a80b3 0xcbc10040358c46 0x11cc2e7849905fa 0x1961f5844f095e) (w 0xf72038c383117d 0x3463f2815d0302 0xd601a830d0c45 0x34e05180210c9d)) (q (w 0x43e31183150ca5 0x4561f9821b0911 0x5fc03b840702d9 0x5b608b84d28233) (w 0x53c149803f0c11 0x86c0cd81c106ca 0xfe159834107e6 0x53e22582670add))))) (q (q (q (q (w 0xe9c23f83130519 0x1dec24f417f87ce 0x16c2d74181882a 0x113c2e2888280b7) (w 0x152406a82108337 0xefc390871281ab 0x109c10883f10a82 0x3542f081950566)) (q (w 0xb0c059863681ab 0x35408c80f10c9e 0xd4326856f03da 0xa041338899081a) (w 0x43c1c4826504f2 0x602059c3a707ce 0x226c18982d902da 0x5fc13380b303aa))) (q (q (w 0x171400580070066 0xe9c3118035089e 0x1954087889907ce 0xfc02e40338ca2) (w 0x188c01a810f0c96 0xd0432740338066 0x188c1868032807f 0x185420181b08067)) (q (w 0x12bc39981d5024a 0x66c32d800708e6 0xd41d383e70626 0x8433f40b38066) (w 0x2cc34e86890146 0x2ce0198035061a 0x10f40d382d104d5 0x23f407680df02ba)))) (q (q (q (w 0x12bc399841503b2 0xf9c44c83d108e6 0x2cc3178635074e 0x2ce019810f006a) (w 0x34a06ac4af0b9d 0x175c4b940d38756 0x37e380886307e2 0xd401980d30cb5)) (q (w 0x79c33a40d38166 0x43c0c982b301be 0xcc189865b0e82 0x2cc495821b006a) (w 0x142a078c30d01a6 0xacc02380df040e 0x24ac10d80f10c9a 0xc4c32d874101a6))) (q (q (w 0xcc0878035061a 0x19aa019c6230166 0x82433540358b12 0x9141ef40478cc2) (w 0x34e04b824a8167 0x37e34882af0cc9 0x1f7409082a504dd 0x157406583d7106a)) (q (w 0x15e42ba84f50a32 0x3c60c9804d0436 0x16143e486c90199 0x232411782370fa2) (w 0x1a22087c09b0116 0x26d412941198972 0x4962eb8559054a 0x98c19d82c50255)))))))) (q (q (q (q (q (q (q (w 0xfcc09288750556 0xa32092c5550ab2 0x961d380250d5a 0x1d220b6c34103e9) (w 0x1b0c08a85e30f7a 0xa9427081db0d6a 0x3c42ad896b0556 0x19f4331821b07e6)) (q (w 0xca0bfc3c70d22 0xe9c02d419589be 0x1de4487405b87ce 0xb6402d8117037a) (w 0x1714005802504ce 0x113c1f383a703a6 0xd8c0df849c804b 0x9aa08bc77d0806))) (q (q (w 0x9f424c841708ea 0xd5c247851a8337 0x22540de81bf0336 0x23f408b82290b5e) (w 0x17140058007004a 0x74c1f3844f074e 0x31c18b84670416 0xc5c482864d0066)) (q (w 0x961f38033018e 0xfc41df80f7027d 0x64c1b385d90846 0x198c02683e7074e) (w 0xca4105840d0066 0x9601283090c9a 0x81c10d88630ab1 0xcc33180d30c82)))) (q (q (q (w 0xc2401286910cfa 0x218c28841178c9a 0x3c43a58121027a 0x1f7441a82890556) (w 0x64c3208207022e 0xf1c331804d01a6 0x19f410d82f10c9a 0x9418486910066)) (q (w 0x34c1f5818481a7 0xfac39a40d38c9a 0x8b401c877081e3 0xcbc0cb81510742) (w 0xe61f5812d0dd6 0xd4c04287290a55 0x86c32681d30072 0xcc024861b07e6))) (q (q (w 0x10c4320817f0612 0x19f434880d30cb6 0xcc22782f10612 0x31c18b4039804a) (w 0x1bc2069c0390066 0x86c161804d021e 0xbdc4cf8512821f 0x244435e896b0ed6)) (q (w 0xb0c27684eb0dde 0x1dac3a687c8822f 0x4fe11b822f0586 0x43c094843510f9) (w 0x26c35b85030a1a 0x14ec11b821b078e 0x4fc2ba85b30af2 0xcc08b80c90066))))) (q (q (q (q (w 0x23240b38134821f 0x1f7435a8155022a 0x26c10d857f0aba 0xbdc2be86ef0ed6) (w 0x26e019810f0586 0x1ca40aa81e70fad 0x43e10d86b5022a 0x43c27687570249)) (q (w 0x7410d866103a6 0x193401983c70136 0x7407886608137 0x26c32d84b50146) (w 0x19543268033089e 0x193c01c802501a6 0x104c1c28762803b 0xe61878652804b))) (q (q (w 0x604441401d803a 0x72c40788fb0406 0xdcc253409b9126 0x113c22182c105ea) (w 0x1e9c23e85fa81a7 0x1af42ae85a501a6 0x33427584f109ea 0x31c00e8389062e)) (q (w 0x183a078c2f10066 0x1b041cb811d068a 0x94410441178d7a 0x167c2a486b50bb6) (w 0x49602685a50b36 0x7c429f84e10d49 0xe5c28a8117068a 0x19ac33288a7024a)))) (q (q (q (w 0x1341598045007a 0xf1c44d806301e2 0x109a078c033003a 0x11c206819107f6) (w 0x20f4335857b0566 0x741e384eb0baa 0x192a092c03305e2 0x1fc41774135809a)) (q (w 0x15742d287a70666 0x4d406684f109ea 0x34c32680c10566 0x3c423481250d7a) (w 0xbc418b81770182 0x741c48033018e 0x13bc1e740d38c9a 0x644035811681e3))) (q (q (w 0x1634023803d03e2 0xacc078883d019a 0xf1c453806305e2 0xcc06383170456) (w 0x34c233801d0712 0x19aa023c64d05e2 0x26c07b80470e06 0x119c11584650182)) (q (w 0xbc418b864d01a6 0x741c48033018e 0x13ac41e864a808f 0x1b1a023c033008e) (w 0x1ae1ba833708de 0x26e115846702ed 0x74069c0290065 0x137c1574047808e)))))) (q (q (q (q (q (w 0x1c7c21e826a81e3 0x19ac2578025040e 0x1984182865f02da 0xcc00e864d089e) (w 0x11c00e864d01e2 0x4bc05941178066 0xc5a059c3eb001a 0x496060873d08ae)) (q (w 0x49409ac41506a5 0x193c0b6865a824b 0x74c09a80c1095e 0xfac227864d0e6a) (w 0x4d6019801d022e 0x2fc05880b3062d 0x193401980c70182 0x166a058c01d0712))) (q (q (w 0xdcc15983950942 0xbfc256868f0d12 0x3dc4a081e7040e 0x203c26681c502b6) (w 0x110422380b106a6 0x11c00e81350096 0xfac227864d03a6 0x49444c4047822e)) (q (w 0xe2401980c7074e 0xfac32681d3003a 0x1922023c047022e 0x841d883750de6) (w 0xacc0ab859112da 0xb841c480c7062e 0x13c42ed855d009a 0x13d42d284f30a8e)))) (q (q (q (w 0x740198047107a 0x13cc2a3825c8043 0x1b1406684f50b4a 0x741e386c1039a) (w 0x142402386390066 0x33404386c48097 0x159c02584eb0192 0x12e02386390066)) (q (w 0x2c61ba83390dc9 0xdcc35280d50069 0x147c1bc81290d9a 0x3240668087007a) (w 0x152429d84f50d7a 0x12c1a385a50b32 0x8431c80630162 0xcc023844f078e))) (q (q (w 0x6543304021803a 0xcc01085c1006b 0x3c2010c01d0c9a 0x1934019802105e2) (w 0x84c0be404b803a 0x176c45182e701be 0x1e9c2cd859f0dde 0xbc41c4864d0566)) (q (w 0x18e404b801d0686 0x12c32f8033008e 0x4c2010c021060a 0x19340e981130996) (w 0xeec344404b87d6 0x17f2043c68f0c7e 0xacc1dd86850952 0x1a740b6867e8167))))) (q (q (q (q (w 0x12c04383050166 0xfac0c280330052 0x74023864d0042 0x18f40b686488167) (w 0x12c04383050166 0xfac0c280330052 0x74023864d0042 0x11cc257832c803b)) (q (w 0xb9c19980ee8043 0xc3c33d809d0436 0x6e4344824f0d0e 0xcc063801d035e) (w 0x25431f40298dde 0x31c00e81af0372 0xdac1c340478066 0x12bc227830f008e))) (q (q (w 0xa4295404788e6 0x19ec18b809d0712 0x740d781b9008e 0x168a014c033018e) (w 0x12d436785cf0806 0xcc0638317089e 0xe041ff40478052 0xcc0638317008e)) (q (w 0x50431d8132808f 0x105c44d804b8a2e 0x9ac20284910536 0xd6c1b488950b5e) (w 0xc3c343889905d6 0x740d781b9008e 0x21e0148033018e 0x6bc14d84170095)))) (q (q (q (w 0x89c3c3404b803a 0x112a059c3a7000e 0x173c010840303ba 0x1ec227815d0d9e) (w 0x22aa05fc3e7074e 0xef206ac2cf08ea 0x56c0d680d507c6 0x50427c800b017e)) (q (w 0x1ec02580b30236 0x740d7844f1136 0x226425783e7074e 0x11c014830f0d0e) (w 0x31c00e81af0372 0xa2025c0870066 0x6e401a407b87a2 0xcc063801d035e))) (q (q (w 0x860ee8020806b 0x843f283c301a1 0x3540408743006a 0x130c174807b04d6) (w 0x21c025805b0b5e 0xf9c023830f0d0e 0x6e42278029074e 0xcc063801d035e)) (q (w 0xa6038826a8043 0x114354877f0839 0x11e48b85e8806b 0x84025c3090ca5) (w 0x12640f3836e80e3 0x14ba03dc09d08e6 0xccc0f386bb09aa 0x20421e80288103))))))) (q (q (q (q (q (q (w 0xcc00e807100f6 0x113c01084af004a 0x24d404a863c8053 0x113c25780250066) (w 0x7401083050052 0x9d4032865e804b 0xdcc0f380950c7a 0x19f401285cf0932)) (q (w 0xc1425784730052 0x7422780210612 0x26401a40218066 0xa61828686804b) (w 0xca01ac0210cb5 0xd601a801d0f9e 0x12c01a83050c9d 0xb419840358ca2))) (q (q (w 0xf4066849709d6 0x1b0c3688748805b 0x25c2032c5350e42 0xf5414a80ff03ee) (w 0x72038c1a1004a 0x194094407b83da 0xf424381750a0e 0x94032c0cd0192)) (q (w 0x11bc3ac40818342 0x1b443748217085e 0x13ac39086c30912 0x202043c3f309da) (w 0x1c404380c90112 0x21e4bf81ce8103 0x22406484eb0d82 0xcaa04cc1a10006)))) (q (q (q (w 0xb437d8917054a 0x25d44968237133e 0x1b0435e81cf094a 0x13b427586b50d86) (w 0x1c40d0802507e6 0x2040fb809900ca 0x6841e3802500e2 0x9600e8033006a)) (q (w 0x6b428b829b029d 0x8400385c302b2 0x1714005801d035e 0xe9c01a82f107ce) (w 0x34c01a4007889e 0x1e9c1a2871a8017 0x13cc37a80cd0192 0x1c08f81cf0a72))) (q (q (w 0x2c332865f1132 0x740d088a70f9e 0x1e0198035004a 0xc3c32f809d06a9) (w 0x199433183a707ce 0xd400e81a1089e 0x7dc25f400b8066 0x3242768721115a)) (q (w 0x9c0948507090e 0xf1c0e7811f09f2 0xd4178801d0342 0xefa013c3a70066) (w 0x57c07b805b0816 0x22403d89310ee6 0x13cc06680c9007a 0x9c29a85390e42))))) (q (q (q (q (w 0xfac01980210342 0x7401280070016 0xc3c33f400b874e 0xcc00e8625013a) (w 0x1c005869103da 0x12aa003c025003a 0x160c2e882cb01ae 0xfbc27b865d01fa)) (q (w 0x1b0435e82d50e92 0x1c8436c831f0342 0x13406684ed09d6 0xcc01a81a1000e) (w 0x13142bb4007803a 0x84003865a8017 0x760e9864c800f 0x1b0c2448669036d))) (q (q (w 0x84c1af40218e42 0x1b0c38e8020804b 0x48c09c402187e6 0x11341be8726804f) (w 0xfcc1fc8222805b 0x24c41fe85668067 0x23404f88f50fa2 0x22b4246842f08de)) (q (w 0x6840fc82a10bde 0x17b436185f70a62 0xa9c1bb838c806b 0x17bc14480ac80b7) (w 0x17ac35e81f9006a 0x1c6049874880cb 0x10d421983af0f21 0x17b437785f70a62)))) (q (q (q (w 0x304326407b813a 0x23619b82c88103 0x1a9a049c3770dcd 0x6dc0b98337086e) (w 0x1c8426786bd0a8e 0x7b427684eb09e6 0x27e2d586328133 0x60a056c0b70c99)) (q (w 0xd1426740b383da 0x193204cc4ed0132 0xcdc3d740b78352 0x58440c40bf88de) (w 0x7a40b582110a46 0x346086864c8183 0x1932069c1c70c99 0x2f432640d5838a))) (q (q (w 0x35e0e4864c817b 0x193206fc1cb0c99 0x2ec32640af815e 0x3be0e8864c8177) (w 0x1932078c1110c99 0x7f432640fd834e 0x4360ff864c81ff 0x1932088c1130c99)) (q (w 0x1eb43264113840e 0x3b6076864c822f 0x193208dc7e30c99 0xb343264125901e) (w 0x4c6260864c8253 0x932099c13b0c99 0x29c3264135835e 0x4e62ee864c814f)))))) (q (q (q (q (q (w 0x3aa09dc3d30c99 0x6bc29440eb835e 0x50639e864c827f 0x19320a7c1af02f5) (w 0xbb4326415190d6 0x43e087864c82af 0x1a0204dc09b0c99 0x6ea0acc683000e)) (q (w 0x14c42f680a509a2 0x16c421d415b8bee 0x117a0b0c453095a 0xe3201ac349006a) (w 0x1bd401a837700ca 0xd61a4845f0bea 0x1c4202cc0590c9d 0x1b0c4aa84710c3e))) (q (q (w 0x3fc06b406587e6 0x4941e040ff81fa 0x25c41ae817482cf 0xfec4a9810a82d7) (w 0x40c391410b87e6 0x1b0c141417383ee 0x5941da41778e42 0x28e051865a82f7)) (q (w 0xeca0bec39b0601 0x11a0bfc3f30682 0x1ff43e485370472 0xb7c47940478436) (w 0x2ce1a080b303da 0x60608980ad01a9 0x1dda0c1c0b701a9 0xce430541858bd2)))) (q (q (q (w 0x1b0c43d83c4832b 0x1cfc1ec82f28337 0xddc207823b0d7a 0x6a61098408834f) (w 0x6440da81690845 0xe0c1f141ad83d2 0x944ae41af870a 0x9636181ed013a)) (q (w 0x21fa0d8c6c51065 0xa9421041b98166 0x17b42988024837b 0x25e44c640258bee) (w 0xacc0ef41bf8516 0x10243e3804e8383 0x18cc0f1856709b6 0x1ec436a40918122))) (q (q (w 0x27404841c58dde 0xfd437787d3038a 0xae15982530056 0x246377894f0345) (w 0x400882411111 0x131c282855310fa 0x10cc47c82c504c6 0x96c14488888003)) (q (w 0x2444248184838b 0x1bbc10d807b020a 0x18a203dc5ed0d6a 0x1d22048c93f026a) (w 0x2e402c410582d6 0x5ae187865880b3 0x95a02cc0590a4d 0x17c44b38045069a))))) (q (q (q (q (w 0x1cfc3e0872f019e 0x16dc2d685b509ea 0x61604b821b0746 0x1ea02cc0590ca1) (w 0x86c4b487e90c2e 0x17d43e085310bda 0xe8c2fb853b10ee 0x1ee2f5873f0342)) (q (w 0x21e0d08003010d 0x820e3c9830c69 0x1cac21041c983da 0x11bc34a41cb8ce6) (w 0x8f41e681b4839f 0x13fc05286330212 0x1e0c38686488213 0x1bbc36186b083a3))) (q (q (w 0xf2c2e984f083a7 0x1343f38055019e 0x19e422f40558326 0x17dc2a4827083ab) (w 0x17d437a85ed0d86 0x54e0a9864a83af 0x192a06ac44701a9 0x2dc06941118222)) (q (w 0x2bc0c140b7815e 0x34e07e81e4815f 0xb5a029c0530c95 0x1c3454183812e) (w 0xe0c1c2826a83b3 0x77610d876483b7 0xcfc12989b50e21 0xacc2158191066a)))) (q (q (q (w 0x78e199860483bf 0xb205fc755017d 0x115439d402d8966 0x586003816083cb) (w 0x1c420bbc1ed02ed 0x664325416582ca 0x346068864a8333 0x192a0f4c3ed0c95)) (q (w 0x65c32541f587d2 0x15e02b864a832f 0x192a028c0510c95 0x4b432540f181e2) (w 0x4be097864a825b 0x192a0a3c1470c95 0x3bc32541438286 0x7600e864a81df))) (q (q (w 0x192a0a5c14b0c95 0x53432541498292 0x2660f68098829b 0x75a0fcc1110781) (w 0xa2c2f686c30eaa 0x75e2fa86f5072e 0x7f635b864702e9 0x1ca0dec40f0379)) (q (w 0x1a42017c077005e 0x37a039c1e90b02 0x1c1a03bc0bb01e2 0xbd200bc019002e) (w 0x3205dc2f7051e 0x14c02b8147016e 0xc044859280a7 0x1a7403d84608007))))))))) (q (q (q (q (q (q (q (q (w 0x15e35086850c6a 0x139a044c6270d41 0x223408484ff086a 0x3c6339871105aa) (w 0x98a084c3410bc9 0x70412d41478792 0xb9c1728011058a 0x14c405280170e32)) (q (w 0x1f042f686ef0bee 0x7720ffc45d0bea 0x1b843d88293037e 0x20ec442870f0642) (w 0x176c2fa86f50f82 0xacc03c84630be6 0x193c0eec109037f 0xa3c36d42018ca6))) (q (q (w 0x25ec13b84010e22 0xdcc256840d0842 0xc8c19242038642 0x81e0d080e30e22) (w 0x11cc2588399131d 0x1e418586508413 0x304078420b8402 0x17dc298854902b6)) (q (w 0x840e785eb0e7e 0x1b0c377839303da 0x1392010c4630bda 0x18d40ff87170f0a) (w 0x14c40a283ab0412 0x15a078c4630bee 0x11541bf80f1131e 0x1ec0ff860080af)))) (q (q (q (w 0x4d431087190b52 0x17dc298814500ae 0x82c100865708c6 0x15e10584590632) (w 0x5dc0dd81690ae5 0x7b43188115013a 0x15c0f6815b0042 0x118c2f685f70a62)) (q (w 0x8fc32d40218416 0x1ee02c865a80af 0x80202bc20100ae 0x14403640f18616) (w 0x45c0a080e900ce 0x184034826a80db 0x18615d802f00ea 0x1d402f806702b9))) (q (q (w 0x1840f2839d005e 0x36c062402f80a2 0x99c23c82d30492 0xe7a02fc45504d2) (w 0x3403e808302fa 0x92400488eb057a 0x374069400984d6 0x1b4017806108f6)) (q (w 0x1860a0805101ea 0x61c20c829700dd 0x1ecc069874701ce 0x6640cb811702ba) (w 0xdfc07a805100c2 0x152436f86110282 0x572028c4630bee 0x3fc0178199032e))))) (q (q (q (q (w 0xbe32a86110222 0x1842030c0f50c21 0x118c2fb85490dbe 0xd6402f800880cf) (w 0xdfc29e8147050e 0x1bbc1c981cf08aa 0x1b0c36f806100ce 0x118c2fb85490bda)) (q (w 0x1840288115005e 0x17dc2a485ed0dbe 0x188c0c1863708c6 0x1d2435b884a8013) (w 0x1adc0d8402f8e4a 0x146392874905aa 0x188c00481f1005d 0x15c010820101e2))) (q (q (w 0x8603c86508013 0x1c62004c64f0012 0x5c2fd8011001e 0x14c42a480c0801f) (w 0x5e2f686c30bee 0x1cc202bc3fd11b5 0x14c43c485b9002e 0x9aa00bc45f0bee)) (q (w 0x7cc0c1405f8706 0x1a610f891480cf 0x25540b782210855 0x1b0c3f9875c80db) (w 0x66a037c3410dde 0x117c0ea85ed0426 0x1f603c868680eb 0xae01581df0509)))) (q (q (q (w 0x86c20487d30dc1 0x20ec041c655110a 0x17d437a87c10dde 0xbc4060c45f0bda) (w 0x96a062c65303ea 0x3c159821b0056 0x3140dc81be8057 0x194c17880c10012)) (q (w 0x31605186508183 0x30400481f50372 0x1e4015868881a7 0x17b42fb853101a6) (w 0x176c2fa86f50f82 0x304329845f0be6 0xac18586228057 0x57c2b940c1935a))) (q (q (w 0x53c1e2801f01d6 0x233c03a80f30666 0x7b431580f702b6 0x82432d80250b72) (w 0x2422983ab03ea 0x5143b681a100f2 0xac22f85f70a62 0x72432d401f8182)) (q (w 0x17b400f868900b2 0xac03c80c108be 0x50c337800c803f 0x1dc06a80fd01a2) (w 0x2b40c0813b0272 0x37a012c0ef0226 0x4441df80230926 0x105401b402b874e)))))) (q (q (q (q (q (w 0x3f4068800d02ba 0x4ec09c807701aa 0x114c08980ad0302 0x17c053403781de) (w 0xac12180230efa 0xae1d381f50222 0x126a02cc5f90c85 0x8b41f88571021a)) (q (w 0x70410d80d90772 0x68c19983350686 0x1f0407b80d10286 0x9402c85ed0d6a) (w 0x196c015845b0bea 0x17e004801f01de 0x624159821b0e6d 0x3b403b40758292))) (q (q (w 0x1d4097812d001a 0x1f04229805f016e 0x116c2f985db0bea 0xac012805900a6) (w 0x2400f80ef0cb6 0xe84034808280a7 0xbc402c805300bf 0x1ad42fa87c10dde)) (q (w 0x3bc015845b0bda 0x2400f865b004a 0x5d411980d880a7 0x84435286f3083e) (w 0x23c0728845067a 0x1b4c0d183b90142 0x17b435a85f70a92 0x86c22d85f50f82)))) (q (q (q (w 0x17dc2a486f280d3 0x1d61a6833d08b6 0xadc08384fd009d 0x26d4119829107ee) (w 0x714152801101b2 0x245c00040118436 0x1a400880750f92 0x634886410436)) (q (w 0xbc41e3802500a6 0x17d43e086ef018e 0x17b435a85f30bb6 0x3bc32d802b08b6) (w 0x32012c009003e 0x4bc0988077015e 0x17c07783db07c2 0x114c15980d9045a))) (q (q (w 0x17d43e086ef05e2 0x7c22d85ed0d6a 0x3bc01580590012 0x4004801f006e) (w 0x1f042ed8025006e 0x17d42f986ef0d6a 0x196c015845b0bda 0x241e380c701de)) (q (w 0x618e82f1003e 0x361f8821303a5 0x1a7a012c1090001 0x90c13f826b0706) (w 0x7d408883bf03f2 0x12dc00f8009074e 0xae22c800108fe 0x3bc0f8802f0c59))))) (q (q (q (q (w 0xac348810f022a 0x117c2f68001003e 0x77403e4001804a 0xdfc27440018002) (w 0x24000865b004b 0x67c08f88a88057 0x8a400d80d7029a 0x9fc205817102f2)) (q (w 0x4441df83c10046 0x6e00483a703ea 0x4400a83a5020d 0x1ca40aa81d303e2) (w 0x18bc10d811507e6 0x22c02840118d6a 0x195408a872903e2 0x176c2fa87c10022))) (q (q (w 0xc2c22d85ed0be6 0x24012802b0036 0x193c0108001003e 0x5442780a88003) (w 0x1f42008c103010e 0x195a00dc509039a 0x117c2fb853b0e0a 0x24cc329401f8002)) (q (w 0xae0c98161081a 0x7a017c8850ca5 0x118c2f985db0056 0xdcc017401f8002) (w 0xc2c00fc01f0057 0x7e11f801e805f 0x7c31a813f1095 0x238c000401f805e)))) (q (q (q (w 0x200fc021003e 0x196c32984730dc6 0x184c4aa402f8212 0xde36186ef10b2) (w 0x1d24036848503f9 0x15240c9875103e2 0x176c2f686c30dde 0x13d4021803b0be6)) (q (w 0x194a01dc45b0bee 0x13e185802f805e 0x8a028c0970889 0x13c31140238236) (w 0xec30386a080a7 0x11742fb85190326 0x14c017823f0002 0x13d433680de8077))) (q (q (w 0x14644ac80f7009a 0x54202cc1930bee 0x45c20a87470cda 0x1344ac80f700b2) (w 0x146427a837f003e 0xec017845d0bee 0x13c47f80010326 0x14e02984590002)) (q (w 0xb5c04780a10209 0x17dc28c819303e6 0x17b4361834f03f6 0x4310863508ba) (w 0x1443244059804a 0xeb40b7826280a3 0xdc02180cb0216 0xf5c4ac812101ee))))))) (q (q (q (q (q (q (w 0x19c3218193074e 0x1340288393021e 0x1bbc2fb851909ea 0x17cc2ed85ed0d86) (w 0x14c02c802508ba 0x23fc00f802f0076 0x622c8001009e 0x41400fc9b31311)) (q (w 0x193c0008020804b 0x8625e891e8003 0x1c3a017c3070001 0x11cc23f88850406) (w 0x17cc2ed85eb0e7e 0x18c401bc2b308c6 0x25ec0f0403b88aa 0x114021c4ad081a))) (q (q (w 0xacc01b883f007a 0x17dc29d847308aa 0xde23185f30bb6 0xbc22c84b70076) (w 0x118c2fa86f508ee 0x84c094403b8ca6 0xbc31140458f62 0x1d240018174809f)) (q (w 0x103449981ad041e 0x17dc29881a10876 0xdcc23185f30bb6 0x11431b4003910a) (w 0x196c37683490dc2 0xccc37a87c105e2 0xe8c11140458642 0x1b842a8888d0462)))) (q (q (q (w 0x10844bd82770e92 0xdcc190843b081a 0xa3c2a8822280a3 0x1084370874907e6) (w 0x11b420686ed0f7a 0x144253843b0d42 0x22141908373006e 0xbc416d85e50566)) (q (w 0x1b0c01d800108aa 0x1f042f5873f0bda 0x17cc2ed85f50dea 0xee329804f08c6) (w 0x7cc434834903ad 0xea028c5f50dea 0x10a01dc0010606 0x17cc2ed853b0e4a))) (q (q (w 0x17d43e0800f0566 0x115423185f70a62 0x188c01d8473078e 0xee3298001060e) (w 0x1f0400787250005 0x118c2fb85310bea 0xbc3118459096e 0x418186530076)) (q (w 0x194c01b804e8007 0x1e9c0228884801f 0x118c2fa86f50002 0xe00780030ca6) (w 0xa007c1a90dc1 0x13a001c0010606 0xe00184631342 0xaa017c7250d2d))))) (q (q (q (q (w 0x195a001c00306fe 0x1afc2d0402b800e 0xdcc25782b3006f 0x114436788bf07e2) (w 0x10e32c83330077 0x11aa022c1f5077d 0xc1401f404f83d2 0xfe021865b0cb2)) (q (w 0x76a021c1b30b49 0x11cc45f84af06da 0xfc32940538c5e 0x22fa01fc6590612) (w 0x109202cc6cf035e 0xa8c2e4405f8566 0x17e01f805e80cf 0x12bc01d829f1269))) (q (q (w 0x594108403b88a2 0x1dbc05f842d111a 0x1cfc0f688db0bfe 0x166c2cc85490d86) (w 0x1c34087a70b4a 0xec34282b3013a 0xfc02f893f013a 0x137201dc659060a)) (q (w 0xb8c21982c5111a 0x16642a486ef0e7e 0xe5c10a85a50b36 0x1c318803f0e5a) (w 0x196202fc2b30cb2 0x1bbc35a804700a6 0x18c401f83970b36 0x11e1598659000e)))) (q (q (q (w 0x18bc2cd81e90165 0x11c31a817f072e 0x19640038631007e 0x17c04880a50566) (w 0xc14178803b1256 0xee32c804b0cb2 0x1e9c02a81930085 0x1c12021c04d0d02)) (q (w 0x13406784eb0d82 0x27417d4047813a 0x2242021c04d0086 0xacc0c980538d7e) (w 0x71a02ac451095e 0x15415980430c06 0x1a4a021c007060a 0x10c316867d008e))) (q (q (w 0xfc18283090076 0x1bfa01dc659000e 0xe5c2cd84cf0e62 0x196201fc1ed016a) (w 0x54a01dc03b061a 0x112018c14b0062 0x2640644043874e 0x125c131803d0a66)) (q (w 0xf611a808d00c6 0x1dd2022c5490d49 0x10ac2148033081e 0xe341f285008067) (w 0xeec01f40478566 0x104201fc3490566 0x171c2e580f9004e 0x1bd44998347098e)))))) (q (q (q (q (q (w 0x1fc26b82050bb6 0x64c2a185450a8e 0x7ac15987510752 0xac32c40558342) (w 0x1964328856d00bf 0x1942034c6530076 0xfc32d406d8076 0xdd41bb8054807f)) (q (w 0x1b40f5803f04ea 0xfe329863700d2 0x25401f852d0cb1 0x7dc2ef81ca807f) (w 0x158c1a5833b090a 0x15611a87950cce 0xda01fc03f0c6d 0x22fc367837307e2))) (q (q (w 0xdac159844d095e 0x15b400386930d42 0x196401f803b0ca2 0x193a01bc65b0ca6) (w 0xdc01d86510146 0xf201bc03b00f6 0xdc0f682b30bfe 0x6f201ec06d00be)) (q (w 0x194a034c6cb0e16 0x1142b0403d807a 0x13840f682350446 0xdd42ff89430a9e) (w 0x11615981ed06ee 0x1dcc0db85bf0ebd 0x15842ab85310d7a 0xa7432c40758342)))) (q (q (q (w 0x69c2624077807a 0x88c019854d0baa 0x1da019c2350566 0x27c3ca407782d6) (w 0x153203dc2c30342 0xcc1118191097a 0x1d40238137068a 0xacc11a81ed008a)) (q (w 0x85403d89428067 0xb0c1a086fd0a02 0xfc07082b30066 0xf43288653006e) (w 0x1d22019c05f0076 0x1ac10b84e102e6 0x8d4159806912be 0xcc01b83a307e6))) (q (q (w 0xec328865300be 0xee03b864e8067 0xec015809d00a9 0x14b403680370cb2) (w 0xae2015c6590066 0xc01540338716 0xee3b386a0806f 0xac22c80030635)) (q (w 0xfe19b838e807b 0x1942022c22f0445 0x15601580478006 0x1544d1827b0055) (w 0x116c01e86f90056 0xf6311802b00aa 0x94a02ac0030d0d 0x17e1548345138a))))) (q (q (q (q (w 0x18fa034c0030d11 0xd142d3406b8006 0x1494388886f00db 0x194c188803c80eb) (w 0x1ee015800100ef 0x1e2400880170055 0xf406385b9006a 0x117c2fb85310a76)) (q (w 0x2e432d802b00f6 0x11c01582db078e 0x95427140118056 0x1af429d803d018e) (w 0x6dc0da80150bd6 0x117c2fb85310342 0x4400040158056 0x1b402b40118056))) (q (q (w 0xddc1ba852509c2 0x38c0f680150e92 0x17dc29881a1002e 0xd422f85ed0d86) (w 0x81a00ac2db0056 0xad413980330746 0xddc159832704a6 0x1f04298803d018e)) (q (w 0x1af439f85f50dea 0xac22f85f70bd6 0xacc1934017846a 0xec00b87c70067) (w 0x1cfc3e086f5002a 0x117c2f585f50d7a 0xb6c008803d018e 0x2432880770056)))) (q (q (q (w 0xac001802b0022 0x194405c865a8013 0x22008c0370056 0x440f6802b11a6) (w 0x22da004c02b0002 0xdea008c0090226 0x1c3c2b58321131a 0x4431f8671110a)) (q (w 0x176c4b983f108e6 0x118c2fb85f30a92 0x4605c81930566 0x65200ac3110ca5) (w 0x5e26b87f903de 0xae32d80b9008d 0xd601583050cb1 0x13a01bc02b0cb1))) (q (q (w 0x12bc313803b803a 0xd4328865b089a 0xea01ac009006e 0xd432b403b8012) (w 0xf0201ac037000e 0x11fc0fa8043041a 0xde0048111006a 0x17c12c80410015)) (q (w 0x8d40d3894b064e 0x195c159873f0d7a 0x1b0c3e086f5007e 0x117c2f685eb0bea) (w 0x79c32882db0756 0xdc18383110ca6 0x44409280df006a 0x196400480ef017a)))))))) (q (q (q (q (q (q (w 0x8bc19985e6807b 0x4c005837700b6 0x6344b983f90a1e 0xeac0c982b3007e) (w 0x1bd43e080bd05b6 0x117c2f985db0bea 0x2401a803d008e 0x2e3118659002a)) (q (w 0x209415c842d0d55 0x1cfc11a84d91296 0x154402240138566 0x25cc3a4851d07f2) (w 0x4a201ec18d11b2 0x1bb41998337001e 0x1ac3e085e5110a 0x17d437a82b30b2a))) (q (q (w 0x15418d800908be 0x3e01a800b018e 0x47427081c30d49 0x1f5400282cb0176) (w 0x32437688410b1a 0x13d429d854900a2 0x97c2fa86f50bee 0x2422f85eb0d7a)) (q (w 0x3c01a82db0083 0x1a92007c6530016 0xdc21f402f805e 0xd423f83a70086) (w 0x195c00480810222 0x232c31b836100c2 0x17d43e0821909ea 0x11c22f85eb0bee)))) (q (q (q (w 0x7cc01740378712 0x117c2fb8549006e 0x1964005800f006a 0x3c4d1800a801f) (w 0x3e182800b8cb2 0x4941df822511ad 0x2401a847f02ce 0x1fc0c48030805f)) (q (w 0x3c32840378e9e 0x20401b8620801f 0x11fc329802f0566 0x55c1898007006a) (w 0xc3c00e81e90222 0x1d4a01bc0090016 0x1d3c27980310a8e 0xbc04280810192))) (q (q (w 0x79c003803508fe 0x7a40888157006e 0xbe004800b003a 0x3c18986270c61) (w 0xde017800b000e 0xe2c03681c309ad 0x3c313802e8087 0x219c2428042808b)) (q (w 0x162c159837100c6 0x64c1878693009a 0x3c01a8037008a 0x2e017800b000e) (w 0x2c007c0010cb1 0xf0400683be805f 0x8e01180de801b 0x8a01ac00b0c9d))))) (q (q (q (q (w 0x1e02011c0090016 0x188409282130686 0x124c08983bf078a 0xc3401d82b30046) (w 0x196c088801d03d2 0x24051865108a2 0x1641998052806f 0x1144159803b895e)) (q (w 0x28c32880370326 0xde01a802f0cb6 0x3403780850249 0x79c15983970b36) (w 0x44400e81e90046 0x360048341005e 0xb1c01385210871 0x940108525034a))) (q (q (w 0x1bbc3a8801f0902 0x166c2ce85490a32 0xacc1cb87f90b4a 0x241a080b50326) (w 0xd401b800d0756 0x740f48022801b 0x196a00fc0090222 0x5b4004801f0226)) (q (w 0x8601a802f001a 0xc40c487610421 0x8439981d10e9e 0x740f4801f03ce) (w 0x2c01780070222 0x48c14c401f8012 0x1cca00fc00d003e 0x5b4350801d03d2)))) (q (q (q (w 0x24003800b0d02 0x840c9803a8043 0x5b435080c508a2 0x2c00f86810566) (w 0x2e006802f000e 0x44a006c009020d 0x24002401f8012 0x860048768800b)) (q (w 0x26a011c0090265 0x2405e40258012 0xc6004810e804f 0x3ba00ec0090039) (w 0x189c33d40098012 0xde0ec868c806b 0x194a01dc0010d05 0x740f4800b120a))) (q (q (w 0x2c3294045805e 0x1942005c02f0612 0x11400586570c4e 0x1954005c02f000e) (w 0x11648b86f6805f 0x13e40f86770dd9 0x32028c3b7057d 0x2006c4bd09f6)) (q (w 0x1b82015c6590056 0x1e9c41d8395066a 0x1f4c13140538566 0x1bbc35a8757008a) (w 0x14c2d2859b09ea 0x157c03340458436 0x1161d18045111a 0x63a029c0470cb1)))))) (q (q (q (q (q (w 0xcdc03687110386 0xe440b1898680ab 0xe8c41182b100aa 0x17b436185f70a92) (w 0x17d437a85eb0e7e 0x1f0435e803308ba 0x11742f5873f0bea 0xcc24a86528067)) (q (w 0x14c03c803b0056 0x1e40204033805e 0x11bc35183508083 0x7c43de8449091a) (w 0x1b2c00c83f3001a 0xe8c1f980ab114a 0x1cfc2f686c30d6a 0x11742f985db0bd6))) (q (q (w 0x36070804100f2 0x1d6c064817b00e1 0x17dc27a85490746 0x18dc22e85ed0d6a) (w 0xac0198127001a 0x3632c8053005e 0x51c1bb822f05f1 0xfc0118865068a)) (q (w 0x2c00486550566 0x17ac35e80270cb6 0x17cc2ed85f50dea 0x402380b908be) (w 0x263118001002a 0xb54159841112f5 0x24c2c6801b0b9a 0x17dc27a853b0e4a)))) (q (q (q (w 0x17cc2ed85f50dea 0x163c2cb401588be 0x1400d84a50596 0x14ec39280c90b1a) (w 0x1b0c35a85f709ea 0x117c2f586bd0bda 0x196c005865507e6 0x416d80b9002a)) (q (w 0x160048047001a 0x140668745057d 0x117c2fb84f50a92 0x1632c8009008e) (w 0x2615983f30185 0x36002830d0ca1 0xba00ac05d0009 0x3432980a30a96))) (q (q (w 0x188c0028315002a 0x560a38042801b 0x1944003856d0cad 0x66002865b060a) (w 0x8d409384a304c1 0x12bc34386930c82 0xc14187802508e6 0x3400380190cb6)) (q (w 0x173a00cc005089a 0x6e00f843d03b6 0x1200cc0190c9d 0x2200fc651060a) (w 0x132402783f3002a 0x6445380630746 0x14003802f0cae 0x193c0028039003e))))) (q (q (q (w 0x12bc228801a8013 0x12a40224015800a 0x2c05186a10d3a 0x18dc2b480508033) (w 0xe542d2854909ea 0x6400a87ef06e6 0x3406380070566 0x5b40028009018a)) (q (w 0x1b3a00cc009001a 0x61403983f103c6 0x5410d86410b0e 0xc2434986910e66) (w 0x7400380c50cb6 0x2400680c7000a 0x12a00ac00b0032 0x194200dc0050032))) (q (q (w 0x86c44e85ad0432 0xaec19988e8803f 0xb409586af01ea 0x191401b861d0966) (w 0x6c00f86930fc2 0xc421885590afa 0x7422c802f0092 0x2400c801505b6)) (q (w 0x160028007001a 0x16940c5896d0e21 0x13c427a88030aba 0x20f417088a70d32) (w 0x14010804d0c4e 0x98016 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1736825),(1,1761401),(2,40),(3,2040039),(4,126452226596889),(5,229),(7,2031828),(8,9335016388723399729193),(9,68629103410172118076972249417054322729),(11,3984933613070818082845),(16,1026874047126118425),(18,139104932765853),(20,1121519466812538966),(23,100),(26,963886875402731561),(29,16644735060),(30,7464738860592281374628917887500329),(49,6510272591),(50,15385147562958229454892),(52,125352446558294),(58,114852565035850290290065452),(68,1135033558256771113),(88,53332421566493),(98,14362312789),(140,8412679184485817065497),(172,116556286443604),(206,16710795288),(213,3984960646211441074212),(270,3984960646213588557860),(310,139104865656919),(334,16711852056),(342,563005485335814192),(362,3244076),(586,15101239320),(734,4058770141607283261478),(749,3481969),(787,6912925737),(865,3416445),(924,3449209),(992,3514697),(1043,1612345298226036777),(1074,1657393389127729200),(1164,20804059155),(1171,117106042126360),(1173,136894969708568),(1200,59930162446414),(1214,1787968085936906244),(1233,8120508441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x2c00286270041 0x564d18004801b 0x1a6a00bc961002d 0x4200cc00b00d2) (w 0x196c49380050006 0x18c05880168007 0x4600282b30326 0x196c329826d0005)) (q (w 0x5432c4003853a 0x2c0108028802b 0x443224017800a 0x1431386930d32) (w 0x5c04480250016 0x140018015000e 0x1ce422d86588007 0x64c00c88650bb2))) (q (q (w 0x4600286530566 0x176c43280130079 0x17d42f986c30f82 0x64c22d85ed0bd6) (w 0x4432c80050566 0x1d2008c6530006 0x16f407d86c3081e 0x48c10e85d7055a)) (q (w 0x18c41f988650746 0x1415981930c5e 0x1c189862d0016 0xa2009c0030022) (w 0x1c00486930c4e 0xc0098011000a 0x34313892a8007 0xec33e800102b2)))) (q (q (q (w 0x1254000c0050006 0x674001c0150076 0x418481188013 0x2c00280090006) (w 0x260018001061e 0xbc4187803502b1 0x400184590012 0x3c16d8001800a)) (q (w 0x4f44be88268007 0x14d428885bb1232 0x3ec080806505aa 0x48c2de840f0356) (w 0x400283f30746 0xa004c0050326 0x84311400d861a 0x194c005800505e2))) (w 0x160018309001a 0xbc00280090189 0xc00386570002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h16 h27 h28 h31 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h108 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u127 := (R (R (R Z3980 u15 15) u63 63) u79 79)
  have good : Claims4 f s2751906 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1536,(R Z2778 u53 53),Z3873⟩,⟨(R u65 Z449 65),(R u101 Z1938 101),Z3167,Z4117⟩,⟨Z899,Z2222,Z3493,Z899⟩,⟨(R u85 Z1159 85),(R u127 Z2416 127),Z3722,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1732,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3918⟩,⟨Z477,(R u101 Z2000 101),(R u127 Z3242 127),Z4152⟩,⟨(R u27 Z944 27),(R u37 Z2278 37),Z3522,(R u27 Z944 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2488,Z3762,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u36 Z154 36),(R Z1791 u33 33),(R u121 Z2939 121),Z3952⟩,⟨Z504,Z2064,Z3321,Z504⟩,⟨Z1017,Z2341,Z3615,Z1017⟩,⟨Z1331,(R Z2591 u122 122),Z3791,Z1331⟩⟩,⟨⟨Z288,(R u37 Z1879 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4024⟩,⟨Z671,(R (R Z2138 u44 44) u58 58),Z3408,Z671⟩,⟨(R u21 Z1077 21),Z2368,Z3660,(R u21 Z1077 21)⟩,⟨(R u85 Z1482 85),Z2644,Z3832,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1546,(R (R Z2802 u117 117) u120 120),Z3877⟩,⟨Z462,(R u37 Z1959 37),(R (R Z3180 u58 58) u64 64),Z4125⟩,⟨(R Z906 u17 17),(R u108 Z2255 108),Z3501,(R Z906 u17 17)⟩,⟨Z1182,Z2435,Z3746,Z1182⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1760 u97 97) u100 100),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3929⟩,⟨Z481,(R u36 Z2022 36),(R u127 (R Z3261 u95 95) 127),Z481⟩,⟨(R (R Z959 u17 17) u23 23),(R u37 Z2290 37),Z3564,(R (R Z959 u17 17) u23 23)⟩,⟨(R u121 Z1271 121),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3773,(R u121 Z1271 121)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1814 u97 97) u100 100),(R u121 Z2944 121),Z3959⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R u57 Z2076 57),Z3326,(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,⟨Z1036,Z2345,Z3619,Z1036⟩,⟨(R Z1339 u122 122),Z2610,Z3817,(R Z1339 u122 122)⟩⟩,⟨⟨Z333,(R u101 Z1895 101),(R u108 Z3098 108),Z4031⟩,⟨Z714,(R u108 Z2145 108),Z3420,Z714⟩,⟨(R u21 Z1083 21),Z2372,Z3666,(R u21 Z1083 21)⟩,⟨(R u32 Z1511 32),Z2677,Z3854,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R Z2832 u23 23) u53 53) u63 63),(R (R Z3897 u15 15) u79 79)⟩,⟨Z469,(R u37 Z1970 37),Z3198,Z4133⟩,⟨Z923,(R u108 Z2262 108),Z3509,Z923⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3754,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z1771 36),(R u57 Z2925 57),Z3933⟩,⟨Z491,Z2026,(R u127 Z3293 127),Z491⟩,⟨Z981,Z2325,Z3570,Z981⟩,⟨Z1296,Z2560,Z3778,Z1296⟩⟩,⟨⟨Z173,(R u36 Z1831 36),(R u121 Z3028 121),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u108 Z604 108),(R u121 Z2100 121),Z3333,(R u108 Z604 108)⟩,⟨Z1040,Z2351,Z3639,Z1040⟩,⟨Z1434,(R (R Z2618 u52 52) u59 59),Z3823,Z1434⟩⟩,⟨⟨Z402,(R u37 Z1908 37),(R (R (R Z3129 u29 29) u53 53) u63 63),Z4041⟩,⟨Z814,Z2170,Z3436,Z814⟩,⟨(R u85 Z1106 85),Z2379,Z3708,(R u85 Z1106 85)⟩,⟨(R u32 Z1515 32),Z2753,Z3861,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1725 36),(R (R Z2855 u117 117) u120 120),Z3908⟩,⟨Z473,(R u101 Z1995 101),(R Z3207 u122 122),Z4141⟩,⟨Z929,(R u108 (R Z2273 u100 100) 108),Z3515,Z929⟩,⟨Z1220,(R u108 Z2462 108),Z3758,Z1220⟩⟩,⟨⟨Z141,(R u36 Z1775 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3943⟩,⟨Z498,(R u56 Z2031 56),Z3317,Z498⟩,⟨(R (R Z1011 u28 28) u52 52),Z2333,Z3578,(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2567 u52 52) u58 58),Z3784,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z184,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3052,(R (R Z3978 u15 15) u79 79)⟩,⟨Z650,(R Z2112 u97 97),Z3341,Z650⟩,⟨(R u85 Z1062 85),Z2359,Z3653,(R u85 Z1062 85)⟩,⟨(R (R Z1441 u91 91) u96 96),Z2639,Z3828,(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1932 101),(R u127 (R u121 Z3143 121) 127),Z4048⟩,⟨Z894,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3449,Z894⟩,⟨(R u85 Z1111 85),(R (R Z2406 u15 15) u63 63),Z3715,(R u85 Z1111 85)⟩,⟨Z1519,(R u56 Z2767 56),Z3866,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1543,Z2796,Z3874⟩,⟨(R u65 Z450 65),(R u101 Z1939 101),Z3168,Z4121⟩,⟨Z901,(R u108 Z2250 108),Z3495,Z901⟩,⟨(R u85 Z1167 85),(R u127 Z2420 127),Z3724,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1737 u33 33),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z3919 u15 15) u79 79)⟩,⟨Z478,(R u36 Z2016 36),(R u127 Z3258 127),Z4165⟩,⟨(R u27 Z945 27),(R u37 Z2281 37),Z3524,(R u27 Z945 27)⟩,⟨(R u57 Z1245 57),(R u57 Z2490 57),Z3763,(R u57 Z1245 57)⟩⟩,⟨⟨Z155,Z1808,(R u121 Z2940 121),Z3953⟩,⟨Z505,(R u57 Z2067 57),Z3322,Z505⟩,⟨Z1019,Z2342,Z3616,Z1019⟩,⟨(R Z1336 u122 122),(R Z2592 u122 122),Z3792,(R Z1336 u122 122)⟩⟩,⟨⟨Z291,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4025⟩,⟨Z681,(R (R Z2140 u44 44) u58 58),Z3412,Z681⟩,⟨(R u21 Z1078 21),Z2369,Z3661,(R u21 Z1078 21)⟩,⟨(R u85 Z1490 85),Z2645,Z3833,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1548 u96 96),(R (R Z2803 u117 117) u120 120),Z3878⟩,⟨Z463,(R u37 Z1960 37),(R (R Z3181 u58 58) u64 64),Z4126⟩,⟨(R Z908 u17 17),(R u108 Z2256 108),Z3503,(R Z908 u17 17)⟩,⟨(R u32 Z1193 32),Z2437,Z3749,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1761 u97 97) u100 100),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3930⟩,⟨Z484,(R u56 (R u36 Z2023 36) 56),(R u127 (R Z3262 u95 95) 127),Z484⟩,⟨Z968,(R u37 Z2291 37),Z3566,Z968⟩,⟨(R u121 Z1280 121),Z2541,Z3774,(R u121 Z1280 121)⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1819 36),(R (R u121 Z2945 121) u122 122),(R (R Z3963 u15 15) u79 79)⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u57 Z2080 57),Z3327,(R (R (R Z589 u11 11) u28 28) u44 44)⟩,⟨Z1037,Z2346,Z3620,Z1037⟩,⟨(R Z1340 u122 122),Z2613,Z3820,(R Z1340 u122 122)⟩⟩,⟨⟨Z391,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3100 u122 122),Z4032⟩,⟨Z719,(R u108 Z2154 108),Z3432,Z719⟩,⟨(R u21 Z1085 21),Z2374,Z3668,(R u21 Z1085 21)⟩,⟨(R u32 Z1512 32),Z2682,Z3858,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1712,(R u127 Z2849 127),Z3900⟩,⟨Z470,(R u37 Z1972 37),Z3199,Z4134⟩,⟨Z924,(R u108 Z2265 108),Z3510,Z924⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2459 u16 16) u64 64),Z3755,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1772 36),(R u57 Z2926 57),Z3937⟩,⟨Z495,(R u56 (R u36 Z2028 36) 56),(R u127 Z3296 127),Z495⟩,⟨(R (R Z983 u81 81) u91 91),Z2329,Z3572,(R (R Z983 u81 81) u91 91)⟩,⟨Z1305,(R (R Z2562 u52 52) u58 58),Z3780,Z1305⟩⟩,⟨⟨Z175,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u127 (R u121 Z3036 121) 127),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u108 Z606 108),(R u121 Z2102 121),Z3335,(R u108 Z606 108)⟩,⟨Z1041,Z2353,Z3644,Z1041⟩,⟨Z1435,(R (R Z2619 u52 52) u59 59),Z3824,Z1435⟩⟩,⟨⟨Z403,(R u37 Z1910 37),(R u127 (R u121 Z3132 121) 127),Z4042⟩,⟨Z816,(R (R Z2191 u44 44) u59 59),Z3437,Z816⟩,⟨(R u85 Z1107 85),Z2382,Z3710,(R u85 Z1107 85)⟩,⟨(R u32 Z1516 32),(R u56 Z2764 56),Z3862,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u36 Z1726 36),(R u56 Z2862 56),Z3909⟩,⟨Z474,(R u101 Z1996 101),(R Z3209 u122 122),Z4145⟩,⟨(R Z930 u81 81),(R u108 (R Z2274 u100 100) 108),Z3517,(R Z930 u81 81)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u108 Z2467 108),Z3759,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z149,Z1782,(R u121 Z2935 121),Z3944⟩,⟨Z499,Z2046,Z3318,Z499⟩,⟨(R (R Z1013 u28 28) u52 52),Z2335,Z3579,(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2586,Z3786,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z3979 u15 15) u79 79)⟩,⟨Z651,Z2117,Z3352,Z651⟩,⟨(R u85 Z1066 85),Z2361,Z3654,(R u85 Z1066 85)⟩,⟨(R (R Z1445 u91 91) u96 96),Z2641,Z3829,(R (R Z1445 u91 91) u96 96)⟩⟩,⟨⟨(R Z429 u11 11),(R u101 Z1934 101),(R u127 (R u121 Z3144 121) 127),Z4114⟩,⟨Z896,(R u108 Z2198 108),Z3488,Z896⟩,⟨(R u85 Z1112 85),(R (R Z2408 u15 15) u63 63),Z3716,(R u85 Z1112 85)⟩,⟨Z1520,(R u56 Z2768 56),Z3868,Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1544,Z2797,Z3875⟩,⟨Z459,(R u101 Z1941 101),Z3178,Z4122⟩,⟨Z903,(R u108 Z2252 108),Z3496,Z903⟩,⟨(R u85 Z1168 85),(R u127 Z2425 127),Z3742,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1755,(R u56 (R Z2882 u52 52) 56),Z3922⟩,⟨Z479,(R u56 (R u36 Z2017 36) 56),(R u127 (R Z3259 u95 95) 127),Z479⟩,⟨Z946,(R u37 Z2284 37),Z3525,Z946⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3764,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u36 Z156 36),Z1811,(R u121 Z2941 121),Z3954⟩,⟨(R (R Z559 u79 79) u91 91),(R u57 Z2070 57),Z3323,(R (R Z559 u79 79) u91 91)⟩,⟨Z1020,Z2343,Z3617,Z1020⟩,⟨(R Z1337 u122 122),(R Z2593 u122 122),Z3813,(R Z1337 u122 122)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1889 101),(R u108 Z3095 108),Z4026⟩,⟨Z690,(R (R Z2141 u44 44) u58 58),Z3413,Z690⟩,⟨(R u21 Z1080 21),Z2370,Z3663,(R u21 Z1080 21)⟩,⟨(R Z1496 u95 95),Z2646,Z3835,(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1550 u96 96),Z2806,Z3879⟩,⟨Z465,(R u37 Z1961 37),(R (R Z3184 u58 58) u64 64),Z4130⟩,⟨Z920,(R u108 Z2259 108),Z3505,Z920⟩,⟨(R u56 Z1195 56),(R (R Z2456 u44 44) u64 64),Z3752,(R u56 Z1195 56)⟩⟩,⟨⟨(R u1 Z104 1),Z1765,(R u57 Z2923 57),Z3931⟩,⟨Z486,(R u36 Z2024 36),(R u127 (R Z3263 u95 95) 127),Z486⟩,⟨Z969,(R u101 Z2304 101),Z3568,Z969⟩,⟨(R (R Z1282 u81 81) u91 91),Z2547,Z3775,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u36 Z161 36),(R u36 Z1822 36),(R u127 (R u121 Z3026 121) 127),(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R u121 Z2093 121),Z3328,(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,⟨Z1038,Z2347,Z3632,Z1038⟩,⟨(R u31 (R u27 Z1352 27) 31),(R (R Z2615 u52 52) u59 59),Z3821,(R u31 (R u27 Z1352 27) 31)⟩⟩,⟨⟨Z400,(R u37 Z1906 37),Z3105,Z4039⟩,⟨Z722,(R u108 Z2158 108),Z3433,Z722⟩,⟨(R u85 Z1103 85),Z2375,Z3670,(R u85 Z1103 85)⟩,⟨(R u32 Z1513 32),Z2688,Z3859,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u36 Z1723 36),(R u127 Z2850 127),Z3901⟩,⟨Z471,(R u101 Z1985 101),(R Z3205 u122 122),Z4138⟩,⟨Z925,(R u108 Z2268 108),Z3512,Z925⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3756,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u65 Z126 65),(R u36 Z1773 36),(R u57 Z2927 57),Z3938⟩,⟨Z496,(R u36 Z2029 36),Z3302,Z496⟩,⟨(R (R Z988 u81 81) u91 91),Z2330,Z3574,(R (R Z988 u81 81) u91 91)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2563 u52 52) u58 58),Z3782,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z178,(R (R u36 Z1840 36) u44 44),(R u127 (R u121 Z3037 121) 127),(R (R Z3973 u15 15) u79 79)⟩,⟨Z612,(R u121 Z2106 121),Z3337,Z612⟩,⟨(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),Z2354,Z3651,(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53)⟩,⟨Z1436,Z2630,Z3826,Z1436⟩⟩,⟨⟨Z404,(R u37 Z1911 37),(R u121 Z3137 121),Z4043⟩,⟨Z818,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3439,Z818⟩,⟨(R u85 Z1108 85),Z2383,Z3712,(R u85 Z1108 85)⟩,⟨Z1517,(R u56 Z2765 56),Z3863,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u36 Z1727 36),(R u56 Z2863 56),Z3911⟩,⟨Z475,(R u101 Z1997 101),(R Z3210 u122 122),Z4146⟩,⟨(R Z932 u81 81),(R u108 (R Z2275 u100 100) 108),Z3519,(R Z932 u81 81)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u108 Z2478 108),Z3760,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u36 Z150 36),Z1784,(R u121 Z2936 121),Z3950⟩,⟨Z501,Z2052,Z3319,Z501⟩,⟨(R (R Z1014 u28 28) u52 52),Z2336,Z3613,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1316,(R Z2588 u122 122),Z3787,Z1316⟩⟩,⟨⟨Z284,(R u37 Z1873 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4017⟩,⟨Z654,Z2126,Z3357,Z654⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2365,Z3656,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1478 85),Z2642,Z3830,(R u85 Z1478 85)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1936 101),(R u121 Z3150 121),Z4115⟩,⟨Z897,(R u108 Z2201 108),Z3489,Z897⟩,⟨(R u85 Z1156 85),(R u127 Z2411 127),Z3718,(R u85 Z1156 85)⟩,⟨Z1532,Z2770,Z3871,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1545,Z2798,Z3876⟩,⟨Z460,Z1958,(R (R Z3179 u58 58) u64 64),Z4124⟩,⟨(R Z904 u17 17),(R u108 Z2253 108),Z3500,(R Z904 u17 17)⟩,⟨(R u85 Z1171 85),(R Z2430 u79 79),Z3745,(R u85 Z1171 85)⟩⟩,⟨⟨Z88,Z1758,(R (R u56 Z2883 56) u64 64),Z3923⟩,⟨Z480,(R u56 Z2019 56),(R u127 (R Z3260 u95 95) 127),Z480⟩,⟨(R u27 Z956 27),(R u37 Z2287 37),Z3563,(R u27 Z956 27)⟩,⟨(R u121 Z1268 121),(R u121 Z2516 121),Z3769,(R u121 Z1268 121)⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1813 u97 97) u100 100),(R u121 Z2943 121),Z3958⟩,⟨Z565,(R u57 Z2074 57),Z3325,Z565⟩,⟨Z1031,Z2344,Z3618,Z1031⟩,⟨(R Z1338 u122 122),Z2594,Z3816,(R Z1338 u122 122)⟩⟩,⟨⟨Z332,(R u101 Z1891 101),(R u108 Z3097 108),Z4027⟩,⟨Z702,(R (R Z2143 u44 44) u58 58),Z3417,Z702⟩,⟨(R u21 Z1081 21),Z2371,Z3665,(R u21 Z1081 21)⟩,⟨Z1500,Z2675,Z3837,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 (R u31 Z1608 31) 32),(R u56 Z2812 56),Z3881⟩,⟨Z466,(R u37 Z1969 37),Z3192,Z4131⟩,⟨Z922,(R u108 Z2261 108),Z3508,Z922⟩,⟨(R u32 Z1196 32),(R (R Z2457 u16 16) u44 44),Z3753,(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z115 65),(R u36 Z1770 36),(R u57 Z2924 57),Z3932⟩,⟨Z488,(R u56 Z2025 56),(R u127 Z3291 127),Z488⟩,⟨Z972,(R u101 Z2307 101),Z3569,Z972⟩,⟨Z1288,Z2551,Z3776,Z1288⟩⟩,⟨⟨Z162,(R u36 Z1825 36),(R u121 Z3027 121),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u121 Z2096 121),Z3331,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1039,Z2348,Z3635,Z1039⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R Z2616 u52 52) u59 59),Z3822,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z401,(R u37 Z1907 37),(R u57 Z3111 57),Z4040⟩,⟨Z723,(R Z2168 u122 122),Z3434,Z723⟩,⟨(R u85 Z1104 85),Z2376,Z3707,(R u85 Z1104 85)⟩,⟨(R u32 Z1514 32),(R (R Z2696 u100 100) u120 120),Z3860,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u36 Z1724 36),Z2851,Z3907⟩,⟨Z472,(R u101 Z1987 101),(R Z3206 u122 122),Z4139⟩,⟨Z927,(R u108 (R Z2271 u100 100) 108),Z3514,Z927⟩,⟨Z1214,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3757,Z1214⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1774 36),(R u57 Z2928 57),(R (R Z3940 u15 15) u79 79)⟩,⟨Z497,(R u56 (R u36 Z2030 36) 56),(R (R Z3316 u96 96) u120 120),Z497⟩,⟨Z989,Z2332,Z3577,Z989⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2565 u52 52) u58 58),Z3783,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z181,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3039 121),(R (R Z3974 u15 15) u79 79)⟩,⟨(R (R (R Z642 u5 5) u15 15) u29 29),(R u121 Z2109 121),Z3339,(R (R (R Z642 u5 5) u15 15) u29 29)⟩,⟨(R u85 Z1060 85),Z2358,Z3652,(R u85 Z1060 85)⟩,⟨Z1440,Z2636,Z3827,Z1440⟩⟩,⟨⟨Z405,(R u37 Z1913 37),(R u121 Z3138 121),Z4047⟩,⟨Z883,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3447,Z883⟩,⟨(R u85 Z1109 85),Z2387,Z3713,(R u85 Z1109 85)⟩,⟨Z1518,(R u56 Z2766 56),Z3864,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1729,(R u56 Z2875 56),Z3916⟩,⟨Z476,(R u101 Z1998 101),(R u127 Z3239 127),Z4151⟩,⟨Z936,Z2276,Z3521,Z936⟩,⟨Z1235,Z2485,Z3761,Z1235⟩⟩,⟨⟨(R u36 Z151 36),Z1785,(R u121 Z2938 121),Z3951⟩,⟨Z502,(R (R Z2058 u100 100) u120 120),Z3320,Z502⟩,⟨(R (R Z1015 u28 28) u52 52),Z2340,Z3614,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1325,(R Z2589 u122 122),Z3789,Z1325⟩⟩,⟨⟨Z287,(R u37 Z1875 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4023⟩,⟨(R (R Z670 u69 69) u79 79),Z2135,Z3401,(R (R Z670 u69 69) u79 79)⟩,⟨Z1076,Z2367,Z3658,Z1076⟩,⟨(R u85 Z1481 85),Z2643,Z3831,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z447 65),(R u101 Z1937 101),Z3158,Z4116⟩,⟨Z898,(R u108 Z2204 108),Z3491,Z898⟩,⟨(R u85 Z1158 85),(R u127 Z2414 127),Z3721,(R u85 Z1158 85)⟩,⟨Z1533,Z2771,Z3872,Z1533⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
