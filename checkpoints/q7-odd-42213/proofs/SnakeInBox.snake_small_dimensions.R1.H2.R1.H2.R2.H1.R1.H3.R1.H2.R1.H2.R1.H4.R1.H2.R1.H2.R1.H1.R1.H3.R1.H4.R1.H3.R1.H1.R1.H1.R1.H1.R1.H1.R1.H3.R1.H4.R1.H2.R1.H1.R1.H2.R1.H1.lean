import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155503644696) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 1794255) (lf 811059)) (node (node (lf 92919001325701) (lf 100067638165556) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 22817685572) (lf 141304358969569)) (node (node (lf 86321931657349) (lf 136354877866086) (lf 86321931657349) (lf 86321931657349)) (lf 1396149973036711958) (lf 123710025195735) (lf 3260715)) (node (lf 14966841499) (lf 17114325167) (lf 843877) (lf 3342691))) (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 15906611405) (lf 17181909208)) (node (node (lf 13892722831) (lf 125356540198966) (lf 13892722831) (lf 13892722831)) (lf 16040452239) (lf 122060287959238) (lf 3326211)) (node (lf 1253401) (lf 12819341499) (lf 9371954918371161194702) (lf 3506487)) (node (lf 6509830161) (lf 1630403) (lf 1925347) (lf 3424627))) (node (node (node (lf 13221666949) (lf 1335363) (lf 13221666949) (lf 13221666949)) (lf 96768365985928) (lf 16040714439) (lf 1711436586065690684)) (node (node (lf 7674638256168252850316) (lf 1925187) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 14832853203) (lf 3293463)) (node (lf 972865490711117960) (lf 4094009373) (lf 9445746397715736690848) (lf 3195211)) (node (lf 811043) (lf 6912860231) (lf 9298226494919463764140) (lf 3506557))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 14027448465) (lf 1720444884831944766)) (node (node (lf 1946329107) (lf 139652339056726) (lf 1946329107) (lf 1946329107)) (lf 1387141674136125476) (lf 1008927827197264028) (lf 3326241)) (node (lf 10478020867438799962132) (lf 1135011022429847708) (lf 129757741613220) (lf 3359067)) (node (lf 125905692598437) (lf 663623) (lf 16040960209) (lf 125353990062096)))) (node (node (node (node (lf 548871) (lf 15771828248) (lf 548871) (lf 548871)) (lf 127005338443943) (lf 1679437) (lf 2056403)) (node (node (lf 9887797121270329483268) (lf 123157382692916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 22817570836) (lf 17249050849)) (node (node (lf 702645114753925252) (lf 16644923512) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015642841255) (lf 140202833862871) (lf 3211569)) (node (lf 999903581619568782) (lf 1441185969645944864) (lf 843817) (lf 3178861))) (node (node (node (lf 4630585349) (lf 15771861020) (lf 4630585349) (lf 4630585349)) (lf 2751766537) (lf 1695823) (lf 8389615675)) (node (node (lf 927837190414786694) (lf 136351656640566) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288703017) (lf 136903762043033) (lf 3514795)) (node (lf 1261025489527685140) (lf 16845889723) (lf 1585320401457250336) (lf 3277117)) (node (lf 15100813469) (lf 630853) (lf 68726792429613) (lf 3375481))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 16040714383) (lf 139105067049149)) (node (node (lf 1812111379) (lf 16644595832) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 14967070875) (lf 3424537)) (node (lf 1270064576834265106) (lf 68723570810909) (lf 15504023779) (lf 3342667)) (node (lf 1859747) (lf 56630687948871) (lf 69826438094895) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 15101206673) (lf 141304358887615)) (node (node (lf 1946361877) (lf 15772418144) (lf 1946361877) (lf 1946361877)) (lf 1387141674136010772) (lf 1135030266232406172) (lf 3162407)) (node (lf 121506572230805) (lf 8523341883) (lf 6912794663) (lf 3293535)) (node (lf 99517413499013) (lf 5436383241) (lf 17248919761) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 7315497029) (lf 1728691)) (node (node (lf 95118293049477) (lf 15772057652) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 1540282755446358038) (lf 3187075)) (node (node (lf 30238247673863) (lf 17047576702) (lf 30238247673863) (lf 30238247673863)) (lf 12752183462) (lf 17114603743) (lf 3391797)) (node (lf 18143888220177) (lf 175926021586976) (lf 991273) (lf 3211631))) (node (node (node (lf 4630814725) (lf 11274616867) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 6375989319) (lf 16980599003)) (node (node (lf 82209907429036952849072136) (lf 14362894422) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524493969) (lf 136354006220952) (lf 3178765)) (node (lf 119307817394325) (lf 1548349) (lf 123710025179297) (lf 3440961)) (node (lf 88521223381137) (lf 6778626117) (lf 15906676909) (lf 3506553))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 53331750412305) (lf 1153060609606910172)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 139103322218715) (lf 3195163)) (node (lf 102814874558611) (lf 139100906021021) (lf 6778806309) (lf 3424597)) (node (lf 55528894308389) (lf 127007486173319) (lf 16040911023) (lf 83572547584016))) (node (node (node (lf 2751602697) (lf 123156577386536) (lf 2751602697) (lf 2751602697)) (lf 11879686285) (lf 745555) (lf 1153061709118554302)) (node (node (lf 29139004465157) (lf 126459138850916) (lf 29139004465157) (lf 29139004465157)) (lf 103366241173652) (lf 53332690001999) (lf 3326247)) (node (lf 6936696433977169445004) (lf 69823216705591) (lf 127008828350631) (lf 3408225)) (node (lf 6641602578041397330052) (lf 647245) (lf 140753462198448) (lf 10200834072)))) (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 15906513101) (lf 17181909208)) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 11745419407) (lf 122610110881991) (lf 3252619)) (node (lf 47832446984199) (lf 4094124083) (lf 140202699579599) (lf 3359031)) (node (lf 6509830173) (lf 581699) (lf 876643) (lf 3342703))) (node (node (node (lf 13221568645) (lf 12214255651) (lf 13221568645) (lf 13221568645)) (lf 96768366002340) (lf 14966989007) (lf 16846119099)) (node (node (lf 114909770817673) (lf 15302418532) (lf 114909770817673) (lf 114909770817673)) (lf 11879686313) (lf 6376087579) (lf 3326229)) (node (lf 972865490711117960) (lf 68723570860085) (lf 9445746397716005191888) (lf 3375433)) (node (lf 1335331) (lf 112163408068740) (lf 139104127590605) (lf 3375485))) (node (node (node (lf 11208351879) (lf 1925283) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 6510223377) (lf 1153060608667254972)) (node (node (lf 1220629) (lf 14362173526) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 123709890863261) (lf 3440925)) (node (lf 981886983818403986) (lf 139100905906333) (lf 129757741859012) (lf 3408215)) (node (lf 88255274378863047984037892) (lf 1035941177349128326) (lf 140203773452495) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 15771959336) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 14698602707) (lf 141304359002361)) (node (node (lf 83417800140907063963435012) (lf 138553766936676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1499191) (lf 69825364418639) (lf 3506473)) (node (lf 8117414155484147122316) (lf 17114325179) (lf 127008761233574) (lf 3539297)) (node (lf 30239724216359) (lf 1679555) (lf 140753327751344) (lf 100065759117336))))) (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 1925327) (lf 679987)) (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 22817685524) (lf 17249067233)) (node (node (lf 99516339658901) (lf 138553901154406) (lf 99516339658901) (lf 99516339658901)) (lf 1396146124410372118) (lf 140202833862875) (lf 3309867)) (node (lf 104464343318670) (lf 1144019321196298414) (lf 6913040425) (lf 3424613))) (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 14832738445) (lf 2056315)) (node (node (lf 11745222791) (lf 126456051843126) (lf 11745222791) (lf 11745222791)) (lf 1450033) (lf 122060220809414) (lf 3350935)) (node (lf 18143619768341) (lf 12685107355) (lf 1843297) (lf 3522871)) (node (lf 10625756950164750401552) (lf 1728707) (lf 2056427) (lf 3506547))) (node (node (node (lf 13221798021) (lf 1597603) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 13893165199) (lf 208915598884924)) (node (node (lf 7674638256168252850312) (lf 1597547) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 16846135515) (lf 3326231)) (node (lf 1269787) (lf 8389107757) (lf 9445746396616225063072) (lf 3244363)) (node (lf 1351843) (lf 6912925767) (lf 1957999) (lf 3539325))) (node (node (node (lf 22541666164743) (lf 17046683683) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 15101206733) (lf 1720444884026638398)) (node (node (lf 3556941843) (lf 125359358771296) (lf 3556941843) (lf 3556941843)) (lf 1387141674136125460) (lf 1135030266232520860) (lf 3178789)) (node (lf 10478020867438799912972) (lf 1135011022027194524) (lf 1892455) (lf 3391835)) (node (lf 99517145063557) (lf 5436399625) (lf 16040960177) (lf 126453501706256)))) (node (node (node (node (lf 286739) (lf 136349643374616) (lf 286739) (lf 286739)) (lf 100616656707719) (lf 5436448837) (lf 2056371)) (node (node (lf 86321394720901) (lf 125356405981236) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 1761367) (lf 17249018081)) (node (node (lf 810733704834072708) (lf 16912449643) (lf 810733704834072708) (lf 810733704834072708)) (lf 104465887019174) (lf 15101321431) (lf 3244337)) (node (lf 122058542678158) (lf 175926021685296) (lf 991333) (lf 3244397))) (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (lf 3288670217) (lf 5436465223) (lf 8523833435)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 136904298930329) (lf 3547567)) (node (lf 1261021641035644936) (lf 12550824091) (lf 193520556818464) (lf 3350935)) (node (lf 10805780625) (lf 6778626117) (lf 13429720636300764741676) (lf 3408249))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 8781650092566125265038) (lf 141304224653533)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 14698569883) (lf 3490073)) (node (lf 10537361555) (lf 95509714816837451367415836) (lf 8634112179769926238370) (lf 3178833)) (node (lf 1351717) (lf 56630687883271) (lf 13503516619794991923246) (lf 3441023))) (node (node (node (lf 1677795333) (lf 11274838056) (lf 1677795333) (lf 1677795333)) (lf 7315234829) (lf 1008921229322190992) (lf 140204578824415)) (node (node (lf 29138736029701) (lf 136354475212896) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995749) (lf 1826911) (lf 3211559)) (node (lf 121506572230797) (lf 4228309039) (lf 61029808136231) (lf 3318163)) (node (lf 125906229502117) (lf 565257) (lf 17248919729) (lf 138548129792016)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 7315496973) (lf 137454121795762)) (node (node (lf 112711552966797) (lf 136351522422836) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 47830433718279) (lf 138555109113976) (lf 47830433718279) (lf 47830433718279)) (lf 104465887019174) (lf 140202699612375) (lf 3424565)) (node (lf 2214830105) (lf 175925887369248) (lf 1621361843396968488) (lf 3244399))) (node (node (node (lf 9463472261) (lf 11275624488) (lf 9463472261) (lf 9463472261)) (lf 97318121824393) (lf 7449731143) (lf 16980598971)) (node (node (lf 114908697059469) (lf 15033172035) (lf 114908697059469) (lf 114908697059469)) (lf 11879702697) (lf 136354476007576) (lf 3522833)) (node (lf 119307280490633) (lf 4094124085) (lf 123709890961617) (lf 3506497)) (node (lf 123705863938201) (lf 6778560517) (lf 16980484301) (lf 3539321))) (node (node (node (lf 9597689991) (lf 15436374118) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 6510223437) (lf 1153060609606910140)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 123709890977949) (lf 3277083)) (node (lf 120407060603027) (lf 103915996946589) (lf 6778560549) (lf 3490133)) (node (lf 29140078338053) (lf 127008023044231) (lf 17114718415) (lf 85771570872336))) (node (node (node (lf 2751668233) (lf 125355600674856) (lf 2751668233) (lf 2751668233)) (lf 15906250925) (lf 679955) (lf 1153061709118423230)) (node (node (lf 1946329093) (lf 15301697636) (lf 1946329093) (lf 1946329093)) (lf 99517749035156) (lf 69825498701911) (lf 3375401)) (node (lf 8117288054694580748428) (lf 69823216672815) (lf 131407143297191) (lf 3440993)) (node (lf 8412526040113757855906) (lf 745549) (lf 130857723101360) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 14832738501) (lf 2097401)) (node (node (lf 9731956871) (lf 13087719478) (lf 9731956871) (lf 9731956871)) (lf 16040452263) (lf 999917878962176198) (lf 3260675)) (node (lf 10256632912558071889926) (lf 8254890043) (lf 14967038159) (lf 3408183)) (node (lf 2214797329) (lf 680003) (lf 1007723) (lf 3482023))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 11074117765) (lf 11074117765)) (lf 792726454291169416) (lf 16040730831) (lf 9372081034554964132026)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686289) (lf 6107586587) (lf 3211543)) (node (lf 118757994471572) (lf 4094074925) (lf 8302034753247350751392) (lf 3408201)) (node (lf 303139) (lf 125357547602052) (lf 139104127590573) (lf 3391869))) (node (node (node (lf 13355835527) (lf 16643981347) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 12396644407632502292496) (lf 2089087)) (node (node (lf 15944596496403) (lf 15772336214) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 139103322218653) (lf 3490077)) (node (lf 1286173) (lf 851282596235411612) (lf 129757741858980) (lf 3424599)) (node (lf 88255274414894044026257412) (lf 5436399685) (lf 140203773452463) (lf 100065222246416))) (node (node (node (lf 92919001325703) (lf 136350717116456) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 14430134419) (lf 17249067261)) (node (node (lf 86321931657363) (lf 139653278580836) (lf 86321931657363) (lf 86321931657363)) (lf 34638307680295) (lf 12913153249393756520526) (lf 3162411)) (node (lf 8117414157133615890572) (lf 12819292335) (lf 130857387475110) (lf 3195235)) (node (lf 30239321546759) (lf 1794253) (lf 1007699) (lf 10201096216))))) (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 1794243) (lf 1666398938913718322)) (node (node (lf 684626317392527492) (lf 13087703092) (lf 684626317392527492) (lf 684626317392527492)) (lf 3288719399) (lf 186922480205844) (lf 17249050873)) (node (node (lf 99516071190661) (lf 139653412798566) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036613654) (lf 15101321435) (lf 3326251)) (node (lf 122056529363086) (lf 4228358177) (lf 991335) (lf 3359079))) (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 3288670247) (lf 15906480269) (lf 8523849851)) (node (node (lf 13892706439) (lf 12214689846) (lf 13892706439) (lf 13892706439)) (lf 3288719401) (lf 136904298930391) (lf 3416479)) (node (lf 13745439023113) (lf 16845873339) (lf 53332689952801) (lf 3359035)) (node (lf 10805813401) (lf 1859779) (lf 1941613) (lf 3539315))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483375) (lf 16040845519) (lf 1711436586065690684)) (node (node (lf 7674638256168252833928) (lf 1925315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 14832853147) (lf 3375385)) (node (lf 1270046982634954770) (lf 8389107741) (lf 6913040483) (lf 3260747)) (node (lf 1368227) (lf 5839052807) (lf 69826438291535) (lf 3359103))) (node (node (node (lf 1677795335) (lf 17046986878) (lf 1677795335) (lf 1677795335)) (lf 3020201997) (lf 123709085556881) (lf 141304358985967)) (node (node (lf 15944596496389) (lf 126458870415456) (lf 15944596496389) (lf 15944596496389)) (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3227941)) (node (lf 86322065875085) (lf 1564735) (lf 7449927751) (lf 3490139)) (node (lf 125906229469349) (lf 581641) (lf 17248936145) (lf 9664552976)))) (node (node (node (node (lf 9518817198302440767492) (lf 138548666662936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 7315529805) (lf 1859795)) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 52232641372183) (lf 1157564759124410592)) (node (node (lf 30238247673875) (lf 16913358972) (lf 30238247673875) (lf 30238247673875)) (lf 12752183474) (lf 140202833862863) (lf 3309873)) (node (lf 122058542629006) (lf 175926021685280) (lf 8120999977) (lf 3309933))) (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 6376005711) (lf 8523833403)) (node (node (lf 26940249612297) (lf 139650191573046) (lf 26940249612297) (lf 26940249612297)) (lf 3288670225) (lf 136354476007638) (lf 3383707)) (node (lf 1261025489527685128) (lf 16845856923) (lf 1585320401457250336) (lf 3375425)) (node (lf 15100813465) (lf 827461) (lf 16980484325) (lf 3424633))) (node (node (node (lf 2617434119) (lf 15301640227) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 1712209) (lf 141304224522429)) (node (node (lf 5570224147) (lf 16913031292) (lf 5570224147) (lf 5570224147)) (lf 12282405043) (lf 16846119067) (lf 3522841)) (node (lf 12550643867) (lf 103916399665309) (lf 1876069) (lf 3375445)) (node (lf 29140078370853) (lf 127008023109831) (lf 17114718439) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 11879686309) (lf 1728595) (lf 140204578824383)) (node (node (lf 1677893637) (lf 138553498501216) (lf 1677893637) (lf 1677893637)) (lf 103915996881045) (lf 53332690034775) (lf 3227943)) (node (lf 88521223348365) (lf 8523341879) (lf 13208364209366475784230) (lf 3342687)) (node (lf 125905692565637) (lf 663561) (lf 17248690353) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 14027432133) (lf 2039929)) (node (node (lf 918828891648401540) (lf 138550545711156) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 1540282755446259734) (lf 3219847)) (node (node (lf 47832447000599) (lf 139654620758136) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 14967070935) (lf 3506485)) (node (lf 53328528777241) (lf 1597507) (lf 893035) (lf 3285391))) (node (node (node (lf 10000343173) (lf 12080021539) (lf 10000343173) (lf 10000343173)) (lf 97318121808009) (lf 7449862223) (lf 17114816731)) (node (node (lf 114908697059465) (lf 15033983072) (lf 114908697059465) (lf 114908697059465)) (lf 11879702673) (lf 1794139) (lf 3178773)) (node (lf 119307817394313) (lf 4094124061) (lf 123709890961569) (lf 3522881)) (node (lf 123705863938193) (lf 125907840311429) (lf 16980484269) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1925155) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 5436448785) (lf 1153060609606779068)) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 139103053766813) (lf 3293467)) (node (lf 12550627475) (lf 139100905971885) (lf 59930162274341) (lf 3539285)) (node (lf 55528894341157) (lf 1035945575865442498) (lf 17114718383) (lf 9663963152))) (node (node (node (lf 79790579942186610048679940) (lf 126455112319016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992677) (lf 6107619411) (lf 1153061708313116862)) (node (node (lf 3557007381) (lf 15772450916) (lf 3557007381) (lf 3557007381)) (lf 846776247694688404) (lf 69825498701903) (lf 3424553)) (node (lf 8117414157133615939732) (lf 12819325111) (lf 130857387704518) (lf 3490145)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 1153052362329948336) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 15906480325) (lf 17181909208)) (node (node (lf 113809185431687) (lf 117659958689846) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 122060287959250) (lf 3293443)) (node (lf 10256777027746147745798) (lf 4228341787) (lf 17114587351) (lf 3424567)) (node (lf 53328528744465) (lf 811075) (lf 1941739) (lf 3359091))) (node (node (node (lf 13221601413) (lf 548899) (lf 13221601413) (lf 13221601413)) (lf 92919873962120) (lf 14027448463) (lf 2072701)) (node (node (lf 7674566190327676371080) (lf 15436636262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879653521) (lf 12765696389844703002650) (lf 3227927)) (node (lf 118757524668552) (lf 4094074909) (lf 9445746397716005191840) (lf 3424585)) (node (lf 319523) (lf 1630279) (lf 130307497500845) (lf 3416479))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 15101206735) (lf 1720444884832075870)) (node (node (lf 1677893651) (lf 136353804124246) (lf 1677893651) (lf 1677893651)) (lf 33538661834773) (lf 139103053652125) (lf 3522845)) (node (lf 33537051025429) (lf 1135011022429913260) (lf 125909249589412) (lf 3490135)) (node (lf 99517413531813) (lf 581701) (lf 9372022478413690945710) (lf 117657408552976))) (node (node (node (lf 84122371432581) (lf 138549740404776) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 14698569875) (lf 141304359002337)) (node (node (lf 99516071190675) (lf 15435915366) (lf 99516071190675) (lf 99516071190675)) (lf 34638307680279) (lf 12913288357932669026382) (lf 3195179)) (node (lf 12819062927) (lf 140200551833775) (lf 1071983720075411622) (lf 3228003)) (node (lf 56628540153895) (lf 1925325) (lf 1007667) (lf 13087473688))))) (node (node (node (node (node (lf 286727) (lf 10201423896) (lf 286727) (lf 286727)) (lf 96218610196615) (lf 1053962173398220994) (lf 2056419)) (node (node (lf 756688309476966532) (lf 117659824472116) (lf 756688309476966532) (lf 756688309476966532)) (lf 4228259887) (lf 186922480205844) (lf 141304224751841)) (node (node (lf 99516339626117) (lf 16643981419) (lf 99516339626117) (lf 99516339626117)) (lf 11437260579116744491030) (lf 123710025162959) (lf 3178801)) (node (lf 122058542678170) (lf 4094042145) (lf 8121016361) (lf 3342697))) (node (node (node (lf 2483101701) (lf 10469859356) (lf 2483101701) (lf 2483101701)) (lf 3288670245) (lf 8707854109071898083468) (lf 8389615707)) (node (node (lf 13892968591) (lf 15772074038) (lf 13892968591) (lf 13892968591)) (lf 3288719377) (lf 123709622509721) (lf 3449251)) (node (lf 18143619751945) (lf 12819325083) (lf 193520556818512) (lf 3440955)) (node (lf 10805813393) (lf 1613893) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 876591) (lf 14966972559) (lf 208915598770236)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 14967070931) (lf 3408153)) (node (lf 1270064574820999186) (lf 68723570810925) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 1466531) (lf 6912794631) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 98967321215016) (lf 13745036271621) (lf 13745036271621)) (lf 7315234853) (lf 14027432081) (lf 141304358985919)) (node (node (lf 29139004497941) (lf 15033262176) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 1135028616763637916) (lf 3309861)) (node (lf 103914386186389) (lf 4228341815) (lf 7449927719) (lf 3211615)) (node (lf 125905424130181) (lf 663621) (lf 17248936113) (lf 15771762704)))) (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 5436448781) (lf 1859763)) (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 1540282755446358086) (lf 3162371)) (node (node (lf 47830433718291) (lf 17046683755) (lf 47830433718291) (lf 47830433718291)) (lf 12282380454) (lf 15101321423) (lf 3375413)) (node (lf 1318945) (lf 1441185969645944864) (lf 827433) (lf 3342701))) (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 97318121824421) (lf 7449747535) (lf 17114833147)) (node (node (lf 44533509398537) (lf 14362001475) (lf 44533509398537) (lf 44533509398537)) (lf 11215841098488869093392) (lf 123159866687640) (lf 3211529)) (node (lf 1261025489527668744) (lf 9224227824150620029082) (lf 193520556703776) (lf 3408193)) (node (lf 15100813457) (lf 565253) (lf 15906676941) (lf 3449251))) (node (node (node (lf 4764917767) (lf 15302156388) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 6510223439) (lf 139104127525053)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 9224371956933029675162) (lf 3162395)) (node (lf 14698127515) (lf 139100906021045) (lf 7315693667) (lf 3391829)) (node (lf 29139809902597) (lf 118211393151111) (lf 16040911055) (lf 3539327))) (node (node (node (lf 1677860873) (lf 117659019165736) (lf 1677860873) (lf 1677860873)) (lf 12685025453) (lf 712787) (lf 1153061709118554334)) (node (node (lf 3556974613) (lf 139653010145376) (lf 3556974613) (lf 3556974613)) (lf 103366241173668) (lf 69825498701915) (lf 3309863)) (node (lf 121508719763613) (lf 8523341871) (lf 131407143526599) (lf 3375457)) (node (lf 125906229436549) (lf 1477224662940811272) (lf 140753462198480) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 14832771277) (lf 3080313)) (node (node (lf 918828892453707908) (lf 139650057355316) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 119311441748167) (lf 3227907)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 4228358203) (lf 17114587355) (lf 3522869)) (node (lf 2214830097) (lf 565315) (lf 909419) (lf 3309935))) (node (node (node (lf 11074084997) (lf 12080930868) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 14027448519) (lf 17114816699)) (node (node (lf 114910844559503) (lf 15301640259) (lf 114910844559503) (lf 114910844559503)) (lf 97318390276241) (lf 6376087635) (lf 3227925)) (node (lf 87971199090824) (lf 8389107771) (lf 141302345474257) (lf 3547567)) (node (lf 123705863905425) (lf 125358017388738) (lf 15906480301) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1335403) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 53331750395921) (lf 1139548160517701820)) (node (node (lf 945853788618653843) (lf 126458199326806) (lf 945853788618653843) (lf 945853788618653843)) (lf 12550824083) (lf 139103322218701) (lf 3391773)) (node (lf 14698111123) (lf 139100905971869) (lf 13134568224772871192612) (lf 3359063)) (node (lf 55528894275589) (lf 963883583311200390) (lf 16040714415) (lf 92368640737296))) (node (node (node (lf 84122371432583) (lf 11275165736) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 5839151123) (lf 1148555359906676926)) (node (node (lf 3556941829) (lf 136354743648356) (lf 3556941829) (lf 3556941829)) (lf 103366241058964) (lf 69825364451415) (lf 3457321)) (node (lf 8117414157133615939724) (lf 140200551866551) (lf 130857387704486) (lf 3514795)) (node (lf 1368103) (lf 1695949) (lf 140753461969072) (lf 98966247473176)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 13758931085) (lf 2040024)) (node (node (lf 11745239183) (lf 123157516910646) (lf 11745239183) (lf 11745239183)) (lf 16040583343) (lf 118761685926086) (lf 3318163)) (node (lf 10256777044238822162438) (lf 94905178124558541550665754) (lf 17114587343) (lf 3473719)) (node (lf 6509830169) (lf 1614019) (lf 1958123) (lf 3391859))) (node (node (node (lf 11074183301) (lf 1597475) (lf 11074183301) (lf 11074183301)) (lf 96768366002312) (lf 14966972615) (lf 208915598884972)) (node (node (lf 7674638247921714299016) (lf 876611) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 797232803100295312) (lf 14967087323) (lf 3277079)) (node (lf 118757994471560) (lf 8389107765) (lf 9445746397716005126304) (lf 3162443)) (node (lf 417827) (lf 5839118407) (lf 139104127393965) (lf 3441021))) (node (node (node (lf 891803995215036551) (lf 16912449571) (lf 891803995215036551) (lf 891803995215036551)) (lf 3288702989) (lf 123709085573265) (lf 1720444884832075838)) (node (node (lf 29139004465171) (lf 138552827412566) (lf 29139004465171) (lf 29139004465171)) (lf 33538661720085) (lf 1135030266232520908) (lf 3244321)) (node (lf 33537319477269) (lf 1135011022429913244) (lf 1062975421309026468) (lf 3539287)) (node (lf 95119098552453) (lf 4765294601) (lf 17248936173) (lf 123154966773776))) (node (node (node (lf 92918464454789) (lf 139649252048936) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 981902380672499858) (lf 17249067257)) (node (node (lf 99516339626131) (lf 15772467302) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036711974) (lf 12913288357382577635406) (lf 3244331)) (node (lf 14966546575) (lf 17114325175) (lf 8121016421) (lf 3309923)) (node (lf 56628540203047) (lf 1695939) (lf 811091) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123a48cc3c3091d 0x1dca1e4c3c909e2 0x14ac48dc6c90f5e 0x7a41a982f6923b) (w 0xb34186491f820e 0x41c0f182f69243 0x249631286609247 0x5c2493c46f0921)) (q (w 0x1202494c27504ee 0x24b631f892b8bf6 0xb8a497c5fb0cc1 0x24ce161893181de) (w 0x1c6249ac7c70ead 0x24e636289378f8e 0x3bc16181290602 0x24f63de87ba9277))) (q (q (w 0x106c0bc493f8ee2 0x7e417f4179883e 0x1bfc0ec824906e6 0x1a5c34886990dc6) (w 0x2a24a0c00d0d1e 0x183c2bb42a18542 0x251608a81289287 0xc024a3c9350d89)) (q (w 0x1c844a4c6610bfa 0x1d7435386a90f96 0x1414203494b8eb6 0x180c248494d8a1e) (w 0x25461618300929f 0xe0a4a9c62f0ca1 0x120a4aac2d705aa 0x414010495788de)))) (q (q (q (w 0x1f1c3e2495981fa 0xb8a4aec7b912b7 0x19e44a9495f81ce 0x22542d6888a92a7) (w 0x1b5e3de86d692c3 0x185c3e287c70f51 0x1d5c3e3874c92c7 0x1c4c3d786d892cb)) (q (w 0x259e3de872e8db3 0x19524b4c7b70e81 0x1f1c3b7496b8c5e 0x14b44b7c7c512db) (w 0x25ce4b2848492e3 0x1e76356879d0c09 0x1c4a4bac38104ad 0xdfc18849778f5e))) (q (q (w 0x25ee1bf830c92f3 0x1dc44bec7bd0e9d 0x26062d6855892ff 0x14a44b6c96d0ead) (w 0x26164b6848e9307 0x1ccc4c3c7770ee9 0x262e4b387109313 0x1ebc3a843898712)) (q (w 0x263e285849c931b 0x15724c8c5fb0cb9 0x18bc329499383ca 0x265e1b68660932b) (w 0x1cb24ccc20f00bd 0x15fc471499b8f8e 0x267e3e387b8933b 0x1cb208dc6bb0235))))) (q (q (q (q (w 0x6940c149a1926e 0x26960d281849347 0x19624d3c2c305c9 0x1a7c36049a98b5a) (w 0x1b6e35486da8d83 0x1dd430b86a90f61 0x1c0c3b587469357 0x95a4d6c24907ea)) (q (w 0xc3a4d7c59f0baa 0xb4417849b18416 0x1a9c3a884889367 0x9243518704936b) (w 0x1c443de87aa8e0b 0x269c4dcc617136f 0x26f6497848e9377 0x17a4dfc20b0621))) (q (q (w 0xd5c32a49c18416 0x27161b283909387 0x4e24e3c51d0939 0x1e9c35e49c9834a) (w 0x272e16682f08d7b 0x95a361c6a30d85 0x1ef438849cd84da 0x21744648020939f)) (q (w 0x27462d986589193 0x1ddc38a49d389ba 0x121417289d58ea6 0x14ba4ecc2c313af) (w 0xd5c17849db92fe 0x277e102831093bb 0x1f124f0c37704ad 0x276c244499b9336)))) (q (q (q (w 0x278e3bb875293b7 0x186a4f2c9d50909 0x71411e49e78cf2 0x1ebc3d649e98386) (w 0x1eaa4f6c73113d7 0x185c24289ef92fa 0x62a4f9c46f13e3 0x142c25049f58a22)) (q (w 0x27e63e3878493ef 0x17ba4fdc62b0cc1 0x184418749fd8b5a 0x280626b853893ff) (w 0x922501c6030909 0x83c11f4a058e06 0x270e26d89c2940f 0x28262da82b90bf1))) (q (q (w 0x20ea505c92f0921 0x28360e281c7061e 0xe324eec2cd13b9 0x25dc3df4a0f9342) (w 0x28463d787be92ef 0xba4509c9770c85 0x285e2e085f2942b 0x190c312867f11c1)) (q (w 0xbfc49b87b89433 0x286e312836d0c86 0xbfa50ec67f101d 0x283c17f4a1f86da) (w 0x259c3dd4a0f86da 0x1cc2510c38d12cf 0x148237ac6f50f5e 0x60c21f84c98992)))))) (q (q (q (q (q (w 0x18e43094a238316 0xd2450982e0944b 0x28a630182e2944f 0x1862515c6851019) (w 0x63c0c54a2d8d0a 0x286c50e4a2f8a5e 0x1e42518c2c3067e 0x28ce2e583f512d2)) (q (w 0x1aa43e5875d1379 0xbfc38e87210d4e 0x18624dec36d09e6 0x1ebc3ad4a358cfe) (w 0x123c51cc7cb146f 0x26f42fe8603132e 0x1ebc39e49bd89e6 0x19ba51ec7731477))) (q (q (w 0x1ebc38e4a3f8c5e 0xbfc521c7cb1483 0x1e9c34b4a458cc2 0x292600686ff148f) (w 0x95a525c5591005 0x1d0a526c34f06aa 0x291e1fa800d148e 0x249432e836f0b95)) (q (w 0xca431d4a4f8c4a 0x294616a8613061a 0x184c06b832d0c75 0x1eec3214a5385a2) (w 0x24fc3214a558d4a 0xb8252cc52f14af 0xb341794a5b8586 0x297e279848e94bb)))) (q (q (q (w 0xe9c1d685a51495 0x1d343dc84810c7e 0x189424787570d5a 0x1cea525c46f09e6) (w 0x2872530c74f0f7a 0x1a141de880d1496 0x1fc1204a1d8ae2 0x53c26a84ce9497)) (q (w 0x29961b6839094c7 0xbc2533c5b90ab5 0xb0c17f4a698662 0x29b60d3818a94d7) (w 0x29be1a8835904ad 0xe0a538c96f0cc1 0x29ce0c58185064e 0x35a350c6a30d41))) (q (q (w 0x264c40146a385a2 0x9024c9c3a7075a 0x29d60f2855b0bd6 0x276a53bca310fed) (w 0x119c06c87d10342 0x95c31c840714a6 0x71411781dd0be6 0x29e616886131012)) (q (w 0xb3c309832505dd 0x29ee12082b904ae 0x294c3df80d91369 0x184c2d286390c7e) (w 0x8412b82d114f2 0x125c53d81e303ba 0x203c3fb86250c3e 0x7141d0867f1462))))) (q (q (q (q (w 0x2034404805d03ee 0xbdc53b49b58ff2 0x17ec06c86430662 0x1d3c3dd84810912) (w 0x8c41f7873b0d4a 0x7dc1de89b500c2 0x29da4dac7f9101a 0x20340fb89b51326)) (q (w 0x180c17f49b58ff2 0xd141c74a778902 0x172c000828901f2 0x1ad435d8791023a) (w 0x1cfc3a086910d2a 0x180c23983f5060e 0x120424484ef0a4a 0x1cbc3a889250cbe))) (q (q (w 0x1a9435387190f8a 0x1ee43dd87bf0d5a 0x18944c985a50c7e 0x203c3fb85f306da) (w 0x1f4433f8a31057a 0x1134229844f08b2 0x83410487f9136a 0x15c42b981f70ac6)) (q (w 0x1ffc1e687fb100e 0x9d412b4307901a 0x248417982f106ea 0xaa4124438f859a) (w 0xe341c9836906de 0x14941c787f7067e 0x1a7c3c88703149e 0xfd43a087470d2a)))) (q (q (q (w 0x1204244847101b2 0x201c3f888090ac6 0x1cbc33f880f0ff6 0x3fc010469f8f92) (w 0x1fbc16682f1020e 0xcc419f83450fee 0x264e16986128e07 0x101c12b84790c72)) (q (w 0x200c2ac85af0b62 0x18e640483a7075a 0x1a94229844f0d3d 0x1efc35387510f76) (w 0x203c31287030c86 0xe3c3fb469f8cfe 0x1a7c1f7822905c2 0x1204244860301b2))) (q (q (w 0x1cec38987510c72 0x1eec3df86a50d4e 0xe8410c87030c86 0x15c402e81c5077a) (w 0x1fd43ff83cd1012 0x203c3128a1d060e 0x18e6342880d0cfe 0x197a34fc771145d)) (q (w 0x1c7435387cb0b96 0x1c7652282ff09ea 0x120424183af01f1 0x1e4438e86030596) (w 0x1bf434886950d6a 0xcdc1a282490df6 0x1eec31f864304d2 0x26d61b686250e9e))))))) (q (q (q (q (q (q (w 0x114c22784ef1465 0x1f2434f89250cbe 0x28c41b689b50d4a 0xa6414b82130ff2) (w 0x203c31286390506 0x1fc40fb85630cfe 0x1a1440687fb100e 0x12041d385588c73)) (q (w 0x26d649a87b88d3f 0x1c8450ec7770eb9 0x26ce07f89b2945f 0x2492518c2d304ad) (w 0x1f2c2958643070a 0x1a9c53cc76f0f72 0x123c3ab875b0d5a 0x86253ec62508de))) (q (q (w 0x16942f982910e06 0x149c321863f089a 0x29fe0e2876f0f72 0x120c0a2c0c90289) (w 0x1d441fa8471097a 0x1a5435386d10e82 0x293c32187910f7e 0x14ac2278199070a)) (q (w 0x24941b486250a4e 0x1eec38186428d2b 0x102434a87710d4a 0x265c3fc8515080e) (w 0x13ac3fd88071012 0x1ab43b087c50c4a 0x29f43ff830714fe 0x1a14407880d0c4a)))) (q (q (q (w 0x158c1de83a10cfe 0x13ac2b9805d038a 0x18fa183c639087e 0xdb453546398c4a) (w 0x1b461b68a448d2b 0x14ba381c0f50905 0xc1c30d4741927e 0x14ac4c4838c860f)) (q (w 0x24fe4c2852a8ec3 0x123a4c2c33f05c5 0x28843214a4f88de 0x262e4c5838c94ff) (w 0x16dc2034a8185c6 0xe842fb85f1086e 0x2a1624584ae9507 0x17ba52bca570a55))) (q (q (w 0x14aa139c5f704e6 0x9cc2e04a8792da 0x18dc12b4a898bde 0x2a364b386409517) (w 0x1b32547ca2f0605 0x145424e46cd8d56 0x2a4e1d684889523 0x205a54ac3ad0901)) (q (w 0x11342974a9781d2 0x2a6e4c687be9533 0x16941d3863f0912 0x120a54ec55b0aba) (w 0x1d4c54fc6430bf6 0x1c5435386a90f7e 0x278c54947138e26 0x1a6434b800c9543))))) (q (q (q (q (w 0x1a9c3a884829547 0x190c17187bf0c06 0x29841f74aa58e26 0x1b1c0974a618912) (w 0x120c4b28a5e954f 0x180c2414aa988de 0x24740974aab85ca 0x3bc19f8aa4923b)) (q (w 0x2abe19f8642955b 0x2ac6433858f1115 0x61a559c19f025d 0x13cc53e4ab5829a) (w 0x184c06a818c94fb 0x1d4453b4ab78c76 0x1efc35686a70e32 0x10541dc4a778f72))) (q (q (w 0x2ae62ad85f30086 0x101c55dc4791449 0x16742d885af04ae 0x2afe55c8558957b) (w 0x1e62560c3ad1115 0xd0c19b8ac38e0a 0x21a41b68a0f0e3a 0x1c76312883110ee)) (q (w 0x283e22685a50be5 0x1efc562c52f0c7e 0x1d4435286a70ee2 0x1ee45624ac78e9e) (w 0x1edc3494ac98ede 0x165c2e5800d0f22 0x197c0df811109ea 0x2b2e17f8305132e)))) (q (q (q (w 0x18fa566c3ad1141 0xfd43dd8acf8822 0x1a6439787430d4a 0x172434b84ef0722) (w 0x197c33082470512 0x3b43e28acb001a 0x2b1c56484830d5a 0x4441cb819f0c4a)) (q (w 0x180c0df8305021a 0x364534424785fe 0x2b0424186430b93 0x1a942b0874f0f76) (w 0xe4410c872f045e 0x91c15182910bd6 0x71417f82c10c06 0x2ab41d3819f03ee))) (q (q (w 0xe42123c2f90c4a 0x1cb456486978546 0x1e241d685aa8d33 0x13d41fa873f0d22) (w 0xd0c2ca841109de 0x1dd4321863f0a56 0x1ccc35286a90f76 0xe5c31283910e5e)) (q (w 0x2b4622685f294d3 0x1aa43dd87751589 0x1aa639787330d4a 0x8407f80731029) (w 0xbbc06c803f025e 0x2b3410682cd05e2 0x1a9c36485591582 0x17cc226852f0ee6)))))) (q (q (q (q (q (w 0x14ba562c3a7038a 0x1a943b88ad387ce 0x2b562d2863f0f76 0xe341988345158a) (w 0x91c53482a30d52 0x158c34c86ad0e32 0x91e3128aad033e 0x7141098a310619)) (q (w 0x15c456a85588d53 0x24845664a69874e 0xd941b68a691582 0x1741d08aad048e) (w 0x67c31285710ae6 0x1aa41848abc848f 0x16742d881c50426 0xb3c077888094d3))) (q (q (w 0x2af456382570912 0x2af645385eb0b62 0x15642ad822f1571 0x2ae60e28209157a) (w 0xfbc22c8a6d0fb5 0x18fc3dd86a50e76 0x3a440c8abf0b4a 0xa440398ac70912)) (q (w 0x8644348299052e 0x7141de83a11572 0x18942b8857300ba 0x8bc10c4a6d879a) (w 0x16942ad8abf0522 0x29b41b68a770c7e 0x1740fb81c50742 0x67c31285710ae6)))) (q (q (q (w 0xfec1fe8a5094db 0x156c02180210772 0x29a65348a518ab2 0x187c24c849714da) (w 0x15c402e81c50742 0x91c32d863d079a 0x2ae62c7886694db 0x190c19889cb1561)) (q (w 0x14bc3b886a50f76 0x17cc244844d01de 0xca412b4abd958e 0xb3430989210b46) (w 0x36424441f383e6 0x2af65638abd158b 0xbba0f9c26d03e5 0x11643ec4acd859a))) (q (q (w 0x1a9c3df8643067e 0x2b564ed84890ea2 0x2b3456a80ef1561 0x2b560cf82bb04de) (w 0xb4c56bc3290c25 0x84c0e282570d52 0x2ab4166889095b3 0x2b5456c85a30c26)) (q (w 0x71424b8abd03e6 0x8340cf85710ae6 0x1aac39141f38426 0x2ab45368ab08e47) (w 0x1cbc1c84abd8c4a 0x1d3c56386a50546 0x1c6417f86030902 0x22041b686990d5a))))) (q (q (q (q (w 0x15cc0fb8abd041a 0x18945568247033e 0x8bc1198a7a957b 0x28f41f74233838a) (w 0xb440104a3d8a5e 0xcc4178892314f7 0x1dc435287bb0c86 0x364074852f1032)) (q (w 0x2b1c2f98489089a 0x8ce0e288a70466 0xbbc240822f158d 0xcc417f82c10c06) (w 0x29dc35686430e32 0x824119836d0d32 0x8ce0cf862503ee 0x1a9c39e807307dd))) (q (q (w 0x180c297871d0ee6 0x2b1c2f98481089a 0x8cc10c82830522 0x2af430f849703e6) (w 0x7142b183bd0742 0x15c42b9805d03ee 0x29b4123819f0c4a 0x8ce104825683e7)) (q (w 0xbdc4348353069a 0x20642ab81cb0b1e 0xe3a38ec1c51142 0x71438e873d8426) (w 0x222c1068ab88e3b 0x1e0c50f871d1102 0x180c06c80e90e32 0x122435686a70bfe)))) (q (q (q (w 0x2b1c56487bf0902 0x16742d285eb0c7e 0x91c5368aad03e6 0xc1c2b981f7033e) (w 0x29420f9c6250c36 0x91e1d0861f092e 0x1c5a353c0ef134d 0x292412446ab8d56)) (q (w 0x1c762d2863e8e2f 0xee2524c1eb1599 0x156c2ae8039083a 0x862528c1e514ea) (w 0x184c31d8253048e 0xee423d82d107f6 0x15642ad80430042 0x19fc02e81c50742))) (q (q (w 0x10c0f283b907fa 0x91e1d085590ab6 0x133409780d901ad 0x1cc2d78407033e) (w 0x1a94363867f10fe 0x184c311863f0f76 0x7bc010847b05a2 0x167402e81c50742)) (q (w 0x116451e4a6d8b4a 0x2fc0cf80730fda 0xa4433f85e910fe 0xf452e82190532) (w 0x10741dc80390082 0x2944536855d074e 0x7141de83a1048e 0xb8a123c63d00ba)))))))) (q (q (q (q (q (q (q (w 0x28f62fe85e98e26 0x29b6556833f01de 0x19fc44b4a7790ce 0x7cc1238a6d155b) (w 0x186c1e683070ae2 0x2ae65368306848f 0x4ba37fc6ff0491 0x1d3c35286c707da)) (q (w 0x2af61d6848913b6 0x18fc563ca9b0905 0x120c2fd863e9593 0x2b6e3a687b915ab) (w 0x2b262fe86031591 0x67c33f8abd11f5 0x2b7e0c7812e95bb 0x2b723a1c74307e9))) (q (q (w 0x91c30d830703e6 0xd4c1a6825695bb 0xbc40f18a7a95c3 0x19fc4884a7b85ee) (w 0x2b8433f882e95c7 0xe841048a7b15c6 0x190a571c05d038a 0x1eec572c4810bf6)) (q (w 0x21fa573c6a50e9e 0x19fc47d8ae98b1e 0x2ab407480d915c6 0x91c55c8add03e6) (w 0x245a0f9c3070c36 0x186c123c67f0d0a 0x145c0a784ce9573 0x16b42ad4add8c6a)))) (q (q (q (w 0x1c443de86c695c7 0x2bae01f82f08e23 0xbc2576c037010d 0x1a1430d4aef84ea) (w 0x2bce07782e495e3 0xbba57ac2a30481 0x2a5a57bc2c10662 0x34c16c4a9781de)) (q (w 0x287c2fe899681a7 0x1ab457cc7190f8a 0x2bee0cf852d0ede 0x2bf6352874f0911) (w 0xcba57fc7310721 0x1bc3eb4b01829a 0x246c2974b0380e6 0x156a583c12f160b))) (q (q (w 0xe9c2424b098b76 0x29ac49c812e9617 0x17f43304b0d81de 0x14aa588ca1f161f) (w 0x2be43568b138ede 0x4b258bc19f162b 0x294a58cc3051272 0x8423d8157019e)) (q (w 0xa5c565818d0046 0x196c0e282830532 0x7dc50f82cb0bfa 0x25f436340cf86da) (w 0x1ac097848514a7 0x1d3c2404b1b81da 0xe443978b1d8d4a 0xeb458d8acb0512))))) (q (q (q (q (w 0x33c10c8a5111f2 0x180c16588950cbe 0x287c53584eb0bfa 0x158c38c87c515f2) (w 0x232c48681f7038a 0x33e455836d033e 0x1a3e348868f0019 0x22542e4c2c10b91)) (q (w 0x294447c46918586 0x121403983ad10fa 0xb0c44a8691025e 0x53c0c646918c06) (w 0xa6414b8b1709d6 0x29442d78219080e 0x24340fb81c5157e 0x29ec43e47199156))) (q (q (w 0x20b438c88f90b1e 0x7141d080d901d2 0x21f238cc48900ba 0x18403981cb0482) (w 0x1c6444a8b0d15e6 0xdb40cf81f715a6 0xa8c19886911156 0x1d343b78391071a)) (q (w 0x1ab4362870f0e5a 0x15cc02e83a1019e 0xdb40cf83cd0ae2 0x17da067cab91156) (w 0x33c30d46919532 0x1ab60e28a68819f 0x1ab438cc58f11f1 0x83443e861f092e)))) (q (q (q (w 0x15c402e83a1019e 0x33e55c865b079a 0x33a356c14b030d 0x33e18381f315e2) (w 0x7ce352874f0905 0x1c3a183c4af0c3d 0x1e6c37b47c5926a 0x1e6e039812e8def)) (q (w 0x33c534c523060d 0x2ae65478492819f 0x25ea55fc3651241 0x168c5454acb859a) (w 0x120c52981289517 0x6ec0df8af295f3 0x287c49b8698961b 0x286234cc8e106da))) (q (q (w 0x4440964a198f76 0x2c6e0a78406962f 0x1cc4364c7af0d91 0x13cc5438a5e963f) (w 0x12241f4852e950f 0x18bc3384b21825e 0x2c962378a5e9647 0x2b0a593c3a107ad)) (q (w 0x198414785cb06d2 0x148c2574b298cba 0xb0c1814b2b8916 0x840f78a16965b) (w 0x2cbe3018492942f 0x285a598c0730259 0x285e17882f705a2 0x29fa37ac6f50459)))))) (q (q (q (q (q (w 0x18fa599c62506da 0x1902352c6a50f76 0x3ac09747bb867e 0x283e1518a0e966b) (w 0x190a59bc05d164d 0x1b3a59cc2e30bfa 0xaec06046cf8f6a 0x93c333863a9677)) (q (w 0x18242d18ad9061a 0x93c2e046678c16 0x168c33f85f30c76 0x2cfe2c788d4967b) (w 0x2d0643784f310fd 0x35a5a1c58f11f5 0xde433b4b458296 0x1f0438a8b38968f))) (q (q (w 0x2d2e34288949693 0x7dc45589bd048d 0x1a1446f873d077a 0xf5c2018b4b12b2) (w 0xe840e2861f0952 0x1cf630d80cf00ba 0x187a5a5c0d508fd 0x2d3e0678b4d8952)) (q (w 0x18406c818f026d 0x1dbc1f784850a5a 0x1d5c3e387390e9a 0x11bc1238b2509e6) (w 0x4423f8ad896a3 0x15642ae85b103e2 0x163c47c8b51074e 0x15c41d083bd038a)))) (q (q (q (w 0x237c067873d05b6 0x7c2008c20d10fa 0x17ac2d880c300fa 0x2f22f5c5590aba) (w 0xee401e8ad980fa 0x6c42c788f90bd6 0x1f1c3a68703105a 0x1fac1238b250eae)) (q (w 0x21f4237801108b2 0xfdc16d81c511be 0xf5c22184370802 0x15c45a7805d0742) (w 0x1cf41de80cf041a 0x17ae23f86128023 0x4630d86850021 0x442018b4d07ad))) (q (q (w 0x46067805d0742 0x28b239ec2c30da1 0x20c0614b518952 0x26f45a688de96a7) (w 0x91c45583bd03ee 0x186c0088af1019e 0x2d562c7887c8023 0x17a61a480f50bd1)) (q (w 0x2a925abc58f10dd 0x262c1704b5981ea 0x2d6e38982e69317 0x288c0a583090bd5) (w 0xc261d081a5134a 0x207c2f5c34916b1 0x100422186670612 0xe8430f84a907ae))))) (q (q (q (q (w 0x33c291857100ba 0x184a5acc0110c7a 0xc9c069863b1696 0x34e1d08a23030a) (w 0x110c069818f0d31 0x236c1eb82c30802 0x7140fb84a9113a 0x18f4291805d0742)) (q (w 0x13cc5ac861f05b6 0x33c2b9857109d6 0x227234cc0110c4a 0x18940fb8b4d0e7a) (w 0x172c0e08ac28e7b 0xb74217828f0c0a 0x24942ca82690672 0x18fc32185270cba))) (q (q (w 0x1ee43b787cb0f46 0x1d743e387af0eee 0x2c9455487570eb6 0xf5a3abc62508de) (w 0x2d6430f843f0952 0x158c34c87570e7a 0x33c02e83a1077a 0x184a34cc0110c4a)) (q (w 0x14ba195c32d0656 0x1ccc3bb84590eea 0x34a196c2ad0726 0x7142f4882f034a) (w 0xb0c48882db0c7a 0x2d22069c523115a 0x1c0c07a87530eee 0x199c184882f0692)))) (q (q (q (w 0x11bc31e85230ae2 0x10fc22180d311c2 0x187c25483d70802 0x15c402e83a10d32) (w 0x1d9a069c011019e 0x13fc184c3f512d2 0x1a660458ad88ccf 0x2d1a1aec32306b9)) (q (w 0xa64054473d8c6e 0x1ddc39983928ea7 0x34a3abc52f0eea 0x28bc24940d38cfe) (w 0xef453e8aac8eb7 0x34c5a788870022 0x7a41488a1681a7 0xb4416680210432))) (q (q (w 0x71453d82f705e2 0x238450d889c83d3 0x1ebc3a8848108de 0x191c2ae87bf074e) (w 0x19dc2f985a50b82 0x18f4160860b05d6 0x7bc59e42eb8662 0x18f4010847f0c26)) (q (w 0x2ada3a8c95905e6 0x84c17587510cfe 0x92c1298291052e 0x110c200857103ee) (w 0xfdc21f843703d2 0x25645a783d70806 0x18f406980cf038a 0x441d0805d0ae6))))))) (q (q (q (q (q (q (w 0x1d4615e8b5285d7 0x6ac3a8838f0431 0x1dc429784590fba 0x286440f87bd0332) (w 0xc84354475d838a 0x71452e827504ae 0x29cc0d587ec8ecf 0x1ef43b8852f08b2)) (q (w 0x23ec1d684810e9e 0x11bc53e882f0332 0x864528867f0eba 0xcc41758ae10ece) (w 0x10fc21b844303d2 0x25641eb840307ee 0xef40e28b4f01a6 0x15cc2b8805d0742))) (q (q (w 0x46008863d019e 0x33e1af824f06c5 0x265a008c0110c35 0x7a627980d38c4a) (w 0x62c0c384431635 0x156a175c3a1129a 0xd8e2ae835f883a 0x14ea1ebc4ab0c3d)) (q (w 0x1a2c4774571886e 0x1d7630d80110e9f 0x191c3b3ca9b0901 0x19fc3ae4775875a) (w 0x64c1c9475d8c36 0x63c1c647a3868a 0x255c54d8642929b 0x17c24acc34901ea)))) (q (q (q (w 0x12ba4b4c5f70832 0x3a440c4a17879a 0x288e07489569433 0x186a517c09f0185) (w 0x15242bc4a518d16 0xb345758acc94f7 0x2ade23d849e955b 0x14c62518531093d)) (q (w 0x19ca561c9650905 0x267c3c24ad98a22 0x267e56386428f0b 0xc3a563c0e90c4a) (w 0x9dc0bd4aeb80ba 0x17142e389ac9637 0x2d1e2a48576967b 0x27fc18682970435))) (q (q (w 0x15409f4b4b8c22 0x255c4b28492969f 0x1e0a5a9c46f0786 0x142c2a047838f5e) (w 0x1174283854096b3 0x170c1de857c96bb 0x4fc01a813a96bf 0x1886345862096c3)) (q (w 0x1eb25b1c10305ed 0x284632187ad9422 0x5d25b2c9350f51 0x16b43294b67829a) (w 0x273614989cc96d3 0x15e25b5c0d90905 0x28c0c54b6d80ae 0x2dc6303867096df))))) (q (q (q (q (w 0xbca5b9c60f05dd 0x1a840064b758c1e 0x2dde02a830e8d43 0x62a5bcc217061d) (w 0x26c0614b7b813e 0x27861be89e096fb 0xbca5bfc25306c1 0xa6c1854b8183de)) (q (w 0x18bc1be86711707 0x248414b830e86fb 0x266c3314b85859a 0x2bbe57782f2970f) (w 0x184a5c4c5090939 0x1cdc39a4b8b864a 0xc4414c818a8e6b 0x11a40624b8d86f6))) (q (q (w 0x2e4601d817a971f 0xe3a5c9c6230cad 0x1894321438f970a 0x2e5e050844a972b) (w 0xdf6166837d1499 0x2ea563c46f158d 0x184a5ccc05500b2 0x3c0844b9b81a2)) (q (w 0x15242ba4109802e 0x15f62e1857c973b 0xe425cfc6250cbd 0x20625d0c61713da) (w 0x2a2a5d1c8ab068a 0x2e9633a86730baa 0x2e9e48183451049 0x188c18083650ce5)))) (q (q (q (w 0x25d45d24ba98bfa 0x157a4bac5cd0e7a 0xde43394bab8c0e 0xa825d6ca8b04ae) (w 0x1643a942a18892 0xb660e382d88ea7 0x177231dc5a30c75 0xe841ea45dd8b3e)) (q (w 0xf661d083d887ab 0xeda2a5c3a50a95 0xe8c23f43b7873e 0xee61cf83b888ff) (w 0x8621ddc39f0775 0x71410e4219838a 0x86e0e2821a843b 0x7d22e0c59d0b81))) (q (q (w 0x70c0f841f58386 0x27360e189cc83e3 0x80a2d5c5950b55 0x165c2e54203837a) (w 0x151e2cc85468b97 0x76a0ecc1bb03b1 0x6c434c41db8376 0x2a0e1288a828d33)) (q (w 0x2cf2175c1a905d5 0x6ec4a04b3d8b2e 0x1a7634e800c9283 0x32349c6930019) (w 0x1bec124400d8d36 0x1bee37e82488d37 0xc7a124c7010491 0x1c9c18f46fd8e4a)))))) (q (q (q (q (q (w 0x1c0639f83f4863f 0xfd2392c74507e9 0x1d241fa47278e8e 0x1cfe3b184bc87eb) (w 0x151a25ec7650979 0x1e042a347458efa 0x1d263bd85468e8f 0x18122a3c77f0a8d)) (q (w 0x1e8430247638f3e 0x18163d286048ecb 0x1cfa37ec7c70df9 0x1ef43b1473f8f7a) (w 0x1d963d787648ec7 0x12f2365c7770d95 0x1cdc36e44bd8eee 0x1ace39b86b28dbb))) (q (q (w 0x1a6a374c7b50dd1 0x1ed4380469b8f6a 0x1a4e3db86928e03 0x1d2237dc7b70df5) (w 0x1e9c35b47378f6e 0x1b963d386e48d6f 0x1d12376c7a70dd9 0x1e5400647458f4e)) (q (w 0x9263ca8248801b 0x1b52392c7950e49 0x1dac3b446d58ed6 0x1a763b5869c8e93) (w 0x1bc2393c76b0e4d 0x1cac35c46f18e56 0x1b8639586e08d73 0x82395c8c50041)))) (q (q (q (w 0xe8c01043ff87fe 0xe7e1cf80208747 0x823b4c83f0041 0xe54010476b9186) (w 0xe861d08020872b 0x821d2c3a50041 0x101401043f987f2 0x1dde4368020880b)) (q (w 0x823bdc8b90041 0x2344010477d919a 0x1e0645880208eff 0x823cac89b0041) (w 0x1ff4010479f917a 0x1e9645a80208f43 0x823d3c8850041 0x7c2034021903a))) (q (q (w 0x1ebe4218406803f 0x101a00ac015080d 0x21643d7401b8036 0x1cae42c872a880f) (w 0x1da22a5c1c90a95 0x215c3b547698372 0xe5642083948ed7 0x1d1a1d2c1c90749)) (q (w 0x7042a347478382 0x1cde0e087368a8f 0x1dda3a2c1c10e89 0x213c3bd47779066) (w 0x1df6430877c8ef7 0x1e023bfc8650efd 0x20ec3ca4781908e 0x1e7e429879e8f2b))))) (q (q (q (q (w 0x1e923d0c7f30f41 0x20dc3d347a59096 0x8640980208f4f 0x1c5a354c6a90621) (w 0x232238bc2c7058a 0x242400a801b003e 0x1ed610685788f5f 0x1f3c3dbc7230601)) (q (w 0x18cc15c835a8f7b 0x16b432c86510bf2 0xb3c2d883608f8f 0x2dd417b82f30ab6) (w 0x118c2f747fd83ca 0xd84178481d8b5e 0x182c31b836195de 0x79416882f2907f))) (q (q (w 0x210e4f0830c9083 0x17c242cc3c31119 0xf14551486d8b9a 0x2216248849508ee) (w 0xbca44dc3ad11f5 0x23ea458c2cd03c6 0x162c45048b58b16 0xcfc1a288169173)) (q (w 0x27fc10583a2917b 0x231622e85389187 0x162c44548cd8a1a 0x2ebe2c588f891a3) (w 0x8f418583771399 0x8342e68943047e 0x2ec62e6894286ef 0x185a5d9c94b124d)))) (q (q (q (w 0x8342bb49ed93da 0x15245dbc5cd176b 0xa4c14e80ba9773 0x2ef628e8a3e9777) (w 0x291a01fc03f05dd 0x1222523c47308e2 0x3a44ed4bbf81d2 0x2f0e52984889783)) (q (w 0x2f1e0748bc5825e 0x273c4be8a0305c5 0x28f651e8aa49407 0x2a8a552c62f0ce5) (w 0x13bc4fd4bc9821a 0x2f2e065814693f7 0x47a5e6c0e5025d 0x2c0208fc00d0d7e))) (q (q (w 0x11e45314bcf859e 0x35a531c6310a2a 0x52c5e8c2d108f6 0x4443504bd381fe) (w 0x4bc09680ed01ba 0x43406e812897ab 0x1a403186a097af 0x14aa5eacbd717aa)) (q (w 0x13bc4fd8bd792de 0x2f6e165830097b3 0x13bc2954bdd821a 0x256c497848297bf) (w 0x14ac3b8876f12fa 0x2f8e28987ae97c3 0x19da5f2c6030601 0x18cc32a4be78a3a))))))))) (q (q (q (q (q (q (q (q (w 0xd2c124872897d3 0x1ca613681f48697 0x19525f5c4eb0cc1 0x14543d74bed8842) (w 0x36c34e4bef8a36 0x2fce04580c497e3 0x1dfa5fac5fd05fd 0x2fde48880150036)) (q (w 0x2fe604d808d0175 0x1b125e4c1111791 0x256c4a44bfb92b6 0x166c320890a9293) (w 0x166c31f4bfd8b2a 0x3006314864297ff 0x300e14382890cbd 0x30161cd83970901))) (q (q (w 0x300a603c4711529 0x2fd6143828517ea 0x1d2a604c69b0e0d 0x19ec51f474b8e02) (w 0x30361bf8aa49817 0x2932607c67b1549 0x30460e2859f0536 0x304e14382850609)) (q (w 0x191a5ffc59517fd 0x305e2d48c1584ba 0x4ba600c3371801 0x291a60cc06901da) (w 0x301424184890762 0x307636687b29837 0x18bc1bf851d0ce5 0x1c2e551870a983f)))) (q (q (q (w 0x17da610c51d122d 0x113c3a14c238b9a 0x166c2cb865c984b 0xda43168660984f) (w 0x30ae2e686749853 0x1972616c3310719 0x30be27a852d085e 0x22b2618c3690719)) (q (w 0x10c1cf4c338a3a 0x2c5e0318b16986b 0x33606e80cd0905 0x5400f801b0ef5) (w 0x30e62d5863e986f 0x120260ac2611829 0x173433b4c3b8816 0x30fe2e6857a987b))) (q (q (w 0x30d2620c3650cc1 0x188c33b4c358386 0x1e4e3c985ca9887 0x197a622c4f50cc1) (w 0x174c51f4c478c5a 0xd542da89949893 0x28423080c09897 0x173c1e6844a989b)) (q (w 0x313e28d80a108c2 0x24b24b5c67b12d5 0x16aa628c40b081a 0x172a629c7270f1a) (w 0x543bd4c558f32 0x316620689ac98af 0xd0c617863f0a5e 0x30c262dcbdf0c4a))))) (q (q (q (q (w 0xaa45024c31866e 0xdbc1c84c5d854a 0x1744109857698bf 0x318e33d8c4a98c3) (w 0x7c00a801b0f01 0x18342ba4c6591b6 0x259c6184c678946 0x4340a349679802)) (q (w 0x1cc437e86c9025a 0xd9c164838d0e5a 0x19da0a3c3370c52 0x163c47b46fd8c0e) (w 0x19ca635c59118d3 0x18bc33d8c4b13c2 0x31be39a838c98db 0x1202638cc291359))) (q (q (w 0x1cc41c64c7388e2 0xdd412b4c758d92 0x2c7e58f812e98ef 0xe4263cc95b0cc5) (w 0x13543d74b87970e 0x18cc32b4c7b89ba 0x252649b894898fb 0x281263fc6310f5d)) (q (w 0x274c3d74c8186e6 0x28865108b949907 0x2492642c6330ca5 0x10b42954bd797ae) (w 0x28fc14f8bac990f 0x2f72625cc4b154a 0xfd45518bd51272 0x2b9c39749398e86)))) (q (q (q (w 0x3641788331071a 0x17442bd4bd5978a 0x2f561b28bd49913 0x95c52685b50ca5) (w 0x1dec23d84a29917 0x162447882170022 0x1cc41c68331155a 0xe3c06c812f0d92)) (q (w 0xc3c1b2858f11ea 0x32361668921141a 0x3234647c58f1141 0x295a646cc6b00e6) (w 0x19fc30d4c918c4a 0xa942298c709927 0xe442968bdf085e 0x256c39887730cc6))) (q (q (w 0x96409786c50d92 0x23ec1c7825701b2 0x23d4479884d116e 0x2e141b283750b1e) (w 0x324c2758921141a 0x325600d8c34885f 0x31ac646842f191d 0x181c2bb442f80e6)) (q (w 0x323633f85cd0cde 0x325e33786070ae9 0x19fc64685cd0022 0x32661c08ba4991b) (w 0xe3253fc34514fd 0x13bc3934a8d951a 0x13bc3a14c9b89ea 0x3a45f04c9d89ea)))))) (q (q (q (q (q (w 0x244400f8bf6993f 0x173c1e6857a97ef 0x2bec27a89389943 0xdb41f383af0752) (w 0x76c37a839095f7 0x1a3c34e86e318ba 0x259c5e2834301da 0x2c64088810d1666)) (q (w 0x6c62b41db86da 0xf3463346f591ea 0xd5c4e986f50b9e 0x76c47c868514c6) (w 0x2bec5e3882317a6 0xdb45ec8b190222 0x16244788c8d11f6 0x22dc42688f305b6))) (q (q (w 0x51c62d8ae683b7 0x51e49e836d17b2 0x298c4e98ca10de9 0x51c47c868506ae) (w 0x1b4c4118bd315a6 0x4bc60c800d01d2 0x256c364898717ba 0x1cbc3988733126e)) (q (w 0xdb411283910e5a 0x7ec4788c8d11f6 0x76c0fb81fd03f2 0x163c479884d116e) (w 0x51e217807318d6 0x23ea0edc95b1621 0x170c33146f58a3a 0x2c464c4852a95f7)))) (q (q (q (w 0x14a237ac58f0de9 0x13ac58a4b1988a6 0x2c642278938962b 0x1b244c38c190a5a) (w 0x8941c887310e66 0x7ec2c788f3116e 0xdb45ec8b15037a 0x10bc0a384eb0dea)) (q (w 0x10be2208676828f 0xbba37ac4570a5d 0x128a49cc1c70386 0x246c2964b15877a) (w 0x18342bc4c57825e 0x67c0a34c5b8946 0x1cb449b8300828f 0x25261b6894898cf))) (q (q (w 0x15e42ba829b0431 0x2bfe3648afe8537 0x2d2a2a5c5a10a95 0x120a506c2f9141a) (w 0x31ae2958b4b92fe 0xe8a01fc03f05e1 0x25bc32e4ca388f6 0x189432e4ca58a56)) (q (w 0x32a613680ba994f 0x2a2c12b83790ce1 0x2a22655c2bb056a 0x27c0604a898ba6) (w 0x19c2657c2b5195b 0x2cfa658c5d50702 0x26c05d4147828e 0x32ae65585f69967))))) (q (q (q (q (w 0x14aa65ac0e90905 0x26ac2974cb79356 0x4b265cc44d1357 0xacc12b4cbb87c6) (w 0x32f62f9873d0572 0x774140808d1055 0xe3412b8331068a 0x18d433b83650702)) (q (w 0x2f9a65fc4670f5e 0x295c1c6862306ca 0x2ec410788c897cf 0x17cc2d2892c9763) (w 0x11641f387e9057a 0x160448085cd089a 0x330649e897d0b16 0x1cf4484885d197d))) (q (q (w 0x1bc1d683ee997f 0x32fe2f98cbf0fd2 0x44437f86ed0405 0xe4417f8301050a) (w 0x188c1a1867706ca 0x169431f86470bfa 0x216c2758431197e 0x300448085cd120e)) (q (w 0x28ec3bc87230e6a 0x10c6214852f0ee6 0xeae1d585a71259 0x32f2496c3bd07dd) (w 0x25f41d54cbd8b9a 0x169c4d643ab927a 0xe4c323836b182e 0x18a439a893d071a)))) (q (q (q (w 0x295c3bc87710c4e 0x321c2974cbf8a56 0x185c3d88987190f 0x302660482ae9987) (w 0x33161b581ff05fd 0x1a745e482010605 0x21ca663ca050dfe 0x51c43d8cc98b16)) (q (w 0xfa61f4812e9997 0x248c3bd807916f9 0xaf40d386430662 0x199c5e987e10c4e) (w 0x14ac226845308b2 0x1ec449e89870a5e 0x22dc66186170f56 0x2df632d858b11e6))) (q (q (w 0x8340308bd50615 0xeb42c0890106ee 0x3021bbc909059a 0xbc25eac0c30066) (w 0x32b25d8c9231762 0x2ec43d78ae1084a 0x2f4c0d38c4f096a 0x36415e86670be6)) (q (w 0x1dc409787e90a56 0xfb422c844f0d8e 0x196c2268cc108a6 0x231c484890710ba) (w 0x2ec62c089010b9a 0x189c2d384310ccd 0x190c3238be70566 0x217432d833115c2))))))) (q (q (q (q (q (q (w 0x17344638909120e 0x24f43bc87351202 0x30fa218c52f0ee2 0x248c464820f07a6) (w 0x24045d88bd30862 0x51c1bb88a90b02 0xe4a1bbcb7d11ee 0x189c62c44318556)) (q (w 0x191c2978c15050e 0xe4c1c68c010c86 0x1ec439a893d130e 0x330c30b87b30f56) (w 0x213445b8823068a 0x4ba5bec58b11e6 0x162c4114bb187d6 0x148c565868c97cf))) (q (q (w 0x36441f861298b3 0x1b743ce81610582 0x12e432187c30f72 0x15143338627096e) (w 0x241c32d854b1202 0x20ac1a288f7118e 0xd9441f8676995b 0x1b1c097838d01b2)) (q (w 0x173466083ed0e5e 0x22a465f84eb195a 0x216c229844f18b2 0xd1447b88c7120e) (w 0x332c1bb8b7d1056 0x22a241fc5230d1a 0x4b40728bc91242 0x1c24157806f025e)))) (q (q (q (w 0xa1c1b286fb0dfe 0xe4c1c68c01182e 0x1dc439a86cd127a 0x231c483885b0ef2) (w 0x12e44d64c59868a 0x305c14381611802 0xe4c1c686dd0f7e 0x12043978755131a)) (q (w 0x11b41d680e915ce 0x14ac229844f107e 0x20ac1a28c590a5e 0x216c48388c711ee) (w 0x332c1bb814716fa 0x2a7a1bbc5230d1a 0xdda41fc97d127a 0x1eac30b4377833e))) (q (q (w 0x301460bc97d16fb 0xecc076848898b3 0x1d763ae8576995b 0x138a65fc65b0aea) (w 0x16aa271c4e907f6 0x116429644e98f12 0x25a661c19d1983 0xce06080c30066)) (q (w 0x2a204bc1990a55 0x332e0c38185053a 0x1f22666c4010a0a 0x1a1c30e4ccf8ec6) (w 0x334634486508c3b 0xf62669c5ad0ca1 0x129c4c74cd580ae 0x2db602a8b6c931f))))) (q (q (q (q (w 0x17e266bc5af0ac1 0x15f43314cd98b5e 0x14ac4b684908afb 0x295652a87c892db) (w 0xd244928cdb8c4a 0x50603e814099bb 0x1d0a66fc0770eed 0x441874ce1877e)) (q (w 0x33964ff849e99c7 0x127c24e843f07b1 0x1f43bb4ce788f6 0x33ae0d5813e99d3) (w 0x161443a4ced80ee 0x1d063a0864699df 0x33c61798aef03e9 0x156a679c08d0189))) (q (q (w 0x1dda67ac5b103d6 0x15da67bc0fb0202 0xc3267cc5750022 0x259454a4cfb86f6) (w 0x15242ad4cfd9232 0x34061e18a7c99ff 0x1f409b4d0390fe 0x15242ac4d058202)) (q (w 0x2e0a684c5a51a0f 0x3fc3bb4b83853e 0x34361d68bbe9a17 0x33e2538ca710a55) (w 0x1b943a14d0f8a92 0x344e148821a9a23 0x2e02524c3531491 0x41c6854d15820e)))) (q (q (q (w 0x13b423a896c9a17 0x305660a839288eb 0x258c32f4d178686 0x120a68dc6251a33) (w 0x6fc17f44b7896e 0x4542494d1d837a 0x34865b286169a3f 0xe5c1cd80ef13e1)) (q (w 0x348e49b87a893e3 0x184a692c3010c2e 0xb0c1714d278a92 0x2f1e0ca8bc69a53) (w 0x654695cbc30251 0x6542974d2d81d2 0x1d644be8c049a5f 0x34ce0cf81289a63))) (q (q (w 0x34d6279836d1295 0x232a69bc67f119d 0x1d9c5ca4d398d0a 0x13cc04b4767868a) (w 0x34f62ea86749a77 0x22ba69fc7a90c2d 0x6bc29d4d419a3e 0x3516234853e9a87)) (q (w 0x31644634d478d12 0x22635880889a93 0x62a358cd210925 0x79417b40a7814e) (w 0x352e2e6866e9a43 0x19d22b8c5070ae1 0x353e2e98d4d8a1a 0x1eaa4f2c9e505c5)))))) (q (q (q (q (q (w 0x354e30b8d51963a 0xb8a21ec43d0315 0x9e40f84d5581ea 0x29e28780a69aaf) (w 0x35662e9851f0ce9 0x356e32385a50ac1 0x2f1a3dbc7b70ebd 0x18bc6584d5d80e6)) (q (w 0x127421f849e9abf 0xb8c36c81609ac3 0x358e23385f88db3 0x35960d58083026d) (w 0x359e397897d177d 0xe42633cc670719 0xd145994d69855a 0x35b61b6865e9ad7))) (q (q (w 0xe6c1cc84a51a81 0xf3c2504d319a62 0x35064e983b8879f 0x34e2310c4a50c41) (w 0x13cc50e87cd01a6 0x34e61cd839914be 0xc026b7c1a90a79 0x35ce1618d7186da)) (q (w 0xe5c1cd80ef0909 0x35de2e68d0e9aeb 0x17343388607197d 0x34e469b4d7986ca) (w 0x4b269bc61b115e 0x7f44de4d3980de 0xd9404c818a937b 0x35ee38382ae8133)))) (q (q (q (w 0x1272692c5fd1a49 0xb0c3b14d7d8c12 0x36060c9838c9aff 0x360e3128963132d) (w 0xee26c2c7b10c2d 0x3f45e84d8783de 0x3626284853897a3 0x32124f6c9ed0725)) (q (w 0xa4c2fa4c858b5a 0x36362a4855c9b17 0xe2a6c7c1930251 0x1d8c38d4d9186da) (w 0x13640d4853a9b27 0x316434588c69b2b 0x365e62c88c70c32 0x12726ccc1151ae5))) (q (q (w 0x34c444c4d9b88f2 0x231c6cb84ab0ff6 0xcfc3234d3198b2 0x367619f82e09b2f) (w 0x34da6cfc9710cc5 0x187c69888b30952 0x23c0624d379132 0xd5c5b44da188ce)) (q (w 0x3bc5594da38c5e 0x1fec60287550d9a 0x2ace69888b31a6e 0xe3409785c90f39) (w 0x233c1b6819f0c4a 0x186c342867f1196 0xe741cd8ab31106 0x1b3439a874d1132))))) (q (q (q (q (w 0x34dc3fd8c050eaa 0x14ba2e4cd311166 0x25f43b8819f07da 0x34dc3fd85c9180a) (w 0x17c21f6cd311166 0x357a21dc5f90876 0x20f460445c98cf6 0x19ec625483d917e)) (q (w 0x2ace0e585609133 0xe32602c5d70be1 0x174c2fb4c098332 0x1ec04083949897) (w 0xfb61f68d48872b 0x2732548c4791521 0x8fc187831105a6 0x22ec435820d047a))) (q (q (w 0xfb446085850b22 0x34de16a830e9a63 0x22ec435820d072a 0xe561f685850b22) (w 0x35262ae8d570ab1 0x34c26abc37f0625 0x1a244d44395872a 0x16b433d86509a63)) (q (w 0x29f44654d5f8c5e 0xe646498af1119e 0x12ac25488b3115e 0x233e02e83d8915f) (w 0x4f26d2c20d061d 0x33926d3c0390082 0xb8a672c05500ae 0x13ac29d4da98582)))) (q (q (q (w 0x22be457861e9b57 0xbca6d6c5df0ab5 0x4da6d7c1e501fa 0xe544634db18366) (w 0x14346244395915e 0x312613b81f0915f 0x156a0a9c15301ad 0x36d62a48db38b62)) (q (w 0xe326dbc1e514b9 0x3bc4a24db9867e 0xfdc22e8a889b77 0xde45e74a898d06) (w 0x95c5458ae1179f 0x328a6dec2bb056a 0x328e250849d07a6 0x26661e9809b1331))) (q (q (w 0x36fe26c808f02e5 0x37060f282cf05dd 0x29bc2e882b30be1 0xacc11f4dc38cb2) (w 0x11bc3584dc58412 0xdc41b989ac8d63 0x372602181f09b8f 0x1ed26e5c55904ea)) (q (w 0x18946524dcd8a92 0x95c5378c7c9b9f 0x38c07b86a09ba3 0x6c00f87a09ba7) (w 0x5626eac809002a 0x27845914dd7864e 0x4544a783009bb3 0x95a6edc935126e)))))))) (q (q (q (q (q (q (q (w 0x194413e8ddd8642 0x1c5c1714ddf8caa 0x375e6eb81848e2f 0x378631283490c85) (w 0x4ea6f1c3470c85 0xadc11d4de5895a 0x12826f3c07f03be 0x99c3234de9894e)) (q (w 0x24f44e7834705c2 0xc0c02884929bd7 0x1ecc3d48723126a 0x6fc6ce40518232) (w 0x6e41c74d9d8376 0x289c4084ded90aa 0x4ec6f681a5106a 0x1d8a513c1bb037e))) (q (q (w 0x13cc422849d08da 0xdb438d8a4509d6 0x6f45138839143e 0x289e31281c1037e) (w 0x11bc3ce876514f1 0x289c254884509e6 0x1d960e081bf0c4a 0x217a513c3dd0901)) (q (w 0x1d9606c87650d0a 0x1d963b2867f10c5 0x1d963b2868b1091 0x14aa522c34514ad) (w 0xd945eb4a79930e 0x13cc578885f1242 0x4145c04ded833e 0x37b66f681469bdf)))) (q (q (q (w 0x1da42a583291735 0x774105820d04ae 0x2e6e16688550372 0x4a263bc1eb18ed) (w 0x2b1c4224c7598ea 0x2b1e34084a510c6 0x26344c38ad3177d 0x218c5ca87bf0f82)) (q (w 0x186c56388490cfe 0x64c198885f0c3e 0x2e1442a8ae11022 0x2e6a563caf10372) (w 0x5b405f4ad383ca 0x6e463b40bf8186 0xb3456382ef10aa 0x218a0b6c921170a))) (q (q (w 0x1a2c33f88491bda 0x2b4c418861b02da 0xbc455682ef061e 0x24845c282cd158e) (w 0x2ab606c895682db 0x11bc3ce838f0e9a 0x6fc30f84a9108a 0x1fc40e088550372)) (q (w 0x2b2c431862502da 0x37a20b6caf110be 0x82c3b44ac78a12 0x36dc6d7830f020a) (w 0xd945d04ad3859a 0x8342bf88509737 0x2b4c42682cd061e 0x2b5a569c16d10b6))))) (q (q (q (q (w 0x7740f282570a96 0x4ba56bc8550372 0x31de30b8c1d983a 0x9bc120819300c2) (w 0x2b5c1ba825705de 0x6e406880ff1022 0x36456987f110aa 0xc3c1068921170a)) (q (w 0x2b4e0b6885b059a 0xdd412b826f007d 0x1da40f180350482 0x2e14490820b15a6) (w 0xb3442a81b9061e 0x2b4e3658d8490ab 0xdec1884ad78252 0x162c4264d85840a))) (q (q (w 0x216c42a8db71bd3 0x84c5a3485582da 0x37b62c88830968f 0x5b60b6885b10aa) (w 0x33fa42ac9910921 0x21440f289918b5a 0x37b42c58585109a 0x4541814df190b6)) (q (w 0x37d60f58b089be7 0x216a6fbc5cd1645 0x6f450f4df98c2e 0x186c6f84dfb837e) (w 0x266603c89989be3 0x15be309856f0945 0x37f61c889a11a39 0x24dc3d486851bf1)))) (q (q (q (w 0x37c40df81bd143e 0x19ec431816d1072 0x290c32f4df19be2 0x6f43128a1f06da) (w 0x217c0b68839037e 0x10741dc4dff9be2 0x14bc507863e9c03 0x12a43f8819f1bfa)) (q (w 0x170c1b686250c3e 0x24f46f8885f1bfe 0x287c39089870e36 0x5b441c8c9310c6) (w 0x2122507c1bd037e 0x2a72507ca0f0c42 0x1a0430d4a9d81b2 0x6fc23787629bfb))) (q (q (w 0x6f46f94dff8382 0x13cc32e4df3837e 0x1f244cb4e038c4a 0x218c31284f31bfe) (w 0x5b441c861b0cfe 0x29444248a0f108a 0x14ba507cdf110be 0x1f54702c1a108b2)) (q (w 0x185c3d889871aca 0x2ab46f68a0f10b6 0x37cc3f887ab12fa 0x216c30b87b30e46) (w 0x2ab60b68839141e 0x37fc31186830ce5 0x144468e83650f56 0x1ecc3918dfb10c6)))))) (q (q (q (q (q (w 0x20e4507885b0c2e 0x2ab6556884902da 0x30ae3418c2b10a1 0x170c3048b150ad9) (w 0x7040de867515b2 0x147461586830a3a 0x2a2a58acaad108a 0x794104855b0b62)) (q (w 0xddc2bb8ded0c0e 0x173433b86750c0e 0x14746f8885f0372 0x2c544248aad108a) (w 0x37ec4318d1d06ca 0x20e4507885b0e46 0x1ecc3d489f902da 0x161442d43778fe2))) (q (q (w 0xddc42849f9941e 0x1894368437793f2 0x6f4275850910c6 0x20e46f8885f037e) (w 0x1b46556884502da 0x283c42d83770c2d 0x27e64fc885086ef 0x14ac297842d09fd)) (q (w 0x1d8c3218471070a 0x1b0c3b68c3d0c46 0x218c1b2811d0a3a 0x261c6fd83031a3a) (w 0x1eac3d88723127a 0x6f442486170f66 0x7040058007037e 0x283c42d8df110be)))) (q (q (q (w 0xddc090816d1072 0x1e556884513f2 0x2e0d68b611945 0x211425389f90372) (w 0x1c3688377155a 0x5b61048c88800f 0x15dc0dcc441164d 0x13fe03d813686ef)) (q (w 0xc3c04082d50ed1 0x1b4610684ff026e 0x1c41a89cf1b39 0x1c6ce883493f3) (w 0x27e64fc8b7c941f 0x283a556c5cd197d 0x27e442d4b158d56 0x30ae169830a96fb))) (q (q (w 0x20d40dd81bf16b5 0x186c42d4b5b800e 0x1d945ad4c8993f2 0x32240038835067e) (w 0x2ab23b2c9f910b6 0x278c24149f98a92 0x3bc5adc46f0e2a 0x1fc45078007106a)) (q (w 0x26e458647658eca 0x20d2644c85b161b 0x37a2586c007161a 0x204268ec68919a6) (w 0x20d426d848301ea 0x26dc1724d9d800e 0x367468e49b78c2e 0x1e74311876510be))))) (q (q (q (q (w 0x70623781c1037e 0x2c343f8848b1bc9 0x26da0e0c85b0382 0x1c41a81bb037e) (w 0x6940e080d9136f 0x2c343f887031022 0x216c003883508de 0x216c60b885b1a7e)) (q (w 0x704342861b0383 0xb820e0c76510be 0x18ac3b147659372 0x2c36226852c9373) (w 0xf6258acb150f85 0x190a68ec43f041a 0x218c19f8625162a 0x20d4342867f10be))) (q (q (w 0x190a58ac61b000e 0x37e26cec6250f86 0x37a64e787ab162a 0x13746f8c0430771) (w 0x181c32c855b0ab2 0x1aac170833116d2 0x185c07a87b31022 0x162c42685ad136e)) (q (w 0x2c5442d81bb037e 0x32220ddc007106a 0x1e0038835162a 0x118c2fc48118fe2) (w 0x11a42a048358b66 0x6ec42f484d836e 0x6ec58a8b7c8377 0x2df62d285ee8377)))) (q (q (q (w 0x6ec507867b10bd 0x283e1e68dcc90bf 0x37b2568c5c315a1 0x14bc22c87d51aca) (w 0x1b440c78b1510b6 0x16142c888511062 0x1c8c4c38a1f1072 0x26dc3d987b101b2)) (q (w 0x6f433d88630c2e 0x6ec58a885b037e 0x1c3f884a71092 0x1a32368c1c1108a) (w 0x6ee0dd8b150cb6 0x1f564318de910bd 0x1fc425386d10376 0x1e0e08845000e))) (q (q (w 0x6ee58a8d3f10b5 0xb5424e8d1d061d 0x2043b4847b156e 0x287c41c813d19ca) (w 0x6fc0de81bb126e 0x204400381c1108a 0x2c5442d89b701b2 0x2c5442d8ded0faa)) (q (w 0x6ee1ca87fa800f 0x1d120dec39d0a8d 0xe743a341bf873a 0xe561ce87368383) (w 0x37da1cecd750375 0x1a0c46645478cf6 0x1cde4f881ba8da3 0x36fa3a2c67b1b45))))))) (q (q (q (q (q (q (w 0x5c6734747836a 0x1f562018a888ed3 0x2f023f8c19914fd 0x65464f47fb832a) (w 0x20c61688dae9023 0x20e63f0857f0fc5 0x211620d841f02ed 0x212600380e517e1)) (q (w 0x33ba428c01f1929 0x2cf40df485b8b22 0x9a414783170dfe 0x2ffc31f89250cba) (w 0x24f43b1873f0f9a 0x3244938759143a 0xbe41f682cb022e 0x1bfa064c00708de))) (q (q (w 0x1974134828f062e 0x1f345ff863f124a 0x124c3ac8a1d127a 0x1adc34783c50232) (w 0x1c17c83ed0d6a 0x9a418b8c80837f 0x1f345ff863f124a 0x1c3ac8a1d127a)) (q (w 0x18fc13486fe8d6f 0x1e743e487b9184e 0xbf418b83730ec6 0x57425e485f800e) (w 0x2ffc16e83f501f2 0x1f243e6893d0ec6 0xf0c0e0885f0cc2 0x1a8435b848f077e)))) (q (q (q (w 0x46408a8aa30d3a 0x1c0df82f907da 0xdcc34d84e882bb 0x18fc4928269062e) (w 0x287449e87cd17fe 0x3240ae89270eb2 0xea41d783ad08de 0x7043ce40c9800e)) (q (w 0xf0c08b82fd0d42 0x123c2488925078a 0xbe41f6893512b6 0x324241415d800e) (w 0x5743dc874d0c86 0x32623783ad075e 0xdcc134870518a9 0x190c1df83c3062e))) (q (q (w 0x249432e8c270c7e 0x24d44ad87c1091e 0x324240874d13c6 0x28fa064c00708de) (w 0x1a0c6a2415d8cfa 0x16d415d85f8837f 0x120c4ea82e885fb 0x196225ec6530662)) (q (w 0x106c6f846b7883a 0x218e258853c90bf 0x23360948947124d 0x267a4a3c11516a5) (w 0x1c2a4dbc5fd0c06 0x1c2e00382af107a 0x20f618b831905fd 0x30da4f8c1150255))))) (q (q (q (q (w 0x18bc3094a7f91ea 0x16d41aa86589513 0x1424253884c956f 0x1ec105823c909b) (w 0x5c007810a962b 0x2d4e1e184928217 0x5625e0c4790945 0x5660c5818d034a)) (q (w 0x2fc608b82cb0605 0x24f44be8acf0901 0x1a3c35a80f8959f 0x3f409d46b5800e) (w 0x19963328612986f 0x8da640c5db0ced 0xcfc50d4c89840e 0x46435a4c958586))) (q (q (w 0x195a64fc115022e 0x136429f4ce789b6 0x284430b4d1d88c6 0x34fe1a186429423) (w 0x3772218c19b0861 0x5cc0ba829d04f6 0x47213dc187134a 0x351618082ff009a)) (q (w 0x197a6bac0570941 0x13e44d64d259a4a 0x24c26d1c00709ee 0x117c00a4daf858a) (w 0x1c594445f88ca 0x2cf60038b3c9653 0x32347c0070d1d 0x1c349400d800e)))) (q (q (q (w 0x291e0038a468d27 0x2a8a350c0070d41 0x1c34e4aa3800e 0x28160038a048d3b) (w 0x1bfa382c0070e09 0x1c34d46ff800e 0x1bee00386fa8d37 0x2212124c0070491)) (q (w 0x1c60d4885800e 0x47e003811e9837 0x26b2638c00718e1 0x1c62e49ad800e) (w 0xd2e003834a98bb 0x331a5e4c0071791 0x1c6e34cc7800e 0x1c5e00387169b7f))) (q (q (w 0x17e2003c0071ba5 0x2e526e3c2a3089a 0x82c11f4dd3867e 0x4044644ddd80f6) (w 0x1bbc1014de981f6 0x15fc45146ef8d3a 0x1a745024ded9142 0x37de4a1830e9be7)) (q (w 0x1faa6fcc5491769 0x17742f94dfb88b2 0x31be63787ce8bbb 0x18cc187820504ad) (w 0x9b42f94dff8c16 0x1a743734e0784f2 0x129430e4e0983b2 0x2f862798be08c3b)))))) (q (q (q (q (q (w 0x2332705c4f30cc5 0x6c3d248cd822a 0x3836474801f002a 0x3752707c6a107e9) (w 0x3172708c4dd09aa 0x384e1c6839306ce 0x1ada70ac47b0939 0x18c427046b78836)) (q (w 0x8e2270c6530cb2 0x194270bc23f006e 0x17f42f44e198c16 0x9f40bd4e1b92b2) (w 0x7141194e1d84fe 0x4e270fc57b0467 0xf642504d759aea 0xb47044e219946))) (q (q (w 0x123a704c2e105c6 0x46a711c4f9077e 0xf4c2bc411b8d26 0x31c35a4e25841e) (w 0x13c427687428d6b 0x38a614485ca9c4f 0xc34518c2051461 0x28c44214e2b8622)) (q (w 0x3d459c4a318622 0x355259cc93d139e 0xea47074d55867a 0xb0c08a83009c5b) (w 0x1aac4be8aaa9c5f 0x156a555c7b30f56 0x16741fe85591be2 0x15c59343fd8b42)))) (q (q (q (w 0x15dc02e85749c63 0x38d62d0859f1c67 0x38de31284f30191 0x197a71cc1fd14d5) (w 0x3bc0954e3b967a 0x38fe1de857a9c7b 0x156a720c0410771 0x180c68f4e438396)) (q (w 0x37242ac4e458606 0x40409b4dc98ab6 0x392608b84909c8f 0x392e00b805b02b1) (w 0x393600b805902b1 0x23a434584690bdd 0x16842ce859f19f2 0x24242c888789c9f))) (q (q (w 0x95412882bf1c9e 0x12040178c9e84a3 0xafe0c78a7284ab 0x383a43cc05b14e5) (w 0xdb45d04e4f885a 0xa8c2bb820d114e 0x167c67c890904a2 0x2e6c33b4e518b42)) (q (w 0xa8c2d18e511222 0x16842cf8cf91212 0x68415e87e69737 0x1f9e47482511736) (w 0x2e6e2d0859f1769 0x76a5dac935149d 0x76e3d987a90e46 0x3fc3954e518c2e))))) (q (q (q (q (w 0xd1417b8829020e 0x24341b2838b0662 0x167c2d1815d0cee 0x8bc10787e70546) (w 0x2bdc50f415d84a2 0x8bc0ae89111b22 0x1cd412882a303ee 0x347a0aec7b30e46)) (q (w 0x1ecc391811517ca 0x15da117c7a9126a 0x5762d0859f02ba 0xcf44868ce71051) (w 0x168c1c58331067e 0x1cae39a82a30b3a 0xd941b686771221 0x22422d1c59f0b46))) (q (q (w 0x185c0ae87b30e56 0x2c9a0aec5a30fce 0x38d42ba861f094a 0x100c2cf815d1212) (w 0x12720aec7e70b42 0x2e6c45345a393fe 0x576128815d0e57 0x16842cf805d0aed)) (q (w 0x20a628e815c8fcf 0x20a4488836d1ca1 0x15dc0fb815d09d6 0x2422414c59f0b42) (w 0x57424c88290c3e 0x100c3f38b270e56 0x167c2ba415d84a2 0x23fa0aec15d0b42)))) (q (q (q (w 0x23d20aec15d0b02 0x5760ae825187fa 0xff6199833b0e09 0x2e52201c68b11d1) (w 0xe2c397872b927a 0x20a619f836d0fcf 0xcdc474c3431359 0x27fe1b2831291eb)) (q (w 0x359257bc19f0721 0x1b9437f4b9b81f6 0x339e313863e97cb 0x4e271ac37f15b1) (w 0x46a66ac49f19aa 0x1c143cc4e5181c6 0x167c0ae85f09ca7 0x18943204e558b3a))) (q (q (w 0x39663428e549caf 0x243272dc67f1ca9 0x168467c88ff1a02 0x2d3446d859f1cb2) (w 0x39542018e5b1222 0x34065ec8e3a91b7 0xd941b68921114d 0xeac4ad8d171a02)) (q (w 0x1dc43b78735127a 0x17cc226852f0ef2 0x33e40cf88ff12ce 0x23042d0859d0b3e) (w 0x189446d880902ba 0x396c72c890d1222 0x5761288e550806 0x243446d8a6d1011)))))))))) (q (q (q (w 0x5760ae88911cb2 0x280a201c46f0901 0x2c441c9459d81de 0x168658f83928b3f) (w 0x34c4a5894f0f79 0x2a523dec36d022a 0x224631f88099536 0xf62453c1d105c1)) (q (w 0xeb424248c180b6 0x23fe086812891b7 0x1972486c2c905fd 0x280a488c4f50b8a) (w 0x1e224a5c0ef075a 0x1d2c22d494f8d36 0x194349870888b7 0x942384c2af00d6))) (w 0x5760ae89090b16 0x47a128c369188d 0x1d2e02480cd819a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1842008535035191302),(5,69823768117495883099291801),(6,1805979735667294212),(8,1121523314164293729),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,515044718053547161499015979150),(31,103366241173637),(40,13909236889828251287559),(68,14315015698960621871108),(75,193520556818461),(76,122056528617487),(83,1013423728363954336),(95,62870636581021727692275848),(100,4686036011752165662775),(102,841825221054393727313638375428),(103,138551150149788),(105,1720444885033271351),(132,85772108734599),(133,98966516703367),(141,19949268380100378662846468),(143,25994340335139282386731012),(160,7969714099905478402181),(162,1270046982634954773),(163,8412530502476195242009),(169,8080619758073603588243),(172,67103426624814250611327118),(174,235),(182,127006881996969),(188,7564052382712138514580),(220,131406002446470),(221,548888),(222,222108194734179),(223,9408852909568585629841),(224,224307217989731),(236,10773348923201055662084),(237,13909417040410885677094),(244,14093884498192760496183),(248,810742502202318980),(249,27985068052),(250,1026915284316102788),(257,10847144907794660253702),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(279,13909236883231651323929),(281,8634116660276118233255),(291,141303955308668),(292,1806001728584532012),(296,210015244632123),(298,6896234691593818120354094314086421),(313,140753461969069),(317,4746633559128831132592460893724820),(333,8523413684433464918150),(336,131401304367238),(351,9371945888628964704289),(364,837769598330101906),(373,8634089648575770771613),(382,1153060606787821713),(387,136904231796888),(388,12950091770787864870978),(399,126941712344346214680379418),(405,124258908332187),(406,436882151955496977),(421,307041168527758110209454997532),(430,1135011022027194523),(431,1031448573240713380),(432,9297996782198053896340),(433,125909249663140),(443,8523413693230698774662),(446,633902378470221580884208165026),(452,1391646373744869408),(455,1053942930266669204),(458,216060880781411),(462,22817562677),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(469,229256563826765),(475,15302492357),(476,13691822212),(477,15302434948),(484,12618036870511105556559),(487,999917878962151559),(490,126458200178887),(491,16711950489),(492,126457663250566),(500,10330541510782464761876),(502,1491011),(506,15053020595190753755202),(508,923326993851793540),(510,1842030525804879918),(511,932334193106534532),(513,22817726532),(514,986377388634980484),(515,119860593524899),(535,9408965499558397796542),(536,1441184869127495697),(541,140753327743152),(542,999914030134444192),(557,262472305868950137102397882384),(559,8634089656273022886021),(570,436899197472735254),(575,119861130453138),(603,186923352809492),(606,633901773896640257494020816916),(612,9371954918370892693659),(624,77380587570810235267809436),(625,138553499295900),(628,1747456585514975276),(639,761196308224704647),(664,1013428127752831137),(675,140204712976574),(677,15436906723),(695,75566682310035130728202418),(696,68010194893611054185111712),(702,945856013818933400168695578686),(718,1878038432035807257),(719,436900844928368672),(720,2213825479221123907592),(721,999917878961954982),(725,1639370194458083372),(736,1135037413527748780),(740,17114833071),(741,1648378493358686254),(750,76775497444674020832575662),(756,68723033915421),(757,68727664451613),(770,1945622115810689074),(782,139104932864215),(784,16711950551),(796,208915733127276),(797,1144052860663316666),(818,9482775003198496850098),(819,311992929939422362203222278210),(839,1751936540138848260),(840,12987660880249826844704),(841,1769950938648330244),(842,1396185707164639270),(843,175933739221024),(844,7674552683927042113669),(845,1751958533056086060),(846,1823994134176776196),(847,1531353631047827538),(848,1842008532686258180),(849,945855437886095507),(850,229256563998828),(851,1387138925356941337),(852,1053969319149887660),(853,3547445),(854,999903581619593363),(856,66526292525078),(857,3547409),(858,163423802254450953630540414980),(859,1153060606586691772),(860,3350805),(862,3252503),(864,3318039),(865,3350807),(868,3449113),(869,3514649),(870,3547417),(871,3186971),(872,1148541614803321039),(874,3318043),(875,3416349),(876,18135842874288826334003220),(877,3514653),(878,3547421),(880,3350817),(882,3252517),(884,3186983),(886,3252519),(887,252559716987521837668862312452),(888,3350823),(890,1585320400316006417),(891,3481897),(893,1769972931565568044),(894,1148548762098712766),(895,1783483730447679532),(896,14352044320389790793794),(897,186922480082973),(898,1842030525603495980),(900,1338760365869130634451910846971913),(901,1176501089039917271056484411686916),(904,2531609),(905,169882935590932),(907,51177427936563469212387987540404125700),(908,138553766936617),(910,208923115102330),(913,3547447),(914,14794766178158820032578),(915,14942340130748496445506),(916,1026918033095172228),(917,229256698241084),(922,3547457),(923,8120721461),(926,140203706269883),(927,15385134048311459332122),(928,4612172460518827065376),(929,14610298737421724516418),(930,1148557008569802909),(931,8301958157414907936913),(932,3318111),(933,841825221054393727313638400004),(935,1157564758922084448),(936,7674606730971398152334),(937,113260906021007),(939,436893148346974240),(941,1400667318371532822),(942,9187550532427432124542),(944,436900845062684704),(945,1878068121400131634),(946,544968543817842724),(947,572025877656272925),(948,126458334470291),(949,80273342496875),(954,563009333827878972),(955,756685010740740136),(957,1026900988382969956),(958,1134987379439861884),(959,1143994578694602878),(960,963850593599782998),(961,3449189),(962,3121511),(969,1783486482179801134),(970,819735405523927094),(973,1261030437799796756),(974,1860053722890649650),(975,1035908187637710950),(976,684627416702812184),(977,1441220603456757785),(978,1008886589873487968),(979,810728206269186100),(982,3121529),(983,1117012568181407864),(986,1040455772025577641),(987,1544768760739938326),(989,1711436586065690677),(990,4686035996358532849689),(994,2810165),(995,633901773121805018081938186396),(1002,1148556458747240655),(1011,572025876314030128),(1016,563017030140674077),(1021,436893148883689497),(1022,9298190436981426847892),(1028,25569304658),(1032,4685909895567288541209),(1038,1153052361860325581),(1044,572025875844210736),(1048,1031423831812808851),(1050,1153060607928934576),(1052,1035953268285448208),(1054,1396149423549374502),(1055,229256563490836),(1056,1031423831812767891),(1057,9408893420521936748706),(1058,7564052382712339865754),(1060,14942159953224739758086),(1062,9445881507353757687953),(1064,8634058124478226407589),(1066,115465033918161135642271766),(1068,1035926876180766772),(1069,15436415097),(1071,14832672933),(1073,633900261816965561004399526040),(1078,1153061708178972848),(1084,76774980796214072717869191),(1090,119998505593084561080893444),(1096,563017030879191122),(1100,9408979016955356160162),(1101,139653278580805),(1107,11363649245956354228265),(1111,1153061709319774415),(1112,824258248953725061),(1114,139653278580857),(1116,125356540370998),(1118,98966516506685),(1120,126457663250575),(1121,7785350250756844961924),(1122,9445746397716005191887),(1124,1116972980930379896),(1126,3468379729263694389268),(1127,126457663250599),(1128,125356406153268),(1133,186923755388948),(1140,2535563670948496279326199804018734),(1146,309517049676330112222436499502),(1151,10330424396850718212115),(1158,1396149973305188390),(1160,14093884496543895789647),(1164,1540287703718486098),(1165,2892057),(1166,3579091706258489769992),(1167,99517413433477),(1168,12752183477),(1169,846776247090651269),(1170,1720444885033271358),(1171,188022797295638),(1172,6383316631413488566420),(1173,22818021444),(1174,1477290084553752584),(1175,1720444882952806462),(1176,1387141674136125465),(1177,1387141674270367769),(1178,3383639),(1179,3383607),(1180,12617949347),(1181,2287643992258695602198),(1182,3416445),(1183,3579091736498885148704),(1184,28318010464902690997973752619012672195767316824068),(1185,130857387319462),(1186,10330568524683647590420),(1187,463918594066161684),(1188,1860056471401062422),(1189,1878056573977665561),(1190,175932665479228),(1191,1643872141999194156),(1192,1396149973036736534),(1193,1148557009912430812),(1194,1144019320726470803),(1195,22817726484),(1196,563017029469511709),(1197,3383679),(1198,3137917),(1199,11363464594523139842073),(1200,1067452076055625780),(1201,3137657),(1202,2810197),(1204,140753461944496),(1205,140204712886460),(1206,3579091736498884837398),(1207,3137889),(1208,1724931989905735712),(1209,188571747647508),(1210,77380661348783180349800610),(1211,3121461),(1212,17114259622),(1213,17114259634),(1214,3416405),(1215,2892117),(1216,139103590695108),(1217,1544788004810915872),(1218,1387177408264028180),(1219,3514721),(1220,2892097),(1221,2287666510258040504352),(1222,3449173),(1223,123709488251033),(1224,139103724937380),(1225,1126024165750956215),(1226,1153061709319864508),(1227,1720444884831944759),(1228,1040449722765156487),(1229,3137857),(1230,1026943868463800416),(1231,563017029134024724),(1232,2629943),(1233,855770251199193230),(1234,999885439275049102),(1235,1387138925356941332),(1236,1153060608197492924),(1237,66526963695648),(1238,262470492037476332793191841836),(1239,1148549309102653602),(1240,100617260703879),(1241,103366241001619),(1242,3121495),(1243,68723503685652),(1244,15385156568508619440178),(1245,544965795038658580),(1246,38387195238940657773371433),(1247,104465886945415),(1248,7305734904839054360711),(1249,9445872513899069612189),(1250,175934678630432),(1251,140202229817554),(1252,972863841443676296),(1253,103366375415956),(1254,1053947328648847525),(1255,3416373),(1256,1153060607593390268),(1257,1153060606586618013),(1258,2793781),(1259,3025572302003441532948),(1260,3025572303103154487316),(1261,436893148883714068),(1262,1139511323186667668),(1263,104465886994601),(1264,9408893424920318804130),(1265,3514709),(1266,3025572305851933671444),(1267,17114833145),(1268,11342733448),(1269,3449209),(1270,66524480405536),(1271,3088725),(1272,10330568524683177787400),(1273,66526292508692),(1274,1148541612789596302),(1275,123709555400902),(1276,140204444541157),(1277,1720444883154198590),(1278,1153060608801546448),(1279,100617260679231),(1280,77380587521269540660576461),(1281,1878038432035807252),(1282,1819512527466643500),(1283,1040428282288341127),(1284,1153060606787821737),(1285,115465033918152339079282710),(1286,1035943925054242950),(1287,8523427204579873710249),(1288,68727665008700),(1289,169882936098876),(1290,4612235490570833002516),(1291,8523404687681248616600),(1292,819740897712480277),(1293,4686035977664687652902),(1294,3514711),(1295,1396185707164614694),(1296,572025876314030112),(1297,186922815430681),(1298,1017933926403367090),(1299,22817685575),(1300,1387154318989631508),(1301,1157562003633438744),(1302,16980582616),(1303,7674638264415596716168),(1304,77077654932443652016119970),(1305,274854729019115366590001463342),(1306,17114800344),(1307,3449175),(1308,3137879),(1309,3449161),(1310,68723503702036),(1311,1153061709319880926),(1312,3449143),(1313,3137847),(1314,4612235510914549547037),(1315,32039596730626465721270276),(1316,1031424932129906845),(1317,792726454156796037),(1318,9335106447525834768546),(1319,188022797295686),(1320,2040033),(1321,2793753),(1322,210564866326588),(1323,4612235510914549776416),(1324,4612235510913610252320),(1325,1387141674270367780),(1326,100617461989524),(1327,12618144956902162448454),(1328,360326457660178440),(1329,139102919516317),(1330,1441221703438303264),(1331,1139536614974398628),(1332,136903560200289),(1333,1396149973036736550),(1334,8389042201),(1335,9335106447525364908189),(1336,4686022487209387999264),(1337,9371945888628964851854),(1338,9482657902458339401864),(1339,810740300292358169),(1340,235851754487840),(1341,127008962560166),(1342,572025878663061574),(1343,1026940575633997924),(1344,2287666510258040471572),(1345,9445804942310728138925),(1346,123159866179671),(1347,4685909891720340357152),(1348,1148557008368713906),(1349,1148555905367113890),(1350,4612235516959716245536),(1351,1544764912113598486),(1352,14698610903),(1353,22817841172),(1354,22817841234),(1355,98966515687445),(1356,193528073035808),(1357,3121493),(1358,8449626689444714094714),(1359,1711554783766609940),(1360,28790530068),(1361,1787965337157812228),(1362,1153061709319749822),(1363,1873515038850056200),(1364,572010484829044756),(1365,207261498900500),(1366,140204444541154),(1367,208915598884917),(1368,125356406538292),(1369,129757741613093),(1370,999903583431557277),(1371,1153060607593193645),(1372,26297162157928486757777430),(1373,1017933926738911410),(1374,454916890826055700),(1375,12282404927),(1376,125356405727284),(1377,23019012116),(1378,22818234436),(1379,1148541614467629209),(1380,68726724911124),(1381,17114259637),(1382,103366375415972),(1383,1878069772278186061),(1384,129754184147025),(1385,2302073),(1386,1711554783767003156),(1387,544953148775776276),(1388,1153061709118447806),(1389,226507784814612),(1390,1148538865957093533),(1391,1261096408027660296),(1392,8633927506343123763357),(1393,139103590695076),(1394,1711554783766675516),(1395,229256563556412),(1396,139649252048997),(1397,109413689344135),(1398,756695457309204614),(1399,99517749108884),(1400,2072825),(1401,1387137825643986969),(1402,92919739514929),(1403,1441205211233648665),(1404,369312763308326932),(1405,1720506457818644542),(1406,27984953364),(1407,154485544845344),(1408,9224227824150620029085),(1409,92368640614409),(1410,154487893917728),(1411,3579028655863706583048),(1412,1139536614974136484),(1413,186930197839892),(1414,1585381974309847072),(1415,1720444882952634419),(1417,226505905651744),(1418,824251651548455047),(1419,10330424401798990340103),(1420,1585320401457225760),(1421,66497856833789775383339156),(1422,27985068100),(1423,1445673074249859080),(1424,106398017173118713994616852),(1425,1153061709319880894),(1426,1540300898059345990),(1427,117661570228358),(1428,945824577910286286126261583916),(1429,119307212955735),(1430,1396146124611698710),(1431,1540278906014556182),(1432,1261030437799796758),(1433,572025876179771424),(1434,10330415389651463372805),(1435,117661570228391),(1436,1878069768117198877),(1437,7674624745369370738828),(1438,314470321470415540720478142508),(1439,125358687567913),(1440,9371909852130196578344),(1441,139653278580777),(1442,945853788819980435),(1443,1071983720276615343),(1444,1927609364018274324),(1445,23690100756),(1446,16711868569),(1447,972869339471618183),(1448,139104932782233),(1449,1540287703248683030),(1450,138549740404837),(1451,117659019288662),(1452,9445746394417134698656),(1453,20737351700),(1454,9445746394417134690464),(1455,1040455769877504071),(1456,118757994471557),(1457,846776246755106969),(1458,3088727),(1459,8117414171977224265876),(1460,1153060609606852796),(1461,22818234450),(1462,127008760733831),(1463,999903582626250887),(1464,1153061708313157822),(1465,124807187701924),(1466,124806717800596),(1467,100617260441735),(1468,127005875388551),(1469,999903582626250897),(1470,140753461969005),(1471,1135011021691650204),(1472,1031423832416747653),(1473,131403921899695),(1474,12282405039),(1475,4685968442362444513312),(1476,1148541614534877394),(1477,1017928977191755954),(1478,122058073039008),(1479,8301827554674377588872),(1480,66497856797758229383905413),(1481,1139540462862303355),(1482,208915733127228),(1483,8781650092566125265041),(1484,6494006103054195196039),(1485,761194658957254801),(1486,130857387729094),(1487,1720444885033402430),(1488,66524614623264),(1489,1135007172124975158),(1490,9445881505702812680354),(1491,1135033560404377661),(1492,93701196901639459355156502),(1493,1130533264211607716),(1494,77380661348778229326250146),(1495,138553766936697),(1496,1261045830962585620),(1497,4685896380920115945494),(1498,227055460081734),(1499,1148544913740587177),(1500,1148544913941913769),(1501,7047444454062500708488),(1502,1153061709319880919),(1503,186921540362265),(1504,122060489285830),(1505,18858147860),(1506,306262368525123592),(1507,436886549196644360),(1508,14647012062339038109700),(1509,1270064574820999191),(1510,10330320812410021150725),(1511,9408965480865357799581),(1512,968373436022988947),(1513,118209647976595),(1514,7674638256168252850309),(1515,4686035998008270110752),(1516,572010485097414688),(1517,1396149973036482579),(1518,1396149973036507155),(1519,1585336894333083680),(1520,4685909891718997868564),(1521,77078171589914098054824056),(1522,1319612968828518444),(1523,125354795540508),(1524,1153060607593251003),(1525,1720497661725851710),(1526,9445872513899875115196),(1527,1117015317564457080),(1528,1396163716931960851),(1529,62870636594536924620849285),(1530,14094708658021262041135),(1531,1144034165945630846),(1532,53199119357155448965890183),(1533,3137817),(1534,208924121587772),(1535,25502392427),(1536,25502392379),(1537,1720444884831576111),(1538,1153051260871901359),(1539,22817841243),(1540,1441205211233746973),(1541,140204713033950),(1542,1153061709319749815),(1543,140204712902846),(1544,1139542110049312935),(1545,1396146124343336982),(1546,14020966716623521423392),(1547,2793593),(1548,1261030437799796741),(1549,102762605831893550935097348),(1550,1697874653382606856),(1551,1153061709319692471),(1552,1135029716073300092),(1553,1153061707843240112),(1554,119687567288490562035482690),(1555,210015244607582),(1556,210015244501051),(1557,104466155495590),(1558,175934544527392),(1559,115465402853049207104331808),(1560,1441221708136013856),(1561,1004420926618452022),(1562,108312969494662),(1563,972877036053012627),(1564,114861382656092462492778540),(1565,186922480312397),(1566,1148555359436914878),(1567,140203236311206),(1568,1720480069539807326),(1569,1148548761762906235),(1570,14093884496543492988990),(1571,1720444884026376251),(1572,810740302977540228),(1573,1153061706299728048),(1574,932341890627543180),(1575,127008023109777),(1576,1711554783766782029),(1577,269902968788186869195566759980),(1578,1837529677708247086),(1579,29319919473846178935898120),(1580,991299),(1581,1040453574143295654),(1582,1819512527466668073),(1583,1441221702968533024),(1584,127008761110703),(1585,140204712566957),(1586,981902380337037398),(1587,2287666511357552099350),(1588,136354743648297),(1589,436900846404632596),(1590,77078356106898277798420642),(1591,210560637960224),(1592,63473212927221098099327446318045315116),(1593,22817759300),(1594,2287666498711490576404),(1595,544953148775759880),(1596,1860056472475123774),(1597,9335169515514481582200),(1598,1139540462862303419),(1599,9335183041156771053688),(1600,9408965504507206680751),(1601,633901773822772284584671551608),(1602,1153060608197230779),(1603,193520556695584),(1604,6494042136800291520647),(1605,633901773896631307477961785506),(1606,1148554809681100897),(1607,125356539822121),(1608,4686035998008270094368),(1609,2089209),(1610,572025875844210726),(1611,9445881514501657575622),(1612,9445881505701806047394),(1613,122408425186410819356295234),(1614,119688342092277903713206338),(1615,215421516141055859897210675204),(1616,127008023109798),(1617,8523395679932774629508),(1618,4686022494356415168544),(1619,1720444885033402462),(1620,52292129844532700460974216),(1621,77380661366799227187118225),(1622,186923754921989),(1623,936844940499099788),(1624,140754603163823),(1625,6493974569610130817159),(1626,186922479886361),(1627,66526963810336),(1628,114907086069792),(1629,10330541511881976389654),(1630,631420755293017883389604470946),(1631,1148554810150936802),(1632,1585320401456857105),(1633,1585320401456799761),(1634,1396172513025081391),(1635,3456759802610970293228846808983953707041439748),(1636,125355600846888),(1637,8191282198221545406598),(1638,8302021209458958532742),(1639,1724945734069534770),(1640,1139548160517742812),(1641,1153060609606852828),(1642,569517707998579937306322608276),(1643,125907840303268),(1644,1153047412648550576),(1645,210565000568892),(1646,4686035996356855111709),(1647,50780529785106249844555816),(1648,119687567256963715040862274),(1649,9187518989634968633441),(1650,972895729294057607),(1651,208915598770267),(1652,50780529785106249844572200),(1653,118757524643976),(1654,118757524643975),(1655,126455112474664),(1656,8412530547011919970436),(1657,62870636653085369849487496),(1658,125909249466541),(1659,6198813158030546354216),(1660,1121527164602957921),(1661,12282380463),(1662,463926293265309778),(1663,129757876101284),(1665,76772988214544303783600168),(1666,720662262310903941),(1667,129757876101316),(1668,127008962543725),(1669,6678478045741919027240),(1670,186923754954777),(1671,1121527164602982497),(1672,10810269458237556883522),(1673,1035925232349929606),(1674,1031423832416821381),(1675,1711543788650209312),(1676,572024231006421054),(1677,572025880273862718),(1678,9445746397714998100125),(1679,12617964804669589348377),(1680,1031427680908943508),(1681,3088695),(1682,115457101791187840623108118),(1683,1126026915805282482),(1684,1387141674270367764),(1685,306262368525139988),(1686,436886549196644374),(1687,1585320400517308441),(1688,1139536614907412668),(1689,1261061223655587860),(1690,12655038445049581330454),(1691,12282282131),(1692,1261025489527685137),(1693,1585336894333050909),(1694,1153061707239112879),(1695,208915598884909),(1696,9445872484759528251524),(1697,8302034753247350751377),(1698,767606847874518221259964350482),(1699,9335065933273747423377),(1700,8449626707038980866180),(1701,1153061709118496990),(1702,9445881514501254799550),(1703,1153061707440578750),(1704,25300713540),(1705,8120844356),(1706,169328347856925),(1707,140200014921894),(1708,140754602811582),(1709,14020556928097073471548),(1710,436886550001983513),(1711,140204712960220),(1712,118761685926095),(1713,1153051260737683601),(1714,92919001415825),(1715,176476179898393),(1716,1441185968370745361),(1717,572025875844038685),(1718,1720444884832075831),(1719,9445746397716005191837),(1720,1396185707164614678),(1721,1396185707164639254),(1722,67103352950413652806238343),(1723,1148554809681158241),(1724,1153061709051387967),(1725,14314894102872073764880),(1726,138003609223383),(1727,15385134050509878386741),(1728,1441185969645789209),(1729,572025880273731639),(1730,12282355881),(1731,1031436478075805861),(1732,77380661308244735987212496),(1733,9445804952206936891567),(1734,127008962543780),(1735,1261023840260243476),(1736,1441221703773904944),(1737,1400686560898859058),(1738,8302034751047790600349),(1739,208915598770229),(1740,11437553330685045284889),(1741,122060489294039),(1742,237503035449404),(1743,38387453493361538668937248),(1744,7563957791726800871560),(1745,2576128491667288936085707345477676),(1746,127005875388585),(1747,118760477499525),(1748,1387207095547764756),(1749,8302025743848535490655),(1750,1157556511243518116),(1751,1387141674538803225),(1752,1013396238090010760),(1753,125909249400996),(1754,127008962355364),(1755,1031424932129874068),(1756,1441220604396478496),(1757,10330568524685056933913),(1758,77077654891907956163715217),(1759,2576128490155799620174094440783916),(1760,1031427681311695017),(1761,5192923327529963504891684208263325),(1762,127005338443912),(1763,140753326710833),(1764,8707894651362471149736),(1765,71335072983966311997833381),(1766,1040457421293019305),(1767,4686036005155297280032),(1768,626468995135826796303411855517),(1769,208915733127221),(1770,981897982155882520),(1771,67103426629303556788863118),(1772,633902378470239620021729198242),(1773,15237433991081979469849),(1774,824255500174696583),(1775,633901773896631326170330546338),(1776,1711437685778194461),(1777,1711436586065240109),(1778,9150593984534951436436),(1779,779215655408902277),(1780,9150292209824074612856),(1781,1878069767647412269),(1782,1035953270835585078),(1783,1031423832416788613),(1784,13691822245),(1785,262463237744553761983627837444),(1786,1139536614974202029),(1787,130857387352230),(1788,1071983720276615337),(1789,1134986279256858705),(1790,17114800353),(1791,76473819410093227157823650),(1792,15906414724),(1793,14093884498193632993367),(1794,23623114769),(1795,130855843766437),(1796,51177306242105847302383458256748167174),(1797,14093884489946423287870),(1798,1008926177124515936),(1799,262470492037476332790507159556),(1800,9335047910074916995096),(1801,122113314174699270299787296),(1802,122060287959187),(1803,96768366002309),(1804,1153060608667254963),(1805,68725315641373),(1806,8744747577974843482260),(1807,71939720383737310022566057),(1808,67103352950438942177542276),(1809,1540300897388216399),(1810,1040455773166313607),(1811,119687567288493311217205314),(1812,1648378493358686257),(1813,8633932011042128601250),(1814,262470492037444807593115566084),(1815,11437373172956055117849),(1816,117661570228361),(1817,130857387704455),(1818,1153061709118447799),(1819,572025878663061559),(1820,11437445230550093045801),(1822,1261037034399776776),(1823,130857387212871),(1824,13691822229),(1825,129757741858853),(1826,846844681832268992830538719254),(1827,720662262310830213),(1828,12617996332616565317651),(1829,67103426665348848495566983),(1830,67103426624814251550908551),(1831,2150170653798360943369593620054020),(1832,163424407639697964630605348868),(1833,1652879341253935148),(1835,1711437685778645052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242637f81fb1545 0x43e08781130d41 0x36e24b3c3a713e5 0x5ac0c24b11833e) (w 0x1bec3754d018176 0x38ee1b2838c9b73 0x28126dccdb90405 0x326c72ac36f06d2)) (q (w 0x396e2378ace9cb3 0xc124e4c0771391 0x40c6f24e5d83ee 0x39860408e469cbf) (w 0x2a8a731c4530a5d 0x8845354e658232 0x3435f42218716 0xe41dc400d9a8a))) (q (q (w 0x2d1616a8b448d7f 0x1c0a6b4c1a11ad1 0x25f4733cd550c06 0x3dc5514e698d56) (w 0x41c07f877a9cd7 0x57e0af838a9cdb 0x62c02c82990435 0x39be0d48d5706fe)) (q (w 0x39ba4e1c6891385 0x10cc6534e6f8a22 0x35a738c4f9091e 0x11bc46d4e7381fe) (w 0x39de1bf85469ceb 0x120273cc5a90c81 0x18c0954e7b8762 0x195c311865c80c7)))) (q (q (q (w 0x39fe31486409cfb 0x121424983df0255 0x30ec2974e8188de 0x3a0e2b583049877) (w 0x166c3dd4e859a4a 0x7541744e878b2a 0xd0c73c4e898676 0x176c1c08b229cf3)) (q (w 0x3a3608189dc9d17 0x39fa57dcafb0af5 0xefc7074e7f866e 0xc6c3ce4e0f875e) (w 0x3a4610b85789d1f 0x31063118c410619 0x1e72749c2cd061d 0xba274ac59b0b32))) (q (q (w 0x394274bc1cd0676 0xfd2728c1bb01ee 0x6ec08d4e998c56 0x250274dc04f0237) (w 0x157a4a0c2c3039a 0x7444a04e9d8b76 0x17e04d805e9283 0x3a7e31683170cc1)) (q (w 0x6f2750c5cd1739 0xcfc4854ea38e4e 0x136c4114ea597fa 0x31c08d4ea791c6) (w 0x3aae2fe863e9d53 0x86a756c67b1819 0x17542e6831300b2 0x3abe33986750c16))))) (q (q (q (q (w 0x3ac647384db104d 0x383e1d483c51c1d 0x3abe1bf8eaf0315 0x19c2624c03b1891) (w 0x17342bb4eb38b9a 0x156275bc5491d6b 0x45c5ed4eb98c0e 0x22344b08d0697b7)) (q (w 0x57412b4ebb9116 0x1aa60ae86a884af 0x29ba1c7c15d071d 0x5745704a6f82ba) (w 0xbae0ae82ea95c3 0x27324bac15d12e9 0x5744f049cd82ba 0x29360ae8a4c93c3))) (q (q (w 0xdf25d6c15d1759 0x574421437d82ba 0x560ae80149087 0x7a00dc15d0035) (w 0x574636401f82ba 0x22660ae889898db 0x32f2645c15d1915 0x5746554cbd82ba)) (q (w 0x377e0ae8dde9957 0x370a6ecc15d1bb1 0x5746de4dc382ba 0x37460ae8dd09b7b) (w 0x9ea22fc15d08bd 0x574428427b82ba 0x38ae0ae8e2a90a3 0x8ca70fc15d1c3d)))) (q (q (q (w 0x574518423382ba 0x5760ae8dfe9463 0x14ba6ffc2c90f39 0xb247474ebd8816) (w 0x3afe5ff890a9d1f 0x213c4328eb710a5 0x18a46ff4ec1838a 0x3b0e00a87a69bff)) (q (w 0x2a52762c36b1409 0x7c3ca4ec792fa 0x7c3be4ec9802a 0x7c00d879e9d97) (w 0xb0c0284ecd802a 0x2d4a768c0071d9f 0x6c761496592ca 0x7846d94ec3803e))) (q (q (w 0x71c0e182f29b67 0x7842d885609da7 0x28c61bf8a309dab 0xdfc4bd860b0ce5) (w 0x5400f87769daf 0x3b6e6588bac9db3 0x293469ec3811a79 0x3b7e1c082569dbb)) (q (w 0xbdc0ee85c91759 0x2946eb818a9dc3 0xb3c4d786769baf 0x11bc76849af8c16) (w 0x3b8e54a88029da3 0x3b2a772c5fd05c1 0xe2a765c0150036 0x3b9e1708e0904b6)))))) (q (q (q (q (q (w 0x3ba6199833b1409 0x2222775c3451029 0x190a776c80101de 0x17545264ee59dca) (w 0x3bc60cd87d29ddf 0x124a779c5ad0ac1 0x2da277ac119078a 0x3d43fb4edd9dba)) (q (w 0x14fa54bca970fde 0xe046404ef78352 0x6940d688209903 0x6940d587d29df3) (w 0x3bf60d28de49df7 0x2dba77fc1a51029 0x36325b7c2570702 0xae412b4f0183ca))) (q (q (w 0x53412b4f038566 0x29bc0bd8175011a 0x3c1e37181d89e0b 0x95a784c1e51599) (w 0x1c0a785c37b06ea 0x17542fa49ef93de 0x105c1a78a4d1e06 0x18bc2d986510ca6)) (q (w 0x397e0d28e5e9e1b 0x1962787c09f1345 0x28643fc4f1184ea 0x3c4e0a5827a9433) (w 0x1fbc07f81070f41 0x1cfe313873e9e2b 0xb824e2c2a31389 0x39420eac33b03aa)))) (q (q (q (w 0xb546d24e5181de 0x173415c85f09e2f 0x3b6600d8ed89e33 0x3692764c01b1d91) (w 0x2d9c12b4f1b859a 0xa2c1014b6794de 0x3c765f88bdb0517 0x2c64087842b07e9)) (q (w 0x48c076852d17be 0x17c2215c39909e6 0xa34101496192c2 0x38b61d78e2c9e3f) (w 0x3c8606e80ed0d41 0x1214791c3971c59 0x3c4e00e8f129e4b 0x8da793cf0b0621))) (q (q (w 0x26e2794ca4d0526 0x117429f49b98382 0x95a796c6891e57 0xe2a797cf0b156a) (w 0x36944294f319806 0x16b475c4f33838e 0xdd44e64eb999a6 0x2c564df8b151bba)) (q (w 0x76279ac0fb0ef9 0x3c7c3314f3784c6 0x1a844dc4f1f94d6 0x26e61d783ad1c5a) (w 0x35b2716c4f91c59 0xddc2bc4f3992b6 0x20ac074880a86ef 0x20bc074880e9e77))))) (q (q (q (q (w 0x249c215848e9e7b 0x10ae2378a1d130e 0x2d2e2378b4b1a75 0x267a794c2ed1e51) (w 0x184a4cfc625068a 0x385a79fc3a50746 0x67c3fb4f418566 0xae4718823e9e87)) (q (w 0x1ed414f844104ae 0xb4c30783111286 0x7845844441861e 0x3d1e03787e89e8b) (w 0x1eba7a4c5d10aed 0x347422e8f4b89a6 0x2f3a7a6c5410a7a 0x25125e7c2571516))) (q (q (w 0x3d3e237848514a6 0x67c68f8cbb0a5d 0xacc1204cbb822a 0xacc103823e9ea3) (w 0x18c42878c829ea7 0x1ebc52689d09907 0x1d442878505013e 0x21746a3868908d2)) (q (w 0x3d5e28787ae9eab 0x270c3448c8310c5 0x218e0d4891306ae 0x3cb2641c5811201) (w 0x32244644f598a1e 0x4dc07e810505da 0x33360ab8ccc9913 0x232466688350f5d)))) (q (q (q (w 0xacc644808100f6 0x1a240d6885d149a 0x16cc3d74c899226 0x322432a86590c62) (w 0x6b448986891eb2 0x32260d689131eaa 0x193c15985d70be9 0x375c4644ccd949a)) (q (w 0x2be27aac0fd020a 0x1ec4644f5b8326 0x3d7e28b87ae9ebb 0x3d862798d35124d) (w 0x259623789651529 0x2fe27b1ca1d1d01 0x1a246694bf980f2 0x3d9e1ab8b629ecb))) (q (q (w 0x95a7b4c2930315 0x29346e08b731612 0x370611e82410522 0x2f3a404c8090c85) (w 0x1ec3be4bcf95c2 0x38042ad4f6b8102 0x40c57082f69edb 0x3dc64bf8a949edf)) (q (w 0x2d2c4724f739a76 0x27a46e04f75904a 0x10470049e983ca 0x311a6e0c55d0ab6) (w 0x18b631682c9199e 0x95a667c36f1249 0xbc417b82cf03ba 0x2fe27bbcae11c03))))))) (q (q (q (q (q (q (w 0x4547b04bf9856e 0x134c26c801e9ef3 0x3df6146865e9ef7 0x4b2431c4db10c5) (w 0x79c1dc4aff95fe 0x3e0626d8d6e9eff 0x333264ccc991759 0x1ec1d24ccd88ba)) (q (w 0x20c44f48ae30102 0x352c48049e983ca 0x15246e04f8389d6 0x3d2a7c2c3c31202) (w 0xb3c12b4f4b89b2 0x3e262758d4a9f0f 0x24d44b28f83124d 0x25962378a950e9a))) (q (q (w 0x17da7afc51f1ebd 0xa5c33a4f838566 0x293478185d5047e 0x3d22770cee1069e) (w 0x18cc7c5c2570466 0x17544b04f8d8c0e 0x20dc1a88a6f1e06 0x135c76149618c7a)) (q (w 0x385c4644f8f89a2 0x369415c82d51bba 0x3e46106885d1e4e 0x293a7c9c20d0881) (w 0x13e41df80d31472 0x3cc61b78f309473 0x15ea7cac0650255 0x1aac7734f978b86)))) (q (q (q (w 0x278c7404f998e6a 0x1c3c38a89350d96 0x8341bb4e819266 0x38ae7858e2a9f37) (w 0x3a027cec0311405 0x8346414e81822a 0x2e544da89269f3f 0x19a44a149b589e6)) (q (w 0x19a61068da50622 0x2d2a7d0caeb0741 0x11bc67e4fa381ea 0x1c0c4ea8d5499fb) (w 0x24627d3c2c31f4b 0x3ea623783ad12e6 0x8727d5c1a51cc1 0x90411e8fad8522))) (q (q (w 0x3ec60fb83029f5f 0xe9c58ecb1d0f91 0x253e4a785aa9f67 0x3b5a7dac3a71a11) (w 0xde455a4ed78a22 0x53c22e87ae956b 0x347442e827b0a7e 0x25740f44fb78366)) (q (w 0xdec1894fb9972a 0x38c622e8e309f77 0x3d2c7dec4630a85 0x3d34282850f0f5e) (w 0x2c7e58f838c9e9b 0x3a06077833f1d01 0x35ba0f9c1f30e35 0x324c4564d6f8a22))))) (q (q (q (q (w 0x3f063768e269f7f 0x3f0e0e181c50471 0x23227cbc3bd1f2d 0x379473080fb162a) (w 0x7cc1804b15834a 0x95a0f9c2c308de 0x249a158c2b70562 0x15ac78f47b78f6e)) (q (w 0x24d44ad8b250cc6 0x1c8c34986950dd6 0x27643aa874d03ae 0x4641b6846f090a) (w 0x7624eccf61022e 0xf8c2964be597ca 0x24d43b8812f164a 0x1d543a6897d0d9a))) (q (q (w 0x11bc33d89150906 0x1eba78fc0ef033e 0x2ae27e2c4d109ae 0x15f21e5c2010796) (w 0x24041b28da50c1e 0x3e7c1de83c30622 0x1d3449a895b091e 0x245423783ad090a)) (q (w 0x27661d689d88afb 0x3d7a762c3671d89 0x24041988d4b13a6 0x11bc1d68fa913ca) (w 0xdb40f94f9f8c5e 0x3d942318c7e83e7 0x11240c54c7f9eb2 0x117450485ef1e16)))) (q (q (q (w 0x181c57144498b5a 0x7840ae4a099eca 0x3ea62d68cd11412 0x3d942fc86331e05) (w 0x31fe42e85ad18fe 0x3f1e26d8fa51055 0xd445378f031809 0x3214781843a86a3)) (q (w 0x3e021a8c5ad06a2 0x10ee24584eb0962 0x3d360d484b11e99 0x183c1698f4904ad) (w 0x21427c0cf0b0626 0x3ae4318845d08c6 0x1f1e7b28a090f8e 0x13ac2798c0d1229))) (q (q (w 0x67c077846f18d6 0x23ac090843a90a3 0x1d7c35589328877 0x233449387b7070a) (w 0x1ede08a82c301de 0x64c6aa87111b75 0x10ec3db47118586 0x2be221dc7111056)) (q (w 0x1a840e04711833e 0x233627989d88f6f 0x38442da851f1759 0x32c453786550ca6) (w 0x1c42329c7f30c5e 0x1c4608a80ef08de 0xee24ecc1c315c5 0x73c4a04dbb801e)))))) (q (q (q (q (q (w 0x2a3e54784909283 0x25021e5c1190795 0x1d543a687231d1e 0xb8c17281cf0f6e) (w 0x1ede16187550d56 0x25060fd83c51571 0x149a02dc05b164d 0x11145524e8f9ee2)) (q (w 0xa6a552c62f0ce2 0x170c67c41b98372 0x3dc635582e89d73 0x1eba051c0a304ad) (w 0x7ec5474fc9897e 0x176c2bb41fb8232 0x3f2e2c68802951f 0x3f36445858d10cd))) (q (q (w 0x17e27e7c0d91615 0x16b44d484e1082e 0x2da4303869e89c3 0x2d944934fd18b5a) (w 0x24ca5b2c1150c2e 0x1b8c79bc6a71e6e 0x3f566bf888e9fa7 0x2a3a78cc5b51e31)) (q (w 0x17e2547c2570466 0x3d140ae4fd78b66 0x173c5fb415d8c0e 0x16d412b4fd98b9a) (w 0x3f761bc82569fb7 0x203a517c2b5145d 0x12f40778a970ca6 0x3762329c46f0c9e)))) (q (q (q (w 0x194c3284fdf8baa 0x29bc1ac8fde8ca7 0x3f862eb85ee9fbf 0x27842e98fc90ce5) (w 0x19542da85b31bb2 0x19ec317885d132a 0x30367af8c0c9f93 0x20827f1c2750ab5)) (q (w 0x32c45374fe58326 0x32c62d6862f132a 0x9b66e4826d0ab5 0x3b7a7f3c1f71f2d) (w 0x16244784edf86f2 0xf0c4de4fe98b1e 0x170c0fb857a937b 0x2c3c33183bd143e))) (q (q (w 0x1c8c49a895b14be 0xdb427987550e9a 0x3fb663082569fd7 0x38b27f7c6070c66) (w 0x11bc249848f0226 0x1adc6f84e2d9c1e 0x2da430385590ab6 0x20627f8c5ad0d0a)) (q (w 0x32c641d88ad1962 0x21c27f9cf0b0315 0xefc2e54ff594a2 0x10c6a084e09fef) (w 0x15642ad826d04ea 0x13862d685491b92 0x13846a0c5891201 0x2bc443d858f11ee))))) (q (q (q (q (w 0x170c58e8e7c89c3 0xee420a84dd0be6 0x9b41ac83a70086 0x15246e485590ab6) (w 0x350427985ad08de 0x19ec48a8fa31056 0x163c47b88eb09c2 0x1386578889310f6)) (q (w 0x1d543558e4305d1 0x20ac07a833d0906 0x2da44d4860709b6 0x163c47b85ad08de) (w 0x181c6e44b1d8d12 0x16b426d835919a6 0x2c74344858f11ee 0x2bc4449887b09c2))) (q (q (w 0x72c67f8d409ff3 0x16b42378649097a 0x2c74344858f11ee 0x18cc7f1835a897b) (w 0x16b425e8cd30c0e 0x2c74344858f11ee 0x3fe4449882b01ea 0xd6e578887b09c2)) (q (w 0x1aa225ec27f02e1 0x1a7477444e19e16 0x2c76397838a8c93 0x19427f1c2831359) (w 0x3b627fcc5b909ba 0x1cc62b4ffb8a2e 0x3c0dc4c57833e 0x3ffe16289ac9ffb)))) (q (q (q (w 0x1962800c58f11c5 0x16fe53782570b7e 0x16827ddc2131f75 0x2c222d0c0730326) (w 0x3552584c5bb1e22 0xb4c1864f118586 0x14aa801cf0b04ae 0x132c23f5005870a)) (q (w 0x264c19784cb81aa 0x1dc464432f85a6 0x250608c8940a00f 0x2f02804c48b1df9) (w 0xb346f74bc18a26 0x22be33e88ae9bdf 0x20d2426c6831099 0x7244ec48358d12))) (q (q (w 0x291e1cd8a4693b3 0x1ad244cc51d1131 0x18f475d46b58376 0x3c3633d8f0c9d77) (w 0x38027bbced31eed 0x19ec7ef49399272 0x3f7e769838e9c03 0x383a005c50b0015)) (q (w 0x5c6eb4e0f8732 0x32631280c89baf 0x310213dc1a504f5 0x1478e4c418c16) (w 0x18b61b8862c800b 0x33324b0c67b12c1 0x10047aa4ccd8d12 0x2ca66138b289e3b)))))))) (q (q (q (q (q (q (q (w 0x26ca1cbc3971371 0x69c5fc49b986ae 0x2ce61a48b3897f3 0x26ba005c4a70015) (w 0x10046eb49af838e 0x3c4e07d8f129baf 0x3c724b0c35712c1 0x4547ad4f1d8206)) (q (w 0x27c603989f09eab 0x322a7adc46f18d5 0x7ac7854c8b86f2 0x40362c48804a017) (w 0x3f6a807c48b060d 0x29bc32a86590c66 0x40461dc85609fb7 0x4ba0f9c11503e5))) (q (q (w 0x1212809c19b00de 0x2c2c6c643eb87d6 0x3d5a585c46f1fd6 0x106c7794f578a0a) (w 0x3f243298c0d0396 0x23dc2d68d5f0cf6 0x18bc73b89010b02 0x2142329c893122a)) (q (w 0x23ac32984f31e3e 0x194e578880b1126 0x1fa423482fd1f01 0x1b3410686892026) (w 0x236c2c087551202 0x2bc4405885d08de 0x6bc80987e885fb 0x1ebc3aa84490d9a)))) (q (q (q (w 0x134426b89571eae 0x23dc3448f4d0f8e 0x2174245865305fa 0xbf6578880b06b6) (w 0x10ec48a867d11d5 0x7ce57881f30e22 0x202c0f982fd1151 0x9020f9caf11126)) (q (w 0x23240e580810572 0x26fc16082d505ce 0xdfc518897b0d56 0x1c0c19e89150eaa) (w 0x23ac58a882b1f46 0x224c42e846f0916 0xbf60f9835b15e2 0x10ee2c08f911201))) (q (q (w 0x135c7ab84490f5d 0x5747b2868909a2 0xbf40d6843b11ee 0x2bc41ad81f310ba) (w 0x19ec7c48f9e82bb 0x231c46689150c5e 0x20ac161835b043e 0x57445488eb1f4e)) (q (w 0x320c578846f1126 0xf0c55442fd95e2 0x72c58589010877 0x23dc1618b5b05ca) (w 0xd4463d444995e2 0xd4642e8d5f0cf6 0xbf447b8449122a 0x11bc4758fa71056))))) (q (q (q (q (w 0x574454835b1126 0x2540bb42fd95e2 0x3edc6a3814f0202 0x19647ab87af0b6a) (w 0x1a247ac882b13a6 0xeb44f28331067a 0xbf47e381f3035a 0x224c0ae88a90586)) (q (w 0x31fa224c46f15e2 0x3f1c22488f70d12 0x22a416182fd035a 0x7cc449846f02ba) (w 0x95a0aecaf106b6 0x29347f78f0b065e 0xb342a48fbb1bea 0x246447b81f39202))) (q (q (w 0x1b144be893511b6 0x122c039812f0d8e 0x22a40ae885d08de 0x202c578819f09e6) (w 0xbf6578891511d6 0x5747468b4b1055 0x2a1a197caf1122a 0x23dc0f28db71f0a)) (q (w 0x2454279846f0afa 0x2bc4197880b033e 0xcbc17e887b02ba 0xbf657888a911d6) (w 0x64c415863d10c5 0x3c6c480432f9016 0x11260ae8af10b02 0x11242bec58f10f5)))) (q (q (q (w 0x7ca224caf11152 0x2174245887b0b12 0x112447b88a902ba 0x33347e241f395e2) (w 0x21740f28f091412 0x57422488f703e6 0x7ce17e8af11152 0xbf67858b7b1e5d)) (q (w 0x245408a836d1765 0x112657881f31016 0x23ac5a58e5f1055 0x3d4c46446538916) (w 0xd5c49189b31272 0x1124329815c8cb3 0x2bc4475891509e6 0x2f747168f4e8ca7))) (q (q (w 0x25143628937126a 0x202c224832f09ee 0x57446389070916 0x2bc448a81f306da) (w 0x174452641f38ca6 0xee423186b70bde 0x152467f855903de 0x24e2197c5ad0d12)) (q (w 0x33342e78f1d1f06 0x13447ab87af08ba 0x24040d68c8909ae 0x163c43d84498b02) (w 0x1a240ae885d0c7a 0x1ade57881f30ca6 0x27a41978d4110f5 0x57442e86b711ee)))))) (q (q (q (q (q (w 0x7ce57881f30ca6 0x1a244f4844911ed 0x3762224c85d0c7a 0x19ec42e8fc91dde) (w 0x322c2a3465398c6 0x1ade33d862f1d16 0x1adc4808ac31231 0x5740f9885d08de)) (q (w 0x3b7447b471195e2 0x13ac6a589010b02 0x19ec317885d0e22 0x576578815d03e6) (w 0x24040f9c58111ed 0x45440586b713d2 0x194e32988a910ba 0x61a388cbed1329))) (q (q (w 0x67c3f747c7829e 0x66c57f48518332 0x1604472486380da 0x27962c48904919b) (w 0xd2a0afc15f0721 0xe3415282a91d3e 0x8b2554c19f15ee 0xc4c34e81f718ba)) (q (w 0x241c4b681250226 0x72c43d819f118e 0xdb41b488a9059a 0xd5c17b8aa906ca) (w 0x224c39986f90f9a 0x3bc07480dd0856 0x18f44058f3b01da 0x241c0ae80d908de)))) (q (q (q (w 0x25b2092c4f310f6 0x3840cc8a871d36 0xbe4746882b01e6 0x484279815d08de) (w 0x2bc42be88f68df3 0xcd462e815e8afb 0x1a743bc87610e6a 0x13cc0798d3b0332)) (q (w 0x137420f817a82bf 0x24042a485590772 0xd5c06c85ad137a 0x1ad4011882b034a) (w 0x241c46380c702be 0x57408c82db0242 0x13cc454836d1766 0x4941ad857d0df2))) (q (q (w 0x2bc443d88eb122a 0x57e2578a34824b 0xd6c42e86b71a81 0x496578887b024a) (w 0x1be62a485d9197d 0x26f63fa80e91029 0x2092554ca430609 0x29ca561c88d01ea)) (q (w 0x118c7ab4aff9ed2 0x3502585c5430a7a 0x21ec42e835b065e 0x49657881250afa) (w 0xcbe57b8ddb0e59 0x238a1adc5811115 0x2774454457d8b02 0x3644058f3b1ef2))))) (q (q (q (q (w 0x8fa4eecaf102ba 0xd3c5268f03040a 0x293449c49cb9396 0x20ac804880a962b) (w 0x57406c80f501de 0x248c7ae4b5b95e2 0x19661ab86591372 0x23dc32c8f731055)) (q (w 0x36423789dd13d2 0x224c475812502ba 0x3cea32ccaf116b6 0x259447b89e906a2) (w 0x2454317867b0ca6 0x5745ad88930cb2 0x387a1a8caf1024a 0x16d45b382530ba2))) (q (q (w 0x2c9c2c089011b86 0x31fc7ac84ff11ee 0x1a240d984db10ba 0xd4407a882b0916) (w 0x3bc40580d9024a 0x2bc44498af102ba 0xbc430589c28ca7 0xd440ae80d906ae)) (q (w 0x11241a846598ca6 0x57432c8f3b024a 0x255a092caf10ca6 0x185c3d5815d92fa) (w 0x2392224c12506a3 0x1a7a329c8710b0e 0x1fd232cc5ad0a92 0x305c32c469f9f96)))) (q (q (q (w 0x162c2c8885b10e6 0x332232cc12508de 0x3f9c33149658b22 0x24d42798a5f03b6) (w 0x21fa4e1c7a912b6 0x11bc6a949dd8b22 0x2d6e20a83b893d3 0x15645b3c3a71aa5)) (q (w 0x16b4092846f0a92 0x11bc4f7861696f7 0x270e1b689c293df 0x33fa5d9c60f0619) (w 0x27825f6c5491b96 0x303633d85471e32 0x2a3e7818a83151d 0x352c1bc85750a2e))) (q (q (w 0x18bc33d85470b9a 0x305c0e28576982f 0x196409288b50b9a 0x95c2da886c982f) (w 0x151c2e483791e06 0x196409288b50cf6 0x2eda1bccc170392 0x2412436cc0d0392)) (q (w 0x4925dbc8fb0afe 0x16144784c0d8b16 0xde463fcc0d182f 0x26744724c89824a) (w 0xc4c1b28662933b 0x15e42bd860f0b86 0x24d44ad8a5f077a 0x1ea44718c8b89e6))))))) (q (q (q (q (q (q (w 0x11bc10686170b16 0x238c4e188a0997f 0x32fc23786170b16 0x32fe0928c890cb2) (w 0x1964664c48b1f25 0x9ea6e1cc0d109e 0x14140a7848501b2 0x3d6453f8e23072e)) (q (w 0x3a9c41181ad13a6 0x3b9c6aa88030662 0xb0c7678e2f17b6 0x24d46e188a106da) (w 0x1cd439186ab12fa 0x185c3d987ab0f52 0x22dc479884f1116 0x196410f846f181a))) (q (q (w 0x148c2b181251912 0x49463f8cbf0d12 0x15641d389e8981b 0x2dec6064c7f8b5a) (w 0x31fe63f812496f7 0x3b525d8cbb113e5 0x31fc5d98f0b16ce 0x49432c89d908de)) (q (w 0x32262c288e498ff 0x49263fcc7f1819 0x3dc32449e993d2 0x3b3c66282e101c6) (w 0x241445682c31376 0x1c8c1f6846f121e 0x32c26e1c7b30d56 0x19ec4ca833114b6)))) (q (q (q (w 0xe9c77981cb1b86 0x185c3d986ab13d2 0x2dec60685ad13de 0x17e24f4cc7f024a) (w 0x1ec415189871532 0x205c0cc861713da 0x19ec4ca89610662 0x4944f488971112)) (q (w 0x196460685ad0a9a 0x39441ee848492c3 0x13cc52f8491009e 0x24d43d5897d08de) (w 0x27a609286170f52 0x32224f7c1cb1de5 0x2a6609282f913d2 0x198c2b4828d0ddd))) (q (q (w 0x2524027836d0d2a 0x11bc2798a5f13d2 0x1c8c39b8659043e 0x1ea44ad89350f66) (w 0x3e624a4c1250c2e 0xb0c76781ff0c92 0x239c44f836d0d2a 0x3dc54c894911ca)) (q (w 0x1ecc391844901c6 0x87c23786170e6e 0x2dec606854d0cb2 0x2232324c12512c2) (w 0x4945bd89498b0a 0x22bc76646498c92 0x24146af84d109ae 0x30345bd86490b0a))))) (q (q (q (q (w 0x136c7d44961824a 0x27a62c289d91586 0xdb41618ecf1dcd 0x185c3d986ab0e6a) (w 0x2b0e2c288a29533 0x3f4419889e91532 0x11243d580e312fa 0x11bc4b086170e6e)) (q (w 0x153432c821f024a 0x19243448b7b181a 0x19260928b7b1292 0x3b32436c86d1169) (w 0x3c346ec8445098e 0x318c33d885318da 0x11142638a7e92c3 0x213c6368f0d1bb2))) (q (q (w 0x19ec63189610afe 0x21b42a58bb71512 0x40c7bb4445859a 0x1ecc3668cba898f) (w 0x1ec44c387a9126a 0x2012436c46f0c2e 0x3b824b0c8030afe 0x68427588390106)) (q (w 0x17dc226852f0a4e 0x3b4c58a82b30baa 0x120c06c886d12c2 0x1eac3d8897d130e) (w 0x19ec4ce8ded0c2e 0x11bc2228379176e 0xde63248659024a 0x297a222c58b11c5)))) (q (q (q (w 0x1b3449a812f07be 0x185c4f987b30f52 0x208a1efc46f033e 0x25847468f750afe) (w 0x4944ce8b4b07be 0x272c1188f269073 0x3647698aef05e6 0x192432c82cd1072)) (q (w 0x209241cccbf06f2 0x297c69d85691cbe 0x1ea43d88935130e 0x3de430b81db12c2) (w 0x13cc41c8ded06da 0x122c1bc8cbf133a 0x1924092861508de 0x7945b38ef286f3))) (q (q (w 0xde4324846f024a 0x2fa412b43798cb2 0x162c60b4839949a 0x72475a886492c3) (w 0x162c40149cb838a 0x2a262c5884e93d3 0x371470f8e310bed 0x92c12982b30ba2)) (q (w 0x258422480d9162a 0x1964092848b1512 0x4961bc86890c92 0x6c00f80150749) (w 0x135c3038b69199a 0x27645048ae309a2 0xde4344812503ca 0x1952092c6590c92)))))) (q (q (q (q (q (w 0x400443842538c0e 0x112672a838c86f3 0xc3a324c91b0251 0xc4a32ac1c7038a) (w 0x164443346598582 0x138632a84e09237 0x30a504c0a10315 0x2a66050818b0872)) (q (w 0x8342b18f330881 0xa4e14982568883 0x36a40c989ff0719 0x250c1894aef867a) (w 0x24bc32e83650b86 0x256c2798c8b0bf6 0xe941d087b4962b 0xcd41a08a0496cf))) (q (q (w 0x2c561068b1496f7 0x1ea2162c2c505c5 0x8ba58ac617162a 0x349430b85c31c7e) (w 0x24dc72e811512b6 0x96c1c94bb7822a 0x270a5f4c33b05d2 0x13cc3d4895b125e)) (q (w 0x30360d78d469387 0x1e4a60bc1b51a8d 0x125442a88850866 0xb7e16f838a8867) (w 0x24ba24ac59111d5 0x10cc42a8491051e 0xe641cd8a5e8867 0x34d45218a0a8733)))) (q (q (q (w 0xe6e279836d1ae6 0x10ce49a895b0865 0x274a3c9c19b1a71 0x11dc72448559c02) (w 0x22160d38f0488ef 0x2c642968bdf1849 0x297e2c8880a9417 0x30961b981f914d5)) (q (w 0x24bc3318b5f091d 0x2d7e04d80bc925f 0x315204ac24f0129 0x8341884c558e0a) (w 0x322e2d68bec98ff 0x2a640c184c90315 0x181c5b444c9813e 0x32c622c87da9533))) (q (q (w 0x352a65dcfb10af1 0x147c69e4cbf8a06 0x34e623087de9a6b 0x3d147818c0504ad) (w 0x30162d686070c66 0xe8a6d4c2c91be5 0x2adc41c4dc3880e 0x2ade15e823e9073)) (q (w 0x34d66ac8d351fb9 0xca6e5c56310b5 0x384a6ecc24b056a 0xa941c84ded96f6) (w 0x37b66f6836b1beb 0x37d2019c0a10065 0xc8c0c14df586de 0xe4c6e3852e8647))))) (q (q (q (q (w 0xad615a82569b8f 0x4da66fc07d19bd 0x1a45e64e1f80ee 0x309e613890e979b) (w 0x14b26ecc09f1bb1 0xaa41c94e2d889e 0xa3c2e54e2f8682 0x114c1fa4e318cba)) (q (w 0x392608b8e649c7f 0x32ea72ec58111f9 0x31fa65dc3bd091a 0x3ab44524c7f86fe) (w 0x39962b189609cbf 0x16b45b483311b8d 0x1ecc39a867b0c5e 0x17da6e3c7b1130e))) (q (q (w 0x10542ac4b0d961a 0x270c30b4e778832 0x39c5774e8b86da 0x3a6e2c2890495df) (w 0x67c74fc5851009 0x3ad62e3865e9d5b 0x2dea767c1af0a7d 0x3a1411748499092)) (q (w 0x15d459b85769d0b 0x2ede1b68bb6966f 0x219a769c41d0cad 0x1a6c3834edd8b12) (w 0xf1408d4ee1855e 0x6640d087d28237 0x3b9e2c788708fa7 0x3bbe43f836d10d1)))) (q (q (q (w 0x256c1868365161d 0x1bec19982e09de7 0x80c37786eb03ae 0x2f6c180811903aa) (w 0xb0c39186ab14d6 0x80e26284de83af 0x5ec0b884170a66 0x164443b46eb818a)) (q (w 0x186a782cbb90df7 0x27e447946698cd2 0x229433488770b1e 0x29b44854669921e) (w 0x3c1447949e793ce 0x243c47e8669120e 0x162c4834f05914a 0x19a678288fd0cd2))) (q (q (w 0x3c163d5893d0f75 0x243a786c5850cd1 0x2b2c44749e793ce 0x2294786890713ce) (w 0x7c3b549e7921e 0x241a786c01b002a 0x279c4034f198b0a 0x243c28e8e5e93cf)) (q (w 0x15b43c28ebe9cbf 0x12842d183bd03ee 0x15b628e85990b2e 0x397c2b684a91e31) (w 0x2294487866913ce 0x83437d456d91b2 0x110c0ac46698622 0x128c33488cf0802))))))))) (q (q (q (q (q (q (q (q (w 0xb54308831109d6 0x309a0acc30d05a6 0x56632d815912c6 0x166c0ac83651a31) (w 0x2d3448388a50b2e 0x4bc3a5812882b3 0x1ecc3d586cd12fa 0x3ac407488bf0c2e)) (q (w 0x15b40ac88070a46 0x1ac5e2466991b2 0x28b44838669075e 0x201c758853501d2) (w 0x148c46c856d02b2 0x3a48094535831e 0x6bc0d487e5104e 0x241c30b87b30d9a))) (q (q (w 0x201c29a8539094a 0x1a2446c856d02b2 0xebc57e453588ba 0x64c30b86690f56) (w 0x1294758890701d2 0x1a2429a8b5d1e5a 0x23642b68159100e 0x283c47945358a46)) (q (w 0x16142c5887711fa 0x173c5ce46698b22 0x14e40d484e68e97 0xfdc22e868b0a82) (w 0x19a448384a50802 0x14d645288d90a6a 0x24f47438abf111d 0x165c30b8d1b0f56)))) (q (q (q (w 0x241c485856d114a 0x128a334c8d90c42 0x11ec78d878587b2 0xc2a3f2c2cd1362) (w 0x293401a82051e52 0x1f943b5803f1162 0xfe16688571362 0x1f9626884d71e19)) (q (w 0xc4c10986891071 0x1ea44ad865f06ca 0x165c2cd88570c2e 0x161c47e48b1859a) (w 0x1f9401f88771162 0x16b470c830c807f 0x22c62c688f30d12 0x4bc1d78049023d))) (q (q (w 0x11cc1c284890252 0x1664160876305c6 0x1eac4be86ab117e 0x1b342cb859b0cbe) (w 0x185c3d4895b0f66 0x19a401f888f01de 0x15b40ac88070a6a 0x23f201fc8a511b2)) (q (w 0xc4c45fc20d0b0a 0xd944588877007e 0x185c3d4895b0cbe 0x22942b685970b36) (w 0xfe29a86690fca 0x19a401f861d120d 0xfe46c850b11b2 0x197c29ac3650619))))) (q (q (q (q (w 0x2b32334c5970b36 0x24845c28a4d2016 0x369472e47e590ae 0x1f94479814710ee) (w 0x1f9640388e7059a 0x19a406c895b15b5 0xb3442b8595071e 0x47a1c7c7e51216)) (q (w 0x12cc24e466988e6 0x185445f83130c22 0x165c2cd865f06ca 0x1ea44ad8c2709d6) (w 0xfc37d865b0c2e 0x22942b688d902b2 0x1f9651484828df7 0x223c5368af11215))) (q (q (w 0xfc1c786fb120e 0x23642b68159100e 0xd2452b403f914a 0xe3e0fc890882b3) (w 0x2e1a2b6c5a50f75 0x10f429d46fb8b86 0x10442d5443d8a1e 0x111c02980a890af)) (q (w 0x862458c1871346 0x22fe2bb857500ba 0x242636589e31ec5 0x73e0e783af13ad) (w 0x279e0928d9b11b9 0x283e46b858111a9 0x23524f3ca2d13cd 0x3d946cd8adb8b16)))) (q (q (q (w 0x18c426889e7024a 0x2bf614f838293cf 0x211a5c3c125110d 0x9dc6e44c27824a) (w 0x6c1ec42778ab6 0x14044f34d19886e 0x19dc2f2867293cf 0x4bc01484889cbb)) (q (w 0x25f43bc86cd01da 0xf342ba4e5f8ee2 0x3e5c2474eb18bb2 0x940944f0d994e) (w 0xcdc6d14025825a 0x300437f4f198686 0x12460d4f1d9a2e 0x306e6568129025e))) (q (q (w 0x79c2ae80390475 0x3a8402e8eb68477 0x188c5f5849c9e3f 0xa45234beb8c12) (w 0x4bc24484830092 0x30044744f298252 0x304a474c93d15ce 0x348e5d086171a46)) (q (w 0x4b4164804b1be5 0x348c1808305004a 0x1ecc3918bdd0d9a 0x67c5d04d238c2e) (w 0x258e4b18bf49e67 0x227224dc6110935 0xa7c6fb4f4d824a 0x1aa612582130d52)))))) (q (q (q (q (q (w 0x38d275cceb9194d 0x15b42b04f4f8d02 0xba417181cb0bfa 0x10542ee456d867e) (w 0xcfc3b245dd87ee 0x3d4e0a3886e8ecb 0x15e27aecc8d122d 0x3b0a7b1c1c50392)) (q (w 0x101a7b4c5190a26 0xddc429440789a6 0x2d340e481c50b02 0xee21bbc01910ba) (w 0x15742ad841d0026 0x213c0e48f738386 0x1fce3f9837786ee 0x21840e189911511))) (q (q (w 0x11962328d94909f 0xc4c3ca836d1395 0x4c0e3801d06ca 0x101a0e3c1c50032) (w 0x346c4e5440789b2 0x7140e485770b86 0x71e429884f038e 0x301c184c30909f5)) (q (w 0x214e1b68d24909f 0x1fcc0e3c585038d 0x18bc33d8b688fe7 0x70c2d6855e9b2b) (w 0x3dc0064f758392 0x39aa7c1c2c301c6 0x11cc2414e6b81c6 0x332c22181849f0b)))) (q (q (q (w 0x174c3c24ccb8942 0x1e1633986750c12 0xd8a1ecc43707b1 0x18ea0e4c1c90386) (w 0xdc462343638802 0x25f449e8ad486e3 0x347a56ac6170f56 0x105c29e47c58f8a)) (q (w 0x27de25389f6988f 0x1e827c4c51d0945 0x1946d44f9194da 0x4b40128bdd0602) (w 0x1a72012c6c91482 0x5c2520c0dd01da 0x2e3410d4da9811a 0x157c13a8b1a9f2f))) (q (q (w 0x16043cf4b1b9c3a 0x143c0d68dd69f3f 0x18dc54785749baf 0x352c2e686070c6a) (w 0x106c76946378d06 0x4143c04a8f8c0e 0x40c6d84ed381fa 0x1ec04087809b63)) (q (w 0x20bc79e8d8e9f47 0x1f144994fa9901e 0x24f477247c588de 0x1de43b886ab1f63) (w 0x1c4c4db82e69f6f 0x1c4e4e78fb085cf 0x11da7d2c46f1f49 0x23ea23bc0051f82))))) (q (q (q (q (w 0x1e45034fb18b02 0x3eee2ef8d06940f 0x1d2a7e0c69d1bd9 0x16bc2ac4fc7879a) (w 0x3f2e0d2817a9f93 0x27b27e8c33f1315 0x1d927eec26904c2 0x6947894feb8586)) (q (w 0x32a604d8ca89e27 0xd760b9835d02f5 0x40261a281970725 0x3dfe4c88f7f1a0d) (w 0x15b2805c5011b35 0x1ecc3d586ab127a 0x1de47348770a02b 0x15243ae8b9c9cd3))) (q (q (w 0x405e2858e208ebb 0x240a80cc92903e1 0x308a80dc8f90b02 0xa9457b4c238d06) (w 0x407e69f85aaa03b 0x31444d550218c7e 0x37d464d8a0498a3 0x32462798c90a047)) (q (w 0x12fc21c84171d85 0x263e304898e8873 0x2a52812c29f04ad 0x119c65750278c06) (w 0x119c7eb5029811e 0x116458290129faf 0x444377883c960b 0x40ae5788894907b)))) (q (q (q (w 0x2d747c78fbd1d85 0x118c7614f8f93ce 0x9741c64fbd88ba 0x40be285853ca05b) (w 0x409254dca9b1a19 0xc842fc85f704fa 0x40c67248e26a04b 0xcaa5b8cb7119f1)) (q (w 0x119c76144cb8996 0x184c266863aa067 0x294c4ab44cd8656 0xb5c06b4a5393e2) (w 0x40de2d78d06a06b 0x4b2324c6490a5d 0x3da424e4ad395a6 0x1ac0328aa2a073))) (q (q (w 0x55c0a584e4a077 0x2e403b87a7030a 0x105c21c80b500fa 0x16b47bf88668173) (w 0x55e4a488d10b22 0x32e444444e5882e 0x219a65cc8891e86 0x252446885911772)) (q (w 0xbc02786b49773 0x120c240848f124e 0x1dc43b7897d126a 0x3d0e23784f30a4e) (w 0x219c7308f1716cd 0x25241e985910362 0x3d0c44384a308d6 0x113441b8bb9112e))))))) (q (q (q (q (q (q (w 0x4840ad88890872 0xb5c12b4bb9882e 0x1e9c76a80fb01ae 0x284216bc8370772) (w 0xb5c08086eb0662 0x2dc04d88671b36 0x234405c85910166 0x61414e862508d6)) (q (w 0x221c21c84c5030e 0x6940ad81211e86 0x13044448895089a 0x32e420b84df0802) (w 0x1baa059c4e509c6 0x2844080808b0662 0xbfc2fe903905ae 0x82430b87b30e46))) (q (q (w 0xd9443385ed03ee 0x6c46a58eb71e3e 0x234405c8e5d0b22 0x225421c846b1292) (w 0x32e45dc8881098a 0x137c20084c30982 0x225c27284e3082e 0x3c7c59340b78166)) (q (w 0x252446880b99d42 0x10040598897016e 0x2ce272841709be 0x22f405bc6251421) (w 0x18dc269829d912e 0x20dc2c888671f7a 0x252427288950872 0x26c0c240b38166)))) (q (q (q (w 0x14dc30c42d787b2 0x2cc44988890a66 0x2cc30d889289cb 0x2ee62548d9a8a6f) (w 0x2cae27281211655 0x187a1adc35b1119 0x2cae05988931656 0x225c271815b1e85)) (q (w 0x18f42268b2b0cfe 0x224c81584e50a46 0x137a595c5370166 0x397620b8cb98802) (w 0x343c008823f1561 0x69c0c282d7016a 0x11ac27185e50bda 0x130429b84a3098a))) (q (q (w 0x13942918e5d1d86 0x105c21c902b0c7a 0x2cac44380b31126 0x2cf43018ace8023) (w 0x18941b68d6d0602 0x2d60508ec28167 0xb5e2e985191815 0x198221cc3a90901)) (q (w 0x2344449446b9c62 0x2d7a272c63d2056 0x69c17e453780ee 0x13d4227852685fb) (w 0x2cae03f8bf28bdb 0x2fce2a080110a79 0x38c60768a470901 0x22f272ecf230901))))) (q (q (q (q (w 0x141c7614e61834e 0x379c7c04f178a02 0x32745054de7841a 0x3d0e04d80c09417) (w 0x28fa7bfc25d1a45 0x18bc3398ddf053e 0x35a61b68d68853f 0x1c0a0acc62502b1)) (q (w 0x1de435580f51452 0x3d12514c77112fa 0x107c1dc4ddf8a92 0x9bc149403d807a) (w 0x9c4dd42938642 0x291259acb3501d6 0x20c55b4a458332 0x2c9c21f842e956f))) (q (q (w 0x10fe23e8a24885f 0x2484166832105e1 0xca449040d181a2 0xb342a480d10c26) (w 0x9f46e082f481a3 0x95c23ec1eb0ab6 0x7416685490426 0x2e02068ce9301a2)) (q (w 0x2e2a512c1ef1b82 0x100417a825708fe 0x156c5938dc10b62 0x2642593c00f03de) (w 0xe825c0c8610386 0x2d1c0e28217164e 0xb342a485770aea 0x152423e4b2781a2)))) (q (q (q (w 0x2bac2bc447d859a 0x2d1e1668549042e 0x186c5c5c5911191 0x1ddc1cf85590bbe) (w 0x3442a48b4716ce 0xb342a48a25164e 0x21744ff8d1a944b 0x2e042ad85df0c36)) (q (w 0x28940e181c51d82 0x158c2a68b270b86 0x1dda0e2c2cd0a92 0xf4c74849ff9716) (w 0xed42e78014944b 0x1eb431c4b27873e 0x186c4ff47ad8c2e 0x15742ac81ef0bbe))) (q (q (w 0x11f412b8abb164e 0x37342ba8f630426 0x289406882cd0af2 0x3fb2109c549038a) (w 0x15741da80151576 0xb3423e83a103de 0xf342a48a2501a2 0x15247b981c50426)) (q (w 0x71609287fe81a3 0x3a72109c12510dd 0x3d44db447d83d6 0x17a441545798bd2) (w 0x49446e45e99226 0x109420f8d06936f 0x1cfe238873e883f 0x1eac4ffc93d1ba5)))))) (q (q (q (q (q (w 0x2d1e16989cc964f 0x191c143840d1359 0x345c6008393071a 0xfdc1fd85209717) (w 0x341c42f89908a43 0x824570485f8b5a 0x370469087fd0aee 0x3b023fec54903ca)) (q (w 0x6fa6e6c58b0b0a 0x196c6e641bf836a 0xc0414583029d23 0x38c671884888517) (w 0x27da74ec47b0f4d 0x402c22f4ec1879a 0x38a44b18e5288bf 0xe2c13086409ca7))) (q (q (w 0xa3c65342618686 0x6b4255813e9e8b 0xdb41a287e69ec7 0x4543ad83048fcf) (w 0x71c1bb475b88de 0xdde28a8bb8838f 0x16fa5dcc4db182d 0x276460245bf89ba)) (q (w 0x3016149902493b3 0x31522bcc3490af1 0x10742ee4c178b2e 0x31560098de68bbb) (w 0x2c12431c2ad10c5 0x358466a419d833a 0x73e07b81ce960b 0x3c72196c1a10659)))) (q (q (q (w 0x6ec7c14cd597fe 0x2e2e5ff8b8a9bcf 0x3c764708d911139 0x23e27b9c5851205) (w 0x22922bfc9030afe 0x16662cd85991faa 0x259e30b89672029 0x365c38985a51565)) (q (w 0x3e0e19f893d074e 0x31241ae827502f5 0xd9432c87629893 0x185c3128d1b0f56) (w 0xe847504fd588de 0x2fdc00f801b002a 0x15dc14888be9fdb 0x18d465f50158be6))) (q (q (w 0x141477b4cbf8d06 0x161c481450589a6 0x409657387aa9def 0x7946db8fcf0ac1) (w 0xcc42d28e569b6f 0x2e926dbcf091b6e 0x27846154fcf93c2 0x10c61a184309857)) (q (w 0x18da748ce9113c1 0xa442bb46378a22 0x29fa81cc6071516 0x11742318fed0b16) (w 0x196c2e68cbf04e6 0x902126c24d0d06 0x118c81ec3b90072 0x16c476a81e10bf2))))) (q (q (q (q (w 0x93442d89610572 0x1174225424d8d06 0x40fe2c288248897 0x93432d8dcd1dbd) (w 0x1a0c32d8dcd174a 0x1d8a820c24d0a22 0x3db274ace951d46 0x3a8e2a48f0103ca)) (q (w 0x37e66fc85c31fa9 0xfd4791800713e5 0x39c427b8df90b32 0x17f42378f0d1cb6) (w 0x1eac39b82c70c02 0x185c3d4895b126a 0x18047c988aa8c03 0x11c00c81250916))) (q (q (w 0x18060078ea3041e 0x3db62458f931159 0x388c78684f70e4d 0x1d8c49a895b037a) (w 0x1eac3d48e5b1fab 0x22ac45286250c2e 0x3db43008cc907da 0x642b1846f024a)) (q (w 0x3f52300c20f0a9a 0x1eac3d48e5b0b32 0x158c23786250c2e 0xe5c4f94cc987da) (w 0xb0c3788ed1000a 0x1c8c3d582f907da 0x1ea449a8e230f66 0xfd21cbc46f0c2e)))) (q (q (q (w 0x7046bf862b0872 0x25f449a8e23072e 0x11bc30b87ab0f52 0xfb410f854d008e) (w 0x3324092890b05f2 0x3a8c107854d0ac6 0x180417c82c3001e 0x3e0c5734601a082)) (q (w 0x185c3d5862b867e 0x49430089171993 0xb2c72e4601a082 0x3a540de8df91102) (w 0x3c3471184f70e4e 0x25f472d893512b6 0x189430b87ab0f52 0x223c44b88951106))) (q (q (w 0x4941078ea30c02 0x3c2b1904108de 0x21e20dec54d008e 0x15ec1418391031e) (w 0x170c2cb8c171ca6 0x158c1b68d6d04c2 0x3a54164862505f2 0x39c472d84eb09ee)) (q (w 0x158c23786251e1a 0x24f439a82f907da 0x1ea44ad89350f56 0x180630b87b30e46) (w 0x180443cc59110f9 0x6f42a69041024a 0x394c15f83908c03 0x287c27585970592)))))))) (q (q (q (q (q (q (q (w 0xdb40698d6d04c2 0x18040fb8059042a 0x1c8c39a85632082 0x18943d5893d0f66) (w 0x1ea449a895b1ce2 0x21e417c846f0c2e 0x3c8a10ac125037a 0x34443342bf90ee)) (q (w 0x21e2300c59110d2 0x259e300812512ce 0x13dc16e8bfd07e9 0x1e640e0846b0ec6) (w 0x18044b38737000e 0x24d44ad8e71042a 0x1eac3d4893d1cb6 0x158c23786250c2e))) (q (q (w 0x6f443c854d008e 0x41040de89dd024a 0x3c6c59388d0837b 0x6a427f421592ca) (w 0x3b406c88231006 0x3c8c55189f301e6 0x3a5410a88b90596 0x162c47988b70e86)) (q (w 0x1eac72d80470ac6 0x3c3427b8e710c4a 0x185c3d4895b126a 0x83c0928baf08de) (w 0x6f482088b512ca 0x31c27b8e5c837b 0x23cc23786b1091e 0x1eac4be8a270b16)))) (q (q (q (w 0x1ea449a895b1ce2 0x2ebc82088b50c2e 0x16aa063c46f024a 0x1c3c786391bc6) (w 0x9a427442158c4a 0x38431c8a110d1e 0x1eac49e862501e6 0x13dc23540f38c2e)) (q (w 0x572235c79907ea 0x31e30b87ab018e 0x31c77a8f931171 0x2a2430b87a9126a) (w 0x31e237848b12ca 0x3a8c44082dd1421 0x120c06c81370102 0x122c7cd87f9035a))) (q (q (w 0x3a544be8549037a 0x24d4738848f09ee 0x1eac3d48e5b12b6 0x15342b186250c2e) (w 0x1eea0aec46f018e 0x205479782590b56 0x1c042f58c610f12 0x21dc3008869035a)) (q (w 0x396c0ae87f51066 0x15343128e7109ee 0x1eac49e80c70a92 0x123c275859112b6) (w 0x185c3d4893508de 0x21fc7cd88ac82bb 0x16441e28ef502ba 0x6f4820846f0916))))) (q (q (q (q (w 0x24d400480c70a92 0x1ac2004c6170f52 0x260048113078a 0x44e43b8f9b1149) (w 0x3e6c1f68f2108d5 0x44c1a880ef0c02 0x16442a485630916 0x1ea44ad89351ce2)) (q (w 0x1eac3128e5b08de 0x31c0de8bb70c2e 0x44e30b87a90012 0x3e6c4568a271a3d) (w 0x24d42c8811310fe 0x185c3d587a912fa 0x6f4820846f0916 0x902089c0c70a92))) (q (q (w 0x1ff42ad80390bc6 0x152478081e51d46 0x225c7c1848082bb 0x25f4237812502ba) (w 0x21fc6e686170f56 0x1d4c53d42dd8b22 0x410416e80c689d3 0x3e4017848085bb)) (q (w 0x85437886b9000a 0x16641a8846b01e6 0x15342b1812502ba 0x25f43d987230376) (w 0x24d47388591127a 0x396c23787a912b6 0x1fcc30b87ab0c4a 0xafc24040f985f2)))) (q (q (q (w 0xdb40698bdb09ee 0x25f43d9872301f2 0x256c49a8e710b22 0x185c3d5846f0f52) (w 0x3e6c0ae888081f3 0x3e41a882150c02 0x1534092848b0fe6 0x396c49e81bb0a92)) (q (w 0xb7430b87ab0c4a 0x31c0898009037a 0x3e674c846a8013 0xe5c07c83a91aa1) (w 0x3e6c4558ef50b22 0x256c0de85490916 0x1ea449a8e231216 0x158c48b846f0c2e))) (q (q (w 0x218443c815d112a 0x244659041018e 0x13fc3cf4009824a 0x209440288310366) (w 0x3cc79089490046 0xd441cb86a101b2 0x164442d8ef5000a 0x1ecc391858b12c2)) (q (w 0x396c45d80f90de2 0x39c447e86250f56 0x185c3d4893512b6 0x3a6c0928f7308de) (w 0x1682085850012 0x2b0c6db8b271291 0x24f442d897d000a 0x11bc4b086170f56)))))) (q (q (q (q (q (w 0x410474d81251ee6 0x92c5bf40058012 0xe841d1849e8013 0x3ce3138642818f) (w 0x3e6231845d14fd 0x30e2089c12511a9 0x1f3c39a862504c2 0x3c820dec7c9127a)) (q (w 0x856097812d0222 0x13d464e83f52076 0x1a8479088fe857f 0xb7610a806b00ca) (w 0xe5e0cf811512d9 0xb0c6f58ec50ec1 0xbc64f869d067e 0x46408b897d0902))) (q (q (w 0x14ac635896d0ee2 0xd244af446b88de 0xc6418b830089ff 0x6c1e8874a8633) (w 0x35b22f5c5491f92 0x1ae60c9836d18de 0x7bc0f28b5b2029 0x1bc66838cff0a92)) (q (w 0x1a603480ed0255 0x17f417d8261071d 0x2d62095c2cb0592 0x405a165c50b188e) (w 0x6b45b0813f00ae 0xc2217dc9f7094e 0x142c5dc4763896e 0x23fe09288d68ffb)))) (q (q (q (w 0x1a1c26d81a9205d 0x3b32343c8ff094a 0x257e26d84631e5a 0x257c3188f6512c1) (w 0x1a1c48086890a7e 0x23fc0d4850b09b6 0xc0409583048d0f 0x4ae17c83ed06da)) (q (w 0x277c4afcdb304ad 0xb4c4af49679766 0xb4c4b3495f8c1e 0xc5c60b4967861a) (w 0x1f1e0d287c693bb 0x16c42f949df8a2e 0x3dcc53d8bae93e7 0x11bc4b98b529547))) (q (q (w 0x2dfe2c088f892e7 0x35b25fec5891205 0x2e261cc5770b86 0x134c26746f98df2) (w 0x1cd411044cf829e 0x1448942218e46 0x1b345d84c4794a2 0x2ec648986170f66)) (q (w 0x31be623852b11d9 0x43c56983e50d61 0x43c61d83f4821f 0x3b463784f109da) (w 0x1ec44be89871762 0x232c48586170f56 0x244c62388ed08de 0x43e62388ed033e))))) (q (q (q (q (w 0x311c4768b151225 0x2b4e489891710f2 0x3eac4df8f351bc9 0x20b47058365034a) (w 0x261c5928d3b0aca 0x1ea43d8893512b6 0x21f462388ed0916 0x43c40689130b0e)) (q (w 0x245c56989030c2e 0x15a45da4ad39226 0x3a2c0ed87a91206 0x2b4c455836d0c2e) (w 0x23b4489891709e6 0xd4448941db988e 0x10e423b4ad381b2 0x45c5f886b10ad2))) (q (q (w 0x3bf4416447788de 0x43c406848b012e 0x185c3d8898715a6 0x43e4898c4711da) (w 0x13b423781191cb9 0x25f43d4893508ee 0x185c3d987230f56 0x242c4658913043e)) (q (w 0x43c62388ed09e2 0x25f42378a26821f 0x43c35886170f56 0x259c2bf410f9226) (w 0x22ac4308c7f06fe 0x21e40ed8913021e 0x35dc476410f9226 0x21f438c810f188e)))) (q (q (q (w 0x21f20edc87d17fa 0xb0477944778b12 0x15a624289d70e9a 0x3d441681a51891) (w 0xee420d856901b2 0xe9c0e58043095e 0x186c2ef8d0719fe 0x13cc237848b0c3e)) (q (w 0x43c68781db122e 0x34444a8c4711da 0x22ac23b890311f2 0x382a23bc87d0b1e) (w 0x38e46128b251fee 0x1e6449b893512b6 0x2874592456986da 0x3094116872107ca))) (q (q (w 0xcec7748c5d071e 0x3dc34e82e10666 0x15a438786f301c6 0x11bc16181fb000e) (w 0x89c16f43e589e6 0xdb42b4872d07ca 0x11bc16181fb000e 0x23b4465890b09e6)) (q (w 0x120a113c895188e 0xe6c08b85890f6e 0x225416181fb044e 0x21f423788cb1216) (w 0x23b40ed891709e6 0x45e5aa8477188e 0x20b4570814d1089 0xee46b48d3b1df6))))))) (q (q (q (q (q (w 0x1f340218735130e 0x95c6838cff0f9e 0x174467a85df0cc6 0x343c2a4861b0b86) (w 0x20341b684f310c2 0x43c62388ed1ef2 0x2d5447c811717fa 0x11dc0ed891710fa)) (q (w 0x13ac2798f5c822f 0x76e0878c4711da 0x15ec48b85c31c15 0x256c52783bd187e) (w 0x76c62388ed126a 0x7ee2e68caa83b7 0x3640818b4b1059 0x2dc2113cc4711da))) (q (q (w 0x19ca16fc67f0b9a 0x2ea1f2c6350a2e 0x16415d808d00aa 0xc3c67d8f0b0436) (w 0x11de30785491766 0x31461a8b6d0bb9 0x9b42ad8b8d1e26 0x107420d8521082a)) (q (w 0x11dc6a4803d0772 0xf8429444779a0a 0x25f449a8771164a 0x2c92294c4f30e9a) (w 0x12041ee83e71306 0x14a6279846f0a52 0x43a2b4cc93122d 0x14a4476457f9926)))) (q (q (q (w 0x15fe2bf8917188e 0x1bce62388ed0332 0x2e6c1078fab0ef9 0x6843f5880d022e) (w 0x20b42bf8c4711da 0x1a5445546f38de6 0x1d7c0f087231c56 0x240c2c0891911f2)) (q (w 0x11bc43084f30de6 0x7dc62388ed022e 0x2adc15e82410ad2 0x20340d087eb0106) (w 0x311c476810f022e 0x311c80745698afe 0x15a62b48121021e 0x16043b781db1205))) (q (q (w 0x23e40d0852d0462 0x20c43f58dfb05e6 0x3dac04180fd05a2 0x13cc7bc836d101a) (w 0x45c8158c93122e 0x311c476810f0ad2 0x12bc0998fde83b7 0x122c0ed88ab0c3e)) (q (w 0x311c08785692056 0x24841b28be083b7 0x324c48b8c4711da 0x36408785692056) (w 0x3f7c62388ed033e 0x8c608785692056 0x8c440682271fbd 0x15a48158c93122e))))) (q (q (q (q (w 0x89c4064231821e 0x245c11888ab1ef2 0x43c2b4902b1926 0x406a113cc4711da) (w 0x8c67a88dc503ca 0x3ddc41681990a51 0x245c0ed82270462 0x45c2b4902b1926)) (q (w 0x43e62388ed021e 0x45e23c85150945 0x21845d7815d1ee5 0x5545e9836083b7) (w 0x556168847b0d46 0x244a113c1ab1c3d 0x237c0ed8231969a 0x11cc79141db821e))) (q (q (w 0xd86244848308e2 0x14a6253847b1711 0x237c11881db10f1 0xf8c4ed41db821e) (w 0xf8e0c98bc48463 0xfd46df86c31a89 0x15fe301847108e6 0x1702361c0731239)) (q (w 0x333a13fc27f084a 0x67c297442589e6 0x1e662d388908de7 0x319a3dbc4f30f79) (w 0xc023f5c3370592 0x21e649b8935165e 0x205c54b88bd0b41 0x3d3a2d0c7f72056)))) (q (q (q (w 0x324c44b460b8c16 0xad615d82b4923b 0x2ca4b3c4eb14e1 0x1dc43b7872312b6) (w 0x1b3416e40b38ef2 0x51463549838eaa 0x2cf436a84710e7e 0x1dc419b83431caa)) (q (w 0x295c5228a711b9e 0x35a20a2c6250a56 0x32e236ac7cf0e6a 0xd143ab473f87ee) (w 0x1b540f447578332 0x275e1b68c088dab 0x1204248802f0d69 0x1f2c4be8a3712ae))) (q (q (w 0x138412c8b290f92 0xf141df88590786 0x38dc53e8a451102 0x40ac090862509e6) (w 0x221c2378a511112 0x124648e861f0952 0x13cc67c85c31949 0x221c55688970c4a)) (q (w 0x22243fb819f2056 0x256c75c44e194a2 0x22240cf852b0ede 0x398a35ad02b14a2) (w 0x247656788598ee2 0x34dc15c8e170f4d 0x287641b820d1c56 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15100485719),(3,1842008535035191302),(4,138551150108828),(5,1040455223410442393),(6,51509329287318229683920247373133037572),(8,121510062096436),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,69952773377026010453851045877095014422),(25,515045625780947561594479673489),(30,1613965),(31,7181353014),(40,13909236889828251287559),(45,117661570228367),(47,891803995416363143),(49,10330361342607443001351),(52,1261030437330010117),(68,14315015698960621871108),(74,918837137985609860),(75,193520556818461),(76,122056528617487),(81,837764099563708551),(83,1013423728363954336),(89,58654761489545219635935675994467565590),(90,8043699249427126542388),(91,69827377963068),(92,1148544913942167758),(95,62870636581021727692275848),(99,7969961802832651796612),(100,572025878461734967),(102,841825221054393727313638375428),(103,138551150149788),(104,127008962437301),(105,1720444885033271351),(121,208915598630972),(124,1026944424730042468),(132,85772108734599),(133,98966516703367),(135,16912449623),(137,139103523487844),(139,14698602694),(141,26296756257484226867380228),(143,25994340335139282386731012),(146,2072663),(149,63144820938417884861338463624692416516),(160,7969714099905478402181),(162,2576175536713918174877728993984544),(163,8412530502476195242009),(169,8080619758073603588243),(170,1135025315745267859),(171,1139522867991355444),(172,38388006895683748143300637),(174,9298199470569766068386),(175,1148554809211273368),(182,127006881996969),(188,7564052382712138514580),(206,53327991832593),(220,72241841135667322746634374),(221,548888),(222,115768077029812282895990846),(223,9408852909568585605265),(224,224307217989731),(226,139102583455768),(227,1335449),(228,15369609379),(231,369324309858295813),(234,1387164214124494893),(235,589386673847065438610858651662851745628200),(236,10773348923201055662084),(237,138550613057660),(244,14093884498192760496183),(248,810742502202318980),(249,136354743648359),(250,1026915284316102788),(253,9445881510651822882961),(257,1135030266232406171),(265,139102583586856),(266,123622995529544924586516488),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(272,130868507639794965915443237),(275,84122572824711),(279,13909236883231651323929),(280,3578988143258739310601),(281,1040433780048076967),(285,8449626696043126374533),(291,141303955308668),(292,1806001728584532012),(294,140202833453177),(296,210015244632123),(297,1153060608063275196),(298,6896234691593818120354094314086421),(299,102266259734690),(304,14020966716627682312237),(310,8707894651362471190696),(313,140753461969069),(315,8707894651362471116941),(317,67103500285673813031723156),(319,138554371768461),(325,767611684168060962188527058950),(329,105016045478050),(333,8523413684433464918150),(334,9371756723147675476020),(335,9445881522747390787746),(336,131401304367238),(344,837766848812695697),(346,102266460979345),(351,3122277208850921649671940579843860786418229266),(354,1387141674538803220),(357,9445746394417134674080),(363,140204712845519),(364,837769598330101906),(366,15090697696477651927065),(367,1148554809680838753),(371,562982942327210004),(373,1013422079700615325),(381,1013428127484100761),(382,8191178622027722629265),(387,136904231796888),(388,262472306053458114634320543810),(396,1396149423549374486),(399,126941712344346214680379418),(401,855787845599887502),(405,124258908332187),(406,53330340814865),(407,29319919505387871015403545),(421,307041168527758110209454997532),(424,8120885268),(429,126459139489844),(430,623988277361513036796581281932),(431,1031448573240713380),(432,1531282152656896006),(433,1144052860663226554),(440,1720444884026351671),(443,136903896260761),(444,125359359328352),(446,77380661434328480908484770),(452,1391646373744869408),(455,2150098843603716459575852614696964),(458,216060880781411),(459,3579091736498885025817),(460,1540300898059345987),(461,4685909891718528278550),(462,22817562677),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(469,229256563826765),(475,15302492357),(476,13691822212),(477,15302434948),(484,12618036870511105556559),(485,3800421137435417001991),(487,999917878962151559),(490,126458200178887),(491,16711950489),(492,126457864577158),(495,4686017983609290563604),(497,306260719257681928),(498,140754602909886),(500,10330541510782464761876),(501,186922479812617),(502,1491011),(506,15053020595190753755202),(508,923326993851793540),(510,1842030525804879918),(511,932334193106534532),(513,22817726532),(514,986377388634980484),(515,1013431426018992285),(527,127008962617485),(530,14093884498192760496175),(533,1062190941012775684812910567445),(535,9408965495159814340742),(536,1441220603255398417),(537,1022576859608056048777880059908),(540,22817685581),(541,572013784035155988),(542,8302025743848468627616),(543,1017933924859789459),(544,127007955804329),(546,125359358943328),(548,122113314269300151577575456),(549,8781663611061588770958),(557,262472305868950137102397882384),(559,8302007728900337180805),(562,8302034751047588880529),(565,2535563673064706809001755063615516),(570,436899197472735254),(571,2832506376084213489380856809711590614018236561),(574,9335083949869669720237),(575,119861130453138),(584,136901278507060),(586,136354475016233),(589,999917878962077875),(603,186923352809492),(606,71635791567149200395419796),(611,815247201408360601),(612,5152286701149666042906179533938824),(613,124259176767643),(614,9372081020809457844379),(615,9224385468831423414429),(624,75264155684703895549050932),(625,138553499295900),(626,139103523209268),(628,8523427199631467085967),(639,11363757328498918924313),(642,1153045214363517085),(656,1144037465621446861),(660,1148541614467260563),(664,1013428127752831137),(666,12282380351),(667,7674566194725924208775),(675,140204712976574),(677,15436906723),(692,138546787311669),(694,114859317089171251877290004),(695,75566682310035130728202418),(696,68010194893611054185111712),(700,8389042205),(702,125359358795872),(703,421971238626545148995989802887079138787352),(716,1878101112252096594),(718,1878038432035807257),(719,436900844928368672),(720,75262273801522309807603753),(721,999917878961954982),(725,1639370194458083372),(735,77380587431177754084917405),(736,1135037413527748780),(740,17114833071),(741,1648378493358686254),(750,9371981930071911170222),(756,9298275991627162361906),(757,1040457422635303047),(758,193522570109007),(768,8523427178735578038324),(770,1945622115810689074),(773,1148554809278128307),(782,139104932864215),(784,16711950551),(789,229263543345205),(790,4685968444562810036279),(795,1148544913673363618),(796,208915733127276),(797,1144052860663316666),(804,3579028655863706599444),(809,1035951070872805472),(810,1499299),(812,104465886920755),(818,9482775003198496850098),(819,311992929939422362203222278210),(820,25994967578498026805706756),(835,1139537164662710374),(839,1751936540138848260),(840,12987660880249826844704),(841,1769950938648330244),(842,1396185707164639270),(843,175933739221024),(844,7674552683927042113669),(845,1751958533056086060),(846,1823994134176776196),(847,1026913084218744856),(848,1842008532686258180),(849,945855437886095507),(850,229256563998828),(851,1387138925356941337),(852,15503646895),(853,3547445),(854,999903581619593363),(856,66526292525078),(857,3547409),(858,616563963368941160809544187929),(859,1148557008704020642),(860,38387896273747409478328345),(862,3252503),(863,13691822217),(864,3318039),(865,3579091711206761898004),(868,3449113),(869,3514649),(870,3547417),(871,3186971),(872,1148541614803321039),(874,38388006895679899986894865),(875,3416349),(876,18135842874288826334003220),(877,3514653),(878,3547421),(880,3350817),(882,3252517),(884,3186983),(885,41875083615627495819983196100263772296),(886,3252519),(887,252559716987521837668862312452),(888,8781713155606768435381),(889,193520556703769),(890,1585320400316006417),(891,3481897),(892,1148554809681158358),(893,8818115676067049373728),(894,1148548762098712766),(895,1783483730447679532),(896,14352044320389790793794),(897,186922480082973),(898,1842030525603495980),(900,1338760365869130634451910846971913),(901,1176501089039917271056484411686916),(904,9445881522749269713084),(905,1878069768117198884),(907,51177427936563469212387987540404125700),(908,138553766936617),(910,208923115102330),(913,3547447),(914,14794766178158820032578),(915,14942340130748496445506),(916,1026918033095172228),(917,229256698241084),(922,3547457),(923,8120721461),(926,140203706269883),(927,138553499295951),(928,4612172460518827065376),(929,14610298737421724516418),(930,1148557008569802909),(931,8301958157414907936913),(932,3318111),(933,127008962633926),(935,1157564758922084448),(936,7674606730971398152334),(937,113260906021007),(939,563003285104361501),(941,3210048754887929675801),(942,1121527164602982526),(944,436900845062684704),(945,6896281737547621384237903067496468),(946,563016477431971876),(947,572025877656272925),(948,126458334470291),(949,80273342496875),(954,563009333827878972),(955,756685010740740136),(957,1026900988382969956),(958,1134987379439861884),(959,1143994578694602878),(960,963850593599782998),(961,3449189),(962,77380661330763833568379014),(969,153933305790481),(970,819735405523927094),(972,563017030409273421),(973,1261030437799796756),(974,1860053722890649650),(975,1035908187637710950),(976,684627416702812184),(977,1441220603456757785),(978,1008886589873487968),(979,810728206269186100),(982,69827377963116),(983,1117012568181407864),(986,1040455772025577641),(987,4686035998007800291353),(989,1711436586065690677),(990,4686035996358532849689),(994,3210048753788418170905),(995,999919526551462041),(1001,85771571437601),(1002,1148556458747240655),(1010,1531393202123612180),(1011,572025875844169757),(1013,4611965274043569143830),(1016,563017030140674077),(1017,1335320),(1021,436893148883689497),(1022,1139534415212552337),(1028,563017030409273404),(1032,4685909895567288541209),(1038,1153052361860325581),(1044,572025875844210736),(1048,1031423831812808851),(1050,139103322087600),(1052,9445872497403442348194),(1054,3456754351945318668136057155427783325559963652),(1055,229256563490836),(1056,1031423831812767891),(1057,1148518522240204962),(1058,7564052382712339865754),(1060,262463237855234218180017823750),(1062,1148541614467260561),(1063,6896281739058815592781131782127682),(1064,85772108308513),(1065,14093884495994609393686),(1066,77380661434337277001351325),(1067,1639370194458026028),(1068,228704928768032),(1069,15436415097),(1071,139103724937437),(1073,279245718563242001),(1078,544988887064698905),(1084,15237402456538739040278),(1090,76472675441733133644497041),(1096,563017030879191122),(1100,1148557007630278818),(1101,139653278580805),(1107,11363649245956354228265),(1111,140204712927439),(1112,470469809105262994231984783497),(1114,139653278580857),(1116,125356540370998),(1118,98966516506685),(1119,8781690634856698331304),(1120,126457663250575),(1121,7785350250756844961924),(1122,9445746397716005191887),(1124,1116972980930379896),(1126,126458870407264),(1127,126457663250599),(1128,125356406153268),(1133,186923755388948),(1140,8458074321772422896898226357026862),(1146,309517049676330112222436499502),(1151,139103657705574),(1156,1932092070575652884),(1158,1396149973305188390),(1160,14093884496543895789647),(1164,1540287703718486098),(1165,98967321780276),(1166,4612235510913744609312),(1167,99517413433477),(1168,12752183477),(1169,846776247090651269),(1170,1720444885033271358),(1171,188022797295638),(1172,6383316631413488566420),(1173,22818021444),(1174,1477290084553752584),(1175,7748727289405614060789395989651518),(1176,1387141674136125465),(1177,1387141674270367769),(1178,3383639),(1179,3383607),(1180,846776247426293908),(1181,2287643992258695602198),(1182,3416445),(1183,3579091736498885148704),(1184,3210102794234831904775),(1185,130857387319462),(1186,10330568524683647590420),(1187,463918594066161684),(1188,126455917781044),(1189,1878056573977665561),(1190,175932665479228),(1191,32947139744644019507281964),(1192,1396149973036736534),(1193,1148557009912430812),(1194,1144019320726470803),(1195,22817726484),(1196,563017029469511709),(1197,3383679),(1198,3137917),(1199,8449433042908752453794),(1200,15436906617),(1201,11437553349376742924335),(1202,15302197369),(1203,8227819881103855435808),(1204,140753461944496),(1205,140204712886460),(1206,3579091736498884837398),(1207,3137889),(1208,1724931989905735712),(1209,463918594938552340),(1210,9445881510652762488994),(1211,3121461),(1212,17114259622),(1213,17114259634),(1214,3416405),(1215,2892117),(1216,139103590695108),(1217,15090972416054921527321),(1218,1387177408264028180),(1219,3514721),(1220,2892097),(1221,2287666510258040504352),(1222,3449173),(1223,138003810541721),(1224,139103724937380),(1225,1126024165750956215),(1226,1153061709319864508),(1227,1720444884831944759),(1228,1040449722765156487),(1229,3137857),(1230,1035953273654157408),(1231,572025877655953428),(1232,2629943),(1233,855770251199193230),(1234,999885439275049102),(1235,1387138925356941332),(1236,1153060608197492924),(1237,66526963695648),(1238,262470492037476332793191841836),(1239,9408839381174900383916),(1240,100617260703879),(1241,103366241001619),(1242,4686035998007800332310),(1243,139104865665144),(1244,139100368904339),(1245,544965795038658580),(1246,756690509506084885),(1247,104465886945415),(1248,7305734904839054360711),(1249,113949781466451338357882935),(1250,175934679687200),(1251,140202229817554),(1252,7969700589106596290695),(1253,15503483006),(1254,105015844151461),(1255,3416373),(1256,1153060607593390268),(1257,1153060606586618013),(1258,2793781),(1259,11806488217657130016797),(1260,9445872514449094074537),(1261,436893148883714068),(1262,33551454981412405991817260),(1263,1148538314254688409),(1264,1148522920622260386),(1265,3514709),(1266,139653412798505),(1267,1139534415481471191),(1268,125354527105048),(1269,3449209),(1270,66524480405536),(1271,139103590449189),(1272,10330568524684251570196),(1273,1071982619355644077),(1274,1148541612789596302),(1275,123709488152729),(1276,140204444541157),(1277,1720444883154198590),(1278,1153060608801546448),(1279,229256698241077),(1280,77380587521269540660576461),(1281,1878038432035807252),(1282,1819512527466643500),(1283,1040428282288414855),(1284,999912929481719953),(1285,980554901272097694701622673440),(1286,1035943925054242950),(1287,126459139768406),(1288,68727665008700),(1289,169882936098876),(1290,4612235490570833002516),(1291,8523404687681248616600),(1292,819740904289386517),(1293,4686035977664687652902),(1294,8523220019753010642996),(1295,1396185707164614694),(1296,572025876314030112),(1297,186922815430681),(1298,1040455773166428295),(1299,22817685575),(1300,194067829268509),(1301,1157562003633438744),(1302,16980582616),(1303,936844940499099784),(1304,1148518521837527202),(1305,274854729019115366590001463342),(1306,17114800344),(1307,3449175),(1308,572025877991907383),(1309,3449161),(1310,68723503702036),(1311,1153061709319880926),(1312,1823994134646661126),(1313,3137847),(1314,563017030140936221),(1315,3911083585281550499844),(1316,1031424932129906845),(1317,792726454156796037),(1318,1139514621721690274),(1319,188022797295686),(1320,2040033),(1321,391843406902665236),(1322,210564866326588),(1323,4612235510914549776416),(1324,4612235510913610252320),(1325,1387141674270367780),(1326,100617461989524),(1327,136349642727448),(1328,360326457660178440),(1329,139102919516317),(1330,1441221703438303264),(1331,1139536614974398628),(1332,136903560200289),(1333,1396149973036736550),(1334,8389042201),(1335,1139514621251829917),(1336,4686022487209387999264),(1337,9371945888628964851854),(1338,9482657902458339401864),(1339,810740300292358169),(1340,235851754487840),(1341,127008962560166),(1342,572025878663061574),(1343,1026940575633997924),(1344,2287666510258040471572),(1345,9445804942310728138925),(1346,123159866179671),(1347,4685909891720340357152),(1348,15302156409),(1349,1148555905367113890),(1350,4612235516959716245536),(1351,1139535514053419196),(1352,14698610903),(1353,22817841172),(1354,22817841234),(1355,98966516727829),(1356,1153060608197550268),(1357,209463743324185),(1358,8449626689444714094714),(1359,1711554783766609940),(1360,28790530068),(1361,1135015968889602169),(1362,1153061709319626942),(1363,1873515038850056200),(1364,1724912745834659862),(1365,207261498900500),(1366,140204444541154),(1367,208915598884917),(1368,125356406538292),(1369,129757741613093),(1370,1148539963320828061),(1371,92919873872017),(1372,26297162157928486757777430),(1373,1017933926738911410),(1374,454916890826055700),(1375,12282404927),(1376,125356405727284),(1377,126456051998774),(1378,22818234436),(1379,1148541614467629209),(1380,68726724911124),(1381,17114259637),(1382,103366375415972),(1383,1878069772278186061),(1384,129754184147025),(1386,68727597793300),(1387,544953148775776276),(1388,1153061709118447806),(1389,125358687854678),(1390,1148538865957093533),(1391,1261096408027660296),(1392,851279847053607069),(1393,139103590695076),(1394,1711554783766675516),(1395,229256563556412),(1396,139649252048997),(1397,109413689344135),(1398,756695457309204614),(1399,96725429587769733891203097),(1400,2072825),(1401,1387137825643986969),(1402,92919739514929),(1403,1441205211233648665),(1404,369312763308326932),(1405,115460939060763134205345854),(1406,1144045709810942134),(1407,9371945888629166178446),(1408,9224227824150620029085),(1409,92368640614409),(1410,69521204589670399416148116),(1411,3579028655863706583048),(1412,9445872502354264948909),(1413,77380403053827704053039224),(1414,106394917931006581512323104),(1415,1720444882952634419),(1416,11806479210458009477145),(1417,226505905651744),(1419,10330424401798990340103),(1420,1585320401457225760),(1421,567044850418962585529831628948),(1422,228702579818544),(1423,2287666498711490560008),(1424,106398017173118713994616852),(1425,1153061709319880894),(1427,207266465685557),(1428,115457101795687044351639596),(1429,62870636635070971340005509),(1430,1396146124611698710),(1432,1261030437799796758),(1433,572025876179771424),(1434,84629271732816998652125189),(1435,1071983720075542734),(1436,229256563433501),(1437,7674624745369370738828),(1438,314470321470415540720478142508),(1439,125358687567913),(1440,9371909852130196578344),(1441,139653278580777),(1442,945856537599049875),(1443,860288146155643045),(1444,1927609364018274324),(1446,16711868569),(1447,972869339471618183),(1448,139104932782233),(1449,1540287703248683030),(1450,138549740404837),(1451,117659019288662),(1452,9445746394417134698656),(1453,14027366532),(1454,9445746394417134690464),(1455,7674566190327542120583),(1456,118757994471557),(1457,846776246755106969),(1458,544987237797257241),(1459,69822218352273219801628804),(1460,1153060609606852796),(1461,22818234450),(1462,127008760733831),(1463,77077212192565436492284039),(1465,124807187701924),(1466,124806717800596),(1467,100617260441735),(1468,127005875388551),(1469,1819512527667970077),(1470,140753461969005),(1471,138553766936679),(1472,127008962273404),(1473,131403921899695),(1474,12282405039),(1475,139102583685172),(1476,1148541614534877394),(1477,7708107968795030046200775557218336),(1479,8301827554674377588872),(1480,66497856797758229383905413),(1481,1139540462862303355),(1482,208915733127228),(1483,8781650092566125265041),(1484,6494006103054195196039),(1486,130857387729094),(1487,1720444885033402430),(1488,66524614623264),(1489,1135007172124975158),(1490,9445881505702812680354),(1491,1135033560404377661),(1492,93701196901639459355156502),(1493,1130533264211607716),(1494,9445881505701738938530),(1495,138553766936697),(1497,15235268791),(1499,124830113842996195069714457),(1500,1139534415682314385),(1501,7047444454062500708488),(1502,1153061709319880919),(1503,186921540362265),(1504,140202431144134),(1505,18858147860),(1506,306262368525123592),(1507,436886549196644360),(1508,14647012062339038109700),(1509,1270064574820999191),(1510,10330361346456203501573),(1511,9408654724793481052317),(1512,968373436022988947),(1513,118209647976595),(1514,7674638256168252850309),(1515,4686035998008270110752),(1516,572010485097414688),(1517,1396163717401862163),(1518,1396149973036507155),(1519,1585336894333083680),(1521,77078171589914098054824056),(1522,262473513614020486333089488900),(1523,125354795540508),(1524,11807303344999421444116),(1525,14094442994582252675134),(1526,8707903660211597377704),(1527,1117015317564457080),(1528,1396163716931960851),(1529,77379554490087313092378676),(1530,14094708658021262041135),(1531,1144034165945630846),(1532,779215654804922503),(1533,3137817),(1534,138553901154345),(1535,25502392427),(1536,25502392379),(1537,1720444884831576111),(1538,1153035866635477154),(1539,22817841243),(1540,1441205211233746973),(1541,140204713033950),(1542,1139534415682830481),(1543,140204712902846),(1544,1139542110049312935),(1545,1396146124343336982),(1546,14020966716623521423392),(1547,4095636594410358423596),(1548,1261030437799796741),(1549,841883855432596261045524439060),(1550,1697874653382606856),(1551,1153061709319692471),(1552,1135029716073300092),(1553,1148544913673683120),(1555,16980295843),(1556,210015244501051),(1557,9408681751339047633058),(1558,175934544527392),(1559,115465402853049207104331808),(1560,1441221708136013856),(1561,1004420926618452022),(1562,108312969494662),(1563,972877036053012627),(1564,115460939186863923771949111),(1566,1148555359436914878),(1567,140203236311206),(1568,1720513058646777950),(1569,1148548761762906235),(1570,14093884496543492988990),(1573,1153061706299728048),(1574,932341890627543180),(1575,127008023109777),(1576,114860497212376374477168672),(1577,269902968788186869195566759980),(1578,1040432130579112069),(1579,3579091732647842619412),(1580,991299),(1581,1040453574143295654),(1582,1819512527466668073),(1583,1441221702968533024),(1584,127008761110703),(1585,140204712566957),(1586,981902380337037398),(1587,2287666511357552099350),(1588,136354743648297),(1589,436900846404632596),(1590,9408979010355669147810),(1592,63473212927221098099327446318045315116),(1593,22817759300),(1594,2287666498711490576404),(1595,544953148775759880),(1596,1860056472475123774),(1597,9335169515514481582200),(1598,1139540462862303419),(1600,1148555359436914863),(1601,136354877866085),(1602,1153060608197230779),(1603,193520556695584),(1604,126458870571104),(1605,9335092958717722132648),(1606,1148554809681100897),(1607,125356539822121),(1608,4686035998007800332320),(1609,2089209),(1610,572025875844210726),(1611,9445881514501657575622),(1612,1153061707238965410),(1613,122408425186410819356295234),(1614,119688342092277903713206338),(1615,215421516141055859897210675204),(1616,127008023109798),(1617,8523395679932774629508),(1619,1720444885033402462),(1620,52292129844532700326723719),(1621,9445881514500113580177),(1622,186923754921989),(1623,936844940499099788),(1624,819734303528853558),(1625,6493974569610130817159),(1626,186922479886361),(1627,66526963810336),(1629,767592648161374726387134816306),(1630,77077728904088974469177506),(1631,140203236532443),(1632,1585320401456857105),(1633,1585320401456799761),(1634,1396172513025081391),(1635,3456759802610970293228846808983953707041439748),(1636,125902470979637),(1637,67103352950413652873314438),(1638,626465670110148971608518500514),(1639,1720444885033271343),(1640,1139548160517742812),(1641,1153060609606852828),(1642,14611532850166615097376),(1643,125907840303268),(1644,1153047412648550576),(1645,210565000568892),(1646,4686035996356855111709),(1647,6198795139783477764136),(1648,119687567256963715040862274),(1649,9187518989634968633441),(1650,972895729294057607),(1651,208915598770267),(1652,50780529785106249844572200),(1653,118757524643976),(1654,118757524643975),(1655,126455112474664),(1656,8412530547011919970436),(1657,62870636653085369849487496),(1658,125909249466541),(1659,6198813158030546354216),(1660,1121527164602957921),(1661,12282380463),(1662,56631627595863),(1663,129757876101284),(1664,549712177088217126524649848968),(1665,76772988214544303783600168),(1666,720662262310903941),(1667,129757876101316),(1668,127008962543725),(1669,6678478045741919027240),(1670,186923754954777),(1671,1121527164602982497),(1672,10810269458237556883522),(1673,1035925232349929606),(1674,1031423832416821381),(1675,1711543788650209312),(1676,1035947775090065607),(1677,572025880273862718),(1678,9445746397714998100125),(1679,12617964804669589348377),(1680,1031427680908943508),(1681,2454434025279744289544588295872534),(1682,115457101791187840623108118),(1683,1126026915805282482),(1684,1387141674270367764),(1685,306262368525139988),(1686,436886549196644374),(1687,1585320400517308441),(1688,1139536614907412668),(1689,1261061223655587860),(1690,1153061706232332450),(1691,12282282131),(1692,1008921229388414992),(1694,140754602934447),(1695,208915598884909),(1696,136354877866025),(1697,8302034753247350751377),(1698,767606847874518221259964350482),(1699,9335065933273747423377),(1700,8449626707038980866180),(1701,1153061709118496990),(1702,9445881514501254799550),(1703,1153061707440578750),(1705,8120844356),(1706,169328347856925),(1707,140200014921894),(1708,140754602811582),(1709,14020556928097073471548),(1710,436886550001983513),(1711,140204712960220),(1712,118761685926095),(1713,1153051260737683601),(1714,92919001415825),(1715,176476179898393),(1716,11806488217656794357777),(1717,572025875844038685),(1718,1720444884832075831),(1719,9445881507354093748381),(1720,1396185707164614678),(1721,1396185707164639254),(1722,67103352950413652806238343),(1724,1153061709051387967),(1725,14314894102872073764880),(1726,138003609223383),(1727,15385134050509878386741),(1728,1441185969645789209),(1729,572025880273731639),(1730,12282355881),(1731,1031436478075805861),(1732,77380661308244735987212496),(1733,9445804952206936891567),(1734,127008962543780),(1735,1261023840260243476),(1736,1441221703773904944),(1737,1400686560898859058),(1738,140204712960188),(1739,208915598770229),(1740,11437553330685045284889),(1741,122060489294039),(1742,237503035449404),(1743,38387453493361538668937248),(1744,7563957791726800871560),(1745,2576128491667288936085707345477676),(1746,127005875388585),(1747,118760477499525),(1748,56825896815999337094086801),(1749,8302025743848535490655),(1750,1157556511243518116),(1751,1387141674538803225),(1752,1013409432498020488),(1753,125909249401001),(1754,127008962355364),(1756,262474118076930293647676858374),(1757,13691822215),(1758,9408654726442077364369),(1760,125909249327253),(1761,65894242622850078675615876),(1762,127005338443912),(1763,13909993588585571033120),(1764,8707894651362471149736),(1765,11275280487),(1766,10939777145),(1767,4686036005155297280032),(1768,76473265944715673285705885),(1769,208915733127221),(1770,981897982155882520),(1771,1013423726082072711),(1772,7674764365205163180177),(1773,15237433991081979469849),(1774,824255500174696583),(1775,1139537714687090857),(1776,1711437685778194461),(1778,9150593984534951436436),(1779,767548818549701477222871900166),(1780,9150292209824074612856),(1781,1878069767647412269),(1782,122113314174696520581120029),(1783,1031424932129742981),(1784,13691822245),(1785,262463237744553761983627837444),(1786,1441221702901375008),(1787,130857387352230),(1790,17114800353),(1791,15237573608719084118071),(1792,9408978992213727133853),(1793,14093884498193632993367),(1794,23623114769),(1795,130855843766437),(1796,51177306242105847302383458256748167174),(1798,1008926177124515936),(1799,3911115115426409390098),(1800,9335047910074916995096),(1801,122113314174699270299787296),(1802,122060287959187),(1803,96768366002309),(1804,1153060608667254963),(1805,68725315641373),(1806,8744747577974843482260),(1807,720660062952104071),(1808,67103352950438942177542276),(1810,1040455773166313607),(1811,119687567288493311217205314),(1812,1648378493358686257),(1813,100616858050722),(1814,1585320401457242144),(1815,1441176622521909277),(1816,102762605728309663215329286),(1817,130857387704455),(1818,1153061709118447799),(1819,572025878663061559),(1821,175934678728736),(1822,1261037034399776776),(1823,123314344747334449559617602),(1824,13691822229),(1825,129757741858853),(1826,846844681832268992830538719254),(1827,720662262310830213),(1828,14647106643980540108804),(1829,67103426665348848495566983),(1830,67103426624814251550908551),(1831,2150170653798360943369593620054020),(1832,243223518479818758),(1833,421971238930843197004938043762489885597740),(1834,1819524075560099884),(1835,1711437685778645052),(1836,314468810091802611547632033836),(1837,1878069772278227021),(1839,194065949990917),(1840,810736453344534589),(1841,193520556679200),(1842,15301812327),(1843,186937646686237),(1844,23689863197),(1845,1787965339506745350),(1846,8412530535465772695652),(1847,77077507516117049700319389),(1849,7748447760357637963923),(1850,186923755429908),(1851,125909249695949),(1852,1711436586065633325),(1853,186923755389005),(1854,945862663279975253389777682526),(1855,208915598770235),(1856,562997785868541977),(1857,93695846661227923003334678),(1858,520014102812356786808349774545902649942038),(1859,208915598762037),(1860,1387164214124453908),(1862,1139511323186667673),(1863,454916894987272272),(1864,1148522920622260345),(1865,12282405030),(1867,1387137825308483604),(1869,139653412798585),(1870,7933050310181522538548),(1871,126454038732824),(1872,140203236565190),(1873,1040457420152053892),(1874,208924121587765),(1875,9335079443514820132892),(1876,1992356458997481521156),(1877,208915598770227),(1878,1035911485299892257),(1879,9445881505702342885536),(1880,1148544913740849359),(1881,1153061709118496958),(1882,14093884496543895502895),(1883,140203236565158),(1885,9334935305786890158132),(1886,1585320400316309536),(1887,25503432811),(1888,1040455223410811033),(1889,981897982156111924),(1890,1819512527802261548),(1891,27985223762),(1892,981897982156128310),(1893,1135026966690889852),(1894,1035947774888738918),(1895,9445746397716005126289),(1897,7896021699202881994838),(1898,125907236135081),(1899,140754602959031),(1900,981897982156013608),(1901,9445881521098122952866),(1902,98967321632820),(1903,140200551743650),(1904,32038674262801896899411984),(1905,1531349227832754200),(1906,14020912673427993042980),(1907,123156577427552),(1909,756690507694317608),(1910,1008905282778824725),(1911,1144014372185038888),(1912,702640708921819161),(1914,1540278906819895303),(1915,1135033558257049641),(1916,88520954478620),(1917,88520953921552),(1919,756693258352263196),(1920,1040457421158785193),(1921,102266461036706),(1922,1697925787183579189),(1923,14315123785353289572356),(1924,1031427681043259561),(1925,105015642783906),(1927,7010550964266418249873),(1928,169328482099229),(1929,999920074092650643),(1930,6678405983748827086872),(1931,8302039254097393516596),(1932,2576175536713622981926657091674158),(1933,127005875413161),(1934,96723437479030160015982640),(1935,140203236565127),(1936,1842008533156143110),(1937,3911115110478472429574),(1938,841831266569061645923993665542),(1939,100616858026146),(1940,841883855432492677154583289876),(1941,9445746397716005118112),(1942,9335065933273747808416),(1943,67102135280663800927486109),(1944,14094753694022032130095),(1945,544988885386919961),(1947,762659319474222659128772468740),(1948,1860056473280561207),(1949,1116978479696379925),(1950,1144000077460652053),(1951,9224173766658688598148),(1952,96218610188421),(1953,7674638256168252833927),(1954,14093884498192558972975),(1955,1116971880478351369),(1956,127008761045158),(1957,9150598491985956544632),(1958,139102583701558),(1961,68916667739741308687400985),(1962,3210102794233422487572),(1963,1117016417612955768),(1964,1139534415548506272),(1965,436900846740176916),(1967,1148554259388268664),(1968,572010484828921878),(1969,136904298406024),(1970,1139548160047980764),(1971,1139510222534189209),(1972,9408843898519966613556),(1975,6678505071188846551193),(1976,1950091627557322772),(1977,138553901154425),(1978,139103590449315),(1979,815247201408360596),(1980,572010484828921881),(1981,1013431426018943123),(1982,14093884496541143916583),(1983,20106723535091665441359745146522116118),(1984,1040432130780610722),(1985,1878126947084050485),(1986,22817177619),(1987,815249950523097250),(1988,140202162667718),(1989,8523413677835724071074),(1990,9335183031808640229538),(1991,633901772974213054942042914868),(1992,5608467797629438238773),(1993,1040449173949063330),(1994,1261021641035644935),(1995,69521425806461006580547718),(1996,71946493676245762537683182017566621702),(1998,15384854802590949605381),(1999,1035908187637710949),(2000,7342628397935618048132),(2001,7895967656007152246870),(2002,47832312987677),(2003,45083668160541),(2004,10331320681354809557014),(2006,1035927981732978822),(2007,8486322021958314688646),(2008,139653278580839),(2009,25704308818),(2010,127008961830981),(2011,1589839391965487140),(2012,4686035998007800332343),(2013,1157556511377760452),(2014,1013429776953016372),(2015,136901412503606),(2016,53171269930239331421684263434072408068),(2017,11812544675),(2018,9335169517714511872120),(2019,127008962699471),(2020,125909249663172),(2021,8117414155484080013452),(2022,1026919682362253364),(2023,9445881505702342918306),(2024,4611965270744698748960),(2025,960734561463161961629331169284),(2027,1153060606586519697),(2028,1076487319165960318),(2029,9445872497402972487837),(2030,66527768715296),(2031,12282405012),(2032,1153051260939264175),(2033,433311053604868139712348897324),(2034,1008892084880678937),(2035,127001042673703),(2036,15436906537),(2037,563016477566214180),(2038,69823915673428575969886334),(2039,9335183031809378451618),(2040,139104932896956),(2041,8191178622027722653838),(2042,136900472733736),(2044,9445872513899338244253),(2045,9408843893572164190248),(2046,72241841135667322746634373),(2047,2150158270771006118239079124811820),(2048,125359358738473),(2049,100616992293026),(2050,1585320401457111101),(2051,74959046177398833338679416),(2052,1441220603456757777),(2053,123709756735703),(2054,126454038077464),(2055,136904231288919),(2056,1062975419832369284),(2057,153933305774097),(2058,71939794170728999500038312),(2060,445709195115306919975552450692),(2061,138553902006396),(2062,11806353090425982885913),(2063,114861382656092463096954956),(2064,14021164875011286925388),(2065,435582533303409925842092692377595275452448),(2066,207266331000892),(2067,22817841203),(2068,923334141617086609),(2069,136901278269492),(2070,1441185968907722784),(2072,2150175607069896720337866682720260),(2073,8043721781721263382580),(2074,945858736420978835),(2075,127008962617540),(2076,77078282337941328869294242),(2077,1787965337627672585),(2078,918842637691461796),(2079,126454307168284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac569c2dd07e9 0x35b43e787c90d9a 0x67c441888f1102 0x40ac3128a511112) (w 0x289450e8ab0962b 0x153467c85c3162a 0x1fdc35a84ef09ea 0x3952592ca511112)) (q (w 0x1f240de893d1a7e 0x1f620dec78d0c4a 0x9641a182fd065a 0x197c62e8e550b42) (w 0x20dc64d81bd04a2 0x40ac3128883111e 0x219c528888909d6 0x45c51d892c84a3))) (q (q (w 0xea47318ec30ee6 0x2944444840908a6 0x6f46b68880822f 0x1cc08b8c9b04a2) (w 0x67c441888f10ce 0x1fdc35a902b0c4a 0x29444448d0f0b86 0x45e592888b1f8e)) (q (w 0x261c5ee8e63057d 0x1f3c3e687230d9a 0x223c440836d1ada 0x40ac312819f1106) (w 0x946528888909de 0x9445128a1d022d 0x29444448d0f0b86 0x2c9444587f70d6a)))) (q (q (q (w 0x45e55684e1112e 0x138655888371f25 0x376c151876f1619 0xb7c2758365065e) (w 0x225c33f8c8d0b9a 0x221c27088810f6e 0x22243fb819f2056 0x1474646432f94a2)) (q (w 0x29c2270ca511112 0x18945288889033e 0x300c1c845a1a056 0x1cd41d588e912b6) (w 0x223c3bc87710ede 0x1ad681586251106 0x1ede1b68bb31101 0x3b0c2b785b70be5))) (q (q (w 0x2f1406c8171029e 0x95c04680c500c2 0xa0c6278e61056a 0x113422c89ad0fb2) (w 0x1ad458086f31cc6 0xd0c27584f509de 0x168419888bd066e 0x223c41b87b71442)) (q (w 0x2944444819f1106 0x138444b860d0c1e 0x181c81585491116 0x1b2c3998a648adf) (w 0x220458a82dd0512 0x2944444819f1106 0x1edc67184a28f6f 0x1ad473183f5135a))))) (q (q (q (q (w 0xd0c27584f509de 0xd9451085a1066e 0x67c441888f0ade 0x18343078a511112) (w 0x152444584e1112e 0x15241978ac12056 0x45e24887f7022e 0x2f12197c3ab10b1)) (q (w 0x8c61e38f210462 0x403a1adc11706b5 0x40f2270ca510922 0x78476a82b90bba) (w 0x2cf22b7cd851c56 0x2f643f580b31cc6 0x290453040b386da 0x44481d84530752))) (q (q (w 0xcdc59e86ff140a 0x9442e380b3021a 0x2ccc5ec8a710686 0x18942b7888106da) (w 0x220c4478837112e 0x222424887f7033e 0xd6c08b888d14a2 0x2b7406740b3a056)) (q (w 0xa0400884151a32 0x183401e85f90946 0x36cc0f08ed50572 0x147469e8bad0b62) (w 0xd6c08b863d106e 0x40ac27088870cfe 0x2ea469f8024819f 0x1c8c49e8af71826)))) (q (q (q (w 0x1de43b887730e6a 0x33c0594025833e 0x2ce08b888d1dba 0x1f0431f8d3f18a5) (w 0x51471884ef13c6 0xf1c0cf845307b6 0x2812067c6250782 0xd845208e551d6a)) (q (w 0xcdc1a1897d12b6 0x1bcc52c87710ede 0x33c128c625033e 0x16aa067c3c1078e) (w 0x1cd43e08ce71a2e 0x1d544f1878f07ea 0x114c1ed8e310462 0x8c61e083c7033e))) (q (q (w 0x1e3c1fa85ab19cd 0x3da423684a287b7 0x3c841ed84090872 0x25f449e83611a2e) (w 0x1bcc3bc87710e6a 0xf1c1de819f0462 0x153406788970782 0x220c8158a511112)) (q (w 0x138444380b3111e 0x1fdc08b888d06b6 0x13ac64640b38922 0x8c67ee8e56822f) (w 0x185c0cf8a790f61 0x2cc48d889286b7 0xf1e0468b3a8783 0x224c10f82f90c01)))))) (q (q (q (q (q (w 0x2cc4498fcd0166 0x257c4684491843e 0x12444338da50d52 0x12460598893106e) (w 0x2cc4498eb711a1 0x15be01e828089c3 0x33022d0c1010281 0x252444946018342)) (q (w 0x124624886a98166 0xd1435acb8b0a5d 0x149c206863e8f6f 0x1ac40cc8c9e8fd7) (w 0x219e1b5869a90b3 0x17c2445c4f31b05 0x381434687d9057a 0x261c444865b0782))) (q (q (w 0x18e42d2863d0f62 0x170c3d5893d0166 0x346c05988930c2e 0x3aea446c0b31126) (w 0x2a5424083a70b0a 0x22f644a80b31126 0x55c2c284091465 0x2cc4498883111e)) (q (w 0x17ec17f865f051a 0x1ecc39188bd0c06 0x261c2f687ab12fa 0x1ea44ad89fb0f62) (w 0x124444088890c2e 0x223444a80b31126 0x2236248888106da 0x2d245ec4612065)))) (q (q (q (w 0x20c06280c3011e 0x2d645e81a5057a 0x3b5428f873d1f15 0xe9c05c85490b9a) (w 0x11bc24088d11292 0x20dc30b87ab12fa 0x122c44688970782 0x1eda45ec0b31126)) (q (w 0x27cc12b48e98332 0x147415e8ab5089a 0x261c3ec88170a4e 0x1ec40c781a10332) (w 0x17341048617196e 0x20dc468894909c2 0xf0405988931112 0x22f4443888d112e))) (q (q (w 0x169465e894889c3 0x1134216866719ce 0x223c41b8c510de6 0x223444b83c11106) (w 0x67c27084eb117a 0x1eac49e897d0fee 0x222430b87b1130e 0x1392468c0b31126)) (q (w 0x185c44688971b8e 0x139605988931112 0x22240cf88d1112a 0x3a7425148d18fee) (w 0x13842758443013a 0x199a04ec8bd110e 0x23c04e8ec3096a 0xaf43a88b2b018a))))) (q (q (q (q (w 0x11643ec80830362 0x3144297844d085a 0x24f44c384e5112a 0x185c3d587b112fa) (w 0x2224441888f102e 0x2344270888d0782 0x2760598893117a 0x3cc297842d0f6d)) (q (w 0xd1439a893d130e 0x22543d987ab0f62 0x138444184e50c2e 0x222404e80b31126) (w 0x3b7c0088cf2813b 0x2d423c89df15ba 0x1f6440b8083057a 0x2740c781a10332))) (q (q (w 0x225c45e888711a2 0x20dc44483c1111a 0x14242538bf28023 0x2cc4498005110e) (w 0x440d680110d06 0x13860d68010813b 0x2cc449809d0539 0x1a242538f8e853b)) (q (w 0x4e2272c011170e 0x52c0b487a70102 0x3b0c1e780b51996 0x4426c8f1709a6) (w 0x2d62728895053a 0x3ef423c8beb099d 0x1ea44ad850b0a76 0x22041b680110c2e)))) (q (q (q (w 0x225c05988930922 0x225414e80b5013a 0x14443409d89ca 0x224c008809d016b) (w 0x2d204ec4e10166 0x440598893094e 0x2d404e83c0816b 0x305c14188be813b)) (q (w 0x5a664589a8816b 0x87214ec92b0cbd 0x66c3ec44cf80aa 0x220415182bd14ca) (w 0xf0404e87f70922 0x138441a815689c3 0x4430b87b30e6a 0x3c920abc0b31126))) (q (q (w 0x48c3018111096e 0xa345328a1f060a 0xdb45ee8c171ca6 0x9844928c01086a) (w 0x1c8c4be893d12b6 0x1ecc3d587a90e6a 0x225431286171a36 0x2204447836d02ae)) (q (w 0x1fdc05988930922 0x2763548563013a 0x1aa404e8637112d 0x4600888370782) (w 0x2762e18b7d0c71 0x2302059c1111f29 0x158446a41578886 0x124634489fc8783))))))) (q (q (q (q (q (q (w 0x117433a82930be9 0x135c632850d0ba6 0x3d942d68b6909a2 0x3caa25bc62f108e) (w 0xe2417144e18a1a 0xe2607a82c3067a 0x139626884d718c9 0x18de281850d18c9)) (q (w 0x280233ac54919e9 0x10d462946a98d12 0x423a8c9250cbe 0x88452d47a794da) (w 0x16cc21342218d56 0x36f457f442788ce 0x1fde28c8be28fb3 0x9b240bc10f11bd))) (q (q (w 0x17343ae426d8bc6 0x22065e48c9c906f 0x3d6a441cb3d182d 0x13c6f9488789e6) (w 0x29c41a38339051e 0x373c4b680e301ee 0x221c54386251922 0x366a027c46f09e6)) (q (w 0xd24509428f8a26 0x102c0888e4e9113 0x4bc23984710052 0x2efc29581290a5e) (w 0x1b340ca80e90906 0x261c3d5897d0f66 0x306a446c6170f62 0x111c0c1488f990e)))) (q (q (q (w 0x14247e74447830e 0x170621085c09127 0x185c074806d1839 0x1b6437881f0fba) (w 0x2aca44ac00511c1 0x1440f4897874e 0x230602a8310917b 0x54a468c00511ad)) (q (w 0x99c174415385aa 0x2032133c3471cae 0x494469491b83b6 0x24b6701889c9257) (w 0x24a42ad827d0979 0x177c67c889e897b 0x334a4a4c5490d16 0x27f66ef8f8d10be))) (q (q (w 0x24b2500ca51113d 0x1fe45738b4d0f92 0x7940088a6d067e 0x177c2ac855b074e) (w 0x2bc44558aad115a 0x15245008cf90b86 0x29b43fc492d8c36 0x1f2449e8aae9427)) (q (w 0x152467c85c31c06 0x22b43128a010022 0x27e657888ab13f2 0x27e444e84a91425) (w 0x2bc4455861f0022 0x284e0a6817893f3 0x2f1440c80d9069a 0x3b2481b83a71aba))))) (q (q (q (q (w 0x33d412b82cf1576 0x1cc0cf85cf0ba2 0x187c41d84a90ff2 0x21a42a48a0119f2) (w 0x1562496c9f9125a 0x3efc4a48e031f66 0x15245008cf90b86 0x186c2378af11156)) (q (w 0x315a496c92d113a 0x37d481189ad089e 0xccc6d74949833e 0x3a5c7318bdf1292) (w 0x1b344e787330ef2 0x3bc09786c70d96 0x27e6039819f1293 0x2ab448b890b1196))) (q (q (w 0x21f406880110a92 0x187c25488169403 0x257e4af8da4943b 0x2e0450e880d1402) (w 0x257a500c54918c2 0x318430d85e71f86 0x10fc00f495f8a92 0x1e9e06887a6887f)) (q (w 0x106c7018fcb105d 0x10c57383b90f92 0x156c5f68277074e 0x170c30d85df0ab2) (w 0x15e42a48aad19f2 0x4419f8a3d01b2 0x336c7014a1d81a2 0x33e42e18a1d101e)))) (q (q (q (w 0x4419f8549155a 0x2bb43754a1d81a2 0x15242ad8bed04ee 0xbf428a8dd484ef) (w 0x69c13b85b10b5e 0x1ffc512832d0fa2 0x9b42e787f50fde 0x28f406c85790fe6)) (q (w 0x34450e8011067e 0x152467c895f0f4e 0x3bec23b426d9402 0x207c437832d0fba) (w 0x15e450e826d0952 0x148c4af87a70fe6 0xcfc2a48aad19f2 0x187c06880111402))) (q (q (w 0x9de7db852a84db 0x9b64968af104d9 0x16bc1698abb0029 0x11de6e4825703e2) (w 0x23b23d3c3b50029 0x25dc3dd495f94a2 0x16c40e190028f77 0x15246308d071b1a)) (q (w 0x120423788d292ef 0x1efc400898d0952 0x23bc19f8b9514da 0x444bb83a714a2) (w 0x257c2a48aad01a2 0x9b4496861f15e2 0x1c12496cc8f04db 0x117c29d49778686)))))) (q (q (q (q (q (w 0x3a41f1445f8a16 0x280657082f087c7 0x29da50ec1470021 0x28044de4a6185b6) (w 0x9b48004a0181b2 0x266462a8b6694f3 0x252c36390130fbe 0xb6c42588011dda)) (q (w 0xcfc1068d37169a 0x212c7c98af112be 0x29e4438826d11c6 0x3c6c7734a79913e) (w 0x29e4008826d11c6 0x134c00a4a79913e 0xcfc51e4a8789b2 0x29e65288a78955f))) (q (q (w 0x2ac623784f31d1d 0x227455883e114f9 0x29e43fc8fbf169a 0x3242559c26d1142) (w 0x14aa560c33f033e 0x2b763e0898709e6 0xaf40d38b2b0f29 0x291c3ed8bd3008e)) (q (w 0x38142f68a19089a 0x12243798a95195a 0x2b7444e83ad065e 0x1efc3e0898d130e) (w 0x440cf8121114a 0x276a523cfbf14da 0x179c06c8a071962 0xf4c307857b05e2)))) (q (q (q (w 0x26cc3ca820f1c4a 0x190c1988ba31246 0x18940cf863d075a 0x3efc53680110c36) (w 0x24b44348ab3148e 0x12bc53c826d1142 0x2acc09085230c3e 0x291440c492d94f2)) (q (w 0x2ace57888aa948f 0x409c453492d925a 0x2634701886f11aa 0x1ee43df86ab12b6) (w 0x229e19f8b950f86 0x1fd238cc26d0e31 0x29a453c4add8b1e 0x179c70b83a095db))) (q (q (w 0x29e467c87b5144a 0x1ed64968d370c36 0x380c66789dd0c85 0x278c4ad87c1124a) (w 0x224454a85a90e9a 0x13cc558846f089e 0x170c45348918c4a 0xb3467c84410022)) (q (w 0x29e4496826d0c1e 0x24b41068b56914f 0x229c496830f169a 0x9b45a688d5169a) (w 0x27765368a1c914f 0x2052558cabf1441 0xcc41a282f11a16 0x67c1668b791562))))) (q (q (q (q (w 0x24b42c787f514ee 0x3c6c4964abf94f2 0x369430787b4961b 0x4453687f30f6b) (w 0x2c36496820d161a 0x2afc43989dd1005 0x29e44538aed161a 0x1a1438c48a784da)) (q (w 0x8343da47198c36 0x218446f871910fa 0x186c342892d114e 0x1c6424584408e33) (w 0x9b447c8b55125a 0x2b04220c61b0d0a 0x10ca3daca790e32 0xf143dc80f71d52))) (q (q (w 0x6ec53e8643147a 0x1c6427985630f6a 0x110419f8a790c4a 0x208c7368fde8867) (w 0x158c5bc8891148a 0x29e438c84f304da 0x24b416684410c4a 0x2492219c4330022)) (q (w 0x3e4c57444419336 0x23ec4e5892d169a 0x186c33f843304da 0x10cc1368b428e33) (w 0x42136c61b0cfe 0x83453687b59d26 0x1c64407826d10fe 0x186c33f8433048e)))) (q (q (q (w 0x29b4087426d925a 0x3f46b24433824a 0x281c12081e30efe 0x38143f682bd0106) (w 0x23ec54a897d0ee2 0x219429184af02ba 0x1d3c470846f024a 0x3a0440747198c36)) (q (w 0x1d3e092810f0956 0xcfc5738f831135 0x38146b287ec9123 0x28f406c88910ee2) (w 0x12bc092810f067e 0x1c64008874f11de 0x1c6630f88e104da 0x156c26581791b0d))) (q (q (w 0x177c12b8ae10ab2 0x1d3e2a48cf50ba2 0x226c81b8fd90eb9 0x229e2408891874e) (w 0x1a2c3f684690a0a 0x1d644be84af0f26 0x124c3af86cd1f52 0x9b4470811508de)) (q (w 0x289a249c61f0242 0x24b623786c712fa 0x23844eec46f114d 0xe141c78304944f) (w 0x1f0460080f31a7e 0x289c3aa89e30e46 0x1db427e84b50c4e 0x4b44f880dd1e42)))))))) (q (q (q (q (q (q (q (w 0xbe41f6892d00d2 0x454092810f121e 0x1c6443f807304da 0x148c47083c5077e) (w 0x187c0908493095e 0x289c25a8e0e871f 0x25f44f880dd0902 0x249c3af87590d9a)) (q (w 0x243c08a8493071e 0x1c6443f88e108de 0x26cc3bf438f84da 0x1f0432183311a0a) (w 0x1fb411389dd13c6 0x20bc0c781a10206 0x189c2768a4508d6 0x243c17c83ed096a))) (q (q (w 0x49408788ef04da 0xa6c30686a2877f 0x3414113877f0296 0x293c41783bd0206) (w 0x24d438c82f9012e 0x38143f681ab0e9a 0x23bc136897d0ee2 0x203c470861f0956)) (q (w 0x1d3c3ae4493871e 0x89c3bf82d119e2 0x6ac43281031a0a 0x13c4474882f0c36) (w 0x1f0470287ed0926 0x25f44f187350ee2 0x1c6417c83ed0eaa 0x49408788ef04da)))) (q (q (q (w 0xe3c40784ab077e 0x15621c7c8e10c3e 0x15243ae861b0bbe 0x2a5424088fb074e) (w 0xe3e470846f071e 0x238440780ef14a5 0x1c6443f838f0022 0xb0c4c243bf84da)) (q (w 0x80e10181708927 0x120c3aa86ab1309 0x2384092810f08de 0x9b41c780110586) (w 0x13f61dc8d488957 0x1e74527862719c1 0x11bc17c83ed126a 0x229a3a7c125021e))) (q (q (w 0xfec713874f0e9a 0x1c2b181c10812 0xb0c4a08e6b0b1e 0x4417c83ed0956) (w 0x11bc38c887f071e 0x12ae136890f11c2 0x12ac0dc800f09f9 0x163c47d85490eba)) (q (w 0xe3c17c871910fe 0xf5c477438f84da 0x36b21c7c3bf071e 0x186419f82e10396) (w 0xb0c1c7880f0952 0x23ec3ae854904da 0x63c0b843bf8b1e 0x11e412b832b178a))))) (q (q (q (q (w 0x10742e88fd90b62 0x156c6e083a7007a 0xcc40e5882f1b1a 0x1cc49986a709fe) (w 0xe3c43283bf01de 0x1d742a4826d0586 0x2b921dfc58f11f6 0x177c683833f074e)) (q (w 0x1d7440784a90c32 0x163c47d8a6d071e 0x1aac3e1871513c6 0x2bc448b43bf877e) (w 0x226a1dfc3bf083b 0x203a255c3a71a0e 0x313c5fb44fd969a 0x2f1403787ed14c6))) (q (q (w 0x1c661048f4889ff 0xcf441789d309fd 0x1c5227fc0ef0662 0x226c27f89331542) (w 0x245c12389fd11f6 0x21940778a6d033e 0x9b41df887f071e 0x23ba1dfc38f09fa)) (q (w 0xefe1c783bf0c42 0xe3a27ec621071d 0x36450944ff969a 0x3fb44489037178a) (w 0x2b8412b82cf1576 0x67c67a8fc70ba2 0x1d742a4807310ca 0x122c27f880f028e)))) (q (q (q (w 0x23bc1df8011071e 0x1845e2474f89fa 0xbc42f380d9047e 0x38941e9860f0af6) (w 0x248c4d9877f041e 0x1dfc17681548edb 0x3d0415983d30472 0x2b841a6823302da)) (q (w 0xe3c432876d06a6 0x2bc427f880f033e 0x21fc1df80110c36 0x55627e88ef0e9e) (w 0x5541d38f011135 0xefc008874f10fe 0x3c0401c8a7482ab 0x8ce2a4861b1d46))) (q (q (w 0x12ac30d85df0eb9 0x8cc43f8073178e 0x55441783bf0022 0x13fc40784fd11de) (w 0xe3e07987b685db 0x14bc123844f068a 0x1cd43b887c10c36 0x34343aa897d13c6)) (q (w 0x20bc0ca82ed11f6 0x23bc27f880f02aa 0x9b417c83ed09fa 0x168403b83a282ab) (w 0xd9416f42ed8272 0x43e092810e877f 0x1b2c49e87331829 0x3922255c3430d8e)))))) (q (q (q (q (q (w 0x3f446338a81005a 0xcfc16182f907da 0x343c0f28dac89fb 0x147465144ff8a92) (w 0x7dc4ad8c388e9f 0x18945ca8a1b0f72 0x1ede0fb8c948edb 0x3b1408c802d0d39)) (q (w 0x2fc417082e303aa 0x1c8c3558a6b0606 0xb616182f907da 0x186a0eacc9302a9) (w 0x3cc40eb43039456 0x35fc302872f0f92 0x11bc16182f907da 0x75e1b68625067e))) (q (q (w 0x15442a787bb14b5 0x75e19f862503ae 0x75c47185490ed9 0x87c2b182c3067e) (w 0x324c0aa826d11ce 0x208414184c683af 0x32440483451e32 0x440ae88e30f32)) (q (w 0x324c0aa862503ae 0x239c40088d308de 0x9b417c83ed14a2 0x5520ebc63d0fe6) (w 0xf5c46944c78eda 0x75c4af8125038a 0x153e7358e2683af 0x75c1368e3703a9)))) (q (q (q (w 0x68459981d48aa3 0x552302c33f04da 0x9b46498ab70f6e 0x181600886050fba) (w 0x2adc1078ed31ac9 0x13d47f189388f33 0xcc41a1833701b2 0xcbc4ed8bd914e2)) (q (w 0x1f740d0845914b2 0x18941b683ad0f32 0x324c0ae815511aa 0x18f42a888d90c0a) (w 0x1fcc13682f907da 0x1346f3415d83ae 0x35cc34a82e50aa3 0xb0c1b687230d56))) (q (q (w 0x1e6657888168c0b 0x9544ab415d82ba 0x1f2419f897d1ec2 0xbe41f681e91f72) (w 0x29a40eb41e988de 0xcc4263415d82ba 0x72c17b8b751926 0x15fa0ebc26d0aae)) (q (w 0x16a464981550bda 0x17fc06c81d70b4e 0x261c2408a930c06 0x1f04391898d0f06) (w 0xbe41f687c30f7e 0xeb4403848b04da 0x129440082331006 0x75e0ae8b4d0c3e))))) (q (q (q (q (w 0x1f4462d81a112cd 0x1e841e98999041e 0xcc43f78bd31246 0x18941b68b950fe2) (w 0x200413681d703aa 0x5745a6861f094a 0x7560ae8b4d0606 0x35ca0ebc62102b9)) (q (w 0x2e543e187230aa2 0x95619f836d192a 0xb0c180855105fd 0x1f0c2a8c723098f) (w 0x754008833f147a 0x155e136815d0916 0x12041d38d071dc5 0x16942fd85510eaa))) (q (q (w 0x28f42ab8d970c86 0x122c0ea8011067e 0x5541df826d02ba 0x28f40eb880104aa) (w 0x440ae848b067e 0x316a0eac26d03aa 0xc0a0ebc69503ee 0x5760ae8b4d03aa)) (q (w 0x24f45738fb50c8d 0x20021dfc72f03ab 0x57456e455794a2 0x9b41b681548b53) (w 0x17662ec8d4c8bff 0x29ea3c1cd790bfd 0x1e0a3dbce4b1c9a 0x40022ffc5ff0cfe)))) (q (q (q (w 0x57432d8871106e 0x13e460b865e8f07 0x75406482c90f92 0xe2c15482a50eda) (w 0x158c4718549077e 0x18940ae88710bfe 0x234c136878302aa 0x21c42c785570952)) (q (w 0x8846ce40c982ba 0x326064861e83ab 0x2d62b185c30169 0xf6c50f81f90e09) (w 0x163c391893d1cb6 0x2d46b687cf0f92 0xbc451c82c10c1e 0x20845a6810311a6))) (q (q (w 0xd141a183370022 0x18940648331067e 0x239c2ab82f907da 0x554136815d10e2) (w 0x12a449540b58f06 0x155c05a895f145a 0x32619f81d4816b 0x2d62ab83d70169)) (q (w 0x7560aa867f03f5 0x7a208bc11702a9 0x9b41b680b50fe2 0x152455681550c4a) (w 0x7e63ff85a91006 0x3120fdc1ab0a6d 0x38dc0ea42218bce 0x7563f980b504da))))))) (q (q (q (q (q (q (w 0x208a1dfc36d0191 0xcfc1a2801116c6 0xee46c645378662 0x186c1dc8fba8aaf) (w 0x19922ffc0b51a1e 0xbc22edc5db1f0e 0xca419281870262 0x95c16784cb1a4e)) (q (w 0x11fc2ed85210ba2 0x5740f8861f0c36 0x343c2a487f30a46 0x1eda290c3fb016a) (w 0x349c31d866d0cd6 0x93c0f582d908fe 0x343c13682f90a42 0x93e1fd8017016a))) (q (q (w 0x93c16cc35f1b19 0x9b417c81b90bfe 0x15240fc863d02ba 0x3ff4127c0b51a1e) (w 0x9b417c85491a1e 0x5521afc0b502ba 0x21cc3f086d5155a 0x9b40ae81d506be)) (q (w 0xbc400843fb816a 0xcb4198833f08ff 0x11643ab88230202 0x7e41fd860f055a) (w 0x7541af88730fc2 0x9ca1fdc0b502ba 0x14dc0fa85cd0cfe 0x1b540aa83fb065a)))) (q (q (q (w 0x7541af88730fc2 0x7e405a815d04da 0x13ac3ab846a83ab 0x23cc17c83ed191a) (w 0x1b540aa81a1055a 0x2d4136815d10e6 0x145c64641f5889a 0xd7c71b815486bf)) (q (w 0x1f84230846714fe 0x75405a826d03ea 0x156c021824e83eb 0x343c2a485e11a0e) (w 0x7560ea81f5016a 0x341c2ad85210771 0x5c30d86750bbe 0x343c0ae81b9001e))) (q (q (w 0x9b417c8549016a 0x5e0ea88d503f2 0x9b455683bf02a9 0x23542a480170022) (w 0x5e0ae81d510de 0xdb40dcc2df02a9 0x75605a826d06ca 0x21bc00b854d167d)) (q (w 0x13cc538401782ba 0x2d464981550c4a 0x5520fac1d5002e 0x5c1368c9303d2) (w 0x5e05a81f50332 0x16a20fac33115cd 0x5a0fcc017169a 0x31cc393424f969a))))) (q (q (q (q (w 0x40dc1d381bd0bda 0x37544be89870812 0xb3c55d87c90f9a 0x170c2e882570cbe) (w 0x343c7e3801119ea 0x1fd440180c90a92 0xfb4312824f100e 0x9b40ae87f305f2)) (q (w 0x7e40ea8017016a 0x28d42548802816b 0x7e405a8155106e 0x44c47c4017802e) (w 0x32600b8302816b 0x32200bc0170f31 0x341a00bc017169a 0x19e414f40c99be2))) (q (q (w 0x7560cc89da82bb 0x7e604f83810311 0x7e45e78ae11b51 0x2f3a127c0ff0296) (w 0xc0e0fc8171011a 0xd7e5438f7b0741 0x1b1439180690255 0x21e43af872d0f72)) (q (w 0x11bc1b681151a3e 0x4ae00a8dc280d3 0x15ea1c0ceeb10f9 0xd1440f43fb87a6) (w 0x14de7a988d28a43 0x15ee471814710e5 0x36322d4c3a91b45 0x367a2edc1ef0f4e)))) (q (q (q (w 0xb7415f83f5089e 0xafe5ec82f907da 0x198c57b82a92045 0x1b2c4ad873306e2) (w 0xdb417c83ed0d8a 0x43415f45e1833e 0x67c1b685e11662 0x17fe21a83088bc3)) (q (w 0x12ba31dc0e914a5 0x187c00b812114a2 0xb662a482d88ccb 0x38341a2814f1041) (w 0x1bc42d285af151a 0xa640c5818d031e 0x1264312836d052e 0x1d742bb88bf142e))) (q (q (w 0x48413682f9173a 0x129400882330a92 0x2b7a0c6c0170c3e 0x5340bc817701b2) (w 0xe9c1f1882115c2 0x107c81b841b0d9a 0x2aec6b68e0d0f9e 0x55412b8625059e)) (q (w 0x2ab433a8fc70ba2 0x9b44af818d0b86 0x21c4039884b0a92 0x187c25280110466) (w 0x6363328af1002e 0x8ce30f84a506f1 0x2f7458b8c191be5 0x1c8c3668c311bea)))))) (q (q (q (q (q (w 0xdb417c83ed0e6a 0x1cbc1d5830886f3 0x300460b828914ca 0x39e40698d6d086a) (w 0x1d543e187cf180e 0xc2631282f907da 0x1f7c17880d92025 0x1e947128a070c1e)) (q (w 0xd1441089b31246 0xe441c682a30662 0x158c18487350d9a 0xbc61b688e70916) (w 0x281c3d281e31495 0x20843ef8bd3057a 0x55417881930336 0x5c13682331926))) (q (q (w 0x187c25288e30022 0x6360c68af112be 0x187c00b8121095d 0x636528818d0467) (w 0x5c178c1211509 0xc260c685230c3e 0x2c0c0978bfb0cb9 0x13ac0c780d9034e)) (q (w 0x128c311884502f2 0x2b842e186130656 0x2aec7e3801b0bd6 0x4433a8257059e) (w 0x12bc1e98d0f0ba2 0x148c30f80170242 0x2c0220fc549031a 0xb3c570841f0c12)))) (q (q (q (w 0x1744008867504ae 0x39ca20fc18d1a1e 0xa6c24b83a10656 0xb3c55d85db083e) (w 0x152413682f904ae 0x12bc7e380110cea 0x148c30f80170242 0xa6e0c68d0f0ba2)) (q (w 0x4c0e181c90aad 0x300c53241c38536 0x1b14365895b0e66 0x13d44d683f505ba) (w 0x28845388343066e 0x189414dc32f17b2 0x21dc43e819f06da 0xfb40e1814710e6))) (q (q (w 0xbe400b818d0022 0x6e4578830904da 0x2f4c1d241b9831a 0x37147a08057095e) (w 0x484104816d0e32 0x5c00885230c3e 0xfea0b6c18d0372 0x70e67c83a5041e)) (q (w 0x316c36284eb18f1 0xf4c11f8061025e 0x40ec64e4309841e 0x34ac6e78bc5021a) (w 0x1df43b583ad065e 0x170c2f383090ef6 0x41c07f84af0386 0xfb40b68f7701b2))))) (q (q (q (q (w 0x148c30f812105f2 0x67c0088af10c36 0x554136836d002e 0x5b60c681b905be) (w 0x4430d84ff0319 0x5b60dc816d05bf 0x41c07f81c3095d 0x187c00880170242)) (q (w 0x70a0dcc18d0a46 0x2dd40f184af17a6 0x5c0908cf90372 0x440c685230c3e) (w 0x12bc1848f3e8373 0xca406c810701fe 0x2bf47bb8fc3059e 0x6e42e185d10bce))) (q (q (w 0x48417c867f02aa 0x5b41b285230c3e 0x67c13680110c36 0x14da0dcc017031a) (w 0x187c00882f10a3a 0x20dc00b81b90a46 0x70e0c68c8d0cb6 0xbc600b819f0319)) (q (w 0x12ba0bcc1791f91 0x6c095430988f2 0x4ba195c43f0257 0x211406c81a71606) (w 0xc241958fc902f2 0x187c09085491a4e 0xbc400b818d0a46 0xc8400882cf0372)))) (q (q (q (w 0x5e60b683270652 0x15ec43b832f057d 0x1b345ee8179028e 0x2bf46b687cf0e46) (w 0x148c00885c30b9e 0x9b417c801706ca 0x6340b681b905e2 0x5e60e181550c4a)) (q (w 0x51c2bd88770535 0xfb431281791a1e 0x5c1b285230022 0x6e4178826d05f2) (w 0x6340e1815502da 0x10241958d2682f3 0x178416783291576 0x152468785c315fa))) (q (q (w 0x242c46f81471f8e 0x6e40b6801110fa 0x55413682f9002e 0x2bc40bc818d0386) (w 0x187c00b8121150a 0x8ca0b6c18d0a46 0x17820bcc18d0a46 0x14bc1a28453104e)) (q (w 0x1f3439a8987071a 0x67c3128d6d0f9e 0xea42f041b986da 0x6e4416890b178e) (w 0x20dc0aa41b980e6 0x5c0b6826d0372 0x2bc40c68d0f0b86 0x5c0bc848b028e))))))))) (q (q (q (q (q (q (q (q (w 0x1ae20a3c18d0022 0x21f41c081550c4a 0x343c5788aad0b86 0x205400b826d0a92) (w 0x14ac5ef81168373 0x1ac5e487710e86 0x34b44be8453089e 0xeb468687fb178e)) (q (w 0xbe41f681b90af6 0x67c291801104da 0x205443b848b002e 0x5e40a3818d02da) (w 0x24e41418a04822f 0xcdc1a18a711936 0x2ccc312832f0662 0x3a4416882706da))) (q (q (w 0xbe41f68abd01b2 0x18943f84147833e 0x51c41188f906da 0xb7c6498af102aa) (w 0x63400b816d04da 0x407208bc1170022 0x34ca0a3ca0506d6 0x654447416d821a)) (q (w 0x63615386fe82f3 0xcec5fa82231b71 0xe341998a65025e 0xb0c0cf836d143e) (w 0x3bc0cf8abc8373 0x3ac0e886ee8387 0x319c540898b021a 0xb0c17c83ed06da)))) (q (q (q (w 0x88e6dc869481d7 0x256c365872f0371 0x8ce3e2886e8373 0x23e400b81c3022d) (w 0x24dc0dc41c395e2 0x6e63878715139e 0x145411d85730945 0xee476585e30612)) (q (w 0x72c6c682d90ab6 0x44443e81b90d4e 0x5541b6893b13f2 0xfb42b18aad0b9e) (w 0x148c136812105f2 0x45c57880ef1216 0x67c68785490c3e 0x5a0dcc1c3002e))) (q (q (w 0x6e40e1c11714da 0x2bc40e1895e8373 0x266c58841b98372 0x70e312836d1ada) (w 0x2a347e885a51c85 0x1be40aa423b867e 0x237c68785c30386 0x9b400b811715e2)) (q (w 0xa6e0dc8a5111a6 0x319c146811101d5 0xcfc0e18c9506da 0x324c0aa82c3033e) (w 0x237c13681170ac6 0x5c52888d315e2 0x3ae0dc829b11aa 0x257c649839b02a9))))) (q (q (q (q (w 0x3ac08a8af1022e 0x1c6a0dcc26d002e 0x45c19f8d990e56 0x6e40aa801704da) (w 0x235200bcc9301d6 0xe9c2b640eb8a16 0x15040d984e6822f 0x55620083f70a72)) (q (w 0x2a020dcc1931de1 0x219a0e1c2c306da 0x182c737426d86ce 0xdec10d429b802e) (w 0x1ddc16a830d061e 0xb660d38d04857f 0x4216fcb191679 0x1a6c7e942f19132))) (q (q (w 0x7fc1d683af0e2a 0xd1c55c89731212 0x11bc2b480ef0672 0xb0c43b82130466) (w 0x8ce43783c3022a 0xc2628985191db1 0x2822194c51f1ff5 0x7fc182432b8a3e)) (q (w 0x2efc75e8f288737 0x1fd443b8815137a 0x10064f38ed887f7 0x107e42d8fc712c9) (w 0x10fe0618bd5010d 0x2e2a118c2311ca9 0xfa4297449781e6 0x205409089bd177e)))) (q (q (q (w 0x21d400b887a8933 0x18f41c08b3289ff 0x14de30b887a8a3f 0x23429ccc4d1db1) (w 0x2f3c6de85051a3a 0x11a40da85111a7a 0x1e4c65a87d7102a 0x1d7c3ac86cd12fa)) (q (w 0x8cc08a8d1f0022 0x5c43a83c31066 0x1aa2119c86f08de 0x362c338454188c6) (w 0x331437f45578baa 0x15b628e8c988ad3 0x23c0fd87690eed 0x20543eb85a108ce))) (q (q (w 0x5c0c781990342 0x233c24f45738952 0x3bbc18686110622 0x12a42b98a2106ca) (w 0x5c19f8a6d0fea 0x21f4649887f07ee 0x197c2c081bc8ae7 0x28841a18337167a)) (q (w 0x3bba0dec19f0c4a 0x6f42bdc3651242 0x67c0a284ef1936 0x15cc0088b4d0fea) (w 0x21dc4358c9310fe 0x102400b887510fa 0x128402e8a0c8ae7 0x2d022d0c49d0b46)))))) (q (q (q (q (q (w 0x21a22edc8691596 0x21fa2f0c1151fbe 0xf0c53e85e39926 0x15cc437801710ea) (w 0xf2c2a7457390fa 0x153e23782c308d6 0x21a40238f9712f1 0x28f477f854f1cd6)) (q (w 0x21dc435833f0af2 0x14aa2a7c01710ea 0x67c53b89450bb6 0x25f43b887550d9a) (w 0x422edc86f12ae 0x6641c745e78206 0x4408188150702 0x1dc43e083c9155e))) (q (q (w 0x25f44f18735126a 0x11bc4ab87550e9a 0x5c43a887d10d6 0x147c43445eb81b2) (w 0x182e40a81991562 0xa3c76c8519079d 0xe043bb860b10fe 0x44082810301fa)) (q (w 0x17ac43784a9155e 0x40e06c857310fa 0xf922f5c9210021 0x3642ed460b8cfe) (w 0x31ac72f86688ccb 0x2fa334c19f0a56 0x1d5423087350d2e 0x11b423c84831db2)))) (q (q (q (w 0x16433484eb0946 0x11c0848aeb00aa 0xd947498b850436 0x21ac17c8921059a) (w 0x122c0cf80d9002e 0x2fe3fa8a770cca 0x6140a781650a71 0x14e668581a70136)) (q (w 0x21fc1b2867f0f09 0xe04084851f1812 0x21a40cf8017102a 0x3640ce87d7017e) (w 0x15cc08187f50cca 0x26c3ec451f90fa 0x20cc68581a70a72 0x1b244c384988a73))) (q (q (w 0x1cbc398873312fa 0x29dc0cf85390a3e 0x3640ce87d7017e 0x21f42b981030fea) (w 0x14740a2887e817f 0x21dc43580bf09d6 0x19940cf801710ea 0x2fe43e81030fea)) (q (w 0x1b1c2558c530d49 0x17ec23883ad089e 0x2be469586490252 0x36443b886b017e) (w 0x21f408187f5033e 0xea422989da817f 0x40c3fa819f017e 0x9442f140bf81b2))))) (q (q (q (q (w 0x21d443b886b00ca 0xc2443f4103802e 0xfbc1de80cf0946 0x28ec21c846d0206) (w 0x114c3b8877312fa 0x1fd419783a91cc6 0x21d443b886b0952 0x15cc30f83f1002e)) (q (w 0xbb458240cf90fa 0x1f5c3fa84a90ed2 0x6640d0819f102a 0x40e00b8833031e) (w 0x314a0a0c1ab0281 0xe0452c87410c4e 0x2a5468b813b034a 0x1dc439a897d127a))) (q (q (w 0x1f5c22c8e050ef2 0xf3c23687770282 0x1da4214851b1ac2 0x21dc43583771db2) (w 0x40c067887d002e 0x5062548573017e 0x3aac2c088570901 0x2f2466a8cc50c06)) (q (w 0x1c8c39a8e5f004a 0x1e3c3b8893d12fa 0x963bc86cd05ba 0x9466ac83e51db1) (w 0x32ac25a85d31db1 0x113422786670fae 0x94379852b1c0a 0x15b412c825106ca)))) (q (q (q (w 0x21ac32d851d0cfe 0x122c00b88751066 0x326c0de402590ee 0x21fc7778bd9028a) (w 0x21dc00b887510d6 0x29dc7ef8869004a 0x33c43e81410fea 0x962b980bf0206)) (q (w 0x12fc067c51b1db1 0x506648887e8207 0x1a8a0dec2d10021 0x3ffc17142d18296) (w 0xe341c9828717d2 0x21d41948d0285db 0x21bc2b9887d002e 0x89c3bb4309804a))) (q (q (w 0x6843eb819f0fea 0xca423086988653 0x148c050873f1e26 0x66440a80bf0612) (w 0x67c3fa81a10fae 0x62414980ba8653 0x7a4305887e8313 0x400c12b88690642)) (q (w 0x17941f243f19066 0x331438544998cee 0xdfc1c588690796 0x2d042fe849906ca) (w 0x1f042938c010c86 0x278c397871b0ee2 0xe9c226840315ce 0x9d41378045018a))))))) (q (q (q (q (q (q (w 0x2abc07183f104b2 0x62404f8ae10022 0x5cc0b884c30662 0x20cc011807d0116) (w 0x53c3eb801710ea 0x116437846f102a 0x33f43ba85a71c4d 0x9f41dc855f10e6)) (q (w 0x3b7c735808d02e2 0x25541e5833f155e 0x4480c82c10c1e 0x54c16880d710d2) (w 0x26c04f84c10eee 0x1143e3818504f6 0x20cc43b886b08de 0x1f5c0c7801710ea))) (q (q (w 0x53c0cf87f50342 0x21bc0cc88151db2 0x2fc2b9887d0652 0x21fa022c309004a) (w 0x40c204fc1e9146a 0x255c21c8b53005e 0x1dbc4be89350806 0xc0a0a9c46f0ee2)) (q (w 0x19fc0088edb06a6 0x398c3eb8e270a9e 0x20cc43b886b1c0a 0x11bc49f815b1dfe) (w 0x21d41e18a7d10fe 0xdfc3e34189802e 0x18d40c4815310d2 0xf0c53e893f10fe)))) (q (q (q (w 0x5c43a887710d6 0x626437846f029e 0x27e437815b013d 0x2e0c5a086350ced) (w 0x1784500896d06f6 0x11bc2ed8a77059a 0x21a443787f51066 0x6242578189013e)) (q (w 0x2d0204fc5231db2 0x29dc2f0896d02be 0x21bc23785230fea 0x446de85f482bf) (w 0x38142a7844d0fae 0x24740a98e270a5e 0x21a43118e1d08d6 0x3564757866f1dbe))) (q (q (w 0x21dc43585d30cfe 0x11bc00b88751066 0x1dc20a9c15b1dfe 0x18940a2852b1cb6) (w 0x57c0a9887f1682 0x21d443b886b0e7e 0x27c4378523002e 0x2fc0128309008a)) (q (w 0x302204fc87d0ae6 0x21fc5a0857b0882 0x15a205fc0111926 0x17f431484fd126e) (w 0x1fc443482590e5a 0xd941bf8edf1812 0x20cc43b867f04a2 0x2fc0a0801710ea))))) (q (q (q (q (w 0x27c1c0881510de 0x21f42b98025008a 0x59c1498182808b 0x64c0738be8813f) (w 0x1d543e18a9e817f 0x50436e81628283 0x54e1a98010828b 0x420afc1dd0021)) (q (w 0xbcc008416785de 0x77648f80108313 0x42128c2f50021 0x41c008426f85ee) (w 0x3fe07f8010820f 0x4207ec0fd0021 0x78c0084105820a 0x9ee166801083c7))) (q (q (w 0x42166c2cf0021 0xd3c00842cf869a 0x7960f2801085a3 0x420f5c1eb0021) (w 0xb6c0f841ef83de 0xbbe1ab801083e3 0x42179c3550021 0x3f7c00842f5959a)) (q (w 0xc2653a801085ef 0x42194cae10021 0x2b2c008434d94ba 0xd4e5268010869f) (w 0x421aac37d0021 0x2dcc0084357970a 0xfc65ba801086fb 0x42220cbd30021)))) (q (q (q (w 0x31b4008446b9082 0x12ae63180108933 0x4225acc110021 0x292400844c19a16) (w 0x13f669080108987 0x4228fcbd10021 0x1d1400845399a2a 0x15a641880108a9f)) (q (w 0x422b9cdbd0021 0xb6c085457b986e 0x176e6f780108217 0x3bb22f1ce8d0021) (w 0x26bc008460b85b6 0x199616d8a968c53 0x42334cf150021 0x2f3c008466b9e36))) (q (q (w 0x1a5e4d980108cdb 0x4234ccf090021 0x3d9c00846a39ede 0x1ae666680108d53) (w 0x4236ac2db1b91 0x1adc00846ef9372 0x1be616d8c8a8d6f 0x42385c8390021)) (q (w 0xb6c1ae47199b62 0x166616d859886bb 0x42395ccf50021 0x344008447d88fa) (w 0x5a616d816881a3 0x42378c6f10021 0x246c00841db83b6 0x1d7676980108e8b)))))) (q (q (q (q (q (w 0x4216dc2db08ed 0x93c00844778cea 0xc0e1818010849f 0x2bca008c5e10021) (w 0x9c2f0c4850c06 0x119c06240298052 0x1da6253828e8ceb 0x18a085c10b0275)) (q (w 0x64403640638222 0x17fc49241918fba 0x1ffa2ffc6250cbe 0x3e74174476b8322) (w 0x1ecc35587ab01ee 0x17e420a85608edb 0x52c1fc47758b5e 0xb3416782508f07))) (q (q (w 0x1ede1f8855c8f0b 0xca23ddc33712ed 0xe420fcc30303f2 0x6fa04cc0b10132) (w 0x2912058c50309a6 0x1a0c56c41bf8bf6 0x31e3f980c68607 0x19ba281c1a91a39)) (q (w 0x185a3e2c6350a26 0x22f441547d9964e 0x273c4be87e48ff7 0x40407d83f88fcb) (w 0x1224208857e9063 0xc641a5457f8906 0x1cd4391838d1ae6 0x5c507431986da)))) (q (q (q (w 0x235a41cc8dd106f 0x2372420c0170b02 0x3e8c184484587ae 0x2adc3ee43098ad2) (w 0x325411d81f70342 0xdb442288d30586 0xc8a11dc3090c4a 0xa4c781813100b2)) (q (w 0x6240b38faf047a 0x15a40f28fa30482 0x9545574309908e 0x183c30f830904ab) (w 0xbe400b81210476 0x210446e423b91ba 0x186c11d88388613 0x9b4783423b91ba))) (q (q (w 0x1aac2a88a5b04db 0x324c470432381ee 0x237211dc8dd0476 0x8ec46f883995e2) (w 0x9040e582e68477 0x3d457882bd11be 0xac46ee4841867a 0x1e04105830f05a6)) (q (w 0x211c16c813701f6 0x20c420881f0362 0x210646e823b113a 0x2b9c54a83a70781) (w 0x17ec2d2877112fa 0xcfc52c87411c0a 0x23540f084590342 0x23844be8a31152a))))) (q (q (q (q (w 0x38142fd86250ee2 0x20e446f833f14b2 0x68411d889d108e 0x234c42087dd08b2) (w 0x26c43ae43c1908a 0x22741e082f704f6 0x162446b423b8476 0x8ec43788dd002e)) (q (w 0x2c8c14985f08477 0x1d062c8823a8783 0x3702420c58511ad 0x79427e884586fa) (w 0x2196198874110de 0x26fc04d89f51e39 0x6641b287dd11a6 0xe4c1c5818f032e))) (q (q (w 0x185c3d9873515ea 0x8ec2f3875d103e 0x15a47d181e510ca 0x15a47d18af490cf) (w 0x63c4f6489183ca 0x8ec4338891026e 0x15a62b48fa310ca 0x15a62b4874110dd)) (q (w 0xe3a3a0c587182d 0xe0440a852b09e2 0x15821c0c86f10e2 0x356a1c7c5b103d6) (w 0x27843384865927a 0x19347f0835290cf 0x24f44c383808c9b 0x1ecc3d587b10e6a)))) (q (q (q (w 0x21f4022887b0c2e 0x21c440a819910d6 0x21ea1c0c52302b6 0x24f4118489190b6) (w 0x1ecc39a838d0f56 0x1a0c6a742318c2e 0x9440f5866c9133 0x7ac128489b8652)) (q (w 0x15cc0458c4c914f 0x326c7a289fa91d3 0x1e243c68c530d36 0x33a484c5ab0bda) (w 0xccc16240cf8a2a 0x1141eb8870858b 0x27ac29b451595e2 0x233a29bc9250f96))) (q (q (w 0x6b44fb8311087a 0x129c29b83651dde 0x21ec32d800510de 0x261c8028660887b) (w 0x185c3d487b112b6 0x189421e88711422 0x2f7c16f443d90f6 0xcc419d83851cfa)) (q (w 0x14de1518ad085bf 0x17f4170825b17c9 0x14b44f685370cba 0x33a29bcc2910ee) (w 0xd6453782fd2052 0x43c437887d1066 0x33c6208656819f 0x1db429b81a10fae)))))))) (q (q (q (q (q (w 0xdbc77785e305be 0x1ecc355887d0cb6 0x20543d4895b1852 0x1ec44c380971dfe) (w 0x21a216fc86b0c2e 0x6842a887d7019e 0xcc4177838d05c6 0x198458786230cae)) (q (w 0x25c40a8eff05be 0x1cd4355895b130e 0x185c3d987a90f62 0x33e087887d0fea) (w 0x33c438898f19a1 0x43c43e886f0b5a 0x1fd428a887b087a 0x21c2067c5630a9a))) (q (q (w 0x2462012c621004a 0x2bc4012886f08de 0x27ac51b861710f6 0x21ec0228ff485bf) (w 0x84c28acdcb087b 0x1db62348ece8a6f 0x330c3eb81a7087d 0x374414882990422)) (q (w 0x16b44198b3d04b2 0x205458c8bdf1852 0x67c296844d012e 0xd9443583110ee6) (w 0xb7c3e5865b1dde 0x84628a80cf0242 0x17f4198893105dd 0x3cca14cc65d1cfa)))) (q (q (q (w 0xa6459e8211205a 0x25c5ef8b19102a 0x1dcc398886b033e 0xb7c3e58c290b5a) (w 0x21ec30b87b30d56 0x33e067851515e2 0x1741ec8d130be9 0x170c28583130946)) (q (w 0x198432e83651dde 0x334470c86090c46 0x16b406788710d12 0xb7c3e585370a2a) (w 0x2422067c65b0ac6 0x1eb43f5831704d2 0x84631289251422 0xa660fd8ce90189))) (q (q (w 0x22c0468b6f0eed 0x3c4c55a82b50532 0x3b6214cc8330a3a 0x254c28c85130b72) (w 0x21ec022815d0426 0x33c43f88331b96 0x19f4284829e82bb 0x224214fc8330426)) (q (w 0x21ea16fc5630c42 0xb7c43843179b96 0x3bc80942df82ba 0x3bc08b859c887f) (w 0x21ea08bc93d067e 0x21a228ac00507ae 0x32d440a829b0466 0x1d644be85150fea))))) (q (q (q (q (w 0x21ec34083c3091e 0xb7c437846f000a 0x33c43f815d10e2 0x576344853e819f) (w 0x261c438819f0a55 0x5c43d86170f62 0xa54385423390ea 0x1a2441a849102d2)) (q (w 0x8cc0b4c5491cee 0x264468380430772 0x21d43fa88330b5a 0xd6c43d4233819e) (w 0x142c4374295802e 0x344777429b800a 0x1aac4ad8117124a 0x185c3d987ab0f52))) (q (q (w 0xb7e00b887b0cb6 0x32fc341881d1db1 0x144378fc70b9a 0x21fa1adc01710f6) (w 0xa54438835b05be 0x21d43fa823310fa 0x117c0544233819e 0x28940d68ca30316)) (q (w 0xa6c1b28eef18c2 0x196c2a48833124a 0x3f1c30b87a912b6 0x21ec002886f094e) (w 0x8cc0678875002e 0x21f40b484008153 0x21bc7e384a70152 0x5c43d8833000a)))) (q (q (w 0x2a611980cf10ea 0x7ec6578cf71109 0xf402183b91cee 0x341c3eb8efb102a) (w 0x16b44c88601012e 0x2a4438821110fa 0x1ec449e895b130e 0x21dc30b87ab0f52)) (w 0x15242a6886b1066 0x21d4119801710f6 0xa9819e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15100485719),(3,1842008535035191302),(4,138551150108828),(5,1040455223410442393),(6,51509329287318229683920247373133037572),(8,50780345051902000933052439),(10,119860593524869),(11,2040039),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,1135044009724805160),(20,102770058100297410422054917),(22,1072088114281993254781722206246),(25,515045625780947561594479673489),(30,1613965),(31,7181353014),(34,1135044006570106920),(39,314474552821496187609552429088),(40,13909236889828251287559),(45,117661570228367),(47,891803995416363143),(49,10330424401798520537095),(52,314474552821451142266691592217),(54,529889117454599307952109387801),(68,14315015698960621871108),(74,918837137985609860),(75,193520556818461),(76,6491044579651192089562532404142088),(78,14020678531881599213679),(79,57128275853864432787693710),(81,837764099563708551),(83,1013423728363954336),(84,8449599670044496478248),(88,1148541614735728785),(89,1261038133911388167),(90,125358687879268),(91,69827377963068),(92,1148544913942167758),(95,11807303344999421419545),(99,7969961794035753451544),(100,1062976521022046373),(102,841825221054393727313638375428),(103,8449599670042885865512),(104,127008962437172),(105,1720444885033271351),(117,1026944425064693846),(121,208915598630972),(124,1026944424730042468),(126,84122639949876),(127,86321663205428),(129,8228243270603300470824),(130,84122639835188),(131,86321663090740),(132,85772108734599),(133,7969714101555081306165),(135,1015895),(137,139103523487844),(139,15385971792061466583065),(141,26296756257484226867380228),(143,25994340335139282386731012),(146,2072663),(149,981900731069595794),(160,237502900699156),(162,4611956251999162499084),(163,8194885793540530644027615652159513),(169,103915459944500),(170,633901470742785173434148708505),(171,15436669071),(172,38388006895683748143300637),(174,9335065933273747816608),(175,95119098552372),(179,103366039732276),(182,10330613560679451492371),(188,7140250064340820585500923136253972),(196,97867541938228),(198,14610298719827592052753),(200,529889117454599307952109363225),(206,53327991832593),(220,85771570913305),(221,548888),(222,12013690932),(223,563003286044172317),(224,224307217989731),(225,4685743240939995136020),(226,139102583455768),(227,1335449),(228,15369609379),(231,369324309858295813),(234,436893148883689492),(235,767592648014341266779396300853),(236,10773348923201055662084),(237,138548733771828),(238,95118292983860),(241,92919806599220),(242,125905424130100),(244,4686035998007800291356),(245,125905692565556),(247,125905155432500),(248,774711505958502453),(249,136354743648359),(250,229260858990660),(252,5172564143276018026594486747013172),(253,936832844864520327),(257,5111721884058499449252898944483468),(265,139102583586856),(266,123622995529544924586516488),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(272,77682302390743850795761800),(273,421971238626584755520611908643265645445126),(275,84122572824711),(279,13909236883231651323929),(280,122106193817088749860257824),(281,8449599670046174199848),(285,117658012811350),(291,141303955308668),(292,1806001728584532012),(294,140202833453177),(295,631416521395998294261552521268),(296,846774597487591476),(297,1153060608063275196),(298,4686035991958338838552),(299,102266259734690),(304,14020966716627682312237),(307,114859316629765052390809620),(310,262473513798528459466831339524),(311,103365100077108),(313,140753461969069),(315,37782510954678815241306144),(317,12282388532),(319,138554371768461),(325,767611684168060962188527058950),(327,140202431152343),(329,105016045478050),(332,42373605028134084050462268394147291176),(334,14094843766013774299198),(335,9408979012007419510824),(336,131401304367238),(344,837766848812695697),(346,102266460979345),(351,8486326525006172946472),(354,169328750534676),(357,9445746394417134674080),(358,12550823988),(359,103916399468596),(360,139100906020916),(363,140204712845519),(364,86321931624581),(365,311736203151688707801931879797311692619829),(366,15090697696477651927065),(371,562982942327210004),(373,1013422079700615325),(374,435612607086797223265232412327411653541908),(375,139100905775156),(376,1148557007630123060),(377,139100905906228),(378,103366375276596),(379,12282134580),(381,1013428127484100761),(382,8191178622027722629265),(385,140204511600830),(387,136904231796888),(388,117655798063190),(395,136350716977192),(396,71947041444919403689405532169012740118),(399,126941712344346214680379418),(401,589386673806463473041721598099896897044501),(404,851275997957562420),(405,1148531717184946321),(406,53330340814865),(407,563005485268705312),(421,307041168527758110209454997532),(422,100616321007668),(423,17114259508),(424,8120885268),(425,1139514621251829812),(426,77380661434328480908329012),(427,12282355764),(429,9408879935014976159784),(430,623988277066311086771828523061),(431,68010231742054406217244806),(432,1531282152656896006),(433,1144052860663226554),(440,1720444884026351671),(443,136903896260761),(444,8782597832933994600581943831822361),(446,124807187562548),(448,9298122875835357921309),(452,2287643992259769401373),(455,125907236134964),(458,216060880781411),(459,3579091736498885025817),(460,1540300898059345987),(461,11437445230550092996630),(462,22817562677),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(469,229256563826765),(475,15302492357),(476,13691822212),(477,15302434948),(479,572025875844210729),(480,77380661434355422500200610),(483,7674624745370176069774),(484,12618036870511105556559),(485,3800421137435417001991),(487,999917878962151559),(490,126458200178887),(491,16711950489),(492,126457864577158),(493,8276163990502581445083038784962604),(495,4686017983609290563604),(497,37385341706248),(498,140754602909886),(500,10330541510782464761876),(501,186922479812617),(502,1491011),(504,124805576818740),(506,15053020595190753755202),(508,923326993851793540),(509,58492928527098742616017172558908817440),(510,1842030525804879918),(511,932334193106534532),(513,22817726532),(514,986377388634980484),(515,1013431426018992285),(526,139654687867004),(527,118211392897145),(530,14093884498192760496175),(531,9335043405928150999180),(533,1062190941012775684812910567445),(535,9408965495159814340742),(536,1441220603255398417),(537,5838905369),(540,22817685581),(541,572013784035155988),(542,138549740372008),(543,153935184863249),(544,118208037281844),(546,125359358943328),(547,113812205469850),(548,122113314269300151577575456),(549,8781663611061588770958),(557,262472305868950137102397882384),(562,8302034751047588880529),(565,1031417233333706804),(570,436899197472735254),(571,127008962355252),(574,9335083949869669654580),(575,103366039601204),(585,1387177408398270484),(586,136354475016233),(587,940931148534509032139898978336),(588,9408979010355668992052),(589,999917878962077875),(597,140204712501300),(602,1139542110049198132),(603,77380661434350473959882838),(606,69219341880469543971930260),(608,6198813155830515793960),(609,1031424931592904756),(611,93694924139367856106307605),(612,5152286701149666042906179533938824),(613,124259176767643),(614,9372081020809457844379),(615,1035927981531652233),(624,9445881507354093674656),(625,138553499295900),(626,9335065932723589333078),(628,8523427199631467085967),(638,1031427680103465012),(639,92367030632488),(641,1153045214564819101),(642,1153045214363517085),(650,1013402285403463720),(655,968358592548855860),(656,963856090553565245),(660,1148541614467260563),(664,1013428127752831137),(666,12282380351),(668,1031422181739896884),(672,1139534415682797773),(675,140204712976574),(677,15436906723),(679,1148557008569606196),(680,130869393092517703228522517),(683,9445881521099062771887),(692,1031441972680376372),(694,1153061706769203362),(695,8707750515283405938852),(696,68010194893611054185111712),(697,9408636703796895031348),(700,8389042205),(701,972865490711109684),(702,125359358795872),(703,3791548654988893375957387316899260300429295636),(716,1878101107352944693),(719,436900844928368672),(720,8486502191785355698344),(721,999917878961954982),(724,2576128491667288904560509953884204),(725,1639370194458083372),(735,77380587431177754084917405),(736,1135037413527888044),(740,17114833071),(741,1648378493358686254),(748,9445881510652964102334),(749,1031424930250530868),(750,9371981930071911170222),(752,102770058167866799069274132),(753,1139511321576022068),(755,86321931657268),(756,9298275991627162361906),(757,12752183348),(758,193522570109007),(767,63473212974266446591045718230008610878),(770,130870905833618138468745240),(773,1008889885857587221),(782,139104932864215),(784,16711950551),(788,9408839381174766108724),(789,229263543345205),(790,4685968444562810036279),(795,9408852910117939150934),(796,208915733127276),(797,391843406902698009),(804,3579028655863706599444),(806,626468994656157425334517776436),(809,1035951070872805472),(810,1499299),(812,104465886920755),(818,85772107948053),(819,311992929939422362203222278210),(820,5608481308422950846488),(821,127005875314740),(822,9408623198495906701364),(826,7563957791725995524232),(835,1139537164662710374),(839,1751936540138848260),(840,12987660880249826844704),(841,1769950938648330244),(842,1396185707164639270),(843,103364630306868),(844,1031427681043161140),(845,1751958533056086060),(846,1823994134176776196),(847,1026913084218744856),(848,1842008532686258180),(849,6420205617060791918644),(850,229256563998828),(851,1387138925356941337),(852,1139500876215558196),(853,3547445),(854,999903581619593363),(856,66526292525078),(857,3547409),(858,63145470000283397004500115044417634336),(859,1148557008703864884),(860,626465670110148971607713136692),(862,3252503),(863,13691822217),(864,3318039),(865,3579091711206761898004),(868,3449113),(869,3514649),(870,3547417),(871,3186971),(872,1148541614803321039),(874,8707894651361934245941),(875,3416349),(876,18135842874288826334003220),(877,3514653),(878,3547421),(880,3350817),(882,3252517),(884,3186983),(885,41875083615627495819983196100263772296),(886,3252519),(887,139098758209588),(888,8781713155606768435252),(889,193520556703769),(890,1585320400316006417),(891,3481897),(892,9335092958717722034229),(893,8818115676067049373728),(894,1148548762098712766),(895,1783483730447679532),(896,14352044320389790793794),(897,186922480082973),(898,1842030525603495980),(900,1338760365869130634451910846971913),(904,9445881522749269713084),(905,1878069768117198884),(907,51177427936563469212387987540404125700),(908,1013396238089912372),(910,208923115102330),(913,3547447),(914,14794766178158820032578),(915,14942340130748496445506),(916,1026918033095172228),(917,125909249400884),(922,3547457),(923,8120721461),(926,140203706269883),(927,138553499295951),(928,36574101571839555914793001),(929,14610298737421724516418),(930,138546787024920),(931,8301958157414907936913),(932,3318111),(933,127008962633926),(935,9408879927867479441540),(936,4259615217133407014786686390476987362814967852),(937,113260906021007),(939,563003285104361501),(941,3210048754887929675801),(942,7895895596213285339188),(944,436900845062684704),(945,6896281737547621384237903067496468),(946,563016477431971876),(947,572025877656272925),(948,1148541614736203929),(949,529889117454635349395861323805),(950,1153045214564941969),(954,1153047412446986404),(955,756685010740740136),(957,1026900988382969956),(958,1134987379439861884),(959,1143994578694602878),(960,963850593599782998),(961,7563894739682615935108),(962,842263300809064500),(969,153933305790481),(970,819735405523927094),(972,16711860348),(973,1261030437799796756),(974,1860053722890649650),(975,1035908187637710950),(976,684627416702812184),(977,1441220603456757785),(978,1008886589873487968),(979,1031444175261311109),(982,69827377963116),(983,1117012568181407864),(986,12282282036),(987,1031432077814431796),(989,1842040974185308206),(990,4686035996358532849689),(994,1153061708313092311),(995,999919526551462041),(1001,85771571437601),(1002,1148556458747240655),(1004,69827377963061),(1010,229252201357332),(1011,572025875844169757),(1013,114860939934234693262360653),(1016,563017030140674077),(1017,1335320),(1019,9408956492909435781240),(1021,1117016417008582684),(1022,1139534415212552337),(1028,563017030409273404),(1032,4685909895567288541209),(1035,16913186940),(1038,1153052361860325581),(1044,572025875844210736),(1048,7563894739682481840262),(1050,139103322087600),(1051,136904500232278),(1052,139102583193686),(1054,3456754351945318668136057155427783325559963652),(1055,229256563490836),(1056,126458199482454),(1057,1148518522240204962),(1058,1031427679767928884),(1060,262463237855234218180017823750),(1062,1148541614467260561),(1063,6896281739058815592781131782127682),(1064,85772108308513),(1065,14093884495994609393686),(1066,77380661434337277001351325),(1067,1639370194458026028),(1068,20106541045401132262418572811803205636),(1069,15436415097),(1071,139103724937437),(1073,279245718563242001),(1074,15385615989551580291132),(1075,77380661420844620061180066),(1078,544988887064698905),(1084,15237402456538739040278),(1088,21103644608692608973194863281422131204),(1089,2576140869556192473976843096408108),(1091,572010484828733460),(1092,1391681012521934877),(1093,4686036011202611175479),(1094,36573917189971610389684249),(1095,7140250064340820585500923337580564),(1097,77380661308241984993198242),(1098,1144038014772559993),(1099,129757740572709),(1100,140202833731774),(1101,631418637606541483365547278388),(1107,8449455560357066211380),(1111,140204712927439),(1112,470469809105262994231984783497),(1114,139653278580857),(1116,125356540370998),(1118,1013427574372507676),(1119,8781690634856698331304),(1120,104465886683271),(1121,7785350250756844961924),(1122,9445746397716005191887),(1124,1116972980930379896),(1126,126458870407264),(1127,126457663250599),(1128,1035951623715627110),(1133,186923755388948),(1140,631411987924174739402013057076),(1146,309517049676330112222436499502),(1151,139103657705574),(1156,4259921471596003705578843350892424758420783148),(1158,1396149973305188390),(1160,14093884496543895789647),(1164,1540287703718486098),(1170,1720444885033271358),(1171,188022797295638),(1172,6383316631413488566420),(1173,139103255052384),(1175,7748727289405614060789395989651518),(1177,1387141674270367769),(1178,3383639),(1179,3383607),(1182,3416445),(1183,3579091736498885148704),(1184,3210102794234831904775),(1185,130857387319462),(1187,463918594066161684),(1188,2576128492270976979045389061791752),(1189,1878056573977665561),(1190,175932665479228),(1191,32947139744644019507281964),(1192,1396149973036736534),(1195,22817726484),(1196,563017029469511709),(1197,3383679),(1198,3137917),(1199,138555176222816),(1200,15436906617),(1201,11437553349376742924335),(1202,15302197369),(1204,140753461944496),(1205,140204712886460),(1207,3137889),(1208,1724931989905735712),(1210,9445881510652762488994),(1212,17114259622),(1213,17114259634),(1214,3416405),(1215,2892117),(1216,139103590695108),(1217,15090972416054921527321),(1219,3514721),(1220,2892097),(1222,3449173),(1224,139103724937380),(1225,1126024165750956215),(1226,1153061709319864508),(1227,1720444884831944759),(1229,3137857),(1230,1035953273654157408),(1231,572025877655953428),(1232,2629943),(1233,855770251199193230),(1234,999885439275049102),(1235,1387138925356941332),(1236,1153060608197492924),(1237,66526963695648),(1238,262470492037476332793191841836),(1240,100617260703879),(1242,4686035998007800332310),(1243,139104865665144),(1245,544965795038658580),(1246,756690509506084885),(1248,7305734904839054360711),(1249,113949781466451338357882935),(1250,175934679687200),(1251,140202229817554),(1252,7969700589106596290695),(1253,15503483006),(1254,105015844151461),(1255,3416373),(1256,1153060607593390268),(1257,1153060606586618013),(1258,2793781),(1259,11806488217657130016797),(1260,9445872514449094074537),(1261,436893148883714068),(1263,1148538314254688409),(1264,1148522920622260386),(1265,3514709),(1266,139653412798505),(1267,1139534415481471191),(1268,125354527105048),(1270,66524480405536),(1271,139103590449189),(1273,1071982619355644077),(1275,123709488152729),(1277,1720444883154198590),(1279,229256698241077),(1281,1878038432035807252),(1282,1819512527466643500),(1285,980554901272097694701622673440),(1290,4612235490570833002516),(1292,819740904289386517),(1293,4686035977664687652902),(1294,8412152194057900466201),(1295,1396185707164614694),(1296,572025876314030112),(1297,186922815430681),(1298,1040455773166428295),(1300,194067829268509),(1303,936844940499099784),(1305,274854729019115366590001463342),(1306,17114800344),(1307,3449175),(1308,572025877991907383),(1311,1153061709319880926),(1312,1823994134646661126),(1313,3137847),(1314,563017030140936221),(1315,55011880739633654970171446),(1319,188022797295686),(1320,2040033),(1321,391843406902665236),(1322,210564866326588),(1323,4612235510914549776416),(1324,4612235510913610252320),(1325,1387141674270367780),(1327,136349642727448),(1328,756673460432076825),(1329,139102919516317),(1330,1441221703438303264),(1331,1139536614974398628),(1333,1396149973036736550),(1334,8389042201),(1335,1139514621251829917),(1336,4686022487209387999264),(1337,9371945888628964851854),(1341,127008962560166),(1342,572025878663061574),(1343,1026940575633997924),(1345,9445804942310728138925),(1348,15302156409),(1349,1148555905367113890),(1351,1139535514053419196),(1352,14698610903),(1353,22817841172),(1354,22817841234),(1356,1153060608197550268),(1357,209463743324185),(1358,8449626689444714094714),(1361,1135015968889602169),(1362,1153061709319626942),(1363,1873515038850056200),(1364,1724912745834659862),(1365,207261498900500),(1367,8389042196),(1369,136901412487222),(1370,1148539963320828061),(1373,1017933926738911410),(1377,126456051998774),(1378,22818234436),(1379,1148541614467629209),(1380,68726724911124),(1383,1878069772278186061),(1385,5679337159514505195038023350485017),(1386,68727597793300),(1387,544953148775776276),(1389,125358687854678),(1393,139103590695076),(1395,229256563556412),(1399,96725429587769733891203097),(1400,2072825),(1401,1387137825643986969),(1403,1441205211233648665),(1404,369312763308326932),(1405,115460939060763134205345854),(1407,9371945888629166178446),(1411,3579028655863706583048),(1412,9445872502354264948909),(1413,77380403053827704053039224),(1415,1720444882952634419),(1417,226505905651744),(1419,10330424401798990340103),(1421,567044850418962585529831628948),(1422,228702579818544),(1423,2287666498711490560008),(1424,106398017173118713994616852),(1427,207266465685557),(1428,115457101795687044351639596),(1430,1396146124611698710),(1433,572025876179771424),(1434,84629271732816998652125189),(1435,1071983720075542734),(1436,229256563433501),(1442,945856537599049875),(1443,860288146155643045),(1444,1927609364018274324),(1446,16711868569),(1447,972869339471618183),(1448,139104932782233),(1449,1540287703248683030),(1452,9445746394417134698656),(1453,14027366532),(1454,9445746394417134690464),(1455,7674566190327542120583),(1456,118757994471557),(1458,544987237797257241),(1460,1153060609606852796),(1461,22818234450),(1462,127008760733831),(1467,100617260441735),(1468,127005875388551),(1469,1819512527667970077),(1471,138553766936679),(1476,1148541614534877394),(1479,8301827554674377588872),(1480,66497856797758229383905413),(1481,1139540462862303355),(1482,208915733127228),(1483,8781650092566125265041),(1484,6494006103054195196039),(1487,1720444885033402430),(1488,66524614623264),(1490,9445881505702812680354),(1491,1135033560404377661),(1492,93701196901639459355156502),(1493,1130533264211607716),(1494,9445881505701738938530),(1495,138553766936697),(1497,15235268791),(1499,124830113842996195069714457),(1500,1139534415682314385),(1501,7047444454062500708488),(1502,1153061709319880919),(1503,186921540362265),(1504,140202431144134),(1505,18858147860),(1506,306262368525123592),(1507,436886549196644360),(1508,14647012062339038109700),(1509,1270064574820999191),(1510,10330361346456203501573),(1514,7674638256168252850309),(1515,4686035998008270110752),(1516,572010485097414688),(1517,1396163717401862163),(1518,1396149973036507155),(1519,1585336894333083680),(1523,125354795540508),(1527,1117015317564457080),(1528,1396163716931960851),(1530,14094708658021262041135),(1532,779215654804922503),(1533,3137817),(1534,138553901154345),(1535,25502392427),(1536,25502392379),(1537,1720444884831576111),(1538,1153035866635477154),(1539,22817841243),(1540,1441205211233746973),(1541,140204713033950),(1542,1139534415682830481),(1543,140204712902846),(1545,1396146124343336982),(1547,4095636594410358423596),(1551,1153061709319692471),(1552,1135029716073300092),(1553,1148544913673683120),(1555,16980295843),(1556,210015244501051),(1557,9408681751339047633058),(1558,175934544527392),(1559,115465402853049207104331808),(1560,1441221708136013856),(1561,1004420926618452022),(1562,108312969494662),(1566,1148555359436914878),(1567,140203236311206),(1569,1148548761762906235),(1570,14093884496543492988990),(1573,1153061706299728048),(1576,114860497212376374477168672),(1577,269902968788186869195566759980),(1580,991299),(1582,1819512527466668073),(1583,1441221702968533024),(1584,127008761110703),(1586,981902380337037398),(1588,136354743648297),(1592,63473212927221098099327446318045315116),(1593,22817759300),(1594,2287666498711490576404),(1595,544953148775759880),(1597,9335169515514481582200),(1598,1139540462862303419),(1600,1148555359436914863),(1601,136354877866085),(1602,1153060608197230779),(1604,126458870571104),(1609,2089209),(1611,9445881514501657575622),(1613,122408425186410819356295234),(1614,119688342092277903713206338),(1615,215421516141055859897210675204),(1616,127008023109798),(1617,8523395679932774629508),(1619,1720444885033402462),(1620,52292129844532700326723719),(1623,936844940499099788),(1625,6493974569610130817159),(1627,66526963810336),(1629,767592648161374726387134816306),(1631,140203236532443),(1635,3456759802610970293228846808983953707041439748),(1636,125902470979637),(1637,67103352950413652873314438),(1641,1153060609606852828),(1642,14611532850166615097376),(1643,125907840303268),(1644,1153047412648550576),(1646,4686035996356855111709),(1647,6198795139783477764136),(1650,972895729294057607),(1651,208915598770267),(1653,118757524643976),(1654,118757524643975),(1655,126455112474664),(1657,62870636653085369849487496),(1661,12282380463),(1662,56631627595863),(1663,129757876101284),(1664,549712177088217126524649848968),(1666,720662262310903941),(1667,129757876101316),(1668,127008962543725),(1670,186923754954777),(1672,10810269458237556883522),(1675,1711543788650209312),(1676,1035947775090065607),(1677,572025880273862718),(1679,12617964804669589348377),(1681,2454434025279744289544588295872534),(1682,115457101791187840623108118),(1684,1387141674270367764),(1686,436886549196644374),(1687,1585320400517308441),(1688,1139536614907412668),(1689,1261061223655587860),(1690,1153061706232332450),(1691,12282282131),(1692,1008921229388414992),(1694,140754602934447),(1695,208915598884909),(1696,136354877866025),(1697,8302034753247350751377),(1698,767606847874518221259964350482),(1699,9335065933273747423377),(1701,1153061709118496990),(1705,8120844356),(1706,169328347856925),(1707,140200014921894),(1711,140204712960220),(1712,118761685926095),(1713,1153051260737683601),(1715,176476179898393),(1716,11806488217656794357777),(1717,572025875844038685),(1718,1720444884832075831),(1719,9445881507354093748381),(1720,1396185707164614678),(1721,1396185707164639254),(1722,67103352950413652806238343),(1725,14314894102872073764880),(1726,138003609223383),(1728,1441185969645789209),(1732,77380661308244735987212496),(1735,1261023840260243476),(1736,1441221703773904944),(1737,1400686560898859058),(1738,140204712960188),(1739,208915598770229),(1740,11437553330685045284889),(1743,38387453493361538668937248),(1744,7563957791726800871560),(1745,2576128491667288936085707345477676),(1747,118760477499525),(1749,8302025743848535490655),(1754,127008962355364),(1756,262474118076930293647676858374),(1757,13691822215),(1760,125909249327253),(1765,11275280487),(1766,10939777145),(1768,76473265944715673285705885),(1769,208915733127221),(1771,1013423726082072711),(1772,7674764365205163180177),(1776,1711437685778194461),(1778,9150593984534951436436),(1779,767548818549701477222871900166),(1780,9150292209824074612856),(1781,1878069767647412269),(1782,122113314174696520581120029),(1784,13691822245),(1785,262463237744553761983627837444),(1786,1441221702901375008),(1787,130857387352230),(1790,17114800353),(1791,15237573608719084118071),(1792,9408978992213727133853),(1793,14093884498193632993367),(1794,23623114769),(1795,130855843766437),(1796,51177306242105847302383458256748167174),(1798,1008926177124515936),(1800,9335047910074916995096),(1801,122113314174699270299787296),(1802,122060287959187),(1805,68725315641373),(1807,720660062952104071),(1808,67103352950438942177542276),(1810,1040455773166313607),(1811,119687567288493311217205314),(1812,1648378493358686257),(1814,1585320401457242144),(1815,1441176622521909277),(1817,130857387704455),(1818,1153061709118447799),(1819,572025878663061559),(1821,175934678728736),(1822,1261037034399776776),(1823,123314344747334449559617602),(1824,13691822229),(1826,846844681832268992830538719254),(1827,720662262310830213),(1828,14647106643980540108804),(1832,243223518479818758),(1834,1819524075560099884),(1835,1711437685778645052),(1836,314468810091802611547632033836),(1837,1878069772278227021),(1839,194065949990917),(1841,193520556679200),(1842,15301812327),(1843,186937646686237),(1844,23689863197),(1845,1787965339506745350),(1850,186923755429908),(1851,125909249695949),(1852,1711436586065633325),(1853,186923755389005),(1855,208915598770235),(1857,93695846661227923003334678),(1858,520014102812356786808349774545902649942038),(1859,208915598762037),(1860,1387164214124453908),(1864,1148522920622260345),(1869,139653412798585),(1871,126454038732824),(1872,140203236565190),(1874,208924121587765),(1875,9335079443514820132892),(1877,208915598770227),(1878,1035911485299892257),(1880,1148544913740849359),(1881,1153061709118496958),(1883,140203236565158),(1887,25503432811),(1888,1040455223410811033),(1890,1819512527802261548),(1891,27985223762),(1892,981897982156128310),(1893,1135026966690889852),(1894,1035947774888738918),(1899,140754602959031),(1900,981897982156013608),(1903,140200551743650),(1904,32038674262801896899411984),(1906,14020912673427993042980),(1909,756690507694317608),(1911,1144014372185038888),(1914,1540278906819895303),(1915,1135033558257049641),(1916,88520954478620),(1919,756693258352263196),(1921,102266461036706),(1922,1697925787183579189),(1925,105015642783906),(1927,7010550964266418249873),(1928,169328482099229),(1929,999920074092650643),(1932,2576175536713622981926657091674158),(1935,140203236565127),(1936,1842008533156143110),(1937,3911115110478472429574),(1939,100616858026146),(1940,841883855432492677154583289876),(1942,9335065933273747808416),(1943,67102135280663800927486109),(1944,14094753694022032130095),(1947,762659319474222659128772468740),(1948,1860056473280561207),(1949,1116978479696379925),(1950,1144000077460652053),(1953,7674638256168252833927),(1955,1116971880478351369),(1956,127008761045158),(1957,9150598491985956544632),(1958,139102583701558),(1962,3210102794233422487572),(1963,1117016417612955768),(1964,1139534415548506272),(1967,1148554259388268664),(1969,136904298406024),(1970,1139548160047980764),(1976,1950091627557322772),(1977,138553901154425),(1978,139103590449315),(1980,572010484828921881),(1982,14093884496541143916583),(1983,20106723535091665441359745146522116118),(1984,1040432130780610722),(1986,22817177619),(1988,140202162667718),(1992,5608467797629438238773),(1996,71946493676245762537683182017566621702),(1999,1035908187637710949),(2000,7342628397935618048132),(2002,47832312987677),(2003,45083668160541),(2006,1035927981732978822),(2008,139653278580839),(2016,53171269930239331421684263434072408068),(2018,9335169517714511872120),(2019,127008962699471),(2023,9445881505702342918306),(2027,1153060606586519697),(2029,9445872497402972487837),(2034,1008892084880678937),(2035,127001042673703),(2036,15436906537),(2037,563016477566214180),(2039,9335183031809378451618),(2040,139104932896956),(2041,8191178622027722653838),(2044,9445872513899338244253),(2048,125359358738473),(2049,100616992293026),(2051,74959046177398833338679416),(2052,1441220603456757777),(2053,123709756735703),(2054,126454038077464),(2056,1062975419832369284),(2057,153933305774097),(2058,71939794170728999500038312),(2061,138553902006396),(2063,114861382656092463096954956),(2064,14021164875011286925388),(2066,207266331000892),(2074,945858736420978835),(2075,127008962617540),(2076,77078282337941328869294242),(2077,1787965337627672585),(2079,126454307168284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730338 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c43d81a1196d 0x21bc226829882d3 0x24d44c38a4f0a4e 0x6643d487b1102a) (w 0x1f5c65b8617031e 0xd6c1de887102d2 0x21ec054887f1d42 0x8cc0678875002e)) (q (w 0x33e12d8a5a8153 0x345c16e842d07b5 0x67c3798e6302d3 0x21fc7778d1a8423) (w 0x5c43d85cd0467 0x34212dc5c310fa 0x21ec12d82959992 0x21ea12dc87d002e))) (q (q (w 0xa5643e8017052a 0x1eb431f8c4310fd 0xa642d286f08533 0xa5c3d5893d0c56) (w 0x15dc14a88bf0c2e 0x152405484eb04b6 0xa5643e801710f6 0x3954068825905b5)) (q (w 0x12042fd865f1dde 0xe9c1dc84091936 0x16b44c885590086 0x25f44ad8fc70ba2) (w 0x196c30b87ab0f52 0x2a4435883310ee 0x152414a85c310f6 0x173443f4299802e)))) (q (q (q (w 0x1bc214cc2990537 0x122407a82db81a2 0x328c2598f13102a 0x156c1d38043186a) (w 0x38cc27588330ab2 0x1eac4be80a90a92 0x21ec29182990c2e 0xa5614a85ad002e)) (q (w 0xd6c43e87ad10fd 0x5c43d85a50b5a 0x1b5214cc29510e2 0x2d6c80a80d11c0e) (w 0xa642ac855b0086 0x196c11942998a92 0x14ec2f2853c85bf 0x1fd2200c4a70366))) (q (q (w 0x1eac3558401022e 0x15e440a86170f66 0x5c43d80a909d6 0x45e14c829510e2) (w 0x1782200c6f91a61 0x15642ad83a70396 0x100443e440981de 0x45e14a8871022e)) (q (w 0x21fc6b686231ec9 0x185c3d4895b053e 0x21c400b887b10d2 0x34414c85c3052a) (w 0xb7c43d4295822e 0x34414c85c3002e 0xa6c14a887d022e 0x3bc26341178532))))) (q (q (q (q (w 0xa6625485a0852b 0x9214dc3311299 0x45c43a831715e2 0x3aac65d86b0804b) (w 0x156443485a5193e 0x372c43a854901a2 0x255c31583a7005e 0x25f449e83810806)) (q (w 0x185c3d987ab0e46 0x2a4435800510e2 0x94437810f0426 0x1146fe88708153) (w 0x2a421e41178426 0x43a012c0250426 0xcf40e140a99c36 0xd6c2e182328427))) (q (q (w 0x15e442d80d10de2 0x21ec56a85a5102a 0x7bc1d1423394a2 0x18346ba85a50abe) (w 0x271c0d68647074e 0x185c3d5893d15ce 0x2dc43f85090a52 0x3644de84a71dd6)) (q (w 0x205441985790466 0x294443d800510de 0x14760886e8467 0x134476c8a5110f6) (w 0x94119887d09ae 0xa7e528887b10b6 0x4a4097804906c1 0xa7c3fa89bd0326)))) (q (q (q (w 0x1ecc3d586cd12fa 0x21ec40a88770c2e 0x134476c842914a2 0x94119887d09ae) (w 0x27dc1e68cee8467 0xa7c310887a853f 0x9426c84d31db2 0xa7e28a886f0466)) (q (w 0x21ec0028fc710dd 0x9426c84d31db2 0xd8216fc87b19de 0x3642608317808e) (w 0xb7c119435b90ee 0x141c25283ce85bf 0x189c80f8ce68703 0x24f424083a91e46))) (q (q (w 0x29043ac878d12fa 0x11bc4a38d1f01ba 0x130c78543a38786 0x21bc1d188690bd6) (w 0x20cc43b80470702 0x3b64214854d10d6 0x21f453084d909a6 0x21d43fa802509b6)) (q (w 0x14e415f4381802e 0x136c43e8a6104f6 0xe0400b87f5004a 0x45c7778304857f) (w 0xafc43483a30402 0x445a9875f0e46 0x21ac43b886f08de 0x134c76c84290a9a)))))) (q (q (q (q (q (w 0x130400b887509b2 0x21f453082df0702 0x1fd4012823309b6 0x4616f8621053e) (w 0x76423883a91a21 0x1344a841178062 0x37ac191423394d6 0x185c16187b30f56)) (q (w 0x21ea14fc33f155e 0x21c431e80451992 0x16942ac42bf8022 0x24f45738647074e) (w 0x11443d86170f56 0x1524008863d10e2 0x131428f877685bf 0x137c0f78b371c66))) (q (q (w 0x1cfc81b855d04b6 0x1fd400880250c7a 0x80a12dc549057e 0x80e271803d0836) (w 0x179c16f833104b6 0x261c70287d70362 0x21ec15f86170f62 0x18f42718871008a)) (q (w 0x216c3fa8011004a 0x21c431e804510f6 0x3144484425b8022 0x256c4c3819f066e) (w 0x1ea43d8897d127a 0x1eb430b82690f56 0x15344358877016e 0x21c431e804510f6)))) (q (q (q (w 0x226a134c25b0022 0x1c14434828304f6 0x300429583db0422 0x24f44c38d1706b6) (w 0x1ec439a86cd12fa 0x113c22987b30f56 0x29840cf89ab0c2e 0x21ec12d826910fe)) (q (w 0x21dc31e84e3008a 0x942a6886b1066 0x21f2022c01110e2 0xf02108c0450a9e) (w 0x2da42d683530baa 0x21f431788330cf2 0x155c1a9425b808a 0x113433d8b690b5a))) (q (q (w 0x185c3d889870a5e 0x20540cc825b10f6 0x4443888330422 0x846022887d0c5e) (w 0x302412dc365181d 0x1f94295872f09d6 0x66407a833d1cd2 0x137416b8ed884d3)) (q (w 0x844134881509aa 0x21f40088871004a 0x846022810f10de 0x21ea134ce6b06c1) (w 0x135426e8ed9083e 0x43c437887d004a 0x11443e8af1008a 0xbb44ea83fa857f))))) (q (q (q (q (w 0x1cbc36384eb0532 0x2f7c731852b10d2 0x39a40e187e50bda 0x21dc00b8199067a) (w 0xa6640a80f510d6 0x1c0c24485ed022d 0x25f43f2898704c6 0x185c3d587b11556)) (q (w 0x205407a829910f6 0x15344358877057e 0x43c437801110e2 0x45e108887f008a) (w 0x39545bd8c031741 0x1ea44ad88770332 0x1c9c2fd83410c2e 0x120c23884890752))) (q (q (w 0x17b443b87ab12fa 0x21ec30b87b1130e 0x84443f801110e2 0x6640b0426390d6) (w 0x3022121c2430292 0x1b4c13182431caa 0x11c41d487250e4e 0x21dc241848908e6)) (q (w 0x1ecc36e873510d6 0x261c2f687ab12fa 0x4443886170f62 0x90e43d821110fe) (w 0x398a131c2f710d1 0x4443888150332 0xafe5fa8b7a8533 0xdb44eb8c9b0722)))) (q (q (q (w 0x98c14c8199012e 0x21dc40a824301b2 0x1c8c39a811710d6 0x261c3d4895b0f66) (w 0x4443886170f62 0x90e43d821110fe 0x29cc0b58cdf1775 0x40c050818b134a)) (q (w 0x381477f87d70882 0x56c30b87b1130e 0x21ec08b810f10de 0x3b64108801110e2) (w 0x9412184d509ba 0x216a0b5c04510fa 0x7bc128849b079a 0x110408183cf0eee))) (q (q (w 0xbbc087886f0966 0x1eac4be811706b6 0x185c3d889870bda 0x21fc008887110f6) (w 0x135426e8ed90422 0x11443e80250486 0x442f1816a8023 0x45c022887d0486)) (q (w 0x114578887c8023 0x359c4eb40118022 0x12242058f28804b 0x40e0f4810e808b) (w 0x45e216833f092d 0x1c4a0b5cac504a1 0xcfc6cb8ae70aaa 0x155c53741e9927a))))))) (q (q (q (q (q (q (w 0x90e06c82508423 0x21cc4b2858109fd 0x3a47aa40118022 0x22246aa426388de) (w 0x278c24386030bf6 0x135c4e842999692 0x1ebc00b8ecc85bf 0xc8e2c088fe85db)) (q (w 0xc8a1adc58b0225 0x44e08989b7002e 0x44a191c2331b71 0x15b44db411386b6) (w 0xd6e2da864b10ba 0xe062c78e250021 0x24dc4ad8f7d14d5 0x38dc087437386e6))) (q (q (w 0x1fc03c88c88747 0x32a40f843a98022 0x19ac34f43c1811e 0x3421fdce9f01a2) (w 0x162c4018e9f0fb2 0x107e34c80108803 0x1006200837f101d 0x10f608681110d1d)) (q (w 0x2cb471e804b0515 0x3cdc37186e9087a 0x10f600387868097 0x245a22fc12511c1) (w 0x80c0bd447194da 0x1b34355804a8407 0x12e30b87b30e46 0x185c2fd86a50f55)))) (q (q (q (w 0x1444e448f9aa6 0x1e9c66b4491913e 0xb0c0254497802a 0x115405683ee8097) (w 0x1b7c3a18f230346 0x265c72484f7091a 0xe341c58d731dea 0x1c6c39d87590f92)) (q (w 0x3dc07189ff0e5e 0x18944ac846f067e 0x2b65578a391c6e 0x69422387531345) (w 0x11563018af8888f 0x398c0358bc91415 0x1b2c4c3812f0252 0xec41d988808937))) (q (q (w 0x409430b43b398ea 0xa6607a8298894b 0x170c7ac881d18c9 0x334c31186310cba) (w 0x185c3d4895b11c2 0x2bc446e8689096e 0x399c2eb8352896f 0xa8c355897d0bea)) (q (w 0x185c4f687b30f56 0x136c272881f08ba 0xcc434485ad108e 0x12da260caf111ba) (w 0x3194231815d09d6 0x57666986311eb2 0x57225bc6890982 0x1f943d5415d8d12))))) (q (q (q (q (w 0x37641a9861701ea 0x207c22e81970fba 0x57426d84d709ca 0x2bc446e8847096e) (w 0x1f9435c415d8662 0x3a430b806d0f56 0x211c0d681af0ffe 0x207c272818f0662)) (q (w 0x57457888dd02de 0x3c0c41a8c6482df 0x6a43ff806d13b2 0x18c431981ad035e) (w 0x5740c7816f19a6 0x2bc446e8689108e 0x6b40d7876a80db 0x57640f8af111ba))) (q (q (w 0x6440b7c5690ffd 0xf423e4191903e 0x28415a82570182 0x25f473381911bb2) (w 0x185c3d987ab0d56 0x135c642884702ba 0x117426d881f0c0e 0x2da469884e513b2)) (q (w 0x2bc446e806d0d12 0x8ec060cadb00db 0x1ecc39a86b482bb 0x1ec44c387ab127a) (w 0x1eec6018c5e8323 0x2f7c39383f50462 0x1cd431281a10dea 0x261c3d4895b0f66)))) (q (q (q (w 0x42118c6170f62 0x11ac47142418482 0x11ae2c8858b0022 0x4223ec60f08fd) (w 0x184423f41e583ca 0x3f40de818888ff 0xeb422c89da896f 0x16041c089008983)) (q (w 0x15c23f849e898b 0xd14196447f827a 0x6ac0d287e91056 0x25ac1ad8994893f) (w 0x8ea1adc1db0cf6 0x131447b447f88fe 0x262262c4fd08fa 0x4424f82ad00e2))) (q (q (w 0x1de439a86b3098a 0x1fa40d084591c0a 0x23ac28e835b044e 0x1c611d847f094e) (w 0x28bc2b98cf30cd9 0xd6e3fb8c0a8133 0x238c47d83a31141 0x127e74d891488ff)) (q (w 0x4203dc07b0021 0xef461f423d847a 0x7dc72244c583ee 0x4542ba8577077a) (w 0x8bc2628304898f 0x45426386fd06ca 0x24d43d987230b9a 0x27144b444c58f52)))))) (q (q (q (q (q (w 0xaa438244d38ce2 0xff41c6839306d2 0x10d460b44df9bea 0x138e2fe8b0f1ada) (w 0xe3405f82870e2d 0x1ecc02487350d56 0x185c63b8ad713da 0x3192272c0e7067a)) (q (w 0x202a210c4bf0842 0x66401044bf8b0a 0x3f9440040218f4a 0x143f444fd90a2) (w 0x9ec5bb44ff8fba 0x1466237899e8a2b 0x24544db88dd1226 0x13fc04d89c110b6))) (q (q (w 0x3d8c06c87fb032e 0xbec1ea8515026e 0x63c13d8dd716f2 0xf5609087f3069e) (w 0x129c46480050eb9 0x4fc7b1810501fa 0x143d74515826e 0x31c20283d70eba)) (q (w 0x3f409983f907fe 0xbdc09087f3020a 0x31e0c783d50a2a 0x31c1eac5e705ed) (w 0x145678585ea818f 0x1f4c3ef81971041 0x1f401b83570d46 0x1fcc0c78105026e)))) (q (q (q (w 0x1e92294c0c70242 0x14640ed446b88d6 0x420edc92b11a6 0x2de447289b10b12) (w 0xf5417b80fd0042 0xf5629480c704f6 0x9ec5bc89b110b5 0x12a421d881e8a5b)) (q (w 0x33b4412852d1056 0x1f4c417802116f2 0x9ec06c85e701fa 0x66429480c7069e) (w 0x1452010c3d505ee 0x2d7a063c84703ba 0x23434b878100aa 0xc3c1ab8f0b0652))) (q (q (w 0x1442380c70bd6 0x63c27f846904f6 0x841fd819b0c2a 0x128c4618964818f) (w 0x3c2c0ee84c31f42 0x142c22086550bd6 0x1f7a063c27b018e 0x20021eac7d1033e)) (q (w 0x194a21dc19b0342 0x1a5c3d28bf916f2 0xd5c785832903ba 0x67c425827b0bd6) (w 0x31c21d83d507f6 0x27345cc40c78042 0xca404687a505ea 0x3c2c1ba810701fe))))) (q (q (q (q (w 0x17ac17b830f06ae 0xbd21bac27b1096 0x2345fc8b990e52 0x41c33483290986) (w 0xbdc18783571e16 0xdd40cf87f30bd6 0xf540ad818f04f6 0x1f821abc0210876)) (q (w 0x195478584c30b02 0x1fa400b85eb0fc6 0x200a1bac0c70336 0x3c2c00884c30b06) (w 0x201418786690416 0x202c00b85eb05ee 0x8413d83750fe6 0xd5a1bac0c702b6))) (q (q (w 0x23c5af44c394a2 0x3c2c17e88c11eae 0x11a442e809b078e 0x77434b88c889ff) (w 0x17ac1bd8f0b0652 0xdd4261885d09fe 0x31e0c780c706ae 0xd5e41581931015)) (q (w 0x84063810905ed 0xdd62c688228213 0xdd400844c381a2 0xd4c17a815f03d6) (w 0x130c10d43759026 0xeac42744c38022 0xadc23489f31046 0x24942e184350986)))) (q (q (q (w 0x256c1ba882d1a36 0x185c3d587a912fa 0x209c40d848b0f6a 0x204c785837b06ca) (w 0x6e441785eb117a 0x13f4428834f0326 0xfec0848021018e 0x294427e41098042)) (q (w 0x84063810906ae 0x31e1f984fa8043 0x4260a580ff02e9 0x12644ca8aa50841) (w 0x309c748896b0cf6 0xb7e34482de8373 0x2ea1a7c62f0e21 0x26940b2814d056a))) (q (q (w 0x1e5403b809b1c3e 0x20ec78981b11a0a 0x20c403b8bba82cb 0x6040bb817314de) (w 0x195a0c0c08f0362 0x163c45083759756 0x20ec2f3809f0782 0x106404d80bb001e)) (q (w 0x23c0d88b5f082a 0xac470f801100ee 0x26c05d8183029a 0x60404781b100ee) (w 0x20ec531851b1d92 0xb640a5879480ef 0x20ec03b883102e6 0x146c764808f0362)))))))) (q (q (q (q (q (q (q (w 0x1de7a6816514c6 0x1dc26e84d51d91 0x2ee3418d88813f 0x59642e80171f3d) (w 0xeec1cf81c90771 0x30bc5ef8c708303 0x5c2c4879e8307 0x122419882428363)) (q (w 0x2a220e4c97d15ce 0x5943be81811eea 0x1df40c08f750ef6 0x90e2c5877a82cb) (w 0x90c0c083a51301 0x160417642b18efa 0xffc1fc84050562 0xe944c0877b02ca))) (q (q (w 0x4aa158c77d0302 0x740b2412b803e 0xe7e284863682cb 0x43a1ddc43b07a9) (w 0x1a0c27043c194fa 0xd7e203835e87ab 0x43a1f9c959021d 0x1a0c44943fb9cb6)) (q (w 0x10562ca894e880f 0x314a20cc5971465 0x28e408744218b2a 0x93e00e824e8877) (w 0x22c2215c4f30855 0x13c0874135826a 0x12663128f30809f 0x23a20fcc1a703f1)))) (q (q (q (w 0x193c32644c38026 0xa6076802889c3 0x379a14cc3490531 0xadc00844fb81de) (w 0xae615c8010856f 0x420efc1df0021 0xaf4008415f82be 0xace1598010857b)) (q (w 0x4211ac2350021 0x20400840838106 0x1fe03f80108103 0x4203cc0790021) (w 0x81400841e383c6 0x81e1038010840b 0x42104c2090021 0x834008420f841e))) (q (q (w 0x7860f08010841b 0x420f3c1e70021 0x8e4008420b8416 0x8de11b80108473) (w 0x862008c23f0021 0x87c10d4219843e 0x7c610f81f08437 0x5e2043c21f010d)) (q (w 0x16543a8417981d2 0x2e847bf838c843f 0x13fe0f2855c847f 0xac41d281811992) (w 0x3c2c18645298b22 0xb8452d82c10f2a 0x189432087c30d56 0xac433f877f067e))))) (q (q (q (q (w 0x18642548f908a5b 0x169415884ff0a5a 0x15740e5855904f2 0x6041d285291192) (w 0xfe429482ed0b12 0x1dea13cc3ff080a 0x17f478243f98b02 0xffe2d287650c2e)) (q (w 0x1dea13cc2790485 0x72c1ff440589fe 0xe940c0855d0ab2 0x862121c2430562) (w 0x162c20243ff852e 0x90c2c883a50302 0x90c30f88c88487 0xf04649877e880b))) (q (q (w 0x101425487810786 0x5c3cf83d70f4a 0x15d2202c2431192 0xe942e689cb0742) (w 0x29b415843a18efe 0x2cca158c4050f42 0x10c42244405867e 0x13fc1fc44498336)) (q (w 0xac41d281810362 0x60646480170f3e 0x300c77041b18486 0xb2414684e28487) (w 0x6421d2c301060a 0x10b43d5893d01e6 0x3ce3d889870a5e 0xdb46b68e790749)))) (q (q (q (w 0x6d45c741918c4a 0xe9604582bd036b 0x3bda1fcc20d046d 0x8da10bc20b042e) (w 0x3e04271c2b903c2 0x2a8c2c880570a53 0x218410b8baf1ee6 0x85e430852880af)) (q (w 0xdc294cd370361 0x14a60408528806f 0x85c01b8db51f01 0x21845d78f730b22) (w 0x1ecc0138f70806f 0xcf430b84e518ee 0x82c0d8402781ce 0xde02b8036842f))) (q (q (w 0x64c0134057841a 0x14b6465890b09cb 0x2efa29bc2bd0ce9 0x1cc44be86c907d2) (w 0x52418e838d0e5e 0x10b420787250da6 0x3a4295852f0972 0x97c0248df287d3)) (q (w 0xe4c097831d050e 0x397c39a86cd071a 0x32c07483e90ef2 0x5221f4c8c7120e) (w 0x5c47e41498976 0xacc12b44bb920e 0x1f04772453d8572 0x14fe3aa89e30d56)))))) (q (q (q (q (q (w 0x9222a7c67b10a9 0x52432286d304d6 0x5840b185fb08e6 0xbc448983450906) (w 0x2454180836b06ce 0x241c42e84551ae2 0x1b1449b893d0dae 0x288c46e89cf1e22)) (q (w 0xd5c09486c712fa 0x52641581211e76 0x21a01dc03b03e1 0x183c4974087806a) (w 0x834188830f06ca 0x6c2124c95b126a 0x3ec0d8426b80f6 0x155610583108907))) (q (q (w 0x120a2afc083027d 0x120e09f813b19ca 0x16e453381e11ba1 0x165623d8b448aeb) (w 0xc3a0a8c1512069 0x5c466459d841a 0x16e61b28c3c8b43 0x14f22f0c2bd0481)) (q (w 0x178e187801105a6 0x17960e5860503c9 0x1c8c49e895b0321 0x6463d987ab0f52) (w 0x17f608281e304dd 0x238a300c20d0a51 0x76c41046098b42 0x8f20edc0d90bce)))) (q (q (q (w 0x4230cc2411f5a 0x189e188830f168e 0xc4431bc20504ad 0x190642189e105a6) (w 0x602322c2b90481 0x25ec4bc82d50416 0x87403d86448c97 0x8e2326c24b002e)) (q (w 0x1936326864f8572 0x2d12329c6150c96 0x16c4410855b0c1a 0x16841a688e307e6) (w 0x82c3d286450266 0x23bc312864d0c9e 0x168630f810f0ca6 0x6f412b82070301))) (q (q (w 0x212c0ed8189059a 0x2b408741db8c2a 0x19361029002815b 0x76c327c36d0159) (w 0x48424588e71166 0x212c2d0864d113e 0x76c64988ee83b7 0x60403d823c83b7)) (q (w 0x194e0ed8615096e 0x20a409a8edf11dd 0x52c11c82a30566 0x8f403d80830f4a) (w 0x43c4258fa71042 0x76c2d0861f08de 0x3c9c44f46538ca6 0x212c2d081db0ca6))))) (q (q (q (q (w 0x16860f0857c83b7 0x212c44f83111e16 0x602329c01711ca 0x62c0a5814d0146) (w 0x2b447740a3830e 0x13ac05183651dbe 0x3be43878935149e 0xb0c7d382e11042)) (q (w 0x239c42588b3067e 0x23941e186150242 0x2b6087846f002e 0x168405681e50af9) (w 0x76c0e5801711ca 0x194c2d0864c815b 0x212c0ed80ad113e 0x15f2056c01711ca))) (q (q (w 0x2b400b88e503ce 0x1914326823c8303 0x60405680811096 0x3c04081810c32) (w 0x23942c48017015a 0x1614475400f802e 0x7941a640ad801e 0x76e10687b48303)) (q (w 0x23b43ec80ad11ca 0x3c475848b1256 0x15f603d852885c3 0x3c475859105c1) (w 0x24ac3ec88ec85c3 0x168600788eb0916 0x98427b821f0c7d 0x1cd4459836d132e)))) (q (q (q (w 0xfec2a6893d0f66 0x1ea44ad86250f56 0x23b4170889f0c2e 0x122c00788eb1256) (w 0x39fc2d38418843f 0x9163128d6d048a 0x9846b68499182d 0x305a20cc36d0c4a)) (q (w 0x193627c862504c2 0x24c0d880a51c19 0x53c0a682570122 0x212c084817b02ea) (w 0x14c25681388213 0x14e539814b0362 0x5c41c184230129 0x8c0558053030e))) (q (q (w 0xfd437086a10346 0x29cc08487ad0b4e 0x258c0c88ba10232 0x3be42f3864d0506) (w 0x106419883451042 0x13ac27b84f9048a 0xdb44cb8d6d17b6 0x256c10f88e30b42)) (q (w 0x1ea439a8723127a 0x227c30b87b30f56 0x196c31280ad05c2 0x23b409088e71166) (w 0x3c475848b1256 0x23ac06c835080a7 0xbc4d34095801e 0x8342bb402f8062))))))) (q (q (q (q (q (q (w 0x2ae1068c888063 0x23ac055857d0021 0x3adc47140ab801e 0x23ac2c2858b11ca) (w 0x2b602988ef001e 0x23ac03d808108d5 0x12b2084c095001e 0x25409e800f0916)) (q (w 0x20840a58446812b 0x46470482ab2012 0x29ac596802d06ca 0x6c43ef833f0586) (w 0x1ec04080830212 0x1cd447388b3012a 0x1c8c0fb8bf10d56 0x24ac47686170f66))) (q (q (w 0x2b400788eb0916 0x111a016c0ab113e 0x4024410814d1dbe 0x212c30b87b30e6a) (w 0x24ac476805311de 0x1f7c245800f11d6 0x4d409d40958546 0x36476f823d034a)) (q (w 0x5347f584930396 0x1aac80488210cda 0x227c30b87b30e6a 0x23b402988ef1856) (w 0x122c00788eb1256 0xacc04a87df0546 0xae4425853d057a 0x3c4758591005a)))) (q (q (q (w 0x3174762890c801f 0x57c28a402d8552 0x1e465940539096 0x2ae313823c812b) (w 0x2b618582930471 0x2e7a084c07f0bc1 0x155a08cc36f0b8e 0xd3c3288353082e)) (q (w 0x59209ac62f0b66 0x9020a6c0130032 0x81c02a825702be 0x5961048f4880ab) (w 0x5400d801f0361 0x6e26b84d1002b 0x156457188351be1 0x334c19286070a7a))) (q (q (w 0x16b431e814d1352 0x5c628388c4803f 0x2b8a0d1c20106c1 0x794270821f9532) (w 0x7c2122c63d029a 0x16b416d42ab8086 0x16c415c85f885b7 0x552185cfcf05c3)) (q (w 0x7942b0415588ba 0x308c1399038869f 0xd404243518b9a 0x7b41da8baa806b) (w 0x15411c40858b7a 0x118c2db85f480ab 0xdbe0f08db483db 0xe0e2dd81e10ab5))))) (q (q (q (q (w 0xed603d80810561 0xbda20cc15f05e9 0x41410b442381fa 0x41621182f70f6a) (w 0x106210bc20b0f69 0x3c46942f385e6 0xff61fe83f48833 0x1a8a211c1e9053d)) (q (w 0x35f4339444782be 0xbc60e382f088d7 0xbc47a683550371 0x6e60e3867b0956) (w 0x27e40c809f0fb5 0x6640d082d7183e 0x157c3ee43558cf6 0x63c30a8355095a))) (q (q (w 0x113418543558342 0x39a404b852f09d6 0x6e46ca8e01207e 0x25840e381250cf6) (w 0x33247b941b99586 0x2b0c08281b9038f 0x4941aa41b992c2 0x2b0c08281b9038e)) (q (w 0x368400a410592c2 0x9bc1d381f48373 0xd3a0e3c1e50f6e 0x520fac5a5074e) (w 0x3fe426a8365154a 0x3c44694903f0aa2 0x19ec092862f0d56 0x25846ca83311abe)))) (q (q (q (w 0xc2c17885688617 0xbc64b08121024a 0x36456a81f50911 0xbc47b98cc9038e) (w 0x1ecc3d5897d12c2 0x52082c1050c2e 0xb5c14781c7826a 0x53631e814d0cf6)) (q (w 0x7d60cf80210ff1 0x15b476f85df0ced 0x13fc1a7838f0c0e 0x36410142f18a3a) (w 0xf457384890662 0x2e92101c97d074e 0x3014734809709d6 0x3fe420b903f05c2))) (q (q (w 0x357c6ca82d7002a 0x37344b0862f0cf6 0x43c420828f0cb6 0x25e4b08cc91ee6) (w 0x104c143831d0829 0xe341c9816104be 0x40fc39a86dd02c6 0x364194814115aa)) (q (w 0x2b40c08331040a 0x162c010827b083e 0x942185c96103ca 0x1274308860d1b82) (w 0x32dc27580f30662 0x80c178431d8c2e 0x1eac18e818f09fa 0x3dcc18583ed0c2e)))))) (q (q (q (q (q (w 0x79432d8dcd029a 0x258430a84b3012e 0xc762c288fe829b 0xc2e32d8dcd0615) (w 0xbfc16083e70391 0x1c141b58391050a 0x345c297842d07b6 0x1c8c39a8cb718a2)) (q (w 0x1ec44c3897d0f66 0x24f45ff8c0118b2 0x2b0c75686170f56 0x53418e8f730616) (w 0x25842c5809703ca 0x25e30a81050966 0x15412080810361 0x179c35187850566))) (q (q (w 0x1652082c1e5096e 0x32220a6c3b50266 0x14b44164097812e 0x1a1c41242ff901a) (w 0xc762c288d08617 0x1a0c44c83e50029 0xf6e050801486ab 0x1dd400a845d1895)) (q (w 0x6c21f2c68303ca 0x4e00e80130032 0x1a0c009824d0ad9 0x1b40894019812e) (w 0x25c00c831c803b 0x25e223866c8033 0x4042089c02f0911 0x18ac450424d8b62)))) (q (q (q (w 0xcac00a431d83d2 0x1912195c1ab13be 0x183c0b5441382be 0x5ae2b0855b074e) (w 0x148432344178b4a 0x22ac446882c888f 0x12ae1f688ed1216 0x2192268c0610481)) (q (w 0x185c25287ab074e 0x90226bc345094b 0x17430c45158566 0xcc420b405d847a) (w 0xf343068f88882f 0x67c447452d9d62 0x1d3a2abc97d01de 0x106440040238046))) (q (q (w 0x83430080aa8afb 0x168a2cac549144a 0x217c6af45a1894e 0x61c04287828b47) (w 0x277c0d28a8b002a 0xd94610882d187a 0x1c8c3558a6b1e22 0x196c45586170f66)) (q (w 0x3f1c78f80131992 0x8340fb854902ca 0x21600c85a31d6e 0x2034403829f0ff1) (w 0x3adc10685a3010a 0x21624580190a9a 0x2ef214fc20d1bed 0x17345d785bb8cf6))))) (q (q (q (q (w 0x3a1c21145bd8032 0x171e30b87ab127a 0x16f42e3829f1171 0x122c00c85cd010a) (w 0x19ec6198a3e810b 0x355a2dec65b1156 0x17342de820d1286 0x3a942ab88ec8b7b)) (q (w 0x1b3449e89870b76 0x1ecc3d587b10096 0xbe4011861707da 0x29b42e685630b7a) (w 0x185404281210966 0x2b6a011c0190026 0x6408788170b46 0x22e42e6829e810b))) (q (q (w 0xa7e04280191992 0x16647cc8deb04d9 0x1443d987ab0b16 0x3fac07180f708de) (w 0x171c17c82c30c2e 0x29b414f81bb155e 0x8e0118085067e 0x3ac4028c4630029)) (q (w 0x14246a5860706a2 0x7b2042ccbf0d06 0x19bc433839f0572 0x173410685770c0e) (w 0x129456d41ed8d06 0x205c19f8feb0396 0x4c0428005003a 0x21400281ed113a)))) (q (q (q (w 0x7600980190046 0x15742d283a7091d 0x8e2a481e50ab6 0x19ec09a87c50029) (w 0x15c455413585ae 0x95c166818880af 0x11dc0f281651b82 0x22e20f6c0130a92)) (q (w 0x2b417a429f8046 0x34dc10b83a103c6 0x15c14f827b041a 0x4c32d85cd026a) (w 0x59a14fc01d0032 0x2bc5d0439f859a 0xfd439382151d8a 0x1b3417c83ed08a2))) (q (q (w 0x2be0cf86170f66 0x69c04682b70189 0x2be22b80ae842b 0x152423b81650cd9) (w 0xbe43a284ab175e 0x320215bc5cd026a 0x3ca1d0c1650c0e 0x4cc65b826f0662)) (q (w 0x20c0408e210fa6 0x95c0af841300aa 0x1cf41d0853d012e 0xbe41f6851d0a5a) (w 0x16e204bc5cd0c2e 0xae41598af71516 0x339c2d285f30546 0x1134275842d0cce))))))))) (q (q (q (q (q (q (q (q (w 0x67c3798cb718a2 0x173417c83ed0cb6 0x261c4be87b30e6a 0x1eac49e8ebf0f62) (w 0x25c4f440f38c2e 0x4d424580f30046 0x7400982b70b9a 0x23b204bc019053e)) (q (w 0x742e681350046 0x42079c0130032 0x1112099c2b30412 0x355a04bc09701e6) (w 0xa7e13d80f3841a 0x7400986b7102d 0x22e215bc019012e 0x6400e8023053e))) (q (q (w 0x21642974451856e 0xbe41f683e707ba 0x25f42018957075e 0x185c3d587b1130e) (w 0x74228802315b6 0xade15b8019012e 0x227c5b284eb0989 0x234c2be8617053e)) (q (w 0x7400c8097056e 0x83c03c805e812f 0x22bc0e3405f87a6 0x5dc22341c78d06) (w 0x1cd449e84d3031e 0x169400287b30f56 0x185c34184630bde 0x3acc13f83270642)))) (q (q (q (w 0xd442f7853d0b82 0x54231896904e6 0x71c40b81ed0faa 0x173465f8683010a) (w 0x25c00e80190026 0x25e28485a0803b 0x25d464b853d1505 0x32fc2e685110e7a)) (q (w 0x164400e41778d06 0xb9444b8488803b 0x1eac4be87b30d56 0x9fe0718f84838f) (w 0xa7e0838b9104a1 0x2aea15bc153114d 0x53c0fc42e5859a 0x19ec60f43e78a2e))) (q (q (w 0x239406888e2888f 0x1052228c5870b1a 0x215c32344118822 0xffa247c93d15ce) (w 0x2c721ffceb71e3e 0x1042255c62b067e 0x24f46cb8ae71802 0x17541a94411867e)) (q (w 0x5b209acd95026a 0xbe41f6869d1482 0x18d42898c3c82db 0xffc37885af002a) (w 0x27b2262c5cd1f8e 0xac2269c2a90686 0x26c0a580c500fa 0x61c0498467056a))))) (q (q (q (q (w 0xcac55a818b05fa 0x1f40dc4093834e 0x207400a40c58986 0x61e2e68683197e) (w 0x8da037c06f0e11 0x23c29b41b983ca 0x1bf40b28a8a8563 0xad600985cd187a)) (q (w 0x3a7a042c0130109 0x399c41744c3944a 0x1eac4be87b30d56 0x178c69b83b48a27) (w 0x40413c4517841a 0x30c411882428a5b 0x36841ed80c28463 0x20c15e83db834e))) (q (q (w 0x165c6b6803e8a6f 0x118400a45578b36 0xf6e15e8da107b6 0x1de45580770fb5) (w 0xb6409b80fb04f1 0x6c22ccc0130106 0xc3416a83b51c8e 0x16643f145558aaa)) (q (w 0x34022ccc20d0416 0x1dc04180a115fe 0x56c45587db013e 0xd84023827880ef) (w 0x4c06c80fb0202 0x27c28d80768203 0x14b203bc15b1156 0x1a4a04fc01301f6)))) (q (q (q (w 0xa5435d8489005e 0xb0c0dd82331a8a 0x165445a40fb84fe 0x7474d88ad101e) (w 0x9fe2ba801484f3 0x2ac09b820b013d 0x4dc0238528813f 0x327403b859904d2)) (q (w 0x16147318e050202 0x25f4245803f003a 0x26ac08b84f5034a 0x261c29587ab127a) (w 0x185c3d987350f62 0x9fa023c2790376 0x332454880371c22 0x8347e3854918c2))) (q (q (w 0x12cc3fc8e9f13d2 0x4c2918615008e 0x11e18e8076806f 0x27c040814d0905) (w 0x68430b87ab008e 0xde01b818f003a 0x33247c083831019 0x27a40098549041a)) (q (w 0xde01b87f91d3e 0x16b41c181651ba1 0x11cc1f5404790be 0x1aac4be8029023e) (w 0x31dc3d987ab0092 0x67c30b873715ae 0xa601b80ef0916 0x40fc40c85950fdd)))))) (q (q (q (q (q (w 0x1aac4be8e6717ce 0xde30b87b30f56 0x1de2d685490811 0x2f9c81f86ab12fa) (w 0x1cdc01387b30f56 0x67c53682ff0c2e 0x122c01f80370242 0x11c48b40278052)) (q (w 0x3a6c45a84230a92 0x1eac00e848b121e 0xa600980270c2e 0x122c014836d01f5) (w 0x25f43d986ab0e46 0xa601386170f56 0x5b4373858b1e6d 0x67c6998b350222))) (q (q (w 0x1aac366802901de 0xa601386170f66 0xa430b801d0a25 0x20b42f28990806f) (w 0x3c4412a8be7207e 0x11e30b87b30d56 0x2ce40e385ad1ee5 0x1eac4b0903f01ea)) (q (w 0x122c0238036813f 0x23ca01bc0270052 0x2f9c4468bbf0aa6 0x12a023c2f907da) (w 0x2bcc023854d0226 0x27c2b1803701de 0x1eac355897d0052 0xb0c30b83ed0f66)))) (q (q (q (w 0x3fca013c02705f2 0x118405083c70a36 0xfd2014c013034e 0x13bc229852509be) (w 0x2c6c01d8374806f 0x195c0bd8607007a 0x29bc418817a8077 0x341c6308a25007a)) (q (w 0x32400985b30a92 0x11e42f89910b5a 0xc4412c82d30c6d 0x3b7c051409f861a) (w 0x22e009808b011a 0x184051c1a707b5 0xe344d082948157 0x298c1ed40c986da))) (q (q (w 0x63c0d087e90106 0x4bc05587e881f7 0xe9c4f740aba026 0x252c50182e911ee) (w 0x1cbc080c9cf01de 0x6942aa4113871a 0x4c28b411786ca 0x113c2e28d9e829b)) (q (w 0x3ec40541c789ea 0x14dc3f440fb833e 0x70a134c44d08b2 0x39dc00a40c98192) (w 0x17e42f886070bae 0x9e61448c168387 0x6644eb849b0e65 0xa262d685f284ff))))) (q (q (q (q (w 0xb4e39a86ab15dd 0x4c1b2809f1ca9 0x7842b78560813f 0x400a17fc2b90b62) (w 0xb640d8431d8026 0xd640f84375844e 0x16b4683803b0086 0x6942c788f71322)) (q (w 0x156201dc0d91226 0x334c3038ae30556 0x10e80086850b5a 0x2c220f8c1e7046d) (w 0x16d447186510c0e 0x10e34280430b1e 0xc441c182050639 0x3cb400a42ab9766))) (q (q (w 0x1a2428581a90a06 0x23dc669863106b3 0x1fa21f5c6890b1e 0x1026405843f0ffa) (w 0x94c48081651fb5 0x1b1c08083310b02 0xfac00f88f70812 0x94e009880b0d12)) (q (w 0xf5434185030029 0x402c02841a98352 0x142c4fb853b0ae2 0xac2028c1b3094e) (w 0x5c400a42b18106 0x5c6344854113ce 0x5c21eac2a30711 0x157a1f5c4a70a16)))) (q (q (q (w 0xa3c00a41b7836e 0x2ee05d86d108c6 0x70e66985ad0385 0x2f60ab83d90179) (w 0xf6618e82050621 0x108e22789711221 0x4b681d8bc90259 0x2f1a239ccd911ed)) (q (w 0x58a1d7c3af00d6 0x114c22c87010112 0x296427784f50dba 0x378431281590f86) (w 0x82c18740898692 0x3d1c22c8b0682b3 0xd1c37f430f8fd2 0x25f406643398672))) (q (q (w 0x58a066c7711cbe 0x1c5436d816107d2 0xcf40cf81491e22 0x526405882b01ce) (w 0x30242958e631cb1 0x273c3998779017e 0x67c36386cb0d9a 0x32c36c40bf867a)) (q (w 0x124035811f058e 0x67c05f8d8f025e 0x96a035c0e7067a 0x14ac089891509d6) (w 0x231c483848b00d6 0x244c19e8a29033e 0x202c415814914da 0x114c1fe406b91d6))))))) (q (q (q (q (q (q (w 0x299429785ed050a 0x1de434a89fb071a 0x1b3449b895b0e66 0xdb40cf86c50d96) (w 0x2fc53180aa817f 0x3bc0cf88c7120e 0x842055ca6d1226 0x1ebc2d989d308ce)) (q (w 0x19ec16b862f14c6 0xc3c48980ab122a 0x23ac0cf80ef14da 0xe9c21340ab8026) (w 0x1ebc030808f178a 0x69c01483db18f6 0x29b418789131522 0x23ac0cf84b301de))) (q (q (w 0x202c03580ab1152 0x113c01b89148053 0x1de4198852f1b2a 0x1b3447b87e50e66) (w 0x163c36186c70d96 0x3bc46389070f36 0x202c5368913033e 0x95a014c02911d6)) (q (w 0x4c537406b8026 0x32e00983288157 0xd4a089c01313c1 0x4c5d6411f8026) (w 0x58e00985728293 0x2a108c0131ba1 0x4c785400b8026 0x96e009866c84af)))) (q (q (q (w 0x3e02142c0131e5d 0x4c7f742c78026 0xca600985be861f 0x328a17ec01305f9) (w 0x4c76f43478026 0xa4e00982928693 0xbea1a9c0132071 0x4c3a742fb8026)) (q (w 0xff6009840687d3 0x7e2203c0130ad9 0x4c27041f98026 0x2660098098884f) (w 0x412227c0131a69 0x4c2a741058026 0x137e009853c8907 0xbc202ac01300a9))) (q (q (w 0x4c1a842f18026 0x2b600980ac86a3 0x5da270c0130c81 0x4c1f341778026) (w 0x4d6009813487cf 0x1fa2009c0130125 0x117421f85f9057a 0x7c0808fc50d8e)) (q (w 0x202c01486890b5a 0x40653689128127 0x20ac19e880b0126 0x72c1fc8c828127) (w 0x3c4417482bd1152 0x2f1435580611e8e 0x39c68683ad0eaa 0x24c47b833d1016))))) (q (q (q (q (w 0x7a049c82b06ae 0x40426d83f98d12 0x144e049880b0052 0x3bc1d68bc30811) (w 0x23dc08080291016 0x24e40580930a26 0xcf43cd87e50d8d 0x24c415835701ce)) (q (w 0x136c12940939016 0x202c08080930052 0x24e514852e8053 0xb0c06f80f10019) (w 0x15840f08406801b 0x275c48a867b0b5a 0xe9c19e87e50e5e 0x278c54988f70912))) (q (q (w 0x20ac07a8f110e2a 0x39e16185e881bf 0x37e073858901bd 0x1c8c355800d0925) (w 0x2e5450d87c30402 0x36161833d06da 0xfac7e281ad16b9 0xa4078c4a70d12)) (q (w 0xa8c1d684728203 0x118c2368389090e 0x139c5c48365032e 0x1da405d846b0fd2) (w 0x24542848683109a 0x278c0808913001a 0x122c07a8f110e2a 0x129c4158121118e)))) (q (q (q (w 0xa448080df11d6 0x2042ee83b8801b 0xae40f082410ac2 0x16b4155837b04ae) (w 0x17b439780368177 0x28a43f280930a56 0xde07a8199067a 0x24e48080bb03e5)) (q (w 0xb9c132802b0111 0xdc0498913028a 0xcf44638907122a 0x22a422380f50332) (w 0x20ac4758029001a 0x2262bc89128057 0x3c4015c82b0056 0x79c2ae40bb8052))) (q (q (w 0x38540d8860d1b4e 0x129c28383cf1ac2 0x6b40858cca81bf 0x1b740b081430a16) (w 0x129c19e8b950f86 0x3d43f481970052 0x55446740f19056 0x14243418ac7012e)) (q (w 0x2ec48980f1122a 0x129c00688a9036e 0x2452006c0290056 0x25a204bc48b0192) (w 0x151c1ad836507aa 0xcf404b867b0b9a 0x20ac47581990056 0x53445440e781ce)))))) (q (q (q (q (q (w 0x39e015802901ce 0x241c46380371229 0xde07388eb1056 0xac01b85a318d1) (w 0xae415808901ce 0x244c6508fc507d5 0x1f0c50f8b9503ee 0x3c4438786ab126e)) (q (w 0x21445489150586 0xcf4014800d029a 0x222006c02b1056 0x3f1201bc82b0176) (w 0xa401583eb1d82 0x72c66b4089806e 0xa6450a88f7074e 0x402c3d780f50b1e))) (q (q (w 0x20ac19e86251d82 0x34014802b094e 0x360448913006e 0xdc00680851229) (w 0x55c4d2400d8056 0xae23d814b0946 0x241c06c83171bd1 0x24444b785ec806f)) (q (w 0x2fbc3e387ae8113 0x71c14a81a28177 0x22a2073c36d0d2a 0x1c8c4be80e70126) (w 0x9a429787790ee2 0x241c24580fb14c6 0xa400689151202 0x4dc01583b48127)))) (q (q (q (w 0x2634492803709d6 0x1ee43df811712b6 0x9545ca80891152 0x24c489833f0c4a) (w 0x34090848b034a 0x16240148901122a 0xca43d740379202 0xb5c33d8a630b92)) (q (w 0x1c4c0f4826c8113 0x1de43b885511bd6 0x2abc07b82c3067e 0x2f0404a80bc8127) (w 0x2ad426f83db0116 0x36409b40958a3a 0x1fa47028771107e 0x224489833f012a))) (q (q (w 0x147455a802b076a 0xa401b800d034a 0x89c16c88c88057 0xae6a0802a806f) (w 0x25638981cd091d 0x4e405ec0d9155d 0x385404483b51226 0xa40d2851d156a)) (q (w 0xac4754089801a 0xf3c6f4813a8057 0x6cc0288f4b0a0e 0x340158029094e) (w 0x2fd40268db88057 0x256c1c88d73143e 0x1de43b787350e46 0xcec19982690a5e))))) (q (q (q (q (w 0x3ec04b8a63009b 0x24541b682551226 0x3409089070916 0x53445482c30ac6) (w 0x3812078c0290056 0x12421e40938126 0x1cec18283ef0b26 0xedc101854d0e36)) (q (w 0x1c6c14a4049874e 0x12207acaaf03d2 0x3adc2b083bd03ee 0x2f0413e8275089a) (w 0xf6c375821511ee 0xcac1b280f50106 0x24c3f482b10116 0x1ac4898aaf01b2))) (q (q (w 0x2ad41d08c0b09be 0x69407885cd0a3a 0x48448388c70916 0x22a44758563001a) (w 0x126014802b029a 0x24e0f4862b11ed 0x2a4407d804d012d 0x24541b682551226)) (q (w 0x3409089070916 0x53445482c30ac6 0x124044802b0052 0xec244404991d6) (w 0x341c30283a70eaa 0x16b445481cb122a 0x217c02389910b46 0xac090848b11ee)))) (q (q (q (w 0x3431e81a50092 0x163c024403b8052 0x1ab201dc03b008f 0x245401b851d07fe) (w 0x69401582f9077e 0xfba026c029001a 0xef41d3844d0456 0x24a425185610bf2)) (q (w 0xbf423c814f0b62 0x2261518bef0f5e 0xa8c04485af1ac5 0xbf4275865c8113) (w 0x17e42f782bb0b86 0xd9405d85af08ce 0x189434680890956 0x1cec7e381a50cb6))) (q (q (w 0x134454862b0f92 0x36419f832d0fd2 0xa400688eb155e 0x4a044c02b1226) (w 0x245428e801386fe 0x1fa402688a90112 0x2abc19688f701b2 0xec489833f008e)) (q (w 0x124475800d0052 0x27dc1e68f4a8077 0xac006802900a2 0x194066400d8076) (w 0x1b344be80e7025e 0x14bc3bc87710e46 0x2a9a014c19f0c92 0xcf40c9802b8fca)))))))) (q (q (q (q (q (q (w 0xb2c68c403b81de 0x11e0d689f716b2 0x19943f788510425 0x15842ee86be8093) (w 0xae42d881e10482 0x133c120404d8496 0xcc47f840518472 0x241420280c91206)) (q (w 0x278c5904065802e 0x1f9438a86c70ee2 0x226077819f1266 0x2f640e382dd1c7d) (w 0x3bc1b680bf0052 0xfb40cf89171216 0xcc47f8833f05f2 0xa60cf80650112))) (q (q (w 0x5c5368af11205 0x13412b83d880cb 0x29b400b88ab0113 0x25e245802915e2) (w 0x2bc405dca6d12bd 0x11847084097812e 0xacc0e183bb0bf2 0x16b419880ab0192)) (q (w 0x203453186851fe2 0x200424582550092 0x2243fc40498c42 0x5c04b880f0092) (w 0x67c45d89488093 0x3bc015408980e6 0x1cc0cf8ff10662 0x1624044402b8092)))) (q (q (q (w 0xa401f802b08e2 0xa602480170916 0x175c21f8d390bdd 0x13543f280150d8e) (w 0x10c19880ab09ba 0x20843428ff10b5a 0x2ec31080730076 0x12431080290c16)) (q (w 0xa600b8049201a 0x2bc40328a6d16fd 0x1604402402b8052 0xac01dc803002e) (w 0x34649800d0052 0x5c34580468053 0xa2015c3770952 0x350a006c00d169a))) (q (q (w 0x152401840299eae 0x10e4db89128063 0x12603080a31e8d 0x10a032c3a90145) (w 0x226006880b14da 0x29a04bc00d0085 0x140c1aa40a786f6 0xb1a055c68306fe)) (q (w 0x26d448a40bb841a 0x32604184c8817f 0xdb404b8cdd0205 0x3446e891509e6) (w 0x3361e183c0812f 0x2aba03ec07d200d 0x2fc1e083c51ca2 0x3446e8097021e))))) (q (q (q (q (w 0xcfc0214097922a 0xca021c00d012e 0x2a446e403388c2 0x19142704097801a) (w 0x192c270808103be 0x6640df893e8153 0x2abc06c8de4817f 0x3c604180a281cf)) (q (w 0x398c7358e270a55 0x24c3ac87711dea 0x241c463846f155e 0x26dc489800d11ba) (w 0x43a049c8a9001a 0x224049818f01ce 0x24e291800d11ba 0x24c02180a90111))) (q (q (w 0xaa40e884108153 0x167c13b8771050e 0x43c19f852b0ec2 0x39c275801281cf) (w 0xcfc054832d0fd2 0x23740218089021e 0x24c04b882b001a 0x2a540e8853e8027)) (q (w 0x86c81b88f70153 0xb540b98d570836 0x11bc09c807d0296 0x32bc19f8de9095a) (w 0x23c233891303f6 0x277c19580f10906 0x63c0d087e906fe 0x25c41580930026)))) (q (q (q (w 0x237402185230112 0x36ec2b04013801a 0x138c0f085b1043a 0x2ad403581f30087) (w 0x34f40bb89011df2 0x245434185110a06 0x231c04481210c9e 0x20ac00988eb120e)) (q (w 0x237445482c31f4a 0xa842fb4093801a 0x2ad40c2853309be 0x1ec041814b1e26) (w 0x20ac77c8093076a 0x1a0c28882c31f4a 0x224090864f122a 0x23ac4548907118e))) (q (q (w 0x24e00688dd0026 0x24c6b781551e95 0x245441586830a22 0x231c4db864f1f4a) (w 0x22409088dd120e 0xb0c006801311d6 0x7840f940939152 0xc4412b82b9046e)) (q (w 0x20ac09b8de90416 0x4c31283f31df2 0x24c0a68901021e 0x39e00688dd0112) (w 0x3c648a86831dad 0x24c00988eb01ce 0x95c25e81f281cf 0x37a406b860d061a)))))) (q (q (q (q (w 0xfcc77c882b0296 0x1ec08780130c4a 0xed40a6890105aa 0x2374044809301ce) (w 0x1dd412640d7801a 0x23ac06b80f081cf 0x552049c0930026 0x2c2c26c8f4b1eae)) (q (w 0x193c48a40d78366 0x2240908907118e 0x3c600688dd1152 0x14440d48cbf1a81) (w 0x174c139844e81eb 0x35c07a8f4b0a66 0x3e9441580f10d06 0x237445482c3136e))) (q (q (w 0x23ac0498089001a 0x2f408740d78026 0x24a05ec00d11ba 0x170c5cf40f19a82) (w 0x25e04b882a81eb 0x1f404682bb0369 0xbf203ecf1305fa 0x3d2c7ab80a1078e)) (q (w 0xa4c0bd408d89b2 0x2f42f982eb04e2 0x25c0d9874b0b62 0x23ac22e83f70112) (w 0xa1407885cf0026 0x6cc078854918c2 0x22400988eb012e 0x266c5cf40bd81ae)))) (q (q (w 0x16c27440fb8716 0x170c07d83650316 0x23dc2a480bd166e 0xab4078833f0b1e) (w 0x6cc4db89130fd2 0x23ac0498097001a 0x16e04489150026 0x2cdc2e18a55194d)) (w 0x143c2c788f70a92 0x3c4312833f09d6 0x24c00689b71226 0x2f648a801311d6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,15100485719),(3,1842008535035191302),(4,138551150108828),(5,127008694263961),(6,14429388853),(7,123155570753623),(8,96768164429864),(9,136347495702581),(10,14631420108),(11,2040039),(12,140203168571432),(13,139103322218702),(14,2089081),(15,9445872502354197839912),(16,12281348129),(17,8523427155096078024744),(18,38386973747392539651186713),(19,968340446848131112),(20,614086269680442223555658260600),(21,136904298913945),(22,122112945239815046927032358),(23,1387146622072692741),(24,1071983720276615208),(25,62569438229367236443996305),(26,684629066641383558),(27,74959193782878270278213752),(29,136904499724312),(30,1613965),(31,7181353014),(33,569521636601539196848650125352),(34,841883855432506189052977029140),(35,77379738971039950998003865),(36,74961444303654261075681289),(37,2454424132035447047184275103490052),(38,1144040764558647336),(39,38387305919405099762229280),(40,8486322025807276703784),(41,8264965594469840093224),(42,6862981519123384008744),(43,9298199412841378136104),(45,76775940130509585751408693),(46,8486398590298805567528),(47,1040449721154461736),(49,10330424401798520537095),(50,74961444303668561774051368),(52,314474552821451142266691592217),(53,12483674284),(54,1139536614907363414),(55,163422896224259110650868023305),(56,5172628524015820398903995317010484),(59,102770059001130599619928089),(60,79723788034088),(61,84121834545192),(62,5030594721826793066512028064161912),(63,79723788017704),(64,84121834528808),(65,84122371432488),(66,140203236532439),(67,684629066171596841),(68,136349643374645),(69,77077212075463598702436472),(70,5030594721524118889752251277123704),(73,136347495342120),(74,126043946487515685046362153),(75,136349911810101),(76,77076695566629534834950196),(78,14020678531881599213679),(79,14905793440115228925992),(81,981871040161447976),(83,1013423727894192288),(84,4612140927073756028969),(85,1148541614937268381),(86,6973693516461695598632),(87,2454434034649952526325730565627921),(88,1148541614735728785),(89,1261038133911388167),(90,125358687879268),(91,69827377963068),(92,1148544913942167758),(93,127005875339304),(94,1144050659760209973),(95,4612122919274128392221),(96,1139534415145148502),(98,5172554243986944112202939708252212),(99,12913153249393488019533),(100,42207532655818064223487422742563790888),(101,103915527053364),(102,69825901371479),(103,11363464595622852960301),(104,127008962437172),(105,1720444885033271351),(107,136351656640565),(111,8449622213886525775912),(115,9445764386822592692356),(117,1026944425064693846),(120,136354877866037),(121,1148544910854864936),(122,1720506457818898494),(124,1026944424730042468),(126,84122639949876),(127,86321663205428),(130,1031410636598706216),(131,86321663090740),(132,90169685352488),(135,1015895),(137,140200551833772),(140,1720444885033345071),(141,26296756257484226867380228),(143,139100905914420),(146,2072663),(149,119860929085644),(150,983009018435182895615164170244),(153,127005338173480),(154,1148557008570081332),(160,237502900699156),(162,4611956251999162499084),(163,8194885793540530644027615652159513),(164,1153061707238981804),(166,1040432129504616488),(168,945858736622305427),(169,103915459944500),(172,100617260425256),(174,1139534415145410646),(175,95118829191208),(177,1148515222295814196),(178,127008761045032),(179,103366039732276),(180,34714232386977731496108413591340099454198194896921),(181,12544848945541253726260),(182,122414069849541883390377988),(183,1031441968183803928),(184,9335065933273747882199),(187,140203236532264),(188,871612556682229075378530656281),(192,1031424929914322984),(193,4259921471595942850919671855619228376039260192),(195,1148544913942257870),(196,97867541938228),(198,14610298719827592052753),(200,113945944534679557234941974),(206,53327991832593),(216,9798992004),(220,8449401510561984184360),(221,548888),(222,12013690932),(224,224307217989731),(226,139102583455768),(228,15385386288375780638772),(231,369324309858295813),(234,436893148883689492),(235,767592648014341266779396300853),(236,10773348923201055662084),(237,127005874356264),(238,95118292983860),(241,90718635196456),(242,125905154768936),(243,125905155432488),(244,229256563826741),(245,125905692565556),(246,127008961364008),(247,125905155432500),(248,8449401510561984847912),(250,684600473298567201),(252,77077212061951150754242612),(253,936832844864520327),(257,126039814862752870242164861),(258,100617059360808),(259,96218475716648),(260,127005338427432),(261,100616522227752),(262,127005875298344),(263,127004801294376),(264,9335115471767049961629),(267,100614374064168),(268,819750800901324841),(271,1153060608197230756),(272,77682302390743850795761800),(273,421971238626584755520611908643265645445126),(279,13909236883231651323929),(280,285875567684741415975649976492502192913634206738087968),(281,1396149973036736519),(282,97317853143080),(284,96768164659240),(285,117658012811350),(286,91270472073256),(287,6490670686697011066948464404537366),(288,96768030212136),(289,7748194942241065057763209997778960),(290,633901773121809521683376537640),(291,141303955308668),(292,124830114095201073207369768),(295,77077212075463598836686900),(296,846774597487591476),(299,12819292332),(301,1148513574035103796),(304,14020966716627682312237),(305,47832447033369),(307,114859316629765052390809620),(309,689131016531509288),(311,103365100077108),(313,140753461969069),(316,4095636594410358448172),(317,12282388532),(319,2576128492270977010578282833453076),(322,8191178623127905370269),(324,1139541562978074800),(325,767611684168060962188527058950),(327,140202431152343),(329,12819341489),(333,175934545338430),(334,14094843766013774299198),(335,66497856856305024539598900),(345,11879702568),(346,9408879931164336685096),(347,8449410521610939695156),(348,11879686184),(350,11879456808),(351,8195039359761725852348295013605405),(354,169328750534676),(358,12550823988),(359,103916399468596),(360,139100906020916),(361,15975704617827302613017),(365,1139541563112464436),(366,15090697696477651927065),(367,139103322087612),(368,1153047412648288296),(370,1017933926738911284),(374,981897982155620454),(375,139100905775156),(376,9408870920117192917032),(377,1139511322648936488),(378,103366375276596),(379,12282134580),(381,123709488218265),(383,125906699264040),(385,140204511600830),(387,136904231796888),(388,117655798063190),(389,1139537164662259740),(391,1139548709937668268),(396,71947041444919403689405532169012740118),(398,12282347692),(399,126941712344346214680379418),(401,421967749321867146498696024031951474458663),(407,563005485268705312),(412,14610384314609596538926),(419,1040453574210543748),(420,17114325164),(421,307041168527758110209454997532),(422,100616321007668),(423,1062975419294580776),(424,9445881521648483180752),(425,9408970011955728621740),(427,1116978479696379937),(428,9335065932174102028445),(430,623988277066311086771828523061),(431,8302030241950000717958),(432,1531282152656896006),(433,1144052860663226554),(439,127008962355240),(440,1720444884026351671),(441,15237582629110666403887),(442,707149264070000785),(444,8782597832933994600581943831822361),(446,124807187562548),(448,1040455773166035045),(449,1139536614974136360),(455,125907236134964),(458,216060880781411),(459,3579091736498885025817),(460,1540300898059345987),(461,11437445230550092996630),(462,22817562677),(463,103366643712052),(464,1148544913472086056),(465,69825498636343),(466,8301741978034516303912),(468,9150242665829321605160),(469,229256563826765),(471,53328260308997),(473,11601851323299759088776049118810009800381716176916),(476,13691822212),(480,69825498636358),(483,7674624745370176069774),(484,12618036870511105556559),(485,3800421137435417001991),(491,16711950489),(495,4686017983609290563604),(497,37385341706248),(498,77077470622648143599534120),(499,9408825852231861542964),(500,1148544913069760644),(502,1491011),(504,124805576818740),(506,15053020595190753755202),(508,1139536614907412520),(509,229256362385485),(510,1148541614467506348),(511,9408879935012694573097),(512,7047480478460130828312),(513,22817726532),(515,140754602877100),(521,95116883034152),(522,4021840609816753848364),(523,12544817384604431786036),(524,123159664861280),(526,139654687867004),(527,1031427681042202664),(528,32946918338680239438708780),(529,38387896242242555669504032),(530,14093884498192760496175),(531,9335047911177784369204),(533,129661980104098593867243541),(535,9408965495159814340742),(536,1441220603255398417),(537,5838905369),(540,22817685581),(541,69824827482167),(543,153935184863249),(544,118208037281844),(546,125359358943328),(548,1000352270494192435406259298321),(549,8781663611061588770958),(552,8264965570280584282153),(554,229701174859841556),(557,262472305868950137102397882384),(559,139654957023358),(562,8302034751047588880529),(570,436899197472735254),(571,127008962355252),(574,124807187431476),(575,9371972933317009637463),(583,15386223936464317022252),(584,963870383936372790),(586,136354475016233),(587,1031444175261040773),(588,14094753694022233456687),(589,8701468188776658283868982085885972),(591,139654621610110),(594,1031414483010920508),(602,1139542110049198132),(603,90170222338100),(605,8053940326),(607,136349643235352),(608,454916890826014737),(609,68312241732420547231293464),(610,77077544427637188082434089),(611,846844687403910876642362712089),(613,124259176767643),(614,9372081020809457844379),(616,96768029425673),(617,563016476895027232),(619,1031414483010920477),(623,12483698728),(626,4464589483685653487641),(637,93694924139367856106283014),(638,123155772538913),(639,1031448572635545640),(641,1153045214564819101),(642,1153045214363517085),(650,96218274398248),(652,572025877991497748),(655,968358592548855860),(656,963856090553565245),(664,1013428127752831137),(666,12282380351),(668,1031422181739896884),(671,1535796196437041188),(677,15436906723),(683,210015244607574),(692,1031441972680376372),(701,972865490711109684),(702,123159664394264),(703,3791548654988893375957387316899260300429295636),(718,127005875388456),(724,2576128491667288904560509953884204),(725,1639370194458083372),(733,140204713033943),(741,1648378493358686254),(748,9445881510652964102334),(749,1031424930250530868),(750,9371981930071911170222),(755,86321931657268),(757,12752183348),(758,193522570109007),(766,846760851511083048),(767,63473212974266446591045718230008610878),(770,130870905833618138468745240),(772,136904500314208),(773,1008889885857587221),(780,8486322019207656554536),(782,139104932864215),(784,16711950551),(788,9408839381174766108724),(789,229263543345205),(790,4685968444562810036279),(796,208915733127276),(797,391843406902698009),(805,1148518519152771112),(812,104465886920755),(819,311992929939422362203222278210),(820,5608481308422950846488),(840,12987660880249826844704),(841,1769950938648330244),(842,1396185707164639270),(843,103364630306868),(845,1751958533056086060),(846,1823994134176776196),(851,1387138925356941337),(852,1139500876215558196),(853,3547445),(862,3252503),(864,3318039),(868,3449113),(869,3514649),(870,3547417),(871,3186971),(878,3547421),(882,3252517),(886,3252519),(887,139098758209588),(888,8781713155606768435252),(889,193520556703769),(890,1585320400316006417),(891,3481897),(893,8818115676067049373728),(895,1783483730447679532),(908,1013396238089912372),(910,208923115102330),(913,3547447),(915,14942340130748496445506),(917,125909249400884),(922,3547457),(926,140203706269883),(928,36574101571839555914793001),(930,138546787024920),(931,8301958157414907936913),(932,3318111),(933,127008962633926),(939,563003285104361501),(941,3210048754887929675801),(945,6896281737547621384237903067496468),(947,572025877656272925),(950,1153045214564941969),(954,1153047412446986404),(962,842263300809064500),(969,153933305790481),(972,16711860348),(973,1261030437799796756),(974,1860053722890649650),(977,1441220603456757785),(982,69827377963116),(986,12282282036),(987,1031432077814431796),(990,4686035996358532849689),(1001,85771571437601),(1004,69827377963061),(1011,572025875844169757),(1013,114860939934234693262360653),(1016,563017030140674077),(1021,1117016417008582684),(1028,563017030409273404),(1032,4685909895567288541209),(1035,16913186940),(1050,139103322087600),(1051,136904500232278),(1052,139102583193686),(1054,3456754351945318668136057155427783325559963652),(1055,229256563490836),(1058,1031427679767928884),(1060,262463237855234218180017823750),(1064,85772108308513),(1065,14093884495994609393686),(1071,139103724937437),(1073,279245718563242001),(1078,544988887064698905),(1084,15237402456538739040278),(1089,2576140869556192473976843096408108),(1091,572010484828733460),(1093,4686036011202611175479),(1094,36573917189971610389684249),(1098,1144038014772559993),(1100,140202833731774),(1114,139653278580857),(1116,125356540370998),(1120,104465886683271),(1127,126457663250599),(1133,186923755388948),(1146,309517049676330112222436499502),(1151,139103657705574),(1164,1540287703718486098),(1170,1720444885033271358),(1171,188022797295638),(1177,1387141674270367769),(1178,3383639),(1179,3383607),(1182,3416445),(1184,3210102794234831904775),(1195,22817726484),(1197,3383679),(1198,3137917),(1199,138555176222816),(1200,15436906617),(1201,11437553349376742924335),(1214,3416405),(1215,2892117),(1217,15090972416054921527321),(1219,3514721),(1220,2892097),(1222,3449173),(1224,139103724937380),(1225,1126024165750956215),(1230,1035953273654157408),(1231,572025877655953428),(1238,262470492037476332793191841836),(1243,139104865665144),(1245,544965795038658580),(1249,113949781466451338357882935),(1252,7969700589106596290695),(1265,3514709),(1266,139653412798505),(1267,1139534415481471191),(1268,125354527105048),(1277,1720444883154198590),(1282,1819512527466643500),(1292,819740904289386517),(1294,8412152194057900466201),(1295,1396185707164614694),(1296,572025876314030112),(1306,17114800344),(1307,3449175),(1312,1823994134646661126),(1313,3137847),(1314,563017030140936221),(1315,55011880739633654970171446),(1319,188022797295686),(1320,2040033),(1321,391843406902665236),(1323,4612235510914549776416),(1324,4612235510913610252320),(1325,1387141674270367780),(1327,136349642727448),(1329,139102919516317),(1330,1441221703438303264),(1334,8389042201),(1336,4686022487209387999264),(1341,127008962560166),(1343,1026940575633997924),(1351,1139535514053419196),(1352,14698610903),(1354,22817841234),(1357,209463743324185),(1358,8449626689444714094714),(1364,1724912745834659862),(1367,8389042196),(1369,136901412487222),(1380,68726724911124),(1383,1878069772278186061),(1385,5679337159514505195038023350485017),(1389,125358687854678),(1393,139103590695076),(1395,229256563556412),(1400,2072825),(1403,1441205211233648665),(1405,115460939060763134205345854),(1407,9371945888629166178446),(1417,226505905651744),(1419,10330424401798990340103),(1423,2287666498711490560008),(1427,207266465685557),(1428,115457101795687044351639596),(1433,572025876179771424),(1434,84629271732816998652125189),(1435,1071983720075542734),(1446,16711868569),(1447,972869339471618183),(1448,139104932782233),(1449,1540287703248683030),(1456,118757994471557),(1461,22818234450),(1462,127008760733831),(1469,1819512527667970077),(1481,1139540462862303355),(1482,208915733127228),(1483,8781650092566125265041),(1487,1720444885033402430),(1488,66524614623264),(1491,1135033560404377661),(1492,93701196901639459355156502),(1495,138553766936697),(1499,124830113842996195069714457),(1500,1139534415682314385),(1506,306262368525123592),(1508,14647012062339038109700),(1509,1270064574820999191),(1510,10330361346456203501573),(1514,7674638256168252850309),(1515,4686035998008270110752),(1516,572010485097414688),(1518,1396149973036507155),(1519,1585336894333083680),(1523,125354795540508),(1530,14094708658021262041135),(1533,3137817),(1534,138553901154345),(1535,25502392427),(1536,25502392379),(1537,1720444884831576111),(1539,22817841243),(1540,1441205211233746973),(1542,1139534415682830481),(1545,1396146124343336982),(1547,4095636594410358423596),(1556,210015244501051),(1558,175934544527392),(1559,115465402853049207104331808),(1560,1441221708136013856),(1570,14093884496543492988990),(1576,114860497212376374477168672),(1582,1819512527466668073),(1588,136354743648297),(1593,22817759300),(1598,1139540462862303419),(1601,136354877866085),(1602,1153060608197230779),(1609,2089209),(1613,122408425186410819356295234),(1616,127008023109798),(1627,66526963810336),(1635,3456759802610970293228846808983953707041439748),(1636,125902470979637),(1642,14611532850166615097376),(1653,118757524643976),(1654,118757524643975),(1661,12282380463),(1662,56631627595863),(1663,129757876101284),(1667,129757876101316),(1668,127008962543725),(1675,1711543788650209312),(1677,572025880273862718),(1681,2454434025279744289544588295872534),(1682,115457101791187840623108118),(1684,1387141674270367764),(1686,436886549196644374),(1687,1585320400517308441),(1694,140754602934447),(1695,208915598884909),(1696,136354877866025),(1698,767606847874518221259964350482),(1699,9335065933273747423377),(1701,1153061709118496990),(1706,169328347856925),(1716,11806488217656794357777),(1717,572025875844038685),(1718,1720444884832075831),(1720,1396185707164614678),(1725,14314894102872073764880),(1728,1441185969645789209),(1736,1441221703773904944),(1737,1400686560898859058),(1739,208915598770229),(1740,11437553330685045284889),(1745,2576128491667288936085707345477676),(1749,8302025743848535490655),(1760,125909249327253),(1769,208915733127221),(1780,9150292209824074612856),(1781,1878069767647412269),(1782,122113314174696520581120029),(1786,1441221702901375008),(1791,15237573608719084118071),(1793,14093884498193632993367),(1794,23623114769),(1800,9335047910074916995096),(1801,122113314174699270299787296),(1811,119687567288493311217205314),(1812,1648378493358686257),(1814,1585320401457242144),(1815,1441176622521909277),(1817,130857387704455),(1818,1153061709118447799),(1821,175934678728736),(1824,13691822229),(1835,1711437685778645052),(1839,194065949990917),(1841,193520556679200),(1842,15301812327),(1845,1787965339506745350),(1850,186923755429908),(1852,1711436586065633325),(1853,186923755389005),(1855,208915598770235),(1857,93695846661227923003334678),(1858,520014102812356786808349774545902649942038),(1860,1387164214124453908),(1869,139653412798585),(1872,140203236565190),(1875,9335079443514820132892),(1883,140203236565158),(1888,1040455223410811033),(1891,27985223762),(1893,1135026966690889852),(1904,32038674262801896899411984),(1927,7010550964266418249873),(1932,2576175536713622981926657091674158),(1935,140203236565127),(1936,1842008533156143110),(1937,3911115110478472429574),(1948,1860056473280561207),(1949,1116978479696379925),(1950,1144000077460652053),(1953,7674638256168252833927),(1955,1116971880478351369),(1956,127008761045158),(1957,9150598491985956544632),(1958,139102583701558),(1963,1117016417612955768),(1967,1148554259388268664),(1977,138553901154425),(1980,572010484828921881),(2008,139653278580839),(2016,53171269930239331421684263434072408068),(2019,127008962699471),(2027,1153060606586519697),(2035,127001042673703),(2036,15436906537),(2040,139104932896956),(2053,123709756735703),(2061,138553902006396),(2064,14021164875011286925388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730338 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca424083690b51 0x263412c84990716 0x11bc142873512b6 0x29c3e187b90f7e) (w 0x16c7a58b950852 0x231c3f482ad017a 0x237419f8093120e 0x6cc4db89130c4a)) (q (w 0x23ac04b8915001a 0x158c04480d70026 0x5fc1e3405b81e2 0x7ec6f4874706ba) (w 0x35c03e8f57011e 0x22404b81b3136e 0x23ac02d8469001a 0x16c234808d0026))) (q (q (w 0x4c47580970366 0x2aa02dc08901ae 0x35c04b805b0a22 0x1ffa009c01311d6) (w 0x2bc446f405b8476 0x1d422983ee80fb 0x38142768e271e46 0x1d643b889190792)) (q (w 0x1a4c357846f0e76 0x7a46f5848e80eb 0x1c735878f00ea 0xcfc23782c30796) (w 0x1d607b80e314da 0x3812044c4f50845 0x29b403e408d9312 0x23e2198013001a)))) (q (q (q (w 0x351a049cc931209 0x25e3f088e31d4e 0x22642e982730225 0xf0c03a8aae814f) (w 0x4c00b8905121e 0x16c1d1810f0376 0x4c649800d011e 0x4c00b89e480eb)) (q (w 0x34047805b0746 0x1d345d4879c8157 0x149c20184eb091a 0x2f623783e107ba) (w 0x10e41f782290a7d 0x13c471385251e46 0x384c05e8a4f09da 0x1c6c39d87590ee2))) (q (q (w 0x19fc04a81c10e5e 0x1a74003833f0156 0x39ac3c581cf01c6 0x25040dd810f155e) (w 0x16c23782c300ea 0x5c47e800d011e 0xcfc05485890026 0x16c087846f00ea)) (q (w 0x322003c00d011e 0x1f8c18e8257057a 0x2414027818f0342 0x16c0dd8c93009a) (w 0x228c47e8523001a 0x23c00b8805000e 0x1894049404f8026 0x5c02788f11012))))) (q (q (q (q (w 0x43c19f801308de 0x13e006808f00b6 0x156430782570619 0x2b9c6cb83a70b4a) (w 0x134087833f127a 0xf0c1e088ad002e 0x34047805b009e 0x32203ac013000e)) (q (w 0xc7412b82bd0356 0x1d43b88e050fda 0x5c47d88ad009a 0x16c02783c30782) (w 0x148c0478007060e 0x4c6498013001a 0x249a027c04f0b02 0x1d6427983c10236))) (q (q (w 0x23c4649862b120a 0x2a40038013002e 0x3dc071846f067e 0x23c02d810f155e) (w 0x13a003c04f001a 0x15f2003c0070b12 0x34047800714a2 0x362c880078026)) (q (w 0x1a009c8ff1205 0x17ec46d404f89ca 0x239401388d680eb 0x298c1ac408f800e) (w 0x25600e89048127 0xc2a054c01d1159 0x3dcc45d808f009e 0x1dc471404f800e)))) (q (q (q (w 0x1dc46a408f91da 0x162c047802711be 0x1eac4be87b30d56 0x1de02780070c2e) (w 0x7e344885f003d 0xcf40c7819b012d 0x12c4998b3501d6 0x185c3d986ab0d9a)) (q (w 0x52047c523000e 0xaf45dc8fd70a02 0xb4c21f88230fc2 0x23c45c820d1942) (w 0x162c0608689003e 0x25f41ce87b30d9a 0x23e00386170f56 0x1ac1b983150445))) (q (q (w 0xcc424282ff0bf6 0x1a9c059802f03a6 0x1ea42c5804b1266 0x1ecc35586cd0e46) (w 0x185c3d5897d073a 0x59402b80ef000e 0x1dc0478baf0a92 0x245a017c007009e)) (q (w 0x9c477404b803a 0x1c025801d08be 0x7400f88b4809f 0x1c04a804f0096) (w 0x165c79c803e809f 0x185c01787a90b36 0x22aa017c007009e 0x1c8c1b78d990176)))))) (q (q (q (q (q (w 0x122c00986170f66 0xbc0928baf000e 0x131c455404f800e 0x17345d785490062) (w 0x1c8c3d48935122e 0x122c00986170f66 0xbc092804f000e 0x1052017c0070b22)) (q (w 0x380c47340318b16 0xe64459404f8b2e 0x1de00e88ee80af 0x22aa017ca6d005d) (w 0x1614017408f9e9a 0x38b4393402f800e 0x25e7318bdf1936 0xc000811d0515))) (q (q (w 0x1af437286ed03b2 0x203431283730672 0x1c8c35589911a52 0x26ec3d987a90396) (w 0x203c40288070c2e 0x1fe41618007003a 0x26444064001805e 0x66404b40038396)) (q (w 0x100432c82e2812f 0x1ecc3558007067e 0x6c423d89928157 0xe0c0f3830f00d6) (w 0x130c055880d1322 0x162c30b8001041a 0x1c4f4854902ca 0x601788050ffe)))) (q (q (q (w 0xba413380031005 0x1eac355893d1d12 0x185c19d802f0f66 0x7440788050002) (w 0x3642000c007005e 0x182a001c33b019e 0x1ffc4028027003e 0x1c01789e90002)) (q (w 0x43ec880c8003 0xbc003801d101e 0x494593880c8003 0x1c0008617005e) (w 0x400e880e8003 0x1c2c28007005e 0x176405383fe8003 0xbe34180b908ba))) (q (q (w 0x600385910001 0x29e1b683230d29 0x2bea055c01d11f5 0x1a540eb81f709d6) (w 0x256c3d9872306da 0x95c18940b38f52 0x2f608788d88177 0x20ba060c01d08bd)) (q (w 0x53400040c9803a 0x35e0038961019f 0x239446b80df05f5 0x33e00080d7019e) (w 0x1da06bc7d911c1 0x57446f40df8fb2 0x1f6445a40e38832 0x1bea075c007003a))))) (q (q (q (q (w 0x150c2f782a3031e 0x118c2d9883509d6 0x3b0400d801502e2 0x2ebc34489e706da) (w 0x22e400084a701d6 0x2b6c00e88b5019e 0x3ae0038445000e 0x2582077c7d9000d)) (q (w 0x352a075c00701d6 0x7406b40f186a2 0x35e000800701c6 0x35c06f800b0001) (w 0x118c6d540df800e 0xd7c2e180150cc6 0x20b42bb900b0366 0xf4c34a8d5503ee))) (q (q (w 0x2cc39186ab12b6 0xb0c30b87b30f52 0x7c02588ab06da 0x129c00385491f8e) (w 0x217c32b401f8002 0x1aac3198a5b0662 0x26443d9806b0396 0x185c0b285ad0706)) (q (w 0x37c00f889f11da 0x33c003854901ae 0x279c023401f81d6 0x3bc48186890097) (w 0x239404a88d7094e 0x7e0008007003e 0x61c22e850d01e1 0x1400340b38d06)))) (q (q (q (w 0x3e00f8001001e 0x11bc3158a9508fd 0x25f417c801d0a46 0x33e00386170f56) (w 0x740678b2711c1 0x1c2b1800f0c2e 0xdcc03a88d4819f 0xb140e580a71322)) (q (w 0x270c11984fb0c0a 0x2f422f836d0006 0x409080cf102e 0x1c8c39a87a9003a) (w 0x1eac4be87b30d56 0x1c2b1800f0c2e 0x1c2b1800f004e 0x205c66488b48007))) (q (q (w 0x3bc003801d08be 0x1d40a6808e80eb 0x3c01380030002 0x127a000c0070ac6) (w 0x24f430a80191ba6 0x1c00086170f56 0x1c2c280128007 0x35b2000c0010006)) (q (w 0x9c00040038ad6 0x161400f400f800e 0x42458007001e 0x1e050801a8003) (w 0x2007c3cd0255 0x1f245cf4001801a 0x40688d40801b 0x7e00082e48033))))))) (q (q (q (q (q (q (w 0xacc10380790371 0xb4464240278002 0x40b740758002 0x16941be855a814f) (w 0x1c742f940bd8662 0x10dc217862306a6 0x3a8478f83ff0b9a 0x33e00084770172)) (q (w 0x984622823115ed 0xbe41f6836d033e 0x1eac49e87b30e6a 0x189430b87a912b6) (w 0xe3473188f481af 0x1ccc3bc811913f6 0x1b1436586cd12b6 0x1082044c6250112))) (q (q (w 0xa4c46040df881a 0x3ae1058239047a 0x5aa077c4410361 0x21441c640f18002) (w 0x16b4078833105de 0x105c31c40f78002 0x19a422681d481f7 0x6c425a80fd0512)) (q (w 0x10415980550472 0xe9c08f82d101b2 0x2b8c1a7837d07e2 0x40600081e50b5a) (w 0x183425184eb14ad 0x59c0c483311b82 0xaf426f87d3059a 0x7b403d824100ba)))) (q (q (q (w 0x4312810503ca 0x6c404086188207 0x42e26b882e8103 0x7b40408103122a) (w 0x40f28105096e 0x1eb405e84a48207 0x794081880b101e 0x405381010e8a)) (q (w 0x1dc406c883e817b 0x1fa41668e050312 0x1ec12082bd09be 0x20ac1a281ed0102) (w 0x744058105096e 0x7940808745017a 0x3ec5ca40bd8002 0x31f403540fb8002))) (q (q (w 0x40e2628d408203 0x4062e8811f0201 0xdc3f4808d1ad1 0x1fc441585e70882) (w 0xde000836d0c4a 0x1d1401b81031229 0x405e85911152 0xb6c23b8100806f)) (q (w 0x16b42c4890110be 0x405e8591006e 0x1a3404e8d1a806f 0x23600085230e8a) (w 0x1d141018d090c71 0x276000893d0a46 0x2f401b859111b9 0x1d04205829c806f))))) (q (q (q (q (w 0xcd429784f51936 0x37d42958ded1c5e 0xdb442887ef071a 0x25f43d98735100e) (w 0x261c3d4895b0f56 0x174410841018f62 0x27470885ad05b6 0x161c4028fc708ee)) (q (w 0x35a43e88101034e 0x185c3d987ab0e6a 0x1fe43ff801d101e 0x2f41f680371016) (w 0x145408f40378002 0x2b8c040837d00f6 0x40f284b71322 0x222c3128a46813b))) (q (q (w 0x2743a2810b09e6 0xdc00e81e5020a 0x43a05ec5910002 0x2f43fc880f1116) (w 0x381205ec037003a 0x4f43f48b6b12fe 0x7b4040807b19da 0x148c0f284b7095a)) (q (w 0xdc245846f1016 0xada080c001017a 0x40e000872b0c1e 0xadc12d83491e1d) (w 0x3140d881bd0296 0x179c0b183e71392 0x33a062c001034a 0x38144808771127a)))) (q (q (q (w 0xe8c48a810f0b12 0xca067c48b1152 0x3c7c10c829107ee 0x423b8eb70172) (w 0x1fa40d580c51a82 0x148c08084ad019e 0x22a41d189151016 0xce05e80370916)) (q (w 0xde1288a8f1c81 0xd2c1b885c30d21 0x97444680d70d1a 0xe3407b82a312c6) (w 0x148c1b68a650aae 0x7940cf801d0242 0x25f43d987230e6a 0x261c3d4895b0f56))) (q (q (w 0x2e600086170f62 0x7942d682ef01e1 0x31440b440bd8002 0x2f448b86f30a56) (w 0x2e4487888d0192 0x1b344be893d130e 0x1ecc3d587b10e6a 0x67c00e854d0c2e)) (q (w 0x2f450c80448173 0x14ac29788ab09ea 0x25f449e898701f6 0x1ecc3d587b10d9a) (w 0x2e445280a90c2e 0xcc090819f07da 0x1ec2054c00103ca 0x22b41ef86170856)))))) (q (q (q (q (q (w 0x2e600e886d114a 0xcc05c85910151 0x7f46178e288153 0x3174016831b06e2) (w 0xdb42ab8a65071a 0xaba05cc797033e 0x1140578a410e1a 0x44465b852f09ea)) (q (w 0x8fc1c6896304ba 0xdb42ab8a6517be 0x1b343918735033e 0x256c3d5897d0f66) (w 0x185c3d889870f52 0x14bc27780de815f 0x2b4a062cc2f0a56 0x1c740b540c997be))) (q (q (w 0x33e000897d127a 0x2fd412184571105 0x1f2453286f31ada 0x33c397871b0ee2) (w 0xd0c5eb8bd909ea 0x2ccc1b68331066e 0x431281e5033e 0x9bc1be8a9c81af)) (q (w 0x35e48380d681bf 0x26600081a70131 0x2640d3824f0751 0x11342758e050fd2) (w 0x35c48a86f30a56 0x19da07bc001033e 0x3d7c12d83490baa 0xbfc0b586230b5e)))) (q (q (q (w 0x1e3c2478331019e 0x25f449e8d1705ba 0x1de43b887350d9a 0x7942a6819f01ee) (w 0x33e00080d7122a 0x2b8c1a7860f006d 0x33c48985ad05de 0x18fa01bc00103ca)) (q (w 0x1de43e187cf018a 0x1894599834306f2 0x406f40c5833e 0x300468b8146819f) (w 0x1b3449e8b1702da 0x1de43b88e5f0e6a 0x22c7a140d7833e 0x5f4314408b834e))) (q (q (w 0x7e45ea853903ba 0x93c04580870362 0x1fa40b18099034e 0x14ac22684eb1c0a) (w 0x31448a80d70de6 0x4840cf89070a9a 0x2a445483ed006e 0x2e2043c0010066)) (q (w 0x1b2c49b895b0e66 0x398c0648c9b0d8a 0x22e0cf852b0bda 0x2c5c0b682250059) (w 0x1cd439186cd14ca 0x245404587791cbe 0x43c48988dd026a 0xdc483819f010e))))) (q (q (q (q (w 0x2a401983ed1152 0x24f4810402d8002 0x326c064878d0d8e 0x17b4312852b1cc6) (w 0x2f2422a8d70806f 0xcd45328bf50dfe 0x1ccc39087cd0682 0x241c1d7849b04fe)) (q (w 0x4d446e4087832a 0x266000810f1226 0x97c086879b00dd 0x1e8c094812f06d6) (w 0x51439786c71812 0x245404c8345107e 0x20ac79d8195010e 0xcc09083ed005a))) (q (q (w 0x1d12016c0a91152 0xce016800115e2 0xb3457f81310311 0x90411e84df00b2) (w 0x187c05f807b09d6 0x41425b882f0102 0x2d342b483c303ca 0xb400b8c93120a)) (q (w 0xe8c48285890002 0x15a401980171926 0x166000802d169a 0x16445180cd1159) (w 0x5c5a685691926 0x3ba02cc001005a 0x4240288009004e 0x261c70287d1057a)))) (q (q (q (w 0x33c1988b950f82 0xe8c02d862503ca 0xb400b86150ff2 0x20142c480010c7a) (w 0xcc02c802d002e 0x9c649880e804f 0xe7a013c02d00b2 0x1eda019c001059e)) (q (w 0x9040d881070072 0x110401984df00aa 0x9ba02ac00103ca 0x9fc1988059908a) (w 0x242c02a882d01d2 0x79430d8af1048e 0x1be000810f00fa 0x1ccc41389870115))) (q (q (w 0xcc458f838d01d2 0xdb45fe8ff105de 0x1cc0cf810f002e 0x4d45fe40878002) (w 0x1f400b8087083a 0x2acc000806f021e 0x1be016802707da 0x3145ff895d0aad)) (q (w 0xcc406740879ef2 0x4ba045c6251666 0x1fb436682bd09a2 0x3cf41a2819d0282) (w 0x12bc0458055105e 0x148c0f28c930c3e 0x266000819f0242 0x21e2a6808713c9)))))))) (q (q (q (q (q (q (q (w 0xd943978c2d04a1 0x2f1433981c901b2 0x1cac1d386070c1e 0x101c28e81eb071e) (w 0x21c51a867f095e 0x148c0cf809900e6 0xfb40008121002e 0x21e016802700de)) (q (w 0x116402882bd0fb5 0xcc402a8a590012 0x22b42578625019e 0x5c0f28c930c3e) (w 0x4291802d0c7a 0x21c451819f0b12 0x484016801700de 0x398c0644027804e))) (q (q (w 0x1cc439986c9130e 0x402c402d833e 0x1be00081e500b3 0x1d403585d105b5) (w 0x423b87450d12 0x6c22e8244810f 0x274400868907f2 0x54a04cc001004e)) (q (w 0x40b3409d8002 0x2e600081888153 0x17aa05fc00103b9 0x412840c58002) (w 0x336000826e8193 0x9ea067c00101f9 0x416640d78002 0x3be00082d081bf)))) (q (q (q (w 0x7ba07bc00103d5 0x417740fd8002 0x42600082f48203 0x32a085c00105ed) (w 0x41a640cb8002 0x44e000811e821b 0xd2a08bc0010881 0x450e411b8002)) (q (w 0x47e000851e823b 0x15ea094c0010a71 0x42ed412b8002 0x4d600086688263) (w 0x1a5a09cc00104b5 0x4354413b8002 0x50e00086ee827b 0x3420a3c0010e31))) (q (q (w 0x437840d18002 0x53600087b48297 0x11da0a9c0010e89 0x407f41558002) (w 0x55e00085e681ff 0x1e12083c001020d 0x4213415d8002 0x59e000838e82c7)) (q (w 0x7920b4c00109fd 0x423e416b8002 0x5be00081e282db 0x82038c00100e1) (w 0x40af40218002 0x5c600084b682bf 0xf92082c0010209 0x416d41738002))))) (q (q (q (q (w 0x5f6000841e82f7 0x17f20bfc0010301 0x417941818002 0x6260008412830f) (w 0xbc2029c00100a5 0x41a741958002 0x68e0008216832f 0x7d2011c0010045)) (q (w 0x422841a98002 0x6de00081ec836b 0x76a0dcc001053d 0x2640a940018002) (w 0x1a24253804a8133 0x38c5a88563092a 0x2640a98027021e 0x7143108a5e8097))) (q (q (w 0x54c013804b1002 0x1294475404b8132 0x2660b5857d169a 0x2d3c6e0860d0a61) (w 0x1ec11e805d094e 0x1760b581710102 0x1428c83031229 0xf5c02e80a70ff6)) (q (w 0xc8419280d90132 0x37c05480b90662 0x20403d824109be 0x158c013810502e2) (w 0x188425f405d82d6 0x12c02e80271002 0x14528880a80f7 0x174400807b0ffe)))) (q (q (q (w 0x12e2c4804b004e 0x174432f81131725 0x16b40bd885f0b86 0x7c141806a80bb) (w 0x16bc73f8015182e 0x170c21a814b0b4a 0x189468d80d304c2 0x24f44ad805d02a6)) (q (w 0x1ecc3d587a90e6a 0x23ac03b861706da 0x5c2a481551f8e 0x12c01388e50afa) (w 0x279c043804680bb 0x11e0a98689094e 0x5540a585d100d5 0x1ec023880480f7))) (q (q (w 0x16b4344806d00ea 0x1f9a023c153021e 0x209448280510546 0x41402c81b70012) (w 0x125a028c63d02d6 0x142c548834701fa 0x14202ccfc7094e 0x174023801d0b22)) (q (w 0x35426640518096 0x37c0dc81750362 0x3d241e9806b0196 0x2060aa854914f6) (w 0x16631080591201 0x5a43fd83a70ecd 0x24542a4846f020a 0x112a043c3d70166)))))) (q (q (q (q (q (w 0x143c2e780a507a2 0x32c26581748133 0x3d2c59b85d100d6 0x62a052c1550a92) (w 0x15dc2218219052e 0x173c287874b0132 0x15240d98157014a 0x1641eb8901010e)) (q (w 0x1e441ca8dfe8133 0x2e7c27c85cb04f2 0xaa43dc895b124a 0xd143f38b95054a) (w 0xdb404380990ff6 0x16402d846f0a9a 0x24040598915008e 0x14402e83d70096))) (q (q (w 0x52c2d2863880a3 0x346c3d585c3127a 0x203c02cc36d0c2e 0x201400b880b0166) (w 0x174025804700a2 0x360419880f0808f 0x1cd40b580bd1042 0x185c3d5897d0f66)) (q (w 0x74477836d0b5a 0x3ea025c0270b0e 0x24f44be858702d6 0x12c47686170f56) (w 0x9c00e88ef008e 0x195c20d80148097 0x1ec0778633003e 0x234c2d68fc71a0e)))) (q (q (q (w 0x1524013810f11da 0x23bc02588e500b2 0x2cca00ac027003a 0x1bc198805509fa) (w 0x23b40908c9311de 0x23942c4802715e2 0x11c00a88eb002e 0xf0c3ad404b804e)) (q (w 0x137c1b6823903ee 0x5ac649803311de 0x20842c4801711ca 0x9c00b88e504c6) (w 0x54475804b11a6 0x58a00ac047004e 0xfe410f801b08ba 0x3dca019c16b0d12))) (q (q (w 0x188401989130ac6 0x7c765404b802a 0x59467f806b0b5e 0x240c2a481551f8e) (w 0x54019816b0096 0x25f449e80fa8097 0x15630b87ab00a3 0x16ac5e586cf0f11)) (q (w 0x10543a480c680b3 0x176130863f140a 0x3640918c2d0191 0x1743df898d06c2) (w 0x287c08882c10592 0x2e7c2e28567060a 0x9c2a680d30232 0x14438d89070c4a))))) (q (q (q (q (w 0x54310848b00aa 0xdb4023816b0096 0x5ac02580510f92 0x174028872e80bb) (w 0x35aa02ec16b0096 0x21e415806f86ae 0x39fc1808059063d 0x3a6a02cc2c9066e)) (q (w 0x10a04cc01d0ac6 0xae407387750072 0x5ac20381951a7a 0x26448a86830a12) (w 0x54310856300ba 0x16bc00f82ec8087 0x3f1c0b28cff00d6 0x5ac480854902aa))) (q (q (w 0x1540118094803f 0x5ac0258043003e 0x6c200fc0150c42 0x2041e98023820e) (w 0x1d403d404394f6 0x240448985ad0d12 0x12e31085890b22 0x7a02ec591003d)) (q (w 0x3d471940758b12 0x4ec1bc81b10f9e 0x22c198834301fa 0x1ee2a4836d1666) (w 0x52c5b6803d0441 0x4a42d281b11a0e 0x287c09182c11592 0x63c2a4836d060a)))) (q (q (q (w 0x72c1c3822c807b 0x24f402886f70c86 0x7dc01e871b0e3e 0x1fa402184690eda) (w 0x63c0cd850b022e 0x3f1c7a5807300f6 0x241c04380751202 0x188432d862500ba)) (q (w 0x7c025863d0242 0x240201ec047002a 0x1a0c203858902aa 0x7c01e805d122a) (w 0x1b200fc0150c42 0x2b3c3b1403d824a 0x287c18286030246 0x16440b580548087))) (q (q (w 0x7444a803d102e 0x205a025c01f002a 0x1646d1403d807a 0x1ee439183fb04c2) (w 0x1d6451b81ff0e5a 0x2d4c3ad88790ebe 0x454312836d0786 0x1ef427b826308de)) (q (w 0xe410481f080ab 0x5741dc84df00d6 0x33fc0b48dc10b5e 0x154480854902aa) (w 0x294448388dd010e 0x4841f6854d02d6 0x5400f804b007a 0x173c5cb4039808e))))))) (q (q (q (q (q (q (w 0x11a423280291e96 0xef448087e909d6 0x4542c488630f7a 0x2374258808700d2) (w 0xa61b68121120e 0xfd42e183fb0019 0x294c0508f210896 0x11a4281850505da)) (q (w 0x20943f184eb09ee 0xef41e288630f7a 0x1a408a843b0c76 0x1a2c2c484bb11ae) (w 0x189401c8029002e 0x12c01e83ed06da 0x360238015003e 0x5ca014cd3d0271))) (q (q (w 0x1e4c3f482bd0162 0x1fec5a9875f0d9a 0x11bc0db82631202 0x294446e8915022a) (w 0x162401789008073 0x3904081402f922a 0x1444281802902ce 0x59c1d383e28053)) (q (w 0x34f40148149103e 0x1a2c47080730a22 0x18ec0148824807b 0x1a2c01e89e50b12) (w 0x3401c802f002e 0x54023801f0096 0x5603f83a4801b 0x5ac01980511155)))) (q (q (q (w 0x188445486170f56 0x16440068027113e 0x9c44f86211152 0x2944454401f801a) (w 0x227c00f84910053 0xa200fc027001a 0x227c00f88ad003a 0x244a006c027001a)) (q (w 0x1e644db401d92be 0x1dc475401f902e 0xa606781b0804f 0x244c08982050159) (w 0x340be816b01ae 0x1cd471d830c805f 0xcc406b86170f66 0xce006802102fa))) (q (q (w 0x13403583210189 0x2b433f82050073 0x35c019802f0c36 0x340be816b01a2) (w 0x4c40b881b0805f 0xc3201ec00d02d6 0xf406b880b0802 0xe2023c00d0346)) (q (w 0x2402380399926 0x68c01e813502b6 0x340bf817d01a2 0xc72004c02f0c7a) (w 0x18f432d868d05c2 0x5f40b580ad040a 0x12e4333800d01ae 0x584226842d081e))))) (q (q (q (q (w 0x1dc436e8d2f0a56 0x20ac41f81450282 0x36419888c711d6 0xbc004802102fe) (w 0xbe4245803f0066 0x5ac05682050196 0xe4006817d01ae 0x34406b80ad040a)) (q (w 0xe6006817d02d6 0x59c03583210619 0x1efc4c68489074e 0x5fc06c8331172a) (w 0x35c0b580ad040a 0xd201ec00d02fa 0xff4170818908d2 0x188401e89150d06))) (q (q (w 0x340bf81a30072 0xcc0048121005e 0x1042d28196806b 0x278c3e0864b0c8e) (w 0x23ac4438957122a 0x3640be833111ba 0xe6006802102fe 0xd401c8121060d)) (q (w 0x2601780090066 0x35c09480ff0361 0x38d201cc00d02fe 0x24543418dc10c0e) (w 0x3ac01c87fb133e 0x5f40b588dd08de 0xbc006817f01b2 0x294401980350012)))) (q (q (q (w 0xbe2c880098012 0x1d343b780450a5d 0x6400640338d8a 0x7a004c02f0012) (w 0x20aa00cc8170182 0x177200fcf3b133e 0x59c0848e410526 0x33ec12b810b01ee)) (q (w 0x324c06880d7061a 0x28a004c009001a 0x26c03c8185029e 0xafc5d0400d834e) (w 0x4da017c0971812 0x55c0d2816f04d6 0xba01ac13d022e 0x2b6a017c36d0332))) (q (q (w 0x19c09740398012 0x2f243838849055e 0x348c37f869b0222 0x2fd42ab825d066a) (w 0x1b344ad8a65071a 0x1ecc3d487350e46 0x24222403d86da 0x2401a8be68083)) (q (w 0x63c11a8136806b 0x14bc06c80cd0be2 0x16942bf83310b86 0x2dc68d844d188a) (w 0x2343128d3f0c7e 0x1c8c32d81530d1a 0x1eac49e897d0f66 0x256c2ab87b1130e)))))) (q (q (q (q (q (w 0xdb41f686170f52 0x1140178034808b 0x155c3d889870e46 0x1cd41f687a912b6) (w 0x244f486170f66 0xbe00488b90b22 0x25f460383ab0bfd 0xbe0178040806b)) (q (w 0xfb408e80af1171 0x2401784450012 0x1dc42fd8ec6805f 0x6c2020ca710a56) (w 0x6040b680458702 0x55c2c781010286 0x5b408b8044808f 0x163c59983310302))) (q (q (w 0x202c023815302ae 0x2447b85811202 0x1fa408b8374808b 0x202c0ab80450342) (w 0x180c3608d44808b 0xe3424082a716f6 0x1cd4391897d0722 0x13043bc877101c2)) (q (w 0x11e0cc83ad1c0a 0x90409b816f0051 0xaf4041805f0356 0x11441580470fd2) (w 0x241c2c785811202 0x202c47b88a906da 0xa601788eb0012 0x300a022c0650fd1)))) (q (q (q (w 0xfd44d682dd17f6 0x974312832f1862 0xdb4016838d0722 0x20f418c4047833e) (w 0x1de408d85810e46 0x9740cf8e05054e 0x2f1407680dd008a 0x11c4898a630092)) (q (w 0x45c0168391071a 0x241c1f6804109ea 0x22a41b6819f17b2 0x2447b83ad02b6) (w 0x397c37a404591d6 0xcd45bd89ad0d3a 0xecc0124049833e 0x961b68811033e))) (q (q (w 0x26b408883b11a59 0x1261a083350092 0x25f4364898702f1 0x12e39787310e66) (w 0x2fd434d80491af5 0xcd41a0804b0722 0x24dc4ad8bdd004a 0x3cec40884f50066)) (q (w 0x67c5ec80451056 0xdb40148121023a 0x22a448388f711d6 0x9600483ed005e) (w 0x334193815f00d5 0x6040d880cf023e 0xbe00089608053 0x95a019c5910012))))) (q (q (q (q (w 0x45c18681b1017e 0x92022c1a301ae 0x464140338066 0x31a4024c00911ee) (w 0x35c29a404d8012 0x94019804c80a3 0x9401c88dc804b 0xce06c810a804b)) (q (w 0xea011c0ff0045 0x2f5a01cc009169a 0x2447c819f06da 0xe40cf836d0082) (w 0x1144504041804a 0x1604451404d8012 0x5c020804d809a 0x331a020c025008a))) (q (q (w 0x2b3c5ee81190c06 0xfd412e872312b6 0x1de43b8876f1cbe 0xb745328c31071a) (w 0xb43128089006e 0x23e4478819f06da 0x240a016c00911e6 0xb42c088fd008e)) (q (w 0xfb402084ef09ea 0x9400b8039008a 0x9400b8045009a 0x940048836805b) (w 0x18940288a70806f 0x57c12b80c48073 0xb401b40418212 0x2400b901a805b)))) (q (q (q (w 0xee004803a806f 0x1fc441380471045 0x2f5c27784f50076 0xbe41f6885106da) (w 0x2d3401b80090c4a 0x1fc201dc025005a 0xcbc5228c9b013e 0x6ec40187ef0ff2)) (q (w 0x240d48625007e 0xc841b188ce807f 0x128c30980c5029a 0x267c275846d0082) (w 0x208c07480d7148a 0x5c2a5865b1142 0x2022020c0090c4a 0x2a6c5ca4047868a))) (q (q (w 0x16045d38825009b 0xdc00b803f0082 0xb40128b4d0076 0x207c290804c8077) (w 0x1f411d88d50ffe 0x9430a802d0076 0x1824012402d8012 0x2bc401680090077)) (q (w 0x160c402402d804a 0x2d34004811d1006 0xec012802d002e 0x4743ff403b8012) (w 0xb401d823b11a6 0x9600480250c2a 0xe8c012402d821e 0x9240108b128077))))))))) (q (q (q (q (q (q (w 0x2427988f11142 0x22a201fc5850b16 0xec012803f0092 0xfc5788036807f) (w 0x228467e88a2806f 0x8401c40418012 0xe600b84f30082 0x92019c033110d)) (q (w 0xfc01b803b0072 0x10942698182806f 0x261c3f587a912b6 0x1eac49e86250f62) (w 0xc201cc4f30c2e 0xe144508e571cf2 0x30a43f580390042 0x261c0278425124a))) (q (q (w 0x1ea43d8893d12b6 0x13cc44586170f56 0x240dd8625004a 0xc40048c688063) (w 0xe2018c02d006e 0x24d44ad8057009e 0x31a401286170f52 0xdc0188009033e)) (q (w 0x84019402d805a 0x9427983a30082 0x2d2010c02d002e 0x3a0c0c8402d8012) (w 0x4541b6885310f2 0x1c8c245857d11c6 0x185c3d4895b0f66 0xc600480250042)))) (q (q (q (w 0x256c43c80030609 0x842be8115126e 0xe1b680250916 0xc60128031021d) (w 0x239c4598e7b1b45 0x84471802508de 0x364c6b840338012 0x454087862508de)) (q (w 0x94010848b0afa 0x4640ff8aa8806f 0x98401b82c90066 0xdb439687b90e9a) (w 0x23942a280030f7a 0x45401888eb002e 0x1894471848b0afa 0x240128021021e))) (q (q (w 0x6d42ce899c8007 0x84001889f01ae 0x8c41040318012 0x42406c80eb133e) (w 0xc44f8053021a 0x84012810f08de 0x23ac00b88e50b06 0x2401088e30062)) (q (w 0x3a9c04988228007 0x3992010c0090a46 0x188447b40258012 0xc46a80250063) (w 0x1cd414d40338012 0x3e43d9854305be 0x279c30b801b14fe 0x23dc34484a71d82))))) (q (q (q (q (w 0x3f0200dc009002e 0x64c01e8bcd00c6 0x1b345ee802101d2 0x185c3d987350e46) (w 0x5c47b801b1006 0xc1b6803311e2 0x2446a88f3116e 0x61c10680ba8037)) (q (w 0x2445080d711f2 0x6c01288f10b22 0x2354018800911f2 0xb200dc0090006) (w 0x23da00dc01b0916 0x200c01580219cca 0xae004800311aa 0xac478800b0005))) (q (q (w 0x2e00488d51006 0x258c14680431741 0x1ecc39180030a46 0x10d41b687ab12fa) (w 0x1ea44ad8d6d01a6 0x305a015c6250c2e 0x22dc012802b1802 0x1eac49e826111e6)) (q (w 0x10d41b687b30e6a 0x1ea44ad8d6d01a6 0x6c312800b0c2e 0x235400180310012) (w 0x4478400b8012 0x2400588a1004a 0xc46a80310b22 0x1400140018012)))) (q (q (q (w 0x294400140018002 0x6004800111ee 0x4ac09f8b6104d5 0x1600184a7035a) (w 0x2b6a005c4db0125 0x42c68009000a 0x200dc00913d2 0x1600280258b1e)) (q (w 0x16c00286211015 0x6c2002c0030036 0x2006c015001a 0x1c06140158b16) (w 0x11a415e81af181a 0x142c30e80611e8e 0x3cec1d68bc4800f 0x163c005800706ae))) (q (q (w 0x1884291801d0242 0x148c00e88390006 0x5400280010006 0x45c285800c800f) (w 0x1c8c3e780348017 0xfb400185230e36 0x4b40c6400d85f2 0x1b346188a650862)) (q (w 0x18fa00dc19b0e6a 0x31cc2ff802b8b4e 0x6c3aa87c30f9e 0x66c5e28bdd01da) (w 0x1fa47a3836d001a 0xeb4022800b1152 0x1400185230b1e 0x241c00080070c4a)))))) (q (q (q (q (q (w 0x1ba005c015118e 0x36454882b0242 0xd1400680511441 0x484005882b06ae) (w 0x18840038015000a 0x5400083090006 0x51c09d826a800b 0xcc440440078302)) (q (w 0x11c4154007800e 0x43c2378625000e 0x400180151016 0x2edc0094007800a) (w 0x3494182822f0ad6 0x122c047811506da 0x1ea44ad87b30e46 0xdb474281908017))) (q (q (w 0x256c3d98723022a 0x400286170f52 0x1430b800b1172 0x1c004802f0012) (w 0xc147f38b9e8017 0x3649b895b10f2 0x21e4182856b173d 0x1d6a009c93712b6)) (q (w 0xe6a00ac5670aca 0x18b43e78da30e46 0x39e401580151ada 0x4542a280130f72) (w 0x11bc000862506da 0xfba009c0050f7a 0x49c790845b078a 0x7200ace750f26)))) (q (q (q (w 0x122c0018523136e 0x300c5218c128037 0xe2c22482af003b 0xdb400281150c4a) (w 0xeb400a402d8e1a 0xb478c801d14ca 0xac73c872707ea 0x1ee436287390e9a)) (q (w 0x4c480800d0e5a 0xdb43de84f909ee 0x40018523022a 0x6c31288c7120e) (w 0x600380050016 0x27406681590045 0x35c062825702be 0x11bc00f80011152))) (q (q (w 0x1c005801b0242 0xc5288025000a 0x160400480208003 0xcdc1b3838c8007) (w 0x42c580aa800b 0x54403540078012 0x6c40af816508f6 0x1c40c080cd02da)) (q (w 0x202c0ab88dd122a 0x38143f4400b8002 0x2b9c09987710106 0xeb400583310196) (w 0x16ec489880b11ee 0x237404280270b9a 0x40018901122a 0xc84014400b8012))))) (q (q (q (q (w 0x4403582b5041e 0x20c15e81330312 0x381429587e909d6 0x6641d68ae70ee2) (w 0x244c005882b068a 0x2142e680270b76 0x2454001890111ee 0x24000880b11ba)) (q (w 0x4b466a400b800e 0xa9c39a86cd127a 0x39406d87790ee2 0x11640ce8e050eae) (w 0xdac770400d833e 0xd1460480050726 0x1274147800e800b 0x24414085b70942))) (q (q (w 0x5bc065813909be 0x14741f483a10e7a 0x21400581210966 0x237400189010b9a) (w 0x3e0008007122a 0x5141c9825f0009 0x3cec1a2804b001a 0x67c489800f1056)) (q (w 0x2142e680270b76 0x22a447b890707da 0x237448a80031202 0x40058121000e) (w 0x20c67540058012 0x25f43b88e050fd2 0x202c47b84ad152a 0x1423785230916)))) (q (q (q (w 0xfd2005c009000e 0x67c1978a951306 0x67c23a839709e2 0x122c00c846f022a) (w 0x23dc45480050016 0x2400383ed120e 0x5dc48040058002 0x1447589150006)) (q (w 0x252002c001000e 0xc06b859d0002 0x3cc480400b800a 0x1406b800b122a) (w 0x3ec2001c0010006 0x5c48280090002 0xc64980010006 0x5c0048fe90003))) (w 0x2463480008007 0x70006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h28 h32 h36 h42 h44 h46 h52 h58 h59 h64 h75 h79 h92 h100 h106 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3931,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨Z181,Z4034,Z181,Z181⟩,Z1128,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3296⟩,⟨⟨Z496,Z4151,Z496,Z496⟩,(R (R Z1364 u28 28) u59 59),Z2409,Z3522⟩,⟨(R u79 Z766 79),(R u79 Z1599 79),(R u52 (R u36 Z2650 36) 52),Z3774⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z990,(R u101 Z1939 101),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨(R u79 Z335 79),Z4057,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1171 85),(R (R Z2221 u75 75) u123 123),Z3327⟩,⟨Z565,(R u85 Z1475 85),Z2429,Z3578⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3991,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1996 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,Z1235,(R u101 Z2307 101),Z3428⟩,⟨(R Z617 u92 92),(R u32 Z1514 32),Z2486,Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1771 36),Z2804,Z3878⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,(R u21 Z1080 21),(R u120 Z2047 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u42 Z466 42),Z4132,(R u42 Z466 42),(R u42 Z466 42)⟩,(R (R Z1310 u28 28) u58 58),(R Z2377 u106 106),Z3475⟩,⟨(R Z694 u46 46),(R Z1550 u96 96),(R (R Z2593 u116 116) u122 122),Z3733⟩,⟨Z922,(R u52 (R u36 Z1824 36) 52),(R u120 Z2888 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3935,(R u1 Z11 1),(R u1 Z11 1)⟩,Z969,Z1905,(R u121 Z2940 121)⟩,⟨⟨(R Z270 u5 5),Z4041,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1133 21),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R u120 Z3304 120)⟩,⟨⟨(R Z507 u106 106),Z4157,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1378,Z2414,Z3546⟩,⟨(R u79 Z774 79),(R u32 (R Z1627 u28 28) 32),(R u52 (R u36 Z2657 36) 52),Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u52 Z1005 52),Z1958,(R u57 Z3112 57)⟩,⟨⟨(R Z349 u69 69),Z4062,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1193 32),Z2259,Z3337⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1488 85),(R (R Z2457 u44 44) u46 46),Z3602⟩,⟨(R u79 Z807 79),(R u42 (R u36 Z1723 36) 42),Z2771,Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z3194⟩,⟨⟨(R u1 Z411 1),Z4098,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1248 57),(R u101 Z2317 101),Z3434⟩,⟨(R (R Z644 u5 5) u15 15),Z1519,(R u121 Z2516 121),Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,Z2826,Z3882⟩⟩,⟨⟨⟨Z155,Z4018,Z155,Z155⟩,(R u21 Z1085 21),(R u120 Z2057 120),Z3246⟩,⟨⟨(R u42 Z472 42),Z4136,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R Z1314 u28 28) u58 58),(R Z2381 u106 106),Z3498⟩,⟨Z704,(R u32 Z1557 32),(R u52 Z2604 52),Z3755⟩,⟨Z926,(R u36 Z1831 36),(R u120 Z2899 120),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨⟨Z290,Z4045,Z290,Z290⟩,(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨⟨Z520,Z4161,Z520,Z520⟩,(R (R (R Z1392 u75 75) u92 92) u123 123),(R u79 Z2418 79),Z3564⟩,⟨Z788,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u52 (R u36 Z2667 36) 52),Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3981,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,(R u37 Z1969 37),(R u121 Z3137 121)⟩,⟨⟨Z378,Z4084,Z378,Z378⟩,Z1214,(R (R Z2273 u100 100) u106 106),Z3372⟩,⟨Z604,Z1500,Z2468,Z3616⟩,⟨Z814,(R u42 Z1729 42),(R u120 Z2792 120),Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),Z2020,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z441 65),Z4102,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),Z2358,Z3443⟩,⟨Z650,Z1536,(R u52 Z2545 52),Z3710⟩,⟨Z898,Z1810,(R u120 Z2839 120),Z3895⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4025,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1105 85),(R u57 (R u42 Z2070 42) 57),(R Z3259 u123 123)⟩,⟨⟨Z476,Z4141,Z476,Z476⟩,(R (R Z1337 u92 92) u122 122),Z2387,Z3506⟩,⟨Z718,Z1566,Z2636,Z3759⟩,⟨Z930,(R u37 Z1873 37),(R u120 (R Z2907 u116 116) 120),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,(R u101 Z1934 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,(R u85 Z1167 85),Z2201,Z3322⟩,⟨Z532,(R u21 Z1452 21),Z2425,Z3572⟩,⟨(R u32 Z793 32),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3985,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1986 101),(R u121 Z3150 121)⟩,⟨⟨Z397,Z4088,Z397,Z397⟩,(R u120 Z1221 120),(R u37 Z2291 37),Z3420⟩,⟨(R Z613 u75 75),Z1507,Z2482,Z3652⟩,⟨Z830,(R (R Z1760 u100 100) u106 106),Z2796,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u36 Z2029 36),(R Z3210 u122 122)⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,Z1282,Z2370,Z3454⟩,⟨(R Z669 u69 69),Z1546,(R (R Z2588 u116 116) u122 122),Z3718⟩,⟨Z906,(R Z1814 u100 100),Z2849,Z3901⟩⟩,⟨⟨⟨Z173,Z4029,Z173,Z173⟩,(R u85 Z1109 85),(R u121 Z2102 121),Z3291⟩,⟨⟨Z480,Z4146,Z480,Z480⟩,Z1341,Z2399,Z3514⟩,⟨Z722,(R u79 Z1595 79),(R (R Z2644 u116 116) u123 123),Z3764⟩,⟨Z941,(R u101 Z1890 101),(R u120 (R Z2911 u116 116) 120),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3932,(R u1 Z5 1),(R u1 Z5 1)⟩,Z959,(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨Z184,Z4036,Z184,Z184⟩,Z1129,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R u120 Z3298 120)⟩,⟨⟨Z497,Z4152,Z497,Z497⟩,(R (R Z1365 u28 28) u59 59),Z2411,Z3524⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1601 u96 96),(R u52 Z2651 52),Z3778⟩⟩,⟨⟨⟨Z35,Z3953,Z35,Z35⟩,Z995,(R u101 Z1940 101),Z3105⟩,⟨⟨(R u79 Z343 79),Z4058,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1182,(R (R Z2222 u75 75) u123 123),Z3328⟩,⟨Z566,(R u85 Z1481 85),Z2435,Z3579⟩,⟨(R Z799 u15 15),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u101 Z1997 101),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z404,Z4093,Z404,Z404⟩,(R u57 Z1239 57),(R u101 Z2310 101),Z3430⟩,⟨Z618,(R u32 Z1515 32),Z2487,Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1773 36),Z2806,Z3879⟩⟩,⟨⟨⟨Z149,Z4015,Z149,Z149⟩,(R u21 Z1081 21),(R u120 Z2051 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u42 Z469 42),Z4133,(R u42 Z469 42),(R u42 Z469 42)⟩,(R (R Z1311 u28 28) u58 58),(R Z2378 u106 106),Z3488⟩,⟨(R Z697 u46 46),(R Z1552 u96 96),Z2594,Z3735⟩,⟨Z923,(R u36 Z1825 36),(R u120 Z2889 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3937,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R u37 Z1906 37),(R u121 Z2941 121)⟩,⟨⟨Z284,Z4042,Z284,Z284⟩,(R u21 Z1140 21),Z2170,(R u120 Z3307 120)⟩,⟨⟨(R Z510 u106 106),Z4158,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1389 u92 92) u123 123),(R u79 Z2415 79),Z3547⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u52 (R u36 Z2661 36) 52),Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3958,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u52 Z1008 52),(R u37 Z1959 37),(R u57 Z3117 57)⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,(R u32 Z1196 32),Z2268,Z3339⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1490 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3613⟩,⟨(R u79 Z808 79),(R u36 Z1724 36),(R Z2776 u56 56),Z3859⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),Z2009,Z3198⟩,⟨⟨(R u1 Z417 1),Z4099,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1251 57),(R u101 Z2320 101),Z3437⟩,⟨(R u79 Z645 79),Z1525,Z2537,Z3689⟩,⟨Z883,Z1785,(R Z2829 u56 56),Z3883⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4020,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1086 21),(R Z2059 u100 100),Z3251⟩,⟨⟨Z473,Z4138,Z473,Z473⟩,Z1319,Z2382,Z3500⟩,⟨Z706,(R u32 Z1558 32),Z2613,Z3756⟩,⟨Z927,(R u52 (R u36 Z1834 36) 52),(R u120 Z2900 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R u37 Z1915 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z293,Z4047,Z293,Z293⟩,(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨⟨Z521,Z4165,Z521,Z521⟩,(R (R Z1393 u75 75) u123 123),Z2420,Z3566⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u52 Z2669 52) u56 56),Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1021,(R u37 Z1970 37),(R u121 Z3138 121)⟩,⟨⟨Z383,Z4085,Z383,Z383⟩,(R u120 Z1215 120),(R (R Z2275 u100 100) u106 106),Z3399⟩,⟨Z606,(R u32 Z1501 32),Z2472,Z3618⟩,⟨Z816,(R u42 Z1732 42),(R u120 Z2793 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R u36 Z2022 36),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1274 121),Z2359,Z3446⟩,⟨Z651,Z1543,(R u52 Z2557 52),Z3713⟩,⟨Z900,Z1811,(R u120 Z2840 120),Z3896⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4026,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1106 85),(R u57 (R u42 Z2074 42) 57),(R Z3260 u123 123)⟩,⟨⟨(R u42 Z477 42),Z4142,(R u42 Z477 42),(R u42 Z477 42)⟩,(R (R Z1338 u92 92) u122 122),Z2388,Z3508⟩,⟨Z719,Z1571,Z2639,Z3760⟩,⟨Z931,(R u37 Z1875 37),(R u120 (R Z2908 u116 116) 120),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u101 Z1936 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z331 79),Z4052,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1168 85),(R Z2217 u123 123),Z3323⟩,⟨(R Z533 u15 15),(R u21 Z1456 21),(R u79 Z2426 79),Z3574⟩,⟨(R u32 Z794 32),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1038 u116 116),(R u101 Z1987 101),Z3155⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,(R u120 Z1224 120),(R u37 Z2294 37),Z3424⟩,⟨(R (R Z614 u75 75) u92 92),(R u32 Z1511 32),Z2483,Z3653⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1762 u100 100) u106 106),Z2797,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4011,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),(R Z2035 u56 56),Z3211⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,Z1288,Z2371,Z3456⟩,⟨Z671,(R Z1547 u96 96),(R (R Z2589 u116 116) u122 122),Z3719⟩,⟨Z908,(R u36 Z1819 36),Z2850,Z3902⟩⟩,⟨⟨⟨Z175,Z4031,Z175,Z175⟩,(R u85 Z1110 85),(R u121 Z2106 121),(R u120 Z3292 120)⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,Z1352,(R Z2404 u15 15),Z3517⟩,⟨Z723,(R u79 Z1596 79),(R (R Z2645 u116 116) u123 123),Z3767⟩,⟨Z944,(R u101 Z1891 101),(R u57 Z2924 57),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3933,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z189 u100 100),Z4037,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1130 21),(R (R (R u42 Z2141 42) u44 44) u58 58),(R u120 Z3301 120)⟩,⟨⟨Z499,Z4153,Z499,Z499⟩,(R (R Z1366 u28 28) u59 59),(R u79 Z2412 79),Z3525⟩,⟨(R u79 (R Z772 u75 75) 79),(R u32 Z1609 32),(R u52 (R u36 Z2655 36) 52),Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u52 Z996 52),(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z344 79),Z4059,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1187 32),Z2255,Z3331⟩,⟨Z567,(R u85 Z1482 85),Z2444,Z3589⟩,⟨(R u79 Z804 79),(R u101 (R u65 Z1704 65) 101),Z2753,Z3841⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,(R u21 Z1050 21),(R u101 Z1998 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z405,Z4094,Z405,Z405⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3432⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1516 32),(R u57 Z2490 57),Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1774 36),Z2823,Z3880⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4016,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1082 21),Z2052,Z3239⟩,⟨⟨Z470,Z4134,Z470,Z470⟩,(R (R Z1312 u28 28) u58 58),Z2379,Z3491⟩,⟨Z702,Z1553,(R u52 Z2600 52),Z3739⟩,⟨Z924,(R u52 (R u36 Z1828 36) 52),(R u120 Z2893 120),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,(R u21 Z1142 21),Z2188,(R Z3313 u96 96)⟩,⟨⟨Z515,Z4159,Z515,Z515⟩,(R (R (R Z1390 u75 75) u92 92) u123 123),Z2416,Z3550⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u52 Z2662 52),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),(R u37 Z1960 37),(R u57 Z3118 57)⟩,⟨⟨Z370,Z4064,Z370,Z370⟩,(R u32 Z1199 32),(R (R Z2270 u100 100) u106 106),Z3341⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1493 85),(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨(R u79 Z810 79),(R u42 (R u36 Z1726 36) 42),(R u120 Z2790 120),Z3860⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4001,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),Z2011,Z3200⟩,⟨⟨(R u1 Z421 1),Z4100,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1265 121),(R u101 Z2322 101),Z3439⟩,⟨(R u79 Z647 79),Z1532,Z2541,Z3707⟩,⟨Z894,Z1808,(R u120 Z2837 120),Z3885⟩⟩,⟨⟨⟨Z158,Z4021,Z158,Z158⟩,(R u85 Z1103 85),Z2064,Z3252⟩,⟨⟨(R u42 Z474 42),Z4139,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1331,Z2383,Z3501⟩,⟨Z708,(R u32 Z1560 32),(R Z2620 u59 59),Z3757⟩,⟨Z928,(R u52 (R u36 Z1837 36) 52),(R u120 Z2905 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,(R u101 Z1932 101),Z3052⟩,⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3320⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,Z1447,(R u79 Z2421 79),Z3569⟩,⟨Z790,Z1659,(R u37 (R u21 Z2710 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3983,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1027,(R u37 Z1972 37),(R u121 Z3143 121)⟩,⟨⟨Z386,Z4086,Z386,Z386⟩,(R u120 Z1218 120),Z2276,Z3412⟩,⟨Z609,(R u32 Z1503 32),Z2474,Z3619⟩,⟨Z818,Z1757,(R u120 Z2794 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),(R u36 Z2024 36),(R Z3207 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1277 121),Z2365,Z3447⟩,⟨(R u79 Z656 79),Z1544,Z2560,Z3715⟩,⟨Z901,(R Z1812 u100 100),(R u120 Z2841 120),Z3898⟩⟩,⟨⟨⟨Z162,Z4027,Z162,Z162⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R Z3262 u123 123)⟩,⟨⟨(R u42 Z478 42),Z4143,(R u42 Z478 42),(R u42 Z478 42)⟩,(R Z1339 u122 122),Z2390,Z3510⟩,⟨Z720,(R u79 Z1591 79),(R (R Z2641 u116 116) u123 123),Z3762⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),(R u120 Z2909 120),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R u101 Z1937 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z333,Z4055,Z333,Z333⟩,(R u85 Z1169 85),(R (R Z2219 u75 75) u123 123),Z3325⟩,⟨(R Z534 u15 15),(R u21 Z1461 21),(R u79 Z2427 79),Z3575⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3989,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1988 101),Z3158⟩,⟨⟨Z401,Z4090,Z401,Z401⟩,(R u120 Z1227 120),(R Z2299 u46 46),Z3425⟩,⟨(R (R Z615 u75 75) u92 92),(R u32 Z1512 32),Z2484,Z3654⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z2798,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u120 Z2045 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u42 Z463 42),Z4130,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1294,Z2375,Z3458⟩,⟨Z677,(R Z1548 u96 96),(R (R Z2591 u116 116) u122 122),Z3722⟩,⟨Z920,(R u52 (R u36 Z1821 36) 52),Z2858,Z3908⟩⟩,⟨⟨⟨Z178,Z4032,Z178,Z178⟩,(R u85 Z1111 85),(R u121 Z2109 121),Z3293⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,Z1353,(R Z2406 u15 15),Z3519⟩,⟨(R u79 Z764 79),Z1597,(R Z2646 u123 123),Z3769⟩,⟨Z945,(R u101 Z1892 101),(R u57 Z2925 57),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3934,(R u1 Z10 1),(R u1 Z10 1)⟩,Z968,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121)⟩,⟨⟨(R Z191 u100 100),Z4040,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1131 21),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3302⟩,⟨⟨Z502,Z4156,Z502,Z502⟩,(R Z1367 u59 59),Z2413,Z3545⟩,⟨(R u79 (R Z773 u75 75) 79),(R u32 Z1620 32),(R u52 Z2656 52),Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u52 Z1002 52),Z1957,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z346 79),Z4060,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1190 32),Z2256,Z3333⟩,⟨Z576,(R u85 Z1487 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3593⟩,⟨(R u79 Z805 79),Z1712,Z2770,Z3854⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u21 Z1052 21),(R u101 Z1999 101),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3433⟩,⟨(R (R Z640 u5 5) u15 15),Z1518,Z2511,Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1775 36),Z2824,Z3881⟩⟩,⟨⟨⟨Z152,Z4017,Z152,Z152⟩,(R u21 Z1083 21),(R u120 Z2053 120),Z3241⟩,⟨⟨Z471,Z4135,Z471,Z471⟩,(R Z1313 u58 58),(R Z2380 u106 106),Z3495⟩,⟨Z703,(R u32 Z1554 32),(R u52 Z2601 52),Z3752⟩,⟨Z925,(R u52 (R u36 Z1830 36) 52),(R u120 Z2894 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3939,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u37 Z1909 37),(R u121 Z2943 121)⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨⟨Z516,Z4160,Z516,Z516⟩,(R (R (R Z1391 u75 75) u92 92) u123 123),(R u79 Z2417 79),Z3563⟩,⟨Z777,(R (R u32 Z1630 32) u64 64),(R u52 (R u36 Z2663 36) 52),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3960,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1016,(R u37 Z1961 37),(R u121 Z3132 121)⟩,⟨⟨Z372,Z4083,Z372,Z372⟩,(R Z1205 u56 56),(R (R Z2271 u100 100) u106 106),Z3352⟩,⟨(R (R Z591 u28 28) u44 44),Z1496,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3615⟩,⟨(R u79 Z812 79),(R u42 (R u36 Z1727 36) 42),(R u120 Z2791 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u36 Z2016 36),Z3204⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),Z2325,Z3441⟩,⟨(R u79 Z648 79),Z1533,(R u52 Z2542 52),Z3708⟩,⟨Z897,Z1809,(R u120 Z2838 120),Z3886⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4024,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1104 85),(R u57 (R u42 Z2067 42) 57),(R Z3258 u123 123)⟩,⟨⟨(R u42 Z475 42),Z4140,(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R Z1336 u92 92) u122 122),Z2385,Z3505⟩,⟨Z713,(R u32 Z1562 32),Z2632,Z3758⟩,⟨Z929,(R (R u36 Z1840 36) u44 44),(R u120 (R Z2906 u116 116) 120),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u101 Z1933 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4049,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),Z2198,Z3321⟩,⟨⟨Z528,Z4167,Z528,Z528⟩,(R u21 Z1449 21),(R u79 Z2424 79),Z3570⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3984,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1036 u92 92),(R u101 Z1985 101),(R u121 Z3144 121)⟩,⟨⟨Z389,Z4087,Z389,Z389⟩,Z1220,(R u37 Z2287 37),Z3415⟩,⟨(R (R Z612 u75 75) u92 92),(R u32 Z1504 32),Z2475,Z3620⟩,⟨Z821,(R (R Z1759 u100 100) u106 106),(R u120 Z2795 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2026,(R Z3209 u122 122)⟩,⟨⟨(R Z455 u75 75),Z4126,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 Z1280 121),Z2369,Z3452⟩,⟨(R u79 Z657 79),Z1545,(R Z2566 u58 58),Z3716⟩,⟨Z903,(R Z1813 u100 100),(R u120 Z2842 120),Z3900⟩⟩,⟨⟨⟨Z172,Z4028,Z172,Z172⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R Z3263 u123 123)⟩,⟨⟨(R u42 Z479 42),Z4145,(R u42 Z479 42),(R u42 Z479 42)⟩,(R (R Z1340 u92 92) u122 122),Z2394,Z3512⟩,⟨Z721,Z1592,(R (R Z2642 u116 116) u123 123),Z3763⟩,⟨Z936,(R u101 Z1889 101),(R u120 (R Z2910 u116 116) 120),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u101 Z1938 101),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z334 79),Z4056,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1170 85),(R (R Z2220 u75 75) u123 123),Z3326⟩,⟨(R Z538 u15 15),Z1470,(R u79 Z2428 79),Z3577⟩,⟨(R u32 Z796 32),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1995 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z402,Z4091,Z402,Z402⟩,(R Z1229 u96 96),(R u101 Z2304 101),Z3427⟩,⟨(R (R Z616 u75 75) u92 92),(R u32 Z1513 32),Z2485,Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),Z2799,Z3876⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4013,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1079 21),Z2046,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z465,Z4131,Z465,Z465⟩,Z1305,(R Z2376 u106 106),Z3471⟩,⟨Z683,(R Z1549 u96 96),(R Z2592 u122 122),Z3724⟩,⟨Z921,(R u36 Z1822 36),(R u120 Z2887 120),Z3909⟩⟩,⟨⟨⟨Z179,Z4033,Z179,Z179⟩,(R u85 Z1112 85),(R Z2112 u106 106),(R u120 Z3295 120)⟩,⟨⟨Z491,Z4149,Z491,Z491⟩,(R (R Z1363 u28 28) u59 59),(R Z2408 u15 15),Z3521⟩,⟨(R u79 Z765 79),(R u79 Z1598 79),(R u52 Z2649 52),Z3773⟩,⟨Z954,(R u101 Z1894 101),(R u57 Z2926 57),Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
