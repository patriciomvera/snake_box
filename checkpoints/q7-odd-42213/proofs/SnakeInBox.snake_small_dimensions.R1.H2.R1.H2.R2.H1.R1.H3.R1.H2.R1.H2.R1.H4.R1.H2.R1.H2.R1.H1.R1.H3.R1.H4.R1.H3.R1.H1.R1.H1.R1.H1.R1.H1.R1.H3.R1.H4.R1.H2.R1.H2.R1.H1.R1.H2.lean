import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653412798566) (lf 57349) (lf 57349)) (lf 101716168319113) (lf 120960776175764) (lf 3416479)) (node (lf 95117487743109) (lf 1466419) (lf 69825498701911) (lf 3539273)) (node (lf 1237015) (lf 1135011022429913260) (lf 827433) (lf 13087408144)) (node (lf 999903581619568782) (lf 1794255) (lf 17181909176) (lf 98967321215016))) (node (node (lf 1409359877) (lf 1532079) (lf 136904298930391) (lf 3424537)) (node (lf 13892968591) (lf 103915996995749) (lf 17114587355) (lf 3342685)) (node (lf 14429642899) (lf 2621502) (lf 15906676941) (lf 123155503644696)) (node (lf 319523) (lf 5436465223) (lf 9372081034554964132026) (lf 125356405981236))) (node (node (lf 4764803079) (lf 15906218149) (lf 14967070875) (lf 3195179)) (node (lf 10134659219) (lf 101167016493206) (lf 9445746397716005126304) (lf 3285391)) (node (lf 7969822190145161560200) (lf 13758931077) (lf 16040714415) (lf 125354795368476)) (node (lf 125905692598437) (lf 1712209) (lf 1720444884832075838) (lf 1597547))) (node (node (lf 1677795333) (lf 8781505959783715618958) (lf 139103053766813) (lf 3326271)) (node (lf 10182836931262867980292) (lf 12819341499) (lf 13208364209366475784230) (lf 3416479)) (node (lf 121506572230797) (lf 1035945575865442498) (lf 140753327751344) (lf 15033172003)) (node (lf 127005338443943) (lf 1794259) (lf 17249067233) (lf 126458870415456)))) (node (node (node (node (lf 1106053) (lf 16913358972) (lf 1106053) (lf 1106053)) (lf 828755251310133384) (lf 1540278906820018198) (lf 3383707)) (node (lf 112711552868493) (lf 12550840499) (lf 12913288357382577635406) (lf 3260747)) (node (lf 1252047976952643590) (lf 1564735) (lf 876643) (lf 126453501706256)) (node (lf 10805813393) (lf 1679437) (lf 2056315) (lf 123156577386536))) (node (node (lf 9463472261) (lf 1053944579064430754) (lf 15101272217) (lf 3293467)) (node (lf 10035389090457605734408) (lf 846777897163571364) (lf 17114587343) (lf 3408225)) (node (lf 14429642887) (lf 1597507) (lf 15906480301) (lf 15771828248)) (node (lf 1368227) (lf 7449731143) (lf 208915598884972) (lf 136351522422836))) (node (node (lf 13355786375) (lf 1433647) (lf 68725987057755) (lf 3326251)) (node (lf 12013723795) (lf 12416622745) (lf 15504023779) (lf 3391859)) (node (lf 12550643867) (lf 5839118407) (lf 17248936173) (lf 138548935098396)) (node (lf 99517413499013) (lf 6510223377) (lf 141304358985919) (lf 16913031292))) (node (node (lf 2751602697) (lf 3288703017) (lf 139103322218701) (lf 3440961)) (node (lf 10537312403) (lf 16845889723) (lf 130857387704486) (lf 3359103)) (node (lf 8117414157133615939732) (lf 5436399625) (lf 1666398938913718322) (lf 15435874339)) (node (lf 11745419399) (lf 14698569875) (lf 17249018081) (lf 138553498501216)))) (node (node (node (node (lf 1204359) (lf 139654620758136) (lf 1204359) (lf 1204359)) (lf 368675) (lf 999917878962176198) (lf 3277077)) (node (lf 1171471) (lf 12550824083) (lf 123710025162959) (lf 3359063)) (node (lf 10268893319) (lf 1564859) (lf 1925347) (lf 85772107743256)) (node (lf 15100813457) (lf 6241755205) (lf 8523833435) (lf 15771959336))) (node (node (lf 11074117765) (lf 7315267629) (lf 1794139) (lf 3195173)) (node (lf 7674638247921714299016) (lf 846777897163456660) (lf 193520556818524) (lf 3514795)) (node (lf 1261021641035644936) (lf 811075) (lf 69826438291535) (lf 10469269532)) (node (lf 29140078370853) (lf 14966989007) (lf 141304224653501) (lf 14362894422))) (node (node (lf 13356032135) (lf 7449600047) (lf 53332555702301) (lf 3375413)) (node (lf 15944596496403) (lf 16711622809) (lf 125909316706469) (lf 3424633)) (node (lf 14698373275) (lf 6912794631) (lf 17248936113) (lf 12080021539)) (node (lf 6641602578041397330052) (lf 15101206733) (lf 1153061709118423230) (lf 125358687682646))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 14832738461) (lf 3547567)) (node (lf 99516071190661) (lf 103916399665309) (lf 8121016421) (lf 3506559)) (node (lf 10805797015) (lf 1477224662940811272) (lf 1859795) (lf 1335403)) (node (lf 1384489) (lf 14161584277) (lf 3195139) (lf 15772450916)))) (node (node (node (lf 1597587) (lf 1433773) (lf 999917328870719638) (lf 3277079)) (node (lf 11745239183) (lf 1387137825643986964) (lf 15101321423) (lf 3539287)) (node (lf 118207768879239) (lf 17114325167) (lf 68726792429613) (lf 98966247473176)) (node (lf 123705863905425) (lf 15906480325) (lf 16980598971) (lf 12080144436))) (node (node (lf 13221798021) (lf 11879686285) (lf 14832853203) (lf 3326247)) (node (lf 1204243) (lf 12819259559) (lf 141302345490649) (lf 3244397)) (node (lf 6789122479188201341064) (lf 1859779) (lf 16040911055) (lf 10469531676)) (node (lf 55528894275589) (lf 16040714439) (lf 1139548160517701820) (lf 15302418532))) (node (node (lf 22541666164743) (lf 11745419407) (lf 12839492372788972978204) (lf 3522869)) (node (lf 29139004497941) (lf 136901614182553) (lf 125909249589412) (lf 3187075)) (node (lf 1279072873654468628) (lf 127008023109831) (lf 140753462198448) (lf 1335363)) (node (lf 1368103) (lf 1728595) (lf 17249067261) (lf 136353804124246))) (node (node (lf 92919001391241) (lf 11879686313) (lf 1826911) (lf 3408201)) (node (lf 10537312389) (lf 139100905971885) (lf 8121016361) (lf 10939924496)) (node (lf 14966841505) (lf 1695949) (lf 2039929) (lf 16912449571)) (node (lf 97318121824421) (lf 120960776290500) (lf 3260675) (lf 15435915366))))) (node (node (node (node (node (lf 286725) (lf 16643981419) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 1761367) (lf 3449251)) (node (lf 112709673787525) (lf 3959857203) (lf 69825498701903) (lf 3162443)) (node (lf 47830433718291) (lf 1135011022429913244) (lf 991273) (lf 117657408552976)) (node (lf 999903581619536014) (lf 1925327) (lf 140754200232120) (lf 11274838056))) (node (node (lf 2483101701) (lf 1925295) (lf 123709622509721) (lf 3473689)) (node (lf 44533509398537) (lf 103916265447589) (lf 140202699579599) (lf 3211615)) (node (lf 1237127) (lf 21475344432) (lf 15906676909) (lf 125354526933016)) (node (lf 417827) (lf 6376005711) (lf 2072701) (lf 126455917625396))) (node (node (lf 4764917767) (lf 12684992653) (lf 16846119067) (lf 3244331)) (node (lf 10403094675) (lf 104465954029718) (lf 9445746397715736690848) (lf 3342703)) (node (lf 1269787) (lf 15369543813) (lf 140203773452495) (lf 126454307012636)) (node (lf 99517145063557) (lf 6510223439) (lf 1720444884831944766) (lf 16643981379))) (node (node (lf 2751537157) (lf 1450033) (lf 15101305037) (lf 3350935)) (node (lf 99516071190675) (lf 12685107355) (lf 127008828350631) (lf 3441021)) (node (lf 121508719730843) (lf 963883583311200390) (lf 1007699) (lf 15033720928)) (node (lf 11342766215) (lf 1728659) (lf 17249050873) (lf 15033262176)))) (node (node (node (node (lf 1204357) (lf 17046683755) (lf 1204357) (lf 1204357)) (lf 828759099802173576) (lf 1540282755446259734) (lf 3211535)) (node (lf 112710479093893) (lf 12148170899) (lf 123710025195735) (lf 3293515)) (node (lf 10268893331) (lf 8523341883) (lf 1007723) (lf 136349106503696)) (node (lf 15100813469) (lf 6241787981) (lf 8523849851) (lf 125355600674856))) (node (node (lf 10000343173) (lf 1417261) (lf 16711884953) (lf 3391773)) (node (lf 97317584773261) (lf 846777897163571348) (lf 9371954918371161194702) (lf 3440993)) (node (lf 1253401) (lf 565315) (lf 139104127590573) (lf 136349643374616)) (node (lf 1466531) (lf 7449862223) (lf 208915598884956) (lf 138550545711156))) (node (node (lf 13355835527) (lf 4228259887) (lf 53332555816989) (lf 3178801)) (node (lf 14161207443) (lf 16711622837) (lf 8634112179769926238370) (lf 3252619)) (node (lf 14698127515) (lf 6912860231) (lf 16040960209) (lf 139648446742556)) (node (lf 125906229502117) (lf 15101206735) (lf 141304358887615) (lf 17046683715))) (node (node (lf 2751668233) (lf 3288702993) (lf 123709890863261) (lf 3473729)) (node (lf 12147925139) (lf 12550824091) (lf 127008761233574) (lf 3383707)) (node (lf 8117414157133615939724) (lf 581641) (lf 2056419) (lf 15436374118)) (node (lf 15503581351) (lf 14832836819) (lf 1157564759124410592) (lf 139653010145376)))) (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 483373) (lf 999917878962176150) (lf 3326229)) (node (lf 1215997189231337478) (lf 1482805) (lf 140202833862871) (lf 3408215)) (node (lf 1253527) (lf 17114325179) (lf 2056427) (lf 10200834072)) (node (lf 88521223381137) (lf 7315628109) (lf 8523833403) (lf 136350717116456))) (node (node (lf 13221601413) (lf 7315234853) (lf 6376104027) (lf 3227941)) (node (lf 7674638256168252850316) (lf 12416606375) (lf 1585320401457348688) (lf 3539297)) (node (lf 153933305790472) (lf 1614019) (lf 69826438291503) (lf 10940022812)) (node (lf 29139809902597) (lf 16040730831) (lf 1153060609606910172) (lf 15033172035))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 68725987057693) (lf 3391797)) (node (lf 29138736029715) (lf 101716973658265) (lf 130307497435301) (lf 3449251)) (node (lf 981886983818403986) (lf 56630687948871) (lf 17248919729) (lf 12080930868)) (node (lf 8412490009117514285188) (lf 14027432081) (lf 1153061708313116862) (lf 126458199326806))) (node (node (lf 84122371432581) (lf 11879702697) (lf 16980353181) (lf 3178821)) (node (lf 10268876933) (lf 139100906021045) (lf 843877) (lf 3539327)) (node (lf 12819112091) (lf 647235) (lf 1859763) (lf 1925283)) (node (lf 26940786647049) (lf 14832836805) (lf 3219847) (lf 136354743648356)))) (node (node (node (lf 873787397950718084) (lf 1532077) (lf 15101272279) (lf 3326231)) (node (lf 13892722831) (lf 169328347742228) (lf 17114603743) (lf 3178845)) (node (lf 14429659287) (lf 2089151) (lf 68726792233005) (lf 10201096216)) (node (lf 1008894837687255184) (lf 13758931085) (lf 17114816731) (lf 13087703092))) (node (node (lf 7231862348606289805445) (lf 15906250925) (lf 16846135515) (lf 3424553)) (node (lf 1543675923) (lf 12819161239) (lf 9445746397716005191888) (lf 3309933)) (node (lf 7969822190145161576596) (lf 1613893) (lf 16040911023) (lf 13087506460)) (node (lf 88255274378863047984037892) (lf 13893165199) (lf 1153060608667254972) (lf 15435874371))) (node (node (lf 1677795335) (lf 16040452263) (lf 15101305051) (lf 3522875)) (node (lf 29138736029701) (lf 1116994424494424216) (lf 1062975421309026468) (lf 3219847)) (node (lf 1279072873654419468) (lf 118211393151111) (lf 130857723101360) (lf 1597603)) (node (lf 10847144907794593103878) (lf 6107619411) (lf 141304359002337) (lf 138552827412566))) (node (node (lf 756688309476966532) (lf 11879686289) (lf 53332690034775) (lf 3424585)) (node (lf 12147990677) (lf 139100905971869) (lf 843817) (lf 92368640737296)) (node (lf 855771900466610318) (lf 1679555) (lf 3080313) (lf 16912769148)) (node (lf 101716168335525) (lf 120960776290452) (lf 3293443) (lf 15772467302))))) (node (node (node (node (node (lf 286739) (lf 16644923512) (lf 286739) (lf 286739)) (lf 828759099802173604) (lf 1540282755446358086) (lf 3514795)) (node (lf 95118293082253) (lf 3557187603) (lf 69825364451415) (lf 3195211)) (node (lf 47830433718279) (lf 1135011022429847708) (lf 893035) (lf 123154966773776)) (node (lf 999903581216882830) (lf 1794243) (lf 16711876792) (lf 13087604776))) (node (node (lf 2483134469) (lf 1532067) (lf 136903762043033) (lf 3490073)) (node (lf 10035244958226898321416) (lf 101716973625493) (lf 14967038159) (lf 3318163)) (node (lf 14429642887) (lf 21475344432) (lf 16980484301) (lf 126454038577176)) (node (lf 811043) (lf 7449747535) (lf 68727732019293) (lf 12080472116))) (node (node (lf 10134560903) (lf 15906349229) (lf 9224371956933029675162) (lf 3260715)) (node (lf 12013707411) (lf 104465551376534) (lf 9445746396616225063072) (lf 3482023)) (node (lf 1270064576834265106) (lf 1026932878448541828) (lf 140203773452463) (lf 10469859356)) (node (lf 125906229469349) (lf 6510223437) (lf 1720444884026638398) (lf 16644595832))) (node (node (lf 22541666230281) (lf 3288719401) (lf 16980386013) (lf 3375425)) (node (lf 10268876947) (lf 16845873339) (lf 131407143297191) (lf 3506557)) (node (lf 121508719763613) (lf 1035941177349128326) (lf 1007667) (lf 15301640227)) (node (lf 15503532199) (lf 14698602707) (lf 141304224751841) (lf 15772418144)))) (node (node (node (node (lf 1335429) (lf 17047576702) (lf 1335429) (lf 1335429)) (lf 828759099802157192) (lf 122610110881991) (lf 3244303)) (node (lf 112711552966797) (lf 1532083) (lf 140202833862875) (lf 3342667)) (node (lf 10268893331) (lf 8523341871) (lf 1941739) (lf 138548129792016)) (node (lf 10805780625) (lf 7315529805) (lf 8389615707) (lf 126455112319016))) (node (node (lf 11074084997) (lf 3288703013) (lf 136904298930329) (lf 3440925)) (node (lf 6493974569610265067656) (lf 828761849185206420) (lf 1843297) (lf 3473761)) (node (lf 13745439023113) (lf 581699) (lf 9298226494919463764140) (lf 138548666662936)) (node (lf 1859747) (lf 100949364644900102929432590) (lf 208915598770268) (lf 139650057355316))) (node (node (lf 11208417415) (lf 7449485359) (lf 68725718605853) (lf 3211569)) (node (lf 7748434236364146507923) (lf 12416524441) (lf 1876069) (lf 3375481)) (node (lf 12550627475) (lf 6912925767) (lf 16040960177) (lf 11274616867)) (node (lf 125905692565637) (lf 123709085573265) (lf 1153061709118554334) (lf 17047249022))) (node (node (lf 84122371432583) (lf 3288670225) (lf 139103322218653) (lf 3506497)) (node (lf 99516339658901) (lf 16845856923) (lf 130857387475110) (lf 3408255)) (node (lf 8117414155484147122316) (lf 565257) (lf 2056403) (lf 876579)) (node (lf 15503515783) (lf 14564352197) (lf 3162371) (lf 126459138850916)))) (node (node (node (lf 1597575) (lf 385059) (lf 972895731106496662) (lf 3211543)) (node (lf 1216014783430647814) (lf 169328347856932) (lf 15101321431) (lf 3424599)) (node (lf 14429659287) (lf 17114325179) (lf 1941613) (lf 10939990040)) (node (lf 123705863938201) (lf 14027432133) (lf 17114833147) (lf 138549740404776))) (node (node (lf 11074183301) (lf 11879686309) (lf 6241869907) (lf 3309861)) (node (lf 7674638256168252850312) (lf 12819308711) (lf 193520556818512) (lf 3408231)) (node (lf 153933305774088) (lf 1630403) (lf 13503516619794991923246) (lf 92369446043676)) (node (lf 55528894308389) (lf 14027448463) (lf 1153060609606910140) (lf 15033983072))) (node (node (lf 1122313) (lf 12819243183) (lf 68725718491165) (lf 3424565)) (node (lf 29139004465171) (lf 136901614280873) (lf 129757741859012) (lf 3506553)) (node (lf 1286173) (lf 47834057990151) (lf 15906513073) (lf 548899)) (node (lf 8412526037914533249156) (lf 15101206673) (lf 1148555359906676926) (lf 14362173526))) (node (node (lf 92918464454789) (lf 11879702673) (lf 139103053652125) (lf 3342661)) (node (lf 12147957909) (lf 139100906021021) (lf 6913040425) (lf 83572547584016)) (node (lf 14966595739) (lf 745551) (lf 1728691) (lf 16643981347)) (node (lf 3288670245) (lf 14564237461) (lf 3227907) (lf 138553766936676)))) (node (node (node (lf 1089541) (lf 1925293) (lf 16711885015) (lf 3375385)) (node (lf 11745222791) (lf 103916265447603) (lf 140202699612375) (lf 3277149)) (node (lf 1237139) (lf 17114325167) (lf 13429720636300764741676) (lf 13087473688)) (node (lf 1335331) (lf 8707854109071898083468) (lf 17114816699) (lf 117659824472116))) (node (node (lf 1105927) (lf 12684992677) (lf 14967070931) (lf 3522857)) (node (lf 1812127763) (lf 104465954128038) (lf 8302034753247350751392) (lf 3211631)) (node (lf 7969822186296669536392) (lf 11953940561512599404548) (lf 17114718415) (lf 117658213859356)) (node (lf 99517413531813) (lf 16040845519) (lf 2089087) (lf 15436636262))) (node (node (lf 2751537159) (lf 16040583343) (lf 16980353243) (lf 3162431)) (node (lf 29139004465157) (lf 4228341787) (lf 129757741613220) (lf 3375485)) (node (lf 88521223397525) (lf 127007486173319) (lf 1153052362329948336) (lf 14362001443)) (node (lf 11745435815) (lf 5839151123) (lf 17249067257) (lf 139652339056726))) (node (node (lf 1155085) (lf 11879653521) (lf 69825498701915) (lf 3457353)) (node (lf 12147925125) (lf 139100905906333) (lf 991333) (lf 98965710602256)) (node (lf 999887088542466190) (lf 1794253) (lf 141303956054201) (lf 17046683683)) (node (lf 101716705222823) (lf 118761350267028) (lf 3326211) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449643) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 1540282755446358038) (lf 3547567)) (node (lf 112710479126669) (lf 1482931) (lf 69825364418639) (lf 3244363)) (node (lf 1252013892092182534) (lf 1135011022027194524) (lf 909419) (lf 125353990062096)) (node (lf 10805813401) (lf 1053962173398220994) (lf 140754200232120) (lf 117659019165736))) (node (node (lf 2483200005) (lf 1925307) (lf 16711950553) (lf 3522841)) (node (lf 10035389090457605750792) (lf 103915996881045) (lf 17114587351) (lf 3375457)) (node (lf 1761431) (lf 2621488) (lf 16980484269) (lf 10201423896)) (node (lf 1351843) (lf 6375989319) (lf 1711436586065690716) (lf 15772057652))) (node (node (lf 11208302727) (lf 8707709976289488437388) (lf 1810525) (lf 3309867)) (node (lf 14161191059) (lf 12416622761) (lf 6913040483) (lf 3359091)) (node (lf 10537361555) (lf 1630279) (lf 9372022478413690945710) (lf 136349911810076)) (node (lf 125905424130181) (lf 53331750395921) (lf 141304358985951) (lf 16912449603))) (node (node (lf 1677860873) (lf 3288719377) (lf 15101304989) (lf 3408193)) (node (lf 99516339626131) (lf 12819325083) (lf 130857387704518) (lf 3539325)) (node (lf 8117288054694580748428) (lf 663623) (lf 679987) (lf 15302156388)) (node (lf 127004935774343) (lf 14430134419) (lf 17249050849) (lf 136354475212896)))) (node (node (node (node (lf 1597573) (lf 138555109113976) (lf 1597573) (lf 1597573)) (lf 385069) (lf 119311441649815) (lf 3457297)) (node (lf 918828892453707908) (lf 1466515) (lf 15101321435) (lf 3457359)) (node (lf 118207768879251) (lf 1432213954964701230) (lf 1958123) (lf 139647641436176)) (node (lf 15100813465) (lf 5436448781) (lf 8389615675) (lf 11275165736))) (node (node (lf 13221568645) (lf 3288702989) (lf 1117015867454570648) (lf 3490077)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 1585320401457348688) (lf 3490145)) (node (lf 153933305790484) (lf 680003) (lf 1957999) (lf 139648178307096)) (node (lf 1351717) (lf 14027448519) (lf 141304224768221) (lf 14362001475))) (node (node (lf 13355901063) (lf 4228243471) (lf 68725987057741) (lf 3326257)) (node (lf 1220629) (lf 16711622825) (lf 7315693605) (lf 3408249)) (node (lf 14698111123) (lf 5839052807) (lf 17248936145) (lf 11275624488)) (node (lf 125906229436549) (lf 14027448465) (lf 1153061709118554302) (lf 123159664394326))) (node (node (lf 92918464454791) (lf 11215841098488869093392) (lf 16980353229) (lf 3522881)) (node (lf 10537345173) (lf 9224227824150620029082) (lf 1071983720075411622) (lf 3441023)) (node (lf 8117414157133615890572) (lf 663561) (lf 2056371) (lf 1925155)) (node (lf 8486285992611741450374) (lf 14832787653) (lf 3187075) (lf 15301697636)))) (node (node (node (lf 1335443) (lf 10994736881380318609442) (lf 999917878962077846) (lf 3227927)) (node (lf 9731956871) (lf 169328347856916) (lf 140202833862863) (lf 3490135)) (node (lf 10268893319) (lf 1564847) (lf 68726792429645) (lf 92369177608216)) (node (lf 123705863938193) (lf 14832738501) (lf 16980599003) (lf 139649252048936))) (node (node (lf 13221666949) (lf 12685025453) (lf 14967087323) (lf 3326245)) (node (lf 7674638256168252833928) (lf 12416508055) (lf 193520556802128) (lf 3178861)) (node (lf 119309428007049) (lf 1728707) (lf 17114718439) (lf 98966515908636)) (node (lf 55528894341157) (lf 14966972615) (lf 1153060609606779068) (lf 15301640259))) (node (node (lf 13745036271623) (lf 12819226791) (lf 12839366271999406604316) (lf 3506485)) (node (lf 15944596496389) (lf 136901614280857) (lf 129757741858980) (lf 3539321)) (node (lf 1279038238836817932) (lf 56630687883271) (lf 140753462198480) (lf 1597475)) (node (lf 8412526040113556504708) (lf 1008921229322190992) (lf 141304359002361) (lf 15772336214))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 9298167940976811278492) (lf 3375433)) (node (lf 99516339626117) (lf 103915996946589) (lf 991335) (lf 85771570872336)) (node (lf 12819112087) (lf 12175328519692063703106) (lf 137454121795762) (lf 16644333688)) (node (lf 10920688686960707141640) (lf 14832672917) (lf 3252619) (lf 139653278580836)))) (node (node (node (lf 872488965) (lf 1433763) (lf 14564384921) (lf 3408153)) (node (lf 13892706439) (lf 101716973740197) (lf 14967070935) (lf 3293533)) (node (lf 14429642899) (lf 21475344432) (lf 16980484325) (lf 117657945423896)) (node (lf 303139) (lf 1695823) (lf 16846119099) (lf 123157382692916))) (node (node (lf 1543577607) (lf 11611185293) (lf 16846151899) (lf 3162411)) (node (lf 5570224147) (lf 104465954128022) (lf 9445746397716005191840) (lf 3244399)) (node (lf 7969822190145161576584) (lf 15369609413) (lf 17114718383) (lf 123155772080156)) (node (lf 95119098552453) (lf 14966972559) (lf 1720444884832075870) (lf 1925187))) (node (node (lf 22541666164741) (lf 16040452239) (lf 14832853149) (lf 3277119)) (node (lf 10182728842672787832836) (lf 11585104751532957909018) (lf 1892455) (lf 3391869)) (node (lf 121506840682651) (lf 127008023044231) (lf 140753461969072) (lf 14362632278)) (node (lf 96218610196615) (lf 1761491) (lf 141304358969569) (lf 125359358771296))) (node (node (lf 86321394720901) (lf 797232803100295312) (lf 53332690001999) (lf 3490121)) (node (lf 6641530511650192507012) (lf 851282596235411612) (lf 8120999977) (lf 9664225296)) (node (lf 999903581619568790) (lf 1695939) (lf 17181909208) (lf 17046986878)) (node (lf 101716705222821) (lf 120960373522580) (lf 3350935) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x101240ac34d0809 0x1aaa40bc35308fe 0x12c440cc6210da6 0x72417b82b09037) (w 0xa1c15f40f781ee 0x207e2c585c2903b 0x102a410c5630b85 0x208e30e86090d22)) (q (w 0x1bac34848258266 0x20a637086de904f 0x12c42d3882b8d52 0x20be28b844f105b) (w 0xd12418c57309d1 0xfe41fd851f006e 0x20ce1f085970b66 0x20d620388270c39))) (q (q (w 0x6a41bc567080d 0xfe41fd803701d2 0x20ee2b683fa9073 0x104a41ec5950b65) (w 0x1bac374483f822a 0xa5a421c6dd1083 0x211e2b3884581b2 0x2126147828d02a5)) (q (w 0x212e3d5851f0f41 0x18aa426c18f027d 0x213e354862b8dc2 0x15ec37486eb0d99) (w 0x214e07a83fa90a3 0x18b632a86d30c59 0x1a1242ac6e10ccd 0x10a43c448578db6)))) (q (q (q (w 0x216e2ca85b690b3 0x1ba442ec6eb0d4d 0x15a2430c4b510bf 0x1e4a363c6090d8e) (w 0x8a216bc2d305ae 0x1b4c32a4863863a 0x219e18d82c290cb 0x1352434c31b057d)) (q (w 0x1b442bd486b8a3e 0x2174348486d8c06 0x1aba437c40510bb 0x21ce33688718d62) (w 0x104a43ac8550ca5 0x158c2df4877892a 0x21ee37086a890f3 0xb5c3c082d90f51))) (q (q (w 0x21f62ca85b485af 0x6f40e287f10451 0x1bac332487f834e 0x220e2ed885a9103) (w 0x5ea30ac615020d 0x6f41144885830e 0x222607a8736910f 0x159414185bf061d)) (q (w 0x223607a87809117 0x18ba447c51f0b75 0x3d43d6462f8c0a 0x15ec30286d49123) (w 0x1a9434546058d5e 0x224e10b83770c8e 0x2256287853f0451 0x225e075828b0555))))) (q (q (q (q (w 0x192244cc0eb0035 0x1b3a324c2170bfe 0x226e2bd86530dc2 0xb0a44ec3df07f5) (w 0x129c41f489f83c6 0x185e3658616907f 0xfea444c0ef1111 0x11c41c348a188e6)) (q (w 0xb343c048a388be 0x17fc30d48a58592 0x229e11a82288c37 0x6a454c6e10ca5) (w 0x1e3a3e2c7770f8a 0x14942dd48ab859a 0xbec15548ad88ea 0x22c60ee82c2915f))) (q (q (w 0x1ba2189c3130451 0x1b4c36848b39102 0x16442e148b58cd2 0x22e628f8556916f) (w 0x85a234c4690975 0x126c26146478c8e 0xe5c1c348bb831e 0x9e42b048bd886e)) (q (w 0x114c0ad48bf8a4e 0x6a40d582c09183 0x22be14388ae9187 0x20e2432c8650dc5) (w 0x1b4c37148a39146 0x231e43285aa918b 0x16aa44cc0fd1131 0x14b42ad48c988a6)))) (q (q (q (w 0xff445e83fa9197 0xd0c1a088ca917b 0x47c00d80fd07fa 0x1cba466c3df066a) (w 0xb2c38c48cf8bba 0x148439148d185a2 0x98c1e081b50ab6 0x195419384b30536)) (q (w 0x180430186670d52 0x33c1c386df0dc6 0x22f421f85890b56 0x104c2bb845308f2) (w 0x228c15b82b30e22 0xf7c16887290e5a 0xc82469c8d10352 0x79438b48d58cca))) (q (q (w 0x215642a86de91af 0x1b4c33448d98642 0x110425548db8c76 0x60c0bd83b711bb) (w 0x23862cf857691bf 0x231e22988c70529 0x1cb2471c2b30aed 0x1a9c25884530bc6)) (q (w 0x120420286910c12 0xf6415a85d50e5e 0x15fc2c2834711c6 0x239e2f1857e91cb) (w 0x30c474c2b50309 0xfec01b801b0182 0x15b4473847707f2 0xe041dd83b711ca)))))) (q (q (q (q (q (w 0x12b419a840306c6 0x5542c280510352 0xdc060801a91cb 0x10fc1fc83fb0826) (w 0x238c475c3df0876 0x1c7c1ac83df070e 0x1440d4833511ca 0x161439484e309ca)) (q (w 0x16142f188d291c7 0xd8c46b83790afe 0x14419a88e306f2 0x612469c4e309ca) (w 0x17742d088d785da 0xedc23982b7056a 0x228c41c83810776 0x1440d483350ada))) (q (q (w 0x1c442bf85850e52 0x215c35e483991a6 0xc34469c53506ee 0x16fc227844911c7) (w 0x1b7437785ab103e 0x1a4434a86090c06 0x1cbc240858b080a 0xd8c1cf83b70baa)) (q (w 0x15dc1ec83df0e3e 0xd1c19a82b50566 0x1cb438d872700a2 0xd8c1ef88a291cb) (w 0x23b602881a9066a 0x139426f85e311c9 0x20e42bf858509c6 0x23962ee857e9073)))) (q (q (q (w 0x1bbc477c6d30d29 0xf6446b857691e3 0x19943048691080a 0x98c11d8229064e) (w 0x1204394855f0aae 0x23ce369867a91af 0x7ac15a82b311ad 0x174a46bc1a9056e)) (q (w 0x235e46b872f056a 0x235a47ac5950b99 0x1b2c2fa48d78afa 0x15da47bc0070c86) (w 0xbe411448f98b42 0x23f622383fe91f7 0x12c247dc2f311f5 0x1a141bb88ff8892))) (q (q (w 0xc3429a86bd0be6 0x1aac377881f0b7e 0x162c240871b0e4e 0x16fc18685349203) (w 0x2122481c58b103e 0xafc0c181850312 0xae418888f8920b 0x23e60808729120a)) (q (w 0x23e2482c5150b51 0x241e2de88f987b2 0x1a9c4808391095d 0x1a4434a86090c06) (w 0x18ec0fb43918902 0x9b425a86ab0c06 0x18ec48386f48c77 0x1364202840b035e))))) (q (q (q (q (w 0xd1c19d836d0722 0x1c8c396848103b2 0x12ba1b6c7170a02 0x12043558901089e) (w 0x17c42f986148723 0x2fc20245f3800e 0x102c02e80630be6 0x180c33d869506e2)) (q (w 0x1c4c1a3836d0722 0x1c5c39684810e36 0x101447c840a80bb 0x240437a86030d2a) (w 0xd1c02e83c50792 0xedc1dd839f0702 0x16f4028833506c6 0x176396871f0902))) (q (q (w 0x172031c2ed0b41 0x160426f85e303ca 0xeec1d783b711ae 0x107438f833506c6) (w 0x14427284e31072 0x15bc2ea405d868e 0x180436f85aa817f 0xe4641585aa86db)) (q (w 0x221c15645f3896e 0x19ee14382ac8c77 0x235c2c0805d119d 0xd8c1dd83af076e) (w 0xcd441c841d0e3e 0x138c2728051068e 0x1a56240840480bb 0x111237ac0750419)))) (q (q (q (w 0x8a241cc14b08c2 0x170a17ac2f505fa 0x17fc2fe488790be 0x17fe14580cc8bfb) (w 0xaac188823d0451 0x233e143881d055a 0x15da46bc0e70035 0x24062cf88f9851a)) (q (w 0x1a5a0e6c1cd09b1 0xa3411446978d62 0x24262c585a6920f 0x194a485c5970aed) (w 0x6bc14c487b90f6 0x243e41584b6921b 0x244625888730641 0x16aa437c86f0961))) (q (q (w 0x21d4190491391b2 0xe1a48ac29710eb 0x157c2ac83af0a52 0xe442584917866a) (w 0x157c11d85568723 0x246e42e84b09233 0xd8a48ec41d0afd 0x247e19a85d3076e)) (q (w 0x100c48f82b50b01 0x8a248fc4e500a2 0x173412989218b3a 0xebc1db855f1232) (w 0x247c48e87d706c6 0x139402881a9066a 0x248e42a85a8923f 0x98c28a8925864e))))))) (q (q (q (q (q (q (w 0xebc2c5855f0aae 0x14419a87dd06c6 0xebc2af492789ca 0x24ae19a83631253) (w 0x19942af8263064d 0x18e0318576925b 0x1824348840507b2 0xebc1db8185125a)) (q (w 0xcd41b183810706 0xd8c1dd85a3068e 0x120415a82b70566 0x249c2718051066a) (w 0x20a430f492789ca 0x36422981350b5a 0xb2c3a587ad125b 0x94c11485150292))) (q (q (w 0x6a42af89190aae 0x1ac433f492f901a 0x24bc15b88e88cff 0xeec1d783b700d6) (w 0xcd4493879706c6 0x24aa474c4e500a2 0x139402888e903fa 0x23a60c4817e83fb)) (q (w 0x4d4313c6070c4d 0x7f648e81fc924f 0x172495c49f0825 0x4ca0fec91f03fa) (w 0x7f42c0492f8202 0x24c62fa800683fb 0x206c09a45f78bee 0x24ce22180cc9037)))) (q (q (q (w 0x1e0449ac5010f41 0x24e60a4817e926f 0x238249dc0650265 0x1924361493d87ca) (w 0x250628a855a927f 0x40409749438782 0x251e1e0855a928b 0xafa4a4c06b0e69)) (q (w 0x252e0d481eb120e 0xaa24a6c5010f01 0xba42bb494f850e 0x8a44a5828d12a3) (w 0x18f24a9c1eb0352 0x784114463d8c0e 0x255e18485c092ab 0x85a303c6070cb1))) (q (q (w 0xb2c33d48f791ee 0x1674148857692b3 0x190e32182168523 0x8a24adc68706ed) (w 0x18ea178c2f705e2 0x18ee289856f05ca 0x1fdc4aec5010f2d 0x17742f1881292bf)) (q (w 0x8a42cc88f892c3 0x6a42af891904a6 0x25960a5844492c7 0x135a4b3c59b0942) (w 0x1b8430f49698a3e 0xd4155496b8ca6 0x25be016807a92db 0x8324b8c23d0555))))) (q (q (q (q (w 0x1b1433e49738056 0x1bea311c6230cfb 0x253a4bac1830312 0x52417749778596) (w 0x1ac03386fa92f3 0x25f640c84b692f7 0xb2c40e497f826a 0x260e29584d69303)) (q (w 0x170a4c2c5e30b01 0x17b400349878aca 0x14043fa45ed8bde 0xaac01a88d68bdf) (w 0xa1c16582f112ee 0x2626065857691af 0x1fd24c5c06b0269 0x26360d781b509b2))) (q (q (w 0x17524c7c1010815 0xc244c049918636 0x21a24cac1011327 0x24824cbc2870596) (w 0x12842ea49218a26 0x7ac46b49998b36 0x1b4c31048d78352 0x1a524cec6691337)) (q (w 0x173a4cfc4811236 0xcd41b149a18b2a 0x24a44d2c91d1347 0x269e12984e500a2) (w 0xbd4171824505fd 0x15dc1f585b70b66 0x14d4185893e87d7 0x24fe2df85c304a2)))) (q (q (q (w 0x6124d4c0610269 0xfae4b1856d07d6 0x6a415a82b3056e 0xe0c1dd83af076e) (w 0x144201833506c6 0xc9c440869092c7 0x15fc27189629103 0x13942c089a70596)) (q (w 0xebc1db83ea92c7 0x10744d187d70776 0xb2c15b82b50566 0x1440d489a712c6) (w 0x16042bf84e309ca 0x258e4ca882087d7 0x1e5a1f5c5e307d5 0x15dc2ea83d9133e))) (q (q (w 0x114c11482e505c2 0x25641558735047a 0xd1c19a828711ae 0x138c27280510352) (w 0xd8c1db81eb0f22 0x22642c2841d0f0e 0x1e5419a81a900a2 0x60246bc3eb03ca)) (q (w 0x58e1fd816502c6 0x58a0b2c2cb11ad 0x15b42d085d30afa 0xedc1c083eb09ca) (w 0x58e028833506c6 0x232c0c0c34309b1 0x15dc1f188d78036 0xa74151830502c6)))))) (q (q (q (q (q (w 0x6a444c84e309ca 0x964110821907d6 0xebc1bc825304ae 0x144111833506c6) (w 0xa7614588d682c7 0xebc1bc8899055a 0x232a46bc33506c6 0x265600d88cb839e)) (q (w 0xebc1bc857707c6 0x235c150833506c6 0x864111825302c6 0x14427284e307d6) (w 0x1ac09948d78352 0x235c2ee85a0934f 0x8841f581630b02 0x88c19a83630702))) (q (q (w 0x228c182416380a2 0x58c1ac841d07be 0xfac02881a9066a 0x58e11182210432) (w 0x1aac25b83c11199 0x40409986210c06 0xfec209806b088e 0xd6420e83df117a)) (q (w 0x22641f5805d09ca 0x59419a81a900a2 0x228e11182530432 0xd8c272857d1251) (w 0x2652466c051066a 0x235e15582b10516 0x156a14ec29f0539 0x74c1f183fd09a6)))) (q (q (q (w 0xa7415788cb0036 0x138c27288d7119a 0xfac0f281a91132 0xde40b182530432) (w 0xcd44518363075e 0x4ca0b1c0510446 0xa760358327133a 0xa7214fc8db03ed)) (q (w 0x73c296855b04c6 0x26041f181010036 0x8a417282e10aee 0xd8c1bc8383075e) (w 0x1614155823d083a 0x58c165828712b2 0x6a419a889902ca 0x17427184e500a2))) (q (q (w 0x36c09a416387d6 0x16a4131894282cb 0x1a9c36e8327096a 0x1444d1429d8cca) (w 0x134e04280b28707 0x226614b85650b55 0x228e30086530dbe 0x107447648cb8d52)) (q (w 0x98c4a048cd8706 0x12d246bc3270b52 0x23b620588db90ba 0x2ca494c281057d) (w 0xd0c3fa494184f6 0x57c0ae83ff0a02 0x15d414788490036 0xcd415f88df030a))))) (q (q (q (q (w 0x7343fa4943895a 0xf8c1f6801b0a02 0xc442d082290aee 0xcd42c289430572) (w 0x73640480510352 0x1fd415cc3430801 0x187409a8501019e 0x6c34884470c12)) (q (w 0xf641f18695133e 0x18c0358347066a 0x15f415a82b3030a 0x12044128101039a) (w 0xedc03585dd12c2 0x6a41a383810776 0x1740f584e300a2 0x1f6c0f287951012))) (q (q (w 0x211c34a406387d6 0x182430086910ca6 0xd8a0e6c61d0c3e 0x18e028833500c6) (w 0x14044c6833f0fe9 0xe1c30086530536 0x15dc09a88eb0c3e 0x1ac3a482b301b2)) (q (w 0x10741ef88cd0b0a 0x20243ca806306b2 0x138c02881a9066a 0x18e02e81e507d6) (w 0xcfc404c5010e81 0x111c22983f90e6a 0x23ac46683870722 0x15dc23c85130b12)))) (q (q (q (w 0x161415b82b30826 0xcd41ac841d07be 0x79427180510352 0x10fc25548eb80c6) (w 0x6122e3c3b70b8e 0xfec01b801b0186 0x250e02881a9066a 0xa6c05181f312e9)) (q (w 0x195409a8327096e 0x180c30f86670d52 0x16ac36f86e30c02 0x7ce256844708ee) (w 0xad40f9894307f1 0x16820f9c585056e 0x254c15f821b0b92 0x17262b7856d0a26))) (q (q (w 0x235a4a1c2630ab5 0x180430186df0cd2 0x404097861f0c42 0x138c0f9857d0b92) (w 0x12b42e385890ada 0xebc1dd838106f2 0x79403188eb0706 0x7ce272805d07d6)) (q (w 0x180c3348943064d 0x2ac0b448d78c42 0xb9413f894902da 0x156c2d0821b05da) (w 0x145446b81330bba 0x144c2d585a9088e 0x14b2055c1010b12 0x17742ad85a10436)))))))) (q (q (q (q (q (q (q (w 0x250e1a188d78a26 0x2c42b384090e05 0x13640d78031052a 0x111c25b80a311ae) (w 0x47400d894307fe 0x4cc193805504c6 0x187c33386a90caa 0x182430086030d22)) (q (w 0x2ac36e86df0dc6 0x15b41a383350202 0xbb4066801a8157 0x177446b85a10686) (w 0x180e2b7856d0a26 0x11dc0c2815f0305 0x17242be82b507f6 0xebc0f980cf0156))) (q (q (w 0xe0c1bc83810776 0x6a4256856d0b8e 0xfac27184e500a2 0x18c02e81eb03ca) (w 0x13643fb40ab91d6 0x1e5c0d781b502bf 0x16a42b2858b052a 0xc9c131855b0a2a)) (q (w 0x7ce32886650dba 0x9b40c181890e1d 0x171e19083270612 0xa5428081af02bd) (w 0x171c33386010ca6 0x158c2b284090202 0x1fdc3a584d5120a 0x188409a850101b2)))) (q (q (q (w 0x19a437086d30dbe 0x6a0afc06b0cce 0x47405980b50052 0x1c3c13185c70312) (w 0x1d2a2e3c32704da 0x156c28a85c7125a 0x1ac0af832704c6 0x1a440d487970fba)) (q (w 0x262a0afc1f30dd6 0x4040c145c781b2 0x1cf403581890266 0x33c1ff45c98e06) (w 0xf642238601852e 0x120434a84b10ace 0x196436f86e10d52 0x1722304c6e70ce2))) (q (q (w 0xeec1db826d0b8e 0x1b8430f805d06b2 0x156c28a85a90dbe 0x162c27283af04c6) (w 0x16a4304878700c6 0xc24131855b0a2a 0x1bac3488321064e 0xd640af858b03e6)) (q (w 0x1741db83af0776 0xcd402884e309ca 0x24fa2e3c063068e 0x1e1c3c584810a32) (w 0x1726282858b0e9a 0x18062b383d90c01 0x1a54304c5010fa1 0x111c26a85c90c02))))) (q (q (q (q (w 0x1b7c2d485ab0a2a 0x171c33386e10ca6 0x1a44374815f0b16 0xd1c26f81f30dd6) (w 0x13942718051066a 0xeec1d783b7073e 0x1774031805d06b2 0x1e1c240879682bf)) (q (w 0xcc058870683e7 0xf8c00d8343005e 0x180c14a82810aee 0x4d408080cf03ea) (w 0x9b403585010266 0x1b9c338865903e6 0x17742ad85150b5a 0x1aa419384b104c6))) (q (q (w 0xcd40d486670c3e 0xfac27284e300a2 0xeec1d7838106f2 0x57c031805d06b2) (w 0x171e28087f683eb 0x6bc2ee84d712bd 0x15942c58515052a 0x194c36f85ab0b5a)) (q (w 0x18c27181f50dc2 0xf8c147857683eb 0x40c08289308b93 0x120434388250d96) (w 0x1edc3f787d106ee 0x1ac28087f70eca 0x1af437489028c03 0x1a1414e86db0dd6)))) (q (q (q (w 0x1e5c0f983770b16 0x7430087830f1e 0x17742e4801b0686 0x114c22784490156) (w 0x6a4031815f03ea 0x14419a834709be 0xd641cf84e509c6 0xf6c4cf406380ba)) (q (w 0x162c1c840ab8892 0x51c066415f8902 0xf8c14781f581d2 0x1c00e801b053b) (w 0xddc34386cb0bea 0x57c229844f0e6e 0x40408181050156 0x17743d68481104a))) (q (q (w 0x1e643d2878100d6 0x18c3ce87ab0ea2 0x14419a83470352 0xe7c0b183eb00ba) (w 0xc542ea406386b2 0x18e0f280628157 0x1d2406c81cd0269 0x246413f81830312)) (q (w 0x174c03588130abe 0x7ac15a82b70f2a 0x16043d587db059e 0xeec1ac806303fa) (w 0x13941a383b7075e 0x18e0b183eb00ba 0x12c406789270d65 0x104c0358479117a)))))) (q (q (q (q (q (w 0xf7c16782b70f02 0x14419a8363083a 0x233439b84530f4e 0x161447587ab0f4e) (w 0x17419a8363083a 0x18c4d2816307d6 0x195c44c405d80a2 0x10942c240638dca)) (q (w 0x2ba0e6c2d102c7 0x10ac2c241fd80e6 0x1741b1c2d1056b 0xfae21288e680bb) (w 0x1e52271c14b02d1 0x21d414a45f58a02 0x180e16c82b48c03 0x15da310c3df0825))) (q (q (w 0x12da175c2ed05d6 0x19b435883c90d5e 0x1a8a329c26d064e 0x1226244837710ae) (w 0xc020fec07f03f9 0x167405542e385c6 0x195613683268157 0x44c18d80bf10d1)) (q (w 0x196609588d0817f 0xc1a343c23d0609 0xafa181c3030436 0xb442c043078226) (w 0x1a8e213857e8d23 0x1abe02e891f0fd6 0x135a369c2cb0b01 0x1faa36fc4d90732)))) (q (q (q (w 0x1774357805d0bd2 0xf7c1fe46af8d5e 0x4740a681848dd3 0xb4418346eb8622) (w 0x215e20e8584860f 0x160243ac0990169 0x132427548998bd2 0x23362488410917b)) (q (w 0x235e143896d12ed 0xb02475c49b0ba1 0x224a481c04f00a2 0x13a248fc5310a66) (w 0x124426149278992 0xd1c277492d8796 0xb8434349318a5e 0x982343c2ad0556))) (q (q (w 0x7ac15e49438132 0x1b4646286d092a7 0x209c36648c58b56 0x25d620d862092db) (w 0x229a4c6c51f0b69 0x12427548a784aa 0x267e07a83fc932b 0xab24d2c56b0b9d)) (q (w 0xf7c4cf49ab8ae6 0x17f62fe8006933f 0x60a4d6c1ed0581 0xc6418949af8132) (w 0x26c60e782ac8627 0xb024d9c25b0579 0x26d6143881d04ae 0x19ba4b8c9710559))))) (q (q (q (q (w 0xf5405b466f8ce2 0x233e4da88ce936f 0x15da4dcc58b0b55 0x13415e49bb818e) (w 0x26fe23283fa937b 0x4ea4e0c4c909cd 0x162c2e049c38226 0x15ec45a8324938b)) (q (w 0x174429f8920938f 0x44c43449c98ba6 0x218c4e449cb850e 0x136a431c5370156) (w 0x16824e6c5b30ad6 0x143c2a345a18a26 0xd8619a83608a8f 0x132a1b2c33506c9))) (q (q (w 0xccc1a244cb8672 0x7be0d481ee868b 0x74a296c50d0a59 0x69c0e841d3834e) (w 0x7560d381d483a3 0x272a0ebc1a703ad 0x107c4cf49cb8592 0x229e0d388a6933f)) (q (w 0x76a28ec5050a39 0xcac19e41db8342 0x14d62838534867b 0x235a0ddc19f0375) (w 0x64c0fe48d78596 0x7f610e89168327 0x247a419c3851065 0x17ec00349178a0e)))) (q (q (q (w 0x17c62f880068bf7 0x85a003c5f9000d 0x190410b45f98c7e 0x85e32282168c7f) (w 0xdda16fc65b05bd 0x1a141bb46418d06 0x196e34483768c8b 0xdda341c68b06ed)) (q (w 0x1a3c1d643778d1a 0x1b843648568875b 0x183e362860e8ad3 0x18921d6c6c50759) (w 0x19c416f46258d62 0x197636c865c85bf 0x19022fcc6d90bf1 0x1b6c31846418db2))) (q (q (w 0x17c636d85f08c63 0x191231fc6db0c7d 0x1b2c31946458db6 0x1e36080068c67) (w 0x196a10bc6c1042d 0x1a94314465b8d82 0x19c6352869e8c53 0x1a0a2fdc6a50bf5)) (q (w 0x198c33046838d4a 0x18de33186368cc3 0x184a31cc6630c71 0x198c32746138cc6) (w 0xdfe1bf801a8c9f 0x6a19bc3370035 0x1d5c00d43338666 0x1a163e0801a8cc7))))))) (q (q (q (q (q (q (w 0x6a194c3290035 0xce400d4335866a 0xdee1bd801a8673 0x6a1c2c3850035) (w 0x1ee400d46898f0a 0x1a363e4801a8d17 0x6a347c7cd0035 0x1ef400d469f8f62)) (q (w 0x1ac638e801a8d4b 0x6a360c7b50035 0x1c0400d46c58f36 0x6e39d801a8d93) (w 0xe1a00cc019070d 0x3c1c346cb8eb6 0x5600a8386801f 0x132a1c3c7730d95))) (q (q (w 0x67433144cb835a 0x1a163b886848cc7 0xce2194c7590651 0x1d3c3444339835a) (w 0x1a2e3b3868a8d13 0x1a3a346c77b0d19 0x1d7c34f468f8efe 0x1a963b586a48d3f)) (q (w 0x1b02358c7150d61 0x1d4c36246c18ec6 0x1b2637c86c88d8b 0xb0a00dc7330035) (w 0xdf441946cb9296 0xa1414188f68db3 0xa6c14b81b30db7 0x5400c87c48dc3)))) (q (q (q (w 0xcca37cc805001e 0x1f12380c117021a 0x13aa38ec117021a 0x9e417f473b83ca) (w 0x16ec2d985610b32 0x9142db47578a3e 0x25c418282aa8eb7 0xafa2cec56f0b3a)) (q (w 0x22d419047738626 0x3cc34447858af6 0xd343d1479b81ca 0xf741a785f68f63) (w 0xab23dac4070816 0x13f43fb47b98386 0x1f061e584ba8f7b 0x13f43d047c9892e))) (q (q (w 0x20ce27e87f48f9b 0x13a245ac8b50af5 0x247e29b88f783ca 0x111c258494b8992) (w 0x274601a82a8939f 0x22da4e9c5950ba1 0x35c09a48b788fa 0x1c30c810893ab)) (q (w 0x275e14489788c33 0x165c24f83e51071 0xf9c08f80cc9073 0x39e07381470516) (w 0x1be24ecc47d0961 0x16642db49db893a 0x1e003861093bb 0xfea4ecc44b13b1))))) (q (q (q (q (w 0x1be24efc47301f6 0x17ea4f0c4a5093e 0x5434749e381a2 0x23f24f2c80d001e) (w 0x16a440348fd819e 0x169a4f3c5050a16 0x163c2d549e98a16 0x27b623886f893d7)) (q (w 0x27be08f81250f89 0x27c6125824d0b81 0x27ce125824d0b89 0x10524fac287055d) (w 0x14d42df49f7824e 0x250e18b894293f3 0x274a4fdc5d911e9 0x186c1bb49fd8636))) (q (q (w 0x193e32783768c37 0x3824f4c50513d1 0x189c36b4007800e 0x280629b855e93ff) (w 0x1162501c3c312b5 0x196c2fb869d01a2 0x141c2df4a0592b6 0x164c2e14a078a16)) (q (w 0xf7c1ff4a098616 0x28361d285be9417 0x16a2507c483096a 0xc2c1904a118a32) (w 0x1e05d80069427 0x1a2a50ac0390665 0x285e0078019002a 0x175250cc2310b59)))) (q (q (q (w 0xcec5054a1b8a6e 0x287e312812e943b 0x13b2510c0fd0d19 0xc242e14a238a6e) (w 0x28560d38a14944b 0x14d2513c1270589 0x164c2e04a298d7e 0x28b629e88f49457)) (q (w 0x2ca43ec52710f9 0x255a517c09b079e 0x176442d49578a5e 0x1a0c35d851c9463) (w 0x28d636185349467 0x191a51bc8190265 0x13a251cc26504d2 0x1c2a51dc53b03d6))) (q (q (w 0x21042e14a3d8312 0x197c1874a3f8cca 0x197e2b585d4861f 0x140c520c5010fe5) (w 0x29164f784129487 0x1062523c66f0641 0x28fc1904a4987be 0x292e5048892947f)) (q (w 0x29364cd86690641 0x4d2527c3110451 0x118437c4a51933a 0x16642dc447588ea) (w 0x29562cb86f894a7 0x8a252bc52f0b7d 0x166427584e704b6 0x16ec2db85270ad6)))))) (q (q (q (q (q (w 0xff41cb834494b3 0x296e00580eb07f6 0xf3c23b8189015d 0x26e252ec3810136) (w 0xb2c42b48d991b2 0x298629d84ec94bf 0xd12531c0151429 0xff41cb8a65801e)) (q (w 0x297c5214a6787f6 0x29a62ee891c9487 0x29ae2e6856b09cd 0xc82489c4531225) (w 0x11f434149239246 0x11f44ad4a6d8906 0x644f24a6f8906 0xd6427649e5901a))) (q (q (w 0x10741fd4a718a72 0x21cc2584a7387be 0x29de093886894eb 0x12da53cc3b90ba9) (w 0x114c25843c7878e 0x4d440c84b494f7 0x3ec07e801a9033 0x29fe075833494fb)) (q (w 0x29f242ac855064d 0x14442654a7d81d6 0x27464e882aa8997 0xcda540c43b0b41) (w 0x217c2df4a8387ce 0x162c2df485f8962 0x1494237883c950b 0x9d404c80b2950f)))) (q (q (q (w 0x14fc18e85ce9513 0x2a2e18b89528b9f 0x2a3607d82f10555 0x2b2521ca430c11) (w 0x193c1374a8f812e 0x2a46163878a8c9f 0xc82549c605096d 0x33c5054a958612)) (q (w 0x2a661cc8344952f 0x1e2a54dc055040d 0x2a7e3c98a9d89fa 0x2a8605a80290165) (w 0xe641a280f70a59 0x14b6135832681ef 0x15ea551c4fd0e81 0x1abc2744aa58d9e))) (q (q (w 0x12d2357c5bd09ce 0xa40474aa78792 0x1a22014c0b3016a 0x16ca088c10b0222) (w 0x11942004aa98bce 0x2ab628f85b29557 0x21da557c3af1345 0x2652211c423022a)) (q (w 0x20ac2594877808e 0xb04023813c8967 0x12c442e84069057 0x26561a6886e90bb) (w 0x207c2c5836d0dd9 0x158c1c8436d88a6 0x96c27281ee9563 0x209c40a4ab380a2))))) (q (q (q (q (w 0x104c1db8364956b 0x13dc3c64ab7882a 0x2aee4d584d89573 0xffa487c90f0b59) (w 0x20c415e4abd87c2 0x148c0e584d6957f 0x139c02e84e89583 0x2b1626484d69587)) (q (w 0x1602563c61306ed 0x132426a4ac98bba 0x26ce12e89b29597 0x2b3608e81230d11) (w 0x1a22567c3df0829 0x22f2568c0fd01d6 0x26f44c04ad383da 0x221c25849bd850e))) (q (q (w 0x2b562648ac2910f 0x1ed408181050bf9 0x7ba56bc95b06ee 0x4a45674ad984a6) (w 0x11ec1ed885c95b7 0x28641934add8892 0x2b7e42885c09433 0x19c37f4ae18b16)) (q (w 0xcb41e083d506e2 0x25b42bd432b8656 0x2b8e264857692db 0xfea50fca1f0cad) (w 0x174a01bc3f9006e 0x1b342bd4ae58a7e 0x214e214885295cf 0x12f2574c4fd0f6d)))) (q (q (q (w 0xf542604aeb8322 0x1022577c5e715db 0xcb40808af192da 0x25b42024af3865e) (w 0x286050818292db 0x1e0a2e6c5370b99 0x107c41f4af58a06 0x125c2e9483f87be)) (q (w 0x3c1944af78a7a 0x178445d4af98032 0xed61da81829177 0xffa57dc24103a1) (w 0x12640504afd8686 0x14f425485d28143 0x2c0623985b895ff 0x1052581c34315d1))) (q (q (w 0x104a582c413076e 0x18b40ac4b07883a 0x291c379462d852e 0x274e2eb89d2948f) (w 0xe5e1fd839707f9 0xb9e17682e70ba1 0x1a8a176c42d0b09 0x13c209442d8bbe)) (q (w 0xf7c20e85df8822 0x2c2e20e88e69613 0x15fa586c1250831 0x10862108b0f8bd2) (w 0x135a588c04d0829 0x19c0994b138546 0xd6e1ad8418962b 0x22f258bc4f70f75))))))))) (q (q (q (q (q (q (q (q (w 0x15ea58cc35f03ce 0x62c39c4b1b8daa 0x2c7e1f183fa963b 0xc9a57cc01515f1) (w 0x1efc57c48b5916a 0x2c8626484d895f3 0x2da591c8610b89 0x1562592c3d3010e)) (q (w 0x1dc1944b278a82 0xd942084b2980e2 0x2cb60f382089657 0x227607a841f1139) (w 0x1612495c3e51255 0xf942094b2f85a2 0xb0c14688a69663 0xb34104820b0582))) (q (q (w 0x140c3dd878303ca 0x46c599c7bf09ee 0xca259acb2f0f86 0xa3c02384d9005a) (w 0x2cde15f82c30ae6 0xb0259cc2cd15e9 0x7945948b3b851e 0x13dc28187bb0f06)) (q (w 0x1f0c59a811b167b 0x2cbc3e18b39165e 0x136457d84d4966b 0x1f0a59fc57115f7) (w 0x1eea59cc2d11672 0x6bc26c84c909f2 0x2d0636b86070536 0x4f426c80cf1219)))) (q (q (q (w 0x21a459b82810ae6 0x1a5408087cb0636 0x1b3430388270812 0xcbc196857b0dae) (w 0x4f659a87af1672 0x25b424089cb0f95 0xcbc196813d0f32 0x4f63d98b350f5e)) (q (w 0x1ebc59c8af31099 0x1e0a426c13d166a 0x33c0728b291682 0x2ce409e818f0276) (w 0x9b437f490d909a 0x7140cc83270f06 0xa1c07a82ad0276 0x4f459c890d0f32))) (q (q (w 0x4f62bd86d70cde 0x4f40868b2915e9 0x794104413d909a 0x4f42c287c28dff) (w 0x45c415413d9672 0x213618d82c49057 0x4dc486cb3d1665 0x4de089813d1666)) (q (w 0x16ca4e5c5e7111d 0x2bce2ca851f0bb2 0x4f409b842b0f85 0x1f2c29b80be826f) (w 0x1eec4b684790902 0x2fe278832f065a 0x2fc09ec2b50f85 0x1e0a05fc1370f6e))))) (q (q (q (q (w 0xb4416687c309fe 0x4dc3db80bf12db 0x2ca609b8ae8817f 0x1f0a599c05106c9) (w 0x1edc4b68b2902c6 0x2fe05f87af026e 0x2fc3d982d105d9 0x2fc59487c2817f)) (q (w 0x4de23283f8817f 0x58e23285db1079 0xab24b6c1e50581 0x63c09d4b2981ea) (w 0x2cde1408296966b 0x2ce415a890d0f85 0x24345818700921b 0x2ce409e80bf0eb2))) (q (q (w 0x71407182ac817f 0x1c0624b8a2c827b 0x10ba486c23f03a1 0x2c5a516c0bf095a) (w 0x211439c4b0383ca 0x268c02581830316 0x1eec27484eb0772 0xb14140857309ee)) (q (w 0x2c0c23c80bf0e36 0x2ce629184d69607 0x13dc3dd8b3d8992 0xc5c18882290382) (w 0x1ecc28187831606 0x15e43df8759145a 0x40420286d70c0e 0x15ec36688270812)))) (q (q (q (w 0x2ba43d7832d065e 0xb041638af4945b 0x4045168799050e 0x28b40f28af4945b) (w 0xcb457884f70f76 0xaaa516c7af065e 0x167c2e44af1858e 0xcfc50a822915f2)) (q (w 0x1d6426b84d50382 0x240457c4af58f7e 0x2bd429185210452 0x13a41ac835f0a76) (w 0x1efc3ac84c9117a 0x1e0c57481e507be 0x1d665168b170a06 0x1efe16381c50cf5))) (q (q (w 0x2a0a480c31513ad 0x105e20b841306be 0xbd429d82730ab1 0x9cc10549d78b76) (w 0x10cc1bb4a2d83c2 0xe40e84a838726 0x2bd626a823d15d3 0x16cc2b58af989ae)) (q (w 0x2c0e2f1851f111e 0xab258bc4c90e75 0x2d0614382cb01f6 0x294e11482f514a5) (w 0x3c00a80190d61 0x3ac2ff47298e52 0xc4c4d04b4387c6 0x9141708228968b)))))) (q (q (q (q (q (w 0xa5a5a3c5b70b66 0x162c46446db8db6 0x67c0d182949193 0x1dbc0ce88ce9693) (w 0x4d409980cf0202 0x258c2024b4b8596 0x1acc25a83670816 0x187431388271082)) (q (w 0x258e240806b1696 0x4bc5078ac701c1 0x1a5c31386a70de2 0x113c2298699104e) (w 0x14001885d080e 0x162c240876d0eaa 0xe542ad400395ba 0x1efc13980f7068a))) (q (q (w 0xffc01c89630e9a 0x2d044d98391088e 0x1dbc0ce8a8d01f6 0x162c24082cb050e) (w 0x114c1c840058ef2 0xf64002873101c3 0xa4c3bc858b0006 0xb2c4c240038902)) (q (w 0x3de523881e800b 0xc08089810612 0xe24080050ef2 0x43433180f11361) (w 0x290a4b1c287022e 0xba44dd40038006 0x79411486630996 0x1dbc0ce81bd03c6)))) (q (q (q (w 0x72c52749bb850e 0x2936526812e949f 0x26f418480cf0202 0x3f43314ac78596) (w 0x23e2563c0c1158e 0x198c11480cb05ca 0xaf40e784c903d6 0xc243b28769137a)) (q (w 0x19b4190850109f6 0x67403581330c4a 0xa1c15589710ede 0x40456382cb12b2) (w 0x266c02a8b4a8197 0xc8445386690416 0x1dbc15e830905c2 0x26225a5c2cb050e))) (q (q (w 0x794331863b0996 0x70c5a5804d03ba 0x674065874d0f7e 0xb2c56389590556) (w 0x3ac343404d850e 0x26d43b7898105e2 0xa1c0268005033a 0x25cc33140cb8596)) (q (w 0x1a1c16081e30196 0x8dc002828705e2 0x26041708229047a 0xb2c02689b5033a) (w 0x13ec3b440cb8ede 0x3f433181ed0c77 0x1a1c065874d01d6 0x143b7819d05e2))))) (q (q (q (q (w 0xb2c14382c1136a 0x26ea002c04d1302 0x67452740cb838a 0xa1c00282a90ede) (w 0x1344c082cb136a 0x1d84001877c92e7 0x16044b985e90bba 0xaa416080cb0e9a)) (q (w 0xa1c00282ab11ae 0x1344c082cb136a 0x1616582b48007 0x1ee2001c0030e26) (w 0x78c331404d81fa 0x1efc09e82c101e2 0x1da2065c28712c6 0x44c16081e509e2))) (q (q (w 0xb1c0658765050e 0x2542065c0030eea 0x6f40e282290996 0x4d23dcc76f033a) (w 0x15446bc57b13fe 0x8a41548237041a 0x67406387b90622 0x33c06587130ede)) (q (w 0xb040f2881d136a 0xc3ba82c7050e 0x8a411b89d0818f 0x70c015820d0622) (w 0x20740f180c70cc6 0x1dbc0ce82c1136a 0x2c6a015c2c7050e 0x67609780c78c4a)))) (q (q (q (w 0x1dd401582a98202 0x33c06587130006 0x77418b82c28057 0x1efc27e87648197) (w 0xae00187750056 0x1d323b7c1eb124d 0xc3ba802b0a06 0xae43c84068007)) (q (w 0x7143dcc51f1589 0x21e629b89a08f7f 0x1a8a493c57b0ee9 0x12042df49638bd2) (w 0xf2425b49738b16 0x26ee0f08a609313 0x27fe27483b91345 0xc3a888a91691))) (q (q (w 0x2b542808764949f 0x1d8427d87690a6e 0xdc2530c5dd0d46 0xcec1a48487141a) (w 0x1da435b8acb0c82 0x140427d87650a3a 0x1db43aa821100d6 0x16a421a83930a2a)) (q (w 0x1df42c589b90d8e 0x19e40d281a314c2 0x181c37386510dda 0x1b3c2bd87751692) (w 0x10d60018751149e 0x15ec3ba82cf0e9a 0x249a33cca4f0d9e 0x1b3c33c871305a2))))))) (q (q (q (q (q (q (w 0x293c5524679949e 0x7941848abe8d8f 0x1df44b983210a5e 0x293c37686670bba) (w 0x1d842c084350e9a 0x1dd433c8585084e 0x113c32749278d8e 0x12c455383db064e)) (q (w 0x1d8429884810d2a 0x161456484270efa 0x1db43aa82150422 0x1da41a684e1069a) (w 0x6940d08435124e 0x1ad435486930cce 0x1b1c3ba8679149e 0x68415a87128343))) (q (q (w 0x68633c86c70eea 0x16120d2c5370d5d 0x13240d24211859e 0x10d61678580842b) (w 0x2b2a270c5e50d45 0x193e581851f07e6 0x140427d87650ed2 0x15fc167874d0006)) (q (w 0x178c0d087790b02 0xa520d0c1a10ef2 0x1abe0cf86799136 0xc3a881a10eea) (w 0x9c443a41a18346 0x1ad61d884c484e3 0x12c2363c38b08b1 0x68c35747138902)))) (q (q (q (w 0xe842b186948d5f 0xa344bc4755941e 0x102c498802a8ecb 0x2b6c1af863a8ed3) (w 0x29cc01b80e90cc6 0x1b9c39889b9088e 0x2d242c58607118e 0x17743bc87610efa)) (q (w 0x67c0d185e30bd2 0x6843ae841d07be 0x1d7448e80030ea2 0x8443a6419f8342) (w 0x6843ae841d033e 0x67c3578774833f 0x16ea001c0030ea2 0xf442b0419f8a4e))) (q (q (w 0x106c4df41a18a4a 0x14bc4a341a387be 0x2fe05f871a8c77 0x2c1a331c2cb1379) (w 0x176443c46af87be 0x1cc62f087c88e37 0x4f23a6c5051505 0x117436c413d85a6)) (q (w 0x16762ca859c8db3 0x2972195c32b017d 0xa2c09e475186f2 0x1d761f18a5a827b) (w 0x35e00180d713c5 0x2ae23b0c01914c5 0x1784576476d8a06 0x149c13d85608eeb))))) (q (q (q (q (w 0x160e16585828ef3 0xd341ee81030811 0x1f263f88a168efb 0x21e629382f90b75) (w 0x102244dc103080d 0x3f453f4927869a 0x6140c38152928f 0xd8402949798306)) (q (w 0x17521b0c25f0a82 0x1ad425f49bd8a8a 0x26fe2eb88f48d6b 0x11ae1e8846b0981) (w 0x2bc24f1c41b026d 0x23142bd4a0d850e 0x125408f8416918b 0x16fa50bc0170016))) (q (q (w 0x224a527c591090a 0x296e0018485090e 0xffa52ec5db13f9 0xe2c2584a618ae2) (w 0xc49f4a63896a 0x245e0018916927f 0x17b2370c0030dc1 0xc2f845ed8006)) (q (w 0x17f600185fc8be3 0x17ea2fbc0030bed 0xc32345fb8006 0x192600186488c8f) (w 0x17e2321c0030c85 0xc31f45f98006 0x85e00182168c7f 0x18623dac0030f69)))) (q (q (q (w 0xc52546198006 0x224e00188929497 0x281251cc0031471 0xc0034a058006) (w 0x29fe0018ad6800f 0x1582001c0030db5 0x224a36dc2630782 0x107c3ec4a838786)) (q (w 0x10ac38f4aa58e56 0x2a965528abf883a 0xdda563c5e30869 0x196c34e4ad794c6) (w 0x1afa363c6c70d3b 0xea41a785350bee 0xb0235fc8150d2a 0x132447b4aed9062))) (q (q (w 0x90411a855a95e3 0x6ec2fd8634960f 0x3c00a86c09637 0xdda5a4c7e50032) (w 0x4842094b4b8bfa 0x5d40b74b4d87ce 0xb4102417582da 0x15bc2d94b4f8416)) (q (w 0x25560d4895496a3 0x46c3104b5389da 0xa5c0138b1a8c43 0x17c430a4b1b852a) (w 0x85e10b830e8c2b 0x13aa187c2c7129d 0x256a0f3c1e706be 0x241a5aac47f08f6)))))) (q (q (q (q (q (w 0xb3c16182bf03ba 0x2d5e18985d4920f 0x2c325acc0491345 0x46c1604b0d86be) (w 0x2c241ef8b2a96b7 0xb141a3898e96bb 0x13525b0c4ef16bf 0x874574c4d715d2)) (q (w 0x15a25b1c5110a1a 0xf7c2114b6587ba 0x17a41ea85568847 0x14342878ac30fca) (w 0x140c3c84b678a22 0x9fc5b3880516d3 0x4fa10ec223043a 0x119c2604b678236))) (q (q (w 0x1fc443f84d696d7 0x144428682270446 0x144428788f68447 0x21fe1ef89e2844f) (w 0x23de23283df006d 0x88a10ec2270439 0x1fea4f1c7a709e2 0xaf25b6c21d09e2)) (q (w 0x6bc0ff82950502 0x143418f830909ae 0x181c33782630a22 0x1fc20ffc57b0dae) (w 0x1fec4f181ff16da 0x177421a41ff843a 0x2db6128889293c7 0x278e0ff89e31009)))) (q (q (q (w 0x2dbe0ff84271009 0x102a5b8c4f30ff5 0x98c16181011102 0x210441088149103) (w 0xc943328b73904e 0xd3416788810612 0x1f9420e87d70902 0x8743fd826316de)) (q (w 0x278c40681ff100a 0x278e2f487e49103 0x7fc40288810421 0x220627d87fa83ff) (w 0x7fe0ff8791043a 0x2dbe18481010589 0x2c42475c31b11d5 0x7e426b4b1180a2))) (q (q (w 0x7e60ff85110a1a 0x1fec0fc84f30fe1 0x22043c841f9843a 0x135a0fcc21d03f2) (w 0x15620ffc5110a1a 0x876286850f03f2 0x8725bac58b0b51 0x2b0c5b84b778bba)) (q (w 0x143c21387e516e3 0x2dee2c28b798a22 0x109c3f28ac31101 0x88c3c885110a1e) (w 0xa52111c58516f6 0xa041e084b510f6 0x1f5c2bb855b0902 0x109c42b83ed0fca))))) (q (q (q (q (w 0x20340fc850f0a26 0x6bc286851109aa 0x1e9c5bc87f103fe 0x7e65bb85850446) (w 0x7fe287851116e1 0x7e2111c449122d 0xb3c5b1450d8596 0x7e40ff87f10a1a)) (q (w 0x11da0fcc21d13c6 0x7fe1fc83fd01de 0xc9a10eca75064d 0x6d414a450d94a2) (w 0x144602583648a1f 0xa52289c0d31695 0x14c42df47918506 0x13dc40247a78906))) (q (q (w 0x89c5b447d783f2 0x7e440287d70ff6 0xf6c242840483f3 0x17e435b4227869a) (w 0x1f5e2fd8a388d6f 0xf8c147811d03e9 0x1f961858a2a83eb 0x17f23f8c3dd0bed)) (q (w 0x16a23fdc103020a 0xb1c40e48058b1e 0x220602789a2901b 0x25d24f1c42f1141) (w 0xc2c3234a2b824e 0x2d8e5368a75861a 0xa525b4c0f90571 0x11245414b71845a)))) (q (q (q (w 0x113c1e284b69507 0xf1e22783c696ef 0x2a1252ec49b14b9 0x121c2028b798752) (w 0x2df624d877496f7 0x2dfe18d85e10ba5 0x1c6a5c0c5370936 0x16242df4b838636)) (q (w 0x142c2d44b858b72 0x6dc14d4b878a0a 0x151418e89a0836f 0x3b416488ae9343) (w 0x22be16482c081db 0x13aa5c4c5730589 0x289415f4b8b83da 0xa1c4574b8d8b12))) (q (q (w 0x2e3e0d8829a915f 0x18525c8c59106ed 0x25c0294615817e 0x2e4e29b89c080a7) (w 0x25230ac0bb0c29 0x29743974095849e 0x2436018890c849f 0x13245cac53709d1)) (q (w 0x2e662f3879e972f 0x2b2a5cdc56b09a9 0x212e3d087a31096 0x1b2a114c1f90451) (w 0x7e446746cb83f2 0xbd60fc82f4919f 0x218a178c1f905e1 0x7e4453486383f2)))))))) (q (q (q (q (q (q (q (w 0xc4e0fc8312914f 0x1dca47dc1f911f5 0x7e4007477383f2 0x560fc8014801f) (w 0x296200cc1f90031 0x7e45334a5983f2 0x29960fc8a6494cf 0x2d1a546c1f91519)) (q (w 0x7e45a24b4783f2 0x275e0fc89d6968b 0x1d82529c1f914a5 0x7e4483476183f2) (w 0x2d5e0fc8b56920f 0x25525a9c1f916a5 0x2e5c3b541f983f2 0x25560d487670efe))) (q (q (w 0xb0a5cec00f0d89 0x14ec4a14b9f8246 0x1a924a1c1eb04ea 0x2e860078019002a) (w 0x2e7255dc1c51575 0x2ce25cec019002a 0x69c1564ba38382 0x148c26e4ba58356)) (q (w 0x643444ba78382 0xc745724ba9801e 0xee03f803a95cb 0x16ac5d5c5650529) (w 0x2ebe1a78408975b 0x1bda18ec31d1379 0x2b237bc187031a 0xbd442d49bd8132)))) (q (q (q (w 0x15c099485b8bb6 0x227e08b889e80af 0x2ec613982790451 0x5a404281490451) (w 0x1cb20b4c2f502de 0x714187424f849e 0xc5c1888228861f 0x1cd407687809767)) (q (w 0x6400a801a81db 0x17842e64bb5801e 0x14dc13c8558976f 0x2ea600a8ba89773) (w 0x1b025ddc1e50579 0x13b25dec11d0246 0x8cc14a4bbf8a96 0x2f0e1e584c09783))) (q (q (w 0x24e41144bc58bce 0x27c418f4bc79766 0x6ac4b6876a9793 0x2ab428f8b9a9797) (w 0x2cd60898b349737 0x1f125e6c113119d 0x13aa5e7c123023a 0xc5c15e49ff93fe)) (q (w 0x2f4e089871897a3 0x2f5615588fb0d0d 0x8a413c8b590415 0x20c439d825d0772) (w 0xb0414685730586 0x260e0e0898297af 0x13a25ecc0670e15 0x24844804bdb8a76))))) (q (q (q (q (w 0x126437c49018452 0x2f7e24c8bc497bb 0x2ab25f0c4a10df1 0xbc44804be38bce) (w 0x2f96186881e9203 0x1bf25f3c00903ad 0x125c37c4be987aa 0x12a45f04beb891a)) (q (w 0x2fb60f28bd697c3 0x2f225f7cbb1169d 0x16c0984bc9861a 0x14bc2764131820a) (w 0x20de41b829697e3 0x241a5f9c1e513fd 0x172c41849079766 0x172e0f2896d0586))) (q (q (w 0x2fd608e81230d19 0x24e235bc6b70a39 0xf2c37c4939862a 0x2fe61e884c497ef) (w 0x2fca5fdca510641 0x52c0b34bfd8246 0xc1e18d830697ff 0x812600c1bf1765)) (q (w 0x2d2a601c1a70352 0x2fc25a5c35706a6 0x268c2774bf1868e 0x216e236885a980b) (w 0x301e5f1856b12d1 0x15cc1468bdb0451 0x1d82604cbb3058a 0x2e6c2cb83cb07a2)))) (q (q (q (w 0x1d5e5f18c070eae 0x11e424089fd1021 0x30361678bec9817 0x26ee4dd82f514b1) (w 0x2b252cc2f50b6d 0x69c4b44c0f8312 0x304e52b8ac29823 0x30561db83af0981)) (q (w 0x1b8260bc04b1345 0x181c14d46e1971e 0x306e04e82289833 0x1d3c27f89690ecd) (w 0x13a260ec1a7035a 0x13fc3c04c1f8a8a 0x25ac14d4c218f42 0x2ee62938bb892d7))) (q (q (w 0x307e11481f9183d 0x308e29b853913c9 0x16ec612c5270451 0x16dc2b585991476) (w 0xc5618a8228984f 0x30a629382370ab1 0x302243ac27510e9 0x7ac5ef84ed1102)) (q (w 0x1562615c2f50316 0x30be5ed8c2d84a6 0xbd417e853f1689 0x30b612d8c2c8a7f) (w 0x27f24c3c8b3130d 0x8d42b049fd97c2 0x135a618cae909ae 0x245a11acae9046a)))))) (q (q (q (q (q (w 0x245e2e185bf0616 0x1fb2619cc231585 0x8a261ac50109f6 0x30de2b585991476) (w 0xbd417e853b1855 0x30e65d981829857 0x1ff261dc4fb0f45 0x16246094c3d89f6)) (q (w 0x15145a24c138ad6 0x2d165d986ca8a8b 0x270a61fc113027d 0x12845d449c385a2) (w 0x310e3418a749883 0x4ca622c88b0529 0x1ac40c405980b2 0x31261418892988f))) (q (q (w 0x1432625c5010fbd 0x261c48a450d80d6 0x313603687c4930f 0x23da310c41f0c41) (w 0xb3444f48f78836 0x1c062ed8700913f 0x2df20d0c5e70341 0x6b46084b7d8322)) (q (w 0x2d7620e8b5c9823 0x172a425c5a31095 0x176429f45cb859e 0x233e5d288ce8a7f) (w 0xd825a5c32d1695 0x15bc5c643618a76 0x2e965d28bd4971b 0x161a49fca07127d)))) (q (q (q (w 0xd825eac5e5084e 0x240c569425b84b6 0x313e280872286c3 0x2004628c4fb0f2d) (w 0x31560e58bb298a7 0x315e39284f30e45 0x309262cc4fb0e49 0xbd42db85bb0b32)) (q (w 0x316e0338134984b 0x2f7262ec56f0589 0xee44404bdd891e 0x22065788b1717da) (w 0x1e4a4c5c98b0f25 0x26bc5e34c5f8a02 0x13cc3f949af9766 0x318e0a5817e98c3))) (q (q (w 0x20024c3c9870641 0x13cc3f04c6589e6 0x31a627d880098cf 0x1e2a635c5010fd9) (w 0x31be3c68c6d89e6 0x28f20fbca3903ed 0x111c313816f1276 0x28f6203885d0d32)) (q (w 0x1d0a62fcc5f0fe5 0x95c5cb4c7189e6 0x130212bcc3d0e36 0x2f7426043cd879a) (w 0x13cc3d04c738316 0x2a762818a9c98eb 0xc4c2938c290b69 0x16542ec871b0a6e))))) (q (q (q (q (w 0x31de28187968b6b 0x1e22616cc2d17b5 0x15cc15f4c798a06 0x132457a8ac498f7) (w 0x31f628f876d15eb 0x176438d8bb90625 0x31fe0a884449773 0x247e5dc81ad123d)) (q (w 0x2ee63fb84f11001 0x1712640c4f70fd9 0x15cc29782c50612 0xd1c08084eb09da) (w 0x209c4208695080e 0xb345f64c838902 0x2206166888097db 0x304428f846d13ad))) (q (q (w 0x13dc3f0446d8bce 0x321627b87a293af 0x1f7a643c1230d1d 0x27741144c8989fa) (w 0x13c43b549dd91f6 0x13f46404c8b8ece 0x6b45ca877e9903 0x13f43914b958352)) (q (w 0x28b45ac8b52991b 0x1d9a516c2210a76 0x15ac2db4b5389fa 0x32461098b1a991f) (w 0xdac1b788db0d29 0xd9c25a436b8902 0x209c359869511b7 0xdac09a861d0c4e)))) (q (q (q (w 0x209c4c7436b8902 0xc2432882c5068e 0x261c14b857309da 0x309451d853b03d6) (w 0x211c4a4498f88e6 0x25263138607026a 0x20842df8a0f11c5 0x1bcc5318a0711c7)) (q (w 0x263c4a48c938d66 0x159c2b1832f07b6 0x120426f893706d6 0xcbc2b18c9286d7) (w 0x16d41b5895e9293 0xdac2f18c5e86d7 0x263e625878886d7 0x187c0da88a90535))) (q (q (w 0x1a8c4c587930fe6 0x1a8c3cf498b931e 0x309a4c5c98b0f52 0x250c612498f9856) (w 0x250e382873f08e6 0x262c2f185e70fcd 0x14043b3436b86d6 0x1c5a1b5c36b0e9e)) (q (w 0xdae1b5898b989e 0x40441ac835025d 0x40c50f82989927 0x283c49f4a1f850a) (w 0xf740818834992b 0x208e411812e906b 0x6dc14d81b90005 0x325e0828406836f))))))) (q (q (q (q (q (q (w 0x1f7a64cca750641 0x1e2264dc7f309c2 0x239a270c79309c2 0xf0c621464f8c9e) (w 0x311c2e28a631887 0x18744208481149e 0x1ac09a86270d66 0x327e327836a993b)) (q (w 0x120464e863b188d 0x147c2da82351022 0x1ddc3e188030992 0x4d430f88a9171e) (w 0x2bd44e5463b80d6 0x1f9c2328c9d8a3e 0x18ee1b58c9f0c76 0x327e22e846f1751))) (q (q (w 0xdac31d864f0f25 0x18ec32787a88c77 0x193c395463b86d6 0x17221b5c36b0c76) (w 0xf8c450463b8b2e 0x14ec2af4ca181d2 0x329601a84009947 0x2e32653c3430302)) (q (w 0x1d6c41e4b8d8902 0x9142d9475b8b2a 0x1a5241ecb8d0b6e 0xda453f8ca987b6) (w 0x1752655c0610786 0x32be18d8cad8a86 0x2d1417a85270b71 0x32ce281836a9963)))) (q (q (q (w 0xc8414b83091251 0x189c303812f0202 0x1e042bd86d70cde 0xdac2bc82db1966) (w 0x32d614082c49967 0xa6c56281b50e45 0x32de29385b9047a 0x171413283a51495)) (q (w 0x1b2c1848325116e 0x12d45318447196e 0x1cbc2408b8d0962 0x2e365c78727017e) (w 0xc4c23c89cf0eb5 0x1c542ca871b0b9a 0x1c5c5c689cf8bb2 0x20841d48b6c971b))) (q (q (w 0x101c205802b07b6 0x28262408a0914c6 0x2fc50489cf0e5d 0x2e3c5c681010e4e) (w 0x181c337871905b6 0x1b3442088270dae 0x1c5c2bd86d510e2 0x273e1b58cb30af2)) (q (w 0x28262f385d90fd5 0x1e025b6c0610bf5 0x230c5a24b8d8a06 0x2d1604d81829187) (w 0x21240bd4cb78932 0x60c1d880b49973 0x3fc1fd4cbb8136 0x32743914cbd806e))))) (q (q (q (q (w 0x181c232829b036a 0x273c390857b0dae 0x32cc38b871906d6 0x273e1848cb486d7) (w 0x10d46058911052e 0x273c1904cb383ca 0x273e0f2866f052e 0x137c1678bcb17ad)) (q (w 0x32bc4084bcb83ca 0x11e42408bcb0df2 0x16bc4e786b30962 0x111c20181011966) (w 0x302a4e7c46f08ba 0x168c4b04bd7886a 0x204454a8cac9817 0x16bc60586f9195b))) (q (q (w 0x12c423c848117ae 0x1894313866d0d66 0x117423789cf025e 0x149c5d949cf888e) (w 0x31744b682cf0eee 0x302e2b781e50202 0x187441388410ed1 0x302c21a8811025e)) (q (w 0x16ec2db8bd70b2a 0x75a3b4c1e5191e 0x75e1028b4f0482 0xaf40eb823b1765) (w 0x15cc0d684c90b72 0xb3c5e58bfd0ad6 0xb120ebc1e50806 0x12044c3423b966e)))) (q (q (q (w 0x8ec184831b1022 0x252211dc1e50202 0x1204203894987b6 0x189c413891f1022) (w 0x75c11d812f0c3a 0x75e1b584df139e 0x8ee22e846f0df1 0x213418489871021)) (q (w 0xa042b38c93058a 0x95411449cf852e 0x6b415e82e11817 0x8145fe82370ae6) (w 0x324e0f282cf1796 0x273c240891f1021 0xa6c0d78c9303ca 0x75e1b5840303ae))) (q (q (w 0x8a417f818904e1 0xb141468b51048a 0xc8405183090e16 0x111c1e08769064e) (w 0x12c425a80550202 0x10d43bb8135025e 0x2f2a138c1e517ae 0x32b23b4c403128a)) (q (w 0x8ec25884790902 0x320a2d7c4470b5e 0x79426f88111292 0x10bc65e4949923e) (w 0x8a429385b905fa 0xc742ba828d051e 0x12044088595109a 0x4042d7894908f2)))))) (q (q (q (q (q (w 0x9c43b48777025e 0x181c31288710cce 0x75c32886571152 0x75e1b581e50806) (w 0xdac0eb8ac70fcd 0x75c56387a883af 0x14bc01541d786d6 0x1a9c27688271082)) (q (w 0x120447684b5068e 0xc762f2843484e3 0x16cc0d083cb14a9 0x30241228279117e) (w 0xc743bb81e5184e 0x2eba2d7c10108ca 0x22a441381b7108e 0x187c30e830d0fe6))) (q (q (w 0x4bc52687570e8e 0x200c2018c271856 0x1ea423287770f86 0xc7452e88110b5e) (w 0x16be02a8a50863b 0xdac0eb85e70639 0x11742378bb483af 0xc822f2c473063b)) (q (w 0x2a6a3b4c12f16de 0x2526193813504c6 0x25224a1c7631285 0x189c303829b035e) (w 0x7942bd86d70cde 0x22fc1548c089293 0x120430284b50782 0x25243a9879f0f5a)))) (q (q (q (w 0x13a2154c91f03ca 0x15ac2c48c5d12ae 0x273e60485270b72 0x238a3b4cb370ed1) (w 0x2104641856307b6 0x1814531857b0d9a 0x1e643cf87ad0902 0x137c2ec89490f4a)) (q (w 0x71c0c048e383ca 0x238c1544a518992 0x2d7a154c36b03ae 0xc2429784ed1062) (w 0x320c2b188210b7e 0x238e42088270902 0x295619c83350e75 0x302445f8c5b17d1))) (q (q (w 0x25142f3875303ca 0x25242bd86d70c4e 0xb144ab8c28917f 0x1d6c2a249499812) (w 0x151623285db10b6 0xaa41b588bf03ad 0xaa6142829683af 0x1d5a42dc3950689)) (q (w 0x6dc39148bf88da 0x6bc2048c07069e 0xa5c14d830d0ace 0x19bc30388270642) (w 0x2fc2bd86d70d9a 0x75c38c84650e4e 0x93e0eb85a3049e 0xa5c14085651291))))) (q (q (q (q (w 0x1b5c36686071082 0x179c613857b0e2a 0x1c641b581e50e2a 0x252608081d708ca) (w 0xbfc189828d0589 0x176c44185450eb6 0x93c08089490e5e 0xdac0f2871508ca)) (q (w 0x794471424f83ae 0x176e14182968a8b 0x1b342a2891f0e5d 0x1b323adc7210af6) (w 0x1d6a441c57b0a8a 0x93e0eb836b049e 0xc2427785730579 0xac41083470a5e))) (q (q (w 0x209c42084070816 0x93c563872a89df 0x1b120ebc36b03ae 0x2fc4015424f81d2) (w 0xa6c116832686d7 0x25262398a588eb7 0x152c1038b5909d9 0x15562608bc50aaa)) (q (w 0x29940098bb10341 0x13ac1ff85391346 0x15b42cc859709d2 0x1d1a4abc4650ad6) (w 0x268a52cc18b09fa 0x2efc5e2855517ce 0x91452c85558982 0x7944ab85b70b66)))) (q (q (q (w 0x11e406c80cf0806 0x1d0252cc4cd08ca 0x22fc4c7c767131e 0x11940eb80d90806) (w 0x2aba45fc1d714b2 0x14ec604855f0246 0x26ec61282fd04e6 0x157e23981e5184e)) (q (w 0x22fc4ddc7630e7e 0x22fe0eb80d90806 0x15bc2c48a5716c1 0x209c4208a250ad6) (w 0xdac2054a258b12 0x16cc2938c090202 0x1b344138841144a 0xdae3a387330af6))) (q (q (w 0x155424783870abd 0x16dc17e818b17be 0x11944ab85b30a4a 0x7941b5846d0806) (w 0x75c06c80cf08ca 0x75c06c84031376 0x644577436b917e 0x1cd4281874688db)) (q (w 0x165c53283fe8aab 0x1d3c61545b38ada 0x16cc2db898f09fe 0x11940c5846b17be) (w 0x2a2a2d9c465193a 0x30940f5853b1062 0x11e42aa85b30eee 0x75c06c80cf0806)))))))))) (q (q (q (q (w 0x13ba399c46505b6 0xbd446181eb0202 0xcca45fc2fd0e9e 0xcfc1c380150032) (w 0x7b4161498f8686 0x2ea445f88ac9377 0x6419b83fe917f 0xe1c00a800f14ca)) (q (w 0x123c28188be944b 0x33c20185b30932 0x15ec36681d701b2 0x22fe0f58c248b67) (w 0x2f7c2b981231809 0x8640c58a8b1186 0x309452bc53b03d6 0x119420185b30eee))) (q (q (w 0x36416d87330aaa 0x24bc461455583ae 0x30944a1821900ca 0x15ec23986d70c4e) (w 0x1f9c3c487630e7e 0x3641b582db0aaa 0x157c3a3406583ae 0x1514366857b0eee)) (q (w 0x1940eb80d90806 0x1556281873486d7 0x238c2d9c1a9117d 0x15ec366855508e6) (w 0x1cce21783fa8aab 0x11cc6128a8b0aea 0xb6c2aa87770e8e 0x364067840306d6)))) (w 0x19603284ad03ae 0xdae196832f0809 0xac3da83a91451 0x3a98816)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6247244621162274576897000062631940),(2,16711590041),(3,19949194611138482535448580),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,515044718053547161499015979150),(21,115465033918161135642271766),(27,120960776290437),(29,59243416400319521383055493),(38,828761849185247365),(41,7305658333200229924999),(43,1261021641035620359),(44,1261030437330010119),(46,1121523314164293729),(49,1927609366165757972),(50,42540427928835113398682929271977451545),(74,1216014784571498502),(80,8301967182757513920662),(85,140203706269883),(95,548888),(99,2302073),(101,101166815191190),(107,14942159953224739758086),(112,563017030140936221),(115,118209647976595),(118,9334809190150560874524),(123,69827377741886),(136,756688860172288040),(152,1261055726097432583),(155,1139534415280095428),(158,1031423831812808851),(175,572025878663102551),(177,140204713017569),(178,1261037034399662085),(180,626464157218677832465591206033),(186,8228238752157111845004),(192,125909249327237),(201,7674552683927042113669),(206,66522131382292),(207,1153060607593250989),(208,139103322087600),(209,139103322169492),(210,140204444541154),(219,762603104460553606615871422470),(221,10773348923201055662084),(230,16711868569),(232,810742502202318980),(233,1026915284316102788),(234,1026919682362613892),(235,9335092931777203462164),(237,1324114368627269638),(243,1040455773166313607),(247,1035923583082487942),(249,9371909852130196578344),(250,1286291),(251,1000345016164209719624771862536),(252,1040433780048076967),(254,9445804942310728138925),(255,623989487689483386902231416985),(264,16711876777),(266,140204444541157),(267,4649056922773817245740),(270,53332622934064),(273,21104030009139818081447655068085469228),(275,1540300898462031959),(276,102266259734690),(282,8707894651362471190696),(285,1139547059999326328),(295,6641535013599545688116),(299,77078356169952520334934057),(301,8818507533770757832839),(312,69821590973787791239544854),(328,1148542163887808659),(334,10537320595),(335,11843025890646184722440),(340,169328347611155),(346,16711614617),(348,1031445275443626117),(363,833250051756556328),(367,15975429841075831193626),(369,1135011022027194523),(371,1153061707239088283),(373,124258908332187),(374,136904298659993),(376,851279847053607069),(378,1139514621251829917),(385,138551150149788),(387,140204444106905),(391,125906699329705),(393,140200551743650),(394,1148522920018280610),(398,1139532215585308700),(404,80273342496835),(405,180335008161859),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(414,1459221259950268420),(418,125358017388676),(429,8191322758109539254407),(432,1040457420353454215),(433,2039961),(434,126457663250566),(437,188022797295683),(438,4686035998008270110749),(443,15053020595190753755202),(445,923326993851793540),(447,932334193106534532),(449,117661570228391),(450,986377388634980484),(451,119860593524899),(456,563017030140936284),(459,118761350340756),(468,63477573697281782857708275268606672900),(470,128452427041132916653998094),(474,8191295734861366821014),(483,1585335794821341201),(486,77379554490089513927573649),(501,139104932782233),(523,69823657410009289765077124),(528,16711950551),(529,15101255833),(534,17114800353),(538,17181909161),(564,77380587521269540660576461),(565,9445746397714998100125),(566,1139534415682830481),(570,9335169515514481582200),(580,311992929939422362203222278210),(601,1715924790651093072),(613,15436906723),(617,62870636653085369849487502),(624,1139503072755318824),(625,8117553784115428565140),(631,1022608294704956338390071697430),(646,26391030734868),(647,1387164214124494889),(648,126457663250575),(649,17614096554156082120614521895129235460),(654,1639370194458083372),(662,21475205137),(666,1648378493358686254),(671,1148557005885292701),(674,15238051029315268386903),(675,1144045712428351662),(687,77380587548286737223794845),(692,1878068121400131634),(705,140754200232117),(718,9408969982265559056532),(720,1144052860663316666),(727,176480810377236),(729,9445872503453373489309),(730,140204712976546),(739,139653278580777),(740,16779067539),(741,9482775008696390197398),(742,1153061709118496990),(743,140754603163823),(749,169328750534676),(751,999917878962176135),(754,139103053660188),(758,1751936540138848260),(759,138553766936617),(760,1769950938648330244),(761,563017030140919888),(762,138549740404837),(763,1787965337157812228),(764,1751958533056086060),(765,1823994134176776196),(766,1842008532686258180),(767,7748447747163028619411),(768,34088417640484),(769,16711491737),(770,2891897),(771,3547445),(772,125358687567913),(775,3481873),(777,3350805),(778,108099036849946628),(779,3252503),(780,3173137230899041058820),(781,10293760624173689438274),(784,14899929241),(785,2695449),(786,3514649),(787,3547417),(788,3318043),(789,3416349),(790,3394439627832545198100),(791,3514653),(792,3219749),(793,3252517),(795,3350821),(796,3350823),(797,139103389311123),(798,3547433),(799,1769972931565568044),(800,14352044320389790793794),(801,1783483730447679532),(802,14499618272979467206722),(803,1819512527466643500),(804,1842030525603495980),(807,9335174024613210783912),(809,53332488298513),(810,21475172369),(812,136901614051380),(813,14794766178158820032578),(814,3187007),(815,1148548762098712766),(816,3350847),(817,136901949825159),(823,3547457),(824,3318109),(828,66524010659876),(829,101167217803412),(830,3481929),(831,3514697),(833,14942340130748496445506),(834,80273342496875),(835,76169374120719644240347284),(836,756685010740740136),(837,1026900988382969956),(838,1134987379439861884),(839,1143994578694602878),(840,17181909145),(842,12618144956902162448454),(843,3514711),(846,12876304794493026664514),(847,963850593599782998),(849,17181909217),(850,1035908187637710950),(855,136904097587350),(856,684627416702812184),(858,9445746396616225054880),(859,32947139744644019507281964),(863,465527381693864558343302455479283669417988),(864,1008886589873487968),(866,810728206269186100),(867,2515281262251981717995589676318748),(868,657604719426961424),(869,1040435979876663446),(872,3121529),(873,17181909173),(876,140754468692184),(877,140753326710833),(879,125909249663140),(880,762603103169222970812420751366),(884,118761685811348),(885,122058341245070),(890,6789194545579271790725),(891,88520953921552),(892,1117012568181407864),(895,1040432680335081608),(896,140204712927439),(905,1585336894333091927),(909,140204712976574),(910,1116976830361927800),(916,981897982155882520),(920,1148541614803321039),(921,74961665948361610570694804),(925,127008761233577),(934,15053034108739421585474),(936,76170591772475986719899784),(938,945892588104301574292467490895),(939,633901773121827542677144805532),(940,14563614787),(941,1441321209106374676),(942,125358822563987),(944,981897982156251301),(946,1126004373065261213),(948,96725430024618897746108436),(950,15436415097),(951,130857387729071),(953,9408668237791386419350),(954,9408852909568585629841),(956,1153060606787821713),(958,1540287703248216083),(962,991294),(968,169328750534692),(973,756688860038086696),(979,14093884496543895789647),(984,1035926876180766772),(986,119998505593084561080893444),(988,139103724937380),(990,139653278580857),(991,1139537714687156393),(992,9445746397716005191887),(994,1116972980930379896),(996,1026940575633997924),(998,125356406153268),(1003,262463237744567271133242507268),(1010,210015244632123),(1016,14647106653327127003140),(1021,15089828501747556081668),(1026,208915598770235),(1028,125354794885148),(1030,104465752727702),(1034,1540287703718486098),(1035,12618036870511105556559),(1036,3579091732646768836616),(1037,3579091739243838603272),(1038,104465954152598),(1039,1720444885033271358),(1040,1720444882952806462),(1041,3468379737509561810964),(1042,3468379737509561810952),(1043,3383639),(1044,3416445),(1045,7969822200040766210183),(1046,4612235516962065334364),(1047,4612235513113774637133),(1048,130857387319462),(1049,138553766936697),(1050,423386195406520339),(1051,103374521194786396806758420),(1052,139102919516317),(1053,138003475005588),(1054,63475829722052425346447565660827164759),(1055,17114521753),(1056,3383679),(1057,3137917),(1058,1387137825643929625),(1059,1387154318519672857),(1060,119858781192347),(1061,9334935305786890158132),(1062,140199679279254),(1063,2892061),(1064,3137657),(1065,1013430876531761305),(1066,3121200),(1067,16711868600),(1068,977373488384573480),(1069,125358352932996),(1070,3579091739247999860758),(1071,4686022494356415168604),(1072,210562987049040),(1073,9445881510652762488994),(1074,3121461),(1075,140200081932438),(1076,140200082030742),(1077,139103590695108),(1078,3448953),(1079,3579091739247999860806),(1080,3514721),(1081,2892097),(1082,936844940499099784),(1083,127008760733831),(1084,1153060607593193645),(1085,2892085),(1086,1153061709319471277),(1087,139103322169540),(1088,8523427204027567587481),(1089,8523156940217947791447),(1090,7010469897823791005838),(1091,4686022487209388245054),(1092,84122639171612),(1093,945882303675396962261567692846),(1094,756688860037414952),(1095,1153060608197492924),(1096,1143998427991883828),(1097,262470492037476332793191841836),(1098,1148549309102653602),(1099,103366442524819),(1100,16711950520),(1101,12617996332616565071891),(1102,120960708944025),(1103,104464947290247),(1104,1139529467074683028),(1105,1878069770264682516),(1106,101715093651496),(1107,105015844151461),(1108,3416373),(1109,101715094102056),(1110,1153060606586618013),(1111,99516943638678),(1112,855785096015585430),(1113,3137857),(1114,991280),(1115,1720444883154198590),(1116,1153060608801546448),(1117,1148541614534819993),(1118,127008962560166),(1120,10478313637148706897932),(1121,127005942448278),(1122,68727665008732),(1123,37783433305389451108974621),(1124,1711437685778554909),(1125,1589839394112970772),(1126,8302007728900404797638),(1127,101167217688724),(1128,136901613223960),(1129,274854729019115366590001463342),(1130,3375166),(1131,66522131365896),(1132,69827377725502),(1133,193520556818503),(1134,9371954918370892693659),(1135,628941247698974383220416757902),(1136,1017933926403367090),(1137,15238051027666000945239),(1138,17114800344),(1139,16980582616),(1140,8191210138978240086161),(1141,140754603163873),(1142,3579091736498750930966),(1143,3449175),(1144,3137879),(1145,3449161),(1146,1153061709319880926),(1147,139103322169477),(1148,137454121795771),(1149,1139514621721690274),(1150,115461875015701),(1151,1585335794821480539),(1152,9408654724793481052317),(1153,109413756452999),(1154,208923115102330),(1155,1121490876557967510),(1156,1711437685778645084),(1157,1139534965237235890),(1158,98967322140813),(1159,563009333559525456),(1160,53332622934078),(1161,563017030140674077),(1162,34088417640468),(1163,7748194942240954539450896461873196),(1164,140753461969069),(1165,188572754493532),(1166,17181909207),(1167,140204712976553),(1168,1148555905367113890),(1169,68727664902206),(1170,68727664902192),(1171,1540287703248683030),(1172,104465953898547),(1173,120411020517526),(1174,9445746394417134690464),(1175,153941761531912),(1176,1040455769877504071),(1177,75868175800576053846638739),(1178,125356405588009),(1179,125356406538292),(1180,9408839379524223475862),(1181,1261030437330010129),(1182,1017933926738911410),(1183,115457101795687044351639596),(1184,7674624745369370738828),(1186,153941761531924),(1187,896315842521899142),(1188,9445872513895646904477),(1189,140203236565161),(1190,98967321616436),(1191,103366442524836),(1192,1017928977325973682),(1193,1040435979876712623),(1194,89618654216292),(1195,5132071145447472689626675575832724),(1196,136901345706132),(1197,14610298737421724516418),(1198,139649252048997),(1199,139653278924926),(1200,141303955308668),(1201,2040033),(1202,9224371956933029675165),(1203,1148538865957093533),(1204,139103590695076),(1205,154484940767252),(1206,1040432680939102358),(1207,756695457309204614),(1208,828761849185280148),(1209,14093884498193632993367),(1210,123709958054038),(1211,136901815607460),(1212,549711270910478341008260219022),(1213,92368640614409),(1214,154487894016080),(1215,3579082725447514095624),(1216,136901949825174),(1217,1139536614974136489),(1218,16980582584),(1219,572008833883742228),(1220,193520556802065),(1221,125355601100824),(1222,1153060609606852796),(1223,125908712800453),(1224,140204511707358),(1225,136901345591359),(1226,3800466180031243804754),(1227,140204444131478),(1228,140203706245310),(1229,3449113),(1230,2629913),(1231,118210654806169),(1232,1153061709319823535),(1233,117661570228358),(1234,1153061708313157822),(1235,153934379556886),(1236,153933305774085),(1237,1022418282630906004),(1238,1040432680938946695),(1239,67101729398244386383511697),(1240,8449437547608159715461),(1241,131403989008559),(1242,101167217893526),(1243,8301827554674377588872),(1244,208915733127260),(1245,1040435979876483207),(1246,6494042131851214160008),(1247,1148557009912447198),(1248,130857387729094),(1249,1121515065209725076),(1250,1720444885033402430),(1251,8120680496),(1252,9445881505702812680354),(1253,1139536614907412668),(1254,77380587570812985120686244),(1255,7748506936078400001272216273731711),(1256,846777897163571333),(1257,1148557009912316094),(1258,1261023840260128773),(1259,126458870571104),(1260,1585336894333083677),(1261,77078171589914098054824056),(1262,77380587498728999716487330),(1263,1139529467074879645),(1264,1117015317564457080),(1265,626472621544323756909183303828),(1266,1144034165945630846),(1267,25503432811),(1268,208915598762076),(1269,208915598639163),(1270,9150580475938179620984),(1271,1117010915222388856),(1272,1720444884831576111),(1273,1720444882952527919),(1274,103366241058964),(1275,118761685926086),(1276,945896811412547758550583722030),(1277,140204713033950),(1278,9445881522749135487096),(1279,1040455773099180166),(1280,1153061707843240112),(1281,119687567288490562035482690),(1282,168797668150216573936684183442075429158916),(1283,210015244607582),(1284,141304223744096),(1285,120960709066900),(1286,103366241099924),(1287,14094897809210108289103),(1288,1711436586065633325),(1289,21475876923),(1290,108312969494662),(1291,1040455223477985427),(1292,1711543788650594349),(1293,1148555359436914878),(1294,120960708673605),(1295,3209972179398599802899),(1296,9297974246605583335548),(1297,140203236311206),(1298,8412706209390170570900),(1299,118210252128422),(1301,15101313239),(1302,69823362217051072580911273),(1303,932341890627543180),(1304,140204712886460),(1305,269902968788186869195566759980),(1306,1837529677708247086),(1307,194065480204296),(1308,1819512527466668073),(1309,15503999151),(1310,22655371862399577094838274703849845665870301569046),(1311,69827176415294),(1312,136354743648297),(1313,125356472975401),(1314,74961592143371466978656376),(1315,3137598),(1316,122060220711062),(1317,63473212927221098099327446318045315116),(1318,34086538362900),(1319,1720444884026613847),(1320,127008962322565),(1321,76473265944715673285705885),(1322,8523156959461079302276),(1323,626467483646510906681209512093),(1325,2576128491667288936085707345477676),(1326,17114833121),(1327,16711868597),(1328,124809335308436),(1329,193520556818509),(1331,8412697201091672653972),(1332,17114800343),(1333,9445881514501657575622),(1334,122408425186410819356295234),(1335,119688342092277903713206338),(1336,127008023109798),(1337,136903963369620),(1338,1819524075560099884),(1339,140202162454706),(1340,9408965499558397796542),(1341,1585335794821480477),(1342,99515802632220),(1343,56826646987983072070380302455355416580),(1344,1144052860663341242),(1345,20771337609745775726571586984662646828),(1346,1720444885033402462),(1347,140754603188429),(1348,936844940499099788),(1349,127005942497455),(1350,6789217068525882196125),(1351,6493974569610130817159),(1352,1026922432013565992),(1353,66526963794000),(1354,2621631),(1355,120960709066773),(1356,130307430326404),(1358,15302197369),(1359,136354744041512),(1360,7674638256168252850309),(1361,125354795540508),(1362,119305065381912),(1363,193520556818449),(1364,1139548160517742812),(1365,1139534415279980692),(1366,1153060609606852828),(1368,563003286044246099),(1369,131404995559591),(1370,1860043277261791314),(1371,8486475169637499846790),(1372,126455112474664),(1373,8449491592453157101716),(1374,120960977502356),(1375,136903760986136),(1376,125909249466541),(1377,1121527164602957921),(1378,129757876101284),(1379,16980582569),(1380,17114800312),(1381,129757876101316),(1382,92369111253032),(1383,118761685827734),(1384,815243901531111464),(1385,127008962560135),(1386,1121527164602982497),(1387,1010265461440143036158426333250),(1388,1035925232349929606),(1389,118761685827719),(1390,563003285842878486),(1391,572024231006421054),(1392,572025880273862718),(1393,1126026915805282482),(1394,140754602934447),(1395,3375225),(1396,8707894651362471149736),(1397,8302034753247350751377),(1398,1071983717256577174),(1400,130857387729065),(1401,140204712960220),(1402,8707903660211597377704),(1403,1153061707440578750),(1404,8707894651363075195048),(1405,8449626707038980866180),(1406,1031445275040972933),(1407,140754602811582),(1408,1139548160517439645),(1409,9335174023513095176360),(1410,972895731106570390),(1411,130855843766437),(1412,136904097587335),(1413,16980582615),(1414,1040453574143393927),(1415,16711950552),(1416,972895731106242695),(1417,8707894651363075236021),(1418,153933305790481),(1419,127008962560169),(1420,1040457422433755271),(1421,6247229765881803170348101124898822),(1422,123705863200796),(1423,120960775782547),(1424,127008962543780),(1425,4685968444013859700798),(1426,7563957791726800871560),(1427,1153051260871901359),(1428,828761849185206425),(1429,69521425955105635693084806),(1430,8523224517304988532871),(1431,16711876761),(1432,999919528296767638),(1433,126457663250599),(1434,1013428675763445908),(1436,125909249400996),(1437,101166211055763),(1438,127008962355364),(1439,8449559153044570308740),(1440,136901345706141),(1441,99516138307731),(1442,8191286718314249896081),(1443,77380587633858430155210914),(1444,1008926177124515936),(1445,262474421489161483201370275844),(1446,122060287959187),(1447,828759099802173573),(1449,15302156409),(1450,119687567288493311217205314),(1451,9408965508355497230498),(1452,117661570228361),(1453,968375086901149849),(1454,1121522765952377038),(1457,314468810091802611547632033836),(1458,15385134050510213890067),(1459,7969961814928219381896),(1460,1031445275443699845),(1461,9445746397715199426717),(1462,14942159951025246642182),(1464,1387137825644093485),(1465,15237582618667923464254),(1466,208915733127276),(1467,193522435891277),(1468,14093884498192559104071),(1469,115465033918169381509677135),(1470,140202833838225),(1471,140203706294494),(1472,17114652897),(1473,17114833127),(1474,945862663279975253389777682526),(1475,25502392427),(1476,124807321796758),(1477,127008761233543),(1478,98967321780276),(1479,1387137825308483604),(1480,123315119627687931564097602),(1481,140203236565190),(1482,15503483006),(1483,140203236565158),(1484,1157564204535513140),(1485,1153060608197492932),(1486,981897982156111924),(1487,104465954029703),(1488,1035947774888738918),(1489,125909249401001),(1490,57732997103667068974366868),(1491,125907236135081),(1492,981897982156013608),(1493,169333045501988),(1494,14020912673430140526628),(1496,102266461036706),(1497,12819202210),(1498,981897982155915292),(1499,1148555359436939486),(1500,1144040764491153529),(1501,1040435979876712617),(1502,123155436830816),(1504,1387168612171005997),(1505,9445746397716005118112),(1507,67101803230257777208434838),(1508,1720550988039798831),(1509,1121523315170943126),(1510,828761848111374484),(1511,136349576364152),(1512,101167016566950),(1513,98966180364312),(1514,139104932864184),(1516,1116971880478351369),(1517,127008761045158),(1518,1117016417612955768),(1520,1148554259388268664),(1521,1139548160047980764),(1522,1720444885033271343),(1525,9408956494009484279928),(1526,8523359625293675569302),(1527,6863017550671263318149),(1529,1040455773099204742),(1530,138548599619708),(1531,9150598490336890814584),(1532,9445746396616225038496),(1533,34086538346504),(1534,1040455773099204759),(1535,8117553768722064375948),(1536,860280448634601605),(1537,101166882300067),(1540,1040426083063971990),(1541,860289795288826018),(1542,9187518997880366186646),(1543,6493961058811382956168),(1544,16980418723),(1545,115461677160245397711233118),(1546,9445746396615621009568),(1547,117661570228367),(1548,238047824478228),(1549,837764099563708551),(1550,139099496538233),(1551,77077544414110445611589794),(1552,1026919682362253364),(1553,1076487319165960318),(1554,9445872497402972487837),(1555,9445872503453373661346),(1558,1153051262482923695),(1559,9445804952208480682159),(1560,77379960349987631531458728),(1561,75264155684706096182706273),(1562,15436906537),(1563,1139548709937578146),(1564,8191129076934129139854),(1565,126455917215785),(1566,136354877866025),(1567,972878685320454280),(1568,9408843893572164190248),(1569,2576128492271862548880960422141996),(1570,7748667891551270421198351534243876),(1571,3579091732647842619412),(1572,2150158270771006118239079124811820),(1573,125359358738473),(1574,74959046177398833338679416),(1575,125354526449688),(1576,139649252048999),(1577,139653413142654),(1578,1031429330176352418),(1579,126459139260440),(1580,126454038077464),(1581,153933305774097),(1582,138001461330070),(1583,136354744041592),(1584,136354743648359),(1585,8191340761509778399382),(1586,139653412798565),(1587,126458870407264),(1588,139653412798505),(1589,126459138850857),(1590,125355600699432),(1591,126459139391528),(1592,126454307004444),(1593,633900261816956547207403905144),(1594,125356406005812),(1595,139649252049017),(1596,123156577591392),(1597,124807321944214),(1598,9335083929527630758009),(1599,9224371956933029675195),(1600,15436906617),(1602,126455917781044),(1603,1143997328278978686),(1604,125359358943328),(1605,126459139350649),(1606,125354527105048),(1607,1153060608063275196),(1608,6247229765882024544791083056513030),(1610,945892580172179107348673708076),(1611,12617996332616565071879),(1612,1819630179841818668),(1613,1139536058104184928),(1614,76473081517835373604405416),(1615,1139532215585407016),(1616,139102717714579),(1617,1153048512159940783),(1618,990910678431998085),(1619,1031448574247501957),(1620,12618144956902430924870),(1621,465527381592452510325044098861446685990921),(1624,5132068669567098786291371000176790),(1627,8301967182756507205777),(1628,65893467737977604350853262),(1629,62568921720526574835605640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20922aac04f0585 0x273a45fc05b069e 0x2f6c5f982f50246 0x11cc21788a10ae2) (w 0xbf4604494383ca 0x250a4e7c1e5139e 0x1f9a4a1c7630806 0x21044a187890a06)) (q (w 0x1f9c39f857b0d9a 0x75c06c80cf0bce 0x15242dc494380ca 0x15c45ed84e905ea) (w 0x11cc2b8c9e30ada 0x1b342bd87770e8e 0x12b4201854503ca 0x1afa4f1c0d9019e))) (q (q (w 0xf6c52788b7061a 0x12d453183c314fe 0x36c240836b140e 0x1b34420882701a6) (w 0x1afe2bd86d510e2 0x4045e780331479 0x1ddc5458cb105ea 0xfec2b6857507b2)) (q (w 0x12b4201842f0802 0x1afc3a3879308e6 0x278c24080d9019e 0x1944a189e305b6) (w 0xe4103406583ae 0x2fcc362805514c2 0x404091811d0266 0x22d43138c0904c6)))) (q (q (q (w 0x15ec55486d7048a 0x7943ab8957184e 0x308235fc4650ea6 0x33c20186bf193a) (w 0x19423287a903ae 0x157c16d8a568d7f 0x119435f8943984a 0x1afe03287530806)) (q (w 0x404223883d1185 0x210443889a70e26 0x1b5c36686d50c4e 0x220c16d87810af6) (w 0x19435f879f0f52 0x16608280588d7f 0x2e3241ec105117d 0x1ea435f8b991106))) (q (q (w 0x944410406580ca 0xea61d4802b080e 0x11cc2cb83e112c9 0x255e5fb8c728d7f) (w 0x326a4f1cac700c9 0x15e4270864f0a02 0x1a52270c9e300ca 0x1cd2514c32d065e)) (q (w 0x6a40f589491012 0x36442088e31826 0x1bc44fc48098902 0x1a5c35e85910492) (w 0x102c2f88a05184a 0x1e0c3c7874f0e6a 0x1ac1b488bf0786 0x34c06d80d90b46))))) (q (q (q (q (w 0x298c09984470902 0x120426f84b1096a 0x16cc3bc8c088493 0x1d3c39a86fb06d3) (w 0x1d041b487068b23 0x2a9c2c885010ece 0x92422383c10202 0x187435384b1096a)) (q (w 0x12042f1864f1012 0x75c06c806509c2 0x21041d4424993c6 0x193c49a4369904e) (w 0xc2c51c43a98f02 0xea2270c3270642 0x92403285e3086a 0x16544d0894880cb))) (q (q (w 0x14942468bb48493 0x16540b185cd0e02 0xea6504874b0e7e 0x100c2c8c4731285) (w 0x3641d48a090efe 0x28922d9c06503ae 0x1c045798525091a 0x16cc2ca81630b9a)) (q (w 0xea42398a09019e 0x58e03281d701b2 0x58c3b182490fd5 0x28240eb80d90752) (w 0x14fc456416380ca 0x7942b8855e8753 0x157e2398b830efe 0x15b42ba8a8b1961)))) (q (q (q (w 0x10bc09988a10202 0x189c16d847300d6 0x1e5c3bf857b0dae 0x12b406c874b0abe) (w 0x100c0eb80cf02c6 0x9220b1c0651706 0x1ddc40887470bb2 0x75c06c806502c6)) (q (w 0xe401786fe82c7 0x2ff4091868f14c2 0x157e1678bcb023a 0x157c3cb864f0b8d) (w 0x3643a584730806 0x1940eb80cf02c6 0x150c25489be8abf 0x2d1c124831c8ae3))) (q (q (w 0x26842b8871b172a 0x157c2eb859501b2 0x58e0b181d700ca 0x1284254846f1739) (w 0x1c6c2e685cf168e 0x1eb42ca87530bb2 0x101a032c16300ca 0x1d5c38b416387b6)) (q (w 0x164427e85030e46 0x1cac23287150806 0x19439085e700ca 0x5a60c4816883af) (w 0x298c25a89d91405 0x1c5c281872a8493 0x1cac2bd86cd0a8a 0x19439781d700ca)))))) (q (q (q (q (q (w 0x1c5c3278c4e83af 0x75e0eb8065158e 0x1940eb87150b69 0x1714498840483af) (w 0x25c057431d9042 0xece1d984e68abf 0xe1c19b8333026d 0xf4400a800f0032)) (q (w 0x119426286b50db2 0x63c09bc5e70852 0x2fb463c457183ae 0x100c0eb87630226) (w 0x16ce3248a348b23 0x15c62b885910fcd 0x15c42c8c42b11cd 0x209c41b457183ae))) (q (q (w 0x4bc30f861d1152 0x171628f8af48b6b 0x32ec0bd88dd0305 0xf842bb45cf8132) (w 0x6ac0d683870c9f 0x1bfe2b386948d6b 0x364380c96b0269 0x1d5e1f984d48e37)) (q (w 0x2ab45cd8597131d 0x263c2cb8aac8ef3 0x2b54565853907e6 0x1daa404c8e70a3e) (w 0x173241bc1ad034a 0x12a457248a1891a 0x2ec45938228915b 0x147c2b585991306)))) (q (q (q (w 0x237606c8c5a917f 0x2aac2ba804d0689 0x10a442980f505a6 0x22fc3bc42d388ca) (w 0x22fe06080fe8ef3 0x2c4a498c1b50e35 0x26144478b030ad6 0xcda49ac51f155a)) (q (w 0x21e44ee4943870e 0x25ae13e820a9293 0xc5657f88ad0629 0x2d52456c4df0ed9) (w 0xa24c1c4b1078a 0x12da4d0c21904ea 0xc924f1c3c508a2 0xa2132c30d04ca))) (q (q (w 0x31f2014c0b30486 0xffa192c88f0526 0x1db24e6c9cd054e 0x27344c78541185e) (w 0x147c3a787811292 0x2ab42cb856d0ad6 0x1e8a4fcc325111e 0xc9444785c509f2)) (q (w 0x14e4617432593f2 0x263c60e876d1292 0x15b42cb8325139a 0x147c556888f0ad6) (w 0xc9c36d84b6864b 0x1b5c337851f0db7 0x111c2bd86d510e2 0xf144494325864a))))) (q (q (q (q (w 0xc961928a9c911f 0x31e24fcc2750451 0x33c14d4325864a 0x3d41648bcc9407) (w 0x32ac4ea8a7e940b 0x276453184b50eaa 0x100c2ec879703e6 0x1b5c313878f0f06)) (q (w 0x21c43668841104e 0x1a7422c4a098daa 0x28d602f87fa8d3b 0x5924eac05f13a9) (w 0x1d5425a4a3d80be 0x1b343aac841104e 0x202a52bc6d510e2 0xf0c25a4a59940e))) (q (q (w 0x1bbc477869494cb 0x15ea54dca0f0742 0xc9a52bc48114ae 0x14bc2ad4aab84d2) (w 0x171411a8b85155f 0xfe22e2c51f0992 0x94429a4ae5967e 0x158c41082518b7e)) (q (w 0x11ec22584b09043 0x171414980ec95df 0x2c02076c7970f1a 0x171617d89df0ada) (w 0x23ea13ac2750b9d 0x2bd415182a11516 0x8a22e7c51f158a 0xf3c29c89a1160e)))) (q (q (q (w 0x16642cb898f0136 0x2b140c685cf0b72 0x147c26484d5067e 0x12d422383c90df6) (w 0x30743b686050962 0x3b22e7c503153a 0xd9c1ed840511e2 0x12d453183c10d8e)) (q (w 0x2fc2d18a570962 0x18143cb878f0256 0x55425683250bb2 0x173c239876d09be) (w 0x15ea076c503153a 0x3b438b87351412 0x173e28184ad064a 0x1db421785c503ad))) (q (q (w 0x147c2e785790806 0x3b60768a9d095a 0x3b42ec850303e5 0x3b625683250806) (w 0x17f2192c4f30ff1 0x17ea2e2c0db01a6 0x47464345cf82ca 0x23c60eb87248c0b)) (q (w 0x1b6a4d0c4df1901 0x176428f8af3088e 0x1b5443886d70cde 0x28265b883268db7) (w 0x2c4e4a482731945 0x1efc608888103ad 0x1da606c87689103 0x1b1a593c4f71001))))))) (q (q (q (q (q (q (w 0x12d453183671952 0x2cde2408a570962 0x156c116852f1889 0x98c4f98a750cc2) (w 0xc841bb86830782 0x295c25a8a63116a 0x1b5c303866f15de 0x209c51486d510e2)) (q (w 0x15ec3668841140e 0x28a459b46618902 0x1c924f9c481140e 0x19844f94a5789ee) (w 0x210443886db164e 0x15ec36686d5104e 0x320428f85a3190a 0x2ec40ee82048cc3))) (q (q (w 0x71418782f311f6 0x32046088661058e 0x220c3de466181da 0x22040768661123e) (w 0x3b607684030cc2 0x1cba330c3e112cd 0x48c16246db9122 0x224607e86b09103)) (q (w 0x247e08283570815 0x2f8a1eec3dd1135 0x179c60884650ef2 0x226e1418c908ef3) (w 0x13dc3f087791901 0x13a24b3c0ed0eda 0x32221c1c4e70706 0x3b42b849f381da)))) (q (q (q (w 0x26a42fd4aef92ce 0x7b444049a981ae 0x89411089489103 0x2d641518206844b) (w 0x14ec1e584ed145a 0x13b64a48b131762 0x16dc29282d30e2a 0x21e411281f91552)) (q (w 0x2772169c5e708ca 0x15b45ed88530e2a 0x8940fc82d30ad6 0xb4e2f3846510f2) (w 0x21e411281f909d9 0x323c27444ed8bce 0x13b64a484ed0a76 0x259c20182d315dd))) (q (q (w 0x13b2169ca9d13e6 0x21e411281f916a6 0x2a74169812b00ca 0x11944b384030bce) (w 0x16c457c406593e6 0x3b60768c7883f3 0x19407687bf15dd 0x147c61640ed92ce)) (q (w 0x259c47d85e70992 0x272c0768aef00ca 0x307403280ed08ca 0x19603280ed0ef2) (w 0x1e02076ca8713f9 0x17e4325422589f6 0x30d463742d384de 0x16c61e18a4a89db))))) (q (q (q (q (w 0x317a2dbc30b1125 0x19452045f980ca 0x1a4436981d68c97 0x13b627685f90bc6) (w 0x252c2fcc5030f1d 0x21e6163820490a7 0x172e16785cb0b01 0x1e3c28082150fdd)) (q (w 0x1f54093880b0b96 0x200c42987ee842b 0x172e40587f9042a 0x1fe410a84fd1005) (w 0x2ccc16142158b96 0x214e07e89b08b97 0x252e36788290b51 0x202c53484f71005))) (q (q (w 0x104210ac2150faa 0x1b8a4b3c3df0836 0x7942fc46e390da 0x25e2436c11b0586) (w 0x21b459983810776 0x15d416184790832 0x46c15f828d051e 0x21b44288a5890db)) (q (w 0xc2456f48518b7a 0x2146283850b10a2 0x214642885031155 0x200a436c8b30b81) (w 0x15720e6c1cd10a2 0x14e44e048519366 0x25e651587d49157 0x17e2421c8430b51)))) (q (q (q (w 0x1fe2406c309101a 0x25e24d8c1e509ee 0x1a124bcc7d5092a 0x1fe24e0c1210252) (w 0x140c27b878f0f7e 0x31544bb47bf9006 0xb2c4c089b511f6 0x1efe09387710f7e)) (q (w 0xb1c143804d1381 0x1344b68324809b 0x1fbc521878f058e 0x1363ea82870f7e) (w 0x297c401880d15c1 0x141c0268807024e 0x273c3fc404d8faa 0x201c3a2847309ee))) (q (q (w 0xa042b485a9108e 0x1dc428289b1058a 0x20a436b86070a12 0x142c2e083090d9e) (w 0x1b3442081270a0e 0x1e942fc87270af6 0x8543ea81cd009a 0xf7c20e89f6839b)) (q (w 0xb3c42b45099006 0x1efe09386ae8bf3 0x178c404480d88f2 0x2c0c223885e9013) (w 0x25de283850b158e 0x25dc4038843140d 0xc92421c50b0a0a 0xfe4074833306be)))))) (q (q (q (q (q (w 0xf7c20e8a73006e 0x20b422984470e8a 0xc9628587710a0a 0x1fbc1928b0b100d) (w 0x200c284880d1086 0x1f8c02681cd064b 0x1363ea821512f2 0x12f20e6c5e90fd1)) (q (w 0x12f210ac48f08b6 0xb121dac499076a 0x12941b245098236 0x240c4d1450b882a) (w 0x13ac1608539081e 0x13cc3e8477189d2 0x13f43e8480d8fa6 0x210e01f8134905b))) (q (q (w 0x240e0d581ad0aed 0x15724bbc0510589 0x8fc57449798772 0x1ac51b49b189ae) (w 0x198622f86609383 0x150e2a1835909cd 0x272e09481210665 0x860998021025d)) (q (w 0x273e50c89eb0c85 0x1465c98051172d 0x27764c7846307f1 0xc124f9c575072d) (w 0x2d0c0a38305829a 0xcdc208410b8216 0x97457649f7866a 0x1b2e10c81eb0d96)))) (q (q (q (w 0x2a124fec2cb0b09 0x9e45d94a0788f2 0x1d3251bcb4f145b 0x241426e4a59890e) (w 0xa6c14b81af0aca 0x209c4238926920b 0x4bc30f861d1152 0x13d43454a5f81b2)) (q (w 0x1c541b1877695bf 0x69c3dc8b5295db 0xc242844aef8ef6 0x2e520d5c1a90356) (w 0x6b4274852f15c2 0x1dac57781ab0352 0x6a400989fe8357 0x1dac0d58509835a))) (q (q (w 0x1ad62cd86b48357 0x1dae0d681a709ad 0x2bb438a84f70355 0x46c28586208357) (w 0x2632285c41f07be 0x136a38ac5950bb2 0x26360d681a70a3e 0x1b7a4ffc3af06c9)) (q (w 0x1ad20d6c1ad034e 0x100235ac38106fa 0x124c4ba46df88ce 0x2bb624d84ba92eb) (w 0x122c577c45b097d 0x2c4e093884c95f3 0x325a59bcc5b0d91 0x115c2fd83db090a))))) (q (q (q (q (w 0x19c406d80d901a6 0x2d4660a89a2967f 0xff25acc127135d 0x10741fe4b5f8836) (w 0x2dbe20d83f896c3 0xffa5b8c46707f1 0x2e0e223845314fa 0x7fa5c2c4f30d49)) (q (w 0x10a436f41ff8856 0x2e6624585de8dbf 0x1a7a204c5630811 0x1a7a5cdc10d022e) (w 0x17c25d7c07100ee 0x20a45d645f181a6 0x6d450f4bad9152 0x11544494bb181a6))) (q (q (w 0x2efe30282c0976b 0x241a5e2c4f30fed 0x6f45e6c77f0c0a 0x2f5e40887ad0386) (w 0xb9433185c90d1d 0x26cc5468229174a 0x1fdc0e784c915aa 0x1dfc150823d12ba)) (q (w 0xa9e40882a3054e 0xa8c15388990fd5 0x2b2a151cc531022 0x16043fb8ad50a92) (w 0x1e5c1fa82a50a02 0xaaa153c4270fd6 0x14ec11482890596 0x14043fb81cb15aa)))) (q (q (q (w 0x1e5c21387eb0efe 0xa266288801054e 0xa9e23f83491049 0x1eb229dc3591155) (w 0x161440849b38596 0x2f5c15189b30512 0x2792144c8110f5a 0x11c420a86af076e)) (q (w 0x4cc3a5810108be 0x1ac30f83df0e36 0x11cc5d688128547 0xa8c4d9c71b0e96) (w 0x1e5c0358447035e 0x26ca151c8110e5e 0x1ac0d789b3888e 0x12da4f2c72f0f2e))) (q (q (w 0x34c08285f71306 0x1aa409a813302ca 0xa8c3ee89e50c3e 0x1ac22387cb1016) (w 0x258c3f5872f0f2e 0xe465242a39022 0x9b40ec829e9307 0x5c438782c50caa)) (q (w 0x5b40b7818902e6 0x15d41f8871b0e96 0x1c020b8c72f0f2e 0xa7e1fd81d9819e) (w 0x8fc0358ae502e2 0x260c0ea81d1047a 0x1e5c14981af0546 0x6bc0ec41718e5e)))))))) (q (q (q (q (q (q (q (w 0x7663cb872f00d6 0xa8e1208acb18d1 0x2004561814b1845 0x1c6c3a587eb09f6) (w 0xcfc0b6872f00d6 0x8fc15183f309a2 0x258c14981d1047a 0x6bc38d874b03b2)) (q (w 0x8fe3cb872f00d6 0x13542908c3318d1 0xd0c1ff8a6107c2 0x19543a8870e8547) (w 0x117c2388667001e 0x1fac2d182a31366 0x1cbc035871b0e96 0x204c2398b028547))) (q (q (w 0x8fc01680310546 0x1d2c0ec89630526 0x1cbc03581af0e36 0x1d4400741d98f2e) (w 0x171a11fc45f08e2 0x13520ecc79703b2 0x7640b842a38a42 0x5c640883631022)) (q (w 0x7660b886031021 0x1dfc5df8c010579 0x11fc1e188ec87e3 0x260e1ef8b608c07) (w 0x7946068b4f0c09 0x1dfc2798801059e 0xc9c13187f70bf2 0xa240b888a90cce)))) (q (q (q (w 0xa041f849b39022 0xa74347829503c6 0xb3c14d80d90e96 0x319214ec605035e) (w 0xa5414082bd03ca 0xa740df82cf1766 0x6bc3bf87f71366 0xa240b881d90e5e)) (q (w 0x7045e641d99022 0xa240b881d9038e 0x79c3cb41719022 0x76659385030992) (w 0x7643cb81c70d1d 0xba416241d98a06 0xa3c2e481e50452 0x5c2144c1211476))) (q (q (w 0xedc4c7429d8a06 0xf7c20b8415086e 0x10de2b780cc87e3 0x140c3cb81c10511) (w 0x1dfc2688b2703b2 0x90414444d182e2 0x140c2648acb0f2e 0x13443bf8b2703b2)) (q (w 0x117c00741d982e2 0xd64466428988e2 0x5c40ec87bc89a3 0x23362318bf883b3) (w 0x1ef24d9c2311169 0x18144b649e5838a 0x1eb416381c31772 0x9ba572c4cd0502))))) (q (q (q (q (w 0x17ec326810500ae 0xc8412586470c7e 0xa6c06d8057864e 0x1e5c57282850506) (w 0x19bc0d787cb1016 0x15ec36b86070c4e 0x204c28c84ff0fba 0x5c40ec87dd00ca)) (q (w 0x2c0e125821695cb 0xa0c4d983270642 0xa743cb81c50f5a 0x19bc4058ae50fee) (w 0x16a40b8857b0dae 0x15ec36788290aca 0x7643ee80651026 0x27943cb429d82e2))) (q (q (w 0x6bc14e86790f5a 0xa760b8850302e2 0x70c506810b0d1d 0x1943d686db037a) (w 0x1cbc0b881d90fba 0x26cc2d4410b853a 0x19e41418565042e 0x20a40d7880b0216)) (q (w 0x227c45a824b0d9e 0x1b5c33783210612 0x1f7403288130af6 0xa74397817103b2) (w 0x5ba085c17118ee 0x2cc20b8c16705c6 0x17a425d41d98916 0x20a4482429d8796)))) (q (q (q (w 0xb8e36b86cf0c0e 0xfea36dc49f131d 0xd0c01d489f88be 0x1b7e07786de8077) (w 0x1ffa4f2c22d0535 0x2802506c7f509e6 0x15ec3d44a018bc2 0x43e087841495cb)) (q (w 0x2c9e1bc838108ed 0xfea4e0c9c10969 0x222622384531112 0x1eaa598c69103ad) (w 0x178c5984b61930a 0xb3c3d582250f46 0x2c2c3ce4b3196c2 0x316a598c7ab1662))) (q (q (w 0x25b24bec3c912fa 0x47c4fb4b61824e 0x3fa5d2c417024a 0xd7c56d4bb98012) (w 0x26964d28ac295b7 0xfea4eec9dd1739 0x277422d81d90182 0x1e040f38a510d8a)) (q (w 0x1f3428184c909a2 0x13461ef841b190a 0x314209843f0aed 0x3242bb49dd8182) (w 0xfec1fe843b07e2 0x32626483df13ba 0xfc64c785211595 0x1b14064853b173a)))))) (q (q (q (q (q (w 0x13243c081e714a2 0x10ee3a98c850a06 0x1f32063c0c70265 0x10dc222443b8876) (w 0xfcc4c7849f029e 0x1cda21bc3df07ea 0x111c22983ff01d2 0x162c36788290b4e)) (q (w 0x13543d585150af6 0x13f41ef84371096 0x1b1408f853b09ee 0x140c3c081e714a2) (w 0x10ec3e68c850992 0xa461488c1e886f 0x2e8c14884370f59 0x1e040f38a510d8a))) (q (q (w 0x32143e685030992 0x1e7a148c3df0ea6 0x322148c29109a2 0x49c20c40c98016) (w 0x18402d85f6886f 0x2e4c02889a28877 0x13462c588c4888b 0x1042425c09702f9)) (q (w 0x224a208c41d07be 0x31d43d149dd902e 0x2efe108878094a3 0x2e7624f84a51739) (w 0x27ee29e84a313f5 0x1ea2128c2510b85 0x6245ac4bcd8f9a 0x120c1e184ae96b3)))) (q (q (q (w 0x2f7e1af841497af 0x2f9e14781210581 0x14c440a87f112b5 0x196415a47f18902) (w 0x93a32cc2910f52 0x30419a424f81f2 0x2fa62088b090d5e 0x189c09a806b177d)) (q (w 0x2c9a5dfc4b10d66 0x11e45848b5d049e 0x196438c80cf177e 0x17a43cf8b310b46) (w 0xcd2593c447123a 0x104458486af023e 0xff41a18b9d0ea6 0x29441ef8b27072e))) (q (q (w 0x2fa419f8b9c823f 0x47c01b8a7307f2 0x47e1ef875314a2 0x93c39b8453177d) (w 0x2cc432c871915b6 0x47c48e85e90f3e 0x47e3df8479019e 0x47c1cb8b9d0f7d)) (q (w 0x117c4b2411f87be 0x10460088bb8849f 0x47c148c2910f51 0x196622f8bfe823f) (w 0x47e08f841d0521 0x2a1a148c3431415 0x97447a47bf8bb2 0x16562ca85d1168e))))) (q (q (q (q (w 0x107401b8be914e5 0x17642ca48f587be 0x225644a8b5692cb 0x3821adc12506b5) (w 0x10342ea4a878b16 0x2c2655283fa8bab 0x121c53a83930d05 0x2a142e085a90b56)) (q (w 0x181c42086e7149e 0x17c2593c58b0ca2 0x12043aa45f181b6 0xb8411b8c0a8eab) (w 0x268c1db8a7885c3 0xd04041839c94f3 0xfa61f488e0968f 0xa1c15582b70bfd))) (q (q (w 0x1dbc12e82c48557 0x4844d145ff83d6 0x13ac27482c50772 0xf8c2bb82e90022) (w 0xaaa008c4c9050e 0xbac172801101d6 0xa1c26483e30aee 0x91407582ae8023)) (q (w 0x7ac11481cb09ae 0x4400b82870992 0x8a41528b388557 0xa1c06085ff0582) (w 0x13241558011002e 0x135c12282ae854b 0x4742ff42ab8396 0x4415282ab0452)))) (q (q (q (w 0x4614384c9002e 0xa963bd81a70f71 0xaae2a4854b0975 0x1b4c172c5030f89) (w 0xa8c00a454b8a92 0xba42bb83e1131e 0x13944d1804f058a 0x28ec5608229050e)) (q (w 0xba629c85090992 0x7b40e782e50d11 0x13640c0833285cb 0x152436982e489cb) (w 0x13ac0f684e5162e 0x1424264801105d2 0x7b42728a1509aa 0x4426482e909d6))) (q (q (w 0x73c27242e58a12 0x13a427381ed066a 0xb9428480110992 0x13542a584e685cb) (w 0x73c50a8689066a 0x132400884e5038a 0x140c43c8688839f 0x15242a686d30eee)) (q (w 0x69c0d4876b09d2 0x132400881cf001a 0x73e1af8b8a8023 0xba62bd86d11211) (w 0x132417281cf0021 0xb961f2890a8023 0x1352272c1171359 0xa1c16d454b931e))))))) (q (q (q (q (q (q (w 0x234a2ffc2c50586 0x170412683ab0866 0x1b5c337831f0b86 0x168c4f386cd1082) (w 0x26e42c585a90726 0x2ea2126c6cf1052 0x229a18fc45b08c6 0x3ac44845c3851a)) (q (w 0x92c1c6889290f3 0x27ac19383210b5a 0xdf425548919432 0x1642fb44ab86f2) (w 0x13dc4aa48a793aa 0x1dd2484c4fd11c3 0x16f44844775832e 0x12c454184b49217))) (q (q (w 0x118c37c495594c6 0x46c5cd445b88b6 0x28ae24a8a2a9507 0x32da43cc0f510f1) (w 0x176443e4ac18322 0x2c5e1f28b9890fb 0x2d7a087c3e7021d 0xf841274b3987be)) (q (w 0xee07c803a849f 0x26ba2d9c5070b65 0xd2430149af8312 0x1ed61b587b48c07) (w 0x16ea50fc0d3143d 0xe2c36345bb939a 0x1b1e4f489ce8717 0x1ffa448c9e91121)))) (q (q (q (w 0x8f40b749cd89ee 0x16a211ec90d02e2 0x166c45049cf8a0a 0x13e43ff48a18bc2) (w 0x2d5e28a8b7493d3 0xdda4e4c3131391 0x13a25afc7fb170e 0x2e2e2b5892104a6)) (q (w 0x2e6628180110f01 0x1b0c1bb848504a1 0x10cc2d546c39722 0x124c2ef44338b1a) (w 0x2e6e1e584bc9723 0x2de258fc0e9163d 0x2e8c11443a7874e 0x22c663d88b116f3))) (q (q (w 0x2de62b9828d16f1 0x22c25cec2f51601 0x1e52458c2bf051a 0x61c6314ba380ca) (w 0x22f44194bb98942 0x123c5774bbf939a 0x12b40e686a295df 0x1a8e27d87fe839b)) (q (w 0x23ae475856f10d1 0x2fd25f4c2cb119d 0x7943b84bed80ea 0x189c35987548ee3) (w 0x14dc4d24bf18c3a 0x12842e849a58bba 0x127c21b459b8b36 0x95413f45d187ca))))) (q (q (q (q (w 0x9fe3bd8a0484ab 0x1752502c2870581 0x1ac40d45d59566 0x4bc51a81349037) (w 0x2ace2408be4946b 0x27e25f2c3410801 0x113c34149f984f6 0x28445bd8a4a97eb)) (q (w 0x20a4413884104ca 0x1acc35486a70cde 0x2a6c25a4bf98b16 0x21545084a9b8902) (w 0x22cc559485584d2 0x21c43aa4bff84ca 0x2532600c6650cda 0x2b5461d494d8422))) (q (q (w 0x1e742408a850a5e 0x1e8447287ad1082 0x47c1088781129a 0x30164b1879f1662) (w 0x13ec3d1853915a9 0xcfc36283e1002a 0x100400e8b1f07f6 0x33c00384470e6e)) (q (w 0x4cc09a84b114f6 0x301430e86a700b2 0x23943d684810f32 0x8443c0894d0f42) (w 0x1e744b1879f1662 0x8443c0806b023e 0x10ac003c58511a2 0x9c0ed81f691a3)))) (q (q (q (w 0x18e451a8bff1426 0x2ff460640018002 0x29fc21d80010f02 0xf0c1bb868312b6) (w 0x23bc43883dd096a 0x113c33786270c7a 0x1bcc37786f10892 0x2b0c297897310be)) (q (w 0x6943d6858b0902 0x1e643d287530f3a 0x258c3cf87191662 0x102a000c11f09be) (w 0x207c37788ef06ce 0x1eb4184848104e2 0x30342ee8bbb0202 0x1d4c21a82cf03ca))) (q (q (w 0x1e7459889630f3e 0x15cc264841d126e 0x646880070002 0x47e23d83db10dd) (w 0x8920edc00114a1 0x1cda0fbc5dd086a 0x78c22986c503ea 0xc241608343110e)) (q (w 0x241c4588b79174e 0x258c3cf87530196 0x32e1678b310b16 0x71c37e827d0de9) (w 0x47447686c50792 0x120406581010246 0x89416789630f3e 0x1e8c3d881f70f5a)))))) (q (q (q (q (q (w 0x1e72000c1db0002 0x60038001083a 0x1ea2003c9b316e9 0xb12065c001171a) (w 0x40406581e51062 0xe9c184852f0816 0x209c420881f150a 0x4ac0eb87ab0d9a)) (q (w 0x43d4857b090e 0x76e0008ae48197 0x29d4341851716e9 0x293c2e0822b0f42) (w 0x2f6c297822916f2 0x1d4c2b9828d1062 0x32c2c587990f4a 0x2104367882903ca))) (q (q (w 0x75c3d581db0d9a 0x22045f940cb8256 0x13a429785c10612 0x2f320fbc1e50806) (w 0x13240fb42258002 0x1b34420858b044a 0x4ac0eb87ab03b6 0x2144a040cb8196)) (q (w 0x1ea40658b8c83b7 0x892065c7ad0002 0x254416241f7899a 0x8a41f38121051e) (w 0x1d4c0e381c10d8a 0xc245bc8a26844b 0x8943dc87ab15c2 0x2bc458c8bdb0a5e)))) (q (q (q (w 0x7940fb87a10992 0x1eb4065879d0ea6 0x1ea2065c0010f52 0x32c3d080011732) (w 0x1ea4065878109fe 0x7c45cc40cb8002 0x1ea461080010f52 0x30820fbc1f10002)) (q (w 0x32c5e942259732 0x1b2c5bc87cc84e3 0x1e04452827112da 0x1d4c065871903ee) (w 0x1f32065c0010f52 0x79400087a9172e 0x8943d440cb8196 0x1ea2065c0cb0002))) (q (q (w 0x60658001190a 0x114c065c891096d 0x102c0108b4a83ef 0x12bc1c685a6844b) (w 0x15bc2ea4271889e 0xe3622488d286cf 0x22e2257c3bb0a21 0x162c46345118bce)) (q (w 0x175624b8bc28b4f 0x2be231cc0eb1441 0x14dc5bf463d8836 0x11a62f384688d8b) (w 0x28ca271c45f09c5 0xeae40f85c10756 0x276a2e0c7590f85 0x118c5f244a38946))))) (q (q (q (q (w 0x1bd608c8bde8d97 0x2ca22cec59d0001 0x8d237ec2870592 0x2b644de454d8a9a) (w 0xefc0bd471983de 0xa145b243bf82fe 0x11c02282c28e6f 0x2dd4119829a8ea7)) (q (w 0x1ec09183be8f03 0x28bc05a8aa102c2 0x1cb203dc3cf0136 0x298c34e416184fe) (w 0x1e6603287d2877f 0x88a3cec0650fa1 0x13c0c14223889e 0x144e06d85128f3f))) (q (q (w 0x181c47786ff0529 0x1bfe4b986f30dde 0x19223d0c1890479 0x1b0c5c787e504ca) (w 0xf1445488410cda 0x187c30e862517e2 0x12040358135188e 0x21c453186c28f47)) (q (w 0x19943368c011082 0x34c2fd85fd09c2 0x120441e87a301b6 0x201c3e3841d0fb6) (w 0x1e54168872d0d87 0x137c21a85810afe 0x2b0c29780110002 0x1e9626481a51026)))) (q (q (q (w 0x28543d181cf0fb5 0x117c1fd8b1f019e 0x1c6c3a4854b07c2 0x14bc26f806b0d86) (w 0x204c40387c70a72 0x135426b81af034a 0x132456187a50a92 0x1b0e3ca80110002)) (q (w 0x8443b8cb790ee1 0xd8c39686c3059e 0xa962648a3b054a 0x10d42a88c030ee1) (w 0x1b0e2648a3b059e 0x15560f6855515a5 0xa3c3008a150612 0x6bc00880010502))) (q (q (w 0xc2443683208c03 0xd84199811d057e 0xe4085858b0c02 0x15242be84d509ae) (w 0x132456181a50a5e 0xfb449985c886c3 0xe5408e876107ea 0x14e426b8561142a)) (q (w 0x2b0c00886c30a9a 0xfa400c46018992 0xfa41a1833287d3 0x180429185210452) (w 0x132456185391476 0x5b437f873c87d3 0x2bd44d881af0216 0x248c489851509ae))))))))) (q (q (q (q (q (q (q (q (w 0x263c57185890886 0xc241fa83f307da 0x2b4c02782c5068e 0x14bc1f481ed039e) (w 0x2b0c3618539034a 0xd8400880010992 0x8a42cf864e87d3 0x2bec1518523001e)) (q (w 0x14e451d83e91596 0x442648ac30d86 0x2b40c4873c87d3 0x21dc02586ff0b4e) (w 0x42c1ca83d7039e 0x15844d88a15035e 0x148c1a384d509ae 0xa341598229117a))) (q (q (w 0x16041f48281051e 0x69429784ad06c2 0x1b0c2a685391476 0x4400084c91586) (w 0x2b420e8508815b 0x281c5d240ad854a 0x2eb437689730e3e 0x1c7c593829a8567)) (q (w 0x28541fd81cf019e 0x1c442a581f507c2 0x1cbc159844708a6 0x4400080bf0e4e) (w 0x135c01c81af034e 0xe8451942b38992 0x21c44f385a9096a 0xcb4224844f1052)))) (q (q (q (w 0x1bfc0af86ed0de2 0xd862c589730902 0x1c6c39e845f053d 0x1e1c2a583e100d6) (w 0x168214fc4d7035e 0x2b8c20983a1887e 0x272c50a828f07ce 0x42c1b0829f039e)) (q (w 0xe410d822b0566 0x135c57481a7035e 0x2cbc2bf854909aa 0x14e415280ad0422) (w 0x4400084cd034a 0x2b62648ac30a5e 0xa7e14b80d31635 0x2f2a152c3630e59))) (q (q (w 0x202405642b397fa 0xa3c1f38ae2815b 0xd8626481cf142a 0x10521f4c6c30421) (w 0x15942d4443f856e 0x15360e687e88887 0x147c47387571269 0x1cfa2d0c4c90bc6)) (q (w 0x6bc1eb871b0f42 0x156426b8c310a72 0x1ac00084c9046a 0x33419942358f12) (w 0x302414682eb03da 0x15521ebca3b0452 0x8f40b686c102e6 0x15f438d873f03ea))))) (q (q (q (q (w 0x2bd44d88235035e 0x2ef41eb852309ae 0xfd41f983ed0686 0x1e240358763067e) (w 0xd8c2d087210992 0x8d621380110002 0x1c140c4823f02e1 0x1b9c39f866f0caa)) (q (w 0xd401685a90e36 0x145429181af121a 0x8d45658b2115f6 0x1c843f5858b00d6) (w 0x41b184270f12 0x153426481a50022 0x21942d440358b42 0x167c21c8ae2846b))) (q (q (w 0x272c1d08416847f 0x135426b803906c2 0x13240d2821b0a46 0xa3449e8b4886c3) (w 0xd8457482290a42 0x132451d80110a76 0xd458787630b42 0x10f44d7830286c3)) (q (w 0x5442cf88f905de 0x1b02177c28d1766 0xedc1dd86eb194e 0x195438282ef1692) (w 0x220437382b70cde 0xa342d484e909ce 0x2ecc28a85210a92 0x132451d8ae90452)))) (q (q (q (w 0xbbe00887890ec6 0x14bc1fd8b271405 0xd7400a84e907c2 0x2c7c36081ed15a6) (w 0xcfc035871b0e7e 0x135426b81af0072 0x1614177822b0a46 0x1e243f187b30afe)) (q (w 0x1c841b087cf0b16 0x153426481a50fd6 0x440008b2f0b42 0x15da177c035161e) (w 0x6bc14a828107de 0x148c54084d509ae 0x26e437386070436 0xd762a687eb088e))) (q (q (w 0x2d2423b818900f5 0x14842a9828d047e 0xd7457482291766 0x1b9c33786550e0a) (w 0x1fac17784471372 0x15fc58787630f12 0x16842a68035165e 0x426481a51476)) (q (w 0x2bc201ac0ad0022 0xaca01ac03507d2 0xb0c2b9873b081e 0x8440f282cf057a) (w 0x2b648d840a80f7 0x229a098c131036d 0x110c14b41a587ba 0x10ec301895a847f)))))) (q (q (q (q (q (w 0x2159c0d3025a 0xd462542ef9486 0x1ec51b8bbc86bb 0x7943b185f9181a) (w 0x258c1ae8789059e 0xd865fc8a9a86bb 0xc2c0db887b12a9 0xc821d0c987061a)) (q (w 0x17ec1bb8a751802 0xe8406d80d30bfa 0x120441e858b105e 0x234a1d0c15f0892) (w 0x21044388973141e 0x83c50886dd0dca 0x57c41784490742 0x20bc1c6420f8902))) (q (q (w 0x25cc55987550962 0x1b74420858b0902 0x20621d0c6e510e2 0x17421f43d780ce) (w 0x18243c3405d86ba 0x1b4c01a81d707d3 0xfbe2c082d1086a 0x1e541f9c0350bdd)) (q (w 0xfbe48e83ef086a 0xfa2207c31b1349 0x15fc20e8435006a 0x103e207835c882f) (w 0x1c8c21a85010e2d 0x10e62c082d1006a 0x10f635486ed1929 0x224c06d83550bf5)))) (q (q (q (w 0x1e4414d89cf0c8e 0x112421e88a91052 0xe4442a8bff105e 0x6d4240858b1762) (w 0xd82196c32d0002 0x143c2d9856706e6 0x141c21e88a90f22 0xcb437f8855105e)) (q (w 0xe442248bff036a 0xcb624080010b16 0x234c27088b312e5 0x13821aacbff0d06) (w 0x2fc462380bb0b9e 0xd541e182a71802 0x1edc3f7844f0892 0x41968391107a))) (q (q (w 0xa9e03584810b16 0x1e0c107c20f0f15 0x10d401a84df0f1e 0xfbc20b84390b16) (w 0xa9c1ae86d30002 0x1b4c1ae803509be 0xcb621c841707de 0xcb421a803512bd)) (q (w 0x2a2c546432d881e 0x2d3c19a4355850e 0x2b0c39d81cf0aa2 0xb3c5f3832d06ba) (w 0x310a1b0cb610ae6 0xe4462389870892 0x11e41158389019e 0x104c60487c914ce))))) (q (q (q (q (w 0x49c02e892b160a 0x1d9c42b841d07be 0x290c00085010f6e 0xd742c5804d006a) (w 0x7d407c833486e7 0x299c23c80e10e6a 0x49c49586af082a 0xf7c02e8adb14e2)) (q (w 0xdcc3a78857083a 0x262c2c5835d006a 0x17601a83e9006a 0x48c03d8a3714a9) (w 0xb3c3af8c0d023a 0xdce167885703ca 0x1761b9836300b9 0xdce19685e307e5))) (q (q (w 0x1e5416781e506c1 0x1743bd87db06e6 0x25aa02ec32d0bc6 0x1a9c553870d17da) (w 0xb3c0f28545181a 0x17420185090902 0x17d41ae832d0bc6 0xcb42f180350fea)) (q (w 0x162c3c7820e86c3 0x1ec3328a94841f 0xdce02e835d0a8a 0xa9c1b98783041d) (w 0xa4c1b0803509be 0x1c5a107c35d00ba 0x2fbc35842a786c6 0xd8c08e81230622)))) (q (q (q (w 0xb3c0f28c0d00f6 0x83c02e84030a12 0xd41b18c4e86e7 0x83e1078373054e) (w 0xa9e165850906a9 0xa1c46789ad14f9 0x21c446d840a86ab 0x24fc37786f111de)) (q (w 0x28441aa81010c06 0x1ce43a087450742 0x3842c5848109be 0x83c00082cb054e) (w 0x100c24083610b16 0x1761ae803500ba 0x2572107c48101ed 0x17401a87f70422))) (q (q (w 0x171a108c32d0bba 0xcb42ee805d006a 0x814516807a806b 0x8442be8b950216) (w 0x17401a879703ca 0x7da01ac32d0bba 0xb74449405d8866 0x278c5aa8a7a80f7)) (q (w 0x58e23d81628423 0xa9e1ef841d07f1 0x2340b7817302d9 0x13242a5408d88e2) (w 0x5ce1f0889e82db 0x16e216ec551016d 0x11741f08ae30542 0x3c4a142a18b2e))))))) (q (q (q (q (q (q (w 0xd561d783b2865b 0x2d40578239011d 0x2be07d8000811f 0x2a5211cc0150659) (w 0x34c21d432d8cde 0x187c62d435d8266 0xdce21d813286c3 0x21d0cbc10b51)) (q (w 0x162c49242d585aa 0x1fc38c82bc8767 0x48c5668bb312de 0x1d3c4ac88cf12e2) (w 0xfa60c48287006a 0x31fa1f7c5e30f29 0x7ca1f2c3e5093e 0x1d3c1c8847911ea))) (q (q (w 0xfe21f9c7970b16 0x2e0c000440f931e 0x105e2548c40882b 0x2d1221cc9d10001) (w 0x15b41fe443d8952 0x131424b831e87fb 0x123425f443f8986 0x10fc1e5831f1752)) (q (w 0x14ec54e443f919a 0x1c53a44438eda 0xd0432c8a24800f 0xa2403f8a0b0522) (w 0x10cc44842898312 0x284c4d98a5a88ef 0x63c21f448d8726 0x11a61e88468887f)))) (q (q (q (w 0x2d720b6c51f02d9 0x125e1bc8035094e 0xa9c508833f0f15 0x26e42df84470446) (w 0x1e343c186e70de6 0x261c185858b006a 0x33c09386af08f2 0x142620e83df072e)) (q (w 0xa5c1408b330589 0x261c18485090c0e 0x49c56786af08f2 0x125c3cb8379006a) (w 0xf7c1cb80cf0f2a 0x264c4434509883a 0x2b4439a812508a6 0x2d741cb847901f6))) (q (q (w 0x162c01a837907be 0x107400084970f2e 0x7ca1cbc7950a12 0x4bc53d8101132e) (w 0x19a4336899b10e2 0xc841848662892f 0x2b4438b8735092e 0x4067888d01f6)) (q (w 0x143e16583e88a13 0x29ec39a8aa70df6 0x151609585090002 0x8922a4c10117d1) (w 0x1a9c313882707ba 0x2b743c785450d66 0x41c485090a92 0x8963c380350f1a))))) (q (q (q (q (w 0x1e541128ac903e5 0x89600082cb072e 0x411280050e2d 0x89619f8c6c800b) (w 0x249c2a2c3d907fe 0x1e2c19f89048aa3 0x1c0430f81b91152 0x1fec21d80db02ca)) (q (w 0x1e3c3c1837712b6 0x151440b41b98712 0x1df423885510372 0x47a2a2c0350f1a) (w 0x10ec0b2411f8892 0x15461bb895b0ff6 0xdca2aac47f14c9 0x21c42aa895b0aa2))) (q (q (w 0x151437386e50c4e 0xe243c787830efa 0xd43c6834d023e 0x4bc15981328a8b) (w 0x154408181b88aa3 0x189c41486a70aaa 0x151434c8693104e 0x1e3c3c1834d023e)) (q (w 0x6e601a878d0712 0x40c5aa801f0bed 0x4d453d88c1020a 0x187c354862f025e) (w 0x114c06c88a300c6 0x15163c1843a803f 0x1bec04381890abd 0x2d5425a83c10146)))) (q (q (q (w 0xe243c787830a8a 0x2d7a051c0550206 0x11242b38023102e 0x20a445182970536) (w 0x199433388271152 0x279414186428aa3 0x15143598607052e 0xc84193824b0146)) (q (w 0x1cd401a878d0aa2 0x1e0c3c78389003e 0x92c4ee45458206 0xc8419385670506) (w 0x19b414b875b0892 0x189445488a3104e 0x4d22acc61f0c3a 0x1a242ac812f0a8a))) (q (q (w 0x6e406780f901d2 0x1e3c3c1801f0e6a 0x6e61c480350f1a 0x11ec23f822f00f5) (w 0x29ec46081590496 0x1aa43178321064e 0x114c45180630cce 0x57c183879680f7)) (q (w 0x894200422f88a6 0x8bc39a822588e2 0xd43c680cf13e6 0xc1e0dc87170856) (w 0x1ec39a80ef0449 0xe243c78783060e 0x1c5c21580350f1a 0x1e5400287870372)))))) (q (q (q (q (q (w 0xe3c0ad4005872e 0x18c354862f096e 0x114c03d81b99146 0x1e0c44680ef0e6a) (w 0x1ee06787950f1e 0x896582849f1751 0xf7c3cd85df0232 0x1403d8787084a)) (q (w 0xf7c11286ae80f7 0x2112c005024e 0x17742cd43079302 0x424b83210612) (w 0xe3e06786610e6a 0xe3c00fc1b9003d 0x1e0c330873508a6 0x6e606787870f1e))) (q (q (w 0x60a00fc453003d 0xc6c0aec18502ba 0x3e40748689013e 0x1e3c3c1801f0e6a) (w 0xb9a1c7c4a9019e 0xc240c281530bba 0x1cd404f84970642 0x407d8ad101d6)) (q (w 0x6e45d484a9071e 0x142204fc0cf0f0e 0x1e1c3c78783003e 0x113c451401f819e) (w 0x1cd20dcc61f0ab2 0x6e400080fb003e 0xd43c6878f0f06 0x1d6a00fc0cf0f0e)))) (q (q (q (w 0x1bfa07dc231046a 0x88c2fd83530046 0xc9c07d8a751126 0xc34224844f0aa2) (w 0x1424107815f0616 0x40c04f87970b16 0x4bc09a8101020a 0x1e3c3c18787003e)) (q (w 0x7e06780350f1a 0x7c04fc41d0449 0x143ca807b0e2e 0xa1c4b889c8803f) (w 0x2ea203dc5dd0596 0x1e5a112caff0b36 0xa2c000423582be 0xb9e558886e8517))) (q (q (w 0x1e341a685490159 0xb9a1a9c001006a 0x1e54223834d08f2 0xd43c6809f0f0e) (w 0x15e416b82b4871f 0xe5e4fe800085af 0x1cd2165c2cb0001 0x25ec165845307d2)) (q (w 0x15241a9834d104a 0x1e3400082d70e2e 0x20921a9c479006a 0x4d2159c5b50566) (w 0xcf41b843e98ab2 0x1aac19ec4f311e6 0x10961bb83c30aaa 0x36c2f685fd0ce6))))) (q (q (q (q (w 0xacc081883d07d2 0xd3408f82e7089e 0x209c3f88796892f 0x1a9c35683ad0942) (w 0xf0c2aa80931752 0x18344ad824b073e 0x19c21d8321064e 0x125c030812d0aa2)) (q (w 0x20f422782b30206 0x1c5c1a6811f05ce 0x1e343c787830856 0xc9a049c479006a) (w 0x36c1f4855101f6 0x113c44983770ff6 0x83c185830d0892 0x12a43cb83f30b16))) (q (q (w 0xd43c6878f0f06 0x2d2c15940fb873e 0x217406980db089e 0x1e0c07d8add0b6a) (w 0x11e401a878d0f1e 0x163c263873681f7 0xa5411688930376 0x184c31b80df050a)) (q (w 0xb44415420f86ee 0x83c168c01d0d12 0xd43c6878f0f06 0x312414b420f8e2e) (w 0x92c10783ad8eb6 0x19bc3038321064e 0x114c22786990d26 0x1e0c56e885d080e)))) (q (q (q (w 0x92c1d6420f8f1e 0x19421d6c321064e 0x1e3c3c183ad156a 0x11e43c380350f1a) (w 0x19921f9c3fb07b2 0xf6401a878d156a 0x11241c844a187f6 0x12841f944a98b1a)) (q (w 0xfce23c84a90f0e 0xfcc22788cb14c5 0x113c4ca43f388f2 0x37a250c0350f1a) (w 0xddc117861305a2 0x12a41f980bb0942 0x11e43c78783041e 0x3ec38b839f0aea))) (q (q (w 0x1e1c1fd83d907c6 0x24c1fd83e11752 0x143ca838f06a6 0x24e04f8787003e) (w 0x177429e831b0ba5 0x114c39a86611752 0x3ee5b988d48177 0x20a440a85670741)) (q (w 0x199433388271152 0x26bc5508acc841f 0x1bec0c4809b079e 0x83c193826304d6) (w 0xe7c3418a750456 0x11243a7878f0f06 0x162c2298735089e 0x83e01a878d01f6)))))))) (q (q (q (q (q (q (w 0xacc4bd810111d1 0x52c2158717092e 0xc241078ba902e6 0x2ec3cb81f301f6) (w 0x113c224878f0f06 0x1e341a684530e6a 0x25ea05dc787006a 0xd340f988250a1e)) (q (w 0x1c5c3c380350f1a 0x7c3a7807a841f 0xb5c2a4820f0126 0x24c00280bb0002) (w 0x114c39a801f013e 0x177457f401f8f2a 0x892049c30900f7 0x1e1c11a85dd0636))) (q (q (w 0x1e54002809f003e 0x2d1c04b8688800b 0xc0411b824509a6 0x5bc0b481470292) (w 0x7e043874f02ce 0x5240b582e102f5 0x157c059804513f2 0x3e40748689012e)) (q (w 0x21c3a78a89003e 0x10a407986ca803f 0x2ee18d859a8167 0x2eaa074c0d90eb5) (w 0x26cc19385a9045a 0x5be17b800082d7 0x20e4c1c90001 0xab400041bd837a)))) (q (q (q (w 0x8b640e8000841f 0x207ac0f50001 0xac4000422f855e 0x3fe14980fe846b) (w 0x2071c0e30001 0x3c400040eb81d6 0x3f607e800081e3 0x20e1c1c30001)) (q (w 0xb240004237858e 0xa1e1438000855b 0x2157c29305fd 0x71400042b185e6) (w 0x72e0e58000838b 0x742159c29305b5 0xa4c0ea41d18526 0xb1e149830283ab))) (q (q (w 0x2164c2930601 0xbe400042d185f6 0xb6e4a7800085af 0x2179c8cf0001) (w 0x1b4c00042f185e2 0xbe64cf800085ef 0x217dc9710001 0x23ec00042ff8d0e)) (q (w 0xc0e4da80008603 0x21a9c9ab0001 0x39c000438f93be 0xfce4fa800081cf) (w 0x224bc75d0001 0x2a4400044a1951a 0x14265a18000898f 0x2287c67b0001))))) (q (q (q (q (w 0x4f40004545913a 0x15265a08000827b 0x22a8c9470001 0x2aec0004559915e) (w 0x15de48080008abf 0x15c2187c30f0001 0xa4c47845718526 0x16862dd80008afb)) (q (w 0x20fcc29303f1 0x160c00045a79292 0xc9614983248b07 0x22fa0ebc29303ad) (w 0xa4c0b845bb8526 0x16fe44b800082e3 0x211ec2930479 0xa4c20845c790f2))) (q (q (w 0x173e42980008823 0x2008c0110001 0x9fc00045df940a 0x17b637e800084ff) (w 0x20b0c1610001 0xa8400045ef8c72 0x7e149801e8003 0x1a7a149c2e30af5)) (q (w 0x103a150c123023a 0x2322171c41b07be 0xae2207c4530966 0x266c0d242b981e6) (w 0x6963328669104e 0x1204341895b09c2 0x20d2259c4510896 0x190c02c85f701ae)))) (q (q (q (w 0x9944ea830b14ea 0x30045f883211556 0x292a02cc4810966 0x210435989d914c6) (w 0x2aac30e862717e2 0x34441a40d784ca 0x7c457984ec81a3 0x29ec40784b1088e)) (q (w 0x189c06b86b31022 0x1f0c40181a5114e 0x158c07040d781a2 0x22a4414823e834b) (w 0x12ce45186ce847f 0x15ea2b1c18b08d5 0xe4c28e45f5849a 0x255228ec5ab0b52))) (q (q (w 0x283c449460194da 0x183601a880c8c13 0xb640958abf0b09 0x13ec3e946138fb2) (w 0x1f6431cc0350c6f 0x16da309c6130f0e 0x16de19082651556 0x157a327c5030c25)) (q (w 0x13dc3e9455f8686 0x157c34f8b2d0cc7 0x1e1c0e2813d175e 0x4f607a86130c9e) (w 0x1cd4258847f00b9 0x228a02ec7870f12 0xf8411c455f88a6 0x13c4bb423987c6)))))) (q (q (q (q (q (w 0x148c0e584dc87c3 0x88e11189728c9f 0x56233dc8470809 0xa6a343c4b1109e) (w 0x18ac4548157004a 0x209c240802a804b 0x21c402e402b9082 0x1b3c36a866f1052)) (q (w 0x143c9857b0dae 0x114c3c487830f2a 0x17625681550f2a 0x1e4c4e987bf082d) (w 0x1e1c18d85a31746 0x174216878882af 0x1db43c9462b82ae 0x126c362862b0d5f))) (q (q (w 0x28ac0ab805d0f12 0x1784235822482af 0x55c39a818b0936 0x263c42d41578636) (w 0xbc40e483f2844b 0x15bc07c88690566 0x7b450d89210d12 0x1cd40fa874f03d6)) (q (w 0x1e4c3c3806500ba 0xc6c2ff81570f12 0x22d4051868887e7 0x33c07c88d7033a) (w 0x28e2bd86d510e2 0xbc412282b31185 0x22c1a08175073a 0x1abc0f581ed0d12)))) (q (q (q (w 0x11c425a83c10146 0x1b5439a887103ea 0x1e1c032857b00ba 0x1d3c23c84a7082e) (w 0x1c5c18d85ff0f26 0x1e4a045c1570f12 0x28e1f9878d09e2 0xacc0b58929053d)) (q (w 0x5d63c987170f06 0x85c40285551465 0x7ae12587830f1e 0x8ac29689af0df5) (w 0x88c0af42458e9e 0x11240f542239426 0x88c10b89eb089e 0x1e3c45a83210496))) (q (q (w 0x20a436b866f0f06 0x21c436688410d9e 0x1e345d1857b0daa 0xc9a0f5c78b0022) (w 0x121c2198a330462 0x1b5c33787830f1e 0x1b3c4148b750726 0x13f42c588c50af6)) (q (w 0x20a400342239746 0x1b5c33783210d9e 0x55c3cb40078af6 0x1e3c41e89a9000e) (w 0xf7436b86270f06 0x29ec3c486cd104e 0x2e8c2bd86d510e2 0x2a74264838282af))))) (q (q (q (q (w 0x44c0c783b50eda 0x26e42978309088e 0x20a42018a85103e 0x15ec36688410d9e) (w 0xa7e42c87891746 0xa7c3cb85e1087d 0x1c5c53d878910b2 0x15ec36a887102ae)) (q (w 0x2ea20abc7351746 0x1db454e844307e2 0xfec06089f6853f 0x76458b848b006e) (w 0x1d3c221829f063e 0x2bda060c41b07be 0x62c5cd41d98bc2 0x1a0a1c1c4670932))) (q (q (w 0x23140038455089a 0x2e8c2c587830f1e 0x3043c387310f2e 0xed61c18735073e) (w 0x26e42c48bb70f2d 0x15ec3678829118a 0x111c3b6815708f2 0x1e1c5d18383076a)) (q (w 0xfc454e43838182 0xe0c5d488ad0f1a 0x3bc62d8716876b 0xf540b986fb019e) (w 0x189c0c583b5042a 0x12320b9c57b0dae 0x20a44208b751792 0x1b5c36786cd0cde)))) (q (q (q (w 0x5cc0ab857b118a 0x2e8c3c1878f0b16 0x1db20b9c0c10f0e 0xe0c1e88ba91142) (w 0xc7c57681730f2e 0x5cc3cb85e10706 0x174c29b876c82e7 0x11e411187970bc2)) (q (w 0x19bc190830902ae 0x3043c3857b0dae 0x2b2c1fa823c82af 0x4428a818b158a) (w 0x1b3c414806516ea 0x3043c38ba30af6 0x2a743b6815708ce 0x246412a417382e6))) (q (w 0xebc0ec87751402 0x2e4c2228537076e 0x2a740b987970bc2 0x55c23380c10eda) (w 0x183 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76473265994285508910686260),(1,6247244621162274576897000062631940),(2,1135044006570106920),(3,1819524076835643498),(7,119860593524869),(8,15504023604),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,4462645157823357293383526704914472),(16,153933305790469),(18,15384823264198680281093),(20,515044718533180521813973803150),(21,15237582622516415488022),(26,2040039),(27,120960776290437),(29,8449347462419258081413),(38,876630),(40,140203236565127),(41,7305658333200229924999),(43,435607954788804544791999896000321412022276),(44,2576128492271973256361501207535641),(46,9298122875835357921309),(49,1927609366165757972),(50,16979533911),(61,140204444344510),(69,77078171589888255907250216),(70,7564025361115448058004),(71,515044717463179285298995593348),(73,140204444344383),(74,1216014784571498502),(79,9298280527665604337704),(80,8301967182757513920662),(81,5172628534293940458486676276944936),(85,140203706269883),(86,3579091739247999762454),(87,10537312308),(89,123708816695429),(93,17181958363),(95,548888),(96,123706333405224),(99,66522131382280),(100,69823915677937673893593235),(101,7708187255893969360901993266790466),(104,423386195674996755),(107,8052730667180552387098780100698137),(112,563017030140936221),(113,84122639949876),(115,118208037281844),(116,11807303344999421419545),(117,10000425012),(118,1153061709319962744),(120,84122639835188),(122,10268876852),(123,69827377741886),(125,572013783833829438),(126,10000310324),(127,5756068780064155664437),(133,17047003262),(135,972895730300821651),(136,756688860172288040),(143,563003285842878534),(152,51180957174882100489991900257442799636),(155,139103321718937),(158,8449572657244570042420),(174,8191210138977971642510),(175,572025878663102551),(176,138546787024920),(177,1540284404982276118),(178,1261037034399662085),(180,76472675441733133644497041),(181,114859760166774358537576493),(182,1139537714687459534),(183,103915459944500),(184,623988277066311086771828523061),(186,34714232425109795175579498362605879734774396157958),(192,125909249327237),(201,7674552683927042113669),(206,66522131382292),(207,1153060607593250989),(208,139103322087600),(209,139103322169492),(210,563003286044172317),(213,1335320),(214,15369609379),(219,762603104460553606615871422470),(220,5699666615676275420161756730138644),(221,10773348923201055662084),(222,95119098552372),(225,92919806599220),(226,125905424130100),(228,95118829854772),(229,125905692565556),(230,138555177050236),(231,127008761372807),(232,774711505958502453),(233,1026915284316102788),(234,1026913085091250229),(235,1139537709519003701),(236,140202833731774),(237,7674624745370176069774),(243,1040455773166313607),(245,415984426895716826636651692072),(247,1035923583082487942),(249,9371909852130196578344),(250,1286291),(251,7708187255893969360900892949757981),(252,77682818994189793674723381),(254,9445804942310728138925),(255,623997043697225914418342690969),(263,828760198978109492),(264,980554901198310718407522664477),(266,1013430327178821792),(267,4649056922773817245740),(270,53332622934064),(274,981899631557910660),(275,1540300898462031959),(276,102266259734690),(278,104465953898548),(279,846774597487591476),(282,846777896022474804),(283,12416524340),(284,14161658060),(285,1139547059999326328),(286,623988276918759653830160449589),(287,1878069771338424340),(290,96722256680230120145133608),(292,980554901272097694702830632989),(294,13909417057456000352318),(295,137453853434013),(296,115465919361883271307444302),(299,77078356169952520334934057),(301,8818507533770757832839),(306,175930383654953),(312,114860939934234693262360653),(314,5152286701149666038394332898271368),(319,138548733771828),(323,1466420),(324,7933027779539941597317),(325,12013690932),(328,1031445275376517253),(329,8449491560013536600084),(334,9187491980684071469263),(335,981902927542034472),(336,117657878691926),(337,125909249663172),(338,138555176222744),(339,136903963369668),(340,169328347611155),(341,8818611144054810575064),(342,12416393268),(343,851282595698409525),(344,139100906020916),(345,1116994423688986677),(346,16711614617),(348,1031445275443667077),(355,138551149953077),(356,1135011022429847605),(357,16711622708),(360,139100905775156),(361,32038674262801896899411984),(362,136901614182452),(363,139100905906228),(365,103366442385460),(366,77682302390743850795761800),(367,15975429841075831193626),(368,105016045478050),(369,8449622216636043550926),(370,1139534965237276850),(371,4612122919274464075846),(372,572025880273846364),(373,124258908332187),(374,136904298659993),(375,125350097354793),(376,851275997957562420),(377,101165137297460),(378,1139514621251829917),(379,17181909044),(380,118210654576692),(381,828760199582089268),(383,76169374120717993496444980),(384,1139514621251829812),(385,101166815035444),(386,9298010288047657279635),(387,136901949571124),(391,125906699231284),(393,140200551743650),(394,1153061706232332450),(398,7748727289405614060789395989651518),(399,1013431426019033128),(402,7932671974825662357557),(404,80273342496835),(405,180335008161859),(406,3547327),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(414,1042443439870068585368710610948),(418,125358017388676),(425,1022418281489924148),(426,127008761323727),(429,999917328870793351),(430,119996218070699937080983573),(432,228700096462865),(433,2039961),(434,126457663250566),(435,631415012194254306317853589671),(436,1022576859608056048777880059908),(437,188022797295683),(438,4686035998008270110749),(441,14647975838706609340434),(443,15053020595190753755202),(445,923326993851793540),(447,932334193106534532),(450,986377388634980484),(451,119860593524899),(453,307041169708493862060008423452),(454,20771439044079435365527062735395242030),(455,1139529467074682932),(456,563017030140936284),(459,16711876660),(464,114859316620756203868667949),(467,1720444885033148487),(468,9445881522746249461917),(469,4259615217133407014786686390476987362814967852),(470,6491133676272589314955955927425044),(473,69827377856560),(479,58488547095799759462933123253595029532),(483,1585335794821341201),(486,77379554490089513927573649),(491,3579091732646768836625),(494,1540282755445891091),(496,109414159106183),(498,1126020867820282043),(500,170158797820741757707687475583432677031944),(501,139104932782233),(503,1157562004707180584),(504,1040457422635385037),(510,138003206406292),(516,1540298698364862486),(519,4686035998008270258205),(520,702645114753835061),(522,63475837256996001871011892),(523,1148540514217558056),(528,16711950551),(529,15101255833),(530,4549793044062136929648818161521490805758427140),(534,17114800353),(537,208915598663771),(538,17181909161),(539,122060220809414),(540,846777896961876020),(541,1787965337627672585),(542,9408771827179080302737),(546,1148544913942167758),(557,1117016417478754424),(564,1139534415682797773),(566,1139534415682830481),(570,9335169515514481582200),(571,940931148534572090232270340162),(580,311992929939422362203222278210),(587,125358822285364),(592,6789203555527171481652),(593,9408956492909435781240),(596,68725987065947),(597,1144037465621446861),(599,15436669071),(601,1697925785169862676),(611,1026922426577354792),(613,15436906723),(616,69827377963100),(617,62870636653085369849487502),(624,1819630179841818665),(625,986391683225854100),(626,1040432680938971271),(630,139103523110999),(631,1022608294704956338390071697430),(644,84672462872628),(645,126458266853510),(646,26391030734868),(647,101166076821556),(648,1139541562978214096),(649,2150158270771006118239077379776518),(654,14021164875011286925356),(662,21475205137),(666,1648378493358686254),(669,127008962699471),(671,1148557005885292701),(673,1148544913740849359),(674,120960708714548),(675,1144045712428351662),(676,136900204798004),(677,1062975421309206734),(678,138555176222816),(680,896305396288897076),(682,193520556761167),(684,91269733990452),(687,15385147560757058314260),(689,1153045214564819101),(692,1878068121400131634),(696,1139537705760907317),(699,9408623198495906701364),(702,9334737104521325355032),(705,140754200231988),(712,16980582553),(714,9445881522747390787746),(717,140754602909886),(718,9408969982263881269300),(720,633901773380099974109601497140),(723,9445872497402972487732),(727,176480810377236),(728,519972560299802664479294716514971857305644),(729,4095636594410358423596),(730,3468379728163712974868),(731,792320012448531250890679009321),(733,5756068781163868618805),(735,103366442246196),(736,16644776003),(737,105015374389413),(738,15089733919008555704326),(739,81922609283096),(740,16779067539),(741,8486430124843791220886),(742,1153061709118496990),(743,1031425481684066356),(744,14698602694),(746,9445881507354093674656),(749,169328750534676),(751,101166211055668),(754,139103053660188),(758,11007107124),(759,1134989028707237940),(760,14499438108649850052614),(761,563017030140919888),(762,4686036011202946547774),(763,1787965337157812228),(764,16711868585),(765,1823994134176776196),(766,1842008532686258180),(767,9150440836859256045718),(768,551315923019910383822771350907974771392556),(769,53332153065494),(770,139648111247486),(771,3547445),(772,4259921471595942850919671708045275787168170028),(774,136904500232278),(775,3481873),(777,117658012811350),(778,108099036849946628),(779,3252503),(780,3173137230899041058820),(781,10293760624173689438274),(784,14899929241),(785,2695449),(786,3514649),(787,3547417),(788,3318043),(790,3394439627832545198100),(791,3514653),(792,3219749),(793,3252517),(795,126458199195689),(796,136903559659561),(797,139103389311123),(798,1153045214363574432),(799,1769972931565568044),(800,14352044320389790793794),(801,1783483730447679532),(802,14499618272979467206722),(803,1819512527466643500),(804,1842030525603495980),(805,1139547060468113449),(807,125907236134964),(809,53332488298513),(810,21475172369),(812,986376289861664908),(813,14794766178158820032578),(814,3187007),(815,1148548762098712766),(816,17114554525),(817,126458199482454),(823,3547457),(824,3318109),(828,66524010659876),(829,846844077627690171988894261273),(830,3481929),(831,3514697),(833,14942340130748496445506),(834,80273342496875),(835,3579091739244107087892),(836,756685010740740136),(837,1026900988382969956),(838,1134987379439861884),(839,1143994578694602878),(840,17181909145),(842,12618144956902162448454),(843,3514711),(846,307041169708493860410606764060),(847,963850593599782998),(849,138553901154345),(850,1035908187637710950),(856,684627416702812184),(858,17114554531),(859,32947139744644019507281964),(863,139103120875677),(864,1008886589873487968),(867,14611532850166615474222),(868,657604719426961424),(872,3121529),(876,140754468692184),(877,1031446924644434117),(879,123708212748441),(880,762603103169222970812420751366),(881,3121273),(884,118761685811348),(890,8523368657784918974599),(891,88520953921552),(892,1117012568181407864),(895,314474552969070140199497277476),(896,238710573137821704),(905,1585336894333091927),(906,140204712960188),(909,238710573406298120),(910,1116976830361927800),(916,981897982155882520),(921,74961665948361610570694804),(934,15053034108739421585474),(936,76170591772475986719899784),(937,104465953792135),(938,15238595941778422685775),(940,14563614787),(941,1441321209106374676),(946,1126004373065261213),(948,96725430024618897746141209),(949,15839568035),(950,15436415097),(951,130857387729071),(953,9408668237791386419350),(956,139103590686889),(960,114859316629765052390809620),(962,991294),(968,169328750534692),(972,1139537163924217958),(974,1139536064412590180),(975,8191250689517230866567),(979,14093884496543895789647),(986,14648255077280829849604),(988,139103724937380),(990,139653278580857),(991,17114833101),(992,9445746397716005191887),(994,1116972980930379896),(1003,262463237744567271133242507268),(1021,15089828501747556081668),(1026,208915598770235),(1034,1540287703718486098),(1036,3579091732646768836616),(1037,3579091739244912386068),(1039,1720444885033271358),(1040,115465919361872275654205518),(1041,3468379737509561810964),(1042,3468379737509561810952),(1043,3383639),(1044,3416445),(1046,125358687854678),(1048,130857387319462),(1049,138553766936697),(1051,140204443983974),(1052,139102919516317),(1053,138003475005588),(1054,51682885181447),(1055,17114521753),(1056,3383679),(1057,1261021641102753799),(1058,1387137825643929625),(1059,1387154318519672857),(1060,119858781192347),(1061,8191075029339883053191),(1062,140199679279254),(1064,77379960255388947599196335),(1067,16711868600),(1069,125358352932996),(1072,210562987049040),(1073,9445881510652762488994),(1075,140200081932438),(1076,140200082030742),(1077,139103590695108),(1079,3579091739247999860806),(1080,3514721),(1081,2892097),(1082,936844940499099784),(1086,140204712624301),(1087,139103322169540),(1089,8523156940217947791447),(1090,7010469897823791005838),(1092,65289742580820402420555828),(1093,945882303675396962261567692846),(1095,2150175605558518093897895155974188),(1097,262470492037476332793191841836),(1098,9408965499556988289186),(1100,16711950520),(1101,762601289780520574314646487046),(1104,140203236532443),(1105,1878069770264682516),(1106,101715093651496),(1107,983009019209995691254937231378),(1108,3416373),(1109,127008962633926),(1110,11275280487),(1114,991280),(1115,1720444883154198590),(1117,1148541614534819993),(1118,127008962560166),(1125,1589839394112970772),(1126,1153045214162165920),(1129,274854729019115366590001463342),(1131,66522131365896),(1132,69827377725502),(1134,1261037034668236817),(1135,628941247698974383220416757902),(1136,89618654371940),(1137,15238051027666000945239),(1139,16980582616),(1141,1153061707440390294),(1142,3579091736498750930966),(1145,3449161),(1146,1121518367771648162),(1147,139103322169477),(1148,137454121795771),(1150,115461875015701),(1151,1585335794821480539),(1153,16778936483),(1156,10939777145),(1157,17114095737),(1159,563009333559525456),(1160,53332622934078),(1162,34088417640468),(1163,7748194942240954539450896461873196),(1164,140753461969069),(1166,17181909207),(1167,12618036868861837647879),(1168,1148555905367113890),(1169,68727664902206),(1173,120411020517526),(1174,9445746394417134690464),(1175,153941761531912),(1176,3726481016211514793992),(1178,9445872513349582553256),(1180,9408839379524223475862),(1181,1261030437330010129),(1183,115457101795687044351639596),(1186,153941761531924),(1189,207266331443308),(1193,1040435979876712623),(1194,7139717697535322645810782765695020),(1195,633900261816956552704962044024),(1197,14610298737421724516418),(1200,141303955308668),(1201,2040033),(1202,1148557008100360354),(1203,123709958054086),(1204,139103590695076),(1209,14093884498193632993367),(1210,140202833797270),(1212,9445795929614452318384),(1213,92368640614409),(1214,436899743067701265),(1215,3579082725447514095624),(1217,136903627669652),(1218,16980582584),(1219,572008833883742228),(1220,193520556802065),(1222,139103590449315),(1223,125908712800453),(1224,140204511707358),(1228,140203706245310),(1229,3449113),(1230,2629913),(1232,15301812327),(1233,117661570228358),(1235,153934379556886),(1236,122414069709916001290829830),(1239,8191129076933927813265),(1241,8121065517),(1243,8301827554674377588872),(1244,208915733127260),(1245,1040435979876483207),(1247,1148557009912447198),(1248,3579091732647842619414),(1249,1121515065209725076),(1250,1720444885033402430),(1251,8120680496),(1252,1153061707238965410),(1253,968382232652865668),(1254,138553901154425),(1259,126458870571104),(1260,1585336894333083677),(1264,1117015317564457080),(1265,193520556679197),(1268,1135033558257049641),(1269,208915598639163),(1270,9150580475938179620984),(1271,1117010915222388856),(1272,1720444884831576111),(1276,102266460979345),(1277,140204712845519),(1279,126457864577158),(1280,1148544913673683120),(1284,1441321209106415661),(1285,120960709066900),(1286,138553902006396),(1287,14094897809210108289103),(1288,1711436586065633325),(1289,21475876923),(1290,108312969494662),(1291,1040455223477985427),(1292,1711543788650594349),(1294,120960708673605),(1295,391842307055493139),(1297,140203236311206),(1299,118210252128422),(1300,1540300898059345987),(1301,1843415),(1303,932341890627543180),(1304,140204712886460),(1305,269902968788186869195566759980),(1308,1819512527466668073),(1309,15503999151),(1310,1261037035473543173),(1311,69827176415294),(1312,136354743648297),(1314,74961592143371466978656376),(1315,3137598),(1316,122060220711062),(1317,63473212927221098099327446318045315116),(1318,34086538362900),(1321,76473265944715673285705885),(1323,126454038732824),(1324,123315119564631490473680962),(1325,2576128491667288936085707345477676),(1326,17114833121),(1327,3800421121490753363990),(1328,124809335308436),(1329,193520556818509),(1330,193520556818511),(1331,8412697201091672653972),(1332,17114800343),(1333,9445881514501657575622),(1334,122408425186410819356295234),(1335,119688342092277903713206338),(1336,127008023109798),(1337,136903963369620),(1338,1819524075560099884),(1339,140202162454706),(1340,9408965495159814340742),(1341,1585335794821480477),(1345,84122774044758),(1346,1720444885033402462),(1347,572025878663118877),(1351,6493974569610130817159),(1353,66526963794000),(1354,2621631),(1355,120960709066773),(1356,130307430326404),(1358,15302197369),(1359,136354744041512),(1361,125354795540508),(1362,119305065381912),(1363,193520556818449),(1364,1139548160517742812),(1365,21475205161),(1366,1153060609606852828),(1367,129756332163183),(1369,14093884498192760496175),(1371,8486475169637499846790),(1372,126455112474664),(1374,120960977502356),(1375,136903760986136),(1376,1013423728363749521),(1378,129757876101284),(1379,16980582569),(1380,17114800312),(1381,129757876101316),(1382,92369111253032),(1383,118761685827734),(1387,1010265461440143036158426333250),(1390,563003285842878486),(1391,8412372896833289904169),(1395,3375225),(1397,8302034753247350751377),(1399,1153045214363582624),(1406,1031445275040972933),(1407,140754602811582),(1408,1139548160517439645),(1409,4649056922773817270316),(1410,972895731106570390),(1411,130855843766437),(1412,8117513229725864738840),(1413,16980582615),(1414,1040453574143393927),(1415,16711950552),(1416,972895731106242695),(1417,140202162405542),(1418,153933305790481),(1422,123705863200796),(1425,4685968444013859700798),(1426,7563957791726800871560),(1429,69521425955105635693084806),(1434,1013428675763445908),(1435,84630194470885587897491476),(1436,123709488136340),(1437,101166211055763),(1438,127008962355364),(1439,551314261484843848226273820464185927213077),(1442,8191286718314249896081),(1445,262474421489161483201370275844),(1446,122060287959187),(1448,77379554481079015601078406),(1449,15302156409),(1450,119687567288493311217205314),(1451,208923115118717),(1452,8191322737215798485137),(1453,968375086901149849),(1457,314468810091802611547632033836),(1459,7969961814928219381896),(1460,1031445275443699845),(1461,9445746397715199426717),(1462,14942159951025246642182),(1463,1013430876867543236),(1464,1013428677508628637),(1465,15237582618667923464254),(1466,208915733127276),(1467,193522435891277),(1469,115465033918169381509677135),(1470,140202833838225),(1472,17114652897),(1474,1035908187637710949),(1475,25502392427),(1476,124807321796758),(1477,77078282337941328869294242),(1480,9408852906269715611783),(1481,140203236565190),(1482,15503483006),(1486,9335178530957926088861),(1487,104465954029703),(1488,1035947774888738918),(1489,756672915240050728),(1492,981897982156013608),(1494,1878069770264682532),(1497,12819202210),(1498,20771337599841348607198328976205774877),(1500,9408825870374407446678),(1502,123155436830816),(1503,1135015968889602169),(1506,139653278580839),(1507,67101803230257777208434838),(1508,1720550988039798831),(1511,136349576364152),(1512,101167016566950),(1514,139104932864184),(1515,1585336894333091919),(1516,1116971880478351369),(1517,127008761045158),(1518,1117016417612955768),(1520,1148554259388268664),(1521,1139548160047980764),(1523,118209849376915),(1525,9408956494009484279928),(1528,1265581320789745743),(1530,1002769214664167623753611198530),(1531,9150598490336890814584),(1533,34086538346504),(1536,1445725305884565583),(1540,1040426083063971990),(1543,6493961058811382956168),(1547,117661570228367),(1548,238047824478228),(1549,837764099563708551),(1554,9445872497402972487837),(1562,15436906537),(1563,1139548709937578146),(1564,8191129076934129139854),(1566,136354877866025),(1567,972878685320454280),(1571,3579091732647842619412),(1574,74959046177398833338679416),(1579,126459139260440),(1580,126454038077464),(1581,153933305774097),(1582,138001461330070),(1584,136354743648359),(1587,126458870407264),(1588,139653412798505),(1589,126459138850857),(1592,126454307004444),(1593,633900261816956547207403905144),(1597,124807321944214),(1600,15436906617),(1604,125359358943328),(1605,126459139350649),(1606,125354527105048),(1612,1819630179841818668),(1615,1139532215585407016),(1616,139102717714579),(1628,65893467737977604350853262),(1629,62568921720526574835605640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c38988ad0719 0x2acc4b987830f1e 0x120413886cd1082 0x1b5443886cf1052) (w 0x162c06087890af6 0x1d5446941579746 0x25cc3c1878f115a 0x9c436688411566)) (q (w 0x21c436788290902 0x2e8c2c5857b0daa 0x209c0ab869507b6 0x3043c4857b0d9a) (w 0x1b54438855482af 0x5ce06087890af6 0xbc411781cb0aed 0x1e2c0f48287015e))) (q (q (w 0x28c34485ff02ea 0x7418d81f50116 0x1d3c08081050ff6 0x22e09584030f06) (w 0x8409980410bf9 0x11241bb808b0816 0x1e3c1ee84b114c6 0x19bc5d185790f06)) (q (w 0x20a436b86070c4e 0x21c436688270d9e 0x1cd43cb857b0daa 0x1e24201815700ba) (w 0x1060b980650182 0x16242d584470e65 0x15dc11088950ada 0x20a45d185790e9e)))) (q (q (q (w 0x1cd4095857b0d9e 0x11e4032840300ba 0x1e5c06087890082 0x724117417582ae) (w 0x17439a817502de 0x19406087890806 0x28c0f5416f850e 0x15e40b78acd048a)) (q (w 0x33c23c812b0cde 0x15ec36b8627025e 0x17439a80410f2e 0x3043c4840302ae) (w 0x1d3440240a380ca 0x17dc2fe82170d8e 0x5ac45a80d30496 0x1e0c3c780a30642))) (q (q (w 0x20a4303866f1746 0x4bc02081730d9e 0x189c099805b0042 0x860ab857b0dae) (w 0x840458b7706ed 0x1cd40b9804108f6 0x1e3c0ab879700ba 0x2e8c20185790f06)) (q (w 0x1b5c303866f00ca 0x1b5443886cf1052 0x8606087890af6 0x1cd425089531571) (w 0xbec5d9806500ba 0x100c060878901ea 0x1c5c45282870e9e 0x133451940418042))))) (q (q (q (q (w 0x20142248555153e 0xc84125821713d6 0x1e3c1e3816b116a 0x181c33785790f06) (w 0x21c436788290dae 0x3043c4857b0daa 0x22e5d180410b7a 0x7e23883d3003d)) (q (w 0x24e418989f909a5 0xf3c0c98111087a 0x7c5d484170136 0x1043a7808b0df6) (w 0x19840108717030e 0x13dc469401f8e6a 0x1b5443882710f1e 0x1b3c41489b90892))) (q (q (w 0x21044b98ab30b16 0x3043c4857b0d9a 0x2a72045c7831746 0x22c3d3878d158a) (w 0x16a42238515047a 0x1e5c0f9858b1372 0x1942018187003e 0x210436788291746)) (q (w 0x3043c4857b0d9a 0x1c5c39a80ef0082 0x100c032805d0042 0x1e1a00fc0c10f12) (w 0x17fa010c01f107e 0x29dc21b841306ce 0xc8418484a7024e 0x1b5c33780210566)))) (q (q (q (w 0xf7c2bc87970af6 0x1822010c01f0f0e 0x113c22482311426 0x26e42d48bc9116a) (w 0x210436b866f0b16 0x15ec36a88710d9a 0x17623e88fe8083 0x1e243c1878f0081)) (q (w 0x1e5a010c0210182 0x107c44489b9107e 0xf7c06087890042 0x1e1a045c01f0f0e) (w 0x1742051c01f053e 0x25ec1e48371068e 0x1e2400f87870df6 0x49442541118182))) (q (q (w 0x4440c482890d12 0xcec2bd86d50cfe 0x117c24f814b157a 0x1e1c07380a30702) (w 0x2bc0458717003e 0xe8c53d40218042 0x1b54337887103ee 0x16342bd8a930dae)) (q (w 0x8439a84530b56 0x1b8c06087890f06 0x1e5441c80a28043 0x22e00f87870042) (w 0x16c30382a90c31 0x235c0ce86d700c2 0x7c3c180d90af6 0x1ee2045c08b0e6a)))))) (q (q (q (q (q (w 0x28c28f80c18002 0x843ca8a9d0eda 0x7e4000408b8116 0x11742cb86d90b72) (w 0x28c28f87b90992 0x843ca8a9d0eda 0x1e1c0458717083e 0xfbc2bf4001803e)) (q (w 0x168c0008793083a 0x27c5158788803f 0x7e00f80010f26 0x33c1b8862318b5) (w 0xd341fc83fb0676 0x1c5c37d897b0472 0x63c0c883c107a2 0x1e3414e84bf0976))) (q (q (w 0x109c00f8787006a 0x8600087930bd2 0x109c1b088a30b05 0x22e00087930bd2) (w 0x1bec04580d90b05 0x130c0c781910e2e 0xc7c23383cb0e6a 0x109c2f48021088e)) (q (w 0x82045c0010f26 0x1e4c04581cd08ca 0x14f464f40218002 0x1d3c2eb89bf0b2a) (w 0x1e4c0108789000a 0x26c0c2408b8002 0x4040a186fb0612 0x327c343897d1222)))) (q (q (q (w 0x24d406c85b5088e 0x1c5c27685e305ee 0x1e4c00287870856 0x7c04581f30002) (w 0x1447380210f12 0x843c480010f26 0x1e1c49a84ec8117 0x22c39a8473003e)) (q (w 0x1e4c0108789000a 0x1e2400285e30002 0x8600087930042 0x327c1d883bd0aad) (w 0x178c010851f126a 0x1e1c27680010f26 0x258c3c4401f803e 0x43c9801f000a))) (q (q (w 0x161d184768003 0x2e8200fc4990799 0x2010c6f9006a 0x14942ae408b8a06) (w 0x28e03c84ec813f 0x39e28081e70001 0x403a806f0f89 0x49607c82888223)) (q (w 0xb7a0a5c5b10969 0x137c2fa41578506 0x5be1848a57017e 0x1cba0b9c30f0001) (w 0xa4a0b7c16f0636 0x10c30c4175819e 0x36c02f87008087 0x18e4563800080bf))))) (q (q (q (q (w 0x1f643bc808a8327 0x2d12045c82d0326 0x19bc06541c9831a 0x21c436788290dae) (w 0x1a0c00340cb8daa 0x1b5443883c700ba 0x83400040078af6 0x7160e280008397)) (q (w 0x20e6c3cf0df1 0xa1c272407180e2 0x7a6104800083cf 0x7ae237845d0029) (w 0x19220f9cc890fcd 0xc84193830b04d2 0x92c00141f784ca 0x19bc303832101d2))) (q (q (w 0x67445a86d7007e 0xe06c857b11ae 0xe1a0fcc4fb0e11 0x1a92104c48b0922) (w 0x83621087c509ee 0x10843e2890b0665 0x13a422382aa8443 0x6a4347820d05d2)) (q (w 0x10843e289690d1a 0x285419c84d70a2a 0xccc0d6841b0412 0x13f43e241ad8442) (w 0x6b434584210413 0x17a42a38556835b 0x824199821f006a 0x1a2c1cc839506f2)))) (q (q (q (w 0x2e12104c5bd067e 0x87e3bb820d806a 0x1f12110c4f3106d 0xcfc34582211216) (w 0xd1419982090efe 0x1dac4148b568413 0x194346857b0d9e 0x258c3bb42218666)) (q (w 0xccc0d6869f0442 0x24243e241ad8412 0xccc0d6877f085a 0x8265a98332835b) (w 0x13d4110c5f90001 0x8243bb80350d4a 0x82634f868b0666 0x176507805d1495))) (q (q (w 0x88e3458b951709 0x2106c20d0d15 0x1f1464584ff1106 0x1a2c1048223041a) (w 0x6b60d686c10666 0x15ec367882916e9 0xce450a89690d1a 0x6b4199876b0a2a)) (q (w 0xb3c2a982048413 0x1a9427d8001086a 0x1dac1048777006a 0x28540d683330352) (w 0x6b426688e08413 0x248a106c3330412 0x263c48185890126 0x135c28a86b507da))))))) (q (q (q (q (q (q (w 0x8343bb85dd0afe 0x25a434682090efe 0x6b41998a150672 0xd427d86a48127) (w 0x24c4c68b52835b 0x2634345821f0d1a 0x1a2a104c68d0126 0xce4435420d89fa)) (q (w 0x87e346820d0126 0xe1410f84f30041 0x1a2c104837f06f6 0x1a34049833910d6) (w 0x87e2cf83e48413 0x79a111c1270541 0x17842ea41e7855a 0x9161bc83f0847b))) (q (q (w 0x1ada00fc191003d 0x141c46942558a0a 0xa4e2828a328513 0x2f22012c0dd0049) (w 0xb6400040dd8b16 0x9de13b8000853b 0x213cc2790001 0x6f400041bf837e)) (q (w 0xa7e1678000837b 0x213ec27d0001 0x1e4000427384e6 0x1de03b800080f3) (w 0x203ac0750001 0x70c000406f80de 0xa8616680008387 0x211bc2370001)))) (q (q (q (w 0x77c00041dd83ba 0x7860f0800083bf 0x20f2c1e50001 0x71c00041c18382) (w 0x7ee0fd8000838f 0x2100c2010001 0xb5400041e383c6 0x81610280008553)) (q (w 0x2101c2030001 0x81c000420b8416 0x7be0f881ee8003 0x7420e9c1f103a5) (w 0x7c40ea41d183e2 0x7c60f882b283ab 0x3fa103c5050755 0xaae59c841b16e2))) (q (q (w 0x13aa156c1c509b1 0x13dc35282b383ca 0xb362818339066a 0x88c5d9829f057d) (w 0x1b9c30382950502 0x1774347858b0b52 0x100c156891d0412 0x6bc26a82410a2a)) (q (w 0xce416687c509b2 0xb3401084fb0126 0x861bf838506f6 0x135426c824103a1) (w 0xa56279868a8483 0x19e42bd85651295 0x10540af42cd8a2a 0x69c19b82090126))))) (q (q (q (q (w 0x33c21d83e8859f 0x113c29883ff12b6 0x287c0af86ff088e 0x1a7c167834d023e) (w 0x215c35287290d1e 0xca401a81ff0bba 0x8242d180930d0a 0xe141bd8337035e)) (q (w 0xb3e36081a706fe 0xfe436784471759 0x834010842f0af6 0x82419b81af0126) (w 0x1a2a010c1a70f8a 0x23f414d41a7855a 0x6bc16642d5975a 0xce404984d909aa))) (q (q (w 0x8fa166c20d0412 0x136c28a85ad11fa 0xb5641482d5035e 0xce404984fd034d) (w 0xbb20d3c2cd0a06 0x168c04981ff053a 0xe141bd83370412 0x4ac0d387c50356)) (q (w 0x69c0d687c48357 0x90456f41ab8356 0x2e5419a84e683ff 0xb3634783390a6e) (w 0x1a2c0da806b0e01 0x260c06782210482 0x6ac35883390126 0x15ec36880408483)))) (q (q (q (w 0x8426c820c85b3 0x1f1419c8093095a 0xaaa120c1ab0482 0x1b040d583df0126) (w 0x12cc2bd42418482 0xaac58787c48557 0x6c20080d9088e 0x1ac4049820901fe)) (q (w 0xf5459b42df8356 0x33c0d586b1098a 0x24fa174c0930802 0x296c12a81b7123e) (w 0x178434780dd16f6 0x159c141818b05d2 0xa6c11985a50726 0x8fc4138841052e))) (q (q (w 0x1b3433786270c0e 0xaac2bd86d70d9e 0x10040678b0f0f8a 0x1a1419482df08ce) (w 0x8240d586b10126 0x95216fc2410d3e 0x2df434780dd0262 0x8cc1c986c90506)) (q (w 0x210462d82970536 0x19bc3138607047e 0x15ec36b86cf0d9a 0x82434283290556) (w 0x90434f81ab0d62 0x4c616f84270f8a 0x20540d488bd0d49 0x24c16a83d9066e)))))) (q (q (q (q (q (w 0x1b5c30386cf0672 0x8242bd86cd104e 0x90434f84270f8a 0x130423c820d05be) (w 0x90421387c516a2 0xb5410641a985be 0x24c1e583d10472 0x1b3c36b86070672)) (q (w 0x109c3e282090af6 0x14b464c420d85be 0x162c27e851c85ab 0xba635d86cf1052) (w 0xba450884d50d15 0x2dd428a8393167e 0x1784347858b1372 0x209c0c5820d0352))) (q (q (w 0x15ec36786cd1052 0xca409880d90036 0x12b410483390126 0x109c3e281ab0d62) (w 0x4c6120869f05be 0x119c00d80d90555 0x109c3e28131088e 0x8240d586b105be)) (q (w 0xb3c26c82948037 0x6c19c80930b02 0x7fc14f80350d4a 0xce404980350d4a) (w 0x13c416686a48263 0xb6401084d90d16 0x1a1419481310f8a 0x1b0419c80930412)))) (q (q (q (w 0x160200dc1ab0036 0xab414a4021853e 0x6c19c8093035a 0x4c63e280350d4a) (w 0x27c416941a7834e 0x20a421980ca8353 0x21c425b83a30d9e 0x65c4db40cb8daa)) (q (w 0x20d6c07f04fa 0x82613e81ff83ca 0x8360f181ed13d1 0x613c81c10001) (w 0x13c02482419812 0x20cc4e68bbf0a06 0x902106c77b041a 0x69a120c1270ef6))) (q (q (w 0xa56016820117ce 0x49c14a8b3d1811 0x13a41dc89a30482 0x27345df85030992) (w 0x2d6a120c77b1066 0x8c60c42958542 0x15ec00188d70dae 0x78c0d3400381b2)) (q (w 0x31ec16185c90047 0x83412042ab853e 0x906281880e841b 0xab613c82730451) (w 0xffa166c5d90751 0x11d41ef834101f2 0xcfc26e42cf86f2 0xf7c5b742d38a42))))) (q (q (q (q (w 0x152c0ba8a6085bf 0x14840e28799139a 0xdf41bc82d3048a 0x13dc231833f05be) (w 0xdf412241758a06 0x97c12e818485bf 0x15842a380c30972 0x2df407f85bb0ab6)) (q (w 0x316c385808704fa 0xde414d86570c4a 0x298406783d10e56 0x6bc0e381c50a96) (w 0xf441698521073a 0x5d416f87fd09f6 0x118c19f837d06f2 0x7ba061c4270852))) (q (q (w 0x15cc18e4175812e 0x40416182c10612 0x210441381e509de 0xa5c01381ba83df) (w 0x18c431f82830f22 0x2b3c58285ca804f 0xa1414c425d87be 0x4340d3425f81a6)) (q (w 0xd46334283822e 0x11c419f84008533 0x97608d825c85bf 0x72a174c1c30bd9) (w 0x71c0c042ed84fa 0xd0c37442f18992 0x82c14682ac861f 0xbe214ac2a1052a)))) (q (q (q (w 0x70c11a42f98686 0xf7c55b40f181e2 0xa2c0e2820e863b 0x261a18fc8a5092e) (w 0xa643ef43298612 0xa7614e82b48533 0xb0c16085c30415 0xcce0ee8228856b)) (q (w 0x1dcc189828d0586 0xcde13c81ca866b 0x219c14781e30261 0x306c098433990d2) (w 0x5fc0c181470292 0x1f8427d829c8683 0x4340984361806a 0x7142874117822e))) (q (q (w 0x69c0868b3a86cf 0x82a1bdc07100ee 0x794274437d83ca 0xe160f289d68707) (w 0xa841c2837b0415 0x1f9a105c3610fce 0x82c1318361116a 0x82e1b087e70a06)) (q (w 0x22f21b0c39304a9 0x1bc547437b83ca 0xe1e15a81e8870b 0xe3615e82e10409) (w 0x27121ccc07505d9 0x25e21cec30d0a66 0xd9452443a3875e 0x8a40de81ca874f)))))))) (q (q (q (q (q (q (q (w 0x282a023c1df008e 0x2f6a0efc98f08e2 0x640d341e183c2 0x1f02007c00f002a) (w 0x67c4e440158922 0x67e01c81d08033 0xea629182790ac1 0x2caa1d5c1c509b9)) (q (w 0x2e2a1d8c4931722 0xed629b8a011232 0x259c2e983b90761 0xec624983df0836) (w 0x3a023c0470409 0x2640ba43bd919a 0x24b431e83bc82eb 0x70459e43bd8836))) (q (q (w 0x14ac0e084d6879b 0x1c403b801a87b7 0xad40df802280e3 0xad614780708047) (w 0xbca1eec1bd05b5 0x83a071c10d01c6 0x4a42ef410d8386 0xf72094c23703c6)) (q (w 0x1ae216bc23705ae 0x2d9a1eec1bb0c66 0x229409e43e58542 0xf761ee851c827b) (w 0x17840ec859b001d 0xfb604d800e83b3 0x5c0068013034d 0x4e0f18c5c801b)))) (q (q (q (w 0x3c24e84610031 0x17644fd82cd0a7e 0x176c12a823e802f 0x163c1ee87908033) (w 0xf1c00c80db042e 0x92c013864d04de 0x1b5443888b50642 0x1b3c414860702d6)) (q (w 0x662bd86d70cde 0x6345dc843d001d 0xaec1708202804f 0xaee105872084df) (w 0xb360f288311625 0xed42a183d1001d 0x178424985cd0ad6 0x9dc05b43b59142))) (q (q (w 0xaf213bc189010a 0x7f21e3c1e50636 0x2ac4318a6b055a 0x178445085370936) (w 0x1f8400887de83fb 0x22d21eec4f909fe 0x44c01343ef84d2 0x107c150825c804f)) (q (w 0xfc622e800e84bb 0xfce3df89fb12ca 0x1d40b381470035 0x2c94238808700de) (w 0x114c065401b84fa 0x32e36a887114f6 0x3c0d380870709 0xd92092c189024a))))) (q (q (q (q (w 0xea0a3c4af0f3e 0x3e4148403b838e 0x84c149880482cf 0x13f400c8a568427) (w 0xfcc2de89cd13ae 0x34201804d0c42 0x197c18487848033 0x6429b81e509d2)) (q (w 0xbcc2a884188033 0x4321c2c00d07be 0xe1409081a701fa 0x6414382370252) (w 0x25d40bb83b08033 0xed2086c5e1077a 0x140c00c810d001a 0x3cc0d54019894e))) (q (q (w 0x9740f282c2821b 0x282a090c2a10236 0x73c52b4177931e 0x73e0f28a228357) (w 0x79414a8be700e1 0x2c941f680b4852b 0xf3c00743858312 0xec613e8b25070a)) (q (w 0x30e21dac3db14a5 0xf3c04d81db094a 0x76e0068189024e 0xef623e83c50b6d) (w 0xb0c115828d0665 0xc4c1a04333857e 0xd06006807f010a 0xfb633786070eb5)))) (q (q (q (w 0x1541d8c1890761 0x22a433683ac882b 0xed220bc61f0c4a 0xed6006851f0992) (w 0x316c09a84150e15 0xa560068294882b 0x120c1e185311645 0x4244cd8842886b)) (q (w 0xc8452682850cd2 0x15ac1ed4109922a 0x1fcc28f85b914a6 0x42221fc00d05ea) (w 0x110e02684350c36 0x344b287bf0945 0x118652388b688bb 0x29d4093822b1811))) (q (q (w 0x79400688030642 0x9f40ed812488c7 0x222c504412583ea 0x10d4298830d14ea) (w 0x210435986070cde 0xf0c24184b50d4e 0x76c23187fc83b7 0x12d432e86b30cde)) (q (w 0x120c1e1869b0ce2 0x1f0c401869d08b2 0x15041d7855a83b7 0x49c4f086f90832) (w 0x10fc28f82731072 0xebe1ef84f30fe6 0x79453888390df1 0x111c1c483af0ffa)))))) (q (q (q (q (q (w 0x152c1bc83ae88b3 0x11841848a270ae6 0x1fcc21f851f03ba 0x10c422e881109e6) (w 0x39c2b58b9c875f 0x7d460481a70432 0xb3c12289ef0fe6 0x79453886f90a4a)) (q (w 0x76c21883af0ffa 0x111c22e881108b2 0x2c2c00681550b46 0x7941948a2681cf) (w 0x8a40ee82c483b7 0x614115884905d6 0x132c221830914ea 0x1d1c09380d90806))) (q (q (w 0xe7c34183810ffa 0xb1600688030f86 0x9f413c819b1871 0x147c2ad42cf801a) (w 0xd944ff83b9058a 0x51a162c437095e 0x110c05883090336 0x12b442d83450736)) (q (w 0x1ff43a380d90f86 0xabc2dc40b1895e 0x5dc0008597043e 0x12450580b10a3e) (w 0x24208835b03c6 0x100c25782cf058a 0xf7c21b8127095a 0x422000c45d1022)))) (q (q (q (w 0x29b45378a750c2e 0x4840bc83e48093 0xf7c0728071148a 0x189c30387688163) (w 0x15cc51341098cde 0x1ff418481e50566 0xafa090c4f3130e 0x15cc5d98a2703f6)) (q (w 0x1fcc169854b0382 0x127c25285250242 0x49c23c89e1081a 0xc340a54121801a) (w 0x4244c386b30de6 0x794604822b0092 0x36409381210002 0x200c2018aa5083e))) (q (q (w 0x1d1c22e88110f86 0x11e40ed4001801a 0x3141ef8b4d156e 0x33c05880ff0822) (w 0x401b83fb13de 0x61ef845d1022 0xf7c07286f50261 0x114422580008093)) (q (w 0x607384470e8e 0xa742dd84110639 0xf7c20e8a73006e 0x111c0738001006a) (w 0x31641f872a8003 0xe9a073c35d1499 0x1864244803d073e 0x2c540b28aa701a6))))) (q (q (q (q (w 0x19f431386ad082a 0x282c19d83710d02 0x6243858bd90792 0xd1c257818302ba) (w 0x129c18d8127086e 0x1f0c40184030cc2 0x1124227881107be 0x114c40880c50e8e)) (q (w 0x3162238001101e 0x204406285370599 0x2a9407783fa818b 0x3fe1ef84030e56) (w 0x20643f980cf02ed 0x1c2c5ec83c909e6 0x11e4252849f024a 0xa4a090c0ff0ffa))) (q (q (w 0x10d4491822b09e6 0x342c583091766 0xe8c01e8364828f 0x34c4ad85150bee) (w 0x110c21a892301b6 0x14b4304414b8b16 0x19f433788410d5a 0xcec1b886810cee)) (q (w 0x52c185830d1416 0xab43858bd90792 0x60c0ae81490312 0xd1c2578147030a) (w 0x3fc09381210832 0x1f0c40184030ffa 0x486006858b07be 0xf4c5ec8a971031)))) (q (q (q (w 0x14a42b083c1072a 0x282a0a3c47913c2 0x3e40df81ff005e 0x9e40a38b0d0262) (w 0x7940fa81271812 0x341ef812101fe 0x3142de85eb0243 0x112422784ad088e)) (q (w 0x440784530e8e 0xccc53a40018442 0xafa062c00d0612 0x345d98229051a) (w 0x14ec12286f8828f 0x14043f98c3d0297 0xa443f9415d8cc2 0x186401e81310a02))) (q (q (w 0x269c09a80cf01a6 0x1f0c201899b147a 0x9a4300418580d6 0x284c19384e104ca) (w 0x7d40c286690d56 0x1f0c401815d1022 0xeb20aec74701fe 0x22a433687ef0f6e)) (q (w 0xf0c30f8625036a 0x1ac62381350e02 0x129424f80cf131e 0x23d41538a7308f2) (w 0x113c224815d001a 0x66e223800108a6 0x6d63a180ef0e49 0x70639180ef0e81))))))) (q (q (q (q (q (q (w 0x7040edc4a50db5 0xa9c53981b509ea 0x66c006803511ea 0x111c229844f02ba) (w 0x52c3f9415d8002 0x1ff43a388390a02 0x66e000815d101e 0x66c0e0c4fb0001)) (q (w 0x6bc3dc87f28337 0x36403587011262 0x203c000819b187a 0x12461e419b82ba) (w 0xf7c5528b09006e 0x1cac00084470806 0x67c26a40018336 0x147c556856b12d2))) (q (q (w 0x57458587fe8337 0x60e08001006a 0x1f7a0aec5e30335 0x1f820cdc42103b6) (w 0xa9c0cd84f50842 0x884006803511ea 0xc820cdc001088e 0x7740a3419f8b5e)) (q (w 0x70663d82c307b6 0x3a037c06f034d 0x62c11e85e10ac6 0x451587e683f7) (w 0x5400740018336 0x562f384690db2 0xf5a0cdc83f1021 0xd4428941ff8792)))) (q (q (q (w 0xbc40d3421f8696 0xa461ef8b0d047b 0xa4e1e188610f4d 0xa76245849105c5) (w 0xa9e238845f001d 0x1c2c5ec83c912fd 0xace51786f8855f 0xc8425889e316c5)) (q (w 0x22a433686b301d2 0xb1630f86250c4e 0x186414280bd0c59 0x4bc09a803f00c2) (w 0xfca162c0d9058a 0x1acc40784b108f2 0x430f86270abe 0x18bc03142cd801a))) (q (q (w 0x2f41f98159101e 0x42018619094e 0xfc030800d0f86 0x2044166812f026a) (w 0x200c0008403058a 0x1cac3a380d90f86 0x11cc22e403f8fce 0x12c400284b6817b)) (q (w 0x189c414866d0d66 0x28ba002c61f0c4a 0x1d400789ef0682 0x19840c483850036) (w 0x1c2c23c83c104fa 0x44c484b1096e 0xb3641c812482b3 0xfb423e8483111d))))) (q (q (q (q (w 0xe442f9830d0616 0x26e42c588d90dce 0x415782cd101e 0xdc2167c7c31006) (w 0x189c4798b150086 0x26241e486b30d56 0x100c166870b17b2 0x10e2398a1d0f86)) (q (w 0x484385845f0249 0x17cc23e83c50792 0x203c2f5858b0722 0x33c06d80d30086) (w 0x1f9c00085bd059e 0xf0413b8b588087 0x15425884b708f2 0xabc45181350d52))) (q (q (w 0x3400087c3000a 0x27ac50c8b028243 0x19bc4148321064e 0x40ac86b30d52) (w 0x204400b880f1006 0x203c09080cf001a 0x1f9c0218811002e 0x5e395803f001a)) (q (w 0x2f41e183bd1021 0x19b4359880f096e 0x4d43128627000a 0x200c000806b1036) (w 0x5c3f3872b0f86 0x2f5c1de4043807e 0x19a435584b1096e 0x11cc40881f5030a)))) (q (q (q (w 0x1f0c4018001017a 0xf0c33783bc817b 0x26e42f983910dce 0x77c00741218b16) (w 0x27e42808a2f0fe6 0x198425383411272 0x1c2c0c481211022 0x144d386530202)) (q (w 0x200c00080bd101e 0x10c067800d0f86 0x5c3f3872b007e 0xfe0068228802f) (w 0xbd2021c00d1241 0x3418940bd801a 0x5660068300824b 0x12820c2c00d06fd))) (q (q (w 0x345d941df801a 0xabe0068bc68453 0x30da167c00d1811 0x3461242e3801a) (w 0xbd600689ae85d7 0x5a2180c00d0a7d 0x342d34169801a 0xc7600689ca8627)) (q (w 0x2592064c00d0191 0x341704329801a 0xcce00689c885c3 0x2e7219dc00d13f1) (w 0x3418a4341801a 0x9be006826e862b 0x11a156c00d0559 0x341c64047801a)))))) (q (q (q (q (q (w 0xcd60068334868b 0x52006c00d03f9 0x5620d8465053a 0x4c200bca2b002d) (w 0xdc02440c98192 0x394038403794ce 0x4c6079830e8093 0x5a0fec83f002d)) (q (w 0x8ec01b429d8846 0x100c0958aa507be 0x52c09880c8806f 0x100c0958aa50dea) (w 0x13d43f940c987be 0x2c241fc80b103b6 0x4ac55283df03d6 0x260048403002e))) (q (q (w 0x1c2c513818d1971 0xdb41e4892b0612 0x12c5888747081e 0x244078479159e) (w 0x100c0958aa5160a 0x142c310811b07be 0x5c0cd87fd002e 0x7f440840098fce)) (q (w 0x5c15082948097 0xedc01b40b18012 0x18840648acf1256 0x5c08d8009083e) (w 0x1f0c00081208013 0x203c3f380b11006 0x2614e804b0012 0xf7c07f8b0513d9)))) (q (q (q (w 0x454095841f1256 0xef2004c009002e 0x1409a4017933a 0x12e51587e0806f) (w 0x2c60c281191609 0x1eec40081210ffd 0x206c00b81348193 0x32200bc3c300d6)) (q (w 0x5c4bf40ff89f6 0x2c2c004401780d6 0x419280fe822b 0x88408a8009006a) (w 0x88401a8c690012 0x13ec02540018012 0x241108009006a 0x60048a690002))) (q (q (w 0x2615b81750305 0x2d52025cbdd15d5 0x17142da40ff86e6 0x45641e860306ee) (w 0xfa208cc1b9025d 0x2d541bb843b0b8a 0x4861a6811f08fe 0xe0a098c1bb1759)) (q (w 0xf2c639414b8992 0x2acc144417586f2 0x18745f888410056 0x209c42388148057) (w 0x61630f861d1152 0x1a9c1f68a7516e5 0x26a421d82490d66 0x3642408185026a))))) (q (q (q (q (w 0x61652f8103020a 0x61440885d901d9 0x1f6439588030f86 0x2ddc5aa40ed8002) (w 0x1aa421d82108337 0x203c0dc855f026a 0x36452f810301da 0x43ec88030f86)) (q (w 0x2e244b440ed8e56 0x984161825b0402 0x69c18b81dd013a 0x13345b4843f179e) (w 0x27663084731942 0x2f42cc83110ec9 0x203c04e8273055a 0x1840dc8164813b))) (q (q (w 0xddc08a87fb0b8a 0x57c149883d089e 0x4a05ec58b0902 0xff41a18093179e) (w 0xb7c37c853d1322 0x4e0fa831b0cc2 0x200c3e181b90829 0x1d1c39580010fb2)) (q (w 0x2f84009409381da 0x4441d8401385be 0x33c0098c608373 0x2f440886610126) (w 0x3b43a3809d023e 0x1f9c21788030f86 0x1f643fe834d0e56 0x8ac4aa40138002)))) (q (q (q (w 0x238c08086a7059e 0x12a422781e5022a 0x57c07b830d0616 0x1cac40187c30902) (w 0x43ec81d7101e 0x27622781148127 0x20c41f0856b14f1 0xc6c51180bd89d2)) (q (w 0x2044076c53703ca 0x1f9c00980010126 0x24e1808a308027 0x1f6440781d71879) (w 0x4a0ddc0130002 0x114c01b41db987a 0x2c1c0c0403781b2 0x1dbc0fa803f0f8a))) (q (q (w 0x14422280ab06aa 0x11e424088110a6e 0x14043f981db0992 0x6ec01b87470fb2) (w 0x43f3801300d6 0x69a055c7c30e56 0xc245b48bcf1376 0x1f640af80f7088e)) (q (w 0xff20f5c1f50002 0x1f1453c80f90686 0x20445c980510636 0x7c405581f503d6) (w 0x76c21785010fe6 0x1ac0dd80370e8e 0x1cac00087e70026 0x51401240138f86))))))))) (q (q (q (q (q (q (q (q (w 0x121418586290bf6 0x2974074881114ea 0x187c31288a90cda 0x23745fd81050206) (w 0x200c3e180d914be 0x2f643ec81d70ffa 0x119423c846d0e16 0x9639580130002)) (q (w 0x1d1c35f856312ad 0x4c2f38465004a 0x19ea012c80f08f2 0x187c30e88a9104e) (w 0x151c04f8bdc80a3 0x7c13e846d10ea 0x1c2c02a819107aa 0x297402888dd026a))) (q (q (w 0x1194395874701b2 0x1ff41a680130bce 0x43ec880f03ae 0x1afc37c401f804a) (w 0x9cc0d0809f97ba 0x119400f82eb02ea 0x7e40780130bce 0x1d1c06c80510269)) (q (w 0x14639580010fb2 0x27c46680c318c1 0x179c232818b02ea 0x9400f806b00a2) (w 0x203c0eb87fd069a 0x4c39580010fb2 0x3740748bb4803f 0x20a424284871372)))) (q (q (q (w 0x1894336861d1082 0x187c45480d90bb6 0xf441d48c60804b 0xccc18d87fd03b2) (w 0x94408800d0bc2 0x11e400988030f86 0x1cac00087d90e8e 0x18bc0ad409f803e)) (q (w 0x121c4ad845500c6 0x2240ec4063890a 0x20442f083330636 0x10ec05b807d00c6) (w 0x1540c883d504fa 0x4bc09a870b0206 0x200c3e1809f11ba 0x1d1c06c84790026))) (q (q (w 0x7c39580010fb2 0x119c33081fa80c7 0x1d341188648813f 0xe7450980ab864e) (w 0x210433689b90b52 0x187c30e86251052 0x90c16440c38b16 0x93c32c84e30b3e)) (q (w 0x28618b80a081d3 0x29d446c874d1245 0x1be405082af0456 0x17ec1bb838901d2) (w 0x34c08081050ff6 0x4d40998165019e 0x168c39588030f86 0x162c23c80130316))))) (q (q (q (q (w 0x1f642438485003e 0x37405540a18002 0x19b44dc85a91426 0x187431288291082) (w 0x162c24380a10c3e 0x43ec88030f86 0x2f3c15740a1803e 0x6b41ea827710ea)) (q (w 0x2044050805517b2 0x62c23c872b013e 0x6e2031c01300c6 0x2ae06781f501d2) (w 0x1d1c06c80250269 0x43ec88030f86 0x1cac031806b003e 0x18c395806b0142))) (q (q (w 0x18c5c08c3c804b 0x9600980251022 0xb3c408822b127d 0x1440f28b810692) (w 0x211440a85650ffa 0x22a44138841108e 0x4d4080861f0c3a 0x1f643a380d90b6a)) (q (w 0x94009872b0002 0x1d6c0db836080a3 0x22a4451823f0cda 0x18e09a861f0c4a) (w 0x29405483a50129 0x19ac420860f150a 0x191c16a826b0cca 0x162c51f830b061a)))) (q (q (q (w 0x2ac00d8bdc812b 0x5c403e80950e16 0x182c23386470456 0x36c06985f10bf6) (w 0xc341858063019e 0x200c3e1883d147e 0x4c028818b0b46 0x1cac00f80250b16)) (q (w 0x6b200dc0010fb2 0x1f608e8bcf0222 0x204404ac49b013d 0x6e02880130036) (w 0x14340d9830b0fad 0x1c6c068883d147e 0x200c3e1874701b2 0x1f6400d80250e56))) (q (q (w 0x14600f858b0002 0x2a1427d83750a69 0x146c4208bad08ae 0xecc33286670362) (w 0x1a8451c84e114ea 0x17c42e285fb0d7a 0xc2c03180db01a6 0x162c41e8a3f061a)) (q (w 0x200c3e1805102aa 0x12b439580010fb2 0x6c012801f0026 0x16d408088ea80a3) (w 0x43ec874701b2 0x6c0f880250e56 0x4c02888110bc2 0x204404a80128037)))))) (q (q (q (q (q (w 0x2aba00dc01b00a2 0x1bcc2d48a850a2a 0x17ec53a83ed0dce 0x1d1c06c80d1147e) (w 0x16c01288030f86 0x9f400983d500c2 0x1cac00d806b17b2 0x7c2c580010fb2)) (q (w 0x1f424782f4803f 0x15400f83b104ee 0x6c5ec83d500d6 0x116a00fc0130e56) (w 0x6445be831b087a 0x1d1c06c85b50202 0x2f6401280010fb2 0x7c408872b0036))) (q (q (w 0x2fac5b540258026 0x17840128197164a 0xf5413e801f1022 0x6c02a8bd900d6) (w 0xb3a009c72b0026 0x133c3c8401b83ca 0x1fec20482170b52 0x14b41bb8b4b04ce)) (q (w 0x19b42278321064e 0x144548829104e 0x7e30f861d0c4a 0x1acc2e2816315ad) (w 0x189c5f88357104e 0x9609988250c3a 0x14632a899d1275 0x1f646f83bb182d)))) (q (q (q (w 0xe1a038c0710271 0xa840f282c1056a 0x25c072810c812b 0x63403c80b50272) (w 0x12d4131870b0782 0x19943538323154e 0x1e6408848116e6 0xa8427981c10fe5)) (q (w 0x1ff403c83090226 0x2a1c4078113012a 0x43ec88110902 0x1c203cc0130542) (w 0xa84089818703ea 0x1d1c009807181de 0x734047407980f2 0x60c0bd84ab0882))) (q (q (w 0x39407987c5012e 0x13ec03c408f831a 0x27642aa8376812b 0x199435381f713c6) (w 0x2a9c43986548143 0xa5c06a8106814b 0x1a542038565069e 0x199c41082511152)) (q (w 0x191430b85b70d7a 0x278c12489d90aaa 0x28442088270902 0x2ae30a86e08153) (w 0x14041ec8afd0fe5 0xda4055834f080a 0x209c1328607003a 0x32ec11d8155011e))))) (q (q (q (q (w 0x98c08983210612 0x2a4359866f064e 0x200c09580a1012a 0x294385818d0f86) (w 0x2a1c407801300f2 0x1f644088481095a 0x7b402940a18002 0x53c4c78a4080a7)) (q (w 0xf8c14780cd07fe 0x8ec0508053034e 0x203c0aa808f1976 0xc9c13187fd150e) (w 0x19bc190830900fa 0x4ac04a80a90d66 0x63408987c31006 0x120403c80a50e16))) (q (q (w 0x12b400988110fb2 0x18ec0d340538002 0x2b2c26488ab131e 0x28c039806d0a3e) (w 0xc84184807d00a6 0x63405486b30cde 0x2543fe80a50e16 0x1f0c543880f0226)) (q (w 0x1204009812b1006 0x12b400087d91022 0x1cc626405380f2 0x1f63a882a680db) (w 0x5c413d8b250565 0x23e00980ef0cb2 0x5a204ac31704e9 0x1f404740a188e6)))) (q (q (q (w 0x524442407d895a 0x1f14114803f012e 0x28403e807f010a 0x3bc0fa806d012a) (w 0x29438586f70226 0x1f6440884810026 0x1d1c03c84ad0002 0xcb4359405380a6)) (q (w 0x111c11d898915fe 0x21f203cc5d90652 0x54401f40298052 0x60c0bf86f90132) (w 0x2bfa042c18d0392 0x111c11d89110612 0x17643df8be10652 0x26c13d8028811f))) (q (q (w 0x8ec0c68315079e 0x1efc03c83290e16 0xcdc19a40298bb2 0x1dc0df81130542) (w 0x44c1508339066a 0xf4c16e899080f3 0xccc04280430106 0x44c0c681830132)) (q (w 0x2662021c0730636 0x54c05b80bb0a9e 0x10c10d827b0102 0x6340bf800b00e6) (w 0x91a005c31b0226 0x224294844503aa 0xfc19d86f90012 0x5340a78869109a))))))) (q (q (q (q (q (q (w 0x25c00581a7051e 0x10f40c1817f0132 0x114c329870b031a 0x554014880f058e) (w 0x14c03c81130636 0x85a004c0010026 0x8742c7824b04d2 0x203c22980e11222)) (q (w 0x1e40048479011e 0x14c2de80131006 0x114c0d2886e8013 0xa623980928017) (w 0x4c00480710e8d 0x183c04880a68087 0x195423c866b0306 0x1a41e4826d014a))) (q (q (w 0x1b4043807c80d3 0x7d4034870b004e 0x4c0c3831b0226 0x14c00487470052) (w 0x2bbc5fb40098086 0x10a42f088bb119a 0x2fdc25e4027831e 0x2cc0198bdd0cb2)) (q (w 0x1b7c23381950852 0x12461f402981de 0x10a4150818f166a 0x4c00487e70067) (w 0x2401387e68087 0x10a400940278026 0x10a029c0090fce 0xc341034069987a)))) (q (q (q (w 0x7443c8822b04aa 0x115415c8ac5035e 0x26e43f98447089a 0x210445488290a02) (w 0xecc33286670a2a 0x1f0c385826d0caa 0x162c02980430026 0x1f640048571101e)) (q (w 0x2902036c8110002 0x8540258073848a 0x664029804307aa 0x1f9c3a3806900da) (w 0x16ca025c0130012 0x8ac0a180dd02ae 0x5f43378841138a 0x1b9c36e83090452))) (q (q (w 0xe7c24c8ac10136 0x12c223845b1372 0x162c03681990226 0x1a426f8571101e) (w 0x4c00087d91022 0x9c3a380090fce 0x3a41e58224804f 0x1b7c0778029097a)) (q (w 0x9c0ca81370852 0x4e00980090fce 0x2f74247807300d1 0xa600487e70086) (w 0x9c01484670025 0x17a004c0090fce 0x184c38f40138366 0xa60c987da804f))))) (q (q (q (q (w 0x12c2021c1871385 0xdbc476404b877e 0x48c0d34053904a 0x1cf422982c480bf) (w 0x2401487d50f5e 0x120c14940698002 0x105c4a280c480db 0x113c22486830886)) (q (w 0xeb2039c58b00da 0x199c23e83c50c0e 0x228c1c885f30dce 0x162c03680731372) (w 0xb5419e866880e7 0x19641d840798792 0x1c0c0c4807500fe 0x10ec01e869f00f2))) (q (q (w 0xddc4ad86730b8a 0x112410f86830c82 0x1b403481f5089e 0x34c06d80cf0b16) (w 0x1f4c014829f00e6 0x1ebc3ea8009006a 0x24bc06240698002 0xf144ad86830876)) (q (w 0xe442f9800508fa 0x1cc069806911b2 0x162c01a87d300da 0x1ebc3ea8029053e) (w 0x1f3a014c0090002 0x4004802912c6 0x1a614f8ac88053 0x2400080290fba)))) (q (q (q (w 0xa600080090c72 0x72c04a8023028d 0x1d4037402384fa 0x1c32011c02300df) (w 0x1ce02a80670762 0x48422788cb16ed 0x1d608c8103020a 0x266c43880e70335)) (q (w 0x1e619086690cda 0x171409686750849 0x84004407d81b6 0x6240fa802280ff) (w 0x208c0ff81010e1a 0xe2a011c7490902 0x2b447680730862 0x1f1c4038603004a))) (q (q (w 0x963a4834d0902 0x17ec08080c501f5 0x120441e80d301b6 0xd340c28023004a) (w 0x15343ff88070f8e 0x178c2ee80350002 0xa7c014807f0bd2 0x7415540238012)) (q (w 0x31415f85fb0ade 0xc2408a81010206 0x3dc254883d089e 0x1fe43f0848102be) (w 0x9614f80350f76 0x209c4208a29122d 0xa5c01f86510456 0xb0c140828d03ba)))))) (q (q (q (q (q (w 0x12044118101057e 0x12041a6805280e7 0x6fc01781ca80a7 0xaac1ff82ad007e) (w 0x15bc2ba828d03ba 0x14c08082bf0586 0x113c1848073019e 0x57c08f80f7088e)) (q (w 0xd342c5829f0902 0x1fc2f48023004a 0x30a017c0290012 0x14e411812f090e) (w 0x1540c480e90761 0x30c58a81330e0a 0x297c39f8479090e 0x1ecc3f18053019e))) (q (q (w 0xec3ef4073869a 0x20a43828a11177a 0x1540338643018a 0xc2c2fb85fb0d26) (w 0x20f42058825061a 0x36c069807301f6 0x162c52f873f00a6 0xee3f187b3069a)) (q (w 0x314491839311b1 0x18421d85fb12b6 0x121424380c3026a 0x2db403140538b16) (w 0x3ec186830b018a 0x296446c405380a6 0x17ec06280fb1246 0x41402980db0b8a)))) (q (q (q (w 0x1f8c01d81010206 0x178c012802f0f66 0xa7c014807f0bd2 0x8e011858b0012) (w 0x2c5200ec01d034d 0x60438787f7003e 0x31ec2b782ab0732 0x47c085829f057e)) (q (w 0x34c06d8603069a 0xc2401a88010232 0x1fac405896100f2 0x177401187cb0bd2) (w 0x7e014800900fe 0x111c0c0834314c1 0x2c5427980050fee 0x33c08583990e1e))) (q (q (w 0x163e5880b0232 0x20040028605003d 0x8c4b087eb006a 0x1fc2ee85e9053e) (w 0x2b2002c0290012 0x202c3e58005013a 0x1fac4b0834d023e 0xd401188010bd2)) (q (w 0xa4004807f0bba 0x145c28d8130800b 0x17ec48786a90c6a 0x36c22783c516ee) (w 0x1c3a00fc0750242 0xfa40ff805505da 0x113c085880b0f96 0x113c03e834d05ce))))) (q (q (q (q (w 0x40c082801f05ce 0x202c1a6811f000a 0x25843e587eb1002 0x17742f4829f0046) (w 0xa4004803500fe 0x3c4c782a2800b 0x36402c8016803f 0x8640ae8c6a802f)) (q (w 0x1d0c2f1847305d6 0x143dd87f9002e 0x5e00480350052 0xddc2fd8c0109c1) (w 0x4c08a87fb0206 0x1ffc064844f0892 0x14240883d002e 0xd43fc87bb0b7a))) (q (q (w 0x1f82009c0290012 0x2401a801312c6 0xfa009c00509f6 0xa9c5304017851a) (w 0xdc3808743019e 0x1efc16987ff035e 0x2ec007801f131e 0x17743dd831b00f6)) (q (w 0xd43f680131002 0x1404002806b0012 0x7e00284fb000a 0xd4400842d0fc1) (w 0x13ec00f80130012 0x11ec2544005800a 0xd41b187248027 0xa9200fc009000a)))) (q (q (q (w 0x8e00485e3000a 0xa1406f81230039 0xe8430880c50536 0x224c32d86830466) (w 0x37440f84490426 0x26e42d482710f4e 0x181c41486a70de2 0x1a4c41386970cde)) (q (w 0x2414f80bf0d32 0x400280270902 0x2fd4062401d8b16 0x40407d815f00da) (w 0x12041a682270816 0x13cc00e40258b16 0x2c38881f5004a 0xa7c393872f0902))) (q (q (w 0x2fc03f802306c6 0x9c00f834d0012 0x316200ec001000a 0x1400e8009006a) (w 0x8e0048591003f 0x2a1c3a181b50085 0x120401a80230ffe 0x10ac0008005004e)) (q (w 0x7427d8009003e 0x2401a801d18d2 0x7600480690003 0x1401a86910e49) (w 0x13ec00480010bba 0x258c15d4001803a 0x60008009000a 0x1e643ff40058a06)))))))) (q (q (q (q (q (w 0x760ee82bc8013 0x200fcc5b0e11 0x13f400040038006 0x200400c87d28047) (w 0x3c0468c5c804b 0x49c41c82fd0682 0x15410440278432 0xa662d81350e1e)) (q (w 0x34c58a803d0c31 0x7c38481a701b6 0x11cc0b382cd03ea 0x1b5c31380030e86) (w 0x1eec0008c810af6 0x7e00089cd0fa6 0x6bc17882090e0d 0x186405c825f034e))) (q (q (w 0x104c20c875906be 0xdbc08084b508f2 0x67402a805b00c2 0x21c430384fd026a) (w 0x189c62d83df0daa 0xbe000857b0dae 0x1cfc2648a3b0769 0x5c17240378fbe)) (q (w 0x13241e681771476 0x9a00bc1e514e2 0x49c007801b0a4a 0x33c00b8aa31072) (w 0x4242f28037005e 0x13f40f2820d14e2 0x7c000857b0dae 0xfc11c88f8801f)))) (q (q (q (w 0x52c51d82e30a72 0x147c1e68acb067e 0x3c3ed87d10992 0x3e00f800109fa) (w 0x2aa42b085990559 0x23dc00a8a9910b6 0x22c2f3887f08ca 0x125450b8290802b)) (q (w 0x543ed88330836 0x13400f800f0002 0x268c027801a801f 0xf340a5837b0a72) (w 0x20cc00084030012 0x140c000800f00ca 0x14645ba400f8002 0x402682d8802f))) (q (q (w 0xc841848a26803f 0x1ebc2b481e50502 0x7c19783310f76 0x1b5c33786cf0b16) (w 0x95200fc0010af6 0x6c115802f89fa 0x16a42688393024e 0x1f3c126830d0616)) (q (w 0x162c00f87b30fc2 0x15ec3678829001e 0xba00fc0050002 0x19bc06e86070f02) (w 0xe4c36688410dae 0x1b3c414858b0b52 0xde00084d10af6 0xf3417882230035))))) (q (q (q (q (w 0xdd4219893e8077 0x284432486a108ae 0xc185803b0fa2 0x28ac3d787d3049a) (w 0x16a426880dd0726 0x19bc007858b009a 0x210436788290dae 0x12b4000857b0d9a)) (q (w 0x7e0008503003e 0xf628389730fc5 0x1b5c30385db006d 0x2ef2021c0010af6) (w 0x284416787df05e2 0x1f8453a81e50456 0x209c1268041167e 0x13441c98b870d9a))) (q (q (w 0x1b3c414858b0b52 0x1eca020c0010af6 0x10c020804f9452 0x42bd86cd104e) (w 0x2cfc0b58a748083 0x19bc126830b006e 0x1b3441386d70c0e 0x16a42688393170e)) (q (w 0x15ec36788290b16 0x2c7425e40378002 0xdac0f284790212 0xdc3dd85c10656) (w 0x1b5c2bc8041095a 0x1b5433f86cd104e 0x426884470af6 0x3c000801f0a06)))) (w 0x3f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(1,477417847941996569),(2,434217),(3,314474553374939047715848863761),(4,1035945570361876582),(5,4612122919274128392221),(6,140203236532264),(7,68176566460441),(8,15504023604),(9,68725987041367),(10,1139534408903737384),(11,1711437685778587693),(12,17114521721),(13,127005136961576),(14,855785096216961064),(15,69825833902105),(16,17181909032),(17,827445),(18,1035897191648772182),(19,626468994434787470557507199124),(20,693323197312492904560722124820),(21,46691709527480674806709028161969471510),(23,4464602999982429421612),(25,123705326215208),(26,2040039),(29,127008961642536),(30,14094321348458006274135),(31,12483674284),(35,56221839806623085169639464),(36,689132665798303784),(37,7139715221655244075063428449320988),(38,876630),(39,1540354226386559043),(40,22541666271249),(43,435607954788804544791999896000321412022276),(44,2576128492271973256361501207535641),(46,4259921471596003737765284261618336664658493484),(47,10134634628),(50,16979533911),(52,17114800168),(55,80274080735272),(56,86321930870824),(59,84121834528808),(79,140202833854621),(87,10537312308),(88,65289927305011402011459716),(94,77077802691060870657065126),(95,548888),(96,9335115477818055286836),(99,66522131382280),(101,1697925785505513501),(104,423386195674996755),(107,8052730667180552387098780100698137),(110,1720550988039823407),(112,563017030140936221),(113,101165338615860),(117,10000425012),(118,140203236442152),(120,6936804518167793008680),(122,10268876852),(126,10000310324),(127,46525130028079125448353584974481506322),(133,17047003262),(135,972895730300821651),(139,84122774044792),(146,17114325164),(148,118206560108584),(158,8449572640197643239464),(163,101166748106902),(172,139100905914420),(175,572025878663102551),(176,138546787024920),(178,1261037034399662085),(182,1139537714687459534),(183,860271100101074968),(185,125906698272808),(207,75320707457044),(209,139103322169492),(211,9798992004),(212,7748194942241065057763209997778960),(213,8338896678808546385944),(222,95118829191208),(225,90718635196456),(226,125905154768936),(227,125905155432488),(231,140203236311080),(233,1026915284114505769),(238,11745419304),(239,828760199649271860),(240,127008761045032),(241,11208286248),(242,15503515688),(243,127003861770292),(244,828753601908244520),(247,124830114099704672834740264),(249,136354744500320),(250,1286291),(252,126453501206544),(257,6789194543930004275240),(258,828759099600830504),(260,1040421683607961640),(261,15033639008),(263,828760198978109492),(270,53332622934064),(272,16711868456),(273,10134519894),(276,1564844),(278,104465953898548),(279,846774597487591476),(282,846777896022474804),(283,12415565864),(286,1040457417802956840),(288,138555109113897),(292,980554901272097694702830632989),(294,13909417057456000352318),(298,4021840609816753848364),(299,77078356169952520334934057),(302,1035946124547137576),(306,175930383654953),(311,57733181584610906826932264),(312,114860939934234693262360653),(313,11879702568),(316,11879686184),(319,138548733771828),(321,10268893316),(323,1466420),(324,33551455035463848864268334),(325,12013690932),(332,136904500314208),(335,16711622696),(336,12416393256),(340,136901613223976),(344,139100906020916),(357,16711622708),(360,139100905775156),(363,139099831173160),(365,103366442385460),(368,12819341489),(369,139105067131052),(372,84121565429800),(375,125350097354793),(377,101165137297460),(379,17181909044),(380,1031442522436575284),(381,828760199582089268),(383,76169374120717993496444980),(385,101166815035444),(386,9298010288047657279635),(387,136901949571124),(393,1153060607593136180),(398,118210721669252),(399,7969682571959239868456),(418,6973698020061322969128),(425,1022418281489924148),(432,4021840619162602684460),(433,2039961),(435,1031425479670136872),(443,15053020595190753755202),(446,1040432680804614184),(455,1139529467074682932),(459,16711876660),(469,1062975419294580776),(470,6491133676272589314955955927425044),(483,1148544910921973800),(493,1139536614974136360),(494,1008872843427348521),(501,139104932782233),(503,8120541225),(504,139103053660364),(528,16711950551),(540,846777896961876020),(611,1026922426577354792),(613,15436906723),(616,69827377963100),(644,84672462872628),(648,1139541562978214096),(662,21475205137),(669,127008962699471),(674,120960708714548),(676,136900204798004),(678,138555176222816),(682,193520556761167),(684,91269733990452),(702,9334737104521325355032),(712,16980582553),(718,9408969982263881269300),(720,633901773380099974109601497140),(735,103366442246196),(739,81922609283096),(740,16779067539),(743,1031425481684066356),(759,1134989028707237940),(768,551315923019910383822771350907974771392556),(771,3547445),(774,136904500232278),(784,14899929241),(787,3547417),(795,126458199195689),(801,1783483730447679532),(805,1139547060468113449),(807,125907236134964),(817,126458199482454),(823,3547457),(833,14942340130748496445506),(849,138553901154345),(890,8523368657784918974599),(906,140204712960188),(910,1116976830361927800),(937,104465953792135),(974,1139536064412590180),(986,14648255077280829849604),(988,139103724937380),(990,139653278580857),(994,1116972980930379896),(1021,15089828501747556081668),(1043,3383639),(1044,3416445),(1053,138003475005588),(1054,51682885181447),(1056,3383679),(1064,77379960255388947599196335),(1067,16711868600),(1069,125358352932996),(1080,3514721),(1100,16711950520),(1101,762601289780520574314646487046),(1106,101715093651496),(1107,983009019209995691254937231378),(1115,1720444883154198590),(1148,137454121795771),(1197,14610298737421724516418),(1204,139103590695076),(1209,14093884498193632993367),(1218,16980582584),(1223,125908712800453),(1229,3449113),(1232,15301812327),(1235,153934379556886),(1236,122414069709916001290829830),(1241,8121065517),(1248,3579091732647842619414),(1251,8120680496),(1254,138553901154425),(1260,1585336894333083677),(1265,193520556679197),(1286,138553902006396),(1287,14094897809210108289103),(1288,1711436586065633325),(1289,21475876923),(1299,118210252128422),(1311,69827176415294),(1312,136354743648297),(1329,193520556818509),(1330,193520556818511),(1334,122408425186410819356295234),(1336,127008023109798),(1338,1819524075560099884),(1345,84122774044758),(1354,2621631),(1356,130307430326404),(1365,21475205161),(1369,14093884498192760496175),(1375,136903760986136),(1380,17114800312),(1390,563003285842878486),(1395,3375225),(1408,1139548160517439645),(1413,16980582615),(1418,153933305790481),(1466,208915733127276),(1467,193522435891277),(1475,25502392427),(1487,104465954029703),(1502,123155436830816),(1506,139653278580839),(1511,136349576364152),(1512,101167016566950),(1514,139104932864184),(1521,1139548160047980764),(1536,1445725305884565583),(1543,6493961058811382956168),(1562,15436906537),(1566,136354877866025),(1579,126459139260440),(1581,153933305774097),(1584,136354743648359),(1592,126454307004444),(1600,15436906617),(1606,125354527105048),(1612,1819630179841818668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730338 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2f201bc0190f79 0x1f7429b81cf0636 0x940f2803b006e 0x400f85030002) (w 0xde05e81ce804b 0x34c3fd80ff0f69 0xee1bb895b01b6 0x4c2aa8b77075a)) (q (w 0x189c33787bb0fc2 0x1b3441386d70c0e 0x20a45c386d510e2 0x106000857b0d9e) (w 0x15545bb803b0051 0x1f2c3f580130216 0x1b3441386d70c4e 0x20a45c386d510e2))) (q (q (w 0x104000857b0d9e 0x7c007804101da 0x1d0a009c0250806 0x1eec001849b013e) (w 0x1bc10440299002 0x15c011889a8077 0x14b40b280d3020a 0x1c3c0338c5b162a)) (q (w 0xc3a581f50076 0x189c33787cb0216 0x4c01486d70c0e 0x15ec3678829170e) (w 0x400f8025001e 0x7c0098029001a 0x15ec3678829170e 0x42818001001e)))) (q (q (q (w 0x1a0a001c00109ee 0x278c4ec8a6d14ca 0xa5c1408a26801b 0x1b5c303800102de) (w 0x69c1f388f8801f 0xf6c0e382e3007e 0x6ac007872d0f72 0x13240f0857b03ca)) (q (w 0x1c9438f8001191a 0x3464c400f8006 0x6c29380270e22 0x1c840f2812714e2) (w 0x1c9439380bf0346 0xc38f80190e5e 0x19bc000800f019e 0x3636a88710dae))) (q (q (w 0x3e11581270035 0x36000800d0af5 0xc3418583610b51 0x1cb42c584d1049a) (w 0x20a427e80bf001a 0x64397857b0d9e 0x3c00180010e3e 0x3600187250e3e)) (q (w 0x1c8c091811d0479 0xbc11580170036 0x2dd406e830b0726 0x1c9405f824d09a2) (w 0x19bc001857d0e5a 0x210436788290dae 0x4006857b0d9a 0x7940b78036801f))))) (q (q (q (q (w 0x1cb4007872f0a6e 0x1c9400684030afa 0x427b80030002 0x3629d816c8007) (w 0xa007c46f07e1 0xcc001c0010a06 0x4fa009c0030416 0x5e001813b0092)) (q (w 0x19bc0898a950585 0xa84000857b0dae 0x200dc1e50006 0x1c43a1401f89ee) (w 0x2fc009857b0196 0x400d80030256 0x6c03289cd003e 0x400d86630002))) (q (q (w 0x4e27b80088003 0x5c12e81790c41 0x46c150801b083e 0x600280010006) (w 0x714452835312d1 0xc7c05840038002 0xbe41ef841f01ea 0x3c28180058002)) (q (w 0x5e000827f0a8a 0x1bd41ac810f034d 0x1ff427d80048037 0x151400782f90036) (w 0x41f5841f07be 0x16000827f002e 0x9fc03285030279 0x2c02002c001000a)))) (q (q (q (w 0xa007c00105a2 0x30f2001c00101ea 0xc2c880010022 0xe000827f000a) (w 0x1600080111399 0x42dc83f7045d 0x8dc18e8302802f 0xd0c00b81590002)) (q (w 0x25a41d5856b0ae6 0x5e00081c50a3e 0xd9c2e780eb034d 0x414382370252) (w 0x5e00b80048037 0x5c0e287b90025 0x8ba002c001000a 0x2bc168838f0aea))) (q (q (w 0x30400640138002 0x12006c0010a3e 0x20ec00740058a06 0xaa42c2400f88e6) (w 0xd435140178002 0x203c20e8017003f 0x3461e4017800a 0x2c2c00d8005002e)) (q (w 0x11c3e2400d802e 0x56415880eb04e6 0x8dc0b983670b9e 0x203c00081c5050e) (w 0x2bc0074017800a 0x164c51f400f8002 0x26a43218a750037 0x19bc3138aab04ca)))))) (q (q (q (q (q (w 0x35c06882490d66 0x1f0c4018481107a 0x1c5412b81588047 0x3c3a380231022) (w 0x12b421780010a3e 0x343ec80030e56 0xe00b8005101e 0x263c1e585410a21)) (q (w 0xc4c2b685970b42 0x119428f85e717c6 0x1440780030fce 0x78c2f740038002) (w 0xa1c0b98367068a 0xc00082a9038a 0x361fa864e800b 0x40418182f3028e))) (q (q (w 0x1400f8002802f 0x42f182f6800b 0xe0028003003f 0x414580eb041d) (w 0x112427b8288800b 0x9c425885551566 0x1b3c414848112e6 0x1b5443886cd1082)) (q (w 0x26cc12a40238b16 0xb843a9402588aa 0x78c11b820503d2 0x173c0d380278002) (w 0x71411b8173000a 0x140c014c001050e 0x173c01387c4805f 0x71411b8173000a)))) (q (q (q (w 0x13ec000802f050e 0x401780110ffa 0x7d402f82f2800b 0x12040058711015e) (w 0x2afc392872f069a 0x173c1b180350006 0xe5c1658ac9050e 0xa2008c001000a)) (q (w 0xf14015402789f6 0x120456e89a71382 0x9c3dd8801002e 0xd400180110c6e) (w 0xe5c16588571592 0xe00080050052 0xc1c179800d0451 0x173c44c8397177a))) (q (q (w 0xc00282cb050e 0x410740038002 0x36000822c800b 0x2ba008c0010469) (w 0x407540178002 0xa600080fc804f 0xb6a015c001050d 0x4179402f8002)) (q (w 0xde00082fa8067 0x56201dc00105fd 0x42ce403f8002 0x10e00082ee8083) (w 0x131a023c00103bd 0x421c40498002 0x15e000850880a7 0x156202dc0010a91))))) (q (q (q (q (w 0x42df405f8002 0x18e00085c680c3 0xb2a033c00102c1 0x407a406b8002) (w 0x1be00081e680db 0x8da038c0010385 0x40de40738002 0x1e600080f080eb)) (q (w 0xb5a03dc00101c5 0x4094407d8002 0x20600082e880ff 0x82000c00107b9) (w 0x153440740218bd2 0xc343008a748107 0x283c00381a9138e 0x162c5bb8a131422))) (q (q (w 0x1b3c41486d70cde 0x1b5443886cd1082 0x14c0d340078af6 0xa40d3405380c2) (w 0x1fc0198027804e 0xc093804300e6 0xa4038800480ff 0x78c01f8052800b)) (q (w 0x1f411482c303ba 0x1f6a029c0730056 0x141118053000e 0x1f643e8804300e6) (w 0x134015807f0f5e 0x1e00181f30006 0x69c01480710021 0xe40e9401180c2)))) (q (q (q (w 0xe611080068053 0x1e00380030c19 0x1a026c1dd17a1 0xd450640078072) (w 0x38463840398006 0x1c001804280c3 0x10e0328066800f 0x1cac040811700a5)) (q (w 0x10e00380670086 0x1bc040807b034d 0x13f400182a10fda 0x1cc0b782bc80df) (w 0x1bc39281e50056 0xc630406f89ee 0x1c403b81e880f7 0x1ff40f282c10e3a))) (q (q (w 0x1cac150802b00f6 0x2732021c04300de 0x2e7a037c4df00ca 0x2b9a03dc07303c6) (w 0x1cc037800903de 0x42004c4810806 0x1cc0ee81e3007e 0x145e78052807f)) (q (w 0x203c03980538056 0x8a004c0070012 0x15ec3668827009e 0x2142011c009000e) (w 0x10bc2008a9910b6 0x11c139815f088e 0x1c2018005002e 0x1d1c00180730056))))))) (q (q (q (q (q (w 0x162c2f5802301c2 0x10c09580090b46 0x2600384810b7a 0x2414f89850071) (w 0xac02680468047 0x2a026c29f0087 0xc3f68741069a 0xd4240804d00c2)) (q (w 0x8c00480070b16 0x100429380288013 0xc239800f0026 0xc32580068017) (w 0x256a007c00900ce 0x4e531804b114e 0x120413480590439 0xc3418586428047))) (q (q (w 0x21c445b80128053 0x19b460088411336 0x190c13286650cd2 0x8c24080d10036) (w 0x120406b80230052 0x2a009c8030f86 0x4c3a38017085e 0x4ac201824100ca)) (q (w 0x2e004800f000e 0x210455983ef00b9 0x1b5443882710d9a 0x15ec36788290b16) (w 0x2104027803d0902 0x1c2bd86cd104e 0x2c00480031482 0x2c00f80388017)))) (q (q (q (w 0xd41b18c56801f 0x1d0a009c0030016 0x162c24080e109f6 0x96460781f88037) (w 0x14418482bd04a6 0x40451f8031005a 0x11c01b803303a6 0x1ac00d801700b6)) (q (w 0x1c24080130056 0x162c00580350012 0x1fd2003c003001e 0x2600187f30f3a) (w 0x2ef419083090019 0x19bc0158073000a 0x4003857b0dae 0x1c14c4001800e))) (q (q (w 0x1c00087e70006 0x1e00189a08003 0x1f4400384210fe5 0x52003c0030002) (w 0xd43f980010a06 0x1fd400180070fda 0x13ec14f40078006 0x2401a8bd50fda)) (q (w 0x43fa80070806 0x26843f940078006 0x50403b82828013 0xa840c7800b8276) (w 0x3603680010852 0x20a4268802516e9 0x1b5c3378a130d9e 0x19bc06e80070af6))))) (q (q (q (q (w 0x15ec36688410dae 0x1240214007800e 0x1c3a085030006 0xa7c2c340078006) (w 0x42f4842709f6 0x1fcc00180350fda 0x3232003c003000e 0x1404003400f8006)) (q (w 0x154131837c800f 0xb0408080c7138e 0x1cc0f282bd0612 0xa8464640138056) (w 0x1b400540158006 0x3c000818f0852 0x34395400b802a 0x4c640400b8016))) (q (q (w 0x20a006c00b0006 0x3e00084ad00a6 0x69c01b830500ad 0x460028011004e) (w 0x9e4067819f0405 0xc24114803b00ea 0x2f3c00881e300f6 0x168c01580050086)) (q (w 0x2c0068073001e 0x1c0008021000e 0x1e038826e8003 0x1cba004c0030011) (w 0x2e000871f0032 0x17a004c4f30011 0xac01f80051506 0x194033800b00e6)))) (q (q (q (w 0x1042e4400b80ce 0x11c031800d834e 0x1cbc15e81dd03c6 0xac039800502de) (w 0xa0c019400f8002 0xac002800f00da 0xc6400e400f80e6 0x32008c0730056)) (q (w 0x9bc017400d804e 0xaf4022812500ea 0x11c00681e30582 0x44039802b000a) (w 0xc265800e800b 0x1dc0038078801b 0xb0415e816f0506 0xac005800d03ca))) (q (q (w 0x14400400780e6 0x4c00180010996 0x1ff2002c009000e 0x1cc0028811078e) (w 0x1600080090056 0x200400180011789 0x1a40008005006a 0x162818001800a)) (w 0xd40018c350001 0xc5208000800f 0x5000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  intro h16 h28 h30 h32 h36 h44 h52 h58 h59 h64 h79 h91 h100 h106 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4153,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1029,(R (R u106 Z2169 106) u122 122),Z3331⟩,⟨Z285,Z1235,Z2388,Z3660⟩,⟨Z512,(R Z1548 u96 96),(R u52 (R u36 Z2663 36) 52),Z3905⟩,⟨(R u79 Z774 79),(R u101 Z1895 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4017⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1066 85),Z2255,Z3434⟩,⟨(R u79 Z346 79),Z1319,(R u79 Z2424 79),Z3749⟩,⟨(R u91 Z554 91),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R u120 Z2791 120),Z3931⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),Z3155,Z4042⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1109 85),(R u101 Z2317 101),Z3519⟩,⟨(R u65 Z434 65),(R (R u91 Z1391 91) u123 123),Z2485,Z3823⟩,⟨Z617,(R u106 Z1756 106),(R u120 Z2842 120),Z3953⟩,⟨Z922,Z2011,(R (R Z3233 u59 59) u64 64),Z4093⟩⟩,⟨⟨(R u36 Z156 36),Z1180,Z2365,Z3612⟩,⟨(R Z484 u42 42),(R u85 Z1475 85),(R Z2620 u59 59),Z3875⟩,⟨Z706,(R Z1812 u100 100),(R u120 (R Z2911 u116 116) 120),Z3999⟩,⟨Z969,(R u121 (R u106 Z2096 106) 121),(R u120 Z3298 120),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4159,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1039 u116 116),(R (R Z2194 u44 44) u59 59),Z3341⟩,⟨Z289,(R u121 Z1268 121),(R Z2408 u15 15),Z3666⟩,⟨(R (R Z538 u15 15) u27 27),Z1553,(R u37 (R u21 Z2719 21) 37),Z3911⟩,⟨(R u79 Z805 79),Z1905,Z3105,Z4025⟩⟩,⟨⟨(R u65 Z62 65),(R u85 (R Z1075 u69 69) 85),(R u106 Z2262 106),Z3447⟩,⟨(R Z379 u16 16),(R Z1336 u122 122),(R u79 Z2428 79),Z3759⟩,⟨(R u91 Z558 91),Z1659,(R u120 Z2795 120),Z3935⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4047⟩⟩,⟨⟨(R u65 Z118 65),Z1129,Z2332,Z3525⟩,⟨(R u65 Z446 65),(R u91 Z1423 91),(R u121 Z2516 121),Z3835⟩,⟨(R u79 Z647 79),(R u36 Z1770 36),(R u120 Z2887 120),Z3959⟩,⟨Z926,(R u36 Z2029 36),Z3241,Z4100⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1193 32),Z2369,Z3616⟩,⟨(R u106 Z492 106),(R u85 Z1488 85),(R (R Z2642 u116 116) u123 123),Z3880⟩,⟨Z720,(R u36 Z1825 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4003⟩,⟨(R u91 Z979 91),(R u121 Z2109 121),(R u120 Z3307 120),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1045 21),(R Z2217 u123 123),Z3417⟩,⟨Z300,(R u121 Z1280 121),Z2413,Z3716⟩,⟨(R u79 Z543 79),(R u91 (R u79 Z1591 79) 91),(R u101 (R u85 Z2745 85) 101),Z3918⟩,⟨(R u79 Z812 79),(R u37 Z1910 37),(R u57 Z3117 57),Z4029⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1080 21),Z2276,Z3489⟩,⟨Z402,(R Z1340 u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3763⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2823,Z3941⟩,⟨Z894,(R u101 Z1986 101),Z3199,Z4084⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1144 21),Z2344,Z3563⟩,⟨Z460,(R u91 Z1430 91),Z2577,Z3860⟩,⟨(R u79 Z660 79),(R u36 Z1775 36),(R u120 Z2894 120),Z3983⟩,⟨Z930,(R u120 Z2051 120),(R Z3260 u123 123),Z4125⟩⟩,⟨⟨Z175,Z1214,(R u106 Z2373 106),Z3620⟩,⟨Z499,Z1532,(R u52 Z2649 52),Z3885⟩,⟨(R u79 Z751 79),(R (R u36 Z1840 36) u44 44),(R u121 Z2942 121),Z4007⟩,⟨Z989,(R u106 Z2152 106),Z3319,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1060 85),(R Z2222 u123 123),Z3427⟩,⟨(R u79 Z334 79),(R (R Z1312 u28 28) u58 58),(R u79 Z2417 79),Z3724⟩,⟨Z547,(R u91 Z1597 91),Z2771,Z3923⟩,⟨Z821,(R u101 Z1937 101),(R u121 Z3138 121),Z4036⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1105 85),(R u101 Z2307 101),Z3506⟩,⟨Z406,(R u91 Z1378 91),Z2467,Z3813⟩,⟨Z612,(R u101 (R u65 Z1704 65) 101),(R u120 Z2838 120),Z3947⟩,⟨Z903,(R u101 Z1996 101),(R Z3209 u122 122),Z4088⟩⟩,⟨⟨Z149,(R u85 Z1167 85),(R Z2354 u42 42),Z3570⟩,⟨Z471,Z1440,(R (R Z2591 u116 116) u122 122),Z3866⟩,⟨(R (R Z694 u16 16) u30 30),Z1808,(R u120 (R Z2907 u116 116) 120),Z3991⟩,⟨Z936,Z2064,(R u120 Z3292 120),Z4130⟩⟩,⟨⟨Z184,(R u120 Z1221 120),Z2382,Z3653⟩,⟨(R u106 Z503 106),Z1544,(R u52 Z2656 52),Z3899⟩,⟨(R u79 Z760 79),(R u101 Z1889 101),Z3052,Z4013⟩,⟨Z1016,(R (R u106 Z2164 106) u122 122),Z3323,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4156,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1036,Z2170,Z3333⟩,⟨Z286,(R u57 Z1242 57),Z2390,Z3661⟩,⟨Z516,(R Z1549 u96 96),(R u52 (R u36 Z2667 36) 52),Z3908⟩,⟨(R u79 Z775 79),(R u101 Z1896 101),(R (R Z3101 u122 122) u123 123),Z4020⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1068 85),Z2256,Z3436⟩,⟨Z372,Z1325,Z2425,Z3752⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R u120 Z2792 120),Z3932⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1960 37),Z3158,Z4043⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1110 85),(R u101 Z2322 101),Z3521⟩,⟨(R u65 Z437 65),(R (R u91 Z1392 91) u123 123),Z2486,Z3825⟩,⟨Z618,(R u106 Z1758 106),Z2849,Z3954⟩,⟨Z923,(R u36 Z2016 36),(R (R Z3234 u59 59) u64 64),Z4097⟩⟩,⟨⟨(R u36 Z157 36),Z1182,(R u106 Z2366 106),Z3613⟩,⟨Z488,(R u85 Z1481 85),Z2636,Z3876⟩,⟨Z707,(R Z1813 u100 100),(R u57 Z2924 57),Z4000⟩,⟨(R u91 Z970 91),(R u121 (R u106 Z2100 106) 121),(R u120 Z3301 120),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1040 u116 116),(R (R Z2195 u44 44) u59 59),Z3384⟩,⟨Z291,(R u121 Z1271 121),Z2409,Z3668⟩,⟨(R u79 Z539 79),(R u32 Z1557 32),(R u37 (R u21 Z2720 21) 37),Z3915⟩,⟨(R u79 Z807 79),(R u37 Z1907 37),(R u57 Z3106 57),Z4026⟩⟩,⟨⟨(R u65 Z63 65),Z1076,(R u106 Z2265 106),Z3452⟩,⟨Z393,(R Z1337 u122 122),Z2429,Z3760⟩,⟨Z565,(R u37 (R u1 Z1666 1) 37),Z2797,Z3937⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1972 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1131 21),Z2333,Z3545⟩,⟨(R u65 Z447 65),(R u91 Z1424 91),Z2537,Z3854⟩,⟨(R u79 Z648 79),(R u36 Z1771 36),(R u120 Z2888 120),Z3960⟩,⟨Z927,(R u120 Z2045 120),Z3246,Z4101⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1196 32),Z2370,Z3617⟩,⟨(R u106 Z495 106),(R u85 Z1490 85),(R (R Z2644 u116 116) u123 123),Z3881⟩,⟨Z721,(R u52 (R u36 Z1828 36) 52),(R u121 Z2939 121),Z4004⟩,⟨(R u91 Z980 91),(R u106 Z2144 106),(R Z3313 u96 96),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1046 21),(R Z2219 u123 123),Z3420⟩,⟨(R (R Z321 u5 5) u15 15),Z1288,Z2414,Z3718⟩,⟨(R u91 (R u79 Z544 79) 91),(R u91 Z1592 91),(R u101 (R u85 Z2746 85) 101),Z3920⟩,⟨Z814,(R u37 Z1913 37),(R u57 Z3118 57),Z4031⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1083 21),(R u37 Z2278 37),Z3491⟩,⟨Z403,(R u91 Z1369 91),(R (R Z2459 u16 16) u64 64),Z3764⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2824,Z3942⟩,⟨Z897,(R u101 Z1987 101),(R Z3205 u122 122),Z4085⟩⟩,⟨⟨Z139,(R u85 Z1156 85),Z2345,Z3564⟩,⟨Z462,Z1434,Z2586,Z3861⟩,⟨(R Z669 u69 69),Z1782,(R u120 Z2900 120),Z3984⟩,⟨Z932,(R u120 Z2053 120),(R Z3262 u123 123),Z4126⟩⟩,⟨⟨Z178,(R u120 Z1215 120),(R u106 Z2374 106),Z3632⟩,⟨(R u106 Z500 106),Z1533,(R u52 (R u36 Z2650 36) 52),Z3886⟩,⟨(R u79 Z753 79),(R u37 Z1878 37),(R u121 Z2943 121),Z4008⟩,⟨Z1001,(R u106 Z2154 106),Z3320,Z4145⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1062 85),(R u106 Z2250 106),Z3430⟩,⟨(R u79 Z335 79),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u79 Z2418 79),Z3742⟩,⟨(R u91 Z548 91),(R u91 (R u79 Z1598 79) 91),Z2773,Z3926⟩,⟨(R Z829 u96 96),(R u101 Z1938 101),(R u121 Z3143 121),Z4037⟩⟩,⟨⟨Z87,(R u85 Z1106 85),(R u101 Z2310 101),Z3510⟩,⟨(R u1 Z408 1),(R u91 Z1384 91),Z2482,Z3816⟩,⟨Z614,Z1712,(R u120 Z2839 120),Z3948⟩,⟨Z906,(R u101 Z1997 101),(R Z3210 u122 122),Z4089⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1168 85),(R u106 Z2356 106),Z3596⟩,⟨Z473,(R Z1446 u96 96),(R Z2592 u122 122),Z3868⟩,⟨(R (R Z697 u16 16) u30 30),Z1809,(R u120 (R Z2908 u116 116) 120),Z3992⟩,⟨(R Z962 u27 27),(R u57 Z2076 57),Z3293,Z4131⟩⟩,⟨⟨(R Z191 u100 100),(R u120 Z1224 120),Z2383,Z3654⟩,⟨(R u106 Z504 106),Z1545,(R u52 (R u36 Z2657 36) 52),Z3900⟩,⟨(R u79 Z771 79),(R u101 Z1890 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4014⟩,⟨Z1017,(R (R u106 Z2166 106) u122 122),Z3325,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4157,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1037 u116 116),(R (R Z2191 u44 44) u59 59),Z3337⟩,⟨Z287,(R u57 Z1245 57),Z2394,Z3663⟩,⟨Z521,(R Z1550 u96 96),(R u37 (R u21 Z2710 21) 37),Z3909⟩,⟨(R u79 Z776 79),(R u101 Z1898 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4021⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1069 85),Z2259,Z3437⟩,⟨(R Z374 u16 16),Z1328,(R u79 Z2426 79),Z3756⟩,⟨(R u79 Z556 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u120 Z2793 120),Z3933⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1961 37),Z3166,Z4044⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1111 85),Z2325,Z3522⟩,⟨(R u65 Z440 65),(R (R u91 Z1393 91) u123 123),Z2487,Z3830⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1761 u100 100),Z2850,Z3955⟩,⟨Z924,(R u36 Z2022 36),(R (R Z3236 u59 59) u64 64),Z4098⟩⟩,⟨⟨Z158,(R u32 Z1187 32),(R u106 Z2367 106),Z3614⟩,⟨(R u106 Z489 106),(R u85 Z1482 85),Z2639,Z3878⟩,⟨Z713,(R Z1814 u100 100),(R u57 Z2925 57),Z4001⟩,⟨(R u91 Z971 91),(R u121 Z2102 121),Z3302,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4161,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1041 u116 116),Z2201,Z3385⟩,⟨Z293,(R u121 (R u91 Z1274 91) 121),Z2411,Z3670⟩,⟨(R u91 Z541 91),(R u32 Z1562 32),(R u101 (R u85 Z2736 85) 101),Z3916⟩,⟨(R u79 Z808 79),(R u37 Z1908 37),(R u57 Z3111 57),Z4027⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1077 21),Z2268,Z3454⟩,⟨Z400,(R Z1338 u122 122),Z2435,Z3761⟩,⟨Z567,(R u37 (R u1 Z1672 1) 37),Z2804,Z3938⟩,⟨(R u85 (R u65 Z875 65) 85),Z1983,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4049⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1133 21),Z2339,Z3546⟩,⟨Z455,(R u91 Z1428 91),Z2541,Z3858⟩,⟨(R u79 Z656 79),(R u36 Z1773 36),(R u120 Z2889 120),Z3981⟩,⟨Z928,Z2046,(R Z3258 u123 123),Z4102⟩⟩,⟨⟨Z172,(R u32 Z1199 32),Z2371,Z3618⟩,⟨Z497,(R u85 Z1493 85),(R (R Z2645 u116 116) u123 123),Z3882⟩,⟨Z722,(R u52 (R u36 Z1834 36) 52),(R u121 Z2940 121),Z4005⟩,⟨(R u91 Z982 91),(R u106 Z2145 106),Z3317,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1049 21),(R Z2220 u123 123),Z3424⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u79 Z2415 79),Z3719⟩,⟨(R u79 Z545 79),(R u79 Z1595 79),Z2753,Z3921⟩,⟨Z816,(R u101 Z1932 101),(R u121 Z3132 121),Z4032⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1103 85),(R u37 Z2281 37),Z3495⟩,⟨Z404,(R u91 Z1372 91),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3786⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R Z2829 u56 56),Z3943⟩,⟨Z898,(R u101 Z1988 101),(R Z3206 u122 122),Z4086⟩⟩,⟨⟨Z141,(R u85 Z1157 85),Z2349,Z3566⟩,⟨Z465,Z1435,(R (R Z2588 u116 116) u122 122),Z3863⟩,⟨Z671,Z1783,(R u120 Z2901 120),Z3989⟩,⟨Z933,(R u120 Z2057 120),(R Z3263 u123 123),Z4127⟩⟩,⟨⟨Z179,(R u120 Z1218 120),Z2375,Z3641⟩,⟨(R u106 Z501 106),Z1536,(R u52 Z2651 52),Z3895⟩,⟨(R u79 Z754 79),(R u37 Z1879 37),(R u121 Z2944 121),Z4011⟩,⟨(R u52 Z1002 52),(R u106 Z2158 106),Z3321,Z4146⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1064 85),(R u106 Z2252 106),Z3432⟩,⟨(R u79 Z343 79),Z1315,Z2420,Z3746⟩,⟨(R u91 (R u79 Z550 79) 91),(R u79 Z1599 79),(R Z2776 u56 56),Z3927⟩,⟨Z830,Z1957,(R u121 Z3144 121),Z4040⟩⟩,⟨⟨Z88,(R u85 Z1107 85),(R u101 Z2313 101),Z3515⟩,⟨(R u1 Z417 1),(R (R u91 Z1389 91) u123 123),Z2483,Z3820⟩,⟨Z615,(R Z1737 u42 42),(R u120 Z2840 120),Z3951⟩,⟨Z920,(R u101 Z1998 101),Z3211,Z4090⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1170 85),(R u106 Z2361 106),Z3606⟩,⟨Z476,(R u21 Z1461 21),(R (R Z2593 u116 116) u122 122),Z3873⟩,⟨Z698,Z1810,(R u120 Z2909 120),Z3997⟩,⟨(R u91 Z967 91),(R u57 Z2080 57),(R u120 Z3295 120),Z4132⟩⟩,⟨⟨Z247,(R u120 Z1227 120),Z2385,Z3656⟩,⟨(R u106 Z505 106),Z1546,(R u52 (R u36 Z2661 36) 52),Z3901⟩,⟨(R u79 Z772 79),(R u101 Z1891 101),Z3097,Z4015⟩,⟨Z1020,(R (R u106 Z2167 106) u122 122),Z3327,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1038 u116 116),(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨Z288,(R u121 (R u91 Z1265 91) 121),Z2399,Z3665⟩,⟨(R (R Z533 u15 15) u27 27),(R Z1552 u96 96),(R u37 (R u21 Z2716 21) 37),Z3910⟩,⟨(R u79 Z804 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3104 u116 116) u122 122),Z4024⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1073 85),(R u106 Z2261 106),Z3439⟩,⟨(R Z378 u16 16),Z1331,(R u79 Z2427 79),Z3758⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R u120 Z2794 120),Z3934⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),(R (R Z3179 u58 58) u64 64),Z4045⟩⟩,⟨⟨(R u65 Z117 65),Z1128,Z2329,Z3524⟩,⟨(R u65 Z441 65),(R u91 Z1422 91),(R u57 Z2490 57),Z3833⟩,⟨(R u79 Z645 79),Z1765,Z2858,Z3958⟩,⟨Z925,Z2026,Z3240,Z4099⟩⟩,⟨⟨(R u36 Z159 36),(R u32 Z1190 32),(R u106 Z2368 106),Z3615⟩,⟨Z491,(R u85 Z1487 85),(R (R Z2641 u116 116) u123 123),Z3879⟩,⟨Z719,(R u52 (R u36 Z1824 36) 52),(R u57 Z2928 57),Z4002⟩,⟨Z972,(R u121 Z2106 121),(R u120 Z3304 120),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4165,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),Z2205,Z3395⟩,⟨(R Z298 u69 69),(R u121 (R u91 Z1277 91) 121),(R u79 Z2412 79),Z3684⟩,⟨Z542,(R (R Z1579 u15 15) u27 27),(R u101 (R u85 Z2742 85) 101),Z3917⟩,⟨(R u79 Z810 79),(R u37 Z1909 37),(R u57 Z3112 57),Z4028⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1079 21),(R Z2274 u100 100),Z3456⟩,⟨Z401,(R Z1339 u122 122),(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2806,Z3939⟩,⟨Z883,(R u101 Z1985 101),Z3187,Z4083⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1143 21),Z2343,Z3551⟩,⟨Z459,(R u91 Z1429 91),(R u52 Z2554 52),Z3859⟩,⟨(R u79 Z657 79),(R u36 Z1774 36),(R u120 Z2893 120),Z3982⟩,⟨Z929,(R u120 Z2047 120),(R Z3259 u123 123),Z4124⟩⟩,⟨⟨Z173,(R Z1205 u56 56),(R u106 Z2372 106),Z3619⟩,⟨(R u106 Z498 106),Z1496,(R Z2646 u123 123),Z3883⟩,⟨Z723,(R u52 (R u36 Z1837 36) 52),(R u121 Z2941 121),Z4006⟩,⟨Z985,(R u106 Z2148 106),Z3318,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 (R Z1059 u5 5) 21),(R Z2221 u123 123),Z3425⟩,⟨(R u79 Z331 79),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2416,Z3722⟩,⟨(R u91 Z546 91),(R u91 (R u79 Z1596 79) 91),Z2770,Z3922⟩,⟨Z818,(R u101 Z1936 101),(R u121 Z3137 121),Z4033⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1104 85),(R u101 Z2304 101),Z3496⟩,⟨Z405,(R u91 Z1375 91),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3810⟩,⟨Z611,(R u101 (R u65 Z1703 65) 101),(R u120 Z2837 120),Z3944⟩,⟨Z901,(R u101 Z1995 101),(R Z3207 u122 122),Z4087⟩⟩,⟨⟨Z146,(R u85 Z1166 85),(R Z2351 u42 42),Z3569⟩,⟨Z470,Z1436,(R (R Z2589 u116 116) u122 122),Z3864⟩,⟨(R (R Z692 u16 16) u30 30),Z1785,(R u120 (R Z2906 u116 116) 120),Z3990⟩,⟨Z934,(R Z2059 u100 100),Z3291,Z4128⟩⟩,⟨⟨Z181,Z1220,Z2379,Z3652⟩,⟨Z502,Z1543,(R u52 (R u36 Z2655 36) 52),Z3896⟩,⟨(R u79 Z756 79),(R u37 (R Z1888 u5 5) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4012⟩,⟨(R Z1010 u28 28),(R u106 Z2161 106),Z3322,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1065 85),(R u106 Z2253 106),Z3433⟩,⟨(R u79 Z344 79),Z1316,(R u79 Z2421 79),Z3747⟩,⟨(R u79 Z551 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u120 Z2790 120),Z3930⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,(R u121 Z3150 121),Z4041⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1108 85),(R u101 Z2316 101),Z3517⟩,⟨(R u1 Z421 1),(R (R u91 Z1390 91) u123 123),Z2484,Z3821⟩,⟨Z616,(R u106 Z1755 106),(R u120 Z2841 120),Z3952⟩,⟨Z921,(R u101 Z1999 101),(R (R Z3232 u59 59) u64 64),Z4092⟩⟩,⟨⟨Z155,(R u85 Z1171 85),(R u106 Z2362 106),Z3610⟩,⟨(R Z481 u42 42),(R Z1470 u30 30),Z2594,Z3874⟩,⟨Z701,Z1811,(R u120 (R Z2910 u116 116) 120),Z3998⟩,⟨Z968,(R u121 (R u106 Z2093 106) 121),Z3296,Z4133⟩⟩,⟨⟨Z284,(R Z1229 u96 96),Z2387,Z3658⟩,⟨Z506,(R Z1547 u96 96),(R u52 Z2662 52),Z3904⟩,⟨(R u79 Z773 79),(R u101 Z1894 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4016⟩,⟨Z1026,(R (R u106 Z2168 106) u122 122),Z3328,Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
