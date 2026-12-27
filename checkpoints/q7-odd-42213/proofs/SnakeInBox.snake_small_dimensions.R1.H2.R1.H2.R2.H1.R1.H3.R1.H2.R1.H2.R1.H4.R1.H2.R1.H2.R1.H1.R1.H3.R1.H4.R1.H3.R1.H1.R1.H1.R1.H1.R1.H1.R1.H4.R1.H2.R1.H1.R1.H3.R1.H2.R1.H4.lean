import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (lf 57349) (lf 26941055115281) (lf 8389369941) (lf 3227973)) (node (lf 13892722831) (lf 8389107765) (lf 486445941139456036) (lf 1597603)) (node (lf 414348759649124364) (lf 14430036103) (lf 8523735119) (lf 1925315)) (node (lf 468400752277356552) (lf 53331750412305) (lf 69826371108926) (lf 468400752277356552))) (node (node (lf 1409359877) (lf 33538661720085) (lf 69825498701911) (lf 3277139)) (node (lf 3556941843) (lf 8523341879) (lf 468430992672604198) (lf 13087604776)) (node (lf 303139) (lf 630851) (lf 60480119504944) (lf 123159664394326)) (node (lf 876603) (lf 6107619411) (lf 3260675) (lf 876603))) (node (node (lf 2617434119) (lf 34088551858198) (lf 17114587355) (lf 3162491)) (node (lf 1237127) (lf 4161241120) (lf 16712016103) (lf 123157382692916)) (node (lf 88255274414894044026257412) (lf 1925339) (lf 1892567) (lf 15301697636)) (node (lf 7315234853) (lf 52232641372183) (lf 3211543) (lf 7315234853))) (node (node (lf 1122439) (lf 4094124083) (lf 141302345375905) (lf 125353990062096)) (node (lf 12349341832) (lf 14295867589) (lf 7315693645) (lf 15772074038)) (node (lf 56628540203047) (lf 15906480269) (lf 68727664771132) (lf 138555109113976)) (node (lf 3154436111) (lf 122060556427418) (lf 3309863) (lf 3154436111)))) (node (node (node (lf 548871) (lf 401449) (lf 139103053766869) (lf 3211591)) (node (lf 1771031555610981269512) (lf 4094074925) (lf 128108474179749) (lf 15302156388)) (node (lf 999903581619568790) (lf 15637995717) (lf 110621361574202983892762670) (lf 16913031292)) (node (lf 128104984289447) (lf 12396644407632502292496) (lf 141304358969569) (lf 128104984289447))) (node (node (lf 4630683653) (lf 32988905898004) (lf 12913288357932669026382) (lf 3293535)) (node (lf 5704425477) (lf 11732696719070832541742) (lf 7047274597) (lf 125355600674856)) (node (lf 1351843) (lf 745551) (lf 1007667) (lf 15772336214)) (node (lf 1925293) (lf 51132995510293) (lf 3350935) (lf 1925293))) (node (node (lf 11208302727) (lf 101717107974313) (lf 9371954918371161194702) (lf 3277179)) (node (lf 14429642887) (lf 1597507) (lf 15638241449) (lf 15772057652)) (node (lf 125905424130181) (lf 6241787981) (lf 140754200363192) (lf 139653278580836)) (node (lf 11879686285) (lf 51682885550102) (lf 3326231) (lf 11879686285))) (node (node (lf 11342520453) (lf 8254906427) (lf 9445746397716005126304) (lf 136349106503696)) (node (lf 14698111123) (lf 15369543813) (lf 7315497005) (lf 14227767363)) (node (lf 88859811120685952352403462) (lf 7449747535) (lf 141304224522429) (lf 88859811120685952352403462)) (node (lf 4058562945784431820814) (lf 6510321755) (lf 3244331) (lf 4058562945784431820814)))) (node (node (node (lf 1335429) (lf 97318457409680) (lf 139103053717709) (lf 3342663)) (node (lf 1204243) (lf 139100906021045) (lf 129757741613220) (lf 16643981347)) (node (lf 270353) (lf 15638077577) (lf 1076488969238724782) (lf 123159530176596)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 141304291852512) (lf 8560118009301034123428))) (node (node (lf 13221568645) (lf 12617949348) (lf 15101321435) (lf 3195235)) (node (lf 1237015) (lf 17114325175) (lf 7047274537) (lf 136350717116456)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 67076786634802) (lf 125359358771296)) (node (lf 1532067) (lf 414377900465750036) (lf 3178765) (lf 1532067))) (node (node (lf 11208417415) (lf 136901614297257) (lf 53332689952801) (lf 92368640737296)) (node (lf 14429905047) (lf 811075) (lf 893035) (lf 12214362166)) (node (lf 8412490009117514285188) (lf 5167947789) (lf 8523833435) (lf 138553901154406)) (node (lf 12684992653) (lf 6241869907) (lf 3195173) (lf 12684992653))) (node (node (lf 1384585) (lf 4094124085) (lf 106993846205060452603936802) (lf 11275624488)) (node (lf 4093861909) (lf 56630687948871) (lf 139104127590605) (lf 15033172035)) (node (lf 127005875314855) (lf 14027448519) (lf 139104060407996) (lf 127005875314855)) (node (lf 12819226767) (lf 53332555767885) (lf 3227955) (lf 12819226767)))) (node (node (node (lf 1597575) (lf 3959873587) (lf 1826911) (lf 3260747)) (node (lf 3422740499) (lf 1564735) (lf 61029808365639) (lf 17046986878)) (node (lf 1843361) (lf 127556637982856) (lf 7315726385) (lf 15772319828)) (node (lf 8560118009301034107016) (lf 1008921229322190992) (lf 3195139) (lf 8560118009301034107016))) (node (node (lf 882795696314450053) (lf 34638307680279) (lf 140202833862863) (lf 3342701)) (node (lf 1252047976952643590) (lf 4228358177) (lf 66527500738601) (lf 12080144436)) (node (lf 29140078338053) (lf 1925325) (lf 2039991) (lf 136354475212896)) (node (lf 3288703013) (lf 1745092) (lf 3244303) (lf 3288703013))) (node (node (lf 1188959098322862084) (lf 16711622837) (lf 53332488618016) (lf 13087408144)) (node (lf 10738647176) (lf 55531042086981) (lf 1941739) (lf 123157516910646)) (node (lf 56628003282983) (lf 15906513101) (lf 68727732019293) (lf 16912449643)) (node (lf 3288719399) (lf 4501428942933745877018) (lf 3162407) (lf 3288719399))) (node (node (lf 1216014781417381894) (lf 68723570860085) (lf 55531981545509) (lf 12215148598)) (node (lf 6241624097) (lf 12027736546106338197510) (lf 1957999) (lf 15435874371)) (node (lf 26940786663461) (lf 16040714383) (lf 69826438225983) (lf 26940786663461)) (node (lf 26941189333009) (lf 6510321741) (lf 3277119) (lf 26941189333009))))) (node (node (node (node (lf 155653) (lf 3288702993) (lf 8389369933) (lf 3293509)) (node (lf 927837190414786694) (lf 499757) (lf 468429893160960036) (lf 14228414548)) (node (lf 414364153214615564) (lf 15503777927) (lf 8523735087) (lf 16643981379)) (node (lf 97318121824421) (lf 6510223437) (lf 1153061708313116862) (lf 97318121824421))) (node (node (lf 2483101701) (lf 32988906012708) (lf 69825498701903) (lf 3162463)) (node (lf 5704425491) (lf 8523341871) (lf 495452590436827174) (lf 116559507521576)) (node (lf 319523) (lf 745549) (lf 59380607877168) (lf 125358687682646)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 3293443) (lf 10994736881380318609442))) (node (node (lf 4764917767) (lf 30239925518358) (lf 14967038159) (lf 3187075)) (node (lf 1499287) (lf 34088887386144) (lf 15638257833) (lf 125356405981236)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 1892535) (lf 15772450916)) (node (lf 7315365933) (lf 51682885648454) (lf 3227927) (lf 7315365933))) (node (node (lf 9731907717) (lf 8254890043) (lf 1153045214564942032) (lf 126453501706256)) (node (lf 1269787) (lf 15369609413) (lf 7315693613) (lf 136351656640566)) (node (lf 56628540137479) (lf 1695823) (lf 68726725247036) (lf 139654620758136)) (node (lf 7449468967) (lf 1810525) (lf 3326247) (lf 7449468967)))) (node (node (node (lf 548883) (lf 3288670225) (lf 123709890928845) (lf 3227975)) (node (lf 7674566190327676371080) (lf 68723570810925) (lf 129757943210180) (lf 15436374118)) (node (lf 999903581619536014) (lf 13356277897) (lf 140203773452495) (lf 17046683715)) (node (lf 97318121808009) (lf 15101206735) (lf 141304224751841) (lf 97318121808009))) (node (node (lf 4630814725) (lf 103366442524836) (lf 12913288357382577635406) (lf 3318163)) (node (lf 5704687637) (lf 12819325111) (lf 66527500755045) (lf 126455112319016)) (node (lf 1368227) (lf 876623) (lf 811091) (lf 136353804124246)) (node (lf 1433763) (lf 50583239802948) (lf 3178761) (lf 1433763))) (node (node (lf 10134610055) (lf 12416639157) (lf 1843297) (lf 3309947)) (node (lf 14429905047) (lf 565315) (lf 16712016041) (lf 136351522422836)) (node (lf 125905692565637) (lf 7315529805) (lf 8523849851) (lf 15435915366)) (node (lf 15906250925) (lf 122060220711062) (lf 3244315) (lf 15906250925))) (node (node (lf 11342585993) (lf 12685107355) (lf 1153045214564843680) (lf 138548129792016)) (node (lf 14698373275) (lf 125908377182341) (lf 68726792429645) (lf 14228676692)) (node (lf 100617059377319) (lf 6375989319) (lf 140754468831452) (lf 100617059377319)) (node (lf 11879702695) (lf 68725718605909) (lf 3260715) (lf 11879702695)))) (node (node (node (lf 1597573) (lf 3691421747) (lf 1135030266232520916) (lf 3162443)) (node (lf 1543675923) (lf 139100905971885) (lf 1062977070777794724) (lf 16644333688)) (node (lf 794657) (lf 127557309087940) (lf 7449976913) (lf 125358553464916)) (node (lf 8560081976655523119240) (lf 14027432081) (lf 141304157634784) (lf 8560081976655523119240))) (node (node (lf 11074117765) (lf 103366442524836) (lf 123710025162959) (lf 3309923)) (node (lf 47832446984211) (lf 17114325167) (lf 66527500754985) (lf 138549740404776)) (node (lf 29139809902597) (lf 1695949) (lf 2089209) (lf 126458870415456)) (node (lf 1925307) (lf 50583239688212) (lf 3293453) (lf 1925307))) (node (node (lf 13355901063) (lf 16711622839) (lf 53332622934096) (lf 98965710602256)) (node (lf 12416458903) (lf 1614019) (lf 909419) (lf 13087719478)) (node (lf 8412526040113556504708) (lf 7315628109) (lf 8523833403) (lf 139653412798566)) (node (lf 15906349229) (lf 8255152219) (lf 3227941) (lf 15906349229))) (node (node (lf 3020038157) (lf 499771) (lf 1876069) (lf 12080021539)) (node (lf 6241624091) (lf 56630151012359) (lf 139104127590573) (lf 15033983072)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 1153060608667254972) (lf 8486285992611741450374)) (node (lf 16040452239) (lf 68725987057749) (lf 3277107) (lf 16040452239)))) (node (node (node (lf 1335443) (lf 3691405331) (lf 53332690034775) (lf 3293515)) (node (lf 3025491222364862709779) (lf 4228341815) (lf 61029808136231) (lf 98967321215016)) (node (lf 15100813457) (lf 127557309087880) (lf 7315529777) (lf 136353669906516)) (node (lf 385069) (lf 5839167571) (lf 3219847) (lf 385069))) (node (node (lf 1543577607) (lf 30239992635415) (lf 15101321423) (lf 3285391)) (node (lf 1237139) (lf 4228259873) (lf 8121032745) (lf 13087703092)) (node (lf 55528894341157) (lf 1695939) (lf 2089191) (lf 138553498501216)) (node (lf 4094042157) (lf 14765695172) (lf 3178773) (lf 4094042157))) (node (node (lf 1188972292462395396) (lf 16711622825) (lf 141302345474257) (lf 116557896908816)) (node (lf 12349341846) (lf 55531042021381) (lf 1958123) (lf 125356540198966)) (node (lf 30239321546759) (lf 14832738501) (lf 68727731888189) (lf 16913358972)) (node (lf 4228259887) (lf 14967087323) (lf 3211559) (lf 4228259887))) (node (node (lf 1216014783430647814) (lf 8389107771) (lf 57731139018789) (lf 548899)) (node (lf 4093812749) (lf 14430101703) (lf 8523735143) (lf 15436636262)) (node (lf 468400752277372964) (lf 8781650092566125265038) (lf 69827176546398) (lf 468400752277372964)) (node (lf 3288719401) (lf 8389402717) (lf 3326271) (lf 3288719401))))) (node (node (node (node (lf 548869) (lf 401453) (lf 123709890978005) (lf 3342661)) (node (lf 1187857) (lf 8389107757) (lf 486445941139210276) (lf 14362632278)) (node (lf 10805797015) (lf 8486466157489704943750) (lf 69826438291535) (lf 16644595832)) (node (lf 101716705222823) (lf 53331750395921) (lf 141304359002361) (lf 101716705222823))) (node (node (lf 4630585349) (lf 32988906012692) (lf 69825364451415) (lf 3211615)) (node (lf 46732801122323) (lf 69823216705591) (lf 1071984270166769830) (lf 117659019165736)) (node (lf 417827) (lf 876621) (lf 1007715) (lf 126458199326806)) (node (lf 1433773) (lf 102157552558725185994768402) (lf 3318163) (lf 1433773))) (node (node (lf 4765048839) (lf 34088551759894) (lf 17114587351) (lf 3195259)) (node (lf 1761431) (lf 4161142816) (lf 16712016101) (lf 126455917625396)) (node (lf 99517145063557) (lf 1679437) (lf 1761463) (lf 136354743648356)) (node (lf 11879686309) (lf 51682885648406) (lf 3277079) (lf 11879686309))) (node (node (lf 11342520453) (lf 4228341811) (lf 1013431976714698912) (lf 9664552976)) (node (lf 1270064576834265106) (lf 15369674949) (lf 8389501005) (lf 138550679928886)) (node (lf 88858040197222780681601030) (lf 5436465223) (lf 141304224653533) (lf 139654889193596)) (node (lf 4228243471) (lf 53332555817045) (lf 3162411) (lf 4228243471)))) (node (node (node (lf 9518817198302440767492) (lf 401425) (lf 139103322218709) (lf 3260743)) (node (lf 7674638256168252850316) (lf 8389107765) (lf 129757943210148) (lf 1335403)) (node (lf 999903581216882830) (lf 15638077639) (lf 140203773452463) (lf 17047249022)) (node (lf 128104984289445) (lf 14027448465) (lf 141304291885304) (lf 128104984289445))) (node (node (lf 9463472261) (lf 12617973941) (lf 123710025195735) (lf 3342687)) (node (lf 46732801122309) (lf 17114325179) (lf 57731273498665) (lf 11275165736)) (node (lf 1351717) (lf 745539) (lf 811059) (lf 138552827412566)) (node (lf 1532079) (lf 50583239802900) (lf 3293449) (lf 1532079))) (node (node (lf 11208351879) (lf 136901614297269) (lf 53332690051153) (lf 3342715)) (node (lf 14429642899) (lf 581699) (lf 1117020816129425576) (lf 138550545711156)) (node (lf 125906229436549) (lf 6241755205) (lf 8389615707) (lf 15772467302)) (node (lf 12684992677) (lf 1794139) (lf 3326235) (lf 12684992677))) (node (node (lf 1187977) (lf 12819325083) (lf 1153045214430625952) (lf 139647641436176)) (node (lf 119859250946194) (lf 8412670172895966150788) (lf 68726792429613) (lf 14362001475)) (node (lf 127005338443943) (lf 7449731143) (lf 140754468831420) (lf 127005338443943)) (node (lf 16040468655) (lf 6241869909) (lf 3309867) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 1135030266232520908) (lf 3195211)) (node (lf 3422724115) (lf 103916332548268) (lf 1892455) (lf 16912769148)) (node (lf 6509830161) (lf 114362498449544) (lf 7449976881) (lf 126458065109076)) (node (lf 8560118005452542083208) (lf 123709085556881) (lf 3162371) (lf 8560118005452542083208))) (node (node (lf 13221601413) (lf 1499191) (lf 140202833862871) (lf 3342691)) (node (lf 47832446984199) (lf 1144019321196298414) (lf 8121032805) (lf 139649252048936)) (node (lf 55528894308389) (lf 1679555) (lf 2040039) (lf 15033262176)) (node (lf 1053944579064430754) (lf 14765695172) (lf 3326221) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 12416622761) (lf 53332622934048) (lf 100065222246416)) (node (lf 12416376969) (lf 1630403) (lf 876643) (lf 116560447045686)) (node (lf 1368103) (lf 14027432133) (lf 114248139091603012690067514) (lf 16643981419)) (node (lf 15906218125) (lf 6376087635) (lf 3309861) (lf 15906218125))) (node (node (lf 9887797121270329483268) (lf 8389107771) (lf 59930162520133) (lf 12080930868)) (node (lf 4093911061) (lf 56630687883271) (lf 1067481769849749676) (lf 15301640259)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 2089087) (lf 8486322024707295297670)) (node (lf 1450033) (lf 6510321749) (lf 3309875) (lf 1450033)))) (node (node (node (lf 1597587) (lf 92484965266054652776169490) (lf 69825498701915) (lf 3342667)) (node (lf 10403111059) (lf 8523341883) (lf 495453140528414790) (lf 100066832859176)) (node (lf 15100813457) (lf 127557309071496) (lf 60480388137040) (lf 138552693194836)) (node (lf 483373) (lf 6107603027) (lf 3227907) (lf 483373))) (node (node (lf 2617319431) (lf 34638307581975) (lf 17114603743) (lf 3342703)) (node (lf 12282159251) (lf 34088887386144) (lf 15638257893) (lf 116560312827956)) (node (lf 55528894275589) (lf 1925327) (lf 2089175) (lf 139653010145376)) (node (lf 7315267629) (lf 1761367) (lf 3293461) (lf 7315267629))) (node (node (lf 9731907719) (lf 1116994424628740264) (lf 123709890896033) (lf 117657408552976)) (node (lf 12349259912) (lf 11953868503918561476612) (lf 1941613) (lf 126456051843126)) (node (lf 56628540153895) (lf 15906480325) (lf 68727664902236) (lf 17046683755)) (node (lf 7449485359) (lf 14832853147) (lf 3227943) (lf 7449485359))) (node (node (lf 9731956871) (lf 4094074925) (lf 59930162274341) (lf 1597475)) (node (lf 6241624085) (lf 15503843527) (lf 7449927759) (lf 876611)) (node (lf 468396903785332744) (lf 1712209) (lf 69827176546366) (lf 468396903785332744)) (node (lf 401455) (lf 68725718556749) (lf 3350935) (lf 401455))))) (node (node (node (node (lf 155655) (lf 3288670225) (lf 139103322218715) (lf 3162439)) (node (lf 44533509398541) (lf 1024061) (lf 130307766132933) (lf 15033720928)) (node (lf 999887088542466190) (lf 14027382981) (lf 69826438291503) (lf 16912449603)) (node (lf 97318121824393) (lf 6510223377) (lf 141304359002337) (lf 97318121824393))) (node (node (lf 2483200005) (lf 29140413874196) (lf 69825364418639) (lf 3277151)) (node (lf 3556941829) (lf 69823216672815) (lf 1908841) (lf 123156577386536)) (node (lf 811043) (lf 647235) (lf 1007699) (lf 14362173526)) (node (lf 1417379) (lf 1744981) (lf 3326211) (lf 1417379))) (node (node (lf 10134560903) (lf 855785096552431766) (lf 17114587343) (lf 3219847)) (node (lf 12282159239) (lf 4026925088) (lf 136904835899561) (lf 12080472116)) (node (lf 125906229469349) (lf 5436448837) (lf 2039929) (lf 138553766936676)) (node (lf 12685025453) (lf 47834259308566) (lf 3293463) (lf 12685025453))) (node (node (lf 1122437) (lf 4228341787) (lf 1153045214564941984) (lf 15771762704)) (node (lf 12550627475) (lf 14295801989) (lf 8389500973) (lf 139650191573046)) (node (lf 88859811084653856798556166) (lf 6376005711) (lf 141304224653501) (lf 88859811084653856798556166)) (node (lf 7449600047) (lf 68725987057755) (lf 3195179) (lf 7449600047)))) (node (node (node (lf 1106053) (lf 97318457409704) (lf 139103322218701) (lf 3293511)) (node (lf 7674638256168252850312) (lf 8389107757) (lf 127558718357668) (lf 1925283)) (node (lf 1318945) (lf 14027366537) (lf 140203773255855) (lf 117661971955796)) (node (lf 128105521225897) (lf 123709085573265) (lf 141304291885280) (lf 128105521225897))) (node (node (lf 11074084997) (lf 12349513892) (lf 140202833862875) (lf 3162467)) (node (lf 10182981059645083369476) (lf 12819292335) (lf 8121032807) (lf 15771959336)) (node (lf 29140078370853) (lf 876635) (lf 679987) (lf 139652339056726)) (node (lf 1925295) (lf 46734747664404) (lf 3326217) (lf 1925295))) (node (node (lf 13355835527) (lf 12416639145) (lf 53332690051105) (lf 10939924496)) (node (lf 14429642887) (lf 680003) (lf 1925227) (lf 139650057355316)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 8389615675) (lf 136354877866086)) (node (lf 15906218149) (lf 6376104027) (lf 3178789) (lf 15906218149))) (node (node (lf 11342585993) (lf 1548349) (lf 6913040483) (lf 11274616867)) (node (lf 4093911067) (lf 1630279) (lf 110016824868412175078228012) (lf 14362894422)) (node (lf 100616656707719) (lf 7449862223) (lf 140754468700348) (lf 100616656707719)) (node (lf 11745419407) (lf 8389369947) (lf 3326251) (lf 11745419407)))) (node (node (node (lf 1335431) (lf 3557187603) (lf 1135030266232471756) (lf 3244363)) (node (lf 5570207763) (lf 138551150198956) (lf 57731273252903) (lf 17046683683)) (node (lf 1319057) (lf 1044949476048404616) (lf 7449747505) (lf 14227955796)) (node (lf 8560118009301034123400) (lf 15101206673) (lf 3187075) (lf 8560118009301034123400))) (node (node (lf 13221798021) (lf 34638307680295) (lf 15101321431) (lf 3309933)) (node (lf 1252030384766599174) (lf 4228358193) (lf 7047258153) (lf 100067638165556)) (node (lf 55528088969221) (lf 1794253) (lf 2040023) (lf 15772418144)) (node (lf 1417261) (lf 1802453) (lf 3211535) (lf 1417261))) (node (node (lf 22541129293831) (lf 136901614280873) (lf 53332622835744) (lf 9664225296)) (node (lf 101165808402568) (lf 1613893) (lf 1007723) (lf 117659958689846)) (node (lf 30239724216359) (lf 14832771277) (lf 2072701) (lf 16644923512)) (node (lf 1433647) (lf 8255168603) (lf 3326245) (lf 1433647))) (node (node (lf 112161729912964) (lf 4094124085) (lf 59930162520101) (lf 12214255651)) (node (lf 6241394709) (lf 12027664488512300269574) (lf 1135037413930401964) (lf 15302418532)) (node (lf 1384489) (lf 16040714439) (lf 69827243532351) (lf 1384489)) (node (lf 3288719401) (lf 68725987057741) (lf 3162431) (lf 3288719401)))) (node (node (node (lf 873787397950718084) (lf 1482805) (lf 53332690001999) (lf 3178833)) (node (lf 10335994003) (lf 4228309039) (lf 495453140528414758) (lf 11274838056)) (node (lf 1335331) (lf 647245) (lf 60480388137008) (lf 139652204838996)) (node (lf 483375) (lf 5704933395) (lf 3252619) (lf 483375))) (node (node (lf 4764803079) (lf 34088551858214) (lf 14967070935) (lf 3252619)) (node (lf 14429642899) (lf 4161241136) (lf 128108608659625) (lf 117659824472116)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 2089143) (lf 126459138850916)) (node (lf 4094009381) (lf 52232641470535) (lf 3326229) (lf 4094009381))) (node (node (lf 11342520455) (lf 4228358203) (lf 141302345474209) (lf 123154966773776)) (node (lf 101165808402568) (lf 11953940561512599404548) (lf 8389501029) (lf 12214689846)) (node (lf 56627600613383) (lf 15906611405) (lf 68727664902204) (lf 17047576702)) (node (lf 4228243495) (lf 14967070875) (lf 3260711) (lf 4228243495))) (node (node (lf 11745239183) (lf 499765) (lf 486445941139456068) (lf 1335363)) (node (lf 270233571573268492) (lf 15503909063) (lf 7449927727) (lf 1925187)) (node (lf 468400752277372936) (lf 6510223439) (lf 69827176415294) (lf 468400752277372936)) (node (lf 3288703017) (lf 6241820749) (lf 3178821) (lf 3288703017))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b722aac4d70aa9 0x152c2bf4767895e 0x1dae1cd83c48ed3 0x1db62ae85270755) (w 0xc5a3b7c5270afd 0x55c11f43178986 0x17a409f81a3054e 0x16742cb859f0b9e)) (q (w 0x15f23b8c00d0b2a 0x14a4120477389f6 0xd0a3bbc57f0eeb 0xf123bcc43b0862) (w 0x84c120477b8a5e 0x1dfe1cd83ac8efb 0x1e0605d80c1003d 0x1e0e21982fb0795))) (q (q (w 0x177a3c2c2e70771 0x46406f45df8c76 0x1e26237849c8f0f 0x96c3c5c4cb0a91) (w 0x95412c86b08f1b 0x1e4608c80d88f1f 0x1e4e2c382930add 0x14823cac53d0d9d)) (q (w 0x149c2bd4797895e 0xb8617083b48f33 0x1e3c34d825b0d95 0x51c3a181b48f37) (w 0xf2a3cec1290286 0xa842bf479f8602 0x1e8e12b878a8f43 0x1cc23d2c5870add)))) (q (q (q (w 0x170405b47a78956 0x7940f0823e8f53 0x1eae109822683c3 0x1eb61f184dd0ae1) (w 0x1ebe29985370e5d 0x1e5a2d2c5a50b8d 0x18ac30d45c789f6 0x1ec60d183310bda)) (q (w 0x17be0d185a90bdd 0x120a0b7c16f048d 0x95435f47b38a5a 0x18fc2e147b58d4a) (w 0x1a6c12786b68b87 0x954125869c8f6f 0xd5418d47b78f6e 0x16a42e447b98632))) (q (q (w 0x1a4c382801e8b93 0x1ab412786de8e0b 0x4a409581948f77 0x1efe26e85728f7b) (w 0x1e7a3e0c39b075d 0x10dc1e547c3885a 0x1f1e2a8857e8f8b 0x68a3e4c52f075d)) (q (w 0x10f423545ed8bda 0xf7423347cb8232 0x1a1437787808f9b 0x1a0c3c047cf818a) (w 0x151433c47818dd6 0x31c05e801e8fa3 0x158a3e9c70d0dce 0xfec2b047d589be))))) (q (q (q (q (w 0x1f6603680d88faf 0xa043edc209058d 0x1f7e03680de8fbb 0x1af23f0c54b0ac1) (w 0x96435b47e384b2 0xa8411f47e584a6 0x1fa609a82228fcf 0x88a3f5c10f01b1)) (q (w 0xd7427b47ed8426 0x1fc632185e48fdf 0x16c23f9c2e5091d 0x16c603a81a30fe2) (w 0x17a43f8c63f0b39 0x73c27b47f5801a 0x6d23fbc48b091e 0x185a3fcc2910526))) (q (q (w 0x1fc6198800d0fe2 0x1ea23fdc02b02f9 0x166e00685990b36 0x12023fec63f0c2d) (w 0x10841e147ff8a4a 0x200e278848a9003 0x8fa402c26f0459 0x84c11f48078a5a)) (q (w 0x202e09a84829013 0x42c083826d0569 0x169e2d485a684db 0x66424781cb0fdd) (w 0x16a612b8147091a 0x1fbe1d5852b08fd 0x20361d582d70915 0x12dc407c13502f5)))) (q (q (q (w 0x204e1cd83c29023 0x202240ac54b0ab9 0x2ac1d648178542 0x1b6a40dc3f51033) (w 0xa04163481d89be 0x2086273855e903f 0x14542af48238502 0x209e1c38456904b)) (q (w 0x32414c4df0ab9 0x204a2cec59f0b3a 0xd3c2ae459f8842 0x20b60b681b49057) (w 0x123a3fac7f50345 0x892417c12d05ae 0x17a40d148318a52 0x20ce292847e8bd3))) (q (q (w 0x158230bc6170661 0x20de1d588358a4e 0x20e63a385850e91 0x204241dc3f50765) (w 0x734116483d8412 0x2106294857e907f 0x165400648438fce 0xfd41d645958b2e)) (q (w 0x21161fa84548b2f 0xeda423c2d70755 0xa042af484987c6 0x213629485609097) (w 0x108435a484f844a 0xfd43bf48518d4a 0x35a42ac0ab10a7 0x81c33548578186)))))) (q (q (q (q (q (w 0x1b408b80de90b3 0x2176055822490b7 0x7bc041485f851a 0x218603880e083df) (w 0x81c163486384b6 0x219e08a845890cb 0x152c3d04869870e 0x1192436c42110d7)) (q (w 0xb5c1dd486f886e 0x21ce26e851e90e3 0xa3443ac4010ac1 0x21e6296848090ef) (w 0x14ac24e487b844e 0x1dfa43fc3c710fb 0x13ec2bd48818802 0x221620083ac9107))) (q (q (w 0x1ec2443c12d0465 0x1282282c5050a0e 0x13ec24f48898a56 0xbc117488b88de) (w 0x149424e488d81c2 0x22461c8846c911f 0x13742b64893881e 0x1aec3648778912b)) (q (w 0x225e21b846a8ef3 0x157a44cc06701c1 0xf8c1dd489b89be 0x222644483c6913b) (w 0x1c5244fc02f0465 0x169c00648a189f6 0x228e0d682968b4f 0x127a452c14d045d)))) (q (q (q (w 0x20fc11748a788de 0x55414c8246907f 0x22ae27d851e9153 0x1282443c26f110d) (w 0x2041bd48ad88de 0xee41728150915f 0x8d43e848b1845e 0x22ce20683b68fa3)) (q (w 0x221245ac41908cd 0xc41dc48b78156 0x22ee06180da9173 0x1d4245ec2870dc9) (w 0x1ff430048bf850e 0x7ba3fec2df0662 0xb5418241ef809a 0x144626d8510860b))) (q (q (w 0x5d2176c2d305d9 0x4ac0b941758256 0x13d626c84f482e7 0x54227bc4d909ed) (w 0x4a40a741518252 0x54e0948152829f 0x592277c4d109dd 0x48c0b441658246)) (q (w 0x59e091816682d3 0xe9210ec1250439 0xb2c16f43a5859e 0xbde16682f685bf) (w 0xb7217cc2cd05f1 0x134c28442dd8596 0x11c626a84708a13 0x50209fc121027d))))) (q (q (q (q (w 0x1a643e941418242 0x2306254888a8fa7 0x1dc2282c4d30a09 0x168c00647718242) (w 0x16662cc800c8b47 0x68a006c5a10019 0x179c0d145a18bca 0x68e2f581a28bcb)) (q (w 0x8722f3c5f10439 0x17d410e45eb8be6 0x17c63098330843b 0xcc22f9c6150661) (w 0x186c19845f58c32 0xcc630e83308c27 0x11c21d2c6210749 0x18c423846158c6a))) (q (q (w 0x186e31984708c33 0x1552238c62f08e1 0x19342aa461d8c92 0x18be32285548c43) (w 0x1552318c64b0aa9 0x190c2fb45558c82 0x176632185d88bef 0x188a303c6430c0d)) (q (w 0x190c2d046238c86 0x17c632185f08b43 0x1552238c64308e1 0x191c2e845558c86) (w 0x166632385988ba3 0x17ca2f2c6470bc9 0x191c30c45f38c8e 0x18be323862e8c33)))) (q (q (q (w 0x17722e9c63f0ba5 0x18fc30045dd8c7e 0x182e31f860a8c03 0x18322f3c63f0bcd) (w 0x18ec006460d8c76 0x68e31d81a2801b 0x16b22fac63b0be9 0x18ac2d945ad8c56)) (q (w 0x16f631585bc8b67 0x183a301c62b0c05 0x18ac314460f8c56 0x168e31585a28c53) (w 0x17ea309c62b0c25 0x17f42eb45fb8bfa 0x17362fe85cc8baf 0x16ba2f1c5fd0bc5))) (q (q (w 0x17f42df45af8bfa 0x16d62fe85b48b7f 0x7a2fec701003d 0xb4c00f433b8676) (w 0x18ae33e801e85a7 0x7a164c2c9003d 0xcd400f42d585aa 0xcfe19f801e866b)) (q (w 0x7a319c6a1003d 0x1bac00f46358dee 0x18fe384801e8c77 0x7a320c70d003d) (w 0x1b4c00f46438dde 0x191e37d801e8c8b 0x7a324c6f3003d 0x196400f464b8d76))))))) (q (q (q (q (q (q (w 0x7600e8342803f 0xd0a326c6810685 0x641a140138026 0xd0e347864c8033) (w 0x18aa2fec68f0bf9 0x19fc164411f823e 0x185609386148593 0x11c230dc1270c35)) (q (w 0x49c30c4471824e 0x18663388632824f 0x18ea315c6890c69 0x1a5431f46338d06) (w 0x18ee34c86408c6b 0x191231fc6850c85 0x1a2c32346418cf2 0x191634386488c87))) (q (q (w 0x7a323c6750c95 0x131c2d4401f8c9e 0x192609a887a8b53 0x192e2b184dd0921) (w 0x193609a87b30445 0x8bc41f802f02a1 0x6400e87048c9f 0xb4a32cc7570026)) (q (w 0xb1a33cc0c7017a 0x2f4382467d84fe 0x74c2b74681818e 0x84c112468f89ea) (w 0x1aee0a3822e8d43 0xeba369c2d70771 0xd3c3d846eb8156 0x120424184d1037a)))) (q (q (q (w 0x1bce27d86c48ddf 0x8ba37bc20d0589 0x12d436146fb828a 0x1c2625a87488e03) (w 0x1d1a386c4b50db5 0x1a3c2b547b3896a 0x31c05e86468d1f 0x226c29487e890f7)) (q (w 0x23162a987a09187 0x231e24085250ab9 0x1fc61cf839d0fe1 0x1fd2464c7c90449) (w 0x127a465c15902be 0x233623784fb02ba 0xcc23e3c41d0f8d 0x229a467c37f0706))) (q (q (w 0x1eb429148d182ba 0x134c28f47ad88b2 0x4840bd48d389a2 0x33404f48d58246) (w 0x184c31b84ee91af 0x236610d82408c6f 0x236e25d84b70e89 0x115246ec3e50755)) (q (w 0x23861f288df883a 0x11e4471c16902f5 0x1efe1f187be91cb 0xb4437a889508fd) (w 0x1540c048e78596 0x20404648e9825a 0x237e1f488de91d7 0x11bc476c15d0941))))) (q (q (q (q (w 0x23c620882e091df 0x23ce221843f0cb1 0x23d623784fb0939 0x90a47bc529047d) (w 0x6431d48f982b6 0xeb247dc75f0026 0xe0c22c48fd87c6 0x1344269851c91ff)) (q (w 0x33e067879e9203 0x1c1c481c4df08fd 0x241616582d10dea 0x134426b855f0eb1) (w 0x24262a5889a920f 0x1162485c4d70ab9 0x864298451b8a36 0x243e22183ca921b))) (q (q (w 0x244613d854f0ac1 0x244e0ed81dd0af9 0x245616782cb0755 0x245e26b84d30af9) (w 0x76c0ec88f71225 0x24662f8861e91ef 0xa416e85a70c09 0x135424042dd8596)) (q (w 0x247629684a09237 0x247e0ed81d90489 0x14c2485c4d11215 0x6ec2b1492188de) (w 0x13ac16c87ee9247 0xd1c419855c924b 0x10c250492789d6 0x7740ec88a69253)))) (q (q (q (w 0x24ae237848083bb 0xeb41d982d90fe1 0xdbc24e47f1922a 0x104494492d86d6) (w 0x24be237847e9253 0x24c626b84d30af5 0x24ce14e85530afd 0x15ea49ac46f1251)) (q (w 0x24de211845706d2 0x14c248dc4d11235 0x15662ac847788ee 0x5f2419c8330abd) (w 0x643154939804e 0xcc249dc013003a 0x6f4491493d869e 0x24fe13782c69247))) (q (q (w 0x1fba4a0c4190795 0x25024a1c3470696 0x135423f494185de 0x154c2be494589a2) (w 0xee41ad8414928f 0x252600e82d4882b 0x252e1a3834b0ed9 0x17b24a6c2850fe9)) (q (w 0x18fa4a7c1f703fe 0x1ca400e80130032 0x17e62fc82a892a3 0x22c63c2883f1161) (w 0x12824a9c39d0755 0x11bc25688d106da 0xbbc1e5495582ba 0xa1c2b049578162)))))) (q (q (q (q (q (w 0x1074309495987f6 0x107430b495b8846 0xe7446e495d8846 0x1d7c00e88fa91bb) (w 0x257e1f9845491f7 0x25224b0c3fb08a9 0xb1a4a4c2fb0602 0xbfc1e54963850a)) (q (w 0x1ee4176831892cb 0x1dde150877692cf 0x15ea4b4c15d02f5 0x774162496b8a96) (w 0x25b648a86e883bb 0xbda496c92d08ad 0xb643b6496f808a 0x58411f476d89d6))) (q (q (w 0x58c1214971853e 0xda41b2849c92e7 0x8ba496c92d12eb 0x58c2504977825a) (w 0x13742b142f385e6 0x105c19b841292f3 0x105e17281508827 0x234047802d00ed)) (q (w 0x25ee0898844805b 0x11aa4bec0b1048d 0x260621d897f8716 0x20a4c1c4fb0a39) (w 0x10c4084810703e2 0x41e1c58391003a 0x147a084c4fb12d5 0x30430c41f189be)))) (q (q (q (w 0x226406d89858176 0x121e243868e930f 0x119a4c4c4df1065 0xa044c4498b87c6) (w 0x263625a86a89313 0x11624c7c06301c1 0x30406f4991870e 0x265602e81171327)) (q (w 0x33a4cbc4fb0b01 0x12240a849998832 0x11c0704489806e 0x31406d499b81b6) (w 0x105e1738416933b 0x267e2ca85ff05bd 0x2686117883f02a1 0x12224d1c5010af5))) (q (q (w 0xb941da4489907e 0x11bc2548480934b 0xf9c20d8454934f 0xa1449182c69353) (w 0x26ae2a5857c9247 0x26b61e783d50759 0x26be37a84b51209 0x230a4d8c2a10e15)) (q (w 0x19407049b38502 0x119c2c489b0936b 0x26de1ee83b69363 0x15f24dcc11908cd) (w 0x84c2984825904a 0x152c16882cf1377 0x26fe210897a937b 0x42a4e0c4011229))))) (q (q (q (q (w 0xeea4e1c58303e6 0xfd44b649c585ce 0xedc4e4c6e9138f 0x68c30e49cb87ba) (w 0xa7c150829b0372 0x44c1608223058e 0xcb437e867b04fe 0x12d423f49cd8426)) (q (w 0xf0a4e7c2d10596 0x14f431686ed0852 0xa6c102870b0bde 0xb04163829f0542) (w 0xb3c19382cd04de 0x18b619686fd0cf6 0x27461cb811b08c9 0xa84162820d0cae))) (q (q (w 0xf7c31687a50e16 0x1c1c4e586f107ba 0x274e1cb84648c5b 0xf741ef81110cae) (w 0x272c378862d021e 0x137c4e743dd8da2 0x26dc4e086e88c5b 0x21c2d843dd87ba)) (q (w 0x11640818923058e 0x19ec1fd8113050e 0x21e19080050dfa 0x21a2d8c06301b1) (w 0x21e14d829f01c6 0xb3c16680b1078d 0x1cc14180fe936f 0x18742dd81a3015e)))) (q (q (q (w 0x8e429889cd0aaa 0x19ec16782cd078e 0xb4400580050dfa 0xa7c0718073865a) (w 0x1ca07fc29b0542 0x1ce14d82a1053e 0x7207fc08701fd 0xb222ddc6ff11e2)) (q (w 0x42c04085bb0b62 0xa6407f8657022e 0x1ba40438707136e 0x10641e140878226) (w 0x21e16782cd010e 0x21c07fc3a7138d 0x16c625c8482810f 0x1d4057c0af0201))) (q (q (w 0x253c10385b30b7a 0x2c00286fd0cf6 0x95411640058642 0x16002869f0203) (w 0xf8c13f82730d72 0xb1413781bb076e 0xc861d380e30582 0x20022d9c1470465)) (q (w 0x27222ddc2cf059a 0xf7408980870642 0x44c16040878da2 0x44c14382c08643) (w 0x2e42e185e88b7b 0x1bf433d877d04e2 0x1ba2004c00b0012 0x2e1f183f5076e)))))))) (q (q (q (q (q (q (q (w 0xb3c00583ab0009 0x1ae413780e30596 0xb140dd88f70012 0x98c48640058582) (w 0x1416882cf0013 0x14f438540058582 0x1637680050017 0x44c00282a10015)) (q (w 0x1bc404386ed0de2 0xe4400940058da2 0x31421b878308ca 0x10cc1c584648017) (w 0x1bfc00582c8810f 0x741c8886e8017 0x46437f80870016 0xb3c16683c68017))) (q (q (w 0x14c43148630810f 0xa8414d82390852 0x270407e80f70582 0xb3c19387c112da) (w 0x1ba419682d10596 0x112c16782cd0786 0x36c038825c864f 0xedc193432d81b2)) (q (w 0x1400586ed010e 0xb22005c6d107ba 0x2452193c01d0026 0xb941dc45c387c6) (w 0x18b4486c6f50cf7 0x170c374840d0e0e 0x16c2002c0050016 0x2e16882cb026a)))) (q (q (q (w 0x23b22d8c07101b9 0x160a2e1c2d1059a 0x111c2c149c1887a 0xee417382c8938f) (w 0xb3c05583b09397 0x96411643b18596 0x9ac1d886b9139b 0x1be21d8c0ed07ea)) (q (w 0xa8415f49cf8982 0x272c1d886e893ab 0xec61ee80050e06 0x2602135c26b01d9) (w 0x103c00989cb8232 0x1bc42c5826b0ade 0x1c0c1ee86ff0762 0x1f62135c2c9000a))) (q (q (w 0x14cc38543b1822e 0xb3c166880107bb 0x276613f885c93af 0x273435c89db8426) (w 0x275c378840d0dd2 0x1bc42cf870a939b 0xedc2c585850dd2 0x1bb416689cd0ade)) (q (w 0x1ac06b49cd8a6e 0x275c37849dd822e 0x27604e80db0232 0x22cc4ebc5bb0de1) (w 0x277c42e86e893bf 0x96435c821304de 0x1bb204ec09d07ba 0x273404e89df8a6e))))) (q (q (q (q (w 0x1438186d104d6 0xedc1ad83b8813b 0xd6e20a83b684d7 0xb1220ac2810581) (w 0x14cc38149cd840e 0x14d437c49e1800a 0x152c150877313c7 0x27438389e10e16)) (q (w 0x1636880050e06 0x15f204ec2811135 0xf8c23249e18542 0xa844cb49e586fa) (w 0x170e2e1869e93cf 0x27a610982a10481 0x152c4f5c2a10ee5 0xb3427d84a293db))) (q (q (w 0x1a7c251c15d05a2 0x128c12d869e93df 0xb9424549f18a92 0x27d621089e693e7) (w 0xb1c162828700e5 0xec40878657041a 0xe9c04380b101b2 0x27de13f822480e7)) (q (w 0x1cc4e449f98426 0x1403086d101c6 0xf8c4cc845480e7 0x1bb407f86e9076e) (w 0x195c02e80d881c7 0x324071810f022a 0x17600280730dda 0xb12039c443019d)))) (q (q (q (w 0x38e10680cf8222 0x36207fc0f712d9 0x27ee060899980c2 0x1e7e06484370f3d) (w 0x174378811913f5 0x21c3764005800a 0x27ee05880c900bb 0xc521efc3df0f99)) (q (w 0x11b23e6c39105c6 0x170c37c49fd8232 0x1e0c3e180188b87 0xc9e00c83268f87) (w 0xc9a4ffc111058d 0x1f343e143278dfe 0x32603080c90602 0x129c25e84c90b85))) (q (q (w 0x4644fd80d88603 0x75427b45c380c2 0x1f36180831c8f87 0xc0436849fb8716) (w 0x280620383e08603 0xf82501c14d091d 0xc043fb84070862 0x27ec00286ff064e)) (q (w 0xe443e643018da2 0x362180c6d10602 0x235c3768119136e 0x1418082e90592) (w 0x41c23243018b86 0x21c1f184190162 0x1ba44b681191026 0xb2446b86ed0cf6)))))) (q (q (q (q (q (w 0x170c180806d00ce 0x41e00286ff059a 0x1c1a180c43b08c9 0x170e37a88b30c5a) (w 0x170a216c42d07c1 0x31402e45c3820e 0x18b606c805d8162 0x9bc3e080ff058d)) (q (w 0x82c46b82310dda 0x19c34f86570592 0x18b4038806d00c2 0xb441658483025a) (w 0x46437484b5000a 0x3fe2e181070dea 0x1baa083c05501b1 0x1ae4316c2cb059e))) (q (q (w 0x3fe07f86e90f9b 0x160a409c3c30dd9 0xc9a1bac37306ea 0x10dc40948d78862) (w 0x204e16782cd0832 0xed207fc5c301fd 0x19c18a435586aa 0x25b603083048b87)) (q (w 0x1c0a410c2851041 0x1b424fdc0ff0a6a 0x1be407f870313e2 0x3fc38183dd13f6) (w 0x27ee3e5870a93e3 0x27bc07f825b0e05 0x1a7a4f7c6d113f6 0x27ec4f784a30f16)))) (q (q (q (w 0x273c07f87030da2 0x273e07f870313e2 0x1dca4f7c1d309ed 0x27ee38389f18a96) (w 0x162438582a113c6 0x1c0c4e7858b0da2 0x128c37c49cf81fe 0x1b4429985350e16)) (q (w 0x235a251c0ff0e06 0x101c38348d786e6 0x1ae419389bd07c2 0x1436887a30716) (w 0x1c2c251869f139e 0x1607f87030a66 0x116c23089b113f5 0x273c36880050b16))) (q (q (w 0x14d437c85330e16 0x273c46b80ff0e06 0x1482002c9cf0722 0xa042b140ff8412) (w 0xf7400289d6864f 0xf86140822287bb 0x277a230c06d0635 0x2c412043dd87ba)) (q (w 0x1b46038864e8947 0x12d447a85410df1 0x1c0c29e870b059a 0x124a1eec90d07ba) (w 0x44c33e48d7825a 0x26c617e831a921b 0x11641c383b10cad 0x1bb404380b10226))))) (q (q (q (q (w 0xf8c00286f107ba 0x195e10682c687bb 0xf8c1ee83ab0dd1 0xeaa1eec2cb059e) (w 0xf741db49bd87e6 0x1600286f11392 0x1bda1eec62d0dd1 0x151400249c9822a)) (q (w 0x18b41dc86e8939f 0x18b6002824b0d72 0xb34400853f0e15 0x273c3768005059e) (w 0x1e1a4efc6f113af 0x273c376862d136e 0x46406d49b793be 0x18b631689df139f))) (q (q (w 0x11c05e80670591 0xb2600289b70c5a 0xafa316c1710329 0x92c3e649b78412) (w 0x277e14c82be8f9b 0x1e1a4f1c0c3139d 0x1c418e49fb80e2 0x25de4bb8482940b)) (q (w 0xdc503c679139d 0x14164867f045e 0x282e01880dc9413 0x1c0a506c2e50591) (w 0x144d78a0f8a72 0x1a7a4d7ca0d0aae 0x1bd406f800b049e 0x46423282e5061e)))) (q (q (q (w 0x204c20682c9000a 0x2822005c9af0e0e 0x1ae2187c0050496 0x1bb2005c30f0016) (w 0x14fc38588010a8a 0xb3c166800b0de2 0x834161400b800a 0x140058a0e861f)) (q (w 0x2c17386788017 0x2e16480050cfe 0x281a33cc07101bd 0x1bc416480050cfe) (w 0xba4164481393ae 0x1b4406e42c99026 0x176164805d0da3 0x17435c800b07b9))) (q (q (w 0xb2613482be80bb 0x1ba400287cd00b9 0x9a4160400b8016 0xf76124822c80bb) (w 0x90a3e6c2490d75 0x74319477b8ef6 0x204e38c80190026 0x90c14d80930fe9)) (q (w 0xf1a4d7c23f12e2 0xddc4b649d78736 0xcc21bbc313063a 0x1ec24b6c353079e) (w 0x53a152c2a5054e 0xe34457414f806e 0x29405685a6915f 0x28261f98836940f))))))) (q (q (q (q (q (q (w 0x62216c4070859 0x1f5a506c38b0722 0x15823ebc54b051a 0xac2cd4a0f8516) (w 0x8941148213042e 0x23e409f459b8752 0x17a42d185d3016a 0x7042b14a118bda)) (q (w 0x7cc1bc85109427 0xa2c509822283e7 0x90c02283c686f3 0xd9417c4511816a) (w 0x285630986309427 0x1f8246ac20911a9 0x2f408f4a1787c6 0x924368411f818e))) (q (q (w 0x1bec08f4a198f9a 0x235208fc2491432 0x14e4348c6910976 0xf1208fc11f0cde) (w 0x9642a447998f32 0x1f9c299869691ab 0x47c33b81250246 0x146c16346918d22)) (q (w 0x137413785708a37 0x116429182c707c6 0x8341c381150d2f 0x286e2fa83a49433) (w 0x28762a584210af5 0x277250fc3f30efd 0x51c3684a2184aa 0x49412180b1045e)))) (q (q (q (w 0x1a4433782550246 0x122a08fc11f0cee 0xdf41bb412386b2 0x19be13f822286ef) (w 0x23fa33bc60905f1 0x10f4233469187e2 0x288e03880d891ff 0x19cc09081250cdd)) (q (w 0xdcc236411f823e 0xd9429388008243 0xbbc18c4125926e 0x186e168861a8ce7) (w 0x11c230ac2d10c29 0xb44093447185a2 0xb461b087c2824f 0x229a1b0c4ab1159))) (q (q (w 0x12ac49a47c38956 0xd561ab8354915b 0x1aea49bc4d112d9 0x964117496d84aa) (w 0x233625888cc944b 0x22c247ac4a911e9 0xff43b648b18036 0x18de26886368edb)) (q (w 0x2342481c4b51205 0x8144b148d1895a 0x289e1fe892492c7 0x249a4a1c3491285) (w 0xff44a549278692 0x28a609a87aa9297 0x28ae1f283f10661 0x1fd2405c46f1015))))) (q (q (q (q (w 0x76c12f80931252 0x90c0bd82270446 0x47c0ae82131012 0x5ec0dd82228feb) (w 0x1fd60ae82130fea 0x84c3fa8021044d 0x14c23fac235000a 0x4f41134a2d8c2a)) (q (w 0x267e08f899e945f 0x8ba518c8fd0ad5 0x122612c83b90912 0x1a9a403c807093d) (w 0x28ce36c873311a2 0x1d9249dc7431275 0x28de3728a358a7e 0x28e62f986250851))) (q (q (w 0x90a076c0ed0219 0xeaa086c0b30436 0x2532415c3fd1056 0xeb41d585610052) (w 0x95433c494d823e 0x28f60dc81409477 0x36a51fc5cf0281 0x14342524a41817e)) (q (w 0x137c3ff889a8a1b 0x30405d86448fff 0x48609084669487 0x29160ec81e30a41) (w 0x2e24d1c5271345 0x291e120823f0082 0x29262a884250af5 0xbe2525c7750af9)))) (q (q (q (w 0x109c3d84a4d8c22 0x15aa527c11f084a 0x1152279c68f09e6 0x1412528c4570692) (w 0x47c4654505823e 0x1bbe08f86ee9197 0x322cac11f0b29 0x47c2cc400d823e)) (q (w 0x169e08f85a68b33 0x168a2cec11f0b39 0x47c2f645a3823e 0x17be08f85ee8bdb) (w 0x16822f4c11f0bd1 0x47c2f245a1823e 0x68e08f81a28bcb 0x1ec23f8c11f0fe1))) (q (q (w 0x47c4a747b1823e 0xb7608f82dc929f 0xa924d7c11f135d 0x47c2cd42a5823e) (w 0x281e08f8a068b37 0x1b7208fc11f1421 0x59a508c5390a6a 0x1b92529c5a30bc2)) (q (w 0x168c2f64a55849e 0x80e10187b094af 0x175252cc5950b55 0x59252dc13f0b46) (w 0x16020b2c5e90bba 0xf4c50a4a5d884e 0x19123f8c5310fe2 0x1cdc00e80130032)))))) (q (q (q (q (q (w 0x297e2d38330942b 0xb04163829b129d 0x2586089896094c3 0x153c2a684eb0f61) (w 0x20b2531c5610ac6 0x2996252882d8256 0x88c112802714b5 0x52e0a5849294b7)) (q (w 0x14042bd83670a39 0x1ea62cc87a894cf 0x29a60d281ad0529 0x185a2fcc1a30bf1) (w 0x213a535c41f0836 0x2292536c4010156 0x13642b648a58496 0x136425e89f294df))) (q (q (w 0x90405880d694e3 0xbe2539c0550426 0x202253ac6170c16 0x2d452f4a7782ba) (w 0x27ce26c89f294f3 0x109c1a589190711 0x1e642908a490842 0x1bfc26784fb1156)) (q (w 0x246627387b08f33 0x5fa53dc4c50a91 0x10840844a7d82ba 0x2a06206871894ff) (w 0x1c64541c4c913e5 0x169c5264a858ed6 0x2a1e26c856a949b 0x6a4246814f0915)))) (q (q (q (w 0x29438c414f89b2 0x2a2e05983c49513 0x54029804f01d9 0x14402680ec951b) (w 0xe5c1084015802a 0x13c136404d8636 0x6a4107404f80a6 0x2682547c1af01db)) (q (w 0x1ea41e34a918496 0x2a5615082c49527 0x6bc3a1879d0919 0xb123cec4d90366) (w 0x2a661508a978226 0x218254dc2330d91 0xb140878a9d84aa 0x7d429d875f0542))) (q (q (w 0x9fc15f4a9f951e 0x1d7a551c1f51543 0x2a9e1508aa58a76 0x2a9c54f8aa30d91) (w 0x2a7c2a186e0953f 0x2a8e0618786953f 0x25c43d84aa980e2 0x15441a581c312ea)) (q (w 0x14844a385290a4a 0x12bc27d87731156 0x1d340fa86ff099e 0x7d44ea82a1153e) (w 0x12741e0879892eb 0x13ec3b985810a4a 0x2a7c3a681f5095e 0x2aac0fa80ce9557))))) (q (q (q (q (w 0x25d437085450e52 0x2ab60618246819f 0x7d43cc4aaf849e 0x1e6654f874d095e) (w 0x1b840678299155d 0x9bc08040cf92ea 0x30405d85fc8203 0x8bc37d818b01ae)) (q (w 0x404163810f04aa 0x113c531410183ea 0xbc41eb861d0852 0xe8c1e383c50a62) (w 0x1bfc12181630b3a 0x18940d185e908de 0x26ba0c5c4cf0bca 0x4f40c580b5047a))) (q (q (w 0x88c112829b0276 0x1bfc26782bf058e 0x1d34109897103ea 0x19ba0c5c27f153e) (w 0x62c3a1848d025a 0x1b8408086c90426 0x1d7c29e853f0e52 0x17f2067c4d9019e)) (q (w 0x912080c0bb028a 0x70c2404a638782 0x1ac3334ab1837e 0xa8429e875e9567) (w 0x12ac4f98742956b 0x2ade08b80e093e7 0x6a41088ab980d6 0x2aee3ab825b035e)))) (q (q (q (w 0x5140ca40cf819e 0x24743f34abd80ca 0x169c308491d82ba 0xce424682ec957f) (w 0x4d43a1433989b2 0x296652c80589583 0x222617a80b51111 0x6bc0d480cf041d)) (q (w 0x6a40bb820e819f 0x8bc3644ac3835e 0x14fc39486e10316 0x15d426487430a7a) (w 0x2b0c357818f031a 0x43c070418b819e 0x2b162e985e8831b 0x2b1e2a683eb0ab9))) (q (q (w 0x270626d82991381 0x2a3a564c26f0ad9 0xf2a565c0cf0996 0x43c06f4acd818a) (w 0x2b2c4ba8756959f 0x2b460c5875f12eb 0x1b82569c4191085 0x1ea2568cad10a8a)) (q (w 0xa644be4ad5814a 0x2140c78aab0f32 0x6bc0d48211041e 0x1d7c5658757019e) (w 0x21656887290316 0x1d7c04289750dc1 0x298c42140858316 0x33e0ae82a1123a))))))))) (q (q (q (q (q (q (q (q (w 0x61e024818702e5 0x13640c481830919 0xbbc026418b810a 0x61c0aa81a906c2) (w 0x1d340428189035e 0x2a3c0c58743153e 0x63e2f7863c809b 0x99421583bf0a61)) (q (w 0x1ec4161862504d2 0x1eb41e7826f0be6 0x1bfc267845908ae 0x229c27f836d03ea) (w 0x1384271831b06fa 0xb5c481875b08fe 0xbbc0d781870632 0x27cc026873706c2))) (q (q (w 0x11bc04281550312 0x1d34547818b0e86 0x30c0ba404d953e 0x61c0268acf00a2) (w 0x2a3c0c281af153e 0x27cc3a1888b010a 0x55454781890316 0x13654f874d010a)) (q (w 0x1460c481830925 0x60c02882e90671 0x2b0c0c586ae80a3 0x62418d418b8e86) (w 0x6a4108820f072e 0xd8417781af030e 0x2140aa8a9f0e9a 0x21426c80508587)))) (q (q (q (w 0x6bc0d4820f009a 0x6a40c4820e809b 0x1360268085035e 0x1460c582c30e6d) (w 0xb1a0c4c4ff0f61 0x6bc0c381f5031a 0x9fc0428185153e 0x5540fa880f0d5e)) (q (w 0x1343a184ab010a 0x60c54d8a9f0e9a 0xb1a026c085030a 0x13413780858226) (w 0x6a4107805103ea 0x6bc0768abb035e 0x6a412c8294809b 0x1463ad8a6f0366))) (q (q (w 0x1d0c26f8135134d 0x96435786c9029e 0x14412d85350e9a 0x3b62a5855e80a3) (w 0x1602028c0510a91 0x13ec29c86e10542 0x1ca421085350e9a 0x1cdc2c2875f0a6e)) (q (w 0x163c0a7c0510b16 0x60e29980510896 0x14e43a689ed0dc1 0x1cdc2c4875f0a6a) (w 0x53c3ad80510306 0x53e1db871880a3 0x454333806b01c1 0x132c3574183821e))))) (q (q (q (q (w 0xad4546418580a2 0x14e446886e0830f 0x614299875f09f6 0x13143a184c10e9a) (w 0x15a41db405180a2 0x62e14c8aac830b 0xad627184e10f61 0x2272161c1191339)) (q (w 0x1e74357433985ae 0x10ae10a8222877f 0x60223fc219047d 0xd82260c13103fe) (w 0x251a2b4c15f05ea 0x11f40bd463d853a 0xd944d183c28f33 0x17a40ad859c901f))) (q (q (w 0x25d610485229117 0x25f62a683cf0ab9 0x268e2a782790abd 0x1d324f9c3f70f61) (w 0x161c4e04a638a86 0x29be2068a869383 0x2a1e1f1826f0ae5 0x1ec2546c3ad044a)) (q (w 0x81415f4a8f8376 0x6f428e4a9b850a 0x2aae0fe87b0953f 0x1162556c4d90921) (w 0x28e255dc38307f2 0x176a561c6ff099e 0xd242914acb8bca 0xdac1b7887e959f)))) (q (q (q (w 0x21fe5538ac30e9a 0x13942ae83490a39 0x2b4626f851c9587 0x17b2565cacb02cd) (w 0x36a56bc2a3053a 0x30c08c8ad98496 0x223e447877295b7 0x3e42b8877f1501)) (q (w 0xb1415f826f01ea 0x9543c34a8189b2 0x1bec2fe4add80d6 0x2b7456fc0bb0182) (w 0x834357866704aa 0xa843ad8a810412 0x20a540cadb0dc2 0x9b41e5804f0fb2))) (q (q (w 0xcf40628119086e 0x2b6c5408729035e 0x28840b9404f8aea 0x42c2a1801503de) (w 0xcf40d981af048e 0x56061824b0682 0x15720f7c8ad13ad 0x9d452784e5159e)) (q (w 0x208437f84cf057e 0x2a062a5857d0a06 0x2a0428a898b0ab9 0x15f42ab85750b1a) (w 0x262e20c80510a96 0x262a415c39b1055 0x1b84150886b0232 0x20a4c5c04f15b6)))))) (q (q (q (q (q (w 0x6bc51080d700be 0x6bc1368255067a 0x9b62a0874c8107 0xf2c35782ef123a) (w 0x15d406281190106 0x2b6c370886b0832 0x13e4c58729009e 0x5fc099812f1195)) (q (w 0x41c37f84cf0302 0x1b2404885430e9a 0x2ab456041078412 0x15401780310302) (w 0x82408385fd01b2 0x266412786af0d92 0x2a8439b804f053a 0x1b2412786af0412))) (q (q (w 0x22ec0618737009e 0x83455980d8820f 0xa8412080b113aa 0x1b2408c827f0426) (w 0x22ee39b85fd809e 0x9c409981350ee1 0x29cc4ea81810506 0x22ec357825d0412)) (q (w 0xa8412080b50166 0x46408386e10426 0x13c36486ff099e 0x9b2083c0510e6e) (w 0xa842fe86af14ee 0x13c36485450dc2 0x13e39b81070e52 0x2a32083c36d0661)))) (q (q (q (w 0x17f610984d90736 0x1f2c1cb80e30ccd 0x1d3245dc5871382 0x14ec103898b94fa) (w 0x1b8402a806d0cce 0x266629f87910d5e 0x253441583eb10fd 0x90c14d829f0a52)) (q (w 0x57417a810d048a 0x1dac4eb853b0e9a 0x1d7c37f84cf0736 0x21fe05886af009e) (w 0x21324a6c2870ac5 0xf8c0ae8243050e 0x1c6429d83b70e9a 0x1abc4cc80b110fe))) (q (q (w 0x14fc37088bb0eb6 0x2a7439b804f0ebe 0x17f243fc7370232 0x161c53787190156) (w 0x154553898a8bfb 0x97410480e1057e 0x22ee02886e10d5e 0xde40dc89e50a45)) (q (w 0x153c44d498b8382 0x133c4c58a5b0bd2 0x29b24ccc2230dfe 0x17f43ad89c18502) (w 0x21fc29f86c90dc2 0x279639b804f0ebe 0x764020859d1331 0x1bfc15f88090482))))) (q (q (q (q (w 0x84c11180270232 0x26224ccc2810d42 0xa7c08f8a6d8da6 0x133c4c589990536) (w 0x88c01381190dfe 0x1d6c21e82810d42 0x1c6405082130bfa 0x46445d817713ca)) (q (w 0x17f43ad82810d42 0x1d7c39b853f0dc2 0x17f643f86c9009e 0x1ca239bc281136d) (w 0x13c3af85fd0a7a 0x12d425d83be809f 0x13c25380510eae 0x14425d8756877f))) (q (q (w 0x1d5a43fc04f0bfb 0x22ee0278051095e 0x275452d81b90445 0x1444120827f0166) (w 0x1d0c54187190736 0x1b2410986ff096a 0xa840288757077e 0x22ec3a685430dc2)) (q (w 0x13e027887f0d5e 0x1d3402785410e51 0x22ec3a68aa51176 0x2754564875a809f) (w 0x521dfc4d910d6 0xb143338299022e 0x1b84089804f104e 0x112c1048591077e)))) (q (q (q (w 0x1124028804f0ebe 0xef41a0833d0896 0x1abc027875f0842 0x286408b8666877f) (w 0x265c3ad8299002a 0x150c3a6804f0212 0xd0419e844b0892 0x13c3af8421077a)) (q (w 0xb141018666802b 0x43c08b836d14a2 0x1f1c04181e31002 0x2c4421876f0b02) (w 0x5437087770542 0x112437f84cf1266 0xef41a0833d0896 0xefc027875f0842))) (q (q (w 0x20e089804e802b 0x136422a8a87058d 0x27ca101c083009e 0x1f841f388230a02) (w 0x1d6c2a58281143a 0x164455082a30406 0x112c37f84cf0412 0x14449980150d92)) (q (w 0x1abc027875f0842 0xcf6103867c8407 0xefe08781170cce 0x220c1f3c525093d) (w 0x5543a6844989f6 0x13c2108aaf0a86 0xa644cb8a6290d7 0x21ae027842110d6))))))) (q (q (q (q (q (q (w 0x166413e81390445 0x126c0b385db0bca 0x1dbc2c0880103c6 0x205c15080b3016a) (w 0x1bfc26782130eee 0x4e602784211266 0x5dc09c886b0dc1 0x54364875f0406)) (q (w 0x47c5388a88802b 0x9c09a812f0e86 0x1bfc26786a10446 0x57408641398426) (w 0x4d4097874d023e 0x1a841118139004e 0x4e610986ff099e 0x13a101c7d90ccd))) (q (q (w 0x14fc00a475f921a 0x1d340df89688eef 0x115420d8aa70f62 0x15c43d683e306fe) (w 0x20c1638abb04de 0x1364267829b053e 0x13c3bb86e10dfe 0x13c1048a970412)) (q (w 0x9bc08a8a6090d7 0x8c11885a314b2 0x29f4086817b025a 0x14ec3a6815d1112) (w 0x1b8400a86ff099e 0xafa43fc04f0eee 0x82443f48bb850e 0xdfc1f487b090ff)))) (q (q (q (w 0x1bfc267845708aa 0x1ec24c5c04f1576 0xa6c4c5841f0836 0xb1c16081db040a) (w 0x1b8455d86ff099e 0x8ca4c5c04f0eee 0x23c03e8a210202 0x15c41f1845906fa)) (q (w 0x1ac041898b04de 0x1abc3338255022e 0x13426c886b1432 0x13a03ec04f0d92) (w 0x2882041c2550306 0xb1c106866715be 0x1abc041828704aa 0x1b2403e875b10fe))) (q (q (w 0xa6c14f813880fb 0x1f43bb86e1057e 0xae425187de8107 0x13c08a86670426) (w 0xefc10f825d0106 0x1abc10487770dc2 0x82433e805100fa 0x1672041c6af00fa)) (q (w 0x4343bd8101816a 0xafc0bc88088273 0x1d0c09d85ec8307 0xe8c17a8a850b46) (w 0x14ec1e283c90e9a 0x5437f84cf047a 0x89411180270106 0x1f43bb86e10426))))) (q (q (q (q (w 0x17a4102875e877f 0xa6c14f83bf0272 0x88c01386ff099e 0x1ddc3708213044a) (w 0x9fc027832100fa 0x248409f413980fa 0x168c2e9861d0746 0x133c2f685e90346)) (q (w 0x114429141a38dfe 0xefe10281c1058e 0x68c1e4c1631111 0x160c3a685930aae) (w 0xa6414d829f154e 0x542ba844b09b6 0x106c20c808302ee 0x88c1df8225004e))) (q (q (w 0x14403e81390426 0xc8402787770dc2 0x5603e827f009e 0x1f60ef81e7093d) (w 0x20e523800d0b89 0x13a09cc15d04d9 0x45410141a3908a 0x53a101c04f021e)) (q (w 0x80c22a81a307c6 0x5439480c5009e 0x11bc3fa817c829f 0x151439441a3826a) (w 0x12843a64203802a 0x8fc17782ff0a5a 0x5439481390796 0x1b8455a814f0832)))) (q (q (q (w 0x1abc00a87290406 0x80e08a89cc8273 0x9b64ec852f1035 0x16c21dfc3f30fc1) (w 0x133e09c84a384aa 0x13c267826d0d91 0x9540a98192899f 0x16c454182e70612)) (q (w 0x6a40ba83b900e2 0x15040c3804d035e 0x1c642a283cb0a7a 0x6cc0d78139099e) (w 0x106400a87290682 0x5439480c5029e 0x5425d86ae802b 0x1e72026c0510eae))) (q (q (w 0x129c13686c9096a 0x13c0288757002a 0x17f400a404d809a 0x2a0c25a8742809f) (w 0x1abc00a804d0e32 0x560288757009e 0x17b2026c36d0a41 0x146309804f8262)) (q (w 0xbe401f804502fd 0xdbc1b385208273 0xb1c1418ad6829f 0x250c2718a4e82a7) (w 0xa8c2bc85210a3e 0x23920c3c8d3053a 0x154452485310a06 0x16642f985e30132)))))) (q (q (q (q (q (w 0xb2c09c86090c22 0x203c02641a98086 0x1361e188d30352 0x3d616280f5057d) (w 0x254a0d4c28710e9 0x181419882df079e 0x5fc01d89d6835f 0x14c20d9c15f05ea)) (q (w 0xc2626b81a10bd6 0x109c1e1836d12d5 0x7be17a81ee8683 0x1582267ca130785) (w 0x116226cc3eb0a9a 0x134c52f44db9286 0x178e0ae88d1021a 0x5a2132c2650439))) (q (q (w 0x17ae0be818103b2 0x8722fec04502f9 0x60230ec141033a 0x199e012802b0412) (w 0x5a2357c54f0abd 0x28f40a0817f0336 0xaa415e46c98bd6 0x5040ce819b037e)) (q (w 0xb2c4cf419d947a 0x154c24d857c8dc3 0x9140ad8a4c8aa7 0xdac04382a1019e) (w 0x5f2043c39b078e 0x17540ae8a7d147a 0x5fa37fc5a3149a 0x267a38cc17d147a)))) (q (q (q (w 0x944cf4729869a 0x1aac29d86b48e87 0x267c3fe82f5084a 0x1d361b586ad0d3e) (w 0x1d5e2a1853f0ea5 0x1d6e26884d71095 0x253c0a9c1530589 0x14fc367475f9266)) (q (w 0x8a23bdc6b70eef 0x8723cec13504fe 0x4ec11447f58b46 0xf4c083480f84fa) (w 0x168c56b857f0b02 0x183c4a7804c820f 0x264298846f05f2 0x2c49987a10f52))) (q (q (w 0xf4c19483c30086 0xb6c1a6876b0736 0xafc2608ad68aff 0x1d7c08880f900b2) (w 0xcc430985af129e 0x5ea435c9330016 0x82402648758262 0xdb41788a5d0542)) (q (w 0xeb41a6857f10d6 0xb6c3b583c30086 0x1cf2026c39b075e 0x21ae36c857f8a7e) (w 0x1fc41398269136d 0x26417c846f0a62 0xcc430b85a70c16 0x10c1d6834d0016))))) (q (q (q (q (w 0x9a61cd83af05b6 0x21fe1b6836501fd 0x1341d683ed04d2 0x9a61cd83c30ed6) (w 0xaa40ac81e7114d 0x153c2ad894f057e 0x17ec2d380990a62 0x11bc17883310c26)) (q (w 0x21fc53a41598086 0xd941b68ad08bf7 0xbc42f1815890ff 0x21fc53a41598086) (w 0x1341f6826902b2 0x10c1d6834d0016 0xebc16d876b0786 0x18431a404d8736))) (q (q (w 0xc242f18a4c82b3 0x13542988099001a 0x13426b832b065e 0xebc1a6800b05b6) (w 0xe6c1e18043075a 0x1264298404d8ed6 0xca41e98a4905f2 0x1b24088805884d3)) (q (w 0x9a43fe82f10ebe 0x176430385d70b5e 0x2642ff86050c06 0xd34005899f05be) (w 0x267a134c3c30086 0xd3400582690166 0x1dac1cd83c30086 0xfb43fe42698cce)))) (q (q (q (w 0x238a184c34d05e2 0x4442aa819d033e 0xca402c8531040e 0xc2417c86c90c36) (w 0x2cc30180990736 0x17dc0058043133e 0x175c2ff86070bb2 0xd3416f86050b5e)) (q (w 0x67e29f86d8833b 0x672184c5a5016d 0xe6c1e1876b0cce 0x5040bd419d84d2) (w 0xafc154819b03be 0x14c42a7855b129e 0x180c2fb84710bae 0xbc404c85ff0c0a))) (q (q (w 0xd343fe899f05be 0x9d4357419b8086 0xe6c333819a8553 0x1fec4cf419b87d6) (w 0x17ec194c74302ba 0x6741f5819b0166 0xebc1a6800b04d2 0xe6c1e18043075a)) (q (w 0x234a026c04d0ed6 0x136026819b8412 0x17a2083c5a7020d 0x98c164419d90ea) (w 0xc05b42698c62 0x2c51587fd0b92 0x265a164c3e5069a 0x297a238c4491152)))))))) (q (q (q (q (q (q (q (w 0x126605483ed07fe 0x6022aac0211271 0x1262010c021004e 0x2c150858106da) (w 0xe6c1e180430126 0x1b922adc9310ed6 0xc244a745d98496 0x10c04980210613)) (q (w 0x24cc2ad85f78f52 0x134049800b1262 0x1dac1cd83c30086 0x2c05487a88bf7) (w 0xf0c02186058126 0x14c2364c76b0736 0x18523a1c4d709aa 0x12642f4813105e2))) (q (q (w 0x18c43a1817b0a62 0xa6c14f8239047a 0x3f407b839b057a 0x16742d3840107da) (w 0x10c04980a90b46 0x17ec36482090933 0xf0c3b5804d0016 0x1ea22fdc21f0736)) (q (w 0x1d7e00583c30086 0x24cc150894f01e9 0x24c2d1875f1262 0x2c2fd83ab0052) (w 0x1dac1cd83c30086 0x17a22fdc21f009a 0x9f411441f983f2 0xadc42047fb825e)))) (q (q (q (w 0xac11382290302 0x2b456a4841804a 0x41a43fc00b10eb 0xebc3fd834d1082) (w 0x253c13e89d4820f 0x21062ce85a30bd2 0x24c021800b0bed 0xa452645f79266)) (q (w 0x156c2c083ab06da 0x24c2fb82a1019e 0x17ec005804d0d8e 0x1dac1cd83c30086) (w 0x17de30182de8ab7 0x2cc3d58135133d 0xd343b583c30086 0x17ee1cd83ad075e))) (q (q (w 0x24cc40b81571081 0xe6c1e180430016 0x29405689310ed6 0x4cc2fd48418ab6) (w 0x2c3d445fb8f56 0x1d7a454c043114f 0x1dc23afc76b0736 0x1dc609a8213025e)) (q (w 0x1d7c471c21713b1 0x85c083475f8266 0x2c498875f044e 0xeb43b583c30086) (w 0x10c43a41078736 0x41c43ac00b0ebf 0x41e3b5839b0786 0x156c08388410bf5))))) (q (q (q (q (w 0x4cc3d441078016 0x6022adc0430016 0x85445480250612 0xebc021855b044e) (w 0xc263b5839b0786 0xc222adc6130c35 0xa043ac430991c6 0x66c18445fb920e)) (q (w 0x8040fc4309809a 0x76452c817c83f3 0x2c2ce85e903f2 0x80613c842a83f3) (w 0x229a215c2730581 0x1b2418448418126 0x5ec0ab85e88613 0xeb439483ae8d93))) (q (q (w 0x229e0ae89ae8e53 0x98e1e982630c41 0xf4e05681330f55 0xf4c1cd8a290e51) (w 0x9c44a786c89153 0x1b26109822304fa 0x22a203dc1e500f5 0x2d4059800b0156)) (q (w 0x22a624c83aa83cb 0x39452c81110205 0x267c18f83230dfe 0x172c1cd84990756) (w 0x2c05a80b30b3a 0xf6407882bc8b97 0x229c08885290472 0xaf61d8866a81e3)))) (q (q (q (w 0x6fc2e546ff8162 0x5ec3a185e906a2 0x8e414f829b133e 0x126407a83ab047a) (w 0x2d4059859d0736 0x1dac1cd83c30016 0x1dac0f2804d0412 0x3c211cc1070612)) (q (w 0x5ec2698a590262 0x5744688a7d0bc6 0x2c05980b5149a 0xf0c0f2804d0752) (w 0xb64184876b0736 0xa6c0ce40f18472 0x67607a823d053e 0x8e42ce80f10656))) (q (q (w 0x2cc05a81e5009a 0x22a400583090ed6 0xf0c08381e5009a 0x2c184876b0736) (w 0x79402680a90412 0x253a026c3090ed6 0xfc2fe40f1842a 0x10401d817c820f)) (q (w 0xafa083c107078e 0x2b5c13f89d901e2 0x189422684290c26 0xd3431b85f30a46) (w 0xeb41d789ad0ff6 0x3c6104814f0336 0x7961a3834f0a45 0x2ac07842398ffa)))))) (q (q (q (q (q (w 0x3c6026800b0736 0xb6c49b82170b4d 0xeb41d78649044e 0xdac5494309826a) (w 0x89c18482db042e 0x4d4005839b075e 0x3c409a81070156 0x26a184c04d0736)) (q (w 0x15dc516409b8166 0xd46121824102ba 0x2942d1859d0d91 0x144407881350f56) (w 0xc2410983d30e86 0x3fa078c00b0736 0x22da184c36706de 0xf1a078c0f10736))) (q (q (w 0x170405b84290aa6 0x17842f585f30c4a 0xf4e0be800b0c26 0x9841e9844f0581) (w 0xac012821d04ca 0x17c42ff82df0006 0xd344d6800b0c26 0x9861cd83ad075e)) (q (w 0xac01285df0bd5 0x26405b87a90b8a 0xdac1b783c7093a 0xebc296800b04c2) (w 0x175430e40998736 0x1c00081070bee 0xeb41d7834d0132 0x66c078804d0736)))) (q (q (q (w 0xc241a68a388133 0x4440a942618016 0x2b5c4a34153840e 0xf1c0ff894f0936) (w 0x2dc2f5818102fa 0x1784001802b004a 0x184c2f985c10ffa 0x1d0c0058261084e)) (q (w 0xd3402689ad0132 0x2de1cd83ad075e 0x98616f86030ba9 0xf1c01d80410e32) (w 0x1ff401dc00106d6 0xd3405b80018002 0x1d0c1d683af135a 0x3c4026800b0736))) (q (q (w 0x82434b40998132 0x2664298098816f 0x3f607e80f7058d 0x6cc4cf43d38412) (w 0x14fc051853b0dba 0x35a0d9c0290016 0x464061822f11d2 0x1266373873d0496)) (q (w 0x82424c81e50365 0xe6c1e983ab0ef6 0x8400582388367 0x79407e83aa83cb) (w 0x2c3fe40fd8412 0x41a1e9c0290473 0x2543fa822f025a 0x2c0d087430496))))) (q (q (q (q (w 0xe6c0cd80fc8343 0x3f60d98427084a 0x1b9439d85d913c5 0x3f402641b38d9a) (w 0x1dea07ec09901e2 0x8240f244998842 0x107c1cd81a103cb 0x7922a9c0290836)) (q (w 0x106c20f85530dbe 0x154e1fa83aa83cb 0x3f424c839b03ca 0x266078804d0132) (w 0x28e207ec0f90589 0x23620f2c3090336 0x199c2d344998166 0x245c21380010662))) (q (q (w 0x7960f282a10932 0x169c015802502f9 0x26b40f24577821a 0xe6c1d683af069a) (w 0xc2451c41e58016 0x3d22e5c7590b8b 0xfc38c45d58412 0xf1a2f5c15b0bbf)) (q (w 0x166405a815b0bbe 0x57417c45d18ba2 0x17ac2bb86070bbf 0x6bc16f85d70bfe) (w 0xa40058323065e 0x24c05a899e835f 0xe6c19181af078e 0xa4078804d0016)))) (q (q (q (w 0x4342ef83c6835f 0x174430680070166 0x6bc21486250c4e 0x3c4026800b0736) (w 0x24c4cf41af8052 0xc7c1b5803b078e 0x2c1cd8029035e 0x134078809903ca)) (q (w 0x66c1ff8a388077 0xe6c00583ab079e 0xee026803b0612 0x21e1508499010d) (w 0x7940d7c2a10ba9 0x13407880990076 0x6d600a81b48077 0x1fda0f2c0150b51))) (q (q (w 0x543fc4309802a 0x4e00a80128647 0x7200cc0150031 0x544a4401d802a) (w 0x32600a80c88b53 0x29922eac0151419 0x5441645d7802a 0xcc41a38458802b)) (q (w 0xa400585a70226 0x116415d81388bbf 0x41e38245068e 0x18242ef80b502b6) (w 0x2c078839b0ba2 0x13420d841f0132 0xaee01483a90076 0x19dc093862f0a61))))))) (q (q (q (q (q (q (w 0x25424c83c70536 0xe6c15d80070166 0x108420f85570132 0x49e026803b0836) (w 0x18c416282370a61 0x154a004c009129e 0xec0cd839b024e 0x29840048576824f)) (q (w 0x28ac30980010c36 0xeb41d7844f07e2 0x3c41cd819b024e 0x107c2ab80990016) (w 0xec026841b0842 0x11641a3899e8013 0x15541fa81130756 0xfc419441278016))) (q (q (w 0x222409383ad075e 0xec004815d021a 0x26005839b0132 0x50204cc90b0eb1) (w 0x68436f41278382 0xbe41e341a18d8e 0x8de05d86348383 0x4c32342bb81b6)) (q (w 0x154e08984588653 0x107c1e98555868e 0x26402685778836 0xe6c4de83f30012) (w 0xd3c000899e8133 0x6841d584d90ac6 0x28c0548401050e 0x2c078804d0736)))) (q (q (q (w 0x1b64125822c8343 0x3d411e817a8bd7 0xf1c2e7894f024e 0x14441b585950b46) (w 0x158c31285290852 0xa1c2e884d90ac2 0x28c05484011222 0x2c078804d0736)) (q (w 0x2660cd81a10132 0x6822e8c4010755 0x171204cc099035e 0xa7c2f641a18016) (w 0x26604c88808bef 0xd1c05180010bbd 0xfd422c83ad0756 0x2c078839b0226))) (q (q (w 0x13420d841f0eb2 0x600480990076 0x2646388870ac5 0x17a201dc00b1471) (w 0x167407a817b03be 0x11f4276810703f2 0xeac2b180a30152 0x100414389111102)) (q (w 0x66c000800b0736 0x2cc2f181c08133 0x76c2f641c1800e 0x86412281310272) (w 0x56c0838569078e 0x7042ce80b50a22 0x106c53586130c16 0x9a429841c1883e))))) (q (q (q (q (w 0x2541048a7508de 0x184c42085df078e 0x9cc02e41f98016 0x994215405d8c62) (w 0x44c02e85310bce 0x7e4003810708f2 0xb6c16c8a6b0c26 0x3c41cd83ad0756)) (q (w 0x107c04c80010016 0xfd4026841b0842 0xb6c16c81c080bb 0x2c026839b0756) (w 0x1761fa805d0002 0x13d20e0c099146d 0x1e4c231856b0722 0x30c36841f98b0e))) (q (q (w 0x1902132c6e70496 0x9a62ea8013003a 0x14fc08c87cb1302 0x161c0fc8407081e) (w 0x13420c886b04ca 0x704000805d08e6 0x25d2078c0f10ef6 0x16741c4810708fa)) (q (w 0x185c16d80a302a6 0x109c2f8861f0c26 0x2c21283ab05b2 0x41cd83ad01e2) (w 0x8ba0a9c04d00ba 0x3f415f41c18252 0x2c0268209030e 0x193c42b41878002)))) (q (q (q (w 0x61c0a942658496 0x17401d40f181e2 0x41cd83ab05b2 0x18d201dc04d06d6) (w 0x17540098153803a 0x2afa0c3c3910716 0x18d409c815b0122 0x1b442c8a7d02fe)) (q (w 0xc5402a806100ce 0xdac01d83cd030e 0x3c4005804d05de 0xe6c1d582db05ae) (w 0x17404c873b0002 0x1674103819c8077 0xf1c05980b50dfe 0xeb41d582db0076))) (q (q (w 0x3c4000800b0736 0xffc2e5403b8132 0x2c026803b079e 0x13201dc05d0132) (w 0xe6c1d582d90342 0x13a030c05d0002 0x5742b4817b0b46 0x26629d8732809f)) (q (w 0x3d414f829b009e 0x1cf4051800b0412 0xb6c1d680f100ba 0x4e6000839b0756) (w 0x6761c8838b11f5 0x3fa0d0c58708cd 0x14ec27c84cd06ee 0x82407a82990b06)))))) (q (q (q (q (q (w 0xdde2c381770a8e 0x154260888b02fd 0x103c47d82fd062a 0x13c3a9819d08ca) (w 0x82407a829f0536 0x1841e683770232 0x13420c800b077a 0xb5c01d80f108e6)) (q (w 0x4e400083ab05b6 0xee1cd83ad0146 0x1a3a027c3ff0b89 0x2c027406186b2) (w 0x13401d83cf00ba 0xb6453c80868077 0x1094000800b05b6 0xa8424c804d084e))) (q (q (w 0xeba000c0f10076 0x3c401d8001035e 0x1672000c19b0736 0xf1c05480a305ea) (w 0xe6c51383ad0c2e 0x13617783c68077 0x1442004c4df0011 0x2d41e3404f8426)) (q (w 0x21e0278a0680bb 0x3c616586910ff9 0x4e600e80190651 0x51c119826f0c95) (w 0x4c00e8618833b 0x21a1bbc5d5035f 0x2d448f40878736 0xa7c24c82c50b3a)))) (q (q (q (w 0x244449185ec8857 0x1a742e2c42b0983 0x11f409f45cb8d66 0x29ac11183790ba6) (w 0x158c2b0834f0a52 0x178e359869b0502 0x130416381db0581 0x1b942fec2810bcf)) (q (w 0x130436646078d6e 0x245430380870856 0x1dfc1cd83ab0052 0xcc4309853f0983) (w 0x107c1a3845114d6 0xe6c1d589150836 0x1adc19386e488a3 0x158c15c87748c0f))) (q (q (w 0x44c2e5460d9056 0x106c20f8a6b0c26 0x92c2e5c5550052 0xe6c1d5891504aa) (w 0x429f85ca8c3b 0x1dfc1cd83ab122a 0x189608985c48b97 0xeac014800901e1)) (q (w 0x44c372877f0736 0x7bc05185a68c4f 0xf1c17783170ea2 0x19ac0358a210162) (w 0x17141be838701e2 0xa416b891508b2 0x44c3bf839b0756 0x29ac19886130c4e))))) (q (q (q (w 0x172c48a841b083e 0x1b940ce86da81e3 0xeac1a7860c8b8b 0x1324247460d8736) (w 0x1834313c747028e 0x43c51d80b10b8a 0x3c416c834708b2 0x172c1cd83ab05ae)) (q (w 0x14a411140f18a7e 0x3c422885528b97 0x1dfc000861c81e3 0x184c08984c088a3) (w 0x106c20f8a6b0662 0xeac2aa8451122a 0x1892228c0f10736 0x106c20f8a6b0c26))) (q (q (w 0x6743a444c18052 0x245430e84c105b2 0x1ad41cd83ab05ae 0x24f4193419d8eca) (w 0x1b9c0ce86cf010e 0x1dfc00084510eca 0x106c48a839b0756 0x22b42ef419d883e)) (q (w 0x150c3a980a30076 0x3c435a87cd0e92 0x1dfc000824b146e 0x106c48a839b0756) (w 0xee0ce8235083e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(2,1491011),(4,6789217039384125939804),(5,67),(6,1805979735667294212),(9,119860593524869),(10,1040433780048076967),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,468400752277233669),(22,62871669684270893737582734),(29,343034702195593828482695167826241998479445),(38,109407246106646),(39,391858251249393671),(40,17614319690372888063741565640026431525),(46,391858252256043015),(48,9445872506752445677777),(57,14430101639),(61,1216014784571498502),(62,468430992672546863),(65,212945636320753039272520499204),(66,6510051376),(67,123615875171906914477318165),(76,140202765762656),(77,26297162090371741957390355),(78,68727664844853),(87,5598172856964450364400384191070212),(91,9334520928989962641440),(100,125909182636167),(103,4685941425714160394281),(113,507921),(118,69827377856572),(120,347129888673487438184424568992023779663957),(122,4161142805),(126,51131451940912),(127,60480119504937),(128,119989097627488584571437060),(131,3837314625581896466439),(132,69827377815646),(134,47832447107091),(143,1182075622925584638699248678375628351238979588),(144,1153045214430617760),(145,1044961021658767556),(146,4685909891720273322016),(147,10773389486384832880644),(156,981897982156111924),(159,10773348923201055662084),(160,10773348927599370608644),(165,8707908163811694452869),(167,57180980633648),(168,1026915284316102788),(169,76170370343991457789018236),(172,1134987379641188476),(178,262460819745340580137078677510),(179,10847144907794660253702),(180,10847144912193109417990),(183,7010591510957722353799),(185,1035923583082487942),(186,1035927981531652230),(193,2287666511357753499685),(194,141304224456893),(195,1135030815786934396),(196,2251609940426824538008949281472556),(197,101167352037439),(198,12349145121),(199,1652879341253935148),(205,7181500457),(206,343034868349093301597179280802124533522517),(207,140202765713462),(208,9408979012007554154656),(209,262474724200294771623815618598),(212,8389607509),(215,8043708269822064246824),(217,1134975282261180468),(218,102266259734690),(224,12349513891),(238,3837386693622704234528),(240,30239925592079),(242,9298280535363058737288),(247,4464575992130507022343),(248,563010433540988976),(249,16040902799),(252,77078356079878331919204533),(256,68723436593188),(257,53330475032593),(270,14905230450026009223186),(283,1134990128218931324),(284,32040223973969267557703684),(304,1319609671501783044),(305,15053110685878018875453),(306,1026921332502495392),(308,68010121075104613951520822),(309,1745101),(310,6510256181),(338,2576128490155799620174094440783916),(340,8389492795),(346,269902968825080357342314709038),(349,9297987763450974077052),(350,138548532445200),(353,15101255864),(356,17614299425298978765985462970919084038),(360,16913375373),(361,887298196832829572),(362,896305396087570564),(366,3099395315889445421062),(367,1459221259950268420),(368,14765695181),(374,1026937276964839556),(377,3837386691974577709063),(379,1468220762757849094),(380,1468229558850871302),(384,1013430876397756576),(386,1035945575865442438),(388,1135034664815788228),(391,34088887255057),(395,8523332619641111781512),(400,6510067772),(401,1139514621721690274),(403,68726725247029),(404,65894058146388948185825332),(406,1116992775226917014),(408,15053020595190753755202),(410,923326993851793540),(412,14294949957),(413,932334193106534532),(414,29139809861649),(415,986377388634980484),(416,572025877991931983),(417,119860593524899),(424,8275537585286510760625446454632470),(426,14295900365),(429,138553499271381),(432,544992186539229222),(442,1153061706366836926),(443,68010121075104613951406120),(444,563000534513369133),(466,14757800630218742456338),(472,1228945),(479,572025878663045180),(484,468430991934283783),(489,32040223973969267557703701),(494,103366375415977),(495,1153045214363123867),(496,68723033915428),(499,554003234286264358),(521,138553499295956),(522,68723637919776),(523,959375034069352613),(533,119989097627488586182164484),(534,1139534415481462938),(548,572014334193680422),(560,127557309087889),(568,55617339886213689806479454),(571,4501496501875354517541),(575,34088820334630),(579,77380587575318783771377861),(580,1121524414615560360),(588,47832917008403),(593,12148088982),(615,98531217857769513719308294),(620,68725584339004),(621,31435797989182994966487072),(631,13429788191944442740780),(633,1153060607593382061),(634,130307430383788),(635,138554371571884),(642,314470321470415540720478142508),(644,13503584176538181550126),(646,9408884439712303276198),(648,391858251249369095),(653,490945691871838240),(681,6510313552),(684,37782953708079925550268453),(685,262474119626695511910847709250),(692,4464575992130506661895),(699,262473515053087226855609114645),(703,123157584265312),(714,1751936540138848260),(715,53332018872340),(716,1769950938648330244),(717,230282539526695494737429979142),(718,1787965337157812228),(719,572010484829167686),(720,1751958533056086060),(721,1823994134176776196),(722,3318039),(723,1842008532686258180),(724,8043748802220791185540),(726,3318025),(727,3350793),(728,12349415574),(729,1031427681110368425),(730,3350797),(733,69825498636355),(734,8389402686),(735,3350805),(737,114362498449541),(738,5111652548232923948262688092291126),(739,572023680042401840),(740,3350807),(741,67623992074276),(742,3350811),(744,68725181661252),(745,3252517),(746,123709689569415),(747,71939646596761015184359593),(748,1135008823070654518),(750,3252519),(751,2150175606163313045100183299440646),(753,2810138926234979678617497544288312538438107140),(754,1769972931565568044),(755,14905532219791029796896),(756,1783483730447679532),(757,1008909682771492918),(758,1819512527466643500),(759,1842030525603495980),(760,14352044320389790793794),(761,14499618272979467206722),(762,14794766178158820032578),(763,14905446627756328017964),(764,38085074311363111413989420),(765,16912310325),(766,14905532219791029739552),(768,3252549),(769,3318085),(770,382835656684118022),(771,9297978767245090455606),(773,3252551),(775,3318087),(777,14942340130748496445506),(778,224307217989731),(779,14610298737421724516418),(780,756685010740740136),(781,222108194734179),(784,15053110685878018850874),(785,3187039),(787,9298041818193723359332),(788,3318111),(789,1026900988382969956),(790,70126220762173494038659208),(793,954843394345042004),(794,1134987379439861884),(795,307042076661112988414421516332),(797,1143994578694602878),(798,8523726907),(799,963850593599782998),(800,819735405523927094),(801,1035908187637710950),(802,1008886589873487968),(803,810728206269186100),(804,3984965149811403989012),(806,3837377668281373466665),(807,1026921882258309257),(811,4026794001),(812,1117012568181407864),(823,3557179428),(825,127556503273543),(828,101166412464278),(829,1876181),(830,3557163040),(832,1116993323036344440),(839,1153060608130384076),(840,53332018831392),(848,32989040254996),(855,68726724984891),(861,125906430894249),(872,125356675080342),(873,1744965),(880,3689691126247949647876),(885,46734747664437),(887,17282012711237326575327518455906025508),(889,1035926878865449012),(891,4161011729),(893,101167217844357),(896,1026919679208005684),(898,1116972980930379896),(900,1144039658134380649),(902,1026920778719633462),(916,247613700556306142509884555268),(923,68723637919785),(929,7181320242),(934,27915816387678502903046106119630110724),(939,12281954406),(941,8389484597),(943,25692293401736602496196629),(947,1035927977974374454),(948,69827377741886),(949,51682885672982),(950,68726255427661),(951,69825297276990),(952,172881056005563541084963187352185109266436),(953,69827176489022),(955,100617394569268),(956,1013432525396541492),(958,34088551882774),(959,50583374045204),(960,116558367064148),(961,123709488226454),(962,1745029),(963,123707407384712),(964,495453140528439366),(965,140754199969961),(966,17181909161),(967,101716973256744),(968,15100723336),(969,9408979012007419617453),(970,118209580613684),(971,544996034964226096),(972,32947065962167475334619174),(973,101712879058984),(974,55528894308372),(975,15101255815),(976,69827176415287),(977,140754199945385),(978,1148557008301686972),(979,8412724170455587283040),(981,30240126828564),(982,76471494534824703021154336),(983,16711139414),(984,262470492037476332793191841836),(985,1135032458745421929),(986,963872030854643752),(987,101708449873960),(988,127557107761288),(989,101712006660136),(990,1044936279962443912),(991,1153060605445120093),(992,47834460618772),(993,544996034964398118),(994,123709488152726),(995,69825498669118),(996,46733808001044),(997,140754602959056),(998,125906363785385),(999,10134519894),(1000,14429905059),(1001,1143997327339405366),(1002,68726255484988),(1003,69827377766453),(1004,10738647185),(1005,4026867744),(1006,68723033841696),(1007,101165808402577),(1008,69827377725500),(1009,1121512867863625780),(1010,136901613240372),(1011,69822679760934),(1012,454896551270432809),(1013,10067443745),(1014,32989040255012),(1015,3984965149814021595204),(1016,772470550095933517331647990608296416822087462681416089604),(1017,127558718496932),(1021,29140078370836),(1022,262473514794756239832709087236),(1023,563007134804443172),(1024,572010484829143110),(1025,1139538264443166916),(1026,12349513789),(1027,4058752127206357917734),(1028,34088551882790),(1029,3837386693623106936873),(1030,8707908163804714410066),(1031,55528894341140),(1032,454892702644117542),(1033,981901280825409620),(1034,69827377856604),(1035,69822679785510),(1036,50583239802933),(1037,53332018872373),(1038,1026920778988101686),(1039,68723033899040),(1040,8389607469),(1041,68727664451629),(1042,4686036011750017957937),(1043,53332622442513),(1044,68727664844892),(1045,563017029469773901),(1047,127558717317157),(1048,67623992074260),(1049,4612172464368527114300),(1050,68725651431484),(1051,563000536661000252),(1052,9482747975546707083364),(1053,53332018757652),(1054,55528894308390),(1055,12349513901),(1057,572008833883758630),(1058,53332622876704),(1059,108308070047826),(1060,1744989),(1061,68727664902197),(1062,68725651243059),(1063,563000534983155732),(1064,9371909852130196578344),(1065,53332153114644),(1066,53332153114677),(1067,101167351988360),(1069,12349259921),(1070,46733271146546),(1071,68725181423666),(1072,12349415584),(1073,16711491744),(1074,32988100558865),(1075,53332488618001),(1076,6510313489),(1077,123153758814262),(1078,572025878663061559),(1079,1013430876867526816),(1080,14765695045),(1081,130299510718512),(1082,3136266277794537988117),(1083,68727664713781),(1084,486445941139071012),(1085,824257697989820468),(1086,495453140528291910),(1087,3136189716049103593478),(1088,68725315903508),(1089,69827176489054),(1090,68725181661204),(1093,17613609726801645310645872814238875652),(1094,101167217770629),(1095,4685968447862754295870),(1096,1153045214430601376),(1097,1153060607928934560),(1098,140754468438125),(1099,1153045214095081632),(1100,12349341829),(1101,68727664844860),(1102,14295793757),(1103,846777897163235461),(1104,1035944471051493460),(1105,138551150108844),(1106,125906363785349),(1109,572016533284118576),(1111,1071978770998018193),(1112,959367887847751827),(1113,16980386005),(1114,1153045214430232671),(1115,68725181661237),(1116,14295310469),(1117,8389115952),(1118,138550679412790),(1119,138553900974141),(1120,69825901404198),(1121,563005482785480745),(1122,69825297080375),(1123,4612172464368527310884),(1124,382843355748802580),(1125,2150190453584585897409895756611588),(1126,572013784303329321),(1127,15053020599039849799746),(1128,495452590638030889),(1129,7181500464),(1130,140754200363189),(1131,1062977070777794597),(1133,136354743525417),(1134,53332421550148),(1135,69825498669088),(1136,572010485097603104),(1139,9445872501801958047811),(1141,7674777876553801015436),(1142,3837386691973973729321),(1143,3837386693623241170985),(1144,16980287693),(1145,1117015317564457080),(1146,69825901404230),(1147,69822679752751),(1148,247725470047715335),(1149,1144034165945630846),(1150,121501739794452),(1151,1153061707440685216),(1152,7181500496),(1153,563016480653590596),(1154,138553766772803),(1156,69827377799228),(1157,8389484636),(1158,6509994032),(1159,118211393142934),(1160,8389361723),(1161,69827176046639),(1162,6174711875),(1164,2535571103424878000936832075251758),(1165,58830852235300),(1166,4685941425713019543593),(1167,30239858483222),(1169,68725651120160),(1170,4612154448320146350157),(1171,563007134804615245),(1172,468430992672219143),(1173,486445941273698340),(1174,3837386691975785865248),(1175,486445941273698372),(1176,8523702366),(1178,468430992873545735),(1181,1026940575633997924),(1183,12683968544),(1184,118207567093831),(1186,58830852235332),(1187,69826370846779),(1189,68725181653069),(1190,8389492828),(1191,1819512527466668073),(1192,981902380337037398),(1194,463926292258414633),(1195,122060219670551),(1196,8389607521),(1197,122408425186410819356295234),(1198,119688342092277903713206338),(1199,563003286044188704),(1200,8389402718),(1201,8388976672),(1202,127008492937366),(1203,8560316187477793636484),(1204,3837386668332997222436),(1205,69827377872990),(1206,15369412777),(1207,1468220762757849127),(1208,56628540227631),(1209,463901001544548359),(1210,59380607877161),(1211,6789217027839052496964),(1212,130300517253180),(1213,6510329941),(1214,68726725271643),(1215,1153045214564835488),(1216,140752589545632),(1217,572016533284118608),(1218,92369111253032),(1219,101166345355304),(1220,563007134804508725),(1222,1026913082138239016),(1223,101165808361605),(1224,53332488224785),(1225,101165808287879),(1226,12349218951),(1227,69825901346878),(1229,12349341831),(1230,14429913248),(1231,30225949706249592599789572),(1232,1026921882258309252),(1233,68726724976693),(1234,15369732309),(1235,59380540940324),(1236,563003285842878496),(1237,69827377872958),(1238,52232909922324),(1240,1044962121103302792),(1241,68726255165481),(1242,101166412464261),(1243,4161241129),(1244,140752589668572),(1245,549493036112338997),(1247,69825498636373),(1248,8389304373),(1249,77380661294717441678770326),(1250,14765695109),(1251,1153061708312993982),(1252,6510067729),(1253,17181712591),(1254,34087612186641),(1255,15101001878),(1256,123709958094993),(1257,1013431976714305681),(1258,69823015346224),(1259,47834460635158),(1260,5704687666),(1261,5704704053),(1262,101166412382353),(1263,12818284592),(1264,69827176546359),(1265,15101001911),(1267,69825901346871),(1268,69822679785494),(1269,69827176489015),(1270,69827377815607),(1271,138554371571901),(1272,69827377815614),(1274,572013784035156023),(1275,3557179412),(1276,3691421716),(1277,123707407540374),(1278,140752589652176),(1279,4026925073),(1280,1139534415682822298),(1281,1044961020786155653),(1282,127557309071529),(1283,15089819494550180372486),(1284,563003285440069692),(1285,108314244595845),(1287,563017029805056045),(1288,16710942774),(1290,1008926177124515936),(1291,121504558719036),(1292,139095201030161),(1293,2150158273189152981948456065581074),(1295,563003285574426644),(1296,99517144940689),(1297,11342708886),(1298,16711590052),(1300,454893802491289620),(1301,123314344747336099095494722),(1303,454892702778163205),(1304,9445872506193092165652),(1305,69521499588933697965695072),(1306,138550747054204),(1308,311992929976338370547801489474),(1309,99517145022614),(1311,14315123789751604518916),(1312,118209849327763),(1313,123155436830816),(1314,57179973738535),(1315,10256777048639016419346),(1316,69826371084375),(1317,572017629976780822),(1318,30830486412040401280090116),(1319,2576128491667288936085707345477676),(1320,53332622811168),(1321,252559716987521837668862312452),(1322,1135008822265348150),(1323,262463237744553761983627837444),(1324,2435051291319650533380),(1325,2028404386586195586886435954900998),(1326,572017631654699070),(1327,262470492037476332790507159556),(1328,14905446626106859135008),(1331,572024230133956687),(1332,12685050031),(1333,119687567288493311217205314),(1334,959335447086800949),(1338,262474119257666047147430658054),(1339,463904850171043881),(1341,140754200338616),(1342,3837386668332997222408),(1343,572025879065796695),(1349,423386199232012307),(1351,2150158270771006118243477641109550),(1352,1026921332502495364),(1354,69822679744544),(1355,6510067760),(1356,69825498374192),(1357,8389115949),(1358,12148088992),(1359,495453138984509485),(1361,123707407655048),(1364,123707407655081),(1365,262470492037476332793191866412),(1367,104465886945446),(1368,468429893160902701),(1371,12349218952),(1372,12349415569),(1373,6510190624),(1374,8560118012049813192837),(1377,563017031013433421),(1378,1319612968828518444),(1379,68726725238869),(1381,262474118076930293647676858374),(1382,14899929286),(1385,1004372540053184550),(1387,1819524075560099884),(1388,100617461956758),(1389,15100993717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f44ee81150cd9 0x3c43b286cf0186 0xa401d85e3033a 0xe6c1d589150efe) (w 0xd3c19344518002 0x11443b286cf0c26 0xec2f1824f01e2 0xeac48a8029033a)) (q (w 0xe6c20f841b0efe 0x242e2403b8002 0xeac16b80010d3a 0x273c35340f18736) (w 0x43c51d419d8002 0x168c2f3819d08a3 0x2c404980b5050e 0xeac014836b078e))) (q (q (w 0x13620cec77f0736 0x674260ca39050e 0x3c6002803b01e2 0x1acc0cec11910c1) (w 0x67439d45558002 0xec00080f10d66 0xeac1a7894c81e3 0xb5c31385c58736)) (q (w 0x178e1cd83ab05b2 0x3c42f185c50d65 0xec432840f18002 0xa1c2d185e70222) (w 0xf1c0588093016a 0xeac014800106d6 0x954260877f0736 0x1401d80010f6e)))) (q (q (q (w 0x178e2e280f1043e 0x1aca2fec4bf091d 0x407885e304aa 0x4c00c815281e3) (w 0x127425f86dc82a7 0x1b6c1b5836f0926 0x88c096847d1472 0x158426c85290a4a)) (q (w 0x1adc303828109ba 0x1401d80010d3a 0xe6c07883ab05ae 0x88c23e8a5a897f) (w 0x84c193828106f2 0xeac1d680a5009e 0x1ac06c44d98736 0x168c2f381110ca6))) (q (q (w 0x24c05a8119050e 0xe6c1b583c70162 0x1b0426080010d36 0xec00084bf09b2) (w 0xeb41d58029000a 0xee2e280f10736 0x88c52d81b9057d 0x13060588a22897f)) (q (w 0x1366138827d0bd9 0xeb401d80ab0d99 0x1ad201dc39b01e2 0xec00080f18a7e) (w 0xec12580088b8b 0x2429f87488013 0x2601d85c50f9a 0x1f522e2c5cb0ac1))))) (q (q (q (q (w 0x243bb45cb850e 0x98409f40098076 0x158429483790446 0x241938281069e) (w 0x1dfc1d580290b96 0xec51a80010736 0x120427185e88013 0x8bc191812d03ae)) (q (w 0x14c42ce8219045a 0xee1cd846f03de 0x2ac416381b90ddd 0x144429682190f62) (w 0x44c051842b0bbe 0x1dfc01480010d3a 0xb64535841b083e 0x75e005839b0756))) (q (q (w 0xbbc17a83170db9 0x28841c3865484c3 0xdf413083c70162 0x44c05184590bbe) (w 0x1dfc1d582d700e2 0x1bbc16342618736 0x8b4117826f025a 0x177c288852d0432)) (q (w 0xa408980a30856 0x29ac20d841f0efe 0x2c1cd83ab05b2 0x107c0eb825504c2) (w 0xd1c3fe41d78836 0xeaa130c11308b2 0x75c3bf839b0aee 0x1f2c4c0837683af)))) (q (q (q (w 0xdde203840f0232 0x1ad4353858703f2 0x75c00484190002 0x2c402683148857) (w 0x21840fc80dd08ba 0xe6c43586e700e2 0x197a0fcc25505ae 0x1176510814f041a)) (q (w 0x1174288c2550339 0x172e4fd873c8aef 0xdac1e380b10aed 0x5428645778736) (w 0x8b441f82910646 0x1a1c17787330986 0x2c34380a30076 0x5612a819d04aa))) (q (q (w 0x22201dc19d0e79 0x83403d82c701f6 0x2884087865f0dee 0x16ac02d85111476) (w 0x2d42ce85950b72 0x541e380b10126 0xec00580010736 0x7e42bb8a3907ae)) (q (w 0x75c00580090832 0xb6416d842b04aa 0x120a00ac77f08e6 0x541d5403b88de) (w 0x1aec36d40158736 0x87c000869d0f6e 0x1d3402e899e80b7 0x4741cb846a80bb)))))) (q (q (q (q (q (w 0xd3c291820d0ca2 0x2c20c805d068e 0x7cc085405d8b0e 0x6d429d82ad0b06) (w 0x22615989c280f7 0x17207dc2b30b05 0xe6c35a86a70146 0x1cc202ec0290002)) (q (w 0x17412a896d033a 0x5402d83ad0756 0x56004839b03ae 0x3c40b582af155d) (w 0x411681c10646 0x5600480150496 0x16e0588673078d 0xc5a02ec26d0d6d))) (q (q (w 0xdf41e386c505de 0x116403880b503de 0x44c051869b0bbe 0x416c8331010e) (w 0xeb41d582d7000a 0x106c20f839b002a 0x21c13686c2810f 0x98202ec01500ba)) (q (w 0x106c02e84730052 0xeb41d58005083e 0x304194405d8736 0x288c44984070176) (w 0x161c08c898108ce 0x2ac20c869b0d82 0x541d680090002 0x160a004c05d0736)))) (q (q (q (w 0x22403d405d89f2 0x21e05586ce80f7 0x241cd8015075a 0x1dfc05580150eee) (w 0x117200ac3f50013 0x435389d70162 0x22419140f186d6 0x161c3c9807a8113)) (q (w 0x22203dc6710d66 0x15542c387a50382 0xf1c058807b04aa 0x420c839b06d6) (w 0xffc51c80f10232 0x241e783e30802 0x1212044c005002a 0x14fc04440f189be))) (q (q (w 0x75e20080088113 0x22400483f50d81 0x7ce1e78a3883df 0x1b340f785871371) (w 0x241f1841903ae 0x31c0b740898112 0x89413887f082df 0xb6c237859d042e)) (q (w 0x540cf41d7875e 0x4fa0f7c08913b6 0x68437241f98b9e 0x9864e986508343) (w 0x682148c11903dd 0x106420082910a7e 0x6860f7800907c6 0x173c2988479027d))))) (q (q (q (q (w 0x26c2d385950c42 0xac13b80f30512 0x10043d58225075e 0x13c10980050156) (w 0xe6c04481a1046a 0x22600483cf0002 0x26e15782ab0369 0x26d403887d301bd)) (q (w 0x46439e40f3849e 0x7ca0d0c089002a 0x3cc37341b58e16 0x68404480010d6a) (w 0x241ff81b481e7 0x172a004c089002a 0x241b583c70162 0x435a839b04aa))) (q (q (w 0x1b3a004c0150112 0x224079800913b6 0x10c43f8a1e8013 0x563b5839b0786) (w 0x169c23c82630a61 0xebc1138225145e 0x3ce004897a8113 0xf0a0d0c115104d)) (q (w 0x75c16441b590ea 0x4b424041d78c2e 0xe6c30283ac83df 0x3d40ec823e83e7) (w 0x13b42f481f3053e 0x15841a78529133e 0x2a4143859d0ac6 0xeb41d589110126)))) (q (q (q (w 0xe6c1e180430016 0x128c35340938ed6 0x98e05885b083e7 0x16c2049c4010125) (w 0x7ca13bc69b0f6e 0x7ce000876b0162 0x10f408c837700f5 0x2c425186b30b0e)) (q (w 0x24c00081f30ed6 0x288a03dc00901e6 0x1dac049c0b10232 0x403d869b0d82) (w 0x1ca203dc00901e6 0x89c04480f38056 0x88a044c3af075a 0x1ea0f9c27d0276))) (q (q (w 0x9fc2cd42898156 0xeb4148c0430016 0x6ba155c39b075e 0xab644981af8032) (w 0x243b582ab0785 0x1ee03d839b0512 0x435a897b0b95 0x1ec004876b0162)) (q (w 0x1ec00086b504aa 0x21e03d80870513 0xaae14f81fd0589 0x10c38582f103ad) (w 0xeb41f283af069a 0x1d4c04380150736 0xe6c1e186e70a86 0x2414486cf0ed6))))))) (q (q (q (q (q (q (w 0x83433e401580f6 0x43c08e866d03af 0x93c00a873d0cf2 0x2c400086b50dce) (w 0x2414486cf0ed6 0xa04044401580f6 0x5410980b3044a 0xe6c1e180430e16)) (q (w 0x1ec14486cf0ed6 0x59a004c0870012 0x17c4c9401583be 0x21e08c898680f7) (w 0x400484210d4e 0x178430782f88113 0x78c022828982ce 0xf1c52582450936))) (q (q (w 0x2415084270736 0x38c32842af8002 0xabc05880010762 0x2404487b70542) (w 0x26fc00440898002 0x21e3db80868593 0xdb424d81e30511 0x415085811086)) (q (w 0x1dac1cd83c30086 0x1a9c04382898012 0x21e00080890592 0x11d429880950439) (w 0xea43fe8911102a 0x226309854b0052 0x22204ac5030af9 0x17442a5882b0736)))) (q (q (q (w 0x2c21384250736 0x1b62044c8810012 0x26c557421d833a 0x20fc191816b0593) (w 0x87412a81c107ba 0x2421080890366 0x128a044c08704aa 0x128c04341b38162)) (q (w 0x22604482af0162 0x21c04481b30ed5 0x2260a3848e810f 0x16c20d9c5511105) (w 0x1edc554421d8186 0x1b0435b80010d36 0xc5e04380090842 0x1dac058800104ed))) (q (q (w 0x1b0218bc087062e 0xa2421082af0126 0x4043869b062e 0xe6c37540878012) (w 0x145415f4289810e 0x93c55442af8afa 0xca648982be862f 0xdde4078ad7149e)) (q (w 0x147a1ffc11103ad 0xddc16f442b8a06 0x8a429482150056 0xea4043827f13b2) (w 0xd342f885ff0c26 0xb2c0048425084e 0x21c1cd82891032 0xebc3af83c28013))))) (q (q (q (q (w 0x21c1cd800b0ed6 0xa4404342898012 0x243b5839b0786 0x6d43b542898512) (w 0xa241cd83ad0012 0x276c0434009810e 0x135c4f040098012 0x1cd2043c00909a6)) (q (w 0x135c2bd84211552 0x92c00086ad09a6 0x2436380870dbe 0x6d629f875c810f) (w 0xa2600486df010e 0xa464a286bb0e81 0xa411781ef133d 0x10a4311861e83df))) (q (q (w 0x1474106844d0712 0xc9419584d111a6 0x7bc3bf84d3065e 0x1bf419284d10522) (w 0x21c36380010d5a 0x135426b85310436 0x7be1cd82890012 0x1d2a10dc3230459)) (q (w 0x2d41e382f50a76 0xa24043875d03de 0x1b1c12a80090736 0x21e00480010d5a) (w 0x130c16d80890e81 0x127c16b874b149a 0x14c411d83c30522 0xe6c3b580b3016a)))) (q (q (q (w 0x1354269832b09ae 0xa2404382550dfa 0x400486ad0d8e 0x1ab455486de810f) (w 0x7be21081b48113 0x40f780890e69 0x135c29882130dbe 0x241cd808709aa)) (q (w 0x2242bd81b48113 0x14c410986df09a6 0x21c26a839b09ae 0x84c00087bb0012) (w 0x13541cd84d70a62 0xe2000c009010e 0x924365400985a2 0x21e000821d04a2))) (q (q (w 0x22605d80c10e09 0x1ce20dac4210ed5 0x2264044419d833a 0x10044a641ef8232) (w 0x27ea11dc4df043b 0x40ce41ef83de 0x8cc0a28088833b 0x42c4c7808884a3)) (q (w 0xacc4c8866900fe 0x19a203fc6930646 0x1fc144c1171322 0xa241288a3a80ff) (w 0x1064210876300fe 0x408983f508aa 0x8ec0008761033a 0x1fc35d874480ff)))))) (q (q (q (q (q (w 0xc8c2d9407f8002 0x6760ca819903d6 0x9460a380710992 0xaea144c0bb0c81) (w 0xc7203dc11900f6 0x259c199837105da 0x14cc08c858e8523 0xa44182805301be)) (q (w 0x794117814512ce 0x132c03885350a92 0x79603f83bd074e 0x1a3c2b5835913f9) (w 0xaee08c80e08567 0x1232165c9bf0e65 0x672119c2330ace 0x1b420cec1470f7a))) (q (q (w 0x259c148830500a6 0x14d40ce822f028a 0x794265805380e2 0x1fe03f83bd074e) (w 0xf1a0f2c9130855 0xb8c4f7429185ea 0x132c115848f091a 0x58424f42db828e)) (q (w 0x139448c42ed89fe 0xcae2c5878a864b 0x218a197c0bb0c8d 0x43c22a43598232) (w 0x10840da80b101be 0x14cc367437787e6 0xd64360837708bb 0x1b3400086cb00e2)))) (q (q (q (w 0x1fc365832b00fe 0x27d436743778002 0x1b2c29a85330d8a 0x1b0404386b70002) (w 0x147a03fc07f06ee 0x1fa043c52306d2 0x1fe0bb80010f36 0xdde17884270785)) (q (w 0x11d6203840f0271 0x1fa194c2a30651 0x89223cc39b116e 0x120e4c483270752) (w 0x123600084790ec1 0x1ea24dc1fd0855 0x8da03dc119136a 0xdc418244a38182))) (q (q (w 0x129226ac319063a 0x11e403d450d89f2 0x124a23cc48d04b6 0x24264814905d2) (w 0x1a82004c14905d2 0x30414445158502 0x30405d863a8513 0x159e23c85928aab)) (q (w 0x159c29984790b1d 0x5d60f5817488f3 0x163a0f5c199032a 0x55412145678a66) (w 0x160e51583aa8aef 0x164e1be81f50a41 0xfae1fe83eb0f61 0x41278aa90e71))))) (q (q (q (q (w 0x166e109885c87fb 0x1962267c4cf08a5 0x11e43c645ab885e 0xbc452f4479891a) (w 0x58c52b448d85ea 0x1436177850c8b67 0x14822dcc5750b21 0xac1d745cb870e)) (q (w 0x1ce22efc2270e52 0x215403f45e39036 0x17fe562813e8bcf 0xff4302c9db0dc5) (w 0x19621fec00100fe 0x1962303c407081e 0x224c2338981080e 0x224c39c460d8232))) (q (q (w 0x260421886588c3b 0x18964df87628c47 0x17da313c50114b9 0x2ac03f45f78536) (w 0xff62f383fc8c5f 0x188a306c60d0e71 0x1ce408c860d0c3a 0x232407982288c1b)) (q (w 0x188e29c83fc81e7 0x1fc109862f13ed 0x162c31186d90c5f 0x11e62f383fd08f2) (w 0xff22f3c5390db9 0x1e2223cc4790f1a 0x4cc3b846238a26 0xa4605a82908c63)))) (q (q (q (w 0x11c2325c2a114ed 0x15ba238c3c50162 0x101c134466791fa 0x9a6233846b1302) (w 0x280233bc407035d 0xf121efc43107be 0xba45014679816a 0x133c50386108d2f)) (q (w 0x2632267c39b075a 0x12ec35a46c98976 0x1bf625d86708dd7 0x1ef237fc4b50e61) (w 0x12ec34d470b80e2 0x1ca625d86aa8e33 0x17f617481490bf9 0x19261d687bf0c91))) (q (q (w 0x43d5847b0f81 0x1d7e257873e8e9b 0x24aa171c2e31005 0xa841604771895a) (w 0x1dde08a80588eeb 0x19da286c1550a19 0x36233bc9811126 0x30c1d8477b8186)) (q (w 0x1e4e10987e88f17 0x19261cd84b70c91 0x4d4324826f0451 0x1e9629c86da8c93) (w 0x2ac324827f0d42 0x1ea61bf84568c93 0x192429c89db0d39 0x1eee12980da8c93)))))))) (q (q (q (q (q (q (q (w 0x13623dec25310ad 0x206c39e47bf8b46 0x26fc3ce87308f9b 0x16142c5839b0f9a) (w 0x55c41e47d38c92 0x1f4e05587d28fab 0x1f4c35389bf0d69 0x1926324858b0b0a)) (q (w 0x1b9a3e9c4f11461 0x9bc11247f18a72 0x1dfc10983e30ade 0x1cf23bfc5330fe2) (w 0x1dfc2c5858510aa 0x1fd609782228eff 0x6ba3bfc0ab0efd 0x10c40044418882))) (q (q (w 0x1fde005839b01e6 0x199e1cd826f0ccd 0xe6c33387f70789 0x199c11247f78842) (w 0x1fde23987f7042e 0x177a3fcc9e70d55 0x3ca401c0b50166 0xbd41e140f38736)) (q (w 0xbd433c85e685eb 0x179e05887ea85eb 0xbd407982170449 0x2c29a86670736) (w 0x46413440f388e6 0x106410489d50db2 0x14e43e9866701e6 0x19243bf87f70736)))) (q (q (q (w 0x26041ef81ae81e7 0x3cc35387d30232 0x1dfc324839b0fee 0x200c4f440f38156) (w 0x1bc429c86d90426 0x162c239839b137e 0x55c40b42698156 0x1dfc13480f285eb)) (q (w 0x9a622e80f38c92 0x68405883b10ca5 0x1de2324c421036a 0x260423a84671126) (w 0x9a432486c10232 0x1924360426981e6 0x9a42c286cf0b16 0x1842b540f381e6))) (q (q (w 0x11ac207877880c3 0x9a608c858b08da 0x3cc1cd881b0d95 0x62627e81888c93) (w 0x199e39c85870c19 0x199a2d5c5ab08cd 0x192607987630c92 0x3cc365879d0d61)) (q (w 0x1b2c2a186048cf3 0x4cc3fe460581e6 0xd341f683770452 0x1d541cd83af075a) (w 0x1d3c33c827f0e06 0x192436586b10c0a 0x3cc36580ab01e6 0x5be127816e86ef))))) (q (q (q (q (w 0x202a144c0c30511 0x95455e43ed895a 0x66e25d819a8c0b 0x29f2324c4af1155) (w 0x2c52c46798966 0x94612a82508eff 0x2216dc32b05b5 0xb3453a400980d2)) (q (w 0x7be12a81ee80d3 0xad2192c4d10649 0xb3424642b589a2 0x6262698188859b) (w 0x152202dc0d500b5 0x15ac1da835d090e 0xb6a06ac58b081a 0x4b40bd42db84ae))) (q (q (w 0x123647e82b2890f 0xe6c429873d0b16 0x1f4e49f822c8f3b 0x162c104873d0226) (w 0x1ad43ce825914f6 0x12323cec0f30a66 0x1b642c587e514f6 0x123610f839b137e)) (q (w 0x23523f5c10f1169 0x9bc15f47f7898a 0xa8412c8209045a 0x3cc3ce8539091a) (w 0x1ff629c869c891b 0x1a9c08c86770565 0xace12c8a7b137e 0x2724058885b0ca1)))) (q (q (q (w 0xacc2c586a7036a 0x123412c87fd0542 0x11e2159c79d01e6 0x96c159448d8952) (w 0x1b3c19587cc8cef 0xacc1cd86770a66 0xc144ca83988cef 0xc74245837109e2)) (q (w 0xebc39882d70632 0x1ccc03884790952 0x96c29a85490b16 0x132c1cd83bd137e) (w 0x1fa1d7c2b30cee 0x14e450886db0952 0x95c10f870b04a2 0x11e615983af0996))) (q (q (w 0x235412884a91071 0x1a6403f85350ea6 0x132c299821f0aae 0xb2a278c2b3075e) (w 0x10842258535132e 0x676038819c8597 0x1fc12884a90e61 0x15242c586870e66)) (q (w 0x13c415082cb0a6a 0xebc10f825708f2 0x1d22159c2b30996 0x260415642cb898a) (w 0x14fc3b142ad8232 0xacc39c89bf075f 0x1b2a23cc377062e 0x13c61cd82b30bc6)))))) (q (q (q (q (q (w 0x1d8c1bb809313d1 0x11e437186cb09e2 0x13c422586670566 0xacc31240938566) (w 0x147a23cc2b30e72 0x150c3a744f18386 0x1b8c56d80928bc7 0x1ce223cc4790566)) (q (w 0xeb233bc763137e 0x82416282bf01f2 0x11e4150839b0d62 0x1ce223cc2b30ec6) (w 0x24c23c89bf03de 0x5ea049c2b30ec6 0x214c33344798962 0x1422049c2b30126))) (q (q (w 0x4842d5418f831e 0xace21c897e8243 0x161c30e81210c0e 0xb3425041218e72) (w 0xe6c23783ab05b2 0x8ca166c4b102ba 0x1d241658a7b090e 0xfd422a841b059a)) (q (w 0x12c405480a30226 0x1b9c3a9820902ba 0x14d412c86b50eba 0x43c54a4233937e) (w 0x131418c42cb81b6 0xbbc398806705d2 0x2ec1e388cd0c8a 0x82416580b10182)))) (q (q (q (w 0x1a9c39e86d90e66 0x3cc12c85350466 0x19dc29c80930736 0x1152165c5330467) (w 0xb12166c59d14d6 0x44c16643c78bee 0x44c05180a90d22 0x14ec3a7829107ea)) (q (w 0x1d54381853f0dc6 0x8cc049839b0596 0xb2c29987388597 0x193c15d42338466) (w 0x1fdc079823304b2 0x3ce07982330b16 0x1832165c0ab0d89 0xb3607982330896))) (q (q (w 0x2b6c37182a101e9 0xf9c3b944878412 0x1d8c24386b08943 0xddc11982cd0b0e) (w 0x24a079c09301e6 0x10841e242338156 0x2c411986c10d9e 0x1e34038858501ba)) (q (w 0xcac079825b0736 0x14a119c0f304b6 0xe9c1de84cb04ae 0x1b2a029c23301e6) (w 0x24e02980930156 0x8ce07981770f1d 0x12a43a7853b0c49 0x24c11986bb0e8a))))) (q (q (q (q (w 0x14c39c80f307fa 0x14c04980f303de 0x24e25d86a680a7 0x160443f82b91061) (w 0xd941b684570af6 0x10841e288010086 0xf9403440f38736 0xf1402184cf07e2)) (q (w 0x108440080f30736 0x14342c040438736 0x1a621088011086 0x10e21089310085) (w 0x9fc3e0882f0451 0x3ce00084a70156 0x8e20f7c4bb0d59 0xa41b383470836))) (q (q (w 0xeac1d68459108a 0x11cc1cd83f50226 0x14c00081ef0d92 0x8ce25d869c83df) (w 0x12bc394853b0dd5 0xab212bc0530002 0xab608c83df0976 0xb361f185651019)) (q (w 0x982180c38b0601 0xc040d7843101c6 0x46415682cd0976 0xab6150806884c3) (w 0x425785430e51 0xa8413042cd80a6 0x7bc04982cd0466 0xe6c36482e304ae)))) (q (q (q (w 0x7be0298001094e 0x95e3a484ab0ea5 0x1b02130c7a70e65 0x1a2a156c6b7055a) (w 0x1c2a166c6890956 0x12d43af42e3894e 0x65c0e282c88657 0x5c403884a70c5a)) (q (w 0x412782e30656 0x132164c1ef00a6 0xb5c2ef83190166 0xe6c3e0874d009e) (w 0x1c041098001094e 0x1c3400581ef00e2 0x13602980010592 0x19ca164c0b113f5))) (q (q (w 0x129c3e089d705ae 0x1bfc16482e38002 0x1c4026825510a6 0x1360f780530002) (w 0x1c02164c4b50d11 0x13402980010156 0xb1c0588450809b 0xbbc116826f13ae)) (q (w 0x65c0fa81ed0bae 0x86c0d281ad02da 0x1c4164804d04aa 0x14c00084a70656) (w 0x10c3a9404d83de 0x1b12021c001095e 0x14fc02141ad895e 0x150c0d6800b046a))))))) (q (q (q (q (q (q (w 0x1cca021c0530002 0x150c02182c9895e 0x1b3a021c0530002 0x10c1cd82ad0a76) (w 0x3cc0298001094e 0xb22021c053009a 0x402181ad10aa 0x98c171404380a6)) (q (w 0x14c0f7824f00e2 0x98c25782ca84c7 0x98e02980010a86 0x3ce02980f30099) (w 0x288c156c0c1065d 0x7bc07985fd0232 0x27a2021c043009a 0x276c3b340f38162))) (q (q (w 0x98c0008043035a 0x9540ce404380a6 0x7bc0298001094e 0xb12021c043009a) (w 0xd543bc404d95ae 0xf40b4419d88ce 0x5a61c78464807b 0x7be2048411035d)) (q (w 0x98e21d80810215 0xb26203840f1025 0xc72165c4bd0fe5 0x81456b42e38722) (w 0x9cc14185ec865f 0xb0419782c686ab 0xe842a883d8865f 0x8541124365884a)))) (q (q (q (w 0xb941cb831c86db 0xd161a287b086ef 0x1a6210876f00d1 0xe8609a812f023d) (w 0xcbc10482830099 0x1410983a0809b 0x79c43943a1846a 0xbf41c6837a87b3)) (q (w 0xc404543e58102 0x7f45294031806a 0x275440b80b50412 0x5e40b3403593d2) (w 0x9fc07a822311ee 0x84c00585990bb6 0x2a2a07ac8170542 0x82448643fd8746))) (q (q (w 0x824106865088a3 0x133e37b865e890f 0x1902284c0a10b45 0x29c01a450d93f2) (w 0x27a4059827f0d42 0x1cf40058495006b 0xd440ef85ee8af7 0x2cc086849907fa)) (q (w 0x84c51486310746 0x6fe3d586a1037e 0x84c0df80b511f1 0x1b042bd86d8837f) (w 0x1fa21a8c5431166 0x19321d1c13510f2 0x5c4557457b90e2 0x88c01380f48b0b))))) (q (q (q (q (w 0x168a2d5c2130d42 0x1a8a2ebc0a1014e 0x10c38f89e90982 0x6fc01080f48983) (w 0x2c26084bb0412 0x2d42d582710e2e 0x1c7c150849913d2 0x150c36a8043092a)) (q (w 0x10c1a8871b0d7a 0x10c1a887110232 0x12242a440f58a6a 0x12260538a2e837f) (w 0xb76114821705b9 0x6fa260c4090769 0xd741dd41bf84b2 0x28521aec56b0d1e))) (q (q (w 0x118a2d5c4090822 0xe4423145fd8716 0x68e0ae81a28c0f 0xa44a781070b45) (w 0x8a42978215042e 0x4d448d87e90c9a 0x246c0d1460d8972 0x183433e41a3826a)) (q (w 0x2982306c11304fe 0x7dc162461d86aa 0x18b630e829f0c4b 0x2a42132c11704c9) (w 0x5e43e14631938a 0xa8c31241798ee2 0x2340e8802c8c4b 0xf601e817a805b)))) (q (q (q (w 0x23632484fb02f1 0x14fc3d8829b0d39 0x1ab435a82050706 0x106c10481db0d3e) (w 0xb0422a8459083e 0xf8c089826f058e 0x2924309417986ba 0x494163832f0a2e)) (q (w 0x24c42dd845714a2 0x9bc0bc81130842 0xb040fe835482f3 0x1a7430985f7058a) (w 0x116429f841b0706 0xd8c0db811308aa 0xd7c1f181ef09ea 0x1ab434f856d0ade))) (q (q (w 0x11541f1856e836f 0x6dc428811303a3 0x225428f41b7877a 0x82447387b103ce) (w 0x66c20f841b0706 0x16ee0f3851e865f 0x116412f8283065d 0xb140e8856f07c6)) (q (w 0x6dc3648209058e 0x237c30941b78226 0x6da026ca51009a 0x71c107417982f2) (w 0x176223805c836f 0x11c20e3c06d0629 0x3ea0e8c8830a4e 0x5e207dc3230a1e)))))) (q (q (q (q (q (w 0x17451941798cf6 0xd742d5853f0a76 0x1cc410482bf0532 0x269413781790d4e) (w 0xdd202ec1790e7a 0x29a40db802d13be 0x3ec353820904de 0x44432f8081088e)) (q (w 0x43c02e84110b56 0x1a1c39e8209127e 0x169a02ec1790d4e 0x5ec05080a702be) (w 0xcc431b812f0ff6 0x192452485210696 0x15ec36040fb89f6 0x197c4ea86d904ca))) (q (q (w 0x82439882c70222 0x9bc04989a50d4e 0xb20afc17900ba 0x42c5348373036e) (w 0x1b6414c80c304ca 0x197c04089d5057e 0x9bc163810f0222 0x1cca016c6a70412)) (q (w 0x1b0407d810b86a2 0x24c39a86f10aae 0xd8c35382090aea 0x10442d5802d08e6) (w 0xb60bc805d02be 0x1b6408780c315b1 0x82401689d5058e 0x5e4353826f00ba)))) (q (q (q (w 0x17614c89c6805b 0x9fc28f82bf09f2 0x137404986a70412 0x1cf42b785ab0ada) (w 0x197a0afc179005a 0x6de087811111d6 0xd7c27a81cf0461 0x1b04016856f0ada)) (q (w 0x17415f420f82f2 0x174c011814080bb 0x57433c85e902f6 0xa0c139809909fe) (w 0x13e429f86d900ba 0x11cc10487350a3e 0x24c353815f041e 0x15bc2d5856d09ba))) (q (q (w 0x1760bc802d0e7a 0x85c01488cb0215 0x193411484e3042a 0x1cd437883a30fd2) (w 0x26609a8811043e 0x1742ba817906a1 0x15d413f80988283 0x24c353820900ba)) (q (w 0xb42b7409982f2 0x7541be81b682bf 0x137427a89750396 0x82415082c50ada) (w 0x92c11541b78d4e 0x1b642b684f5039e 0x57c20885ab036e 0x24c39880990d82))))) (q (q (q (q (w 0x2660bc805d005a 0x15d426e86490215 0x87c353820900ba 0x3ec399410b82f2) (w 0x15cc2d583630282 0x1bc42ab821f0216 0x17401680930e6a 0x11cc0bc86a70412)) (q (w 0xbf40e340fb8132 0xb14088865f05ca 0x25d4324873306fa 0x17ac26e82a10412) (w 0x1b042b785ab0ada 0x174016809301f6 0xb604c81790d4e 0xb1c16082050bed))) (q (q (w 0x1a7414f835480bb 0x7d406182c7058a 0x1b4040808f01b2 0xe0c3288613022e) (w 0x106c1be86c91432 0x7bc22a845906c6 0x1ab434f83b707c6 0xb7432640938226)) (q (w 0x1e2204cc1350fd2 0x115a07dc4fd05e2 0xf643d8410b824a 0xa0c13982c50ae2) (w 0x8240cd837f04de 0x115c1f183e90fb6 0x12e40898a5108aa 0x2da092c00b0126)))) (q (q (q (w 0x2ba05bc1130972 0x16403a800701ca 0x77c0bd817f026e 0x16d4141827306aa) (w 0x184c2e685af0b7e 0xe0c46787db058a 0x2dc2268209070e 0x10c089860d0336)) (q (w 0x107c00580930972 0xb1a003c1250836 0x1b6a057c28303fe 0x18c405bc6130bee) (w 0x1bd43a083e307d2 0x106c29f80b681cb 0x1bd43a080e508aa 0xa0c3d6837f0226))) (q (q (w 0x1f6c16286c304de 0x151c2c8811308a2 0x1c104844b005a 0x154a003c6c90126) (w 0x1c1c1897506a6 0x2692003c0930d92 0x129c172848b0aca 0xe4c1c681ae8127)) (q (w 0x106c1f48454816f 0x49631b85ba81cb 0x4de22a83e31349 0x6240fe816103d1) (w 0xa0c13983550bee 0x1a741e4805d00f2 0xc7425e853f0d56 0x17cc03680b70b6e))))))))) (q (q (q (q (q (q (q (q (w 0x2c35686510c26 0xa0c092835480f3 0x8243ed8613058a 0x2aec50c80790336) (w 0x130409b841f0b22 0x151c2ab80e505ca 0x1c239844b005a 0xb203cc1130016)) (q (w 0x1e4003844b0126 0x3e407b86a0800f 0x24e27d8a4880f3 0x2de02e82ab06a9) (w 0x212422a40f98c26 0x1a8209bc113024b 0xc720a0c27f014e 0x57e17280710992))) (q (q (w 0x172080c0b30201 0xac42c2417986aa 0x6de1c689b08313 0xa7c14d81b90bdd) (w 0xfe416082230662 0x2404109867d04fe 0x4dc20d841f0016 0x1b4c4a241c788b2)) (q (w 0x6e41c187b10e82 0xb04111829f0536 0x84c005867d04fe 0x1c0e3837d02be) (w 0x44c09b841b083e 0x199412a8ab8838f 0x2aec07c41cf8d8e 0x1c50c81cf03ab)))) (q (q (q (w 0x4dc20d841f0016 0x7520e3c113038e 0x30c06e41cf8226 0xf8c08141ef849e) (w 0x88c01383b700ea 0x16d410a8267044a 0x2aec10283310f62 0x76c0f786df1432)) (q (w 0x2c33e827f0582 0x71c20d841f00e2 0xa2203ac007026e 0x1edc03880dd0f0a) (w 0x1c0bb811300ea 0x1c40f74075838e 0x1407281d48207 0x183c2f04137846a))) (q (q (w 0x12d43a08136838f 0x107c33d80750e1a 0x2ec16a4137824a 0x65c0f684a50606) (w 0x86c06e816d0c0a 0x620b6c25500e2 0xc641b8830511e2 0xb94038815f0982)) (q (w 0x756253832b02bf 0x75209bc113026d 0x1e03a8007077a 0x1e0038543026d) (w 0x8bc1dc883f082d 0x161c1ae40758496 0x22cc3534137881a 0xd3c04c41d5800e))))) (q (q (q (q (w 0x4d41f6827f0ee2 0x168c088861c83db 0x4340bd80230efe 0x1b640ae867905da) (w 0x8240f686c100ea 0x10c398846f0ad2 0x75439a86f1095e 0x1d6459867b000e)) (q (w 0x1c03a88b30e65 0x1742f3824080eb 0x1a8405085a30bee 0x7cc038827f0282) (w 0xf2400587350426 0x25da0eac0070e62 0x1b0412a83b905ae 0x1c398846f03aa))) (q (q (w 0x75408186d883ab 0x40e03a800704c2 0x17a42d1810112e5 0x40a0eac29b0bee) (w 0xf0424e41039166 0x292c2be85810a4a 0x81432441ed8542 0x83e264815e83df)) (q (w 0x40e03a8103077a 0x1c39981370ea5 0x1be401a42178206 0xc5c36e40358206) (w 0x1c3998217006a 0x1b1201ac10300ea 0x1ccc03a80350a22 0x1d410780070206)))) (q (q (q (w 0x84c3374035877a 0x14ec01a4075826a 0xb2081c0070e7a 0xb608185470b72) (w 0x16aa081c57501e9 0x4441db865f036e 0x64c05a8576836f 0x19f402e81f50b46)) (q (w 0x1bc42618071036e 0x50401a802d0e6a 0x88c09686a10142 0x1c360827f0426) (w 0x1740c486d880bb 0x1c39e8035005a 0x17600380350206 0x1c34384c302d9))) (q (q (w 0x22cc02e802d006a 0xb61b287b0800f 0x8b201ac2550381 0x1ec202ec259030a) (w 0xa8434e4103853a 0x9c411141418d6a 0x294c2ed813d0bca 0x90405a81f302ce)) (q (w 0x59e10988090932 0x15820b6c06701b9 0x151436f418987e6 0x45443241b78e4e) (w 0x21610480848383 0x222a107c02302f5 0x9fc4db421782ae 0x84c1d082228437)))))) (q (q (q (q (q (w 0xa7c14d80a1014e 0x98620283b68453 0x147a0b4c43b02d1 0x1c12132c4df096e) (w 0x1e7c18680610d2e 0x101c4d2806084cf 0x13cc13382948563 0x3a407583cb0ade)) (q (w 0x119c19b842d020a 0x1c6a133c40708c6 0x99c39542dd8562 0x101c23182dd0086) (w 0x1b5c1068a9484cf 0x14dc29c87af0cba 0x1c7c150830e85bb 0x14e415886d50cb6))) (q (q (w 0x9bc16e80530a66 0x118c08782670ade 0x14e20384670236 0x196c106893f0add) (w 0x99e2038043000e 0x123c094814d067d 0x1e7c1e58307061a 0xb7632b865c8563)) (q (w 0x14c13380610562 0x9bc231811b021e 0x3ac14a810501d2 0x15bc2b581d308ce) (w 0x10b416e4061880e 0x99c2b7826f00c2 0x119c08d810f00a6 0x44419e4053880e)))) (q (q (q (w 0x1af402186be80c3 0x1c021863281d7 0x25440218812820b 0x108c280858083a7) (w 0xa1413a8a4e84cf 0xa2e14587f4852b 0x2ec04f80e7052d 0x1f64103801e81cf)) (q (w 0x3141378113058e 0x45c432801e8563 0x18fc13782b1021e 0x10c36a401f8c32) (w 0x18e427742b18dae 0x153419242dd8bde 0xa0415f43038a9e 0x10c0038710860b))) (q (q (w 0xc5e2a08684861f 0xcbe35f800701d5 0x4c43b881bd02f5 0x7ac0358210866f) (w 0x4a400b81a70322 0x19020c8c1ab0256 0x5c008801b0a72 0x7ae0948a248357)) (q (w 0x125412d84cb0321 0x64634981ab046a 0xa840c88a770c31 0x5c0f586470356) (w 0x646349801b0022 0x1a4c0c885330c75 0x64600b80110036 0x1a4c0c885350d15))))) (q (q (q (q (w 0xa0411886748323 0x19020d5c12904de 0x18ea0f5c2a10a86 0xa8452542118a7a) (w 0x18641048264867b 0x6c25e84c30c56 0x19c21a8c0170022 0xb5c104837d140a)) (q (w 0x137c419851f0a3a 0x18cc0d582cb0c56 0x6c1a883170002 0xc5e09480170022) (w 0x5c008801b03d5 0x7d4182864683d7 0x1c4385819304aa 0x5c008801b0dfa))) (q (q (w 0xc5c253812b0252 0x14ec31d43178d16 0x6c18b81eb06a3 0x7ae34580170022) (w 0x1a5408285410c7d 0x4400d84f903d6 0x24220f5c68b002e 0x1a5425e862b0356)) (q (w 0x4400d8017020a 0xb2c44d862a862f 0x4a400086330356 0x41434a854b0d16) (w 0xd4e008801b002e 0x7d4323828113a9 0x1c4385819304aa 0x41434a812b0252)))) (q (q (q (w 0xd76008801b002e 0x275c34380b10f21 0x123c341830b0b3e 0x186425c86890596) (w 0x4a418b835306ba 0x6c00b85410d0a 0xc2e177868b0022 0x129218bc4a706a5)) (q (w 0xc5c2a186410616 0x4ac00b80110036 0x4ae34585410d0a 0xc2e1dd83e30ac5) (w 0x1a2c0f5812b06a1 0x4ae00b80110036 0x4a40d382970461 0x6c00b81050362))) (q (q (w 0xce42b141eb8022 0x19ec31584df1312 0x18cc0d581eb0c8e 0x41434a84a70002) (w 0xc5e00b80110036 0x14a40f587e90c8d 0x1c41f186190ac2 0x6ac1de84d50776)) (q (w 0x125409487f30c56 0x5c08286950256 0x24ba0f5c0110036 0xb340f582d709be) (w 0x125409487f30c56 0x6c08286950256 0x7ae18b80170022 0x1a0c166c4af0001))))))) (q (q (q (q (q (q (w 0x7ae0c8812b03d6 0xc2e16b847d0615 0xe9400682f30be9 0x19fc2ac83d1012e) (w 0x842006c46f0d1a 0x20cc275800d0fc2 0x84c3f6813d0616 0x18fc25581ab0c66)) (q (w 0x3600b801b0022 0x18fc00685450c81 0x3600b801b0022 0x6c35087d10c81) (w 0x6ac00680170022 0x5c00d80110c7e 0xbec3e7890e801b 0x23c41db84090686))) (q (q (w 0x4400d80170c7e 0x18cc095800d0d2a 0x3600b801b0022 0x18cc006867b0d11) (w 0x3600b80110036 0x7c343840d052d 0x19d41db80350462 0x4a40d38633001a)) (q (w 0x5c008801b0362 0x844259891c801b 0x31421b83cb05de 0x6c00b812b0c82) (w 0x214343401f8022 0x95430c826f003e 0x18fc0948231045e 0x4433a819103d6)))) (q (q (q (w 0x18fc3e8801b002e 0x5c00d801103d6 0x442a2863e803f 0xefa01ac0170036) (w 0x2b404140858502 0x1432094c213014a 0x5c008801b0156 0x7ac00f8035001a)) (q (w 0xdac3d8400d8322 0x5e1cf83ac8023 0x127200dc40b1121 0x22aa00fc49f12de) (w 0x101423340358952 0x100441a88848257 0xa8441289d4827b 0xe5c43741918a96))) (q (q (w 0x6ae06287c4834f 0x14f432082a10c75 0x13942ae41b18a8a 0x15044cb864283d7) (w 0x84629e863b0832 0x14a412080b10795 0x84400682d50ee6 0x1904321853d0c76)) (q (w 0x6c60d885450a82 0x24ea108c60b003d 0xa5e25384b50612 0x231a179c67b0c65) (w 0x18ac26f8135113a 0x12ec000863305e6 0xcec0d8895105a6 0xbce006833f066a))))) (q (q (q (q (w 0x18aa18bc4c50611 0x74c31a83171366 0xcd419d81b105a6 0xee21a1c00d067e) (w 0xd4e006835185a6 0xbcc31a43438686 0x25441a18705020a 0xcfc19a833b0362)) (q (w 0x1bc1cc42f3801a 0xc621a1c3130632 0x4253835d80e2 0x6c44a882d505a6) (w 0x3419a833b067e 0xd4c31982f30c32 0x1964265835c86a7 0xb4c179861906a6))) (q (q (w 0xcd419d833f05aa 0x123431942f3801a 0x190c16d83b50c56 0x14d4189834308b6) (w 0x254416a82d30f46 0xcec19f84cb0362 0xbcc323800d066a 0x1fc1dc863285ab)) (q (w 0xb543828105052e 0xcfc0d8895105a6 0xbcc00683350676 0x41a8863280ff) (w 0xcd419d81b112a2 0x1962082c00d067e 0xcec19f81050a66 0x20a214bc00d066a)))) (q (q (q (w 0xa5c31d82d58a96 0x41432c83170c56 0xcd419d833f0aae 0x18ca082c00d05a6) (w 0x3416983b50802 0x74a082c10507c6 0xb4c08286350772 0xcd419d833f0362)) (q (w 0x14d43214105801a 0x41425d84b10cb2 0xcec19f807f0c32 0x1ec203fc00d066a) (w 0xfbc13d828f03ca 0x161c02941058806 0xc4c09183088363 0x53c280896a8247))) (q (q (w 0x299c082889a83a7 0x41626f854b102a 0x31e05e80c70c7d 0x9ee4ec80ab0f91) (w 0x776237807d03b9 0x7414bc01300fd 0x23fa169c3910baa 0x21343f442f38b12)) (q (w 0xe3c1ca88fa8627 0xcd602e87a2862f 0x17619a805d037d 0x2684446845f0b1d) (w 0x19ec0df805d04b2 0x15542d8405d876e 0x1740a28259066b 0x1763b186cf0e3e)))))) (q (q (q (q (q (w 0xeea19dc41f0c25 0x4b43f6433f806e 0x82423c434384fe 0xd0c3f8435182ba) (w 0x14a444d43438ec6 0x1761a1805c86a7 0xea1a1c67b0e3d 0x4b42a0875304ae)) (q (w 0x1741a182d70e92 0xb1a01dc71f0772 0x158a1aec1c3037a 0xf82147c28f09ce) (w 0x39c31d435f8426 0x1b3c0a1814507ba 0x1c7c01d872f000e 0xd742af40e780ba))) (q (q (w 0xf8410a85290bf2 0x76c096875d01ce 0xa64373816f058e 0x1cbc00387650582) (w 0xa1c02e871f0076 0x1cbc38f80070eca 0xcd2073c05d0076 0xd7c3678255028a)) (q (w 0x1cbc0038765025a 0x39c02e871f0076 0xa1c3ed86b481cf 0x1cbc07380070eca) (w 0xee02e871f0076 0x1da02ec55501b1 0x23c04581c50066 0x101447d83170102)))) (q (q (q (w 0xcfc02e40338816 0x19b439e806d0066 0x43c38f81110226 0xa1c4ff40338076) (w 0x17614387748077 0x1d92073c5330e3d 0x39c299873d01aa 0x1ee06a807a82df)) (q (w 0xa8403d821b0d65 0x35422583a702de 0x7144f186e4838b 0x9bc4ea41c581aa) (w 0x5bc29c822d0dca 0x7143668209074e 0x35403d86b30896 0x16a417d801280f7))) (q (q (w 0x5be2a081ac8027 0xf6c1b983570271 0x1b144f6845c838b 0x674134421b8a6a) (w 0x67608c858b081a 0x9a61ca838f0271 0x676366819d01d5 0x67429c821b0d6d)) (q (w 0x14d4362419d8a6e 0xc5e28083ea8437 0xab219ac4870075 0x1b455b42ad8f0a) (w 0x14e446886b6867f 0xd7629986cf09f6 0xd7434d82ad0b61 0x14cc46086ce855b))))) (q (q (q (q (w 0xab43cd87e502ba 0x6ca10dc21b0a8e 0x182430585f312ba 0x84610885e88367) (w 0x1b341d3853701d5 0x86e10d86c281d7 0x6743608a990fc9 0x1a6c10485330d9e)) (q (w 0xd762108448855b 0xd740aa818b0b01 0x12c421089e70d6e 0x1b0429a86c509f6) (w 0x1af436682ad01aa 0x14cc367869b01d6 0x62e29b86be81ab 0x57c10d40d581aa))) (q (q (w 0x35426585370a6a 0x35636680eb0d7a 0xb12068c0d10d6d 0x11a2075c581089e) (w 0x6e44d3415f942e 0x24ba10dc4e30c92 0x7a156c4df0952 0x4b40c041b38366)) (q (w 0xcbc0e28acc86bb 0xdf42a9436586e2 0x11d4360837187c6 0x5bc197436586ca) (w 0xdce1b2841282df 0x194c1bac20d0075 0x1b341b983970707 0xb94184437386ca)))) (q (q (q (w 0xd941ab84a70e02 0x219c32942e586e6 0x4e41c5838d0d82 0xc261ab83e306fa) (w 0xc2420285530d81 0x1afa184c3e306fa 0xc2435e80010a82 0x9d4282430985ca)) (q (w 0x122c361878909d6 0x1f8440a84dd0386 0xf3435c853d0d9e 0x19d40098307061a) (w 0xc24362835705de 0xd9436683e305ca 0xe0a0e1c1c5159a 0xdc4360840504d2))) (q (q (w 0x435e83650d9a 0x70e17281c30d7e 0x1b040e1819d0d95 0x1b3c43686b6838b) (w 0x9a606a85330a72 0x1b2a172c4df12e9 0xc1e35b81c30a72 0x3540e2886d08b9)) (q (w 0x62c18381c30d96 0x240a0c5c1c30d96 0x13ec44741c388de 0xc1e29e86be838b) (w 0x1f8436743098002 0xc2620082870612 0xfec143851b0ac5 0x24a44b9430d8226)))))))) (q (q (q (q (q (q (q (w 0x3540b786ca86af 0x1504379416f8aae 0xdc62a286b686cb 0xcba1b9c0c50761) (w 0x155c06a86cb0a7a 0xcbc1b287948707 0xd962ab80d50d96 0x16041b8c2a106e1)) (q (w 0x1b141b881c4871b 0x3421b8c2ef05fe 0xdc41e580b1067a 0xe0c367838d0832) (w 0x354365832f06ca 0x119a068c16f0aae 0x286a0b7c46b0316 0xea04bc3d5012e))) (q (q (w 0xef4183418b840e 0x34606886cc860f 0x1b0421b811902dd 0xc1c2a3858d061a) (w 0x1b2a0b7c0d10aae 0x4e20b7c16f0a6e 0x80a09cc4050816 0x96c35943078542)) (q (w 0x42e210810a86cb 0xdc641085290515 0xe0e38380070dd1 0xe3635180430d49) (w 0x1c6c365885f0ec1 0x1b2c00086be8723 0x10c39543938d7a 0xabc42543958e36)))) (q (q (q (w 0x1942157c2810a96 0x102c0d74335866a 0x249c14a4399880a 0x152c172889b0a06) (w 0x76c1a587b0852b 0x244416382c10ac6 0x71c00a41db9246 0x14a43f3401585f2)) (q (w 0xafc0de855e838f 0x4643de42e5850a 0xe8e257872885f3 0x31a164c40d0591) (w 0x10bc0d840c78196 0x94600682508363 0x181a131c11b04c5 0x46c0d343a58816))) (q (q (w 0xb7626882dc834f 0xcda00ac0450029 0x12b40d14337895a 0x41625a81048347) (w 0x76a094c00b0251 0x44c02641db9216 0x1cbc4ea86d6809b 0xeee25d86b2876b)) (q (w 0x17421dfc4af0ea1 0x275c177812305ae 0x4253839b0086 0x158c1a786e08247) (w 0xa1c05484010756 0xe6c09180b3016a 0x8cc23980430776 0x41d186c90a86))))) (q (q (q (q (w 0x10c1dd839b110a 0x137446b40b58002 0xb5c1d483270b8a 0x2a740d641238502) (w 0xe6c00083bf116e 0x16a119c0b50086 0x2184511805b85ae 0x129c1cd84010756)) (q (w 0x1b321a7c0b50002 0x2d4021834f12da 0x1a842a186e4816b 0x2d44e0827f0156) (w 0x1eca05ac2330086 0x10c00080b5069e 0x242c1e940b58232 0x8ce41583ab075a))) (q (q (w 0xd3e3a1855b0a61 0x15820d2c1a51145 0x1c4a1d4c54d079e 0x4444e643bf8086) (w 0x10c003871487a3 0xf562a286dc87a7 0x25aa0f5c34d03d5 0x1a8a1a6c36906ce)) (q (w 0x4aa1ecc6b3000e 0x276c366412b8862 0x1ec38e82db07bb 0x1d1c254862e85b7) (w 0x1d4403d871d05b6 0x1cb429a85390dca 0x1ee1b285370d66 0x94c372825907b9)))) (q (q (q (w 0x54c205846c85b7 0xb6c38e812b030e 0x3820c3c1191302 0x4640c385490622) (w 0xc4612989e285b7 0x1ec53d8a290e8d 0x102c38e86cd0156 0x11ac218843b02a6)) (q (w 0x1b9408c82db08da 0x29ec32741538a72 0x3840a9807b02ee 0x8da0a9c1870232) (w 0x61e12c80c11132 0x35211bc0c50e59 0x1b920c3c119030e 0x1d940c380c313d2))) (q (q (w 0x61e0a980b10b12 0xa8429a8a770ea1 0x54c2c4876500f6 0x1b9408c87ba80f7) (w 0x273a03dc18700f6 0x61c03d80d504b2 0x35625888aa80f7 0x54e22280c512c9)) (q (w 0x2adc33582070fa5 0x87c0c686cd0d66 0x19ac13781c0830f 0x1acc0c38063113e) (w 0x1ec05a8760830f 0x6344df873a831b 0x11ec2ef42db8eca 0x41cd87ab0f82)))))) (q (q (q (q (q (w 0x45415e43658426 0x5dc09f81b9058e 0x88438385950b9e 0x14ec3a841158d9a) (w 0x4543f684d912e2 0xd9405685a3096a 0x1d643b583fd0162 0x13c16d80010e0e)) (q (w 0x63439d87610736 0x295412a86cd0426 0x26ec4b8861a8443 0x18842f483ab05b2) (w 0x16742d18a2b0662 0x2b4503827104fa 0x1d643d587ed014a 0x45216cc2130e0e))) (q (q (w 0x28ac1d683ab00b6 0x129c38387590b4e 0x107c20d82d90002 0x954366804f0442) (w 0x1d8416d857514aa 0x16e1cd818d0e76 0x456056802b0f81 0x12644eb84970029)) (q (w 0x5600080b3021a 0x16c2d3847b0b05 0x106c16c8115002a 0x1b340278221083e) (w 0x1c1c3ac8a5504aa 0x40c6873b0736 0x5dc16d85750ec2 0x1d843d98000802b)))) (q (q (q (w 0x6344bd873a809f 0x2a41a3823880b7 0xfd42cb83ab10ce 0xe6c3ac89dd0cd6) (w 0x13c239841b002a 0x63439d805b083e 0x5400484a2802b 0x1d8400083bb009e)) (q (w 0x563a885350013 0x1dfa027c6b30962 0x2940be817b0416 0x57402787ab015a) (w 0x1b3400a82910d66 0x17dc11f404f8736 0x168c09782130eb2 0x57405987070266))) (q (q (w 0x90c359839b0522 0x13c359821302ba 0x75200ac6cd002a 0x19c0ac404f92e2) (w 0x19ac08789cc80b7 0x1d9415083b101b6 0x2412c86b30a66 0x1d9200ac0b1002a)) (q (w 0x1cec00a81b50a66 0x2200ac009031a 0x5600a86e50a72 0x543c6818d0acd) (w 0x1bec25140098012 0x128a00ac2550b62 0xd7411840ad9172 0x82408887db04de))))) (q (q (q (q (w 0xeec08c80d900aa 0x95435982590ec2 0x1e1425140b3857a 0x2ce39d80b3022b) (w 0x46415d80ad01b5 0xd6a056c0b30e76 0x36402d809f01d2 0x27e08a80ad0896)) (q (w 0x3742d888b100b5 0x128c00a81868167 0x34e04f80ad01a6 0xfe419d40e98166) (w 0x45622c8457079e 0xe141c080e50f61 0x80c316829f022a 0x1d64163828304e6))) (q (q (w 0x81c08780ad0e0e 0x45c33580150d66 0x1764059409f813e 0x247204fc0d3013e) (w 0x3a412a86b30776 0x150437282ef0ea2 0xf6c3b085450796 0x14f41ad87650a6e)) (q (w 0x34c04f872d076e 0x28d204fc0ad0896 0x43c16340ad8aea 0x1c7400482368167) (w 0x24743a840d3813e 0x5742a0875081d3 0xbfc07441159086 0x45420c83cb05de)))) (q (q (q (w 0xeec004872d01a6 0x27c38e80150d66 0x36a074c7650542 0x3a437285d90196) (w 0x27c38e80090e5a 0x2b605686e481d3 0x81c2a086790ea1 0x1f6406c866b00aa)) (q (w 0x2439680ad01a6 0x5404f871d0d66 0x16c06f401581d2 0x543b082591482) (w 0x27c38e80090e5a 0x1c74004872d018a 0x45c3354015813e 0x19ac1fa899080b7))) (q (q (w 0x43c08c81170e76 0x5604f871d002a 0xa843e38267039d 0x84204fc235000a) (w 0x172452340ad8c7a 0xe741cf8331054a 0x79c15f40d38a5e 0x187c01d83890a42)) (q (w 0x139418185f103fa 0x1b1c2b085630a9a 0xf8c09c83630d72 0x67436583090d7a) (w 0x2744329403b8d82 0x14424040e986ea 0xafc292854d03ce 0x9941b486af1136))))))) (w 0x137c4ba89270412 0x1b1c0688287096e 0x518d72 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,1491011),(3,139102516093015),(4,138546787311701),(5,67),(6,163),(8,2150170653798176453410861072367660),(9,981902929958592674),(10,16912916604),(11,50583239294995),(12,119860593524871),(13,1153045213960839328),(14,119860593524883),(15,98531513050719486512644174),(16,468400752277233669),(22,172881056532977998254357296043803621556250),(24,7674732831760427630725),(25,139649050722388),(26,572016533216993328),(29,66799792924581931809996852),(30,5963285945831363328468749115490313),(33,16979255381),(38,38387305919408948858339369),(39,17614360247760827874246398087079804932),(40,98962824921129),(41,1153060607929073883),(45,138549270642704),(46,69827377422368),(48,3557105681),(52,70126220505421030774784055),(57,14430101639),(58,55529028624425),(60,51130982113313),(61,138555177050236),(62,468430992672546863),(63,9798992004),(65,212945636320753039272520499204),(66,572025878663045173),(67,59380607868976),(68,136349576364152),(70,4686017989657678880809),(73,69825901322327),(74,69827176153135),(75,2150170652589545835751205056823317),(76,257522056647699677509469937670),(77,105015642783906),(78,68727664844853),(79,69826102698039),(86,21103725760616665366375849148633432108),(87,3020234784),(89,10805018672),(90,123703179010133),(91,222108462800928),(99,100615448461398),(100,125909182636167),(103,4685941425714160394281),(104,12080611380),(105,21103644581454906052675932435790618668),(106,572016533216559145),(113,507921),(114,53332421566496),(115,136903425769556),(116,8302034753244934152244),(117,4685968444013792444464),(118,69827377856572),(120,563007134804508708),(121,83021651173429),(122,9372085527155850346583),(124,32039854985043497655394336),(125,468430992874070095),(126,51131451940912),(127,60480119504937),(128,14647106643980540108804),(129,2576128490155799620174094440710188),(130,4686036011203215269954),(131,3837314625581896466439),(132,69827377815646),(133,572010484829118496),(134,47832447107091),(143,1182075622925584638699248678375628351238979588),(144,9408979024647776305248),(145,70126146709430938404036629),(146,117104498688032),(147,10773389486384832880644),(148,25995041347460474903633926),(149,1153045214363558048),(155,1148557008503054549),(158,68725181480980),(159,10773348923201055662084),(160,1144014372185038888),(165,8707908163811694452869),(167,57180980633648),(168,1026915284316102788),(169,17114652887),(175,633893310382759229058416877628),(178,262460819745340580137078677510),(179,17614340000019892293831591029203386408),(180,1013430876330262673),(182,12349259909),(183,14429880372),(185,1035923583082487942),(186,1035927981732978822),(188,1819512527265316896),(193,2287666511357753499685),(194,141304224456893),(196,563017030140862524),(197,8388943889),(199,311994441502579288907440308268),(200,69827377463351),(205,8121049129),(206,136904298627124),(207,140202765713462),(208,6510329873),(209,463926290647785513),(210,16912982191),(211,123709823836305),(212,8389607509),(213,15101255878),(214,1035926878462746676),(215,981897982156013608),(216,140204712927451),(217,172881721430971722681351005769601171161154),(219,7181353014),(223,1153058408100176040),(224,53330340814865),(225,563016480787832900),(226,572014334193483838),(227,69827243204646),(231,3911146642273538162743),(232,55617339782618253926056023),(233,572025879132758064),(235,3557031953),(237,309512818435974972918718758944),(238,468430992873742368),(240,30239925592079),(242,572024230133956655),(245,68727664648261),(246,4685968447862754435127),(247,572023680378134573),(248,563010433540988976),(249,55528894382125),(252,14315123785353289572356),(256,68723436593188),(257,53330475032593),(263,3837138962656239099909),(267,2150098843603716459575852614696964),(269,572023680042573869),(270,8389492821),(276,262469584789637235968336797717),(281,2535603288052584532427574646292558),(285,8389435477),(296,139103590326441),(299,9371981942711529709673),(304,15101288661),(305,1013423728363749521),(307,69825498570814),(308,1121495269772025908),(309,1745101),(310,6510256181),(315,810730399923077160),(317,5704810549),(324,10134519862),(325,562979093835259945),(327,8389361709),(330,21104030009140725034102822315689001001),(331,981897982155833478),(340,8389492795),(341,3691372576),(342,68726389776452),(343,69827377479733),(344,1139528367697477686),(345,1153061707440578720),(346,32946955232168386186657838),(349,15101001864),(353,15101255864),(356,1139534415615606868),(357,127008962683044),(358,66527366406229),(360,16913375373),(361,123709689569486),(362,69827377799260),(366,37480722248663321169739820),(367,1459221259950268420),(368,14765695181),(369,1044958822367002760),(370,68727664525357),(374,468430992672481327),(377,1148554809278431392),(378,571987392802971689),(379,1468220762757849094),(380,136904298651784),(384,123709823770784),(386,68723637919792),(387,572010482681323537),(389,7858875980883658506277),(390,1024097),(391,1139533859148005463),(392,16711950519),(393,4612140932571314167849),(395,21104030009140724628202379155176013868),(400,6510067772),(401,1139514621721690274),(402,37782953658532082238308398),(403,68726725247029),(404,69827176136751),(405,126459139006569),(406,1116992775226917014),(407,1139528365549494324),(408,15053020595190753755202),(410,92368641433640),(411,463926289976598566),(412,14294949957),(414,69826370789398),(415,1507473),(416,572025877991931983),(417,139653345689684),(418,507587455961990950708201242668),(422,69827377635407),(423,2474706541639984282934696663859250),(424,56628540153892),(425,68726255222835),(426,222108462850094),(427,3837386691972967055367),(428,16711950505),(431,68723168157732),(432,544992186539229222),(438,32989308690452),(440,68723033874473),(441,1761425),(442,1024017),(443,8560320698225253294216),(444,563000534513369133),(449,558512880086581315),(454,1139528367697362984),(456,9298276022417515020338),(457,9150548947440507879476),(458,1139547059529613432),(460,8302030245798761267240),(464,17614035657403322253988199937570127876),(465,126455112474729),(466,1153045214564884685),(468,68725852823612),(471,136351723798648),(472,1228945),(474,9371909859826039488560),(479,1139536064278200407),(483,14905446623357610328096),(484,468430991934283783),(488,4161085457),(489,1139537157682937943),(490,126458266435638),(492,6198664521646495924264),(495,1153060607929049248),(496,68723033915428),(498,1071983719807049873),(499,554003234286264358),(501,2535563671855448907461402672087084),(510,51682885427219),(511,434193),(521,138553499295956),(522,68723637919776),(533,572016533283668015),(544,9408843893572164190248),(552,6509994025),(560,127557309087889),(571,4501496501875354517541),(575,34088820334630),(577,309517654655852341339720425522),(579,11275468849),(580,55528894382085),(588,47832917008403),(589,69826236973103),(592,4685968447862754230310),(607,2028404387190916764624879892971526),(615,1008885487811149856),(618,8560325195776425787526),(620,1819512527668027438),(621,31435797989182994966487072),(632,495453137709432877),(635,138554371571884),(642,314470321470415540720478142508),(644,14942159966418610733060),(650,68723168157716),(682,139648111247486),(691,141304157642976),(701,66498778860209895488528425),(703,123157584265312),(713,114910844272744),(716,1769950938648330244),(717,46733271162933),(720,1751958533056086060),(721,1823994134176776196),(722,3318039),(726,3318025),(727,3350793),(729,17614360195764928077432756408097587204),(734,8389402686),(737,114362498449541),(739,572023680042401840),(741,495453140125351953),(747,1823994136525709318),(750,3252519),(753,136351723749478),(754,1769972931565568044),(756,1783483730447679532),(758,1819512527466643500),(759,1842030525603495980),(763,1819512527802261548),(764,38085074311363111413989420),(765,16912310325),(766,1153045214564942031),(767,262473513614020486333089488900),(768,3252549),(769,3318085),(775,3318087),(778,224307217989731),(779,14610298737421724516418),(780,756685010740740136),(785,4021858639061556273222),(786,69822142816288),(787,69824827482174),(788,3318111),(790,1819512527265275936),(795,307042076661112988414421516332),(798,8523726907),(804,572023680378134576),(805,572013781216305193),(812,1117012568181407864),(828,4464575966839121977352),(829,1876181),(830,3557163040),(832,1116993323036344440),(840,53332018831392),(843,127558718234757),(848,32989040254996),(868,125355600846953),(872,125356675080342),(887,17282012711237326575327518455906025508),(895,1026943868463816800),(896,1026919679208005684),(900,1144039658134380649),(902,1026920778719633462),(908,810740300024455220),(923,68723637919785),(939,12281954406),(941,8389484597),(947,1035927977974374454),(948,69827377741886),(950,68726255427661),(952,486445391383175204),(955,9740317738225044078596),(957,12282232968),(958,34088551882774),(960,116558367064148),(961,123709488226454),(962,1745029),(963,123707407384712),(964,495453140528439366),(965,1499281),(966,17181909161),(968,15100723336),(969,454896551404675113),(971,544996034964226096),(972,32947065962167475334619174),(973,101712879058984),(976,69827176415287),(978,136904499298358),(980,53332622827552),(981,30240126828564),(983,16711139414),(984,262470492037476332793191841836),(986,963872030854643752),(988,127557107761288),(990,136901479891080),(991,262463237855265752722788368388),(995,69825498669118),(997,140754602959056),(999,10134519894),(1002,454893802491338793),(1003,69827377766453),(1005,4026867744),(1006,68723033841696),(1007,101165808402577),(1008,69827377725500),(1009,1121512867863625780),(1010,136901613240372),(1011,69822679760934),(1012,454896551270432809),(1013,1153045214429700129),(1014,32989040255012),(1015,3984965149814021595204),(1020,8486258948469089034280),(1023,563007134804443172),(1026,12349513789),(1027,4058752127206357917734),(1028,34088551882790),(1034,69827377856604),(1035,69822679785510),(1038,1026920778988101686),(1039,68723033899040),(1040,8389607469),(1041,68727664451629),(1045,563017029469773901),(1049,4612172464368527114300),(1050,68725651431484),(1051,563000536661000252),(1053,53332018757652),(1055,12349513901),(1058,53332622876704),(1059,108308070047826),(1060,1744989),(1061,68727664902197),(1063,563000534983155732),(1064,9371909852130196578344),(1076,6510313489),(1078,572025878663061559),(1079,1013430876867526816),(1083,68727664713781),(1085,824257697989820468),(1086,495453140528291910),(1089,69827176489054),(1097,1153060607928934560),(1099,1153045214095081632),(1100,12349341829),(1104,1035944471051493460),(1106,125906363785349),(1111,1071978770998018193),(1113,16980386005),(1117,8389115952),(1118,138550679412790),(1119,138553900974141),(1121,563005482785480745),(1122,69825297080375),(1123,4612172464368527310884),(1126,572013784303329321),(1127,15053020599039849799746),(1128,495452590638030889),(1130,140754200363189),(1133,136354743525417),(1134,53332421550148),(1135,69825498669088),(1136,572010485097603104),(1142,3837386691973973729321),(1143,3837386693623241170985),(1144,16980287693),(1145,1117015317564457080),(1146,69825901404230),(1147,69822679752751),(1154,138553766772803),(1156,69827377799228),(1157,8389484636),(1158,6509994032),(1160,8389361723),(1161,69827176046639),(1166,4685941425713019543593),(1167,30239858483222),(1169,68725651120160),(1170,4612154448320146350157),(1174,3837386691975785865248),(1178,468430992873545735),(1183,12683968544),(1184,118207567093831),(1187,69826370846779),(1189,68725181653069),(1191,1819512527466668073),(1192,981902380337037398),(1194,463926292258414633),(1195,122060219670551),(1196,8389607521),(1197,122408425186410819356295234),(1198,119688342092277903713206338),(1199,563003286044188704),(1200,8389402718),(1201,8388976672),(1202,127008492937366),(1204,3837386668332997222436),(1205,69827377872990),(1207,1468220762757849127),(1208,56628540227631),(1210,59380607877161),(1212,130300517253180),(1213,6510329941),(1214,68726725271643),(1216,140752589545632),(1217,572016533284118608),(1218,92369111253032),(1227,69825901346878),(1229,12349341831),(1230,14429913248),(1233,68726724976693),(1234,15369732309),(1236,563003285842878496),(1237,69827377872958),(1238,52232909922324),(1243,4161241129),(1245,549493036112338997),(1248,8389304373),(1250,14765695109),(1252,6510067729),(1253,17181712591),(1256,123709958094993),(1258,69823015346224),(1260,5704687666),(1261,5704704053),(1264,69827176546359),(1265,15101001911),(1267,69825901346871),(1268,69822679785494),(1269,69827176489015),(1270,69827377815607),(1272,69827377815614),(1274,572013784035156023),(1275,3557179412),(1284,563003285440069692),(1285,108314244595845),(1287,563017029805056045),(1288,16710942774),(1290,1008926177124515936),(1291,121504558719036),(1292,139095201030161),(1298,16711590052),(1308,311992929976338370547801489474),(1311,14315123789751604518916),(1313,123155436830816),(1314,57179973738535),(1315,10256777048639016419346),(1319,2576128491667288936085707345477676),(1323,262463237744553761983627837444),(1331,572024230133956687),(1334,959335447086800949),(1341,140754200338616),(1343,572025879065796695),(1351,2150158270771006118243477641109550),(1355,6510067760),(1357,8389115949),(1359,495453138984509485),(1361,123707407655048),(1365,262470492037476332793191866412),(1373,6510190624),(1377,563017031013433421),(1378,1319612968828518444),(1379,68726725238869),(1381,262474118076930293647676858374),(1382,14899929286),(1385,1004372540053184550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45608983fb08b1 0x1afc0ce82690d81 0xa84190412f8a6e 0x12bc2a283928273) (w 0xe9c2a186c50d96 0xc343664159825e 0x4bc365816f065e 0x61e0ed845882fb)) (q (w 0x1b020c6c3fb050e 0xa1c01d417d82fa 0x1b0c0288276833b 0x8d44e289a510f6) (w 0x6b40ce81590d7a 0x1b340be844b0a86 0x4bc365816f065e 0x56614f85a080a3))) (q (q (w 0x6020b7c02905bd 0x912012c0250056 0x574259891d12ae 0x10f40be419d8542) (w 0x1c040378376835b 0x4bc36584a70e32 0xec074406f82fa 0x112c0d6828700de)) (q (w 0x5f435f80b50d7a 0x4bc365832f0d9a 0xcbc1ba86cc8077 0xec329812f0d96) (w 0xee367853d0d9e 0x1adc06882870321 0x295a01dc03b00a2 0x25ec39040518146)))) (q (q (q (w 0x224c1ef895080df 0x3a61b5849c81a3 0x4be203840f12a1 0x5f6217843912a1) (w 0xa840ae81c70af9 0x6d608b865c835b 0xbbc0cb85930635 0x132c24f88f502aa)) (q (w 0x13ec46886a500e2 0x1dda0eac46f0952 0x84c3f484d90b5a 0x5ec0ad81810faa) (w 0x56e09a84b70412 0x16940ad8003148d 0xa8410987e909b2 0x82416287d50e4e))) (q (q (w 0x1ac12e415b8542 0xefa0bdc0d901b6 0x60c3f641db800e 0x79e125822e8307) (w 0x266c05dc0bb00fd 0x1cb4004871c83fb 0x846210895e8417 0x141c0b088f703d1)) (q (w 0x16ca0b0c2a703c2 0x84c3be824303be 0x78620582e083bf 0xdea0f4c36708b1) (w 0x3b2110c2fb0866 0x2d438f4237851a 0x11c12342398e5e 0x2d438a40478092))))) (q (q (q (q (w 0x268c3d840498e4a 0x9961e987248487 0x1c8a134c30f0e41 0x270436a41db83b6) (w 0xa46294884a84ef 0xc4a152c07b0e75 0x1ef2153c57b07c6 0x1ec215ec06d022e)) (q (w 0xea40c642d99296 0x24442728aaa831b 0x59a102c2050ac6 0x208c121416783b2) (w 0x2ee06080ba8487 0x89c060c0410251 0x84c15089e9102e 0x904060823e8253))) (q (q (w 0xa7c0c740c18426 0xc2c3ff418f8542 0x2a5a16dc4df1066 0xbee15082e18412) (w 0x1aca00cc019052d 0x72403b4297850e 0x6203bc08f0116 0x152c4ac4019803a)) (q (w 0x102420880188117 0x72621f8a14811f 0x1743f080f70449 0x14a02ec2870426) (w 0xd4c24140538b16 0x17f400c430389be 0x162c2068053074a 0x10c12d81d480a7)))) (q (q (q (w 0x163c29b85390562 0xc262ba83590f1a 0xe62185c5330d69 0xace2c482f30566) (w 0x1a9c4ed86a30232 0x56614d815885e7 0x1352187c67b0d45 0x72c0a5431385ce)) (q (w 0x6fe0df803a8297 0xea0e5c4470881 0x108c229422d845a 0x3341e5432f869a) (w 0xd1e1d484288677 0xd3635585350d61 0xedc206809f0d4d 0x26ac359869d0d5a))) (q (q (w 0x150435a86ab09f6 0x27e29e85450282 0x163427d85350d55 0x14f435a43538d6a) (w 0xd76140884e86b7 0x1a8a1b2c4e50ac5 0xda635983f31092 0xc9c26f830f0d51)) (q (w 0xc3e35983691382 0xcfc32883870229 0x1acc18785470f36 0x140c4898520861f) (w 0x1d64003871686d3 0x50e0a1803a86ef 0xea12cc2590075 0x8bc01d422b8456)))))) (q (q (q (q (q (w 0x936126803a845f 0xea118c2310075 0x51401d425584aa 0x926124803a828b) (w 0xea125c24b0075 0x53401d4147828e 0x97610f825c829b 0xea149c2930075)) (q (w 0xc8c01d437b907e 0xe06368803a8647 0xea1c2ca250075 0x94401d4389914a) (w 0xe4e46a803a84a3 0x3d21cfc6970075 0x201401d40f5843e 0xcb610f832c874b))) (q (q (w 0xea1c8c21f0721 0x79c01d4015802a 0x5ee10f817a8077 0x79e38d85350e29) (w 0x299c56381e50485 0x12d43b6854b09be 0x97c4898a8e83cb 0x3b4533851f12fa)) (q (w 0x152c561896b1356 0x79c0218724843f 0x97e1c582d28487 0x2b1c1f589250f61) (w 0xb4424842d389be 0x2b1409340398072 0xd92093c4df09ce 0x70c3b242d187ee)))) (q (q (q (w 0x1d4c16a873e8387 0x70c3a443658ea2 0x1b6c15686e48387 0x740668782855b) (w 0x761db840b080a 0xb54066c67b0e89 0xb5629e87630ec2 0xb54156833d0385)) (q (w 0xee416b867b0a7a 0x12c11084f906ca 0x19ec1dc82e700fe 0x1e0c2a080b10a8a) (w 0x6412f85370a7a 0x102c202840d07c6 0x4a00ec01d076e 0x293a025c407081e))) (q (q (w 0x70e2a5876905ca 0x88611f852d11d9 0x7f644c81fd01b5 0x882004c0430011) (w 0x14e436b422182ba 0xd6446686a4855b 0x1cbc39185350e4a 0xb5639582ad0a66)) (q (w 0x1eba19ec3e30fd5 0x29ec12c82130fce 0x1c9429c86d702ba 0xab21b2c6a50a6a) (w 0x1cbc2a584fb13c2 0xd942c585890e5a 0x1cac16a85350e4a 0x162c4f6872c86cb))))) (q (q (q (q (w 0x14e439785490dae 0xd9412d8533098e 0x1cac29a872505aa 0x15d42ab858f05ab) (w 0x7e21b2c72b0f1a 0x1ebc39541f982b2 0x36a1b2c3650777 0x94439143bf8f9e)) (q (w 0x1c94299872f0612 0x276c1d3872b0a6a 0x1c8a128c3650e5a 0x14cc397867b03aa) (w 0x14d439282510e1e 0x1cac156872b04b6 0x946103890c83ab 0x1b5a156c5390e55))) (q (q (w 0xb5439082ad060e 0x75435281170cba 0xb5639585330e5e 0x1b5c0ae88170775) (w 0x1cac29a8725055a 0x28220eac1d50d4a 0xfcc1ae82810246 0x189405781028247)) (q (w 0x1f3a081c1130642 0x96416a80db1132 0x17fa0eac72b03aa 0xde42b1854f09be) (w 0x5343e742ad8ac2 0xc1e0a3822e85ab 0x1f6a16ac2d5045d 0xc1e18386a5074a)))) (q (q (q (w 0xb54183810f01b5 0xccc1c7807685ab 0x115420f818c80ef 0x63635286a7052e) (w 0x9a2183c4fb0a41 0x25e42494309881a 0xbc443e83c28667 0x1aca178c41f09fa)) (q (w 0x1a9c089869f031a 0x63622586b307f6 0x8121aec00907b1 0xee2102c5610a9a) (w 0x4741c780770062 0xa5c10282be86cb 0x5a413183e30532 0x1ab41b28063130a))) (q (q (w 0xd741b180070d3e 0x20408e801d0d4a 0x1a941ba835c82d3 0x5a60b48651003a) (w 0x5a60b48399076d 0x632102c41f0f51 0x5a435383bd000e 0x5a404f86a482d3)) (q (w 0x98e29b86b082d3 0x14d435589ed0d39 0x1ac214cc1690d62 0xa6614c81690622) (w 0x1ad4159811b0669 0x46e0b486b10532 0x1ac408d805300f5 0x14cc358405382d2))))))) (q (q (q (q (q (q (w 0x194208dc16900f7 0x1ac442881a1057a 0x14c353809f02d2 0x265c35542998236) (w 0x27c42886b50a6a 0xa640a080530d4e 0x14e0b486b10236 0x14c20c85350ff1)) (q (w 0x27e34e81690d62 0xedc02984110395 0x1ac429c809f0d6a 0x5043b4409f82d2) (w 0x1acc02984190d6a 0x6fc34e82f3013e 0x1ac404f830f0a72 0x126425f411b82d2))) (q (q (w 0x1ad41a9896a837f 0xc3c353811b0b12 0x27c35980530832 0x502029c1690d62) (w 0x15d42c0809f8a8a 0x14e4358411b89f6 0x11602281648283 0x1a920b2c27106d9)) (q (w 0x1a8c08480090236 0x25ec351416980a6 0x14f41c641cb80a6 0x10d44e8429980a6) (w 0xa6435983750ca2 0x5a435a81cb0d4e 0x1a9405a807a8533 0x1ad40e586a70532)))) (q (q (q (w 0x5a602986a302d2 0x1a9a0e5c1b90fd9 0x1a941c680b5031a 0x1a8c29a86b1031b) (w 0x5a4355854100a6 0xda452283e682d3 0x27c4f8429989f6 0xdcc32842b38aea)) (q (w 0x150415986aa857b 0x18244b783e68567 0xbce2f2857d038a 0x126c0f782b706ce) (w 0x15c426e86490a3a 0x9bc1de86ad0c7a 0x251c17942b789f6 0x244c0ec83e685e7))) (q (q (w 0x1aac15b816883b3 0xade15986b30a82 0xef4356809f05e5 0x121a04fc4fb0aea) (w 0x108c0a786a7034e 0x2a7c0a7409f813e 0x5bc1d6430f86ce 0x6cc300852b0756)) (q (w 0x5be27d844d12ba 0x5bc35380b310dd 0x13a40de879706fa 0xc3c1de869f0d5a) (w 0x7bc02986a309f6 0xf5c151857c8167 0xd9c324834b0c6e 0x2cc04f829903b2))))) (q (q (q (q (w 0x11cc15b869f09f6 0xacc2a086ab02d2 0xd6c13185410746 0x14c351818d013f) (w 0x2203dc07b0167 0x14d435586a313da 0x1ad402980b30d62 0x1ee04f86a500f6)) (q (w 0x1ec34e80b30281 0x2024020877c80f7 0x27e29483788083 0x1a7c35681cf0d39) (w 0x1a8c422842311be 0xaf2059c11300a6 0x44c1c68459070e 0x112c03d83e30826))) (q (q (w 0x220c355414180a6 0x1ac4185854b0a6a 0x240a086a7016a 0x8ca0b4c0530d46) (w 0xf8c23980090736 0x1094004854b00f6 0x1ac41858169084e 0x1a9c02986a3016a)) (q (w 0x14dc35241698282 0xd6c50b807a82df 0xa5c35981690d4a 0x186417485c2831b) (w 0x6bc1c58783017e 0x19c420784070096 0x50435380c900f6 0x1ee0c681690d4a)))) (q (q (q (w 0x1aa436484a90699 0xa5c2b140bf80f6 0x10c004840109be 0x14c351807b0d52) (w 0x1fba0a0c16f0193 0x118416b82ef0c46 0x1a8c35584cd063a 0xdf403d86a900a6)) (q (w 0x5a603680bf0282 0xf2c35a80cb0165 0x10640b482ff02a6 0x11641c3865112f6) (w 0x14c35183f50226 0x2b2029c0c90d4a 0x77447a84fb06d6 0x1ab4237811b0436))) (q (q (w 0x324352807b0d52 0x2b60a086b1017e 0x1aac059c2ff0355 0x1a9402986a7015a) (w 0x12c0d340ad8192 0x2b408886510356 0x1a9c06486a50ce2 0x1aa408286b300a6)) (q (w 0x1ac4356869f00f6 0x324352835b0282 0x1ee0208aca80a7 0x2b0c31e82a3149d) (w 0x208427d89f10212 0x13ec25040ad8a96 0x3261408302817f 0x1b52082c8490ac1)))))) (q (q (q (q (q (w 0x10c397411b87ea 0x2d436b41418e3e 0x19720a9c6d90daa 0x7520b4c65b0086) (w 0x92c36b416f8a8e 0x664029418d85aa 0x51e0a380528333 0x34e005832f01a5)) (q (w 0x146147891100a1 0x20d7c4bb0001 0x17c02941b38966 0x6f62a5887680bf) (w 0x73e1ac88c300a5 0x20220cac19500a5 0x110c0e4416782ce 0x7661a582dc8393))) (q (q (w 0x260a01ec03d0301 0x14d4392418189ca 0x19a405a865a83df 0x92c4f142338cba) (w 0x197c12587de84c7 0x98c08780c30222 0x144c4d542638226 0x57c1f182b9102a)) (q (w 0x57e087837d08d2 0xa5e36b80070561 0xdda14cc0090705 0x10d40be42a38012) (w 0x90e132824282fb 0x3ea0e4c4370391 0x20ac00440fb8952 0x25e16780968567)))) (q (q (q (w 0x49a0c7c4d3031d 0x2604068412789a2 0xade2a5832881a3 0x742099c1330741) (w 0x96c02942bd895e 0x14a167c54904b7 0x132c02941438286 0xc0e264805285bb)) (q (w 0x14a185c4c300a5 0x1c4029406b80d6 0x196032805280e3 0x14a0a2c14500a5) (w 0x924029424f849e 0x5ae0b580528493 0x14a0b8c17100a5 0x95402941498292))) (q (q (w 0x65e0cb805284ab 0x5ca029c19300a5 0x5dc0a8417382ee 0x64e0bb84cc82a3) (w 0xc620bbc17704b9 0x14fc019425d80e2 0xa4614883e0861f 0x8b2188c281054d)) (q (w 0x14bc08343198496 0x61a04cc2230132 0x41e22c83670752 0x5b612780c302d9) (w 0x61e3aa85350e95 0x2e42e78003027d 0x9c413e85a50b42 0x58c112822709b2))))) (q (q (q (q (w 0x84c11f80c10482 0x1c406580dc8007 0x3c18940b9849e 0x58e1f783248197) (w 0xc4206fc06b01bd 0x25040e242258972 0x15043994227932e 0x90612a822a847f)) (q (w 0xc4610484b102fd 0x5d60cc81750329 0x5d20cac3491471 0x135450580370186) (w 0x96c29a83bd001e 0x372007c2dd00e2 0x3c038825b1486 0x3740588244801f))) (q (q (w 0x1cf436c815d0542 0x14d439985330a72 0x14cc39e4037801e 0x1b640ae831082eb) (w 0x1ccc01b80550a72 0x96201bc00f0a6a 0x94c36c815d102e 0x14d4399800f006e)) (q (w 0x1bc4056400f82ea 0xef4134873b0e6a 0x1ce4257800f0e72 0x51c1174037801e) (w 0xdc2a1873282eb 0x91402e86d8848b 0x1ce41de82690e76 0x19ec3884253801e)))) (q (q (q (w 0x17bc14382b68623 0x10941a783310432 0x1bc415087a105ca 0xacc01b84730e6a) (w 0xc441cd83410a96 0x9a439d82450db2 0xde1de800f0e72 0x90210cc2750321)) (q (w 0x12d42428295025a 0x152c0e184df03d6 0x8640c8826f0a06 0x94c15087a113c2) (w 0x91436c80370e62 0x1cec39a86f10a96 0x3c39c83bd04d2 0x2c412a80de806f))) (q (q (w 0x44448f81f70cbe 0x37e16082bf021e 0xc6436c829f050e 0x3c39c82690e76) (w 0xdc2bf4191877a 0x1b6414f80de8387 0x37e0c8826f0386 0x12644b88167097d)) (q (w 0x84c0c18041057e 0x41884167853e 0x67a0e1c4bb0323 0x1bc406f828102ce) (w 0xef4134873b0e6a 0xdc39e800f0e72 0xac01487aa81bf 0x19ec11287308053)))))))) (q (q (q (q (q (q (q (w 0x17dc23f402b8e22 0xaa0f5c1ff129e 0xef4134873b035e 0xc12015c00f0e72) (w 0x139c100835f0bf2 0x64439c41ff8522 0xa440ff8519001e 0x1cec06f80370e6a)) (q (w 0x3c39c83bd04d2 0x93c18181988323 0x197c03581f50db2 0x1040df41ff841a) (w 0x9c09f85cf02b2 0x6e40ff82130a2a 0x1cec14087350de2 0x3c39c83bd04d2))) (q (q (w 0x1cc40158191025a 0x9c07b82ac827f 0x37c39a82130a2a 0x1cc401581910502) (w 0x9a439d813f103e 0x67c1de800f0e72 0x8ba015c0370e7a 0x1cc4015814704aa)) (q (w 0x3c39c87310386 0x416d87108057 0x9a439d802b096a 0xde0078739077a) (w 0x4b40788339118d 0xdc13782810462 0x137c25a80010e22 0xef4134873b0056)))) (q (q (q (w 0x42007c00f0e72 0x15f43c4896b00fa 0x462a5846f0a0a 0xae276813b0901) (w 0x19e201bc15d100d 0x10ec00c407d840e 0x101412f40df8256 0x1fa078c46b08ce)) (q (w 0x8aa02fc05f00ca 0x3de12482930286 0x1b5a09dc00f0e41 0x115209fc6d50002) (w 0x41e1fd8287020e 0x1420a1c25505a9 0x14a4292897106ae 0x2c40ef40518152))) (q (q (w 0x64610685ca8153 0x67e000826d0e41 0x1ccc12181230ea1 0x67c253832b095e) (w 0xb5c13d419f8a7a 0x6fe0d8825f063a 0x1c40df89c10415 0x6fe05a87230606)) (q (w 0x161c0d8825f0f95 0x6fc064820b0387 0x14f40cf8049095e 0x5e42eb89f68193) (w 0x84c4b883c90226 0x1ba438b853f0daa 0x14242fb419f8e2a 0x9fc19089f70912))))) (q (q (q (q (w 0x1c3c0cf8710837f 0xc920cfc0c90a7a 0x834290852309fa 0xdf412f8233079a) (w 0xf8c14d846513a2 0xcb405882ad0efa 0x25c40138119087a 0x1b54109835f0a2a)) (q (w 0x70c38e82810a7e 0x1c5437487170a8e 0x12bc0cf853d0192 0xb1a064c0c90e2a) (w 0x183c00f8517074a 0x24b41fa817908b2 0x4fc17682550e4e 0x1c840a1872308de))) (q (q (w 0x439081130002 0x439280c90a7e 0x954161401f8a7a 0xa1c028813c82f3) (w 0x7a028c4010352 0x148a09ec0c902f2 0x5e6563808705b2 0x1c8c0e1823b0415)) (q (w 0x7c09e80010286 0x7d449f401f8192 0x26740cc810f0456 0x51c253807104aa) (w 0x4f6064801f0656 0xcca0a1c4af04c9 0x1004143883705ae 0xcac0a381430416)))) (q (q (q (w 0x4f400f84a70192 0x39608980e4803f 0x39407c853f0da9 0x1c4408982f11576) (w 0x14f438786e90e2e 0xaec00f8715095e 0x7e064807104aa 0x3e2064c767027d)) (q (w 0x141fa897b03d2 0x7a09ec691046a 0x81407c41438a76 0x51e08980e51576) (w 0x1c5c0a3419f8daa 0x7a603882ba8353 0x1b7200bc0a5002d 0x14fc06440a593b6))) (q (q (w 0x622064c9db0a7a 0x3220c4c2790a9e 0x1e6428f40c98a76 0x49c0bc41ff842e) (w 0x19e427f802302f3 0x2a6c104803706a2 0x9d40bc40378976 0x12ec3ed82ab050a)) (q (w 0x9d401b41798412 0x14fc36b4037936e 0x80629e8143035e 0xae414f81270ac5) (w 0xfcc0bc80371222 0xd4410486790046 0xb7c01f8360806f 0x23742d6860300b2)))))) (q (q (q (q (q (w 0x44c55d813d0c5a 0x82433c802302ba 0x12ec50c872706a2 0xdc10581af0e42) (w 0x1c8439386ed0192 0x50c10081af0a7a 0x50c0d7853d0e4a 0xe7c3e783b0806f)) (q (w 0xb7a02cc1af097a 0x63c01280a303fe 0x23744d6860304e6 0x2bc31687db058a) (w 0x53c0898abb027a 0x1c8439386ed00de 0x14f410484bb035e 0xdc24a81430402))) (q (q (w 0x82c2c380d0804b 0x14f40d780250232 0x16439140378286 0xdd439284df0466) (w 0x151c01b8051043a 0x80439386ed0192 0x6bc29e80250976 0x14fc0cf40258286)) (q (w 0x1c4438786e90e2e 0x70c01bc0250a7a 0xf12028c0250e3a 0x25d40438563032a) (w 0x208427385270a9a 0x14202cc209050a 0x5fa051c1430316 0x32611e8101041e)))) (q (q (q (w 0x2742068c14f068d 0x3441e2883507c6 0x17a431480c9050e 0x112c25d87170bee) (w 0x1c3c028843d0412 0x15d40a186e90a7a 0xa6c051865b006e 0x9429f86d5053e)) (q (w 0x3241a486168147 0x15344ba80870ac6 0xa1441084e700b2 0x112c25d87170146) (w 0x14429f86d50412 0x1ba429e870f006e 0x22ec2ba8143004a 0x960a180510412))) (q (q (w 0xdc414282630fb5 0x1460ac8a3e806f 0xf1a02cc2130515 0x4d404c408783d6) (w 0x28e14081828133 0x19418181490331 0x326089810680cb 0x135c26989e1036d)) (q (w 0xecc014859881a3 0x10452380c10b82 0x5e00b82130016 0x68410185790321) (w 0x60c02087be8053 0x19a2080c2f50542 0x41e15089c906e6 0x3363a784a90199))))) (q (q (q (q (w 0x3ce15080f3044d 0xc72093c503062d 0x52c27b414388b6 0x19618180650926) (w 0x4a0a5c00d0645 0x3404d4013801a 0x36006804a8137 0x3cc025c53d0ec5)) (q (w 0x1c6a066c74f019a 0x1b8a066c0cd13b6 0x336066814f8a8a 0xc2c3dc88f31599) (w 0x3343ed82ff00e2 0x33639c811304fe 0x9fc00e859b0e35 0x20a066c14f019a))) (q (q (w 0x20e10980a1014e 0x225a053c2130721 0x2ac41d414f8b1a 0x56615080a28157) (w 0x6020bcc27f0271 0x60620e895b119e 0x3320c5c1a30e91 0x192c0c540cd8a6e)) (q (w 0x63e0bc87628317 0x30c038824f01b9 0x6560c786e30323 0x65412883b10cd1) (w 0x63e0c786e30186 0x107c20d811301f1 0x1cac3aa87031576 0x49609286e3019a)))) (q (q (q (w 0x6563d8854f12b1 0x29a092c1130249 0x33409286e3072a 0x29c29f818e814f) (w 0x272c00d8658814f 0x1632092c1190256 0x29c39c81251166 0x1c6c0de8008824b)) (q (w 0x3343958763024a 0x2714044832c824b 0x4ae05387390232 0x137c09583e3064d) (w 0x4843b0867b0e8a 0x29c09287390232 0x4ac4ec871a8257 0x278a095c6e30426))) (q (q (w 0x2f402f418f849e 0x5241718064817b 0x2a8a032c30305d2 0x63c095414980e2) (w 0x1c6a095c0a70e72 0x230c3a2867b1382 0x1840954199851a 0x66409540618cd2)) (q (w 0x18408e81210ec2 0x18605381250e72 0x45c035825b01c1 0x29e06681d480d7) (w 0x18429a81790ea5 0x1ae035866c8243 0x49632583430315 0x9fc09c81d700d5))))))) (q (q (q (q (q (q (w 0x24090812500c2 0xa2406e406b814e 0xb7412d80710196 0x33403586d508a2) (w 0x18405380090a6a 0x19ec3a3406b8226 0x4862998060814f 0x7ec215406b80d6)) (q (w 0x19ec39f41258c6e 0x4e629c80608257 0xb74167406b80d6 0x155c2c787dd0317) (w 0x28402783208333 0x1ac0908198833f 0x33409d811300c2 0x1842c5818a80d7))) (q (q (w 0x192c29981408243 0x48445982b10486 0x112c1528535019a 0x33609c806100d6) (w 0x48636d89ed0e91 0x14cc0e7812b0cf6 0x184146806b0a6a 0x6f43a9412b819a)) (q (w 0x66629a87150a66 0x1c43c380650aa9 0x14cc2ab89ed04b6 0x19414487868343) (w 0x155c0d0825b00e2 0x16240c540658332 0x73c0cc80650242 0xa3403580610256)))) (q (q (q (w 0x1c417c4065819a 0x196035806500c2 0x1ae36e81590ea5 0x9dc4f689db0e3d) (w 0x18429a853300d6 0x4e403280cd0256 0x1960dd84f080c3 0x1d42035c1810211)) (q (w 0x15041ea40cd84ca 0x48609287b08213 0x11624e8045093d 0x4963a9853d0e49) (w 0x4ae36b853d0dcd 0x4e6390853d0e79 0x566393853d0eb9 0x27520c0c2970dc9))) (q (q (w 0xaa0ccc27d0396 0x1504331402b88de 0x11dc11141a18cba 0xa8403d88168377) (w 0x1d2429e872280f7 0x70e2a186d4837b 0x1e4c09682cb0e8d 0xa8c39341cb8fda)) (q (w 0x75e0128140839f 0xbcc2c0852501d1 0x13ec15080d113c2 0x7438f40e98332) (w 0x5f20f5c53d0e7a 0x161c12f846303c2 0x1c184872f0362 0x1840f581d704d2))))) (q (q (q (q (w 0x3c400d80de82fb 0x1c7a06fc58d0037 0x12bc03540f1804a 0x27c507406b80c2) (w 0x6c60f28060813f 0x7636b801d0da9 0xfbc201829d0021 0x12ac3f082c10056)) (q (w 0x1fa008c0610502 0x4c22180730676 0xee4204808f05ce 0x1c8a009c8f1076e) (w 0x1514392402b8a82 0x12d401540738a86 0x2c4196402b80c2 0x1fe030854713d2))) (q (q (w 0x1b5c33d89db0e1d 0x1504015808f80e6 0x1c5403980a48057 0x18425a873f0cf6) (w 0x20c4fb402b8056 0xa8402082130016 0x4942a286dd0083 0x20e2a5809c80e7)) (q (w 0x1b5a04ec18f0275 0x1cb2052c09d0082 0x943918a6d026e 0x4ec03080a50e5e) (w 0x1504039402b8056 0x1cc047802b00e7 0x15d42a380de8057 0x3c003811900c2)))) (q (q (q (w 0x82a039c0610056 0x15d41de808301ea 0x2d403987130056 0x1ce030802b001e) (w 0x20e4e282e70285 0x60436d870d14d9 0x362047c061077a 0xc2c00d80830176)) (q (w 0x1cc078811900e2 0x184015800f016a 0xabc105401b8cf6 0x9438f82a101ea) (w 0x18405a801b0386 0x6e01583bd001e 0x1ce015818f001d 0x3c024832b05b5))) (q (q (w 0xac1de80cd0502 0x20e00d873f00c2 0x153c0888923023d 0x2441db810507c6) (w 0x3640bd805f0cc6 0x9c17581190176 0xd7c0b385150772 0x11cc03986dd0426)) (q (w 0x2c2a382810106 0x6c02480cd0e96 0xac00783bd00c2 0x15042a186d68037) (w 0x19f2024c67b011e 0x3840cb810f03ea 0x1c4024824f02e2 0x5e400d40498616)))))) (q (q (q (q (q (w 0x1ce024805f892a 0x20e2a0853b0e5d 0x6c2fd800b028d 0x1c02484950123) (w 0x12603980610106 0x1cbc00081230e11 0x17403080250e3e 0x7d40f180ea80e7)) (q (w 0x4b40b2805300f6 0x1c3c09480c1002e 0x6643f3806902aa 0x82c0e781410542) (w 0x6c038830b00e6 0x84c0248025092a 0x2ac38f405380c2 0xbfc12e82d7004a))) (q (q (w 0x6c02480530616 0x14e02f8061092a 0x14c2a180850da9 0x17e24a801b0092) (w 0x14c01285430dcd 0x82a039c0610092 0x17e039804900be 0x14c02f85430561)) (q (w 0x125402981090092 0x27c48880a88093 0x151c0878079065a 0x1a8405082350016) (w 0x13a029c28100c2 0x14c16384150372 0x1fb42fd80270142 0xa04109800b0d42)))) (q (q (q (w 0x14e03080070122 0x9fc4fb8489033d 0x17e10981f30016 0x1224050804f0ef9) (w 0x9fc19686a10162 0x7cc02f813b0232 0x24402981cf014e 0x84c11a800b0a8e)) (q (w 0x29b2027c061000e 0x49433d81bd0956 0x14e0308049009e 0x84c0f9800b037d) (w 0xe9c029872d02fa 0x12ac23783570e4e 0x494109867b037a 0x13e0308049009e))) (q (q (w 0x14e07080bd01b5 0x1ce33d804f011d 0x1cc03cc30d0139 0x19f4106805a80e7) (w 0x14c0308007021e 0x1cc0c0824f00b7 0x6d2039c061009e 0x14c087867d041a)) (q (w 0x1cc36b824f00f7 0x23c02e804f809e 0x46419640738cf6 0x27a402f80b10276) (w 0x60405381cf0a8e 0x1cc0668061000e 0x17e030804f0092 0x17c127805b00f2))))) (q (q (q (q (w 0x6ec1b7809680b7 0x1a843b489ab09d6 0xa8433d872301da 0x152c39383a70426) (w 0x43c008405f8502 0x93c33d80530e46 0x13c005805f0dae 0x12402d87250e4e)) (q (w 0x58425580e88023 0x1c8c392804f0426 0x124030805b0cf6 0x13c0c88180809f) (w 0x1d4a008c0610022 0x4400f871f059a 0x1f5c027c0610092 0x6c4f6815280a7))) (q (q (w 0x184027801100a6 0x265c1e081c48037 0x60425782a113d2 0x184024801b019a) (w 0x52409d401b809e 0x14e00d824f00a6 0x6c12784210579 0x14c02480cd009e)) (q (w 0x524134404f80c2 0x184029820b009e 0x6e00d824f0022 0x6c00889c10e1d) (w 0x84c0b080e8809f 0x12400f872f0e4a 0x14e008801b00c2 0x58402984ab0005)))) (q (q (q (w 0x84c39287270e1e 0x7c00d872f0542 0xe03080490022 0x604127801b00f5) (w 0xe030804f0006 0x77c0fc89350b45 0xb1c14d81b90bda 0x2c08983210142)) (q (w 0x1d4c10989710eba 0x9fc3f686a1004e 0xef409580490a7a 0xc1d381eb0006) (w 0xc1de80410023 0x6c00986e48037 0x1b6200dc003061a 0xef4020401f803a))) (q (q (w 0x6c00f80278006 0x441d38003077a 0x9c13686d48023 0x276c095401b8022) (w 0xef400d801f8e3e 0x6e00880030a7a 0xef400d80f30055 0x8342e340278006)) (q (w 0x2744232865506fa 0x6ac08c8437001a 0x1b641de802b00c2 0x6c01386e50006) (w 0xef4008853d003e 0x17413b401b8006 0x4400f801b0022 0x46001853d077a))))))))) (q (q (q (q (q (q (q (q (w 0x18400884af0055 0x1d9c0bc8003077a 0x6e008804900c2 0x4400d84af0ea5) (w 0x184001853d0092 0x6e03880dc8023 0xe00180b90021 0x1842a3817701b9)) (q (w 0x1952008c0c50006 0xc0bc827f0382 0x19b200fc01100da 0x7c3a9812b00fa) (w 0x4402a806d0a82 0x184001853d077a 0x4e4325823e8023 0xc1de80110db2))) (q (q (w 0x5dc06d40118a8a 0x4408c80c50a8e 0x462a280610006 0xc3a881a30e8d) (w 0x3340d181da803f 0x440308003003e 0xc03a8722803f 0x72a013c67b0022)) (q (w 0x7c013800704fe 0x60403080030cf6 0xc3400fc0610022 0x46417583be804f) (w 0x4411287230772 0x1452015c0610006 0xc05182810452 0x151c3ad81770056)))) (q (q (q (w 0x4ec030801f0006 0x2ea00fc011004e 0x4740bd80e100c6 0x4ec00f83ff0caa) (w 0x442a38177004e 0x1d2200fc0610006 0xfc409040278cf6 0x1f1c133801704e2)) (q (w 0x664150815b0306 0x4ec09f80030016 0x94397870f0e4e 0x5e0088061003e) (w 0x185427280d31375 0x17b42f7881500d6 0x152c1f981890362 0x1cbc17a801700b2))) (q (q (w 0xc00587270e1e 0x7c09d813f004a 0x1eaa00bc0610022 0x4cc10481010042) (w 0xbd421088c507fa 0x5c0d7871f0e2e 0x94001800b0276 0x184008801f027e)) (q (w 0x8e408c807e802f 0x5c0308011004a 0x184008801f027e 0xffc3c5865c802f) (w 0x5a200fc011002e 0x85437740218762 0x2643f4831f0a5a 0x19f405381f7026a))))) (q (q (q (q (w 0x39413f81130192 0x1c00180010016 0x4409d8061003e 0x474036877a8057) (w 0x7c00383ff0cd6 0xae015801700c2 0xadc0e9829d02c5 0xa3400582370fc2)) (q (w 0x10600182090e6e 0x5c020853f004d 0xc015828d054e 0xffc3c58168804f) (w 0x9c38e80170022 0x104030801f0002 0x401380250e3e 0x18425d8061003e))) (q (q (w 0xd5408140038006 0x5e001822e8023 0x25d200fc0030319 0xc12a4027864a) (w 0xac00181748057 0x12625989688083 0xa840ae8ad30339 0x2bc02882c4809f)) (q (w 0xd4433c80230226 0x66c17d81250412 0x10400184730a82 0x14c17d872e80a7) (w 0x14e33d80250082 0xa601483730ca9 0x14c095801f0976 0x13ec0d640538082)))) (q (q (q (w 0x16e2a0874f00b3 0x1cac37180410096 0x10844b0405380a6 0x33c03483d280bb) (w 0x12ec1e984bd0542 0x19ec436820b13ce 0x1b5202fc421077a 0x6bc38f4061835e)) (q (w 0x14c020806100be 0x65202fc67b004a 0x4544b1829f06fe 0xb444d481130b7a) (w 0x24030c113050e 0x17c38d87550dc6 0x14e02980050cf6 0x50202fc69101f1))) (q (q (w 0x14dc299816f13ea 0x151c33d81e70cf6 0x29ea031c003002a 0x39c22585750b1e) (w 0x18c2ab867b0fc6 0x2fa031c00300a6 0x752034c2a102ba 0x151c03180090a6e)) (q (w 0xc12c406380a6 0x1ce2b38a7a80d7 0x18c2ab844b00d6 0xac4039406380a6) (w 0x1f94225867b0a6e 0x14e001806300a6 0x8b2031c00902dd 0xc11540738006)))))) (q (q (q (q (q (w 0x1e6001814c80eb 0x1f9203dc0030f69 0xc1bd407d8006 0x20e001814a80ff) (w 0xe12042c0030701 0xc1c4408f8006 0x25e00183928123 0xea04cc003073d)) (q (w 0xc00a403b8006 0x276001824a802b 0x51204fc0030499 0xc13140a18006) (w 0x29600183188147 0x142053c00301ed 0x3f44ea40038006 0x13c39c40518542))) (q (q (w 0x7f2054c5370272 0x2be03580ab8232 0xef402980a9047d 0x14c09d40a98082) (w 0x22840d640a98152 0x69c0d040b18e2a 0x13c0d5800d07a2 0x5402083bd0542)) (q (w 0x14dc02d404f8152 0x1d82027c04f0082 0x71c04a405b854a 0x22fa04ac2a102ae) (w 0xa842ab89b70a82 0x13c2a5804113d6 0x2e601581e8809f 0x18c1ca40bd8152)))) (q (q (q (w 0xf4411940bf8416 0x12f404c87810762 0x151c05482a10162 0x2c633d804f017a) (w 0x3061508287136d 0xa843e783d10041 0x12f433d820b0132 0x2f425d80690e4a)) (q (w 0x13c05480b1016a 0x122c1ce88468043 0x49c2ae84dd064a 0x26ac0e98a9b04ea) (w 0x1c9425e80210a96 0x8240348095136e 0x2c405a87270542 0x13c05480050976))) (q (q (w 0x1640f34021817a 0x7bc39540598cf6 0x16406080be8133 0x13c010867b017a) (w 0x13e21d83e48043 0x1cba02cc0f10e35 0x4e2054c72b004a 0x1543c840b1801e)) (q (w 0x15040928679018a 0x2f602082090042 0x12a01cc2e90071 0x840588021017a) (w 0x9411c404b80a6 0x14c058804b0e56 0x8ca025c67b0042 0x2405d83b106ea))))) (q (q (q (q (w 0xe205ec67b077a 0x10c05e807900ce 0x84058804b00b2 0x14dc010c67b00a6) (w 0x4ec05780208073 0x53a010c0530072 0x6ac08c886f001a 0x1b7427d80ff06fa)) (q (w 0x9409584bb0a82 0xef433d85370dc6 0x14c01086d90082 0x12e03e80aa8073) (w 0x19ec01c81530dc6 0x8602980210db2 0x1e5c06a806503b1 0x11cc3ed86250c7a))) (q (q (w 0x8425882090146 0x8201cc4fb0082 0x6cc3b140538a8a 0x10401085430ea6) (w 0x2fa032c67b00b2 0x22033c20b03ae 0x6940b940798422 0x35c04d8047048e)) (q (w 0x1a0408c807300fe 0x150c03c813b016a 0x10c02980a30082 0x11e010809d0122) (w 0x14c0108235003d 0x12c40568038803f 0x1c5438d80590082 0x150c33d87170dd2)))) (q (q (q (w 0x7c023801f0042 0xe429f80648073 0x8429c801f0042 0x7c0628084803f) (w 0x12e448e87328043 0xf2c015854105de 0x9ac06280210392 0x2672010c01f0e62)) (q (w 0x20c0394039822e 0x29c04d824702d6 0x52023c24f0083 0x196a029c0130116) (w 0x1b5415089c906e6 0xbec03d405380a6 0x272432e811703fa 0x14e02986d70542))) (q (q (w 0x1c4439c80210e41 0x1514010c0530db2 0x54063804680a7 0x9bc3ed890902da) (w 0x7c39180a3014a 0x52010c02100a6 0x43c02f40478192 0x99c068802b133a)) (q (w 0x1417082a10f8e 0x1952029c0210542 0xac08d88690072 0xe9c029870d0052) (w 0x133a014c01f0042 0xac4ce810f022e 0x1a411f40398542 0xa436c86ff0072))))))) (q (q (q (q (q (q (w 0xfc426d4029803e 0x1b8c08387388073 0x4f2014c5450052 0xa843e387270226) (w 0x14e01487210042 0x27406480410029 0x42020c6ed0186 0xe4037842312b6)) (q (w 0x1bb402084b90c4a 0x28c47087270e46 0x14c36b801f0e42 0x4601080290e56) (w 0x44010c53702dd 0x25c0c280728023 0x1e140a8402985ba 0x6043714039839a))) (q (q (w 0x5c05080888083 0x1c015807101ba 0xbec0088015002f 0x2411a80050352) (w 0x76c3a340538022 0x33202fc01f0e8a 0x1be15e80658a86 0x1e612783bd0ec2)) (q (w 0x93c21084a903a1 0x108403c80070bc6 0xef4029804100be 0x64c06540798022) (w 0x178c00f83bd092a 0x1c03f8151005e 0x7c00a803b013a 0xef4029804100f2)))) (q (q (q (w 0x93c037402f8022 0x28c085804d077a 0xbc38d87170dd2 0xef400480530082) (w 0x42017c0110842 0x174008404190da 0x96c014402f805e 0xbec01780150053)) (q (w 0x14e00f87a4809b 0xc1c1c3833f0ca9 0x14d429c86dd0412 0xa4029807d096e) (w 0xa6017804d002a 0x1ac047803900e5 0x163c017801f0316 0xa62ba80290aae))) (q (q (w 0x279c36a809f03a1 0x18c38981e70952 0x151c0088421077a 0xa600f8029005e) (w 0x29fc50840398082 0x4401780290072 0xa400780108053 0xb0a014c0b90023)) (q (w 0x274055402f80d6 0x38c33140398022 0x6ac059800d034e 0x14041a2400d8022) (w 0x1e842c080190aa2 0x119418084190862 0x1da020c2a10022 0xbf404083150062))))) (q (q (q (q (w 0x1b41cb8041025e 0xf4414182730cba 0x1c9c3928095076a 0x236c1048069001a) (w 0x15d408c81fd0056 0x4415080150016 0x2cc36e400d803e 0x1b5c0d582ef11ea)) (q (w 0x7c008800d0db6 0x1f8419e82c0801b 0x163414380110ed2 0x3415085750aae) (w 0x9d414282d28063 0x87c07685030a02 0x1b8c40e801d096a 0x7c00881b70db6))) (q (q (w 0xe4006800b0062 0x1b6c034873e8017 0xbc008400d803e 0x2e005854703aa) (w 0x77410d863d0089 0x79a00ec4fb08de 0x2a017c6d500d2 0x17c27d84b503da)) (q (w 0xc62a3800b077a 0x24c31e82b50119 0x28c0ee801d01f6 0x17c25a82a30532) (w 0xc40c084fb0a8e 0xb2200ec00b077a 0x9cc0b48041009e 0xdf427c83d10506)))) (q (q (q (w 0xa8c14c89750a3e 0x824003801d019a 0x7f401589b7012a 0x4400a8119016a) (w 0x2c1de805f096a 0x2a018c2a10a8e 0x3bc01640418c4e 0x138c270805104e6)) (q (w 0x2544db82c50062 0xa8402080290412 0xef402f82a30532 0x192016c5470016) (w 0xef40168181003a 0x57c013401d8016 0x10944db82c504ea 0x1da40e985030832))) (q (q (w 0xa425d82091356 0x163400580110542 0x15d42a3801d0aae 0x207445e80ec804f) (w 0x742ab8005004e 0x27403a4027803e 0x17a42ee803d025a 0x1894482819b015a)) (q (w 0xdc163826f04ea 0x28c01484bb0412 0x155c0058027046a 0x3200ec01f003a) (w 0x1d1429a873f0962 0xa4006c01f003a 0xb64598010804f 0xb402d82871211)))))) (q (q (q (q (q (w 0x44013801d0896 0x9e01a86dc8023 0xa14281850105a5 0x1d5448481f1005b) (w 0x137c10482a9000a 0x4425b802f0012 0xa4006800b003a 0x137c10480268063)) (q (w 0x4425b802f0012 0xa4006800b003a 0xb2013c0310a6a 0x233448481f1030e) (w 0x2426f82a9004e 0x82400684b7005e 0x7400580110052 0x1f3a004c039000a))) (q (q (w 0xac03880dd0f0a 0x6a005c015002e 0xac02c8067018a 0x2c2005c0090016) (w 0x2c00280c90172 0x14fc397400b8012 0xea006c0090a8a 0x4600483a7061e)) (q (w 0x16401282570001 0x2c24a800d0022 0xeba006c009003e 0x36005800d0012) (w 0x2c00680090ead 0x36019808e8017 0x2a008c0210015 0x163a006c009001a)))) (q (q (q (w 0x34021818b0576 0x1c4008800b04b6 0x168a005c00b0a66 0xcc01d400d80ae) (w 0xdd433640118012 0x240098373002a 0x4c0a3872e8027 0x1cf437380090eba)) (q (w 0x21a009c009000a 0x184430785af0eee 0x2554011803f05ee 0x12419b867911de) (w 0x2c0de815902ba 0xb6a00bc01f0012 0x14ec092401b850e 0x12ec104812b002e))) (q (q (w 0x2ea00ec0090016 0x1c02340218196 0x4c00280b1003a 0x8c006401d8012) (w 0x2dc086835102fe 0x36005815d0412 0x8603680210761 0x44c010800d0cd1)) (q (w 0x1d5446d874f0326 0x4ec29d801f0016 0x1b8a006c53303aa 0x14f4002800d0a66) (w 0x1cfa006c013003a 0x236c25b84b10a6a 0x42009c01f0016 0x162006c00d0a7e))))) (q (q (q (q (w 0x24006801181ce 0x642c689ca801b 0x1cbc13081e1000e 0x3422581eb0a8e) (w 0xa3c00140078012 0xedc1b0822107c6 0x154011831b05de 0x4c0ae867906a2)) (q (w 0x151c24a81930412 0x2c130825f0336 0x22f416d4003803e 0x22cc00980030db6) (w 0x14fc4598015003e 0x4da001c00d000e 0x22bc330401d803e 0x1cfc17e850b06ea))) (q (q (w 0x6421c801b003e 0x54009826103c2 0x1c001800d003a 0x2405787628007) (w 0x7c09b8014800f 0x14cc00d8744802b 0x1c00a801f0026 0x24008800d0006)) (q (w 0x25ea003c3a70007 0x49406289650832 0x40958209002e 0x2400187490972) (w 0x4e42a2801f0016 0x1d2425c80010152 0x2400380030ec6 0x1d4a006c01f0016)))) (q (q (q (w 0x6ac05982ef11de 0x7c004800b0e92 0x12e4000812b0152 0x2c00487490ec6) (w 0x15140038003003e 0x1d2425c80010152 0x2c004800d0ec6 0x600f8003000e)) (q (w 0x4c4169400d8a7a 0x127c27f84fd0ee2 0x4c26f846f02ba 0x137c15480030016) (w 0x3411d80be8023 0xc00080250e8a 0x14dc000c01f000e 0x1cc40308722800f))) (q (q (w 0x1c00080630e82 0xc00f8235000a 0x8d40028010801b 0x75400783f31216) (w 0x1c00080630a8e 0x7f2006c003001a 0x18404c401380d6 0x140068733030e)) (q (w 0x18c2a38535046a 0x360018001000e 0xc1f988690ca9 0x3c00981170a72) (w 0x1c031854703aa 0x36001800d0002 0x7c00085330e91 0x134c24f400f8012)))))))) (q (q (w 0x57411a80050022 0x1c031846f095a 0x2c001800f0002 0xc29987528007) (w 0xe00480010a6a 0xc006804b0001 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h12 h14 h28 h32 h44 h56 h58 h59 h64 h74 h76 h79 h100 h108 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1194,(R u14 Z2348 14),Z3635⟩,⟨(R u79 Z335 79),(R u32 Z1513 32),(R (R Z2563 u58 58) u178 178),Z3992⟩,⟨(R (R u14 Z693 14) u142 142),(R u100 Z1800 100),(R u56 Z2814 56),Z4094⟩,⟨(R (R Z1015 u28 28) u148 148),Z2020,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z37 1),Z1305,Z2388,Z3703⟩,⟨(R u14 Z465 14),(R u32 Z1560 32),(R (R Z2618 u59 59) u179 179),Z4021⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1874 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4124⟩,⟨(R u21 Z1057 21),(R u57 Z2076 57),Z3323,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3865⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u100 Z2681 100),Z4041⟩,⟨Z908,(R u101 Z1901 101),(R u123 (R u121 Z3039 121) 123),Z4142⟩,⟨(R u21 Z1083 21),Z2188,Z3424,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u21 Z1452 21),Z2481,Z3910⟩,⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R u100 Z1749 100),(R u56 Z2765 56),Z4060⟩,⟨Z954,(R u101 Z1941 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4165⟩,⟨(R u21 Z1141 21),(R (R Z2325 u105 105) u125 125),Z3505,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u56 (R u32 Z1200 32) 56),Z2361,Z3644⟩,⟨(R Z374 u136 136),(R u14 Z1517 14),Z2583,Z4002⟩,⟨(R u79 Z773 79),(R u100 Z1847 100),Z2832,Z4100⟩,⟨Z1022,(R Z2033 u36 36),Z3296,Z1022⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3755⟩,⟨(R u14 Z477 14),(R Z1579 u15 15),(R u56 Z2648 56),Z4026⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),(R u57 Z2925 57),Z4128⟩,⟨(R u85 Z1064 85),Z2135,Z3328,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1422,Z2429,Z3870⟩,⟨(R u76 Z547 76),Z1659,(R u100 Z2689 100),Z4045⟩,⟨Z925,(R u37 Z1907 37),(R (R Z3104 u108 108) u122 122),Z4147⟩,⟨(R u85 Z1105 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3430,(R u85 Z1105 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1462 21),Z2485,Z3915⟩,⟨(R u79 Z657 79),(R u100 Z1754 100),(R u56 Z2769 56),Z4081⟩,⟨Z962,(R u37 Z1961 37),Z3200,Z962⟩,⟨(R Z1154 u151 151),(R u14 Z2333 14),Z3521,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1232 u96 96) u120 120),Z2372,Z3651⟩,⟨Z406,Z1533,(R (R Z2592 u113 113) u122 122),Z4011⟩,⟨(R u32 (R u14 Z791 14) 32),(R u100 Z1863 100),(R Z2855 u120 120),Z4115⟩,⟨Z1037,(R u100 Z2048 100),(R (R Z3315 u96 96) u120 120),Z1037⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1339 u74 74) u89 89) u122 122),(R u79 Z2412 79),Z3767⟩,⟨Z512,(R u79 Z1598 79),(R u56 Z2654 56),Z4031⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩,⟨(R u85 Z1069 85),(R (R Z2142 u58 58) u170 170),Z3372,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1429,Z2444,Z3900⟩,⟨(R u79 Z557 79),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z4051⟩,⟨Z932,(R u37 Z1912 37),(R u57 Z3117 57),Z4152⟩,⟨(R u85 Z1110 85),(R u37 Z2281 37),Z3489,(R u85 Z1110 85)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u32 Z1501 32),Z2511,Z3982⟩,⟨(R u14 Z677 14),Z1782,Z2796,Z4085⟩,⟨Z971,(R u101 Z1985 101),(R (R Z3209 u122 122) u125 125),Z971⟩,⟨(R u85 Z1169 85),Z2340,Z3557,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1248 57),Z2382,Z3666⟩,⟨(R u1 Z420 1),Z1553,Z2606,Z4016⟩,⟨(R u79 (R u76 Z810 76) 79),(R (R u100 Z1868 100) u108 108),(R u56 Z2872 56),Z4119⟩,⟨Z1041,(R Z2061 u120 120),Z3319,Z1041⟩⟩,⟨⟨(R Z87 u74 74),Z1353,Z2416,Z3817⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1609 32),Z2662,Z4036⟩,⟨Z900,(R u101 Z1892 101),(R u123 (R u121 Z3029 121) 123),Z4138⟩,⟨(R u21 Z1077 21),(R (R (R (R Z2167 u74 74) u105 105) u108 108) u122 122),Z3385,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u76 Z1436 76),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3905⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z1729,(R u101 (R u85 Z2736 85) 101),Z4056⟩,⟨Z943,(R u101 Z1934 101),Z3166,Z4158⟩,⟨(R u21 Z1130 21),(R Z2299 u173 173),Z3498,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1507,Z2551,Z3986⟩,⟨(R u14 Z687 14),(R Z1788 u36 36),Z2806,Z4089⟩,⟨Z990,(R u101 Z2000 101),Z3231,Z990⟩,⟨Z1188,(R u14 Z2344 14),Z3610,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1196 32),(R u14 Z2349 14),Z3639⟩,⟨(R Z349 u69 69),(R u32 (R u14 Z1514 14) 32),(R (R Z2565 u58 58) u178 178),Z3996⟩,⟨(R (R u14 Z695 14) u142 142),(R u100 Z1801 100),(R u56 Z2815 56),Z4097⟩,⟨Z1016,(R u56 Z2025 56),(R Z3261 u125 125),Z1016⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2390,Z3750⟩,⟨(R u14 Z466 14),(R u32 Z1562 32),(R (R Z2620 u59 59) u179 179),Z4023⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4125⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3325,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3866⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R u100 Z2683 100),Z4042⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3040 121) 123),Z4143⟩,⟨(R u21 Z1085 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3425,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1456 21),(R Z2482 u108 108),Z3911⟩,⟨Z618,(R u100 Z1750 100),(R u56 Z2766 56),Z4062⟩,⟨Z956,Z1958,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4166⟩,⟨(R u21 Z1142 21),Z2329,Z3506,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u56 Z1201 56),Z2366,Z3645⟩,⟨Z401,Z1518,(R (R Z2588 u113 113) u122 122),Z4004⟩,⟨(R u79 Z775 79),(R u100 Z1848 100),Z2849,Z4101⟩,⟨Z1027,(R u100 Z2042 100),Z3302,Z1027⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1336 u89 89) u122 122),(R Z2408 u15 15),Z3756⟩,⟨(R u14 Z478 14),(R u79 Z1591 79),Z2649,Z4027⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1880 37),(R u57 Z2926 57),Z4130⟩,⟨(R u85 Z1065 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3351,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u76 Z1423 76),Z2435,Z3871⟩,⟨(R u76 Z548 76),(R u37 (R u1 Z1666 1) 37),(R u100 Z2693 100),Z4047⟩,⟨Z928,(R u37 Z1908 37),(R u57 Z3106 57),Z4148⟩,⟨(R u85 Z1106 85),(R (R Z2218 u105 105) u108 108),Z3445,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1481 85),(R Z2486 u108 108),Z3916⟩,⟨(R u79 Z660 79),Z1758,Z2770,Z4082⟩,⟨Z967,(R u37 Z1969 37),(R (R Z3205 u122 122) u125 125),Z967⟩,⟨(R u85 Z1156 85),Z2335,Z3522,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1239 57),(R Z2378 u78 78),Z3661⟩,⟨(R u1 Z408 1),Z1544,(R Z2593 u122 122),Z4012⟩,⟨(R u32 (R u14 Z793 14) 32),(R (R u100 Z1865 100) u108 108),(R u56 Z2862 56),Z4116⟩,⟨Z1038,(R u100 Z2050 100),(R (R Z3316 u96 96) u120 120),Z1038⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1340 u74 74) u122 122),Z2413,Z3773⟩,⟨Z528,(R u79 Z1599 79),Z2656,Z4032⟩,⟨Z897,(R u101 Z1889 101),(R u123 (R u121 Z3026 121) 123),Z4134⟩,⟨(R u85 Z1073 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3378,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u76 Z1430 76),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3901⟩,⟨(R u76 Z597 76),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z4052⟩,⟨Z934,(R u37 Z1913 37),(R u57 Z3118 57),Z4153⟩,⟨(R u85 Z1111 85),(R u37 Z2284 37),Z3491,(R u85 Z1111 85)⟩⟩,⟨⟨(R u14 Z261 14),(R u32 (R u14 Z1503 14) 32),Z2541,Z3983⟩,⟨(R u14 Z681 14),Z1784,Z2797,Z4086⟩,⟨Z985,(R u101 Z1986 101),(R Z3210 u122 122),Z985⟩,⟨(R u85 Z1171 85),Z2341,Z3559,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1251 57),Z2383,Z3668⟩,⟨(R Z429 u137 137),(R u32 Z1554 32),Z2613,Z4017⟩,⟨(R u79 Z812 79),(R (R u100 Z1869 100) u108 108),(R u56 Z2875 56),Z4121⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),Z3320,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1355,(R u79 Z2417 79),Z3823⟩,⟨(R u79 (R u76 Z539 76) 79),(R u32 Z1614 32),(R u56 Z2665 56),Z4037⟩,⟨Z901,(R u101 Z1894 101),(R u123 (R u121 Z3036 121) 123),Z4139⟩,⟨(R u21 Z1078 21),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3412,(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u76 Z1440 76),Z2475,Z3907⟩,⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z1732,(R u101 (R u85 Z2742 85) 101),Z4057⟩,⟨Z944,(R u101 Z1936 101),Z3168,Z4159⟩,⟨(R u21 Z1131 21),(R u101 Z2304 101),Z3500,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u14 Z1510 14),Z2557,Z3989⟩,⟨(R u14 Z688 14),(R u100 Z1796 100),(R u56 Z2811 56),Z4090⟩,⟨(R (R Z1011 u28 28) u148 148),Z2009,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u56 Z1189 56),(R u14 Z2345 14),Z3612,(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u56 (R u32 Z1197 32) 56),Z2356,Z3641⟩,⟨Z353,(R u32 Z1515 32),(R (R Z2567 u58 58) u178 178),Z3998⟩,⟨(R u79 Z751 79),Z1817,Z2823,Z4098⟩,⟨Z1020,Z2026,Z3291,Z1020⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2394,Z3752⟩,⟨Z469,Z1566,(R Z2643 u113 113),Z4024⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1876 37),(R u57 Z2923 57),Z4126⟩,⟨(R u85 Z1060 85),Z2086,Z3326,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2427 79),Z3867⟩,⟨(R u79 (R u76 Z545 76) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u100 Z2687 100),Z4043⟩,⟨Z923,Z1905,(R u123 (R u121 Z3041 121) 123),Z4145⟩,⟨(R u85 Z1103 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3427,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1458 21),(R Z2483 u108 108),Z3912⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1752 100),(R u56 Z2767 56),Z4063⟩,⟨Z957,(R u37 Z1959 37),Z3198,Z4167⟩,⟨(R u21 Z1143 21),Z2330,Z3517,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 (R u32 Z1202 32) 56),Z2367,Z3647⟩,⟨Z403,(R u14 Z1519 14),(R (R Z2589 u113 113) u122 122),Z4007⟩,⟨(R u79 Z776 79),(R u100 Z1850 100),Z2850,Z4102⟩,⟨Z1028,(R u100 Z2044 100),(R (R Z3312 u96 96) u120 120),Z1028⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1337 u74 74) u89 89) u122 122),Z2409,Z3757⟩,⟨Z479,(R u79 Z1595 79),Z2651,Z4028⟩,⟨Z883,(R u37 Z1882 37),(R u57 Z2927 57),Z4131⟩,⟨(R u85 Z1066 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3357,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1424,Z2437,Z3872⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1672 1) 37),(R Z2695 u120 120),Z4048⟩,⟨Z929,(R u37 Z1910 37),(R u57 Z3111 57),Z4149⟩,⟨(R u85 Z1107 85),Z2276,Z3449,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u85 Z1487 85),(R Z2487 u108 108),Z3917⟩,⟨(R (R Z669 u69 69) u78 78),Z1763,Z2771,Z4083⟩,⟨Z969,(R u37 Z1970 37),(R (R Z3206 u122 122) u125 125),Z969⟩,⟨(R u85 Z1159 85),(R u14 Z2336 14),Z3524,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R Z2379 u78 78),Z3663⟩,⟨(R u1 Z414 1),(R (R Z1547 u78 78) u96 96),Z2594,Z4014⟩,⟨(R u32 Z797 32),(R (R u100 Z1866 100) u108 108),(R u56 Z2863 56),Z4117⟩,⟨Z1039,Z2052,Z3317,Z1039⟩⟩,⟨⟨(R u65 Z68 65),Z1341,Z2414,Z3774⟩,⟨Z532,(R Z1601 u96 96),(R u56 Z2658 56),Z4033⟩,⟨Z898,(R u101 Z1890 101),(R u123 (R u121 Z3027 121) 123),Z4135⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3380,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,(R u76 Z1434 76),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u76 Z599 76),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z4054⟩,⟨Z936,(R u101 Z1932 101),Z3129,Z4156⟩,⟨(R u85 Z1112 85),(R u37 Z2287 37),Z3495,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1504 32),Z2547,Z3984⟩,⟨(R u14 Z683 14),Z1785,(R Z2802 u120 120),Z4087⟩,⟨Z988,(R u101 Z1987 101),Z3211,Z988⟩,⟨Z1182,(R u14 Z2342 14),Z3560,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1256,Z2385,Z3670⟩,⟨(R u65 Z443 65),(R u32 Z1557 32),(R (R Z2615 u59 59) u179 179),Z4018⟩,⟨(R u76 Z821 76),(R (R u100 Z1870 100) u108 108),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4122⟩,⟨(R u21 Z1046 21),(R u57 Z2070 57),Z3321,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1358,(R u79 Z2418 79),Z3825⟩,⟨(R u76 Z541 76),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u100 Z2676 100),Z4039⟩,⟨Z903,(R u101 Z1896 101),(R u123 (R u121 Z3037 121) 123),Z4140⟩,⟨(R u21 Z1080 21),Z2170,Z3418,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1442 u96 96),Z2476,Z3908⟩,⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z1734 u36 36),Z2753,Z4058⟩,⟨Z945,(R u101 Z1937 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4160⟩,⟨(R u21 Z1133 21),(R u101 Z2311 101),Z3501,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1511 32),Z2560,Z3990⟩,⟨(R u14 Z690 14),(R u100 Z1797 100),(R u56 Z2812 56),Z4091⟩,⟨(R (R Z1013 u28 28) u148 148),Z2011,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2346,Z3613,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1199 32),Z2358,Z3642⟩,⟨Z369,(R u32 (R u14 Z1516 14) 32),Z2579,Z4000⟩,⟨(R u79 Z772 79),(R u100 Z1845 100),Z2824,Z4099⟩,⟨Z1021,(R u56 Z2031 56),Z3293,Z1021⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2399,Z3754⟩,⟨(R u14 Z476 14),Z1571,Z2647,Z4025⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1878 37),(R u57 Z2924 57),Z4127⟩,⟨(R u85 Z1061 85),Z2117,Z3327,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1388 u89 89),(R u79 Z2428 79),Z3868⟩,⟨(R u76 Z546 76),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2688,Z4044⟩,⟨Z924,(R u37 Z1906 37),Z3052,Z4146⟩,⟨(R u85 Z1104 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3428,(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u21 Z1461 21),(R Z2484 u108 108),Z3913⟩,⟨(R u79 Z656 79),(R u100 Z1753 100),(R u56 Z2768 56),Z4064⟩,⟨Z959,(R u37 Z1960 37),Z3199,Z959⟩,⟨(R u21 Z1144 21),Z2332,Z3519,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1230 u96 96) u120 120),Z2369,Z3649⟩,⟨Z404,(R u14 Z1520 14),(R (R Z2591 u113 113) u122 122),Z4008⟩,⟨Z777,(R u100 Z1857 100),Z2852,Z4114⟩,⟨Z1033,Z2046,(R (R Z3314 u96 96) u120 120),Z1033⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1338 u74 74) u89 89) u122 122),Z2411,Z3765⟩,⟨(R Z483 u12 12),(R u79 Z1596 79),(R u56 Z2652 56),Z4029⟩,⟨Z894,(R u37 Z1885 37),(R u57 Z2928 57),Z4132⟩,⟨(R u85 Z1068 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3359,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u76 Z1428 76),Z2439,Z3899⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1677 1) 37),Z2700,Z4049⟩,⟨Z930,(R u37 Z1911 37),(R u57 Z3112 57),Z4151⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),Z3488,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1500,(R u57 Z2490 57),Z3981⟩,⟨(R u14 Z674 14),Z1765,Z2778,Z4084⟩,⟨Z970,(R u37 Z1972 37),(R (R Z3207 u122 122) u125 125),Z970⟩,⟨(R u85 Z1167 85),(R u14 Z2339 14),Z3525,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1245 57),(R Z2381 u78 78),Z3665⟩,⟨(R u1 Z415 1),(R (R Z1550 u78 78) u96 96),Z2604,Z4015⟩,⟨(R u79 (R u76 Z808 76) 79),(R u100 Z1867 100),(R u56 Z2869 56),Z4118⟩,⟨Z1040,(R u100 Z2055 100),Z3318,Z1040⟩⟩,⟨⟨(R u65 Z71 65),Z1352,(R u79 Z2415 79),Z3816⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1608 32),(R u56 Z2660 56),Z4034⟩,⟨Z899,(R u101 Z1891 101),(R u123 (R u121 Z3028 121) 123),Z4136⟩,⟨Z1076,(R (R (R (R Z2166 u74 74) u105 105) u108 108) u122 122),Z3384,Z1076⟩⟩,⟨⟨Z147,Z1435,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u76 (R Z612 u74 74) 76),Z1712,(R u37 (R u21 Z2720 21) 37),Z4055⟩,⟨Z941,(R u101 Z1933 101),Z3158,Z4157⟩,⟨Z1129,(R u37 Z2290 37),Z3496,Z1129⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1506 14),Z2548,Z3985⟩,⟨(R u14 Z684 14),(R Z1787 u36 36),(R Z2803 u120 120),Z4088⟩,⟨Z989,(R u101 Z1996 101),Z3227,Z989⟩,⟨(R u32 Z1187 32),Z2343,Z3606,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1288,Z2387,Z3689⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R u32 Z1558 32),(R (R Z2616 u59 59) u179 179),Z4020⟩,⟨Z830,(R u37 Z1873 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4123⟩,⟨(R u21 Z1050 21),(R u57 Z2074 57),Z3322,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3854⟩,⟨(R u76 Z542 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2677,Z4040⟩,⟨Z906,(R u101 Z1898 101),(R u123 (R u121 Z3038 121) 123),Z4141⟩,⟨(R u21 Z1081 21),Z2181,Z3420,(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1449 21),Z2477,Z3909⟩,⟨(R (R u76 Z616 76) u108 108),(R Z1735 u36 36),(R u56 Z2764 56),Z4059⟩,⟨Z946,(R u101 Z1939 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4161⟩,⟨(R u21 Z1140 21),(R u101 Z2317 101),Z3503,(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 (R u14 Z1512 14) 32),(R (R Z2562 u58 58) u178 178),Z3991⟩,⟨(R (R u14 Z692 14) u142 142),(R u100 Z1799 100),(R u56 Z2813 56),Z4092⟩,⟨(R (R Z1014 u28 28) u148 148),(R u56 Z2019 56),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u32 Z1193 32),(R u14 Z2347 14),Z3632,(R u32 Z1193 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
