import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2690492 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 44535120437257) (lf 1062977070778040484)) (node (node (lf 110510650499205) (lf 1753174) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446957) (lf 14966972559) (lf 7584210991)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 990910679573217476) (lf 16980599003)) (node (lf 1297089473536073744) (lf 4362469408) (lf 139103322218715) (lf 3244315))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 8560262142083443753096) (lf 9076870068535266394278)) (node (node (lf 112161729912964) (lf 138549740404776) (lf 112161729912964) (lf 112161729912964)) (lf 97318390276241) (lf 62127843385361) (lf 62129856716849)) (node (lf 12282175639) (lf 105565197238424) (lf 9076798002144061571222) (lf 141304224653501)) (node (lf 55528894308389) (lf 55530236715013) (lf 12913153249393756520526) (lf 3260711))) (node (node (node (lf 10134560903) (lf 1179664) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 6241755149) (lf 1080992019110232232)) (node (node (lf 2951623176328392572936) (lf 126456051843126) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11289668611578937106450) (lf 123709085556881) (lf 8892402629997261095088)) (node (lf 17593863946248) (lf 68723839311931) (lf 1008925627905540248) (lf 141303419248833)) (node (lf 1026915284316102788) (lf 125908377182341) (lf 53332488618016) (lf 3309875))) (node (node (node (lf 40133852209157) (lf 100065759117336) (lf 40133852209157) (lf 40133852209157)) (lf 11745419407) (lf 7449747535) (lf 132507057823949)) (node (node (lf 12013707411) (lf 131954818023496) (lf 12013707411) (lf 12013707411)) (lf 12685058197) (lf 14430150867) (lf 2056403)) (node (lf 10403111055) (lf 139100905971885) (lf 16846119067) (lf 3178761)) (node (lf 100617059377319) (lf 127007486189767) (lf 15436906723) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 26391030841352) (lf 43985364631560) (lf 1892455)) (node (node (lf 92919001391241) (lf 1966192) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 53331750412361) (lf 13503521126143398363182)) (node (node (lf 47830433718279) (lf 131956831289446) (lf 47830433718279) (lf 47830433718279)) (lf 12282405017) (lf 990910679573102740) (lf 2072701)) (node (lf 12953329809) (lf 17248559295) (lf 139103322218701) (lf 3178785))) (node (node (node (lf 11074183301) (lf 3260781) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 181425459019852) (lf 9076870067985174806694)) (node (node (lf 96216999387271) (lf 116560312827956) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 101553901350691461298487312) (lf 62129789599792)) (node (lf 118209782161559) (lf 8254890043) (lf 123709622509781) (lf 1153060609606910140)) (node (lf 55528894275589) (lf 11953868503918762827780) (lf 15101321431) (lf 3195179))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 15906513101) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 116561118134336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550856883) (lf 132505178546321) (lf 1007715)) (node (lf 10268876937) (lf 68723839311917) (lf 6241869907) (lf 141303352131776)) (node (lf 25841275035655) (lf 1630279) (lf 123709890961569) (lf 3309885))) (node (node (node (lf 40134926016521) (lf 117657945423896) (lf 40134926016521) (lf 40134926016521)) (lf 16040452239) (lf 7449862223) (lf 132507057627309)) (node (node (lf 12013756563) (lf 125358553464916) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 14430134419) (lf 1728691)) (node (lf 999903581619568790) (lf 12953575611) (lf 68725987057755) (lf 3178765)) (node (lf 127005875314855) (lf 127007083520135) (lf 55531981545509) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3244383) (lf 1089541) (lf 1089541)) (lf 15637749927) (lf 119311039013063) (lf 60480052543558)) (node (node (lf 6198790635083801870468) (lf 105564391079976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494649641645491191824) (lf 62127843434513) (lf 131407143362735)) (node (lf 10256632912558071889926) (lf 12953493673) (lf 52232641372183) (lf 68727664902236)) (node (lf 123708011454617) (lf 17248559281) (lf 1826911) (lf 3326241))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 14631420108) (lf 132506789404873)) (node (node (lf 113811198713999) (lf 126455917625396) (lf 113811198713999) (lf 113811198713999)) (lf 8855301943827497320616) (lf 114912858284177) (lf 132507192107185)) (node (lf 12282159239) (lf 16845873339) (lf 123709622509721) (lf 8255299679)) (node (lf 95119098552453) (lf 125907840344261) (lf 1843297) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 13758931085) (lf 62129722466349)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 8855446076609906966672) (lf 811059)) (node (lf 12550627475) (lf 11658900734477227950124) (lf 14967087323) (lf 3227907)) (node (lf 56627600613383) (lf 47833655336967) (lf 9445746397716005191840) (lf 3195205))) (node (node (node (lf 84122371432583) (lf 131951596797976) (lf 84122371432583) (lf 84122371432583)) (lf 26941189333009) (lf 14027448519) (lf 139104127393965)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (lf 30239925518358) (lf 51132995625029) (lf 16577650871)) (node (lf 1318945) (lf 12819325111) (lf 68725987057741) (lf 3244303)) (node (lf 127005338427527) (lf 127008023044231) (lf 55531914428452) (lf 3342667)))) (node (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 7969930299079227113608) (lf 131407277777063)) (node (node (lf 1206988890464952324) (lf 123156577386536) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 106114751783057) (lf 62128917192781) (lf 131407076245678)) (node (lf 10268893331) (lf 105565331554472) (lf 51682885550102) (lf 141304224768237)) (node (lf 29140078370853) (lf 55530505183301) (lf 6510338135) (lf 3326245))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 7315529805) (lf 132506789388457)) (node (node (lf 927837190414786694) (lf 116560447045686) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 123709085556937) (lf 141303419347153)) (node (lf 1253401) (lf 16845856923) (lf 119311307448473) (lf 901214)) (node (lf 125906229502117) (lf 125907571875973) (lf 53332555735073) (lf 3260721))) (node (node (node (lf 40134925950983) (lf 138548129792016) (lf 40134925950983) (lf 40134925950983)) (lf 11879702695) (lf 8707854109071898083468) (lf 13429734148748914294828)) (node (node (lf 5570224147) (lf 117661166649416) (lf 5570224147) (lf 5570224147)) (lf 3557179428) (lf 5704933395) (lf 2023651)) (node (lf 10805797015) (lf 139100906021045) (lf 14967070931) (lf 3293443)) (node (lf 10846928735012546469894) (lf 12027664488512367419398) (lf 1859683) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 1490998) (lf 110511187370119) (lf 110511187370119)) (lf 35737416605737) (lf 14966972615) (lf 7584211047)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 12282388631) (lf 6174711876) (lf 8389615707)) (node (lf 53330676293649) (lf 35738221944865) (lf 12839492374438441861196) (lf 3227927)) (node (lf 1035927981531652230) (lf 1646665) (lf 130307766132901) (lf 3162451))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 43985364631620) (lf 1044961022799544484)) (node (node (lf 92919001325701) (lf 1835104) (lf 92919001325701) (lf 92919001325701)) (lf 35737416572945) (lf 16040714383) (lf 7449927759)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 9076653868811560468630) (lf 990910679573217428) (lf 16980598971)) (node (lf 10805780625) (lf 35738154827808) (lf 139103053766869) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (lf 1532077) (lf 647245) (lf 8781695141208057757862)) (node (node (lf 1216014781417381894) (lf 100067638165556) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 132503030833321) (lf 62128917192721) (lf 62129722499121)) (node (lf 14429659287) (lf 1531963) (lf 9076770979996205891734) (lf 141304224522429)) (node (lf 55528088969221) (lf 55531042086981) (lf 123710025195735) (lf 3309863))) (node (node (node (lf 11208302727) (lf 92368640737296) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 3984911095072614285324) (lf 1080992018976014504)) (node (node (lf 2951695233922430500872) (lf 131953610063926) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12282405043) (lf 132505178579089) (lf 9445818464107209818288)) (node (lf 2147688456) (lf 68723570860085) (lf 1008925627771322520) (lf 141304157569248)) (node (lf 1026919682631049348) (lf 954875284611965060) (lf 123710025212121) (lf 3326259))) (node (node (node (lf 40134925950981) (lf 105563317338136) (lf 40134925950981) (lf 40134925950981)) (lf 16040452263) (lf 6375989319) (lf 132507057823917)) (node (node (lf 14161191059) (lf 138551887888456) (lf 14161191059) (lf 14161191059)) (lf 12148056213) (lf 14698586323) (lf 2056371)) (node (lf 14966513807) (lf 864795044787683500) (lf 9224371956933029675162) (lf 3227913)) (node (lf 96218610196615) (lf 113812943986823) (lf 1876069) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (lf 26391030824968) (lf 43985364615176) (lf 61029808365639)) (node (node (lf 110511187435657) (lf 2064508) (lf 110511187435657) (lf 110511187435657)) (lf 91880723694654925561987088) (lf 62127843434569) (lf 132507192058063)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 12953510057) (lf 1761367) (lf 68727732019293)) (node (lf 15100813457) (lf 12953559217) (lf 139103053717709) (lf 3211553))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 1695949) (lf 132506789404901)) (node (node (lf 113809185431687) (lf 117659824472116) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607913) (lf 101553901350691461298454544) (lf 62129655382064)) (node (lf 12282159251) (lf 549472143847866394) (lf 119311441764553) (lf 1153060609606779068)) (node (lf 10773132750418941878276) (lf 11953940561512800755716) (lf 15101321423) (lf 3244331))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 14027432077) (lf 62129722662957)) (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388627) (lf 132506252353681) (lf 1007699)) (node (lf 7969714099905612644488) (lf 68723570810925) (lf 8255152219) (lf 3162371)) (node (lf 56628003282983) (lf 47834058006599) (lf 141302345474209) (lf 3326269))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715618958) (lf 6375989263) (lf 139104127590605)) (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 14698569875) (lf 1126035161941164210)) (node (lf 999903581619568782) (lf 106115691372719) (lf 68725718605909) (lf 3195149)) (node (lf 127004935774343) (lf 127008023109831) (lf 59930162274341) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (lf 97318121808009) (lf 128107132035271) (lf 60480052543526)) (node (node (lf 7379454317793297612932) (lf 109962437656616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751783081) (lf 53331750395977) (lf 131957436235982)) (node (lf 10256777027746147745798) (lf 12953493657) (lf 51682885648454) (lf 68727664902204)) (node (lf 123708011454609) (lf 9445602264933595480224) (lf 53332690034775) (lf 3178789))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 1679437) (lf 132506789404841)) (node (node (lf 11745222791) (lf 131953475846196) (lf 11745222791) (lf 11745222791)) (lf 1466419) (lf 132506252353743) (lf 132507191877809)) (node (lf 14429642887) (lf 12819325083) (lf 119311441666201) (lf 8188182622)) (node (lf 125905692598437) (lf 112713432342661) (lf 53332690051153) (lf 3178801))) (node (node (node (lf 1122313) (lf 125353990062096) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 15906611405) (lf 68726792429645)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 33538661834789) (lf 1728595) (lf 679987)) (node (lf 14698111123) (lf 11658900736126696718380) (lf 14832853203) (lf 3252619)) (node (lf 30239724199943) (lf 56629748359175) (lf 9445746397716005126304) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 138548666662936) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688745) (lf 14966989007) (lf 1080994217999302828)) (node (node (lf 99516071190661) (lf 125358687682646) (lf 99516071190661) (lf 99516071190661)) (lf 3691298838) (lf 50583239802948) (lf 135805122822326)) (node (lf 35736342700049) (lf 12819292335) (lf 68725718556749) (lf 3260687)) (node (lf 127005875298439) (lf 963883583378350214) (lf 59380406452260) (lf 3178833)))) (node (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 1207006484530044932) (lf 125355600674856) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 132504104607919) (lf 53331750395921) (lf 1974385)) (node (lf 100615582834835) (lf 105565331554456) (lf 118211661586583) (lf 141304224768189)) (node (lf 24741763391493) (lf 42336097181701) (lf 6510338127) (lf 3162407))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 6241755205) (lf 128108474212521)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 132505178579145) (lf 132507057660081)) (node (lf 18143619768329) (lf 9224227824150620029082) (lf 123709622395033) (lf 141304224686305)) (node (lf 125905692565637) (lf 125908377247941) (lf 53332622934096) (lf 3309873))) (node (node (node (lf 13745036271621) (lf 1245208) (lf 13745036271621) (lf 13745036271621)) (lf 11879702671) (lf 1695823) (lf 13429788193594314162220)) (node (node (lf 369322658980085779) (lf 123158724870216) (lf 369322658980085779) (lf 369322658980085779)) (lf 4026966052) (lf 6107619411) (lf 2023635)) (node (lf 10805797007) (lf 106115557138605) (lf 16846151899) (lf 3318163)) (node (lf 10847144907794660253702) (lf 12027736546106405347334) (lf 6913040483) (lf 3162439))) (node (node (node (lf 110512261111943) (lf 1572928) (lf 110512261111943) (lf 110512261111943)) (lf 26941055115281) (lf 16040714439) (lf 62129856897103)) (node (node (lf 810731505810817156) (lf 125359358771296) (lf 810731505810817156) (lf 810731505810817156)) (lf 12819292327) (lf 121510599237843) (lf 8389615675)) (node (lf 1297071879269580816) (lf 4362567728) (lf 12839492372788973043788) (lf 3277079)) (node (lf 1384489) (lf 44535120453701) (lf 128108474179749) (lf 3227987))))) (node (node (node (node (node (lf 155655) (lf 3195229) (lf 155655) (lf 155655)) (lf 26391030841380) (lf 360328107062231048) (lf 1062975421309026468)) (node (node (lf 110511187370117) (lf 1867876) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446953) (lf 8781650092566125265038) (lf 7449927727)) (node (node (lf 47830433718291) (lf 131956697071716) (lf 47830433718291) (lf 47830433718291)) (lf 12953510069) (lf 972894631594852500) (lf 16846119099)) (node (lf 12953329817) (lf 12953575613) (lf 123709890928845) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 745549) (lf 9076843046387410583718)) (node (node (lf 1216014783430647814) (lf 105565196386356) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106114751766673) (lf 101553310987325458780586000) (lf 62129789829200)) (node (lf 100615582834823) (lf 4094124083) (lf 9076798002144061472918) (lf 139104127525053)) (node (lf 29140078338053) (lf 46734412128261) (lf 15101321435) (lf 3326247))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 14027432133) (lf 1941613)) (node (node (lf 2951695242168969052172) (lf 138550679928886) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12550840499) (lf 132506252353737) (lf 9445818464106941382832)) (node (lf 10268893333) (lf 35738221977645) (lf 1794139) (lf 141304157569216)) (node (lf 1368103) (lf 1026932878649892996) (lf 141302345490649) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 12819226767) (lf 7449731143) (lf 139104396091597)) (node (node (lf 12013723795) (lf 117661971955796) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 14295916691) (lf 1859795)) (node (lf 855771900466610318) (lf 1135012671898730668) (lf 1810525) (lf 3293449)) (node (lf 127005338443943) (lf 127008023060679) (lf 59930162520133) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 11342766245) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 110512261177481) (lf 98967321215016) (lf 110512261177481) (lf 110512261177481)) (lf 91882494649641645491191848) (lf 62128917192783) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 138554572243056) (lf 47832446984211) (lf 47832446984211)) (lf 12953510041) (lf 52232641470487) (lf 68727731888189)) (node (lf 15101075617) (lf 12953559201) (lf 1008927827197329612) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 1794253) (lf 128108608659657)) (node (node (lf 11745239183) (lf 123157382692916) (lf 11745239183) (lf 11745239183)) (lf 132503030800529) (lf 123709085573321) (lf 141303419363565)) (node (lf 14429642899) (lf 12819341499) (lf 119311441764505) (lf 1139548160517701820)) (node (lf 10773348923201055662084) (lf 11953940565911115702276) (lf 14967070935) (lf 3260715))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 14832738501) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 123158187999296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550824083) (lf 8855446076609906966728) (lf 1007667)) (node (lf 155037179535378) (lf 11658630518499585720364) (lf 6376087635) (lf 3187075)) (node (lf 30239321546759) (lf 56630151028807) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 125354526933016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 7449731087) (lf 139104127590573)) (node (node (lf 7748434236364146507923) (lf 131955623329876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691397158) (lf 981902380739747986) (lf 16577781975)) (node (lf 999903581619536014) (lf 12953575607) (lf 53332555767885) (lf 3244301)) (node (lf 100617059360903) (lf 118211393151111) (lf 59380406698052) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3293535) (lf 4630585349) (lf 4630585349)) (lf 11342749833) (lf 119311039013001) (lf 56631426072614)) (node (node (lf 7379454317793767399558) (lf 116559507521576) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 97318524493969) (lf 62127843418185) (lf 131957436235950)) (node (lf 10256777044238889312262) (lf 12148088985) (lf 51682885648406) (lf 68727664771132)) (node (lf 1008911880453030032) (lf 1613893) (lf 6510338139) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (lf 4094009357) (lf 5436448837) (lf 128108608430249)) (node (node (lf 13892706439) (lf 105565330604086) (lf 13892706439) (lf 13892706439)) (lf 3691421747) (lf 123709085573265) (lf 132507057856721)) (node (lf 14429905047) (lf 16845889723) (lf 123709622493385) (lf 999534)) (node (lf 125906229469349) (lf 125908377215173) (lf 53332690051105) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 126453501706256) (lf 22541666164743) (lf 22541666164743)) (lf 7449468967) (lf 14832738445) (lf 68726792429613)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 32988906012708) (lf 5839167571) (lf 67076786634802)) (node (lf 14698373275) (lf 106115557187765) (lf 16846135515) (lf 3260675)) (node (lf 56628540203047) (lf 56630687948871) (lf 9445746397715736690848) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 1376296) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622097) (lf 16040730831) (lf 1135039063399170220)) (node (node (lf 117108257235077) (lf 126458199326806) (lf 117108257235077) (lf 117108257235077)) (lf 12819292339) (lf 6174711890) (lf 2056315)) (node (lf 53328528744465) (lf 864796144299327662) (lf 12839366271999406669900) (lf 3162391)) (node (lf 819750800968704134) (lf 1035941177416278150) (lf 130307497681093) (lf 3211601)))) (node (node (node (node (lf 10000343173) (lf 3195235) (lf 10000343173) (lf 10000343173)) (lf 483375) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 94567664820356) (lf 126455112319016) (lf 94567664820356) (lf 94567664820356)) (lf 132503030849681) (lf 62128917192777) (lf 62129856946257)) (node (lf 118207768879251) (lf 100067639099544) (lf 9076798002144061571270) (lf 139105067180253)) (node (lf 55528357437477) (lf 55531042054213) (lf 6376087639) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 7315497029) (lf 132506789159081)) (node (node (lf 44532435656713) (lf 123157516910646) (lf 44532435656713) (lf 44532435656713)) (lf 3691405331) (lf 114912724066449) (lf 9445818464107210014928)) (node (lf 2147688470) (lf 1548349) (lf 1008925627905638552) (lf 141304224686273)) (node (lf 125906229436549) (lf 117111747289221) (lf 53332622934048) (lf 3326257))) (node (node (node (lf 40133315338245) (lf 92369177608216) (lf 40133315338245) (lf 40133315338245)) (lf 16040468655) (lf 5436465223) (lf 13429788191944442740780)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 12148170901) (lf 5839151123) (lf 2023603)) (node (lf 12819112091) (lf 139101174472885) (lf 14967070875) (lf 3326211)) (node (lf 10847144912192706764806) (lf 12027736550504854511622) (lf 194620404039779) (lf 3211591))) (node (node (node (lf 84122371432581) (lf 1638472) (lf 84122371432581) (lf 84122371432581)) (lf 62125695672361) (lf 13893165199) (lf 62129856897071)) (node (node (lf 954846693886673028) (lf 126458870415456) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819292311) (lf 121510330785941) (lf 1007707)) (node (lf 1297089471455625232) (lf 4362567712) (lf 12839492374438441812044) (lf 3293463)) (node (lf 26940786663461) (lf 40136939708425) (lf 130307497435301) (lf 3277139))))) (node (node (node (node (node (lf 141838207991812) (lf 3244381) (lf 141838207991812) (lf 141838207991812)) (lf 22542538801160) (lf 40136872591368) (lf 1062977070777794724)) (node (node (lf 110512261111941) (lf 1884262) (lf 110512261111941) (lf 110512261111941)) (lf 62125695639569) (lf 1712209) (lf 7449731119)) (node (node (lf 30238247673863) (lf 138553766936676) (lf 30238247673863) (lf 30238247673863)) (lf 12282405033) (lf 990909030104334484) (lf 138555311210682)) (node (lf 15100813465) (lf 12953575601) (lf 139103322218709) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (lf 12483674284) (lf 745551) (lf 9076870068535266164902)) (node (node (lf 9731956871) (lf 109963242962996) (lf 9731956871) (lf 9731956871)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 62129789829168)) (node (lf 118207768879239) (lf 4094124059) (lf 9076798001593970114710) (lf 1153060609606910172)) (node (lf 55528894341157) (lf 55531042021381) (lf 123710025162959) (lf 3162411))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 14832771277) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 109964048269376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 123709085524113) (lf 9445818463007429755056)) (node (lf 10805780629) (lf 68723839311925) (lf 6376104027) (lf 141304157438144)) (node (lf 30239724216359) (lf 1026937276964839556) (lf 141302345474265) (lf 3244349))) (node (node (node (lf 40133852274697) (lf 116558433779736) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 5302181903) (lf 139104396091565)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 14698602707) (lf 1859763)) (node (lf 999887088542466190) (lf 106115691405495) (lf 53332555817045) (lf 3326217)) (node (lf 100616656707719) (lf 118210990497927) (lf 59930162520101) (lf 3162443)))) (node (node (node (node (lf 9798992004) (lf 3211615) (lf 9798992004) (lf 9798992004)) (lf 11879653543) (lf 119310502125765) (lf 61029808136231)) (node (node (lf 110512261243017) (lf 100066832859176) (lf 110512261243017) (lf 110512261243017)) (lf 91882494582086001678942224) (lf 53331750412305) (lf 132507191861423)) (node (lf 47832446984199) (lf 12282306713) (lf 47834326425623) (lf 68726792364093)) (node (lf 123705863905425) (lf 106115557105825) (lf 1135030266232520908) (lf 3293473))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 1794255) (lf 128108608659625)) (node (node (lf 13892722831) (lf 125356405981236) (lf 13892722831) (lf 13892722831)) (lf 132504104607889) (lf 132505178595529) (lf 132507192107217)) (node (lf 118209782145171) (lf 12685107355) (lf 123709622509769) (lf 1153060608667254972)) (node (lf 10773348927599370608644) (lf 117111747322053) (lf 14967038159) (lf 3309867))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 15906480325) (lf 68727060930605)) (node (node (lf 7674638256168252850312) (lf 125357211287616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 837769598330101906) (lf 8855378520966094717072) (lf 811091)) (node (lf 155037179789339) (lf 11658900736126696767532) (lf 8255168603) (lf 3195139)) (node (lf 56628540153895) (lf 56630687899719) (lf 8302034753247350751392) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 126454038577176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622121) (lf 4058707078566841466894) (lf 130307497500845)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 3691397142) (lf 1744981) (lf 16577781943)) (node (lf 999903581216882830) (lf 12953575599) (lf 68725987057749) (lf 3211535)) (node (lf 127005875364007) (lf 127007486173319) (lf 59380406698020) (lf 3293515)))) (node (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 60480052314150)) (node (node (lf 7379454317793767399556) (lf 117659019165736) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 132503030849705) (lf 44535388905489) (lf 131957436039342)) (node (lf 10256777044238822162438) (lf 12953395353) (lf 47834259308566) (lf 68726725247036)) (node (lf 1351717) (lf 46734412161093) (lf 53332690001999) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 6241787981) (lf 132506789388489)) (node (node (lf 13892968591) (lf 109963377180726) (lf 13892968591) (lf 13892968591)) (lf 3959857203) (lf 132505178595473) (lf 132507057856689)) (node (lf 118209782145159) (lf 12550824091) (lf 123709622493337) (lf 999518)) (node (lf 125905424130181) (lf 117111478853765) (lf 53332689952801) (lf 3244337))) (node (node (node (lf 40133852209159) (lf 131951059927056) (lf 40133852209159) (lf 40133852209159)) (lf 495422350444249102) (lf 15906480269) (lf 13429788193594314358828)) (node (node (lf 3422740499) (lf 116561655005256) (lf 3422740499) (lf 3422740499)) (lf 4026966066) (lf 6107603027) (lf 2056439)) (node (lf 119859250946194) (lf 139101174472891) (lf 14832853147) (lf 3285391)) (node (lf 56628540137479) (lf 56630687883271) (lf 9445746396616225063072) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 1474612) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 14027448463) (lf 1957999)) (node (node (lf 117110136316053) (lf 131955757547606) (lf 117110136316053) (lf 117110136316053)) (lf 12282388647) (lf 5704925252) (lf 1024123)) (node (lf 53330676293657) (lf 1581121) (lf 12839492374438441861204) (lf 3211543)) (node (lf 1035923583082487942) (lf 1035945575865442438) (lf 130307766132933) (lf 3293521)))) (node (node (node (node (lf 11074084997) (lf 3228003) (lf 11074084997) (lf 11074084997)) (lf 163831125229612) (lf 8560262142083443769480) (lf 9076870068535266394310)) (node (node (lf 112161729937549) (lf 131952670539816) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766697) (lf 53331750363153) (lf 62129856946225)) (node (lf 10268893319) (lf 105565331456152) (lf 8191327264458147414166) (lf 139105067180221)) (node (lf 29139809902597) (lf 46734143692805) (lf 6376054863) (lf 3227943))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 7315628109) (lf 1049465172316979368)) (node (node (lf 44533509529617) (lf 125356540198966) (lf 44533509529617) (lf 44533509529617)) (lf 3959840787) (lf 132506252353741) (lf 9445818464107210014896)) (node (lf 1677901832) (lf 35738222026805) (lf 977398781112287384) (lf 141304224555201)) (node (lf 810742502202318980) (lf 125907840311429) (lf 53332622835744) (lf 3227955))) (node (node (node (lf 22541666164741) (lf 98966247473176) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 6376005711) (lf 139104396091621)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 12685058213) (lf 12470404365078758055954) (lf 2056419)) (node (lf 10805764239) (lf 139101174472877) (lf 14698569883) (lf 3350935)) (node (lf 10847144912193109417990) (lf 118211393167559) (lf 15504023779) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 1736788) (lf 92918464454789) (lf 92918464454789)) (lf 35737416605713) (lf 16040845519) (lf 7584211023)) (node (node (lf 954862087049461892) (lf 131956428636256) (lf 954862087049461892) (lf 954862087049461892)) (lf 12282290327) (lf 121510330671253) (lf 1007675)) (node (lf 1297089473536073752) (lf 35738154827808) (lf 123709890978005) (lf 3326231)) (node (lf 22542605918217) (lf 44535120453641) (lf 1062977070778040516) (lf 3293523))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x144a487c3cf0a25 0x1cda488c3d50b2e 0x135428a49138dee 0x1c4436584f2922b) (w 0x24663658736922f 0x146248dc2b505ad 0x17c003491d879e 0x71c176491f80aa)) (q (w 0x1e4c3d581ad043e 0x1d2c3a8874d0ea6 0x1b9c3104921800e 0x42c09e49238dba) (w 0x249e33c8734924b 0x10c405080ab0195 0x197c01583c48157 0x1c0439385010a06))) (q (q (w 0x1b34177492989c6 0x24b62d284309257 0x1b4c28a492f8b56 0x1c9c37085029263) (w 0x24d615a82ee9267 0x1c5249bc4d509e9 0x47c00749398dee 0x149249ec1191277)) (q (w 0xf7c28fc51f0db6 0xedc28245258b4e 0xb240ab493f81f2 0x20cc3d049418596) (w 0x24040c688d48f43 0xc5418988909287 0xda41b78226928b 0x25262ed8610928f)))) (q (q (q (w 0x22a645385391151 0x1fa24a5c0f70a05 0x20cc414494d907a 0x253e0c3814a9053) (w 0x254646d853911cd 0x254429d853711ad 0x254e36785f092a3 0x2244463863b119d)) (q (w 0x255e31d85fe92ab 0x2566448830f1169 0x25641868317111d 0x2174185886292b3) (w 0x18924adc95910c2 0xf94291495d87ca 0x258637b873292bf 0x14824b1c2b505b1))) (q (q (w 0x1b2c39949658b52 0x14024b4c51312cf 0x1bdc39a496b875e 0x25be1f3851e92db) (w 0x25c645b85391171 0x21fa3abc7570ee5 0x44a3b9c87701ee 0xa7c11349738eee)) (q (w 0x25d618b8874853f 0x4c4b1497790f6 0x25ee12982ec92f3 0x175a4bec3af0a11) (w 0x197c397497f898a 0x1d6e3ad877c9303 0x22323bec6e30e51 0x25164a288a5062e))))) (q (q (q (q (w 0x1fba4c1c6f50e6d 0x87c21487af102e 0x119c2368968930b 0x11b61f3800e88cf) (w 0x1ec24b4c35d0e55 0x21e23d8c21f0ebe 0x1384281498792c6 0x262e48c85129313)) (q (w 0x17c24c6c4d509ed 0x1c0c113498f8da2 0x1de641c87789323 0x264e446830f1145) (w 0x264c18a8309111d 0x265618788789327 0x111420f499790ea 0x1d7c3bf4999883a))) (q (q (w 0x266e332872e8eff 0x267645681911149 0x1cba4cfc5db0be1 0x16a428f49a18c8a) (w 0x269637e87369347 0x158a4d3c65f0d79 0x16242e649a98e02 0x26b636984f69357)) (q (w 0x1ce23d7c7af043d 0x11ec34c49af8cf2 0x26ce22684309363 0x176c4dac6790c21) (w 0x26e648c8514936f 0x46e092811b001d 0x26ee1f583e111b1 0x52a4dec5550dd5)))) (q (q (q (w 0x5c41c149bf8116 0xa241c149c184da 0x27161da86029387 0xb5a4e3c7050dd5) (w 0x253441749c98da6 0x273634489cb8852 0x1cda4e7c3950805 0x274e17689d18d9a)) (q (w 0x1d424eac069107d 0x1c3d589d79072 0x180c121867493b3 0xd8411349db8bfe) (w 0x275c3f549dd86b2 0xb524ebc429000e 0x20e43f549df856a 0x278e36485ee93c3))) (q (q (w 0x17fa4f2c5990a25 0x19ac30049e78cd6 0x27ae15a82ec93d3 0x5b40b3833306e9) (w 0x1d763af875c86eb 0x17b23afc2c701d9 0x27be27989ed8d9e 0x8124f8c2c90dd5)) (q (w 0x135428949f38342 0x27de37b871093eb 0x1baa4fcc6cf09ed 0x6842f849fb8e02) (w 0x233c1ce88c693fb 0x22fc32388c293ff 0x280e24e85c09403 0x83e12c820f03e9)))))) (q (q (q (q (q (w 0x1c4a502c10b0a31 0x9b41c14a078c9e 0xa141044a098d8a 0x283625185be9417) (w 0x1a507c6cb09e9 0x13d2508c7530ea2 0xe4a509c2d90da6 0x1b1250ac25f04b2)) (q (w 0x1940a04a17890e 0x286e27389c69433 0x22ba50ec06b080d 0x1c5250fc8a7073a) (w 0x1ec441b4a21868e 0x2896080813c9447 0x1c417883d0e9d 0x28a62cd8a278d12))) (q (q (w 0xe02515c43d0e21 0x1ac43e4a2d84da 0x7941134a2f90ea 0x28ce24e84089463) (w 0x276410f4a3580d6 0x28de24f85c093b3 0xd1c51cc6cd05ad 0x1eac10f4a219442)) (q (w 0x28ee36882ec8f57 0x28f627a86cb0e21 0x50a51fc6c90bd9 0x1fac2144a4182e2) (w 0xd561aa82268fd7 0x290e27986cb0e29 0xb62522c39d0805 0x3a41674a47935a)))) (q (q (q (w 0x1ac033884281d3 0x1d4c3a8891e9493 0x1d4e33686008ea3 0x1a48fc17710f5) (w 0x14623a5c74d0e96 0x41c0a0474d8202 0x2936164833a9497 0x180a527c2b505e1)) (q (w 0x1b4c28b4a518782 0x91c198836494a7 0x295e323871094ab 0x148252cc1a1040d) (w 0x1ac52c4a5b8b22 0x29762cc889694b3 0x297e27282cb0dd5 0x322530c2851111))) (q (q (w 0x112c2664a6380fa 0x59a225c0cf018e 0x138429044cd81be 0xce419b86ea94cb) (w 0x193c1a587128673 0x10a44a6880e94cf 0x29a613080b8929b 0x173a1aac35b06a9)) (q (w 0x11c42e7435b8b52 0x29b6270850494d7 0x17ba537c17106f9 0x822538c2d90da2) (w 0x1b3c3084a7380d6 0x12842044a758a2e 0x29e605680ce94ef 0x147253dc6790e65))))) (q (q (q (q (w 0x168c28e4a7d8b4e 0x13a42914a7f89ce 0x212a540c6f1025e 0x184a541c06b00ca) (w 0x20f43e84a858bb6 0x1a5a543c7f50fa3 0x1a144c24a8988f6 0x1b3c30a4a8b8d06)) (q (w 0x2a3e2ef8620951b 0x175a548c6c90c21 0x2a562c48a938972 0x175254bc2e50c09) (w 0x169c2ea4a998b52 0x191c3894a9b8966 0x2a7e1e48628953b 0x1a4550c4a10815))) (q (q (w 0x2a96056826a9547 0x2a9e2ed83cf0c29 0x1cca546ca8d0a2d 0xf2430a4aa98cee) (w 0x2ab62948a649557 0x97c180804b03e9 0x97e32f87288097 0x1892180c3cf0a2d)) (q (w 0xf242044aaf808a 0x2ace07b85049563 0x258255ac5911225 0x13845594ab78cf2) (w 0x2aee22485d69573 0x147a3aec75d000d 0x1bb43124abd8b46 0x102a55fc5df0c56)))) (q (q (q (w 0x12843554ac180d2 0x2b1605380ce9587 0x1a9a563c3e9083d 0xa0c42b4ac98cf2) (w 0xcc43754acb850a 0x2b3e2ed8614959b 0x1914568c6f50e59 0x2b56057848495a7)) (q (w 0x23b256bc3b50381 0x107a56cc84d050e 0x20fa56dc4c50c62 0x161c2814add8942) (w 0x19841d885fe95bf 0x2b8e2c885d095c3 0x2b961af8357044d 0x18a2573c5df0c3d))) (q (q (w 0xa1c4694ae98cee 0xfa456d4aeb9092 0x10a44f087d295b7 0x1812576c3ab13c3) (w 0x2bc63938aef8dbe 0x2bce471839d120d 0x2bd601282410381 0x1492534c04714d1)) (q (w 0xcdc07445258a5e 0xcde38f8a5481d3 0x119a52ac52d1571 0x1d6400344678b3e) (w 0x1d3e3a780068eb3 0x87a003c755000d 0x1ea410f47558f4e 0x87e3d6821e8f4f))))))) (q (q (q (q (q (q (w 0xb023d4c7bf0581 0x1f0c16047ad8f82 0x1efe3f384288583 0x10a23e0c7e90851) (w 0x1fbc21447c38fda 0x10a63f884288fcf 0x137a3f4c7ff09bd 0x1ff426f47ed8ff6)) (q (w 0x1fc640084de8fdf 0x177226fc7f909bd 0x208c2ee47f9903e 0x1ff640e85dc8ff7) (w 0x17723ffc8210bb9 0x20ec3ba45dd9036 0x1e6e41d879a8eeb 0x1d523edc83b0fb5))) (q (q (w 0x20ec3df47559076 0x137e41d84de8f7f 0x1daa2eec83b0bb9 0x20f4402476b907a) (w 0x201641e88269003 0x1e9a3a7c83d0e9d 0x20f43e047a7907a 0x1ff641e87fc8f83)) (q (w 0x1e523b1c8390ec5 0x20e43cf47959072 0x1f4e41c87d28f3f 0x1ea23efc8390fbd) (w 0x20e43f647a99072 0x1fe641c87f88fdb 0x1ee23eac8330fa9 0x20cc3f047b99066)))) (q (q (q (w 0x1e41980068fc3 0x1f0a10fc833043d 0x205c3b247c39066 0x1e1640b87848ecb) (w 0x1f5a3c7c8170f1d 0x205c3f147d7902e 0x1fde40b87f68fc7 0x2052405c8171015)) (q (w 0x205c3ac4815902e 0x1f9e40b87e68eb3 0x1e623f4c8170fd1 0x1f343c347998f9a) (w 0x1e963e687a48f0f 0x1f2a3b3c7cd0ecd 0x1f343c847cb8f9a 0x1ef63e687bc8f23))) (q (q (w 0x24a2160c7cd0581 0x2405547cd885a 0x205e36882d88157 0x2b6a40dc1a114e1) (w 0xedc007481d80f2 0x140c28484e5103f 0xd1c44548218b0e 0xae415b89d89047)) (q (w 0xb6c16b819f104f 0x18dc1da84209067 0x1bbc3124839898a 0x1caa41ec1e91077) (w 0x3a494c673048e 0x2612538c0ef01ea 0x17c41178ab9887a 0xf3c4584af78bde))))) (q (q (q (q (w 0xf445084af9914e 0x2bee28a851909ba 0x2bf645986791161 0x1c9a57fc2890701) (w 0x12cc2e649299252 0x252c272800e9603 0x140422789289607 0xa1c032820a960b)) (q (w 0x2c260d082d4960f 0x1cd2585c3950a0d 0x1bd43148b0d8cee 0x5dc5014b0f8dbe) (w 0x17bc36487109623 0x136426b89d69627 0x2c5e24e840a962b 0x21fc43e8a2f073a))) (q (q (w 0x2c6e24c85c09633 0x149a58ec2430ce5 0x26b416b4b1f8b22 0x1cac11e89909643) (w 0x28e438a49918e5e 0x72c0e889d89647 0x2c9e33b86a6964b 0xd463aa87c506a1)) (q (w 0x2ca61528299044d 0x2bd4105805301a1 0x284257ac1fb032e 0xaec57b4b2b8206) (w 0x73c3094b2d8da2 0x18a2597c5db0cf2 0xf943214b318d2e 0x16544d24b338c52)))) (q (q (q (w 0x123424c8428966b 0x2ce63248428966f 0x53259dc75d166d 0x1bf43994b3d81aa) (w 0x19243524b3f966e 0x2d0e37085229683 0x2d162db86a10e71 0x2d1e09f820105e5)) (q (w 0x2cdc39a86ff0f61 0x45a5a4cb350d42 0x275a5a5c0070ef6 0x1bd43954b4d8206) (w 0x2d4639b8565169f 0x17bc2ec8b330c41 0x2cce0fd81c503fa 0xbb40d182bb13b1))) (q (q (w 0x1a7c5994b53840e 0x1bb4599c69b0cee 0x23a40e788eb16ab 0x2d4c10185ee96af) (w 0xbb408381030da2 0x23a434f8b5705e6 0xe0a5a9c27d04e6 0x6244294b57850a)) (q (w 0x2d6e01c8b4a96b3 0x19725aec30510f1 0x13e25afc7e71056 0x16d427a4b61887a) (w 0x2d9626b84f496c7 0x1bfc195814d0ace 0x1f243d7878306a6 0x40c1758759000e)))))) (q (q (q (q (q (w 0x68c0e681c7027e 0xb441058209033a 0x40c09e47838e12 0x17c02a875c96cf) (w 0x2dae5b3814316d3 0x16fc2b6859b0851 0x2cd45b58b370b82 0x192433f842896db)) (q (w 0xbba5b7c6ab0d52 0x1ec43ae82bb0206 0x68c0ce81cd038e 0xbba5b8c20b0412) (w 0x2dd60818b73857a 0x2da65ba8b6916e1 0xcaa5b8c5e50da9 0x1eaa0a6c353029a))) (q (q (w 0x5c45124353838e 0x2de62b384f296ef 0x2dee2b385950b79 0x2df62f481df0409) (w 0x19ca5bfc5e90da9 0x2e0e3948b8188a6 0x13d25c2c6d305dd 0x13da5c3c72d0aca)) (q (w 0x1c0c3954b89962a 0x2c6e2b68b1a9717 0x3a5c6c0a7001d 0x2e460998b8f825a) (w 0x2e360788b8d019d 0x2da459a8b3716dd 0x247c5b4cb5d110a 0x1484099800e96df)))) (q (q (q (w 0x2e5636e82c71727 0xea25cbc4510141 0x2e662f685ef0346 0x2e6e3df88030af5) (w 0xc144234b9d8a8e 0xe0443d4b9f8312 0x2da65b48b6f1743 0x2dbe2ed81cf0c29)) (q (w 0x25aa5d1c3e30831 0x17ac3554ba58b16 0x1274205820b174f 0x2b4c3994ba980d6) (w 0x2eae36682ec95a7 0x2cce39c87371666 0xbcc17781fd1659 0x16442cd85270202))) (q (q (w 0x1bfc2b68984965b 0x1ce439b85bb0cfe 0xf944434bad966a 0x2cbc1398b2d175f) (w 0x1bb44434bb1966a 0x9cc5a28bad1762 0x1d725d9cb2f04fa 0x2ede1798bb5839a)) (q (w 0x2d142698b631759 0x2d8e13e82731766 0x2ece035839d0815 0x2c660fd8b631631) (w 0x22125b1c1cd05e1 0x1d45624b199632 0x2ee632286a4958b 0x2c645ddcb5d123d))))) (q (q (q (q (w 0xe8c1d38b149633 0x2ef608384f509f2 0x21fc5b48b191101 0x2efe5ae887a9633) (w 0x21fc5b48b6d050a 0xd7443d4b199632 0xf2451a887c9783 0x16ec59a8b2d1762)) (q (w 0x221c3768273168a 0x41c5954bb1965e 0x2ec42da8b329657 0x21e459788870dda) (w 0x221444084e1060a 0x2cce58c8b69123e 0x231a5d8c06b0281 0x14841e4852b146a))) (q (q (w 0x16fa5e1c4e10a4e 0x4d45e14bc59692 0x9f41398bc50b22 0x50a5e1c6f1050a) (w 0x2ebc43e4bc580d6 0x9cc5978b2d175f 0x2f1e2df85c10a8e 0x147407880f908d9)) (q (w 0x2f1c46e852b0a06 0x17042b284e1178a 0x17ca236c5bf0b22 0xe545e3c1430406) (w 0x240c46f852b0a02 0x1cb432286a50cf2 0x11b427086d70dda 0x2d245e285c10aca)))) (q (q (q (w 0x25ba236c27d04e6 0x3e409e800f0202 0x2d725e4c50301e2 0x2f0c45a4bcb88da) (w 0x14825e6c2851787 0x13842df8591144a 0x2f2c2368bcc979f 0x2f2e33c86a488db)) (q (w 0x2c645b4846d1101 0x1bb4468446d9666 0x9cc5a48b2f179e 0x231c295828504fa) (w 0x232c48f8bcd178a 0x2c64236835d119e 0x25ba236cb69050a 0x15bc4fb496f8266))) (q (q (w 0x22e44628a011633 0x16d42cd8bbc9667 0x9f41398bad168e 0x1a7c39a4b45968a) (w 0x241c2b786f70e22 0x2d4c4b64b45968a 0xc145998b4511de 0xc145994b458d36)) (q (w 0x2d4c3524b338d36 0x23bc47486471692 0x9cc5a28b3316da 0x191c58c4b3384fa) (w 0x2ccc46a88cf1192 0x1f141a64b19850a 0xca45a2c7551667 0x2cda5a3c7170e22)))))))) (q (q (q (q (q (q (q (w 0x170437c83290f62 0x2c4a5a9c7170e22 0xbb2589c6470ade 0x11b458c4b6983fa) (w 0xca43df8b329633 0x1c4424684990df2 0x191c0ce86ab0e2e 0x2214589c56f1626)) (q (w 0x2cce1bb82d11116 0x2db60e382bb0f5d 0x2cce58c846d1665 0x1b2437c89e11731) (w 0x1c442d9891293c3 0x1aac246849913c2 0x23a44f0c6471752 0x2c642368b3311de))) (q (q (w 0x5dc58988ce9667 0x22141c08b129753 0x2c4e168888b1752 0x23245d4c1770701) (w 0x11b458c8b331626 0x2c662da89129627 0x9cc13e8647168e 0x2cce44582d1050a)) (q (w 0x2eb61428b5d1785 0x2eb25dec52b0a05 0x2d544434bad9666 0x2e6415d85db05da) (w 0x1efc3f387cf0f5e 0x13bc2df86a508d2 0x191c5a985690ae2 0x2d225a9c27304fa)))) (q (q (q (w 0x2eb45a9827d04e6 0x22144458b33178a 0x1b52599cb1308da 0x16bc28f4b498576) (w 0x2d5637d871496a7 0x22125d6c7590f2d 0x13bc599888b13c2 0x11b6440846d1626)) (q (w 0x184a4f0c5510b1d 0x1cd2589c67d0396 0x94439c4b3384a2 0x1b0c37a8b0c9787) (w 0x2f362648b0d8e52 0x247c420873d06ba 0x191413681751112 0x20945b287be979f))) (q (q (w 0x16f421c845f0cb6 0x2f3c4454b658b82 0x1b0a5e7c22f16ca 0x199c5e8c7350cee) (w 0x13241c98947141e 0x247c420873d06ba 0x2f4e0b881751112 0x2f5617382c3063d)) (q (w 0x1540a08039040d 0x10a45b58b5c97af 0x1fd25b5c45f16f6 0x2f6e2538bd98f82) (w 0x2dec5ed828310f5 0x17042de845f16d6 0xe8c1fc826d17a6 0x222c2368bcf13de))))) (q (q (q (q (w 0x196c40287b496d7 0x8bc21c8bcf8522 0x27bc2db8bc317a7 0x5dc43e839d1766) (w 0x209432d4bdd82ea 0x8bc21c8bdf8f7e 0x2d961178b6497c3 0x27bc5f1c39d10f9)) (q (w 0x11b45b58bdd16ca 0x210439e8bcc96cb 0x2dae1ae81751112 0x199c5e6c9470725) (w 0xd745b588890e7a 0x222c5b5c91f02e2 0x16dc5588b2c97bb 0x1b5c37a87371666))) (q (q (w 0x251c59a86670e52 0x2224270873d0726 0x2eec43f887d145e 0x5c413681fb06ba) (w 0x8bc5ef4ab1923e 0x93c5d58b32965b 0x176c344873297cb 0x86c1158af70d92)) (q (w 0x1f043da882f0522 0x2fa63aa87b297cf 0x2ac44454beb8522 0x2d94136846d17ba) (w 0x251c3338b0c9563 0x2f76461873d0726 0x17b42f986d116d1 0x2f6c5f6c43516d3)))) (q (q (q (w 0x2fc65f28bd317df 0xddc243826d17ba 0x2fcc5f88b9e97e7 0x2fc61ae8377060a) (w 0x2fce37683e50a39 0x10c25fac22f0cb5 0xaec1764bf787be 0x2fee032814297f3)) (q (w 0x2ff6270852b0a41 0x1a340f783731549 0x3006101814297ff 0x2f6c21a8439178d) (w 0x117c2ca8bfb07f2 0x50410082f0978f 0x301602f81429807 0x300c08181070e9e))) (q (q (w 0x20145fa8b990da2 0x2e6625387f50fa2 0x16f42e0846d178d 0x2e7c5ee4bc79562) (w 0x2f145ed4b9f86ba 0x2fc25eec59508be 0x165422f8bdd0926 0x2f145cc4bf197f6)) (q (w 0x16f45f885c09733 0x1c041f5843097e3 0x17642ed86eb11be 0x1bc416185ed0a4e) (w 0x138409a8433086a 0x235c5ed88b717c2 0x117c2c8846d178a 0x2f845f64c078b2a)))))) (q (q (q (q (q (w 0x11b46038bc517b6 0x231a5f6c59508be 0x2fc45f68283093e 0x16f45b2846d178e) (w 0x2fba5e3cab10b82 0x2fb62ca845f17f6 0x2fb424f849317b9 0x16545f08305118a)) (q (w 0x1a2439a4bdd88be 0x2fbe5e288e297db 0x2314378813517fa 0x2da421a8b9897e3) (w 0x2f7446a828317e2 0x117c2c8859517c2 0x1b4430a4b6991de 0x4dc097800e9733))) (q (q (w 0x16f45e38b6897bb 0x11b45b28ab10b82 0xa443de84289563 0x1c44599822d0ca6) (w 0x1bdc49c85950b36 0x2da612782f296cb 0x2f1e0bb817516c9 0x2ccc5b283411309)) (q (w 0x170422f8939045a 0x1bdc38886530b2a 0x176c36a4b6597f6 0x2d962368b6497c3) (w 0x27ba5f8c22d0e2d 0x2d52603c6530746 0xbac36a4c098682 0x10d451f87109817)))) (q (q (q (w 0x2a1c2534c0d8ca6 0x11b45e38b64950f 0x2ac655889131562 0x2a125b2c03b0c29) (w 0x17ba5e3c251049e 0xe8c58a4c0f8bb6 0x1842608c4f509f2 0x30562318c1388d2)) (q (w 0x2d9260bc35d1115 0x2f4c2f74b658072 0x300c5b482030da2 0x10d41d44b698282) (w 0x306e2ed85ec9833 0x30760ef806b040d 0x307e46a89dd05cd 0x308621d843f0be5))) (q (q (w 0x1b2441a8b3317d9 0x2cb460785ef0fce 0x151c2da8c011842 0x8bc5e74c238b36) (w 0x309609a8302979f 0x307460c4c278de2 0x20dc2b387d10f4a 0x11843448be7105e)) (q (w 0x17cc3648c050e66 0x30045eb8c0f0bde 0x16fc21b8bc317a6 0x2ef62708bbc8fa3) (w 0x308c5dd8bfb0fa1 0x1d3a3e8c46d1562 0x1ed45f3c1070206 0x80c0d182910282))))) (q (q (q (q (w 0x2d346014c1d8456 0x2cb42f786d1180a 0x26a5a6cbd71842 0x1da405280c10882) (w 0x40c3a7874b0ede 0x68c60e8141020e 0x166c5a6822b0406 0x11062da85b30a8e)) (q (w 0x1ed45f38203027d 0x1dbe11581a30522 0x2d361d483dd0811 0x17bc5f3c6c90e6d) (w 0x1dbc6108bcf1807 0x1a223b7cbe502ea 0x2844399883108c2 0x2f5c08186c9180a))) (q (q (w 0x30745b48c0f0bde 0x16fc5fd8be517a6 0x1f445f284410ede 0x251a220cab108da) (w 0x1b8c395476f8cce 0xd745b4c2e70fa3 0x2f4e21f8b2c979f 0x2fb25ebc1771801)) (q (w 0x303c36487c1105e 0x2f5c5f6cc210bde 0x11b42a3859b17a6 0x3076220826f1562) (w 0x2f4e6018b3517a5 0x2f5c5e984610e71 0x2ac42368c1d0b7e 0x1cda220c44102ee)))) (q (q (q (w 0x159c5a64bd38dfe 0x1d743f587d90fca 0x10fc2f64b4d9422 0x300e1f2861e97af) (w 0x141a60ec5db16c9 0xcf41be4c2389c2 0x30ae03584089853 0x166c2df84610e65)) (q (w 0x19541168712985b 0x1ecc5fd8290985f 0x15c458c8c2d0f7e 0x1bdc6178b330ad2) (w 0x2fb4387837c9633 0x2c640bb8c2d1802 0x2c6637b8b330ad2 0x3a5f6c5e70da9))) (q (q (w 0x127c2054c01805a 0x19544f18c2e9863 0x2ac458c844093c7 0x3a220c88508da) (w 0x1545254ab181e2 0x2fc61178bf09633 0x82a617cc2d1309 0x257a619c1a300be)) (q (w 0xe0261ac4e10a56 0x3e40074c378882 0x30ee61b8bbe9873 0xf9c0808ab50a3d) (w 0x140c078800f027a 0x21fc29584e1127e 0x15940a1806b10fa 0x3c4055800e956b))))))) (q (q (q (q (q (q (w 0x2e9428186670e02 0x1384397872b127e 0x1cf429584c9055e 0x21f4420887f1116) (w 0x19443d8c171112 0x2ae0a1805300d6 0x1cf43f58b4f1859 0x11b455a80aa969f)) (q (w 0xc0a055cc370aca 0x2d3c4444ab583e6 0x2c645088c171116 0x30ec43d8c0516ce) (w 0x2ac2b7856d0ace 0x2ae2b2846d186e 0x138449f8b8d0a05 0x21fc29584c9055e))) (q (q (w 0x2d3e444887d1082 0x140a5b3c05300d6 0x20403a84e11562 0x21f4420887f0a56) (w 0x119439c4ab1969e 0x73c5ba8b4d169f 0x102c21d85b51776 0x8245588409007a)) (q (w 0x5d42dc891f16ce 0x1104236856502e2 0x2d3622080ab1866 0x1cf45b3c9830e55) (w 0x2e3660b888b1112 0x16d45a6856f123e 0x2ae23685650156 0x2f225a6c96f001d)))) (q (q (q (w 0x21f443f852b09c2 0x2f1405585bd0b22 0x30de2c8851e9793 0x17ca61dc5950f81) (w 0x1ba42904c3d832e 0x310602a8c10987f 0x310e21a843913dd 0x117c6028c410285)) (q (w 0x30da620c5c10b7a 0x2ac6204c378792 0x21ea5e4cbc91883 0xabc4234ab19562) (w 0x16dc39b4c459186 0x1bdc38885eb0816 0x1cd2623c06b0416 0x71c08187371452))) (q (q (w 0x1cac37a8bbb039e 0x222439e813f0072 0x311c1048c171116 0x5d4558806b1866) (w 0x2f2448f817102ee 0x28a623684410156 0x1cda558c2a90d85 0xbbc5dd4c498b36)) (q (w 0x312e09d84f50da6 0x71c5a385eb09f1 0x2d1e105819d0412 0x5dc1688c4b1776) (w 0x1542cd8c10989b 0x313c3c18bba989f 0x30cc626888b171a 0x2f24514891f02ee))))) (q (q (q (q (w 0x1e0e055844108da 0x2a1a514c4411741 0x1fd2543cc19086a 0x1945c6c4a71876) (w 0x170460685bd08be 0x117c5c64ba18286 0x1b440ff82ec971b 0x2e3421c85ed0be6)) (q (w 0x30cc22f8065150e 0x211c1578b9e950f 0x121c54388c51186 0x1cd2543c30500ca) (w 0x2a1c0a14b8d8dfe 0x2f142e085bd1742 0x2ac220846d1452 0x19dc5584a299882))) (q (q (w 0x2ac648f8a28950f 0xb9c22689e11729 0x10624f0c4e10a0a 0x13fc00783e700ea) (w 0x24fc57a89e101e2 0x21041c8852b0992 0xe46270874310fa 0x210426482af17a1)) (q (w 0x19141c8888910fa 0xe4638486f70e22 0x21f442082af16d5 0xe443a1c88b1112) (w 0xe460ba81710b62 0x278619e8939182d 0x2eec43f8c4b168d 0xe443a1817705a2)))) (q (q (q (w 0x12121c8c9e102ea 0x2bc25b868b07d6 0x1bd40a647438b5e 0x1f143c087ab05d6) (w 0x1d2c508813f0e52 0x251c5ba8b350cce 0xabc445873d0726 0x21040bb817105a2)) (q (w 0x7340e3888902ea 0x311c0ce830510f2 0xe44035820b0412 0x28a45588c3313c2) (w 0x110423680ab0f06 0x10e448b40ab910a 0x20ac32c414d886a 0x20dc34443918fce))) (q (q (w 0xe4c3b786c68883 0x1dbe37c871488db 0x1eba3c0c34106f9 0x18823c1c26f04f2) (w 0x22024f0c68d03de 0x4dc29140ab8156 0x2612514c6f107ce 0x135c2794ab197a6)) (q (w 0x2d1e1b8822695eb 0x101a5b5c9d105dd 0x73c1034b958742 0xabc0c48392973f) (w 0x13240c4846c9743 0x2fca236c73d055e 0x147a5ddc52b09c2 0x107a5e4c1010792)))))) (q (q (q (q (q (w 0x10bc2c74c1787ca 0x30ee38187289833 0x1ca2620c45f0b79 0x89c4ee8c478cce) (w 0x31361ca84069897 0x1412627c19d0be5 0x1f9a4d9c5031366 0x1faa628c59b0b2a)) (q (w 0x2de2629c59b0b2a 0x19dc39c4b7989ae 0x315e2d7843098ab 0x126c2e04c598b5a) (w 0xa9c14d82268937 0x317624f85be98b7 0x40462fc3c90a4d 0x149c372862498c3))) (q (q (w 0x31962b788c498c7 0x17b2633c1331871 0x138449f4c69886a 0x31b61a4838298d7) (w 0x30e2637c3e50a3d 0x98c0fa4c3981e2 0x107a638c6250c3e 0x105a639c0750992)) (q (w 0x105a63ac41f0042 0x3c428243c7878e 0x31e60e7820498ef 0x31ee28f810105e5) (w 0x2041d984bd0831 0xf9c09b851e8103 0x31f6274800e8767 0x1a5a63fc4ff05cd)))) (q (q (q (w 0x19c6184c8188ea 0x100c23185be9863 0xf346094c838912 0x321e2a686d4990b) (w 0x32261518297044d 0x16fa645c44f0789 0xf41ec4c15982a 0xeac3eb882a991b)) (q (w 0x1702648c659191f 0x14c10b4c419882 0x32560ea82ec9927 0x2cac64bc1d705e1) (w 0x32663d787ab0eb2 0x326e230845d0c21 0xf242014c15982a 0x33c00d80cc993b))) (q (q (w 0x9fe13f8382993f 0x1c4a650c3a709f1 0x15fc2184ca3868e 0x1d544128658994b) (w 0x1c3bd8110994f 0x32a60ba8c5c800f 0x282655c10f03b5 0x6e06680cf0036)) (q (w 0x16ac656c4ad0ba9 0x59c13280b8995f 0x1154050426582d2 0x324067823b0046) (w 0x32c623c83f688ab 0x1cda659c079001d 0x1cec3934cb58b22 0x32e62c38508996f))))) (q (q (q (q (w 0x13e265dc65f0e4d 0xe742034cbd873a 0x14c40918964997f 0x2abe0218aae9983) (w 0x1ce2661c6610c0d 0x19142f64ae995d2 0x331e0948520998b 0x16fa664c1010a29)) (q (w 0x128c2e04ccb893a 0x333e2c8896e999b 0x70601685fb0381 0xeaa2fdc3b715ad) (w 0x1cb256bc74b0f9e 0x19145644cd18cda 0x1a0437f898499a7 0x144c39c873708ca))) (q (q (w 0x2e605c816c99ab 0x335e33181b90c01 0x16ea66cc56f1271 0x134c58f4cdb893a) (w 0x33762ef8600963f 0x4ac66fc131001d 0x338e270852299c3 0x1cca2fdc5fb0a11)) (q (w 0x8cc5ef4ce58cfe 0x414084875c99cf 0x1fac2148afb19d3 0x119e233846e95f7) (w 0x1402237c67f0796 0x940634ceb89c2 0x14d41da850099db 0x17ee29a85fa99df)))) (q (q (q (w 0x1cba678c0671541 0x13143634cf38b0e 0x29de0338a7699eb 0x175267bc9ed09ed) (w 0x13d267cc52f098a 0x145a67dc5470a9a 0x177c3754cfd8216 0x340637b86d499ff)) (q (w 0x340e280802b0a05 0x1b52682c1770279 0x61c2e84d07856a 0x342e29b894a9a13) (w 0x3436262852f0b99 0x343e39d84cb0ba5 0x5b2688c3e10c3d 0xca45a44d13816e))) (q (q (w 0x345e24385ce9a2b 0x300a535c5a714d5 0x12cc2184d198dda 0x347602984069a37) (w 0x6fa68fc6ed0a45 0x1bb44af4d218486 0x348e2fe850692bf 0x344a692c3b50a09)) (q (w 0x31d41e34d138b56 0x13142978665078f 0x4044b24cf599ea 0x349e25a85d492cb) (w 0x34a629084790a45 0x26fa695c1770b79 0x113428249bf8306 0xa0c1c04d2d8a06))))))))) (q (q (q (q (q (q (q (q (w 0x34c62c285089a5f 0x34ce28e804d0a41 0xfb609983ed0a3d 0x1a5a69ac3471235) (w 0x4cc2934d3788fe 0x34ee32f86009a73 0x34f632f86650789 0x1b1269fc0670281)) (q (w 0x42c0a04d41855a 0x35162cc89129a87 0x351e270852b1749 0xbca6a4c1751419) (w 0x15840ab4d4b838a 0xfa420e4d4d8e06 0x3546370872a9a9f 0x354e36b86e11a65))) (q (q (w 0x174255dcabb0e5d 0x25ba6aac73f0322 0x19e44b64d578b52 0x356e15586c69ab3) (w 0x3dc6aec3b50a11 0x35860c385d69abf 0x19d261dc65f1875 0x13946924d638492)) (q (w 0x359e2ef86029acb 0x25a24d4c5a31351 0x1b843934d698e7e 0x111422485011ad7) (w 0x1bb41f286269adb 0x35c60c885d49adf 0x1aa2503c349140d 0x19d26b9c2890942)))) (q (q (q (w 0xa143544d75848e 0x35e6274895e9aef 0x12bc31b83b5082d 0x65c3034d7b87be) (w 0x35fe34786be9afb 0x147c03c84730831 0x48c0a54d81824e 0x361603c814a9b07)) (q (w 0x26226afc5391abd 0x33aa4c4c0f70a5a 0x139c2904ceb876a 0x139c2d685209b0f) (w 0x362e37285fe9b13 0x1b943018d210bfd 0x363626284209a43 0x1aaa6c7c0ef1ac9))) (q (q (w 0x364e3968d918c8a 0x26026cac4870ba5 0x1bc41814d978e76 0x366e2c385009b33) (w 0x173a532c6f114c9 0x15943964d9d8b22 0x36863cf81de9b3f 0xcea6d1c241037d)) (q (w 0x6342e9415182a2 0x369e49882f09b4b 0x147c29083f118f9 0x97434b4c7d8dda) (w 0xa4e149829e9b53 0x108423d804507ed 0x151c214429f882e 0x1bb461a4dab887e))))) (q (q (q (q (w 0x27c637789f0986b 0x7626d6c02d037d 0x36be308861504aa 0x2b526d8c5df1079) (w 0x4ec2df4ad58962 0x290a6dac4091b67 0x3c43af4a438ade 0x3742664db789ca)) (q (w 0x160427389a8899b 0x277466882269353 0x55a668c37306e2 0x12e421843338666) (w 0x2a5c3964db9895a 0xbba54bc6e50dc2 0x89a6ddc10b1262 0x1cac3938247065a))) (q (q (w 0x38416e82ce9b7b 0x209e41382d685bb 0x1a6dfc33302cd 0xb6c15a82b90032) (w 0xa8410b4dc185ae 0x147a0d8c07f0362 0x18126e1c1290a62 0x18bc6d84dc58cde)) (q (w 0x25ae2c2896a9b63 0x1e540878b630359 0x371e3d787ab0eb2 0x43c178803d0a2d) (w 0x372e22e83da9b93 0x31aa6e6c5991371 0x5d42df4c6b8a56 0x2a3e0f78a8e9b9f)))) (q (q (q (w 0x14526e8c7df1061 0x161c4c44dd392ce 0x375e0dc87529bab 0x3766270852b1a49) (w 0x19146edc33d0e59 0x300e2ef8c029bbb 0xf0a6efc43d0805 0x16643994de1889e)) (q (w 0x15bc49b4de38dee 0x379e32c87129bcb 0xfca6f4c1010a4d 0x141a6f5c62108f6) (w 0x37ac41e4ded876a 0x7ac1f486249bd7 0x37c622485fe9bdf 0x26824bfc53b12fd))) (q (q (w 0x1d9c59b49a1867a 0xa5453c4df380de 0x37de047814a9beb 0x14dc2c38d5115bd) (w 0x37e623985d69aa3 0x15ea6fdc5990b79 0x16646954dfd886e 0x131429a85d69a57)) (q (w 0x117436589e49bff 0x1bbc5474e01985a 0x380e24385be951f 0x4746bc4e058b22) (w 0x1b1c23a86989af3 0xb41e14e078d7e 0x199425f86c69c13 0x3836299895e9c17)))))) (q (q (q (q (q (w 0x2b7a55dc5891575 0x358a707c4e10a52 0x14bc6ab4d6388ae 0x33ae2958cea9aaf) (w 0x35e26c7c5391b1d 0x14d441c4d798a66 0x207629d881c9073 0x35ea6b6c4471ad9)) (q (w 0x160c3e64d7b8a56 0x208629a88208f9b 0x319a603c573180d 0x1b5c5874c6781ba) (w 0x278e11589e2961f 0x11ba60cc42b1831 0x1cec67a446f8b3e 0x254004809699eb))) (q (q (w 0x188c36c8626812b 0x188e21b8c42812f 0x532313c4371819 0x122c237414d8ae6) (w 0x30360d0896288df 0x310e2b3856d0851 0x348a708c5db13f9 0x1cac3978b690dc2)) (q (w 0x2a0c4ea88649a47 0x384e5e3820493ab 0x81a70ac1a905b1 0x1b1a70bc1d100aa) (w 0x386e3338e198552 0x1cba70ec1cf05e1 0x19dc50b4e1f889e 0x388626385d6942f)))) (q (q (q (w 0x145a711c44d1c11 0xf3c712c4dd020a 0x38a619282ec9c4f 0x28ee1288a3b0c25) (w 0x176c715c3cf0c21 0x100c2698b0a9c5b 0x42c09f4e2f8a26 0x38ce12e8c809c63)) (q (w 0x38d633383610e5d 0x38de2c085890861 0x38e626285350b99 0x145271dc6cf09e9) (w 0x2407f4e3d820a 0xf544eb4e3f801a 0x390648a8513020a 0xe64721c6490bd9))) (q (q (w 0xaf41784e458d9e 0x28ac2794e47821a 0x8ac0d74e498ae6 0x39360858da69c97) (w 0x16ea6fccdf90ba1 0xe7c58a4e4f8ade 0x1c3c32684f509f2 0x15242a685ba9ca3)) (q (w 0x93c12a86a89ca7 0x33963658ce49cab 0x2d7a72bc5291b35 0x396635286a9045e) (w 0x1c5272dc54d0fdd 0x5cc13f4e5d8692 0xbb401c811284ff 0x11428f4e5f85de))))) (q (q (q (q (w 0x4b463e4e618082 0x2612731c00b0b52 0x17c42f7843d0c96 0x1bb41f28a7e9ccb) (w 0x1bf42ce873294ff 0x39a60c581669ccf 0xf6a735c92b0e69 0xe9427b4e6d8fca)) (q (w 0x16742cf89849cdf 0x39ce15b82d69ce3 0x130626084b50861 0x39d6494866d0e4d) (w 0x16f273bc6e50a0d 0x242273cc5bf086e 0x76a73dc67f0d06 0x202273ec7590f46))) (q (q (w 0x300a6fecdfd0f86 0xf445134c038c5a 0x289e48789e508ca 0x177c0f4862f0c41) (w 0x1b0424180ca9cff 0x1b02740c6670482 0x1d8211cc2430472 0x3a160378e838e96)) (q (w 0x7625d6cbad0359 0x1ce2743c7ab0f3e 0x12743544e898b3e 0x3a362cc87389d17) (w 0x3a3e24483cb0805 0x3a4617886d10c25 0x7544f54e93839e 0x1bc409785209d2b)))) (q (q (q (w 0x113470f4e9789d2 0x3a660d082d89c3f 0x219274dc6e30e4d 0x55a56ec87115ba) (w 0x52a74ec0eb0abe 0x299274fc1271cc2 0x200c2ba4a658252 0x8f41c94ea18f7e)) (q (w 0x9544f54ea3848e 0x1ccc22f86a49d4b 0xe7427b4ea78cfe 0x167c1e585129d53) (w 0x88411283629d57 0x3abe0d382d49d5b 0x3ac62cb85930fd5 0x173a759c2510d11))) (q (q (w 0x275a75ac4530892 0x14e42844eb7872e 0x3aee1db80f51d73 0xbba54fc1c5153d) (w 0x18a275ec2b50216 0x7143144ebf83ea 0x3b0e02283f29d83 0x3b16310804f0c3d)) (q (w 0xf6a763c06b1c61 0x34e2764c7eb0fbe 0x73c5534d3987e2 0x3b3630682ec9d97) (w 0x822767c1cf05d9 0xad47674ed1839e 0x33360ba8ccc9d9f 0x2612769c1750b81))))))) (q (q (q (q (q (q (w 0x73c7264ed58c9e 0x3b6603282089daf 0x25a76dc3431235 0x6340b64edd8792) (w 0x39b63ae8e6c9dbf 0x18a418183c90e99 0xac1e1474d8dde 0xbc43698cfc9dc3)) (q (w 0x17fa772c10b1dc7 0x1b526d6c6011b5a 0x1fe436a4ee789ba 0x3bae08685149dd3) (w 0xdd6026804906e9 0x3bb601580df001d 0x145a777c5991b75 0x2e1467e4ef1800e))) (q (q (w 0x138472b4ef38216 0x161c2708d029caf 0x1e7411887a69deb 0x3abe1a28eae9def) (w 0x14441794ef99d0e 0x8c411b85ee9df7 0xcfc1a287b09dfb 0x107a780cc431dff)) (q (w 0xae45924f038116 0x2e641764f05856e 0xd244c24b99839e 0x14cc7814f078682) (w 0x3c261ce8e109e07 0x25ce15e874f12e5 0x2a32741ce8300d9 0x1eaa546c3d7021e)))) (q (q (q (w 0x15ac3884f0b8f2a 0x48c28f4f0d8df2 0x3c462c889d29e1f 0x274a789c06b0415) (w 0x3bee0e78b991df6 0x303a78ac04f07e9 0x1bdc3894f178342 0x3c6e2cc8cca9e33)) (q (w 0x2a2a78ec7590f45 0x65c16d4f1f8ad2 0x3c8e2cc85ba9e43 0x19244c24f25893a) (w 0x134c27a4f278c96 0x3cae02483f49e53 0x6fa796cb2b0f55 0x16645024f2f8052))) (q (q (w 0x3cc62b485ba940b 0xb52799c75d0fe1 0x1f7c1ee4f35856e 0x3ce65fc8bea9e6f) (w 0x3cee2cd86830e65 0x3cf63ae87d90759 0x173a79fc39d1641 0x2bd27a0c5a90a52)) (q (w 0x3d161ce8f438ad6 0x82a7a3c2b91695 0x12a27a4c19d04f2 0x41409f4bd997b2) (w 0x68c1d385f09e97 0x7441eb8ace9e9b 0x102c21d85c09e9f 0x2f5c2e04f518926))))) (q (q (q (q (w 0x4f27a9c4930732 0x1d3c3da4f559656 0x3d5e147806100ae 0x144a1adc52f06b5) (w 0x25b27acc45d19ca 0x1e440c04f5b8d3a 0xd0c7394f5d8852 0x3d86035813e9ebf)) (q (w 0x1c427b1c2bd0da9 0x1942524f658ae6 0x3da633f86a89ecf 0x173a7b5c06b0815) (w 0x7345084f6d898e 0x10fc2e04f6f8f56 0x3dce142837a9ee3 0x3dd637c85470e21))) (q (q (w 0x3dde37d83430e25 0xdea7bcc6810f55 0x3df61a48f7b8502 0x3dfe354822f0d49) (w 0x3e063e188090af1 0xe642014f838b3e 0x3e1e21d8f809f0b 0x3b8a7c4c56d0b81)) (q (w 0x3b8e0858037006a 0x3e2e2148b750eb9 0x1aaa7c6c7a70f39 0x10dc3524f8f886e) (w 0x2ab27c8c64d0e22 0x3e340ed4f93826a 0x3e4e3788f929f1b 0x19e47caca91124d)))) (q (q (q (w 0x392626a8e489f2f 0x249a7ccc4a11ca9 0xcf448d4f9b8dfe 0xb6c0cc88329f3b) (w 0x3e86038814a9f3f 0x2ab27d1c4650851 0x1b243094fa58dda 0x3ea633c8a7b1f4f)) (q (w 0x3eae3aa87c5069d 0x2a3224dc5710935 0x7f416a4a8d83ae 0x3eb615a837b13d6) (w 0x6841ce881713f9 0x3ebe243841893fb 0x254a7d8c2370d55 0x5e46974953873a))) (q (q (w 0x3ece02481669a5f 0x27aa6fbc5331bed 0x11943544fb5838a 0x1f746e583db1f6f) (w 0x144c08281090e9e 0x4fa7dcc4d5122a 0x8227ddc0550212 0x3ef61ed8037007a)) (q (w 0x10a43ee8ce90a2e 0x117c3544fbf8f82 0x33ec7df8fc188d2 0x1ce434083509f87) (w 0x3f161bd8bd31226 0x25b41a086811ce1 0x3f043df88030af2 0x13dc21d8fc519f6)))))) (q (q (q (q (q (w 0xa141bd84d509ea 0x2bfe0b98afe9f8b 0x13dc21d8fc31f71 0x2df27dcc4d509ea) (w 0x1bf473386d50d02 0x1d3c3e087a501ae 0xec7de87dd0fca 0x2df47ac8fb696fb)) (q (w 0x13d421d89150a26 0x2df626a84f7074e 0x200c2bc8f7d1f89 0x10ec1428fc10f7e) (w 0x135427a8cfb09ee 0x145a5bec28516fa 0x641054fb79d92 0x18241688b7c9f87))) (q (q (w 0x22241fc8875110a 0x3f16087875c96fb 0x33a43ae83d70a2d 0x3f262a38af49f8f) (w 0xdea7e5ce8915d9 0x13ca7e6c7ad064a 0x2f4a7e7c3a317ae 0x1ebc7e8c4290b3a)) (q (w 0x303c0fe8a850d06 0x3f1c3ac882d17ea 0x2fd67a7826f04f2 0x15e47e9c54b0da9) (w 0x3f1c3ac880d1f9a 0x33ec2318f809f9b 0x3f3408289150a2e 0xe9c27a843b05a2)))) (q (q (q (w 0x3d3c2ed84d509ee 0x39041ea8c129f9b 0x304e26a8fc70852 0x7fc4c28655181d) (w 0x6745454fc78396 0x3f1c7eaca85040a 0x176c37b86d5057e 0x3d2c48a851708c6)) (q (w 0x13542b58c13020a 0x10ec7e68f4f0bb6 0x135427b83a709ea 0x3f3623289609f8f) (w 0x1ba7ebc59f0a26 0x2cb46074fd982e6 0x145c1018cfb08c6 0x2fd40828f4b122a))) (q (q (w 0x13dc1d384f50876 0xafc36a4bf589aa 0x118c6078af70e16 0x3d2c48a85170406) (w 0x2fd42b58c13020a 0x13d421d85db1e9e 0x9bc26a84f7074e 0x304e7e3888697eb)) (q (w 0x33c23e80a707ed 0x2fd44434fc78836 0x15e2609cc13050a 0x144c6748cfb101a) (w 0x13d427b843b0a2e 0x131429e4fdb89aa 0x15e27eec41d0836 0x20347de8fdf884e))))) (q (q (q (q (w 0x118c7df4fbd8fca 0x3ef4674891519f6 0x13d427b843b1fb6 0x118c7e64fbd89aa) (w 0x15ac7eb8fbe9f9b 0xe7427a843b1f7a 0x182426a84f7074e 0x15e421383da9f7b)) (q (w 0x42467487e5101a 0xf247ee8053027e 0x13bc7ed81390a16 0xe7427a843b072a) (w 0x182426a84f7074e 0x17ac3894fbf8c62 0x1ebc0ef86fb040e 0xde43a787590f3a))) (q (q (w 0x3d2c09f81430212 0x3d2e1378279074e 0x4ec3ac87810f5d 0x3f741e48517020a) (w 0x3efc7a5805300aa 0x4e428584ef0c62 0x135427b83a7072a 0x2df413782790c12)) (q (w 0x2df62f18c131f7a 0x2df426a8be309ed 0x2f8e6e5851296fb 0x2ea45fa8eb10b7e) (w 0x284427a839d0876 0x4240828ce90fca 0x13dc1d38177027a 0x24446214bf589aa)))) (q (q (q (w 0x33a45fa82851f72 0xe7427a8177027a 0x2fd626a84f7074e 0x2df2609c4630f7d) (w 0x1dba5bec87517ea 0x19543894bf58ad6 0x73c72389d69b97 0xe741d38ee31d92)) (q (w 0x13dc7188cfb0876 0x135467e846309ea 0x21d47a5c10b122a 0xc1443d4b7d96fa) (w 0x2df65be8bbe9f73 0x81c105824f03bd 0x3f6c60988029f7b 0x13dc21d8cfb0af2))) (q (q (w 0x310a609c4d509ea 0x165c09e8fbf99d2 0x3f6e26a84f50b6a 0x1d747f0c055027d) (w 0xf41034fe399d2 0x21d47a58b7c9fcb 0xe9c7718f8a96fb 0x13dc7188cfb0876)) (q (w 0x135467e846309ea 0x15e267ec10b122a 0x183c39c4ee39006 0x5400c82071e97) (w 0x4147c5c3cf15ae 0x13dc21d85130212 0x3f9e48a84d509ea 0x1b540d7821b0f59)))))))) (q (q (q (q (q (q (q (w 0x1e743cb854b1f7a 0x1fec03583cb15f6 0x33a456b874f0eb2 0x144c08481050216) (w 0x7143124fe98876 0x6446382070c5a 0x177c7f4839f002a 0x144c1e488d10dde)) (q (w 0x42c45a88cf09aa 0x135427a84f71fce 0x1eaa7f3c2d1122a 0x82c127879f04f2) (w 0x5400c82071f7a 0x4240858bd31fd2 0x3fb637d8de69fd7 0x15ac3df8985104a))) (q (q (w 0x3e2e21d8f8a9fdf 0x15e47f8c6fb0e25 0x19641ed87a7084e 0x9e440088050fc6) (w 0x93c3ce87a3050a 0x3ef4105817706f2 0x5400c8c05040e 0x3f9c7c58fe9073e)) (q (w 0xb4427a84f70876 0x41408584d50a26 0x77a400c9150212 0x392c0d782090432) (w 0x2df44004f8b9f7a 0x24540858b5c9003 0x3fce5a783da9fcf 0x4147f483cf15ad)))) (q (q (q (w 0x3fa621d85130212 0x20027fac3051189 0x117c21448019fce 0x4146748ad71856) (w 0x1c247c14fe78a22 0x3fde30686d49f07 0x3b8e3df8fef1dc5 0xde414282790b3e)) (q (w 0x81c12785b510f6 0x301400a80190416 0x33ec7dd843b1fce 0x135427a8b7d09ee) (w 0x3fdc4b64ff99002 0x1bdc4c28ee3064a 0x3ef40c0828704f6 0x135421487a50f22))) (q (q (w 0x82c103824f0b6a 0x16d47c18ff50b3e 0x646028ff906ee 0x2df40858fe7002a) (w 0x10ec7dd880119f6 0x3e0e26a84f509ee 0x118c035805f15d9 0x10ec7c18517027e)) (q (w 0x135427a84f719f6 0x3fb2400c80116fa 0x9b41c94b7d8682 0x3fb60de800e9f07) (w 0x1d643ce87971f15 0xe5c7364ff58e9e 0x3bec17981cd0852 0x135428b84630b3a))))) (q (q (q (q (w 0x81c72582089fef 0x200640088749c97 0x3fe600a83fd15ad 0x118c00a83fd15d9) (w 0x50a7fdc517027e 0x3f6c2da8ffd802a 0x3f6e26a84f709ea 0x10ec48a8cfb1ff5)) (q (w 0x3ffe26a84f509ee 0x39ac800c60f05e5 0xadc77e834ea007 0x401645281a105b6) (w 0x1eb4733860f13e5 0x1b548028bd30f06 0x109c2a58e6d0bb6 0x1eb63ac87c90af2))) (q (q (w 0x206c0d0870f05b5 0x10ec08587aca00b 0x3f8c406810909ea 0xe7448a81050a26) (w 0x21da3d6c4d509ee 0x13d43d69005a00a 0x152c39b47ad89aa 0x10a2804c579200f)) (q (w 0x2b5c1e590090ad6 0x4147f1880d0f5a 0x10ec28989150212 0x1eb626a84f509ee) (w 0xb6c15b822d1f55 0x40264528fe385b2 0xde416d8f4b1fd5 0x13d448a90090a26)))) (q (q (q (w 0x3d2e12784d509ee 0x3d2a7f5c9d105b1 0x3014103820b1226 0x1eb41d380150032) (w 0x1eb640084d509ee 0xb6c11b82b7069d 0x21dc40d81a105b2 0x4143ac87c906ee)) (q (w 0x30a7a5c9150212 0x1ebc138820904a6 0x6042a586d5056e 0x3ef40cc85790136) (w 0x50c1e783fb0ffe 0x3d2c7f48ff915ae 0x20343ac83770216 0x1d3c3ce878b19d2))) (q (q (w 0x144c082874b0ed2 0x13dc21d89150212 0x2bea129c4d509ea 0x15ac8028ad70796) (w 0x13d427b843b04a6 0x144c48a8109020a 0x3f8c43b425389aa 0x11944c243fb86ee)) (q (w 0xf544c2476992c2 0xadc1a587689e97 0x15ac43b82d905b6 0x81c105824f07f6) (w 0x13d427b843b0032 0x144c3d6825300be 0x3fea129c80109aa 0x13d21fdcfbb1fce)))))) (q (q (q (q (q (w 0x94c60984d5200a 0x33ec1fd47699002 0x135427a84f70876 0x1eb61398fc087f7) (w 0xfee129876907f5 0x167c37b8e490851 0x200443b47698b3a 0x1e743088fbc9fc7)) (q (w 0x93c4c287a708d2 0x8b47f3c2070416 0xb6416d86d1056e 0x64288820b1fc6) (w 0x33ec718813f0876 0x402f84f509ee 0x94e26a825307f6 0x3ef21fdc45d0b7d))) (q (q (w 0x1e74720845d1b66 0x684674874f1886 0x424082810b074e 0x159c27b8513122a) (w 0x36ce26a84f50ada 0x33a456b83cb0851 0x3eaa7f1c109020a 0x82c15b822d049e)) (q (w 0x6416c82db040e 0x3fe40a181771fc6 0x159c2b6856f1b66 0x42443b84f509ee) (w 0x135448a8513020a 0x94e12988011fb6 0x20061a281a705b5 0x1cdc39c854b1f45)))) (q (q (q (w 0x3e8e12988749b67 0x1b5c4c88a150605 0x3f6e39f872b0726 0x4fc09e80371fb1) (w 0x3f663b38ce90a2e 0xae42ed8d011825 0x4fc01b875d07b6 0x1fac67487df0a2e)) (q (w 0x13d421d859f0852 0x13dc1ce83a719f6 0xd246e54c1389aa 0x3f8e2328e889b97) (w 0x3e027f4c73b12fd 0x2f841ed50059fc6 0x1fac3ae87df01ae 0x258437b84650852))) (q (q (w 0x10ec80390050076 0xe9c48a851309ea 0x2f8626a84f7073a 0x2a12802cfa310b5) (w 0x13d2804cc0f03fa 0x403627b900b9f0e 0x131420b500f89aa 0x182c36a50118c62)) (q (w 0x109c2a58e6707b6 0x1f6c40385792027 0xeac06b87cf0fa6 0x144c01d843b15ae) (w 0x1e4c3cf8f8aa02b 0x1b1a80bc7bf0fd6 0x3e2a80cc65f0c6e 0x1e643d2875d021a))))) (q (q (q (q (w 0xf2c1fe83cf0852 0x1b541758e4aa037 0x1e4c3d28f8aa03b 0x405280fc5dd0ff6) (w 0x10ec39b854b2036 0x135448a85130076 0x406e62a8096a02b 0x22d40e788d10c5a)) (q (w 0x229446788c70612 0x71426a85130792 0x77c8098f4aa043 0x1e9c3ce87ab0f52) (w 0x3d2c77d8ff29e97 0x2f4c13c87830fc6 0x82c103824f2042 0xc1cf80150032))) (q (q (w 0x144c01d843b202a 0x3d2e489891509aa 0x407c36a854b202d 0x40727f9cff501ae) (w 0x3fd63fd87970a96 0xf6c36a87e30ffd 0x3b8a809c4270a96 0x3b8e2b589850682)) (q (w 0x1e9a7f8c3411fe1 0x1e74402c80516fa 0xa1477183d51f7a 0x82c103824f04f2) (w 0x2df621d80150032 0x73c56b8019040d 0x275a771cff9079e 0x13da80ac39f0796)))) (q (q (q (w 0x216c26a84f51e96 0x228a7a5cfa317c2 0x3b2280bc313061a 0x81c17590131fc6) (w 0x3b8c7fc8ad70032 0x404e21d803b021a 0x40543ae87591fe9 0x3b8c7fc84d5073e)) (q (w 0x3b8e21d803b021a 0x135428990172026 0x3e8c42d8f4b122a 0x2f8426a84f509ee) (w 0x36ce3ae8db297c3 0x3d2e1ea81cb1309 0x1b526d0cda10f55 0x3b8c7f94ff58652))) (q (q (w 0x243c1cf83cb07fa 0x3b8e01d843b09aa 0x3b227e1c0151f85 0x67457b4ff388ca) (w 0x183c3428a8b1faa 0x1b5437f87390bb6 0x3b243ae85db01ae 0x159c01d84d51886)) (q (w 0x245426a85131fc6 0x3f5621d83a7073a 0x3f8e2898fe315d9 0x1ce4232860f1d91) (w 0x3f8c00a8019040e 0x3f5477185130076 0x10ec26a8513122a 0x13d427b8be10ace))))))) (q (q (q (q (q (q (w 0x7cc3124be189aa 0xd9c1b582269dc7 0x2da43228c3c86d7 0xc244624fd58e5e) (w 0x1e747de4fe390e6 0x1e01d8006a027 0x405e48a84d50a26 0xb6a80ec2710f55)) (q (w 0x3faa80fc199068a 0x13dc21d8db30032 0x119437e84289b67 0x82a810c7390e6e) (w 0xdcc5a35023845e 0x1bf42328f80968f 0x144c812c7370e72 0x2b5c4d29014a04f))) (q (q (w 0xec08689630342 0x13dc21d89150a26 0x10c2814c4d509ea 0x8dc32d502b8b02) (w 0x40b60d0881b05b6 0x40a23e8c7d11fb5 0x1ce27edc963033e 0x31474150298d02)) (q (w 0x8b411a80c58416 0xad40cc8920846b 0xb6415c90169243 0x135427b81a1074e) (w 0x40be3368604a02f 0x409a490c1a11241 0x135427a84f70876 0xae46d950279226)))) (q (q (q (w 0x29c0284db385b2 0x217c1828860a063 0x3d2c3cf8fbca067 0x2bb281ac2070f56) (w 0x1ce281bc911121e 0xff45e1820904aa 0x15b42b38ec9130a 0xf2c7e5503997a6)) (q (w 0x66481b903908ca 0x2454289803b033e 0x405c2b6856709ee 0x13d46d984d509ea) (w 0x245426a85130076 0x409c7d18be11fb6 0x36ce25f843097c3 0xf2c1d54fcb8966))) (q (q (w 0x200c40487bf0faa 0x1ffa3eac43b0af2 0xf2c1e78fdb8fce 0x1f3c1ea85dca02f) (w 0x1b5480b83ab15da 0x1f5621d87d50e1a 0x1eaa813c7ff0da9 0x197281bc27d04e6)) (q (w 0x15ac3f55039887e 0x9ec80e503b8ae6 0x197c31b860684f7 0x93c7418206a03b) (w 0x9ee50887ab04f6 0x3f7a741c3431e69 0x3041484f358846 0xa461a982048183))))) (q (q (q (q (w 0x13d427b843b15ad 0x3f7e0cf896286a7 0x30606282010181 0xaec17582570f55) (w 0x40f63668710818b 0x7da60fcc1f1149 0x3c84578503f808e 0x410632f8981067a)) (q (w 0x81a7f2c0371fc9 0x3f9428b80390066 0x1cec39e88cc9fcb 0x411621e86aaa087) (w 0x3e3e7c0843f1f1d 0x368e30280251b45 0x3e3e7e085471f1d 0x411659b90450851))) (q (q (w 0xb5a823c34506f5 0x167c8074ddb9bb6 0x403e5f085990b3a 0x36ac824c2b90eb9) (w 0x13dc40d82d9074e 0x3bc2825c1a109ea 0x412c1d382b908c6 0x68426a84f705b2)) (q (w 0x3bc2825c1a11fca 0x135415c8ad7202a 0x72c54586169de3 0x40563f589850ff2) (w 0xeac30b81ff0811 0x185a826c7d90ff6 0x167c80a504f8396 0xd0c38687d50daa)))) (q (q (q (w 0x3bc416c82d70332 0x33ec27a85730ade 0x12a2778c4d509ee 0x1024104827304e2) (w 0xf4402c87f50392 0x72657687c1130a 0x1f4c41590371bcd 0x102410483ab0fae)) (q (w 0x117c28b80330072 0xadc16981c908c6 0x9c67f281990d9a 0x185c1d587d70ffd) (w 0x11a401980390812 0x72436a851708be 0xb5c1a1870d0faa 0x3bc47f2819904e2))) (q (q (w 0x33ec27a85730ade 0x3f9a0e4c4d509ee 0xadc1a5824f206a 0xb6c103820b0da2) (w 0x40cf801505b2 0x13dc67d85730392 0x3fba0e4c4d509ea 0xdec2b9826f050a)) (q (w 0x2f847d181c884e3 0x3e8c26a904b201e 0x1d7482641c997c2 0x4054086845f08d2) (w 0x1c343ea86d50a2e 0x15bc2b981990686 0x13dc4b18cfb05ae 0xad46e48fdf09ea)))))) (q (q (q (q (q (w 0x73c30b470d89aa 0x403c3868be08fab 0x7260e48c0d0392 0x145c18083fd1f15) (w 0x1c361d5875d01ae 0x379e3988679204d 0xeac778c7d70f2d 0xcc01c84091c96)) (q (w 0x4231845f0a2e 0x392c01c85169f17 0x2bb43cb83d100b2 0x3e2e0008f8b0fce) (w 0x3e8e27b8cfb2015 0x230a7f3c6df0bfd 0x17fa7f7c8bd0e76 0x4345b9500b8c56))) (q (q (w 0xf6c175851696e7 0x641cf8015040e 0x1ffc5b986d50eba 0x81a3ffc59f09aa) (w 0x391c3ae8019002a 0x409e33681be9c8f 0x3fda81ac2850d55 0x402a5dbcb73176e)) (q (w 0x16645f04ff78bbe 0xc4c430500b83f6 0x1bec5a4504b860a 0x6140c6886a9693) (w 0x1f7c0e787fea09b 0x412c43b47ff9c8e 0x1f9c7c587fe9c8f 0x72426a87692076)))) (q (q (q (w 0x7ec5f0859f0b3a 0x391c3ffc5730dee 0x94c26a893709ee 0x403c0fd887b0392) (w 0x20143bb4e4783f6 0x5f41c141118222 0x9e41428110900b 0x2df4105851704de)) (q (w 0x37940018019002a 0x13d42b984f71f16 0x2f840e48e4719f6 0x44626a81fb04a6) (w 0x2df61a083492029 0xe0c105806902f9 0x9c438982790466 0x1c3436a901716fa))) (q (q (w 0x1e643d287910fa6 0x1bdc3b487eb15da 0x7247c581110b3e 0x2f8467d84f704a6) (w 0x135427a85731bca 0x13da088c1fb1c8e 0x44426a84f50ffe 0xd32088c1fb201e)) (q (w 0x3d2c70942719dfa 0x1ffe12a896c8e1b 0x2df637b8b33040a 0x1b5415f870d0f5d) (w 0x176c2f7870b0caa 0x1c2e3858b708e1b 0x145c38985eb0e19 0x1b5415f80d704e2))))) (q (q (q (q (w 0x3acc4b64b718bb6 0x77c0368205050e 0x1b542f48b7d1f7a 0x2dc4764851701ae) (w 0x1f9c41a86f7000a 0x1c4c19282c080db 0x3f942f485eb0daa 0x1d9c3e5806d0eba)) (q (w 0x167c37b87690f4a 0x15cc27b83a7073a 0x2f8426a89370a8e 0x4440fd82530392) (w 0x1f9c3868ec880db 0x3c1c38942c1800a 0xb0428b80d70e16 0x3eda160c6f716fa))) (q (q (w 0x1cd415f80d71516 0xb040ce85e90daa 0x167c37b84d5073a 0x2f842a38111180e) (w 0x135427b800503f6 0x1ea215fc06d126e 0x17ac36a87130682 0xe9c5088fe50bd2)) (q (w 0x1bdc3f582bf09ee 0x135449b85470b3e 0x44460381c917c2 0x2dcc036c1fb00da) (w 0x2d2413d80c4857f 0x28442f286550e16 0x8740608e28818b 0x1c4c11a834d0136)))) (q (q (q (w 0x1f1c3db876d0d4a 0x3142f786c91422 0x11ac234851702fe 0x1e3481d846308be) (w 0x2f8426a8fe51422 0x7242b7806d180e 0x24dc15f81fb04a6 0x26e088839d074e)) (q (w 0x71c17686cd0e25 0x28443e387ab04e2 0xe9c15f81fb0392 0x17a45a485eb033a) (w 0x135403681110136 0x43c0e682f28137 0x135427b806d0136 0x30613d82908137))) (q (q (w 0x28442f286551692 0x30650880c0818b 0x3162f58fe50189 0x1c4c1a083490181) (w 0x3067f285ef0d92 0x11ac23481c704ad 0x1d6481d87ab0f06 0x43c5db417f9422)) (q (w 0x6742f48b4902fe 0xe9c1ce80c50182 0x444036825309aa 0xafc0fd8be10136) (w 0x1b626a84f7126e 0x13547c083a309ed 0x151c805806d0222 0x7ec5f0859f126e)))))))))) (q (q (q (q (q (w 0x21ec0c4884080db 0x30603688748137 0x220a062c2b51b91 0x198c3034111831a) (w 0x5b20bfc6390366 0x2d608f80b51b7e 0x6b20e4cb651b5d 0x1b3416a42358bd6)) (q (w 0xc24183900484a7 0x9ee3178d6684e3 0xa4619f83450f5d 0x1c5215fc12b001d) (w 0x5cc420425384a6 0x11ae33584308583 0x1c2e2e88a952055 0x61c441470d995e))) (q (q (w 0x1db60c188408ecf 0x13da5b8ccfd1ffd 0x42c5b84b7d8876 0x31a5dbc85f16e3) (w 0x15bc4414be1815a 0x8cc3c981ac99fb 0x64389874b0bd6 0x2c8416b82db0d9a)) (q (w 0x359e0368109020a 0x36ba6e4c53b1ed9 0xc4445a4de58bb6 0xc2c4524e1384e2) (w 0x13da709ce131146 0x391e26a8ce91ffa 0x50c2df80531f5d 0xe9c72088d09e0f)))) (q (q (q (w 0x231c26a89550c6a 0x78c05980509c83 0x3db60bc8a0c83c7 0x1caa7c5c23f0e5d) (w 0x9c443c4faf93ba 0x3f9657c85129f6f 0x3ff6262863d0d89 0x401647e8db111f5)) (q (w 0x310a805c18f1081 0x391e0bb85bd1c8e 0x218a33ec67d0d51 0x33a43b4500fa066) (w 0x405e0c688bca02b 0xaac31e829f1ff9 0x2edc188887a853f 0x1b44a280c11c26))) (q (q (w 0x2ede008875c928b 0x1a2427982811f1d 0x1e9c41b8769074a 0x1e743d287c10e9e) (w 0x95415d803d03b6 0x39ac17782f30c1e 0x16742cc84d50a2e 0xe960368b730b3e)) (q (w 0x3ada6c2c53b1b09 0x39bc3a74e13873e 0x76c3ce87c11cdf 0x1bf4232860f04aa) (w 0x1cdc086873913a6 0x1354289803b00da 0xe9c7ec4eb7922a 0x16747fd806d09aa))))) (q (q (q (q (w 0x1bdc72484d50ed2 0x3fee11583829fb3 0x17642ef8daf1181 0x22fc0da863b0c06) (w 0xe5470983a7116e 0x1da480a87a509ee 0x167c2ce806d09aa 0x40ce08481050a22)) (q (w 0x145c7ec83fd027d 0x40ca1fec4d509ee 0x9c642d83fd04e2 0xff64378db110d9) (w 0x10ec2cc82711f01 0x13dc2cf859d126e 0x1cc4605427189aa 0x177c43786110c2a))) (q (q (w 0x18ec0da86030bb2 0x384c1d3886510da 0x2dcc288810f0eba 0x10a413883a516e2) (w 0x24dc27b83950876 0x1674060894509aa 0x1a0439a42718b3e 0x25163648926874b)) (q (w 0x9c6060831504e1 0x3f3a5b8c4370815 0x10ec8124c0b8bb6 0x9c475b8fb69f9f) (w 0x2a2473f427190ee 0xfea6d8c6ef1b62 0x13542898e4702ee 0x391e11982d487f7)))) (w 0x1c4c39a869f06f5 0x3ade37b83471cff 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2619680866042317520900),(13,62871669684270893737582734),(37,105014636109975),(54,5839167529),(64,7969916788280344584325),(74,900812294652559497),(75,1071984270166769830),(77,10805051408),(85,8412530502476195242009),(90,67103426701361150625464455),(92,549707644132965457773498335366),(96,11275001941),(98,391858251249393671),(116,100067639189659),(136,12953329760),(141,100615582834820),(166,68725181653069),(168,9224227824150620029075),(191,1085493417432424617),(216,8560068465856640852101),(224,1049447026616762533),(228,88859848212345678522023959),(241,7305698876042572267655),(263,100067437764742),(271,220455974060076),(282,88255606532848564664836100),(284,8892402627796626940069),(297,563000534983155748),(303,9445872513900143747260),(306,67102983767830900373586054),(312,5839167540),(317,1040457421158686884),(319,292766964148019217),(328,1819489987679658030),(329,106115355779241),(335,348489191385925354324619846342153684394153),(351,100615448477828),(352,79169199546393),(366,102266796662933),(384,463918595878494230),(409,119859586490514),(411,138004615659709),(412,1108009767241474203),(424,4575067281746565644332),(425,30226281806193013062418436),(426,106115557138606),(429,8302025743298780012704),(437,106115691372716),(442,67102725657544451289251975),(456,33853944789827131569438764),(466,8188207151),(473,8191327264457543311495),(483,574473094970082798742581878982),(502,999917878962151559),(509,29319919505400516070023191),(510,59848580340447028599095320),(532,224306412503116),(544,15053047628335000698926),(549,4868332964281059952614886513688712),(554,66800826099900788803485832),(563,4058707082415199346758),(565,1139541013222342862),(566,76473450466214450726142097),(567,62128246087753),(589,563003284902903825),(608,123709689569425),(614,999887088206897294),(623,14351972260597132320786),(655,999917878962077846),(658,1013428127551529110),(750,213861857525859),(765,557139516457718221803860828308),(785,55531042119757),(787,68726255394893),(830,508963388110798895),(901,633901772974240077091308118176),(902,77380587521269540660519072),(929,1085494518219399313),(933,213856219611140),(934,4827785482278566801817606686490711),(935,216055242866692),(936,1787951593732325385),(937,9335097462319832473764),(938,213858904293420),(939,3285263),(940,222652312633348),(941,3318039),(942,224851335888900),(943,7748447747163028619411),(945,3252489),(946,3318025),(947,10805780576),(948,1837537373819953237),(949,3219725),(950,10805780496),(951,68725651497020),(953,84122639433780),(954,3186967),(956,3252503),(958,1153060608666992819),(959,3350807),(960,68723839295520),(961,1819489987478298665),(962,3318043),(963,3350811),(967,3318049),(968,3350817),(970,3252517),(972,3350821),(973,3186983),(975,3252519),(976,3285287),(978,3350823),(979,216057927548972),(980,14646976032994075500562),(981,217707194990636),(982,508958989997170729),(983,222105241501740),(984,224854020571180),(988,3285297),(990,3350833),(991,213861052039244),(992,216060075294796),(993,220458121805900),(997,3350845),(998,77380587593325485431103688),(1000,42540427871886547525338012640223690902),(1001,3252549),(1002,495452588557656105),(1003,3318085),(1005,3187015),(1007,3252551),(1008,3285319),(1009,3318087),(1011,222657145061452),(1012,14942268070955837972498),(1013,217709342736460),(1014,14647120165776485146642),(1015,14757800630218742456338),(1016,15052948535398095282194),(1019,3318097),(1020,218259904036963),(1021,224307217989731),(1022,216060880781411),(1023,8388993063),(1024,55529699713069),(1026,87046201079882417162092560),(1029,3318109),(1034,3318111),(1035,6644211748),(1037,59380406329385),(1038,8892371098750474723463),(1039,959377234770149510),(1040,9335065928324669931654),(1041,138542827675701),(1043,2213848004917117108228),(1044,3285357),(1049,2213848004917117394950),(1052,8892362091552025682056),(1053,8560329705973257527462),(1054,8560329705973257527465),(1108,8006697660041149349940),(1159,463922444504809545),(1160,463924093772251215),(1161,1024094),(1162,51682885672982),(1163,563009333223923780),(1164,770131),(1165,4026982453),(1166,463922444504735766),(1167,105559626096665),(1168,143617669242663352779558404100),(1169,1071984270166614182),(1170,47832447057945),(1171,8188207207),(1172,77380587633869427754893516),(1173,8254840854),(1174,123710025089228),(1175,15101321420),(1176,51682885394454),(1177,77380587570808037050065044),(1178,3691421718),(1179,6174728277),(1180,8389361724),(1181,84122774159492),(1182,10268893316),(1183,7969952822025367494789),(1184,119859049816219),(1185,1134995625105686592),(1186,7584145507),(1187,12953575596),(1188,60480052568134),(1189,8117540287063797440665),(1190,192970331111500),(1191,8302007694811517321352),(1192,977365238222061640),(1193,454910297179234340),(1194,8597047484457519939624),(1195,8707894651363880632489),(1196,84116934934568),(1197,35187996295192),(1198,74357498236005668642955430),(1199,8523368657784919367830),(1200,8389509214),(1201,3691421732),(1202,9076811512942943682583),(1203,7382745171),(1204,9445872513898734166197),(1205,8302007727800893153481),(1206,1024110),(1207,999917878962102407),(1208,8006706667240404090934),(1209,25993934493259411985842180),(1210,12953264168),(1211,10268180520),(1212,30240126607365),(1213,30239925592079),(1214,8117540287063462060180),(1215,77380144799410671112683673),(1216,9445872508951536042172),(1217,2056286),(1218,3320765255823988736044),(1219,12214247460),(1220,990910129817165977),(1221,6308945990),(1222,5839167556),(1223,55529901023268),(1224,9445872497403912134830),(1225,84116263829544),(1226,11342651446),(1227,10268098600),(1228,8560262140434176327816),(1229,9445872508950931939516),(1230,6641553030194527731764),(1231,56631627382820),(1232,1153060607592603709),(1233,1013428677844189334),(1234,770139),(1235,77380587593335931865440464),(1236,1139534415481462938),(1237,77380587521269540660576461),(1238,5704810547),(1239,7584145502),(1240,131407076188334),(1241,8043753310768959438996),(1242,62129319985222),(1243,62129320009798),(1244,6308945942),(1245,1040445326731427912),(1246,9076816019291618558130),(1247,7969898747490334834833),(1248,97317584117820),(1249,508942496047562769),(1250,8560320698775009566884),(1251,9076816018191502762162),(1252,5570527285),(1253,201766424133708),(1254,33854018585810625662386222),(1255,108307264643142),(1256,770099),(1257,6308683814),(1258,900803498021822473),(1259,3320765255821304053764),(1260,2140029502323630850052),(1261,76171182117838041390874820),(1262,139100905971886),(1263,32989040255012),(1264,74357830281905344559374511),(1265,68726255132717),(1266,53332153090118),(1267,9335097462319832735940),(1268,9335097462319832735908),(1269,3691421734),(1270,59380406575172),(1271,486444291267928132),(1272,9224412492627606724791),(1273,454892702644117542),(1274,51682885673030),(1275,8389492828),(1276,6644473924),(1277,9335160511064878760114),(1278,454910296507981865),(1279,8412616123095850721344),(1280,8855464076159572877366),(1281,508960090381426720),(1282,436896997308817433),(1283,563017031214440493),(1284,633898146676441610708996030496),(1285,508942494772543496),(1286,508960090515308561),(1287,8255144021),(1288,218254266122244),(1289,50583239565348),(1290,9445602263833211363488),(1291,9445818460804647608401),(1292,184665178586136593),(1293,9076816018191838306482),(1294,328801260268757017),(1295,8412616116498780954676),(1296,68725651284021),(1297,201764276387884),(1298,10133700633),(1299,18611443528643608144297878235021197316),(1300,7969961829224622252167),(1301,563017029805252677),(1302,11878801440),(1303,109962437271561),(1304,1040433780048076967),(1305,508960089106333704),(1306,4169401049959085973529),(1307,436899746289025041),(1308,8254881845),(1309,463901001477644326),(1310,68726725247061),(1311,67627213692996),(1312,10804731912),(1313,563003285440069692),(1314,454910296977907782),(1315,46733808017444),(1316,756683907134595081),(1317,247715573369208839),(1318,9224227824150620070042),(1319,30240126844950),(1320,8560320698775009263749),(1321,47833453846550),(1322,968391031027835033),(1323,563017031214735452),(1324,3726571094801937383449),(1325,9076770979996205498463),(1326,963862685744357416),(1327,9224480046622218576019),(1328,131945757810729),(1329,62870046267194771252543621),(1330,8191327264458348617881),(1331,563017031214342189),(1332,113260906021007),(1333,68010194893611054185111712),(1334,972895731307806868),(1335,10805059644),(1336,117108257235078),(1337,328789163828887577),(1338,495452589698629654),(1339,508946894765105169),(1340,7674638264415596716168),(1341,67077793439838),(1342,74357239914028594649227462),(1343,8523409192380991725769),(1344,972895730301067411),(1345,900799093062967305),(1346,60480052568102),(1347,77380144848943668064821359),(1348,131957435981998),(1349,4095641104608263618604),(1350,56630687752199),(1351,8781695141208258961583),(1352,67627347927110),(1353,77379554481080115515695264),(1354,77380587521266241387438240),(1355,626468994951359375908892221589),(1356,9445746394417134698656),(1357,77380144799408473029337248),(1358,563017031214735420),(1359,9076870067985173766183),(1360,508946894630821896),(1361,508946894631018513),(1362,8781505959783715618961),(1363,463926292795432998),(1364,16040018014),(1365,109408319979558),(1366,9076811516241478590614),(1367,9076843046387410083975),(1368,3468393252709913182252),(1369,7969952822025031950489),(1370,74357461157846294518218887),(1371,68727060881502),(1372,32946549349750620708782124),(1373,77380587521266241387331744),(1374,8302021240249378193558),(1375,8892371100950437871782),(1376,360328106927792145),(1377,508966136420106257),(1378,7674750854956036792455),(1379,70126220906302428157116551),(1380,62129655570480),(1381,1080943079768596521),(1382,9076816013242291151026),(1383,56631627399206),(1384,1139540462862303355),(1385,9335043396576530505822),(1386,8781650092015966797969),(1387,30225949719762040749342724),(1388,8855391997672062066729),(1389,72846304040972138493051015),(1390,8855337958878606925848),(1391,9335065929974743187604),(1392,8892375604550803497161),(1393,9445746396616224669791),(1394,139101174472878),(1395,9076870068535266418886),(1396,9076838540037124833374),(1397,8855301925678172479529),(1398,30226466255621554296102916),(1399,1130533264211607716),(1400,77380587570812985120686244),(1401,9298185943824139460677),(1402,50583642480708),(1403,250093509938992619872183500836),(1404,8486403092793753395252),(1405,232759931426677612220204130308),(1406,1080990366486618164),(1407,62126769250321),(1408,77380144799411771899838671),(1409,66498890031610683836121220),(1410,42540427933789595742189732397735125202),(1411,508929300297359377),(1412,454896551270432809),(1413,990909030103941189),(1414,77380587593334830742864048),(1415,138004213055654),(1416,4169401060404647960601),(1417,508963389318750249),(1418,3136320334185749331972),(1419,508960089106317320),(1420,247720521641435143),(1421,508960089911697440),(1422,1080994217999302821),(1423,9076766467046702309459),(1424,46733808074805),(1425,68725651243061),(1426,31131979875570177766735876),(1427,131399223705648),(1428,106115355779217),(1429,1787959290313760772),(1430,37480832969667857997201457),(1431,508963389520142377),(1432,609139043400997661833436709030),(1433,8187682863),(1434,794715),(1435,1837530776884428881),(1436,15053052130835049431118),(1437,34155733477832071730741252),(1438,155037179535383),(1439,15053052131384536842321),(1440,508967237811044429),(1441,9261373529272213880982),(1442,2361457992901419450412),(1443,12819292332),(1444,563003834994483255),(1445,3173083187703512612868),(1446,8191327264457543008388),(1447,6308880455),(1448,1153060605444997213),(1449,972895730905170070),(1450,68725651243067),(1451,508942496047636512),(1452,1026926828717899792),(1453,3173083196499941277700),(1454,12953493558),(1455,37480722248671019093557292),(1456,59929558425677),(1457,247725470047715335),(1458,56631425687559),(1459,1153060607593250910),(1460,77380587498732848476881044),(1461,6308683798),(1462,14905216937577322717223),(1463,463926291654434857),(1464,418877101442629640),(1465,5838921747),(1466,3691192339),(1467,10805764121),(1468,53332421550148),(1469,53332421550112),(1470,51132995616845),(1471,4501460462632102674469),(1472,1080994217999442092),(1473,633901773896658352168154661036),(1474,5570486294),(1475,9335178530958864982098),(1476,3136297815087563980804),(1477,1153060607593251003),(1478,901179),(1479,118207634522244),(1480,14429642884),(1481,74357129233564152391417988),(1482,454903699236519941),(1483,108313439215748),(1484,56629546901545),(1485,4575211414528975290444),(1486,4575220423377497473100),(1487,463901000940683272),(1488,9445818439365111021713),(1489,65289669037080275546341511),(1490,9335025395928628043977),(1491,4169419068205819101221),(1492,53330676416537),(1493,8254840870),(1494,30224768984008543076139012),(1495,118210855485512),(1496,328785314934104086),(1497,3726625152843020312601),(1498,15089684372816524361732),(1499,224859053506566),(1500,130299712094288),(1501,1040453574143418569),(1502,990910129817329812),(1503,12147228726),(1504,139100905971776),(1505,6308634671),(1506,40134926139417),(1507,56631627227183),(1508,999917878961037335),(1509,62129655570512),(1510,9445602263833278513312),(1511,77380587498735597255950484),(1512,9445818463005818880122),(1513,770107),(1514,58035376132517817715196052),(1515,454917444675936324),(1516,33853465129440271045066768),(1517,33853243727977340482420752),(1518,118209782145156),(1519,37480832969667857997201452),(1520,6494042131851214160008),(1521,807167736690847856388574085126),(1522,3691388975),(1523,811102),(1524,167679415926828),(1525,33852284393686771224117264),(1526,4501496501875354517541),(1527,9298059801247560761369),(1528,68725651152941),(1529,8523395679932775022793),(1530,68725584339004),(1531,981902929958609095),(1532,3959873574),(1533,22542136057873),(1534,9076798001594171465878),(1535,8892371075659052998801),(1536,108312969494662),(1537,9076870067985376272585),(1538,22542136057861),(1539,68726255427661),(1540,68725651284027),(1541,463926292661289037),(1542,55529028624425),(1543,59380540940324),(1544,3726656680789526233092),(1545,30528919148021337955934233),(1546,463924644199129120),(1547,70126220906306276918108296),(1548,138553499295951),(1549,59380540940356),(1550,56631627014151),(1551,475422778704764485921533329460),(1552,55531578957860),(1553,990910129817288852),(1554,9076766462650871070886),(1555,968378385771675814),(1556,12684107808),(1557,360328107062009881),(1558,67076719501344),(1559,302086689357514680561196957728),(1560,436889300592959505),(1561,454889953395154949),(1562,1040449725718405270),(1563,972895727079120967),(1564,117110136283270),(1565,9445872508951535780027),(1566,90716957876292),(1567,9076798002144061317270),(1568,53332488609824),(1569,1837521980522930254),(1570,7121262964898364047376),(1571,9445872513900143411373),(1572,8188076111),(1573,77380587633869974691815598),(1574,108306794856456),(1575,486444289656987689),(1576,222657614962764),(1577,217709812637772),(1578,1957982),(1579,122610177990860),(1580,14967038156),(1581,132504104681649),(1582,436900845800652817),(1583,9076798001593969721415),(1584,9076798001593969074199),(1585,609136625549340423124380074134),(1586,9297978721614351212598),(1587,968391030020956309),(1588,486444291670548557),(1589,968391031363379333),(1590,562985690770808864),(1591,8523395679932774949014),(1592,609136625549358428175966994566),(1593,72846340893919642727358599),(1594,8560262142083443769477),(1595,7969952822025031950483),(1596,463901001410486308),(1597,8191327264457340936230),(1598,8523395679932774531204),(1599,66801010733996155004666020),(1600,131957436063918),(1601,436892599463739424),(1602,463924644064911433),(1603,549493036985049138),(1604,132503634845865),(1605,1067478469435760772),(1606,12027664488512367419431),(1607,13466573575556983988228),(1608,277331515718200808123054522372),(1609,8560081976655523119113),(1610,56628540227631),(1611,463901001544548359),(1612,2089231806845254059076751080964100),(1613,56631426162767),(1614,109406776270916),(1615,7674638256168252850309),(1616,55531511914501),(1617,563017030878896181),(1618,1013431426489106636),(1619,33853944789819433645621292),(1620,436900845800595473),(1621,727939573918184966781059522583),(1622,77379554490087314904653984),(1623,9445746394416597770400),(1624,1035950524204638342),(1625,905307647540011140),(1626,1826938),(1627,9335178533710866424028),(1628,9335065929974743072916),(1629,9445872513900143747292),(1630,55531511914569),(1631,454910296508121096),(1632,1108009217821393049),(1633,8892375604549394137252),(1634,130298906689604),(1635,74357129233564152391721113),(1636,83019436843090),(1637,508960090515644448),(1638,508960090381033489),(1639,972895730502000735),(1640,76473782494107423842164917),(1641,130299712036912),(1642,34155622797370932303855660),(1643,8892375604550803300525),(1644,68725986992188),(1645,508960090515800137),(1646,1062977070912282788),(1647,100615448576132),(1648,12282159236),(1649,9076770979996407218326),(1650,62128715882575),(1651,37480832969667857997201445),(1652,1842020078028251140),(1653,1031445275377049801),(1654,53198824209243672341971077),(1655,8449622216635707965641),(1656,508946894630887441),(1657,9445872506202488479932),(1658,42041724001885539835292774635983650992),(1659,59380406591556),(1660,77380144799411771564171424),(1661,6376087637),(1662,123153691680853),(1663,9224480049372071608498),(1664,68726054076466),(1665,990910679573217413),(1666,53330676228118),(1667,549493036112338997),(1668,9445746397716005191833),(1669,8302025742199402438809),(1670,77380144799411771899830473),(1671,76473450434700800018350225),(1672,74357719601440902302261449),(1673,8301967182757513920662),(1674,441397847553171511),(1675,8302034753247350358097),(1676,8781695141208057897161),(1677,1085491219885859020),(1678,75321446023236),(1679,8523368657784919343254),(1680,70126147096801536703266948),(1681,633901773121805020831254225044),(1682,8449581680390569533588),(1683,77379554490087314904318097),(1684,9076770979996205965462),(1685,436899747228819481),(1686,972894631594926228),(1687,53330676359185),(1688,8302007727800557535380),(1689,9076798002144061571207),(1690,68723839262773),(1691,131957436178606),(1692,9076838537839242788999),(1693,9335137996365948010660),(1694,9335137999112780685444),(1695,328780366661992465),(1696,77380144857964063808102545),(1697,391843406298685448),(1698,8389402711),(1699,1139528917520589001),(1700,508960090515251217),(1701,11207630870),(1702,139105066508434),(1703,70126220906298579530875015),(1704,77380587521264590978752660),(1705,1130525566757953671),(1706,76472860125378542650794137),(1707,123709488177287),(1708,8389533799),(1709,77380144848956864553558185),(1710,8449599696438547783828),(1711,8449599694788474871961),(1712,9445746396616225063065),(1713,138554573168781),(1714,8449581680389965119635),(1715,37782141979264944403849239),(1716,9335178524913699397813),(1717,1153060608667254995),(1718,9445872495206566863053),(1719,8781695141207319584934),(1720,77379554490087314971697305),(1721,508967235931873297),(1722,1135039063399170237),(1723,508967236401635369),(1724,1040449724912705683),(1725,8892362086054467592393),(1726,1062977070777794597),(1727,77380144848956864486310063),(1728,534855084371945943980223701127),(1729,7969961801733610045576),(1730,68009493665100585403318407),(1731,9076798003793396162710),(1732,1108005919353659542),(1733,1062977070777917636),(1734,72846340934460285912645768),(1735,1031441426146336915),(1736,130299711848496),(1737,76473782453557429774450736),(1738,9445746397716004733009),(1739,9335137994716412084412),(1740,7932955736241568268438),(1741,9335065929974743187652),(1742,8302025743848535490655),(1743,1139548160517439581),(1744,30829748465705265861550086),(1745,71335072983970160288530573),(1746,9445746397716005126337),(1747,423386197419933718),(1748,131957436039345),(1749,1837528577726980174),(1750,71335183677961894102401192),(1751,88859848212345678522023942),(1752,8855477612800871088297),(1753,1085491219885859022),(1754,29319919473868721944207383),(1755,959366236768223379),(1756,123709689569481),(1757,51682885427225),(1758,9445872513898734149806),(1759,67103426629303556386209934),(1760,2545920927288229289990),(1761,8302034750497363517593),(1762,8449626711987856973988),(1763,16617114660564635238629881849370001412),(1764,68010268698594047796912273),(1765,563017030409134125),(1766,6510272534),(1767,436900846270357521),(1768,3006791),(1769,60479448473622),(1770,9335065929424987136153),(1771,9335097462319832539309),(1772,1031442526463664276),(1773,9335178530961012203570),(1774,1139548159443050557),(1775,490936345016475718),(1776,1067469673342738564),(1777,68726859505751),(1778,88859848225856477404135430),(1779,122105677245192745599516722),(1780,9076798001593970114583),(1781,40878466961410820634091620507504132230),(1782,8449599694789079015572),(1783,74357498236005667703169159),(1784,8560320698774741164228),(1785,18777313057047181392524342728432074756),(1786,7674633757517434462344),(1787,64987179156600257604927636),(1788,9445746396616225054880),(1789,53332488675360),(1790,37480131907821365780660300),(1791,77380144799410671918325920),(1792,436896998047211552),(1793,114905475432480),(1794,122609573044256),(1795,77380144848956866029813934),(1796,954875284611965093),(1797,77380587593332632860598448),(1798,8523364151435908554902),(1799,1139534415213011092),(1800,463926291520200745),(1801,27203967239142594794635270),(1802,55528894382085),(1803,463893304023654407),(1804,77380144848956864553394321),(1805,77380587593332631719485585),(1806,463901001544704022),(1807,1153060606586691772),(1808,77379554481080115246923921),(1809,995412079304810661),(1810,47833453633555),(1811,463918595274121235),(1812,33539064520742),(1813,495452590436966473),(1814,495452590638293065),(1815,544757998046121431976292982854),(1816,47832447000584),(1817,131957436063921),(1818,9445872508950931742893),(1819,139103322218702),(1820,77380144799411771899814089),(1821,6644531285),(1822,423386199231766547),(1823,116560313360519),(1824,174368839231216295766424891032344908624258593647173638),(1825,508962289807368260),(1826,508962288800735305),(1827,490925348289396781),(1828,563017029469773901),(1829,88255274414892394825711620),(1830,423386197419933721),(1831,563003286044188752),(1832,309519165997522238921828179974),(1833,53332421533776),(1834,62127776063527),(1835,1139534415213011140),(1836,307043285955912527111399260236),(1837,14757823148216879308818),(1838,563017029805154349),(1839,10256777044790389964818),(1840,999917878961578119),(1841,1040455223477985427),(1842,279804977871408416812245041188),(1843,7382720599),(1844,8302034716959037333646),(1845,7382425622),(1846,30830486416546749686530052),(1847,14499523692989178331142),(1848,3505273228957730586668),(1849,4027015221),(1850,77380587633869427217891501),(1851,1022438075987951764),(1852,53332622811168),(1853,131956831281231),(1854,30829305680793252013326340),(1855,563017031214440508),(1856,42041724001879494541936253008205717640),(1857,68723436593188),(1858,21762140573662811898560516),(1859,17531416839961858464342022),(1860,7382687823),(1861,508967237542551600),(1862,7382769751),(1863,436896997912944708),(1864,495452587550883862),(1865,495452587550908438),(1866,56628540252207),(1867,999917878961954963),(1868,55528894382121),(1869,1153060608667254963),(1870,14161494171),(1871,67103352950413652806238343),(1872,3542193746401240399948),(1873,9445800424966601416864),(1874,61026586763311),(1875,67077793480783),(1876,55531042127945),(1877,47834259382345),(1878,105565801316527),(1879,454899300049502253),(1880,1783478785128718412),(1881,13503521126143398363185),(1882,8744770122914773704864),(1883,68727060570165),(1884,8117526769666905809044),(1885,990909029500002437),(1886,47832447229977),(1887,4990062091780815668180820811907206),(1888,9076870067985174806567),(1889,963883583378350217),(1890,9076870068535266394247),(1891,391853303446970393),(1892,30830929165428868883472390),(1893,3800484190580187258921),(1894,499956190131183666),(1895,56628540252201),(1896,463901001410486280),(1897,436899746758729745),(1898,309519165997544756920166334510),(1899,3800452665381587591193),(1900,216195324652494865),(1901,68723436609589),(1902,1071984270166507591),(1903,8302034738402198470798),(1904,954875284611965077),(1905,74357498236005667501957255),(1906,391851654179504153),(1907,549493036447842323),(1908,14647264289761727758386),(1909,423386199232012307),(1910,108312298430598),(1911,53332152868889),(1912,2662693),(1913,47833453879321),(1914,9335065929974877429893),(1915,1328595429071634469),(1916,16782821947026167265237107175562993670),(1917,56630687752233),(1918,55531914371117),(1919,1842007985816510510),(1920,240188478282967622498522669102),(1921,70125630574459423940616337),(1922,31131795439656287464644612),(1923,534850852799513325921020149785),(1924,3800484189480675614761),(1925,161082346160172),(1926,68726725238869),(1927,999917878962077849),(1928,14965727270),(1929,328789163828871193),(1930,1035941177416278183),(1931,486445391383273513),(1932,8389492796),(1933,508960090045882400),(1934,162179173105668),(1935,309518561313305554164793163820),(1936,11073454133),(1937,53332488675408),(1938,508960090381541449),(1939,34156176249234388490338350),(1940,14160724053),(1941,1035941177416278159),(1942,17531453733450004876681220),(1943,810742502202318997),(1944,563003286044237904),(1945,27204004159657834113449988),(1946,1567320846489067599),(1947,14647174208971610841094),(1948,277317913642401565425711497232),(1949,67077122302031),(1950,30226244885681618611650564),(1951,454910296508039221),(1952,8302025743299115614368),(1953,68725584339012),(1954,563005484866117705),(1955,25993897608793307228454916),(1956,454899299512557576),(1957,2089311044680134223620899460161575),(1958,454917444138770437),(1959,463926292795170823),(1960,436891499951816712),(1961,3726683708984293662752),(1962,1787959290783539204),(1963,18610672678221916912980718385530798089),(1964,508958440778506319),(1965,68727060930641),(1966,29017540436006924584230928),(1967,8389091381),(1968,40134926082070),(1969,549493036112338963),(1970,563017030879060045),(1971,6815127335798129937043953392230409),(1972,62127776325680),(1973,360328106927792153),(1974,508960090515578897),(1975,143617668984422448746939432964),(1976,490945691066671136),(1977,62126769537065),(1978,68726725271643),(1979,68726724976693),(1980,1783487582295244844),(1981,62126769537069),(1982,68727060570157),(1983,62129789599789),(1984,4575224926977527496780),(1985,9445602264933595349041),(1986,454907547997511750),(1987,4575224926977527496773),(1988,436895898468458528),(1989,9445872506202152607909),(1990,30829748429675369062522886),(1991,4575301489820795904048),(1992,563017031214809165),(1993,1013431976379195575),(1994,62129789788230),(1995,7584145478),(1996,508946893221715985),(1997,7584145467),(1998,12684025909),(1999,270245117787709446),(2000,65287897906426778783719559),(2001,4575224928076703613006),(2002,8523409194030192042134),(2003,67627347927078),(2004,62129319952422),(2005,4575080794195117850668),(2006,292766964819337257),(2007,9445872513898734067886),(2008,508950742452011053),(2009,8191250673024153862279),(2010,11207630901),(2012,12282404928),(2013,47831507476487),(2014,88859811120683203371794438),(2015,240188478356786131135161884676),(2016,62128782958640),(2017,37936372719621),(2018,15089828495700107870212),(2019,38552277361872608571644550915801882760),(2020,52232909922372),(2021,132506252427473),(2022,8389255239),(2023,4575224927527484579909),(2024,1837516481958084667),(2025,441403896880578610),(2026,633901772789619494721535385668),(2027,68725315878991),(2029,3763586205431351590988),(2030,4888635183343634662821144357437576),(2031,30240126869509),(2032,22541666271239),(2033,1135006620221620248),(2034,69520614136170277178589236),(2035,1130533264413204676),(2036,76473450434699699231654041),(2037,6308667428),(2038,1031423831544316038),(2039,9482765964655509372982),(2040,68726725025851),(2041,33551455035462749084246022),(2042,441397847553171506),(2043,1085497268072390852),(2044,30225949715258441121996806),(2045,292766964148117536),(2046,77380144857960215047700649),(2047,450407797197316118),(2048,499956188252135446),(2049,56629614010390),(2050,67707151633324070153257056),(2051,6308995163),(2052,4058770141607484596265),(2053,123705863905296),(2054,4575224925327924543566),(2055,684582331356708888),(2056,72846304040972138493558980),(2057,118478493701241618152095750),(2058,37782437136191065027698692),(2059,869294794445946934),(2060,77380587593330982452273328),(2061,1044962120431878238),(2062,9335137994714801275044),(2063,35737685041193),(2064,224306680922183),(2065,490917101146767368),(2067,76473302878739515617616004),(2068,7584071727),(2069,1139534415615606988),(2070,110016824881920223570468905),(2071,9335083949869669654692),(2072,7305658333200229924999),(2074,508966136890007593),(2075,1783487578738401321),(2076,13429788191944442880044),(2078,68726725247027),(2079,1035923583082487951),(2080,77380587593330983257538613),(2081,1157564208629153856),(2082,123314603001751481291939888),(2083,35737685065773),(2084,1842001388075270148),(2086,106113677393944),(2087,495452588557590569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690492,get4 s2690492 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690492 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ede39a8eb306f5 0x3f6639d84b30ba5 0x40963a0873b11a9 0x3e1a819cb3306f5) (w 0x40ee2cc859f0b3a 0xb6c11980190469 0x1a9a11ac3470e26 0x5fc5a3504b8d02)) (q (w 0x1bbc0f48db10606 0x1b441268daf11a2 0xd0c16c8e710566 0x359c08480190696) (w 0x233c0808511202a 0x8d44ad8c131ffe 0xe542cc827100da 0x39243b487a50f32))) (q (q (w 0x5fe185898d0dee 0x24dc0bf903b1319 0x5fe036887510f2 0x16c47e742359226) (w 0x8d40bf84d50a26 0x197c7f34769931a 0x10c2609ccbb0c72 0x6b416c4d678b56)) (q (w 0x2a2c39c4e498572 0x3ffc1a28dc09fff 0x3b226e0c03b0876 0x37066e08b4f969e) (w 0x40142b38afb07f9 0x144c75583c9079e 0x10ec1cf839d09aa 0x159c1fd8dc087fb)))) (q (q (q (w 0xec21d8bd31f9e 0xfee48a84d50a26 0x21226e0c30b1199 0x3c1c7ee8175011a) (w 0x13bc43188d31c82 0xec1e483950a16 0xc2c48a84d50a26 0x14f421d806d10fa)) (q (w 0x37042b384ef0a16 0x9c44c683fd07f6 0x5fc11a8769061e 0x1b44d78b4e80db) (w 0x8d41fd8dc10ace 0x1354289803b0876 0xc3c13883fd122a 0x21e40bf898d0ed2))) (q (q (w 0x7643cf87ea80db 0x304036893682ff 0x30611881ac80db 0x1444177423585ae) (w 0xff621b840287f7 0xb6421d801913ad 0xfec28b810d09ee 0x31415a859d0b3e)) (q (w 0xfee036827109aa 0xb6400c875d2041 0x2454086898d0876 0x31415a83fb13ea) (w 0x13d4036827109aa 0x316c1c9406d89aa 0x4365448620818b 0x1882138c1b30ea5))))) (q (q (q (q (w 0x5e451b43fb8d1a 0x1da62d58fd88a7b 0x1b0a48ac4490ba5 0x10e420149378d1e) (w 0x28de39d8cba93eb 0x89a548c6791521 0x11341e14b4f8cda 0x390651f8a569b83)) (q (w 0x3c1e3018de10c01 0x24a439384491ac1 0x1cd433b86209ac3 0x3f76599904a9f9f) (w 0x1cd403086811cf9 0x18040158de0a00b 0x193476a4de18c06 0x3ece0268fb29dab))) (q (q (w 0x1a9a80ace551cf9 0x327281dc6ab08c2 0xec43034c9d890e 0x15442c650518cc2) (w 0x41561f18430a0a7 0x4fa82bc2772095 0x2c9c310505980ae 0x417633b8096a0b7)) (q (w 0x2c8282fc3cf136d 0x1b6430150618032 0x15cc2b58984a0c7 0x419e2f484f6a0cb) (w 0xc0a5f1cbe30b75 0x7a46d8906986e6 0x41ae25f85d69b63 0x106a836c4bb0d8d)))) (q (q (q (w 0x4172837c0530792 0xd140d6505d8792 0x6b2838c2d705b2 0x1bbc6d84f0b9e16) (w 0x13d41d38fbe9b63 0x100a7dfc4d509ee 0xfcc3145073890e 0x41de02d8142a0eb)) (q (w 0x1b9c16483fb044d 0x41e63778b470606 0x19ac1d88fe70e4d 0x41ee1188faa9fcf) (w 0x3e027e3c08d1f8d 0xf5c53a507d892a 0xa04743507f8212 0x3bde77b81daa103))) (q (q (w 0x82a490c19f1241 0x5d450c508384da 0x1c0c5c189909433 0xe4c5948299054a) (w 0x2e0e0ba8bfa854b 0x3ef4105879f206d 0x1c3680b870ca10b 0x32ba843c33d05b5)) (q (w 0x24b43865089a02e 0x268440d470da112 0x7bc83c492d85b6 0x37d60468df49343) (w 0x180a844c23f037d 0x180a813c5ff204e 0x1b1a845c3b9037a 0x316c1d88431095e)))))) (q (q (q (q (q (w 0x30ec36f85ff0e02 0x2222846c65f04be 0x25dc42d508f8e7a 0x424e0868624a123) (w 0x5b40b285a51281 0x423631b908ca12b 0xd4a80cc4c52031 0x251c06250978572)) (q (w 0x426e3328430a133 0x246a84ec10b202d 0x228a84fc9630182 0x30ec62d50a18616) (w 0x42960809078a147 0x1b1a4f3c3b113cd 0x7cc00750a78cca 0x42ae3338226a153))) (q (q (w 0x1b7c38189e10e5e 0xa7453c50ad8e56 0x34463458d10a15f 0x1af2858c2590d7d) (w 0x98c85850b38d1e 0x41760e2905ca163 0x1b7c38189e1044d 0x33763158cdca16b)) (q (w 0xac285bc5ab0b99 0x96e06880c904b6 0x42e603281730285 0x36b285dc7590521) (w 0x2d7a85ec7270dbe 0x1540a050bf8872 0x174454a892ea183 0x43166578e372187)))) (q (q (q (w 0xd8a863c4491251 0x431c39350c9865a 0x41a60f79068a18f 0x1d4e3368f8b0ea5) (w 0xa427c5c0591465 0x66416a50cb84ee 0x52c0148602a19b 0x41a2867c0850772)) (q (w 0x157c27650698dde 0xb244f8833b01d6 0x434602c820881d7 0x41d2869c3ef0c49) (w 0x9a605b80b304d2 0x29fa5cbc027172d 0x1bb46014a7f8a5e 0x29962968a649807))) (q (q (w 0x414277ac5291de9 0x1cec70550518c6e 0x63e0c78dc89c17 0x27826e4c73b2031) (w 0x18c468849e18dde 0x318e3768c629a23 0x9a205ac00d0169 0x372467a426984c2)) (q (w 0x28ee0ea8a3a99eb 0x3d62740c2a91d01 0x16c43864f5988be 0x3fe601b8ff88e1b) (w 0x3a0205ac42f0169 0x1cfc3864e81896e 0x40661428a728e1b 0x1732571c17115c5))))) (q (q (q (q (w 0x187a86ac5a50b02 0x18c4eb50d788e2 0x42fc35449d7892a 0x1cbc38190aaa17f) (w 0x19c0a150ab8e56 0x358286dc17321b3 0xc0a6b0c7010b02 0x1a5a86ec6d70dc6)) (q (w 0x78c20f809708ee 0x11de1f481eb00a2 0x437e33f86791cd9 0x1a22870c2370d4d) (w 0x7347644dd19ba2 0x100c4eb8406a1c7 0x43960cf82d893af 0x2222873c17710b5))) (q (q (w 0x1f40a550e9893a 0x43b615d87aaa1d7 0x1ce26fac4c91be9 0x2794877c9d320ba) (w 0x435421850f18b32 0x43ce6888430a1ab 0x43d620684450785 0x43de2c085a50ba1)) (q (w 0x36b287cc6d707f5 0x43ee2ef8cdd047e 0x406a87ec3e9001d 0x43fe2cc89e50792) (w 0x43c44f280070a29 0x11747df40078b32 0x50c4f285bf1ff2 0x4f42de81050ada)))) (q (q (q (w 0x166426a8177131a 0x27745c5822689ab 0x3efe36f872a9717 0xb5a7fccb470605) (w 0x40449a5101867e 0x24b60d0892ca207 0x4f2882c2b905b1 0x6a44135107820a)) (q (w 0xe02884c80105b6 0x137486f50cba196 0x44366b68430a217 0x43de87b85d71bf2) (w 0x77a497cd6d125d 0x1c04494510f806a 0x409c0148cb89253 0x18b41da89c50a6a))) (q (q (w 0x162c21851118bbe 0x1d481851138b06 0x7cc1f4813100eb 0x445e34686c4a22b) (w 0x11b623682af15ca 0xf0452880290a11 0xe4c14c8990a233 0x42b288dc33d0533)) (q (w 0x260a88ec6ef0c62 0xc8288fc72b0b32 0x18c4236512186ee 0x1b143668aa888db) (w 0x447419e838b05ae 0x29e45724aa98c62 0x62414c838b14f3 0x16641b68aa910ae))))))) (q (q (q (q (q (q (w 0x62453c82989553 0x2384425836d055e 0x22cc236884494f3 0x16fc2438a791552) (w 0x2e0c0a180530b32 0x136c59d4a79978a 0x16fc2468e6d13ca 0x17c0828aa98b32)) (q (w 0x29e47dd8143027a 0x15941908bc50c12 0x26845724a799bf6 0x2686318911d06be) (w 0xffc57d84db13c9 0xb6a59dc0610912 0x210c00981892236 0x268444f84a31552))) (q (q (w 0x4042b28b3b1126 0x16f473c85bf0066 0xdb48838143027a 0x29e4446889114ba) (w 0x21e489086090a16 0x210423688889343 0xe4c5ff8ae488db 0xdb44208889055e)) (q (w 0x27c427d841694f3 0x177c1da862d0e06 0x27c61c982a51652 0x27c41af838b0035) (w 0x27c62c583e10962 0x2bc4f88f2510f9 0x162c2c188410862 0xdb453c869b10fe)))) (q (q (q (w 0x1d324f8c06d0aca 0x9740f786e30b32 0x3efc1c989910e56 0x21dc1268f9e8e9b) (w 0x3eec3a6833d15ca 0x5c448f89f106da 0x268443c887502ea 0x268640d88848e9b)) (q (w 0x22224f8c5990e6d 0x4f402f81051552 0x18245e28fbb0286 0x4c7f54a798e7a) (w 0x50c09e80331552 0x297444f91071996 0xc8439e8a79111a 0x29e63a686090a16))) (q (q (w 0xeb2554cbd32109 0x2cee7928b170876 0x16ec5f184db166d 0x1aac5e9903697c7) (w 0x20945f185b92072 0x1d2c3ae8a110fba 0x1d25ffc5990e9e 0xc0a03ac1f307d2)) (q (w 0x1f6459d4f9f8566 0x67c0d08ce917fe 0x41409d8aa90332 0x2aa62cc806d0e12) (w 0x374c035805f2215 0x2aa409f85150a32 0x3eec44488770b32 0x1d34304891f0e7a))))) (q (q (q (q (w 0x3e7a3a6c87514f2 0x2b9416b836b03de 0x29e6377833d06be 0x3faa554c1ef044d) (w 0x1d3442d4b3b8342 0x2ffe13783808e9b 0x3ef27cfd0cb06f9 0x1b443f4feb833e)) (q (w 0x388629a8e20a10b 0x24c428b84631cd9 0x2212865c6d30572 0x5b2883c87d2222) (w 0x446e2d5910b815e 0x44762ef862d1389 0x448e33583bb0c09 0x1cac4c881ef21b9))) (q (q (w 0x1d3444149918726 0xdb453c89908e9b 0x29e639f85870202 0x449639f85870531) (w 0x449e4ea911110a5 0x449446e866d06d5 0xcf467991271c42 0x432c16c82d70342)) (q (w 0x4fc035806500be 0x1cfc2c3860914f2 0x14d4862436b9f76 0x41a4373909504d2) (w 0x4041b6899115ca 0x1cfc2c386ef0a16 0x229c71088449323 0x264409f806b00ca)))) (q (q (q (w 0xdae39f858706d6 0x2646119822b0d55 0x1d340c6836b10e9 0x216c43c8321210a) (w 0x1d366d4821686d7 0x37aa53cc2772211 0x1a926f5c1e90dde 0x32043104e21892a)) (q (w 0x166448c90fe9903 0x15946958882a197 0x50c1368c92a1ff 0x5dc4414c938706) (w 0x449e37a8fcea24b 0x432a894c17706f9 0x3c84649512b83d2 0x3c8689588829927))) (q (q (w 0x44b62ef81b714a1 0x42b2790cf2106d5 0x44be377887f0b0e 0x2a22898c58710fd) (w 0x188441e8267225e 0x1bbc3958fbf21ba 0x1d32897d13103d2 0xb6441e819708f6)) (q (w 0x7a415986e71246 0x5440b85f08e9b 0x22247cf87590026 0x14c3a68db1110a) (w 0x324c19e912f0e76 0x50c08081050212 0x205e0f4806d027a 0x16442e884110ba5)))))) (q (q (q (q (q (w 0xf2402685191bd6 0x44bc7df8101107a 0x20f603691310a16 0x3f3c491c6df1b79) (w 0x7a4377830320d2 0x25c3598e329927 0x16441e482170ba6 0x4fc498851700a6)) (q (w 0x4046494e338da6 0xacc36681971c66 0x20f419e82d705b6 0x20f603681e92262) (w 0x17c42f7843d1ce1 0x1b4416989d1074a 0x399c59c4c938d9a 0x1eac34090571d12))) (q (q (w 0x324c70a8ce91422 0x4240828801067e 0x2ce453c837a9673 0x1b7c6404a798212) (w 0x90c120872d01a2 0xa840f486ef042e 0x222453c88848543 0x2102640cdb11673)) (q (w 0x4fc0298b470542 0x44c418190691902 0xa8603686ef03d2 0x2abc6f58087001d) (w 0x1bbc37382cb0e9a 0x14c59c813e8e9b 0xdec0cb826d042e 0x36c4150833d05b6)))) (q (q (q (w 0xa86285874d03d2 0x19cc26084570191 0xcec396815502c2 0x33b410b41618e06) (w 0x5841138295015a 0x3c89688410362 0x21fc095813103d2 0x22220b0c2fd2262)) (q (w 0x9b404b86770d52 0x118c01b8e6d07fe 0x65c28b82170792 0xb6c36982b91262) (w 0x440b0833d05ae 0x4ac09f8053001e 0x1b415081010262 0x142c3a681e90c12))) (q (q (w 0x5c40b9883d0e76 0x2c3a0b0c877102e 0x4366de8923021a 0xb6c16c82b71925) (w 0xdac0b0887a8363 0xe6475841619e42 0x14440308a110806 0x4f40a181050212)) (q (w 0x235c0bb849d1996 0xa8647388e911da 0x387c441891f1851 0x1b842808d03078a) (w 0x1bbc18190691b7a 0x1ba45828e9a8677 0x5dc78d44578dc6 0x1d2422b833a8e9b))))) (q (q (q (q (w 0x449409e433ba1fe 0xa840f4833b0202 0xa86036850b0a82 0xcee86d8aff11c1) (w 0x442222bc3ef0861 0x1a0412b48178522 0x774051881704ee 0x1d6450887a30ee2)) (q (w 0x2c3c6ee86aa8147 0xb5c1e483ff06f2 0x28c26e82b90a2e 0x4fc00980a380ae) (w 0x11bc53c81b1027a 0xcec444888510fa 0x18241818b470452 0x18bc31a863303f6))) (q (q (w 0x1b437781e92262 0x29c34b907483bb 0xbd488d9095015a 0x21f486d88410316) (w 0x1b9c0f486ef0a16 0x77631a863303ba 0x21f423780610145 0x4fc3048889110a)) (q (w 0x774080813d02e6 0x44c431a863303f6 0x1b41b581e90c5e 0x18d431982a110ee) (w 0x28e0b0836b0c5e 0x399c21486491c41 0x38541d0898e82c3 0xae406d41dd8352)))) (q (q (q (w 0xc2c051887a8543 0x1b8465b40a386d6 0x21e217ac665174a 0x4c483440a38146) (w 0x28e051885a8677 0xc0a1b5c0732061 0xde46c947718592 0x4014718483d867a)) (q (w 0x3bcc1e882f316e6 0x3bca491c10b1256 0x42c73586771dba 0x21da495c10b1a96) (w 0x374a051c0a31d7a 0x263e5028da720ba 0x33bc28484e501f5 0x29e61da85350b0e))) (q (q (w 0x2c162638d9d16d5 0x2ce61a28ffb05b5 0x263e2cc810b131d 0x4312051c0a310b5) (w 0x320639f85b1209a 0x2f943408e5504ad 0xd3c3e2875512f6 0x324e2cc8bd3093a)) (q (w 0x33b62cc891921e1 0x43c178803d0a31 0x16c482690f69a97 0x32ac4f54d938b0e) (w 0x1d4c85e4cab926a 0x11c426084ce8ea7 0x1b7c8934d9d888a 0x11d43144db18dae)))))))) (q (q (q (q (q (q (q (w 0x37ae23884309b7b 0x343a6aec5351ab9 0xeec2184e218316 0x39b63a790129c67) (w 0x2f6a744c1092181 0x14546e9846509b6 0x28662cc85191432 0x371e0d081991b8d)) (q (w 0x371a504c33d1411 0x84430f4dc7856a 0x136c28a42118c52 0x32aa758c59d1d37) (w 0x3de2655c7ab0f3e 0x125435586a90ca2 0x3baa78dc7eb206e 0x71c4f54eeb89ba))) (q (q (w 0x1c0421984309e43 0xe04148883d0fce 0x121c6bb868106f6 0x16743b385cf016a) (w 0x33523b3c2850b22 0x125439b89190dfa 0x260c1bd8381107a 0x21d4142901f0ece)) (q (w 0x3c444846f061e 0x3d407785870a6e 0x407c0d081b08ecf 0x22241878875220e) (w 0x28c44187670146 0x298c24085ce8363 0xef401384c10862 0x14dc28184e30a12)))) (q (q (q (w 0x3c08d8fa08903 0x2a8c420900b0902 0x1394444830f10ea 0x14dc28483950a06) (w 0x38cc23f85ce8237 0x102c3218629090e 0x52c0298aaf008a 0xfe4377812503e6)) (q (w 0x49629b8509072a 0x28c44185870235 0x120c218411b8362 0xebc0f9862900a2) (w 0x21f4007807907d2 0x13943728cb90dde 0x21f23b3cadf09c6 0x4842c387671d76))) (q (q (w 0x28c036811b12a2 0x120c028411b8362 0x46e08d888280a3 0x38ca0d8c30d10f5) (w 0x36c4587864307de 0x14431447678e02 0x6c4051405187de 0x1b43b9411b8236)) (q (w 0x844a749518146 0x32e456f84e5001e 0x229a531c0a30a6e 0xe040b88d85024a) (w 0x298c4c9830f050a 0x254456f86e509c6 0x14dc2c388b305d2 0xc3445241258146))))) (q (q (q (q (w 0x46c45680a3024a 0xdaa08dc0a30242 0x111420184cf0792 0xfe405a85cf090e) (w 0x1bd46ed4125872a 0x10c4227873713a2 0x4942c885ab0b4a 0x2cc2092c5370b0e)) (q (w 0x3ad43968ead06ea 0xf240f18b3086d7 0x10c41b585910a26 0x134c37284e300a2) (w 0x49428086db0dc2 0xddc05185370b0e 0x18d423b405183d6 0x28c29b805110fa))) (q (q (w 0x3d40a48147001e 0xddc18c80a301de 0x14dc041894e80a3 0x3c03b894e824b) (w 0x14dc56f84e5024a 0x46c18c80510146 0x7ec848405186ee 0x31a092c0a30272)) (q (w 0xe2c5cb84cf0152 0x39d46cd911115ca 0x1c042718d610e56 0x175c6fc8d6d0862) (w 0x3c09283190e7e 0x14dc2c38149028e 0x46c05180f501de 0x84007405180a2)))) (q (q (q (w 0x2b7c2728cb90296 0x1cfc18c40a98a6e 0x2abc32185f71266 0x52c054807700f2) (w 0x1b9436d8cb90b0e 0x2a60c3853715be 0x14608d80a300a2 0x1cfc6aa892f0bad)) (q (w 0x2542063c8a5133a 0x28c08d80a900a2 0x3bc07a893a80a3 0x11d410883188153) (w 0xf242e784450862 0xddc28a85170b22 0x32e40808587030e 0x138c37284d30db6))) (q (q (w 0x28c29b80a915be 0x36f2092c0510236 0xad41788431038a 0x35542e788b5088a) (w 0x145428b85910792 0x32e42c381870202 0x138c37284d30db6 0x494054853715be)) (q (w 0x2a602880a30236 0x12841c0883d06f5 0x229c37088450512 0x3d475d8d030902) (w 0x61c08c811f001e 0x22cc06385370b0e 0x161c29b80510152 0x2dcc49040518146)))))) (q (q (q (q (q (w 0x43c5b140a992c6 0x2a615a80a9018f 0x73428687591bcd 0x2e345e982ef16e6) (w 0x30340cf80a91c52 0x220a054c2b512c6 0x1f346d9405180a2 0x25fc08dc5d71bf2)) (q (w 0x49639d85370b0e 0x28c0288149830e 0x78e834822680a3 0x1cbc37187030cce) (w 0x68416d42118e56 0xdae3d8844085e3 0x1cbc38186672131 0x14444143758e56))) (q (q (w 0x11de1e28d9a8883 0x42543968269169d 0x1bbc18190dd0592 0x110443f42c98bbe) (w 0x1c0c0f1444180da 0x1cbc395866d0dc6 0x17de1af90bc83c7 0xed431b8d8b1a49)) (q (w 0x138c280483d8cbe 0xad470e492f8b06 0x5942ae81569277 0x3bc00780b302da) (w 0x43ea2aecd030a06 0x5924a7c65f0c56 0x2d475f49519d3a 0x1b5c36f847308e2)))) (q (q (q (w 0xdbc33387290d86 0xc340c28393128e 0x42c49d44738d16 0x264e2498f8492ff) (w 0x322a531cc7f0c09 0xb7416785070016 0x2d3e251885285bb 0x27925b1cc8b0a01)) (q (w 0x1b7c12f4c7f8da6 0x36161278bea9aab 0x32ec60987011c65 0x23ec78b88fc9827) (w 0x4926c5c8ad1132 0x37fc08d4dbd8322 0x376e2c3892c8237 0xe3408d4de7910a))) (q (q (w 0x285c615411b8b0e 0x18fc4588af91c5a 0x285e45388af111a 0x1b0a57cc6e10a01) (w 0x12cc7ec8e1d88fe 0x181479785069d6b 0x3c5e0c68eb49d7f 0xe3e78b838f0ed1)) (q (w 0xd5c5728c5b126d 0x3afc1c78e329e2f 0x10c40c68768871f 0x1da27bcc9690e02) (w 0x5c409e4f85a09a 0x141a7d0c5871bfe 0x25a43708bcf0382 0xd745858fd48383))))) (q (q (q (q (w 0x3de2585c9690dc2 0x161c1ae8cf30cca 0x2dc2d5816e9ef3 0x17646628cb69f9f) (w 0x1a3437786290dbe 0xf3c1e488d103de 0x14d41ca88c7143a 0x3f562c38adf0a0e)) (q (w 0x16441e480b70909 0x3f3a242c5150a2e 0x1a3c2428101168e 0x32dc33284310966) (w 0x1b8426984e31d3a 0x17c2242c2250b0e 0x42aa7e7c1a30742 0x35fc1134ffb95ca))) (q (q (w 0x1b7c38182711912 0xb5a138c6390cbe 0x1c043958d7f867a 0x12fc36150058b0e) (w 0xaac80284310cca 0x38441082dca00b 0x32dc37582cf001a 0xb3e2c3870109c6)) (q (w 0xb764378e2d10c9 0x10c43328d7f19e5 0x1a342f086f3059e 0x89428582b5200a) (w 0x21dc17485871ff6 0x1da2167c30b10f2 0x426c49946f3a02e 0x161c29b80f70f9a)))) (q (q (q (w 0x20c63cf88309267 0x11de2c38d0308ed 0x1cac197866706c5 0x1c042718563196e) (w 0x9c460950058b0e 0x2e9629c8ba484e3 0x304e0e783cf1dc9 0x6442eb8d612219)) (q (w 0x37e26b0c5870a6e 0x18a2772c5370322 0x7c634881f107de 0x1732805c30b1185) (w 0x37407d5013895a 0x161c7728d60a02f 0xe4c6d486209ac3 0x21bc6de88d09dcb))) (q (q (w 0x19943708476a0eb 0x161c08d8cf30e56 0xe361c685d68237 0x387a84ac72b218e) (w 0x11dc2808d6d071a 0x161c08d90950dc2 0xe3634c86c28237 0x366a6b6c4b3216d)) (q (w 0x161c719846b1ad6 0xe6477e8bde88d7 0x6847088b09181e 0x199c3614d6b8bb6) (w 0x426671a8b8aa12b 0x297484dc919121d 0x303444c850b1126 0x42de6068874a157))))))) (q (q (q (q (q (q (w 0x1b4c26d86831ad5 0x1f0285ec90f1c5a 0x21743ce8db50926 0xc340e484db0d06) (w 0xf3c48e890f1c5a 0x224c447889114ba 0x21f20e4c5db0a16 0x1c242cc8a5da17a)) (q (w 0x28a0e4c1c90d36 0x223c4488db5861a 0x311423950c1913a 0x162c2dd8431093e) (w 0xcf41ba85650b06 0x28c186818505e2 0x1664860869b110e 0x231a239c87b05a2))) (q (q (w 0x11cc46f88b71b6a 0x35aa0e4c1c905a2 0xe842ce84292092 0x38447a790bd087a) (w 0x110422d88fd1b16 0x226446d892d2226 0x1a6c38490b70392 0xdaa0e4c88505a2)) (q (w 0x1ce44f2846504aa 0x16644f58bd31232 0x11ce15a90ab1d5e 0x1a1460e86d31df1) (w 0x2a9c716891d121e 0x166452e8bd31126 0x2c2248ec69b0e12 0x261252ec33d0566)))) (q (q (q (w 0x2cd439c820504aa 0x16f422d849306f2 0x8442b291130b76 0xd1419e88790242) (w 0xb4444380a305e2 0x21f40d0859917a6 0x1a6c239891d10ea 0x72644288830392)) (q (w 0x229c463831310c9 0x6a108cecb1dae 0x21ea239c221053a 0x3e45b1491d8626) (w 0x25a4585872f0dc2 0x199c00d4b0986ba 0x1a2c15780af0d86 0x221c6dd8431107e))) (q (q (w 0x16f4243849f02e2 0x2c242b2858b0b76 0x350a3e6c7cd0b32 0x1f34431806b123e) (w 0x142c43b891d0a82 0x7242cc88750422 0xabc422421190fa 0x28c42f8a171952)) (q (w 0x2efc45188a5061a 0x1f360e485990422 0x22dc4538305118d 0x220c0e482110f9a) (w 0x9547e78a268423 0x246439c89d30d92 0x21d42cc87371dd6 0x216a3e6c87d0d36))))) (q (q (q (q (w 0x247643c8309178a 0x216c513c30910f1 0x21d448e81771613 0x72410887cd10ee) (w 0x18c7a441c990fa 0x1a24417874f0f4e 0x1ce44e98eab04aa 0x2dac775810f1232)) (q (w 0x220a108cbd31d96 0x32ca0e4c8850392 0x1f36281814b09ca 0x16f4417c5651259) (w 0x14e475d87cc923b 0x2c2e18688788f9b 0x5d478b8ba11081 0x21e442d911306da))) (q (q (w 0x24b42b285bb090e 0x28c4438c0f0c8a 0x24740d082d11616 0x2476606887b0b32) (w 0x1f3250cc10b1431 0x25425b1cebb127a 0x514007855d0166 0x8941b78b6301de)) (q (w 0x14e40c28ebb1ff6 0x16f42b28a1910b6 0xfe434d8e790b7e 0xc4c43b41458b32) (w 0x28c76b88b08abb 0x11b4443495190be 0x121c42d8ed702ea 0xd741ba85650b76)))) (q (q (q (w 0x5140b8855d12a2 0x247443d85990d36 0x2d7443b414590ea 0x51443a891d08db) (w 0x220c44281c910f6 0x24762718430828b 0x9542328dd107b5 0x274417689e50c1e)) (q (w 0x373408789190e72 0x2cec43a49518b32 0x2cd46fe4a198b32 0x16fc2de8e791c02) (w 0x2d8e2cc806d0e12 0x21da622c30910b5 0x2d8c0bb8b099612 0xfe434d89511432))) (q (q (w 0x220c44281450392 0x3c5c1e79072828b 0xe541da8e331126 0xd744a78ebf113a) (w 0x1b7c370870106be 0x72632f8cbb1302 0x253e2cc89831975 0xb540638bd31241)) (q (w 0x444a490c2b51dd6 0x428c36149839e2e 0x97c37a87330cee 0x260e2cc865f1306) (w 0x91606682450035 0x1cca197c32f02c9 0x30ec37a8227150e 0x260c43d4a1984be)))))) (q (q (q (q (q (w 0x253c2b285bb090e 0x141a4c1c1450b32 0xcba543caf105ca 0x21e41b190c90242) (w 0xcf412289210552 0x2bc2398a1905a2 0x21d4889885b1082 0x16f4243817102f2)) (q (w 0x197c2cc8d2b0b76 0x253c2c5856506ee 0x12dc14e82448243 0x444c42089dd016e) (w 0x37ec0b8817910ee 0x89a122c58b0aca 0x12dc05781b908e6 0x21dc889884114c6))) (q (q (w 0x1b8c6fd817102f2 0x91412f8c3b0dbe 0x253c2b2858b0242 0x220c0a2865f1306) (w 0x82c88782048243 0x9164968884828b 0xaa656486792011 0x2f0443a824510ed)) (q (w 0x2ca4058801a848b 0x2c61af835715ca 0x121c45984a3108a 0x24140588b4e865f) (w 0x21ec218832f05e2 0x16f42dd8171090e 0x21d45e0833d0b32 0x9142b285830b16)))) (q (q (q (w 0x91688f80b18242 0x22ca197cea30ce5 0x17b40d0843519aa 0x3352239c9190bde) (w 0x8a423989050932 0x1b2439486450ce6 0x1cdc59a89190dea 0x19e444444738b32)) (q (w 0x16ea4a7c0a3110e 0x2102239c59908e6 0x286642d898382ea 0x92406680af2225) (w 0x251c39b86f50e52 0xc4c50c82a5070e 0x16f42dd8171090e 0x9142b2858b08e6))) (q (q (w 0x484058859910ea 0x3dcc44440b190f6 0x484058833d10ea 0x16645a885bc848b) (w 0x52c0808dcc854b 0x121c29c808b08aa 0x16ec43e885b015e 0x159442091131e4a)) (q (w 0x5dc0bc8889223e 0x9142cc82a502e2 0x2222058c1210162 0x2f0443b42458242) (w 0x253c51c873288e7 0xd7419e85991616 0x11cc19e85991242 0x2ca643d812110ea))))) (q (q (q (q (w 0x243a5a7c4d31991 0x14025e0ca7b0d96 0x2482664c3b50a72 0xa92054c5990152) (w 0x251c7c142a59652 0x1cbc322866d0d56 0x248624e8f250aca 0x279257ccaf90e55)) (q (w 0x11541e48d2509a6 0x335604580af0832 0x16ec24384a31086 0x14e457c85652226) (w 0x16644908893076a 0x2d44792492182e2 0x33544234b518b32 0x16ec21884870946))) (q (q (w 0x24bc57c85650b16 0x1b44b888b7076a 0x2d4418681710b32 0x3352490c9210152) (w 0x22a42188845076a 0x5c40368313114e 0x128c243858b0b06 0x2d9c2cc85650b76)) (q (w 0x22a62cc892116a2 0x166405189af110d 0x25c60f884309243 0x3c407c8b67801e) (w 0x350e594911e99ab 0x420a6b5c1cf1f51 0x6e420d801b00a6 0x447431683e1032e)))) (q (q (q (w 0x219421883b5015e 0x263c316887c8037 0x16646b588870036 0x121c182887902e2) (w 0x160c2c58a190b76 0x2d444908d430aca 0x48444488a910ea 0xa9459485990162)) (q (w 0xa9648f88628037 0x106200dc01b10f5 0x3dcc43a48a9a0aa 0x248600d8245067a) (w 0x2e2c36b870119a9 0x28662ef872b1a46 0x3492594c2850701 0x22c22a814b169e))) (q (q (w 0x21f425880af0a72 0x444c4208f2510b6 0x5c40bb911f0aca 0x166443a8f6d1652) (w 0x2c400d8921048a 0x399c732401b9106 0x2c633c85db0396 0x2e6a122c6791d25)) (q (w 0x1cf443d49219842 0x33562d8801b16a3 0x14e42818b4f0f99 0x2cee59d855c8f9b) (w 0x2d3e03183a1162d 0x166443a8b3b10f5 0x17c6744b3b910a 0x362e7758fc49a87))))))))) (q (q (q (q (q (q (q (q (w 0x1d746c589311a95 0x24644f249319dd6 0x2cbc49880011d92 0x352e39c867f0852) (w 0x19ee33d83d51291 0x68c6198b2d0be5 0x5d45ed8afb0742 0x2bee5cd85bd0b76)) (q (w 0x22226c5ce010b7d 0x253c39c4db599aa 0x253c6a58b5c929f 0x1b43848b9b1e4a) (w 0x21d466a8b3b1b6a 0x1bfc3aa8802929f 0x1ccc2bd827304fa 0x123433f85bb0d52))) (q (q (w 0x21d40368709129e 0x41486f494f9b6a 0x1b3c4f285150076 0x10ec0d18f6b0bda) (w 0x19242dd86a51242 0x2cd44a784230932 0x1b43848db510b6 0x221443d88751676)) (q (w 0x289c43b49218b32 0x5e45ed8211205a 0x1efc2de85bb104a 0x248403687091736) (w 0x84659a869b10ea 0x10ec4a7cbe70bd9 0x10d44a74a27887e 0x84451385bb0872)))) (q (q (q (w 0x38bc81687728423 0x2c224a7c4230796 0x20a44a78951205a 0x16ec2b2857b1012) (w 0x4e443a806d0e12 0x84421384230d36 0x11844b389e4884f 0x846108842708ba)) (q (w 0x1d22213c7cd10f9 0xddc2d8801b0422 0x216a108c5991242 0x21d4036870915f6) (w 0x362c59a869b0422 0x1f36108892121ce 0x24843e690e71cf1 0xddc3a485990422))) (q (q (w 0x8462d8801b1242 0x22123e6c64b189d 0x5dc5e242118422 0x20a687485be9013) (w 0x1902490c62d110d 0x65c30286070bbe 0x1aac10583950c8a 0xfe414380691582)) (q (w 0x1e2c5e987a6929f 0x1aac340827d02f6 0x11bc5cd843f0d4a 0x1b409c849d0b76) (w 0x12744a78b350e12 0x21d45b18211211e 0x16642d8801b0e7a 0x423c00d496790f6))))) (q (q (q (q (w 0x2cd45cd4a278b62 0x216c7b5843b1583 0x1b438485bb08de 0x289c2cc8875093a) (w 0x2d8c4b382a512ce 0x1dcc0548b0a92cf 0x2a629c83b50a12 0x221c4f286cb14f5)) (q (w 0x108420c862d0792 0x2104889808b0962 0x14e41da806d0152 0x357c4908d208117) (w 0x159433c8ebb1992 0x128c14385bb0d52 0x36d443e83b50116 0x1664108896710ea))) (q (q (w 0x263c5ae408b90f6 0x26bc443862d0146 0x259c43e8a2710b6 0xa942cc808b0422) (w 0x3372045cb630116 0x32cc20c40a9832e 0x332426985130792 0x16fc2b284871d76)) (q (w 0x363c29c83b50b7a 0x12248038dfc854b 0x16f473c806d0e12 0x166443e89218b7e) (w 0x259c2cc82a492cf 0x362c5cd42a58422 0x259e73c806d0e12 0x289e42d880910f9)))) (q (q (q (w 0xb940a182db10bd 0x39dc029872d067a 0x17fc20d81970dbe 0x289c1da8637203a) (w 0x259c26d85130792 0x121c2de85650cbe 0x84443a88890b7e 0x1d22152c08b054a)) (q (w 0x6c15282e58d36 0x166404583770b62 0x137402c874a854b 0x200c2898409002a) (w 0x2e6c2bd83cb1d1e 0x34c85490ca8797 0x17fc00388790782 0x18ac2ef850f21e2))) (q (q (w 0x18c1e788871372 0xf2c21d84030816 0x5dc03687090b76 0x197c43a808b054a) (w 0x2a410540078422 0x262c1e783ff110e 0x124c3f38bd30f06 0x21d404580070912)) (q (w 0x10c2003c2110cbe 0x269400340a9896e 0x3a04218400790fa 0x6fc4208ba500f2) (w 0x3dc07a86e5001e 0x407441e892f0bfe 0xed429c8d8f0c6e 0x5e4108865f000e)))))) (q (q (q (q (q (w 0x1e444808b054a 0x1a108c3b51d71 0xddc2d8801b05ca 0xa940bb885b0116) (w 0xc5c003c5990116 0x1ce412a8caa8037 0x2f4c48d89eb068a 0x76c41886888117)) (q (w 0x43c12a890f1d56 0x2dac4e987391232 0x254434d800703f6 0xa9600389950d36) (w 0x6c43d42e59052 0x29c51680ce8797 0x109c077800f1082 0x1db443e808f1d76))) (q (q (w 0xa9400388890946 0x16f42b285bf090e 0x22a172c3cb05ca 0x21da1ffc00703f6) (w 0xf3c1ff8427862a 0x12742dd85651c5e 0xf2c00382a51112 0x1d6464a88168af7)) (q (w 0xad401881dd07fe 0x3bc3b9800f110a 0x3bac1e5857b01ea 0x265400343ff80da) (w 0x24f21ffc3ff0af7 0x14542698505076e 0x14e4047814b0202 0x2f8a344c00710fa)))) (q (q (q (w 0x205c72a8c950b72 0x24c43ac89eb0fca 0x221415a80311c2a 0x3d40778773001e) (w 0x3bac444887b0d12 0x5c4152801b00da 0x1c4ca83ff05ca 0xa9639e8d5a8037)) (q (w 0x3f92045d09b0115 0xf2c0458ced1232 0x1c0fd8639062a 0x324a045c3f90036) (w 0x222448d89630462 0x109c15a808b0e12 0x1d2439742e5800e 0xcf41bc86ab0c8a))) (q (q (w 0x12742dd891b0aca 0xddc04585b11112 0x1c213892105ca 0x18ec210408b8af6) (w 0xb961da8539011e 0x1c2df848710fa 0xffe25884308797 0x14e417284bd125e)) (q (w 0x5e443e8841076a 0x1c1e5831710f6 0xeb200dc08b0036 0x22e2048403002a) (w 0x6a1e5c6e513cd 0x36ec00dc85b0b32 0xed420d44bd8b32 0x12f443c457b8c76))))) (q (q (q (q (w 0x1a2631d89c4897b 0x5dc003830b10f5 0x1e25e801b16c6 0x107200dc92f0861) (w 0x23c6c783b521fa 0x17fa25ed12d0a72 0x2e923b9c449088a 0x107423884310796)) (q (w 0x14e404782e5125e 0x39e45cd43cb876a 0xa5c88b48298b7a 0x421c3964921a132) (w 0x28a498c1970dbe 0x12f688e84bd036a 0x26744488ddb119d 0x254682181251b7a))) (q (q (w 0x21744368ddb10bd 0x218a4a8d04312a2 0x25440a489679ef2 0x262e00390430242) (w 0x26964c581390639 0x289e4678ddb1149 0x22d44688c13118d 0x262c4d28f791122)) (q (w 0x269600390430242 0x22f447d8c0d1159 0x3b2c4534a2d9132 0x223445188b1115e) (w 0x21746ed886c911b 0x3af444748a38e76 0x240c4bf88be9163 0x52445188b11bb6)))) (q (q (q (w 0x1c516873b111a 0x236c1e78b98911b 0x1c47e8899117a 0x35440b88a089147) (w 0x3dc09284b30d1e 0x21b2458c73b1266 0x2174430886f1d96 0xf3c779493390ca)) (q (w 0x2274447889312ff 0x21e477d88869413 0x228c45889331412 0x161c39d9099111a) (w 0x22364d2888d1146 0x3e8484e810b1169 0x4842c38dff12a2 0x218a451c0072086))) (q (q (w 0x22d44688ed7030e 0x38e42c8818d1122 0x410c09085871bfe 0x37fa090c88d000e) (w 0x22c62c3873b030e 0x24ce39d810b1f41 0x23f444c8efb1179 0x22c418f49a5800e)) (q (w 0x22340908377134a 0x18fc45889a48243 0x1cec4b3488d8242 0x1cec7bc88b49163) (w 0x2234458893312cf 0x2694090863f1146 0x37fc0c3831e911b 0x18fc44683770b0e))))))) (q (q (q (q (q (q (w 0x4864d2873b0242 0x267483a8ecf1121 0x1c09c8dbd024a 0x3b3c42e4125934a) (w 0x2694092885f20ea 0x7260e48890824b 0x2236468893b1149 0x63475f87691c65)) (q (w 0x724446876986be 0x1b7c67981250216 0x197c65b86e10e02 0x269439d81210b0e) (w 0x22d41af838e824b 0x1b7c39d8cf3024a 0x197c65b86e10e02 0x4964d285870242))) (q (q (w 0x23444638c1310c5 0xd746858891116a 0x33bc39d8cf3024a 0x48432f8cb70dc2) (w 0x174a092c9a50b0e 0x9b42c88eb51b66 0xdf40b8837b0e6e 0x1bd439d8cf3067a)) (q (w 0x161c32f8cb70e02 0x48609289a50242 0x220a092c3cf1439 0x34c00741c9800e) (w 0x1b84380838e911b 0x365c51b835f0dbe 0x1c4a888630cbe 0x285a1c7c73b0b0e)))) (q (q (q (w 0xd5c451cde718b6 0x1cec513493b8e76 0x1cac38188a292a3 0x1cec2c389511276) (w 0x7240a4838f10ea 0x365c32f87689147 0x28dc38086e10dbe 0x313482047698b0e)) (q (w 0x231c45283cf00d6 0xe3c43a88a30ed2 0x72439d85870292 0x228a1c7c1211f72) (w 0x7241c788d10ed2 0x4841c788d1060a 0x1da6136837a871f 0x7241c781492241))) (q (q (w 0x24ee0908c451147 0x326c592875d1fa1 0x3d3c5538f490742 0x22141d0c4350bb6) (w 0x1ac71381251856 0x221c43e8951879e 0xe3e1c788751276 0x437434782590d85)) (q (w 0x38d46709099168e 0x2a1c1e08e330966 0x365c51b86e10e02 0x484451838f0cbe) (w 0x4860e4873b0b0e 0xbd21c7c18d1121 0x435217ac5350b0e 0x14d426282f51ada))))) (q (q (q (q (w 0x161c39d812105eb 0x417c44d41218392 0x2ee43a948a3913e 0xe3c2e985d9090e) (w 0x2f0433c85911c56 0x224444f873f1146 0x484320889d1126 0x21b23a9c1c90b0e)) (q (w 0x228e6b0887120be 0x24ee469905f119d 0x417c2c88b590ba5 0x121c44484a11782) (w 0xf3c49d88a31856 0x484443887d0b0e 0x366a451c7530392 0x100c487839509a6))) (q (q (w 0x175c2e884870b22 0xf3c2c381910a6e 0x10a45db90269277 0x38ac30b85d903a2) (w 0x30ac1ca843508de 0x399c1e781251c4e 0x17dc679499d8cf2 0x174c24386a50c8a)) (q (w 0x19e40c689af0b22 0x34222fbc5871112 0x161c29b8bc10b22 0x26944ce8862934b) (w 0x221c2fb88d3118e 0x72409086411146 0x273c81345f78ea6 0x61c2e79119090e)))) (q (q (q (w 0x17644ce88630a6e 0x164482f8e2b119e 0x231c33c83cf1782 0x17dc39f88d111a6) (w 0x161c09086410ea6 0x249c44445f78392 0x161c6b487538dea 0x228e09081c90bee)) (q (w 0x22741828ec71181 0x1b84685886f11be 0x228c0e485871ad2 0x62c2e945f78bee) (w 0x12844248bc10b22 0x26944318c2b090e 0x234446988c7079e 0x161c09085f71122))) (q (q (w 0x1b2439a45f78392 0x231c44ec6791c56 0x17dc39f88d111a6 0x226a2fbc1c90242) (w 0x2f7a451c89f136e 0x39ec2ce8b2d208e 0x38b485e8c0f0732 0x22cc48281a11c22)) (q (w 0x121c29b85ce933b 0x35dc4368591030e 0x267433c905f1782 0x228c4a885870e12) (w 0x72409085f7079e 0x19ec7cd80b092a3 0x237414289f30342 0x254444988e1114e)))))) (q (q (q (q (q (w 0x30aa058c5f70242 0x389c03581250742 0x3b2c461830910e2 0xe861e788a3120a) (w 0xc241198f1310d9 0x399c45f843916be 0x417c2378ac91aee 0xe841428efb0cf2)) (q (w 0x48438483cf1146 0x3d2a058c0b10bee 0x26dc3098e67171a 0x19e4154864b0c92) (w 0x238446e83a18bb6 0x2c609080b11126 0x227a451c9451c55 0x6479e489f913a))) (q (q (w 0x29cc105849503a2 0x389c03581251856 0x3d46904125879e 0x1e4411b880492a3) (w 0x35dc21c842916be 0x2b240928d731cce 0x2224142846f0cf2 0x1c0368709113e)) (q (w 0x2f410541258bc6 0x8dc11984a50706 0x3d643e08b5f0fea 0x399c5648d770872) (w 0x224c4708679050a 0x1c2405885e3024a 0x221c2fb8121000e 0x9601281be8163)))) (q (q (q (w 0x1f043fa8aff0949 0x2f635386a90c92 0x8cc3fa8f670415 0x10e47ac8b5f0f82) (w 0x19e47338ac90d52 0x17de39f8d60824b 0x21d23fac8d310e2 0x48444488850742)) (q (w 0x201628889ae8743 0x227e2108045082d 0x121c2e68591135d 0x1c9c32286790d4a) (w 0x161c67786e10a6a 0x1cfc43d499d9112 0x3cba4cec99d134b 0x1914302872d047e))) (q (q (w 0xa141da82d11592 0x448c844872c847f 0x10641f184310cd6 0x357c00780791b72) (w 0x14d41da892f1d76 0x33bc27286e50dc2 0x334c54b4a098b0e 0xa1411f8a0910be)) (q (w 0x1b841da8d5d1112 0x26742c38cef0dca 0x28260988302847f 0x8fc44482850249) (w 0x7241d085e3133a 0x484003870910ea 0x2c644380b107f2 0x161c0038f85059d))))) (q (q (q (q (w 0x218c00390430622 0x6346ff41218292 0x72409080b0824b 0x7242fb887a8243) (w 0x14d4640423f8242 0x21c4431867905ba 0x724090823f10da 0xb3c18586f28243)) (q (w 0x3af41688587000e 0xb3e1888876847f 0x72409080b1047e 0x8fe43d80072086) (w 0xc2c45b905f1185 0x417c45943a19d7a 0xe861d08311114e 0xc2c45f810b14e9))) (q (q (w 0x241446e8679079e 0x63486143a18742 0x17de2c3873f0a6a 0x48405883a10392) (w 0x19240bf4121847e 0x21ea0bfc6a51caa 0x143436a41218242 0x176c716909b0e62)) (q (w 0xc065c28300847f 0x2a9c18082eb047d 0xe862888e6a847f 0x24d44448805136d) (w 0xe844d746f38292 0x201633c83a1936e 0xc544598afd0741 0x72405881490de6)))) (q (q (q (w 0x1b2428886108743 0x39ac39a87390de7 0xe840a489050cf2 0xbd443243a18392) (w 0x21b42c3873b047e 0x8fc4028870847f 0x8fe0e483a110da 0x216a17ac73b2009)) (q (w 0x5fa1d0c1c90292 0x399c1eb85911a2e 0x26bc33d8187150a 0xc3c4618679136e) (w 0x20162c3853703f6 0x2016402830f117d 0xa241bf8ddd1591 0x173c0b8818b107e))) (q (q (w 0x249c4d786f50b22 0x399c1eb817f090e 0x7ec4db867b150a 0xb7429a86790b0e) (w 0x201443688710cf2 0x484058823f0742 0x400c779417f8392 0x4144ec423f8216)) (q (w 0x26e43428eaf183a 0xb7639c8bd313a2 0xdfe25784bb0861 0xb764e88e1505b9) (w 0xb4c36a850d0279 0xcfc3958af70dea 0xe041be8bc7067a 0xbd421842d38bb6)))))))) (q (q (q (q (q (q (w 0x5c47ec85d3097e 0x16442cf859d05a6 0x1cec2c3837705ba 0xc1c45b42d385a2) (w 0xbd60308b9485bb 0x164471090db1089 0x21021d0c8a72136 0x426c2c88e2121b6)) (q (w 0xb4c2c383a105ba 0x5fc09081c9047e 0x9b47fe42d38162 0x5c439c83810cee) (w 0xb4c71c8dff0b22 0x2c40e4873b0b0e 0x1462169c8850242 0x38f2084c10907ae))) (q (q (w 0x2f1c84042dd89ba 0x2a145c683d7017a 0x19ec4db905f1cce 0x7ec00388890cf2) (w 0x4840588885047e 0x28da05ec17f05a6 0xf2a090c58704e2 0xc5c435417f8c76)) (q (w 0x9c60588007119a 0x231a169d0430241 0x1cfc49d4317862e 0xc5a1d0c8d311c2) (w 0x19e439a86c91c56 0x2f4169817f0742 0x219218bc0070162 0x1b246c98e2b0a6a)))) (q (q (q (w 0x21c433c873f0e6a 0x9c4169831710c6 0x9c605e80b1000e 0x1d62090c73b0241) (w 0xa4473884030736 0x426c2c885cf090e 0x2a3415a8c95079e 0x26ba169c34516e6)) (q (w 0x238433c89270de6 0x61c16b910105a6 0x161c4ca8935056a 0x484138817f0a6e) (w 0x9c605880bd0392 0xa043e086511591 0x7660ec8e870f3a 0x1b94272911901f5))) (q (q (w 0x14d431d8cef1aba 0x228c43242d38b0e 0x9c4438867905a6 0x2f405881c90242) (w 0xc54456427185a2 0x1c058827110d6 0x227418a88b285a7 0xc5c18a88a6862f)) (q (w 0xb4c090827102fe 0x1a220bfc0b1017a 0x21c218bccef0dca 0x6d418b8865113a) (w 0x161c090817f10be 0x2f4058827105a6 0x227480588d282ff 0x9c60e481211d7a))))) (q (q (q (q (w 0xb4e53c81b7062d 0x14d431d8fe70e19 0xc2c39f8587116e 0x2d1c0f38a088743) (w 0x13940d981b7001e 0x33bc18b86db0dd2 0x3af41d088c7116a 0x79e0e4858704e2)) (q (w 0x22d2138c3112141 0x3bcc13888a5060e 0xc5a138c1e7079e 0xe8645288c7036a) (w 0xe8418882d3114d 0x161c09c81e704e2 0x2c405e817f0392 0x9c615b910083cf))) (q (q (w 0x9c40ec89450c25 0x42fc82b42d38cf2 0xb4c1d0c21904ee 0x3e5433c8e6707aa) (w 0x3af4444867920fe 0x4842f181fb0e12 0x79c05880bd0392 0x131c2bd42d382fe)) (q (w 0x21f21ebc8a7108a 0x5cc1eb81b5062e 0x4fc09e83c900a6 0x2f4c0ec431794ea) (w 0xf5428883a11f52 0xc5c7ca86791cce 0x222433c889d20fe 0x7ec38482d3047e)))) (q (q (q (w 0x72409085870bc6 0x5fc0f380b1017a 0xbba05ec8870163 0xd9c52641218566) (w 0xe5461e82e682ff 0x252c28486450dd2 0x1420ecc0f70e5a 0x1460e480bd000e)) (q (w 0x1b9436d86351bdd 0x24f4557814a83cf 0x21240c384811606 0x262c3fa86431546) (w 0x1b6c09c80bd118e 0x3dc65c83950dca 0x1b846b488910a6e 0x72402885871a16))) (q (q (w 0xebc4b88820847f 0x233c0ec89dd047e 0x14dc07b8cb9017a 0x35a427186e50db6) (w 0x1442c38d0b0dc2 0x5240e4423f8392 0xcf453785ce85a7 0x10c41738d9d08f2)) (q (w 0x241de802d18e2 0x1ba436d80f70a6e 0x190c68584e30dca 0x16448778512862f) (w 0xcf41be81710b9e 0x322c1e2872d088a 0x32e418480bd062e 0x134c370853701ee)))))) (q (q (q (q (q (w 0x72402885871a16 0xc5e1698643047e 0xa140ec833d06f5 0xc5c461888f117e) (w 0x342c370830905a6 0x72429b80510b0e 0x2c7417341d9847e 0x25c44ee423f8e5a)) (q (w 0x52411fc23f1042 0x1b9427181d9075e 0x32e436d86e10dd2 0x2f429b80f71a16) (w 0x5260e480510b0e 0x524458892b0179 0x21ea0ecc0510392 0x1cec71a81d90382))) (q (q (w 0x70602881c90b0e 0x224446784851fa9 0x42640e08967060a 0x22c42c3873b1c6a) (w 0x70602881c90292 0x5240ecc2e9063d 0x216a169c1c106ee 0x27042e943178292)) (q (w 0xfcc25984790d8a 0x39dc19e8c8b0012 0x27848568097196e 0x1cec2c3850b216a) (w 0xef60f7868d0dde 0x41a41b9816304d5 0x57c135416383de 0x58c2e9415f8606)))) (q (q (q (w 0x1ad435b833d14de 0x1a3439d8cb70e56 0x21d450e887c82c7 0x18a428383c9072a) (w 0xef40b186df0dc2 0x426434681ef062e 0xb0c05e86ef1c6a 0x1cec0e082d310f2)) (q (w 0x58e02881c90b0e 0x7064488ec7118d 0x52442d8a2f1c61 0xef6670906885a7) (w 0x19943148457001d 0x1cac3978fbf0e02 0x426434681ef05c2 0x3e416988790dde))) (q (q (w 0x2f439d816301e2 0x58e0e480510b0e 0x1b843398e1f0a0d 0x2f3c6b4872f0486) (w 0xb4e2c3873f06ba 0x58c0e4805110f6 0x7c41b78ee487af 0x16ac0b34445942a)) (q (w 0x434218804b008e 0x11145c58ea30ce2 0x3efc397800f209a 0x1c0436b873f06ba) (w 0x35a46a6892b1ad2 0x7242c380bd000e 0x14407c80f10c86 0x1c0e08862800f))))) (q (q (q (w 0x2efc0b1814907ae 0x2984105400780a2 0x3b1c43e404b80d6 0x58412a81de821b) (w 0x29cc3ac875d0f46 0x2224142846f1866 0x1ac09f8105110a 0x21d4086887d1f76)) (q (w 0x18240b1800710b6 0x218a003c149017a 0x42947d0410d9902 0x24cc4b3909903de) (w 0x2f439d86311c6a 0x5240038535021a 0x5860e4858700a2 0x36e20b1c2d3063d))) (q (w 0x1cfc6b485d70e02 0x2e5a0e0c5350b0e 0x33c06484190476 0x21241f484c7014e) (w 0x21d403281c1001e 0x38c4492805302e2 0xba40b180f101f2 0x58e0e48535017a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,9335079439123485098071),(13,9335025395928359600324),(18,810742502202318989),(37,8854765953890262482969),(40,139102516576343),(54,712789),(58,8523301086194295775367),(64,7969916788280344584325),(69,97926681115946059326627910),(74,900812294652559497),(75,1071984270166769830),(77,10805051408),(81,1139537711398584407),(84,1085487370991141009),(85,8412530502476195242009),(88,1139537163856961623),(90,999912927468396679),(92,549707644132965457773498335366),(94,139103657697367),(96,10773348932546904498180),(98,77380144655278989490208928),(99,391843407506776071),(116,100067639189659),(117,5071174397523272421231499501068471),(132,463922444504342535),(134,76472860098346495230083096),(136,12953329760),(141,633901773084934052332917293249),(144,12012937238),(146,77380144799410671918325953),(162,88859811120687052333850660),(164,9335079439121337491543),(166,68725181653069),(168,9224227824150620029075),(175,4990062079387739507065241734529185),(176,76473450448206647607877696),(177,2821370976573686459151479269522990432927539225),(191,9224241334949502181530),(199,8302034753246343667857),(216,12282175552),(228,139103255044183),(236,105564391800887),(238,55530236583941),(241,633901773195632533371029479574),(243,1040447525889581191),(248,9076838540037728886919),(263,100067437764742),(264,8449599694788474642580),(271,220455974060076),(282,88255274419400942389862404),(284,8892402627796626940069),(287,12706386592064487080570289541136871028407504774655838061478036),(290,508963386433019926),(297,563000534983155748),(301,4868293345967529398097962876371080),(303,9445872513900143747260),(306,67102983767830900373586054),(308,74357461319992925010387087),(312,4362559541),(317,1040457421158686884),(319,292766964148019217),(328,1819489987679658030),(329,106115355779241),(332,633901772789642017670159401105),(335,348489191385925354324619846342153684394153),(336,369324308247527443),(338,76473450484245892672528553),(340,508966138433806377),(351,100615448477828),(352,79169199546393),(356,23112570688101369780689708677646502398000314450070),(359,12953395252),(366,51682885181459),(370,8449568166842304110745),(376,55529364168745),(378,454903699236659205),(384,463918595274366998),(395,9335079439121336950808),(407,633897844408075202315341512864),(409,119859586490514),(411,138004615659709),(412,1108009767241474203),(413,1040432131183337607),(424,4575067281746565644332),(425,30226281806193013062418436),(426,106115557138606),(429,8302025743298780012704),(437,33854018585804027250196524),(442,77380587593326033643208864),(447,132505782591689),(454,633898146602645627224366383278),(455,1013402285940146216),(456,33853944789827131569438764),(464,307043285955912527111264935983),(466,8188207151),(473,8191327264457543311495),(478,1040432131183337604),(483,574473094970082798742581878982),(485,76473118411316922678583449),(502,999917878962151559),(509,74357830281905344559308966),(510,418877101442646084),(511,981899631423725713),(531,11342651444),(532,224306412503116),(544,1139537711398125655),(549,4868332964281059952614886513688712),(554,66800826099900788803485832),(563,4058707082415199346758),(565,633901773121827541580049457358),(566,12952453172),(569,139100905013300),(571,626466576952128180762808254664),(589,563003284902903825),(606,626467786099367271071049130071),(608,123709689569425),(614,999887088206897294),(618,436896998315532313),(623,14351972260597132320786),(655,999917878962077846),(658,1013428127551529110),(670,436899746289295377),(686,12953264180),(701,69218862422772157221511304),(750,213861857525859),(763,1139534415078695105),(765,557139516457718221803860828308),(785,55531042119757),(787,68726255394893),(830,508963388110798895),(901,633901772974240077091308118176),(902,626465669925668026670416052278),(929,1085494518219399313),(933,213856219611140),(934,4169401057655868891161),(935,216055242866692),(936,1787951593732325385),(937,16846291047),(938,213858904293420),(939,3285263),(940,222652312633348),(941,3318039),(942,224851335888900),(943,7748447747163028619411),(945,3252489),(946,3318025),(947,42041926845789523232138389466771669127),(948,11878801468),(949,3219725),(950,10805780496),(951,68725651497020),(952,9076653871010919268502),(953,1044961022799651021),(954,3186967),(956,3252503),(958,1153060608666992819),(959,3350807),(960,68723839295520),(961,1819489987478298665),(962,3318043),(963,3350811),(967,3318049),(968,3350817),(970,3252517),(972,3350821),(973,3186983),(975,3252519),(976,3285287),(978,3350823),(979,216057927548972),(980,14646976032994075500562),(981,217707194990636),(982,508958989997170729),(983,222105241501740),(984,224854020571180),(988,3285297),(990,3350833),(991,213861052039244),(992,216060075294796),(993,220458121805900),(997,3350845),(998,508962287793840169),(1000,42540427871886547525338012640223690902),(1001,3252549),(1002,495452588557656105),(1003,3318085),(1005,3187015),(1007,3252551),(1008,3285319),(1009,3318087),(1011,222657145061452),(1012,14942268070955837972498),(1013,217709342736460),(1014,14647120165776485146642),(1015,14757800630218742456338),(1016,15052948535398095282194),(1019,3318097),(1020,218259904036963),(1021,224307217989731),(1022,216060880781411),(1023,8388993063),(1024,55529699713069),(1028,436889300391763993),(1029,3318109),(1034,3318111),(1035,14905424110857367175174),(1037,59380406329385),(1038,8892371098750474723463),(1039,959377234770149510),(1040,9335065928324669931654),(1041,138542827675701),(1043,2213848004917117108228),(1044,37480279499791652702765088),(1047,9445872431976593924137),(1048,3006759),(1049,2213848004917117394950),(1052,8892362091552025682056),(1053,8560329705973257527462),(1054,76473450452711899523522708),(1094,8993669139),(1102,62129319895113),(1103,8560262142083443753095),(1108,539807146797449369332682391687),(1159,463922444504809545),(1160,463924093772251215),(1161,1024094),(1162,77379997225459182223335584),(1163,563009333223923780),(1164,770131),(1165,4026982453),(1166,117112150016204),(1167,105559626096665),(1168,5192923329041046992433678455840937),(1169,34155917931757614380941337),(1170,47832447057945),(1171,8188207207),(1172,77380587588826833874542796),(1173,1044962112981884953),(1174,9445872497398072647721),(1175,1139531116745236676),(1176,9335115475618427609141),(1178,3691421718),(1179,77380144848943670346776751),(1180,8389361724),(1183,7969952822025367494789),(1184,119859049816219),(1185,1134995625105686592),(1187,12953575596),(1188,60480052568134),(1190,192970331111500),(1191,594280436058770428981498159121),(1192,4706086068968265545804269367795861),(1193,454910297179234340),(1194,8597047484457519939624),(1195,8707894651363880632489),(1196,84116934934568),(1197,35187996295192),(1198,74357498236005668642955430),(1199,8523368657784919367830),(1200,8389509214),(1201,3691421732),(1202,9076811512942943682583),(1204,9445872513898734166197),(1205,8302007727800893153481),(1206,1024110),(1207,999917878962102407),(1209,25993934493259411985842180),(1210,12953264168),(1211,10268180520),(1212,30240126607365),(1213,30239925592079),(1214,8117540287063462060180),(1215,463918595274367001),(1216,9445872508951536042172),(1217,79171347030041),(1218,3320765255823988736044),(1219,12214247460),(1220,990910129817165977),(1222,5839167556),(1223,8560329635047307403289),(1224,62127776047141),(1225,454916893846347846),(1227,10268098600),(1228,8560262140434176327816),(1229,9445872508950931939516),(1231,56631627382820),(1232,125351573757993),(1233,1013428677844189334),(1234,141304224555072),(1235,77380587593335931865440464),(1236,1139534415481462938),(1237,77380587521269540660576461),(1238,5704810547),(1239,7584145502),(1240,131407076188334),(1241,8043753310768959438996),(1242,62129319985222),(1243,62129320009798),(1245,1040445326731427912),(1246,9076816019291618558130),(1247,7969898747490334834833),(1249,508942496047562769),(1250,8560320698775009566884),(1251,9076816018191502762162),(1252,5570527285),(1253,201766424133708),(1254,33854018585810625662386222),(1255,108307264643142),(1256,770099),(1257,6308683814),(1258,900803498021822473),(1259,2292135137996457148764911801876486),(1261,76171182117838041390874820),(1262,139100905971886),(1263,32989040255012),(1264,8892375605650314944687),(1265,68726255132717),(1266,53332153090118),(1267,9335097462319832735945),(1268,9335097462319832735908),(1269,3691421734),(1270,59380406575172),(1271,486444291267928132),(1272,8188076119),(1273,454892702644117542),(1274,490934695480574020),(1275,8389492828),(1276,6644473924),(1277,9335160511064878760114),(1278,454910296507981865),(1279,8412616123095850721344),(1280,8855464076159572877366),(1281,508960090381426720),(1282,436896997308817433),(1283,563017031214440493),(1284,9076653868811560468615),(1285,508942494772543496),(1286,508960090515308561),(1287,8255144021),(1288,218254266122244),(1289,50583239565348),(1290,9445602263833211363488),(1292,42540427886744549076084480422830317740),(1293,9076816018191838306482),(1294,328801260268757017),(1295,8412616116498780954676),(1296,68725651284021),(1297,201764276387884),(1298,10133700633),(1300,7969961829224622252167),(1301,563017029805252677),(1304,1040433780048076967),(1305,508960089106333704),(1306,4169401049959085973529),(1307,9335178533710396661980),(1308,8254881845),(1309,56628540219439),(1310,68726725247061),(1311,67627213692996),(1312,10804731912),(1313,563003285440069692),(1314,454910296977907782),(1315,46733808017444),(1316,756683907134595081),(1317,247715573369208839),(1319,30240126844950),(1320,8560320698775009263749),(1321,47833453846550),(1322,968391031027835033),(1323,563017031214735452),(1324,3726571094801937383449),(1325,9076770979996205498463),(1326,851278742642139177),(1327,9224480046622218576019),(1328,131945757810729),(1329,4787215711312250152694669966196900),(1330,999917329071923353),(1331,563017031214342189),(1332,113260906021007),(1333,68010194893611054185111712),(1334,972895731307806868),(1335,10805059644),(1336,117108257235078),(1337,328789163828887577),(1339,508946894765105169),(1341,67077793439838),(1342,74357239914028594649227462),(1343,1040455223679312073),(1344,972895730301067411),(1345,900799093062967305),(1348,131957435981998),(1349,4095641104608263618604),(1350,56630687752199),(1351,8781695141208258961583),(1352,67627549253702),(1353,77379554481080115515695264),(1354,77380587521266241387438240),(1356,9445746394417134698656),(1357,77380144799408473029337248),(1358,563017031214735420),(1359,9076870067985173766183),(1360,508946894630821896),(1361,508946894631018513),(1362,8781505959783715618961),(1364,1040433780786299047),(1365,109408319979558),(1366,9076811516241478590614),(1367,9076843046387410083975),(1368,3468393252709913182252),(1369,7969952822025031950489),(1370,74357461157846294518218887),(1371,68727060881502),(1372,32946549349750620708782124),(1373,77380587521266241387331744),(1374,8302021240249378193558),(1375,8892371100950437871782),(1376,4575229430576752214092),(1377,508966136420106257),(1378,7674750854956036792455),(1379,70126220906302428157116551),(1380,62129655570480),(1381,1080943079768596521),(1382,9076816013242291151026),(1383,56631627399206),(1384,1139540462862303355),(1385,9335043396576530505822),(1386,8781650092015966797969),(1387,30225949719762040749342724),(1388,8855391997672062066729),(1389,72846304040972138493051015),(1390,8855337958878606925848),(1391,9335065929974743187604),(1392,8892375604550803497161),(1393,9445746396616224137249),(1394,139101174472878),(1395,9076870068535266418886),(1396,9076838540037124833374),(1397,8855301925678172479529),(1398,30226466255621554296102916),(1399,1130533264211607716),(1400,77380587570812985120686244),(1401,9298185943824139460677),(1402,50583642480708),(1403,250093509938992619872183500836),(1404,77380587498748243787415740),(1407,62126769250321),(1408,77380144799411771899838671),(1410,557139516568398679647503966230),(1411,508929300297359377),(1413,12953264182),(1414,77380587593334830742864048),(1415,138004213055654),(1416,4169401060404647960601),(1417,508963389318750249),(1418,3136320334185749331972),(1419,508960089106317320),(1420,247720521641435143),(1421,508960089911697440),(1423,9076766467046702309459),(1424,46733808074805),(1425,68725651243061),(1427,131399223705648),(1428,62126769381408),(1429,1787959290313760772),(1431,508963389520142377),(1432,609139043400997661833436709030),(1433,8187682863),(1434,794715),(1435,1837530776884428881),(1436,35737685041184),(1438,155037179535383),(1439,15053052131384536842321),(1440,508967237811044429),(1441,9261373529272213880982),(1442,2361457992901419450412),(1443,12819292332),(1444,563003834994483255),(1445,3173083187703512612868),(1446,8191327264457543008388),(1447,4169419077551936315397),(1448,141304224686144),(1449,972895730905170070),(1450,68725651243067),(1451,508942496047636512),(1453,3173083196499941277700),(1455,37480722248671019093557292),(1456,59929558425677),(1458,56631425687559),(1459,609136323133400058282623778948),(1460,77380587498732848476881044),(1462,14905216937577322717223),(1463,463926291654434857),(1464,418877101442629640),(1465,5838921747),(1466,3691192339),(1467,10805764121),(1468,53332421550148),(1469,53332421550112),(1470,51132995616845),(1471,4501460462632102674469),(1472,1080994217999442092),(1473,53329065615377),(1475,9335178530958864982098),(1476,3136297815087563980804),(1477,9445872497403442348204),(1478,901179),(1479,118207634522244),(1480,14429642884),(1481,74357129233564152391417988),(1484,56629546901545),(1485,4575211414528975290444),(1486,4575220423377497473100),(1487,463901000940683272),(1488,9445818439365111021713),(1489,65289669037080275546341511),(1491,4169419068205819101221),(1492,53330676416537),(1493,8254840870),(1494,30224768984008543076139012),(1495,118210855485512),(1496,328785314934104086),(1497,3726625152843020312601),(1498,15089684372816524361732),(1501,1040453574143418569),(1502,990910129817329812),(1505,6308634671),(1506,40134926139417),(1508,999917878961037335),(1509,62129655570512),(1510,9445602263833278513312),(1512,9445818463005818880122),(1513,770107),(1514,58035376132517817715196052),(1515,454917444675936324),(1516,33853465129440271045066768),(1518,118209782145156),(1520,6494042131851214160008),(1522,3691388975),(1524,167679415926828),(1525,33852284393686771224117264),(1526,4501496501875354517541),(1527,9298059801247560761369),(1528,68725651152941),(1529,8523395679932775022793),(1530,68725584339004),(1531,981902929958609095),(1532,3959873574),(1533,22542136057873),(1534,9076798001594171465878),(1535,35737282355232),(1536,108312969494662),(1537,1071983720276877513),(1538,22542136057861),(1539,68726255427661),(1540,68725651284027),(1541,463926292661289037),(1542,55529028624425),(1543,59380540940324),(1544,3726656680789526233092),(1546,463924644199129120),(1547,70126220906306276918108296),(1548,138553499295951),(1549,59380540940356),(1550,56631627014151),(1551,475422778704764485921533329460),(1552,55531578957860),(1553,990910129817288852),(1554,9076766462650871070886),(1555,968378385771675814),(1556,12684107808),(1557,360328107062009881),(1558,67076719501344),(1559,302086689357514680561196957728),(1560,436889300592959505),(1561,454889953395154949),(1562,1040449725718405270),(1563,972895727079120967),(1564,117110136283270),(1565,9445872508951535780027),(1567,9076798002144061317270),(1568,53332488609824),(1569,1837521980522930254),(1571,9445872513900143411373),(1572,8188076111),(1573,77380587633869974691815598),(1576,222657614962764),(1577,217709812637772),(1578,1957982),(1579,122610177990860),(1580,14967038156),(1581,132504104681649),(1582,436900845800652817),(1583,9076798001593969721415),(1584,9076798001593969074199),(1585,70126220933327874010955926),(1586,9297978721614351212598),(1587,968391030020956309),(1588,486444291670548557),(1589,968391031363379333),(1590,562985690770808864),(1591,8523395679932774949014),(1593,72846340893919642727358599),(1594,8560262142083443769477),(1595,7969952822025031950483),(1596,463901001410486308),(1597,8191327264457340936230),(1598,8523395679932774531204),(1599,53332152991795),(1600,9335065929973937741848),(1601,436892599463739424),(1602,463924644064911433),(1603,549493036985049138),(1604,132503634845865),(1606,12027664488512367419431),(1607,13466573575556983988228),(1608,277331515718200808123054522372),(1610,56628540227631),(1611,463901001544548359),(1612,2089231806845254059076751080964100),(1613,56631426162767),(1614,114912320364612),(1615,7674638256168252850309),(1616,55531511914501),(1617,563017030878896181),(1618,1013431426489106636),(1619,33853944789819433645621292),(1620,436900845800595473),(1622,77379554490087314904653984),(1623,9445746394416597770400),(1624,1035950524204638342),(1625,905307647540011140),(1626,1826938),(1628,9335065929974743072916),(1629,9445872513900143747292),(1630,55531511914569),(1631,454910296508121096),(1632,1108009217821393049),(1633,8892375604549394137252),(1634,130298906689604),(1635,74357129233564152391721113),(1636,8449599694789079015577),(1637,508960090515644448),(1638,508960090381033489),(1639,972895730502000735),(1640,76473782494107423842164917),(1643,8892375604550803300525),(1644,68725986992188),(1645,508960090515800137),(1646,1085497268072390820),(1647,100615448576132),(1648,12282159236),(1649,9076770979996407218326),(1650,62128715882575),(1651,37480832969667857997201445),(1652,1842020078028251140),(1653,1031445275377049801),(1654,1044962113653235767),(1655,8449622216635707965641),(1656,508946894630887441),(1657,9445872506202488479932),(1658,5132046386948807711423298992128176),(1659,59380406591556),(1660,77380144799411771564171424),(1661,6376087637),(1662,123153691680853),(1663,9224480049372071608498),(1664,68726054076466),(1665,990910679573217413),(1666,53330676228118),(1667,549493036112338997),(1669,8302025742199402438809),(1670,77380144799411771899830473),(1671,76473450434700800018350225),(1672,9076883578784056991945),(1673,8301967182757513920662),(1674,441397847553171511),(1676,8781695141208057897161),(1677,1085491219885859020),(1678,75321446023236),(1679,8523368657784919343254),(1680,70126147096801536703266948),(1681,633901773121805020831254225044),(1682,8449581680390569533588),(1683,77379554490087314904318097),(1684,9076770979996205965462),(1685,436899747228819481),(1686,972894631594926228),(1687,53330676359185),(1688,8302007727800557535380),(1689,9076798002144061571207),(1690,68723839262773),(1691,131957436178606),(1692,9076838537839242788999),(1693,9335137996365948010660),(1694,9335137999112780685444),(1695,328780366661992465),(1696,77380144857964063808102545),(1697,15089828488003660734473),(1698,8389402711),(1699,1139528917520589001),(1700,508960090515251217),(1703,70126220906298579530875015),(1705,1130525566757953671),(1706,9445872508951536099516),(1707,123709488177287),(1708,8389533799),(1711,8449599694788474871961),(1713,138554573168781),(1714,8449581680389965119635),(1715,123710025187532),(1716,9335178524913699397813),(1717,508963389050380329),(1719,8781695141207319584934),(1720,77379554490087314971697305),(1722,1135039063399170237),(1723,508967236401635369),(1724,1040449724912705683),(1725,8892362086054467592393),(1726,1062977070777794597),(1727,12684009522),(1728,534855084371945943980223701127),(1729,7969961801733610045576),(1730,33852284393686771089858576),(1731,9076798003793396162710),(1732,1108005919353659542),(1734,72846340934460285912645768),(1735,1031441426146336915),(1736,130299711848496),(1738,9445746397716004733009),(1739,9335137994716412084412),(1740,7932955736241568268438),(1743,1139548160517439581),(1744,30829748465705265861550086),(1745,71335072983970160288530573),(1746,9445746397716005126337),(1747,423386197419933718),(1748,131957436039345),(1749,1837528577726980174),(1750,71335183677961894102401192),(1751,88859848212345678522023942),(1752,138004280434854),(1755,959366236768223379),(1756,123709689569481),(1759,67103426629303556386209934),(1760,995412079304810628),(1761,8302034750497363517593),(1762,8449626711987856973988),(1763,1764713253186938012756388855562244),(1764,9335137994716411928752),(1765,563017030409134125),(1767,436900846270357521),(1769,60479448473622),(1770,9335065929424987136153),(1771,9335097462319832539309),(1772,1031442526463664276),(1775,490936345016475718),(1776,70126147164364328548991125),(1777,68726859505751),(1778,88859848225856477404135430),(1780,9076798001593970114583),(1781,119860794851527),(1782,8449599694789079015572),(1784,8560320698774741164228),(1785,18777313057047181392524342728432074756),(1786,8892235963271715487889),(1787,64987179156600257604927636),(1788,9445746396616225054880),(1791,77380144799410671918325920),(1793,114905475432480),(1794,122609573044256),(1795,77380144848956866029813934),(1796,954875284611965093),(1797,9335137996365679403184),(1798,8523364151435908554902),(1799,1139534415213011092),(1800,463926291520200745),(1801,27203967239142594794635270),(1802,55528894382085),(1803,463893304023654407),(1804,77380144848956864553394321),(1805,77380587593332631719485585),(1806,77380144848951916751347888),(1807,1153060606586691772),(1808,9335137992517187502225),(1809,995412079304810661),(1810,47833453633555),(1812,33539064520742),(1816,47832447000584),(1817,1031444175731146949),(1818,9445872508950931742893),(1819,139103322218702),(1821,6644531285),(1823,116560313360519),(1824,4612194984565687418948),(1825,508962289807368260),(1826,508962288800735305),(1827,490925348289396781),(1828,88255274419397643854831620),(1829,88255274414892394825711620),(1830,423386197419933721),(1831,563003286044188752),(1832,309519165997522238921828179974),(1833,53332421533776),(1834,62127776063527),(1835,1139534415213011140),(1836,307043285955912527111399260236),(1837,14757823148216879308818),(1838,563017029805154349),(1839,10256777044790389964818),(1840,999917878961578119),(1841,1040455223477985427),(1844,8302034716959037333646),(1845,7382425622),(1846,252556090025577527100190015492),(1847,14499523692989178331142),(1848,3505273228957730586668),(1849,4027015221),(1850,77380587633869427217891501),(1851,1022438075987951764),(1854,30829305680793252013326340),(1855,563017031214440508),(1857,68723436593188),(1858,21762140573662811898560516),(1859,17531416839961858464342022),(1860,391835709717291015),(1861,508967237542551600),(1862,7382769751),(1864,495452587550883862),(1866,56628540252207),(1867,999917878961954963),(1868,55528894382121),(1869,51683154124822),(1870,14161494171),(1871,67103352950413652806238343),(1872,3542193746401240399948),(1874,61026586763311),(1875,67077793480783),(1876,55531042127945),(1878,105565801316527),(1879,454899300049502253),(1880,6107619350),(1881,13503521126143398363185),(1883,68727060570165),(1885,990909029500002437),(1886,47832447229977),(1888,9076870067985174806567),(1889,963883583378350217),(1890,9076870068535266394247),(1891,391853303446970393),(1894,499956190131183666),(1895,56628540252201),(1896,463901001410486280),(1897,436899746758729745),(1898,37783101318059662709833774),(1900,216195324652494865),(1901,68723436609589),(1902,1071984270166507591),(1903,8302034738402198470798),(1904,954875284611965077),(1905,74357498236005667501957255),(1907,549493036447842323),(1908,14647264289761727758386),(1909,51682885427219),(1910,108312298430598),(1911,53332152868889),(1912,2662693),(1913,47833453879321),(1914,1139534415213011077),(1915,252558206272996199300352745478),(1917,56630687752233),(1918,55531914371117),(1919,1842007985816510510),(1920,240188478282967622498522669102),(1921,70125630574459423940616337),(1922,31131795439656287464644612),(1923,70126147164364328548991108),(1924,3800484189480675614761),(1925,30225285519868054475153412),(1926,68726725238869),(1927,999917878962077849),(1928,14965727270),(1929,328789163828871193),(1930,1035941177416278183),(1932,8389492796),(1933,119687825511375798970826793),(1934,162179173105668),(1935,309518561313305554164793163820),(1936,30240126918697),(1937,53332488675408),(1939,34156176249234388490338350),(1940,14160724053),(1941,1035941177416278159),(1942,17531453733450004876681220),(1944,563003286044237904),(1945,27204004159657834113449988),(1946,1567320846489067599),(1947,14647174208971610841094),(1948,277317913642401565425711497232),(1949,67077122302031),(1951,454910296508039221),(1952,8302025743299115614368),(1953,68725584339012),(1954,563005484866117705),(1955,25993897608793307228454916),(1958,454917444138770437),(1960,436891499951816712),(1961,3726683708984293662752),(1962,1787959290783539204),(1963,18610672678221916912980718385530798089),(1965,68727060930641),(1966,29017540436006924584230928),(1967,8389091381),(1968,40134926082070),(1969,549493036112338963),(1970,563017030879060045),(1972,62127776325680),(1973,360328106927792153),(1975,143617668984422448746939432964),(1976,490945691066671136),(1977,62126769537065),(1978,68726725271643),(1979,68726724976693),(1981,62126769537069),(1982,68727060570157),(1983,62129789599789),(1984,4575224926977527496780),(1987,4575224926977527496773),(1988,436895898468458528),(1989,4169401049959085973511),(1990,30829748429675369062522886),(1991,4575301489820795904048),(1992,563017031214809165),(1993,1013431976379195575),(1995,7584145478),(1996,508946893221715985),(1997,7584145467),(1998,12684025909),(1999,1819516376227160096),(2001,4575224928076703613006),(2002,8523409194030192042134),(2003,67627347927078),(2005,4575080794195117850668),(2006,292766964819337257),(2007,9445872513898734067886),(2008,508950742452011053),(2009,999908529421893767),(2010,11207630901),(2011,110621214004751793209745468),(2012,12282404928),(2013,47831507476487),(2014,88859811120683203371794438),(2015,1153060608063275196),(2016,62128782958640),(2017,37936372719621),(2019,38552277361872608571644550916405985425),(2020,52232909922372),(2021,132506252427473),(2022,8389255239),(2025,441403896880578610),(2027,68725315878991),(2028,76473450434700800018735264),(2029,3763586205431351590988),(2030,67077793480751),(2031,30240126869509),(2032,22541666271239),(2033,1135006620221620248),(2036,76473450434699699231654041),(2037,727939572700690847966047551493),(2038,1031423831544316038),(2039,9482765964655509372982),(2040,68726725025851),(2041,33551455035462749084246022),(2042,441397847553171506),(2043,1085497268072390852),(2044,9076622340864987152534),(2045,9445872508950931841198),(2047,3800452667032264458284),(2048,499956188252135446),(2054,4575224925327924543566),(2055,684582331356708888),(2056,72846304040972138493558980),(2057,77379554490089514531938505),(2058,279805279438555332391464910852),(2059,810731505945059460),(2060,4169292959168036388889),(2061,1044962120431878238),(2062,9335137994714801275044),(2063,35737685041193),(2064,224306680922183),(2065,490917101146767368),(2066,1157557610485874752),(2067,626467786025566774630070681732),(2068,7584071727),(2069,1139534415615606988),(2071,9335083949869669654692),(2072,7305658333200229924999),(2073,67074571862063),(2074,508966136890007593),(2075,1783487578738401321),(2076,13429788191944442880044),(2077,62129655373872),(2078,68726725247027),(2079,1035923583082487951),(2080,77380587593330983257538613),(2081,1157564208629153856),(2082,123314603001751481291939888),(2085,62129655119919),(2087,495452588557590569),(2088,1085493418036633764),(2089,1008928926910283980),(2091,62129655259183),(2092,40133852315655),(2093,609136625549358410579149946928),(2094,1044962114592628775),(2096,382838957232398341),(2097,1112516666678870180),(2098,37782363340203724858834988),(2099,454917993894920229),(2100,1040432131183337622),(2101,77380144799410672119685280),(2102,77380144848956864352297136),(2103,8560226109437797523465),(2104,88255274473445787856863236),(2107,17593863905285),(2108,72846340961463739788607638),(2109,4575080794195117850661),(2110,307043285439372167850207330377),(2114,1736791),(2117,8560320698774204096645),(2118,77380587593330981982445756),(2120,4295295000),(2121,74357793388417197140197542),(2122,77380587593335930254393517),(2123,247613700556333182251805229060),(2124,9445872508950931742894),(2127,10773348929249242054660),(2129,77380587593330981445533873),(2131,77380587593332631719747760),(2135,8892267488468502978696),(2136,9445818463007429484711),(2137,77380144848956864553672879),(2138,626473529050466816413817823404),(2140,35736879570961),(2141,19647295310230786880356356),(2147,77380587633869427754893521),(2149,1044962118283829335),(2150,270245118056177705),(2151,4706086072897458949499553295024261),(2152,328789163828887559),(2153,74357498236005668105797767),(2155,74357719601440902302277839),(2156,40134322102289),(2157,40136536694801),(2160,508967235126427693),(2161,2069028632356399463574783756935207),(2162,29140413915141),(2163,83569393803297),(2165,65287897906426778783719557),(2166,1783455692431409196),(2169,74357830277398995616235721),(2170,954878033323925636),(2172,75868987556423631027691686),(2177,10133889077),(2178,3557064723),(2180,3726535069854014488582),(2181,8191286718314249896081),(2183,10847144912193109417993),(2185,139103053717710),(2186,1040442027123286151),(2188,70126147164368727669645445),(2189,8301967182756507205777),(2190,1040457422299799716),(2193,9335083949870810767524),(2196,53330676514841),(2197,8560329682331810668631),(2198,8560329707623531487365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690492 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9427183af047d 0x32e436d86e10dd2 0x70629a858715be 0x2be470f83050e19) (w 0x14d42c3873f06ba 0x4340b0816310f6 0x1c29a814900a2 0x27844ee410d8392)) (q (w 0x17ec372831f16d2 0x38d4318853515be 0x30e20b0c73b0b0e 0x5840a1805315b6) (w 0x1cec6ff8171062e 0x5240288587017a 0xddc0e480070a6a 0x7cc5044161821a))) (q (q (w 0x5cc582884082c7 0x8fe085892502e2 0x30e443c80751081 0x50c09e80650202) (w 0x21e488a884080eb 0x21d403a81731872 0x58442d81c1047e 0x5240288587017a)) (q (w 0x4340e480070a6a 0x1d61129098800f 0x18d439d84c51241 0x3b0c16f8216821b) (w 0x322434684b3012e 0x18cc39590991242 0x161c71a80751462 0xfec5c541498e76)))) (q (q (q (w 0x18cc0a486d70dbe 0x161c71a80751462 0x72405e850b0e76 0x29ba0a4c00700a2) (w 0xc5442d4161867a 0x21e20e0c051000e 0x248c43e423f860e 0x70411f86091112)) (q (w 0x7ec02880bd0292 0x79c4104149800e 0x85a0e0c53515be 0x25c2568da905c6) (w 0xfa40f5807b083e 0x3c407c800f021a 0x14d431a85870382 0x2f402880070292))) (q (q (w 0x17f417340078392 0x17f4396410d8e5a 0x10c40f889dd183e 0x138c1dd83c1001e) (w 0x1b6c37086e909ca 0x3dc68583131972 0x161c2ef87090a6e 0x3b1c431414985a2)) (q (w 0x19b450c41c19122 0x1cfc1ae872f0cd6 0x1440a485870382 0x70605e80070392) (w 0x3a7428a859102d5 0x5c41e0850709a6 0x4ac0988141001e 0x9a483483730202))))) (q (q (q (q (w 0x22d403586ef0586 0xd741ac89dd1122 0x161c2ef850b1a46 0x2f40038149201e) (w 0x72402882d10382 0x8fe1e0860483cf 0x79e0e489a503cd 0x9a64488305111d)) (q (w 0x19ac3368b67044d 0x1cbc36b87030e02 0xb4e2ef835d1ad2 0x40483489dd03c5) (w 0x22d403582c3027e 0x9a613482d310c6 0x33443b387190c09 0xc0c189c2e305a7))) (q (q (w 0x1bbc16181f30262 0x1cfc39d88b5001e 0x79c07880f904d2 0x1440a485870bbe) (w 0x70405e80070392 0x10c40f88b8a8293 0x3e4335866d001e 0x1cbc36b870101e2)) (q (w 0x1cfc1ae8d691a46 0x177c0288149118e 0x7242c380bd000e 0x3c0f889dc8293) (w 0x138c1e08e33021a 0x1b6c37086e909ca 0x14dc07b8d0b1972 0x43e2086c5870bbe)))) (q (q (q (w 0x28dc315865f2162 0x4340ec41c18bbe 0x7240a4837700a2 0x21c20ecc0bd000e) (w 0x14408688751ee6 0x1c0e485870382 0x4fa0e0c149017a 0xb0c83481e78202)) (q (w 0x21d40e0806b10f2 0x277419e81d9017a 0x6f411f41c180a2 0x223c16183bc83e3) (w 0x9a619d800e847f 0x21e437782c314be 0x704390871b03e2 0x1c02885df13ba))) (q (q (w 0x3a0e0c1d9017a 0xdc46708a5f156a 0x1bbc16182270e06 0x1c2ef888f047e) (w 0x34c134423f817a 0x934887879d0e9e 0x416a134c8610c12 0x1c0c39686450bf2)) (q (w 0x1640e28269044e 0xb0c105820500c6 0x21c443082850dde 0x161c6cb80bd0bbe) (w 0x6e40de823f032e 0x12c134c051000e 0x65c0dc81bd047e 0x7640e08d9717aa)))))) (q (q (q (q (q (w 0xddc028810d0b0e 0x2f400381c90292 0x70617080508097 0x4c40f182d30605) (w 0x3c37782c303e6 0x3c42ef886104d2 0x7640e08d9701f2 0x2f4028810d0096)) (q (w 0x72400385870292 0x7cc18982c8821b 0x40461c887903c6 0x1ac5e2813f02e2) (w 0x7046cb810d10ea 0x177c285804b03b2 0x1c0e480510b0e 0x434a025c87d017a))) (q (q (w 0x138c0078e3303d6 0x2b7c65c86db09ca 0x3dc317912d0bbe 0x24ac42d410d8a6e) (w 0x43418388790c5e 0x1c02580510392 0xfa420b404b817a 0x24bc078800f1b72)) (q (w 0x7242c385350bf6 0x12f43368051037a 0x44741da862d0bfe 0x2f400385df0096) (w 0x12e5f4828e800f 0x3172028c18b1b29 0x17ac10540bd82f2 0x12741428b17206a)))) (q (q (q (w 0x5260bc8840821b 0x6a43d3833f05a9 0x3abc0ed8e7d0f3a 0x27ac5b982ef021e) (w 0x15bc38a410f856a 0x72606c8b4a8383 0x76627085290a39 0x149a0f1c5910e71)) (q (w 0x1a2c57341e783ce 0x9a663a800e847f 0x150a164c4d30a4d 0x272427a42d389c2) (w 0x12ec34c82388627 0x81218ac2210856 0x71c7b743178026 0xef63228ca28677))) (q (q (w 0xf5e2d2857f0b9d 0x111628489510a01 0x23bc483883911c5 0x10f432c44579202) (w 0x120632386a688df 0x188430f804f03e9 0x12f6003887e890b 0x270c47b451180da)) (q (w 0x361c7f690628a33 0x355c28f840d0826 0x232c28c884e8baf 0x131486385d70a33) (w 0x17340c581710a22 0xd8c0ac8153067a 0x91c2e8818d02aa 0x1c042c0872b0e4e))))) (q (q (q (q (w 0x3c54135822686c7 0x10bc6c3851f0dda 0x133c35d86af1102 0x5640ae815b06c6) (w 0x1444216842f02aa 0x91c2e685d10316 0x1c042c087270e56 0x5644d4888082b3)) (q (w 0x1c46541598a22 0x3184204415b9192 0xad47a3415d8282 0x50c16b803300c2) (w 0x12f4440426b827a 0xd8c294887e86c7 0x14c444045d782b2 0x17ee2eb806d02b2))) (q (q (w 0x50a2fec06d1101 0x17f42eb46518066 0x6341b6832e8ce7 0x174c0c58848865f) (w 0x234c20184870942 0x199c19788c713fe 0x22944ff8b20865f 0xcbc397833d06be)) (q (w 0x21140288402865f 0xe7444240519642 0x21b2028d0db00a2 0x21f4028885f1e7e) (w 0x188c4c240518792 0x221482b8a450916 0x22ba33dc33f1112 0x21f2344ca1f19ee)))) (q (q (q (w 0x191433386890cf6 0xcbc028833d0e5e 0x14bc2c0842d0a8a 0x4d429383c902b2) (w 0x17ec2eb86f109ce 0x32ec73a40518452 0x10b47d7822700a2 0x26a40aa85810e02)) (q (w 0x3b7c19040518ce6 0xdcc18181e104c2 0x1b409a888083c3 0x2542978518865f) (w 0x17842fa802f1976 0x62c375800f013e 0x5b42af815302e2 0xb7c0f6826102de))) (q (q (w 0xc1c181906905c2 0x8840368d690586 0x1cac19e872706e6 0x175c2fd8051065e) (w 0x10b4380858102b2 0x27e16b88aa812b 0x133c1fa86b507f5 0x2cc04f852f0a4e)) (q (w 0x174c0b682f7015a 0x1b9c3748ead031a 0x10bc04a81e10566 0xcf4393837300da) (w 0x17ec028832f0e56 0x1c042c081590bae 0x1bc44404051885a 0x1462eb806d00a2))))))) (q (q (q (q (q (q (w 0x1cba04ac04f0605 0x2ce333809f86be 0x14639f85a300a1 0x22020f6c5a50bad) (w 0x1b40f6405180a2 0x1472028c73f00a2 0x2a04007432f87be 0x46c6a38a2917ee)) (q (w 0x1cfc27085291dea 0x12f443f888100a2 0x2bc41af80248237 0xec433584590e5e) (w 0x404a012c73f0972 0x3a5c5c944b98b4e 0x14a477a846b0b4e 0x14444086f109c2))) (q (q (w 0x12f408d887f0e7e 0x11ae1ce8c1a8237 0x1b0a25ecfa70e69 0x446c218451988f6) (w 0x175e2fe811a8abf 0xcbe2d3852f065d 0xf7c1d98e9704d1 0xece2d3852f095a)) (q (w 0x174a2fac1a11425 0x19144f645fb8b52 0x2c8419e872f09ee 0x2aa43144673873a) (w 0x2754449467b8bbe 0x1ad60a186899492 0x1f444a081e115c9 0x6341b6813502d2)))) (q (q (q (w 0x1bc4028873f0b52 0x21da0f0c3050bae 0x2d6c10446b7860a 0x1bce13682e9027e) (w 0xe4c379855f13a9 0x1b4c26c82d7067a 0xdb4509819f09ea 0x14439f8875026a)) (q (w 0x7842c485650bae 0x1adc08d806d0616 0x5c40c986b483c3 0x786185885b03c2) (w 0x3ca2012c5890049 0x12e4197855f8aca 0x94197c4310a5e 0xc2c028873f060a))) (q (q (w 0x46c0f085d70de2 0x214c4968844804b 0x1624182838f17f6 0x5c40c98025065e) (w 0xc2c028873f06ee 0x46c2eb81e10de2 0x14bc2d38cac804b 0x9454a84310237)) (q (w 0x78429780510e7e 0x7842978c810bae 0x18a2012c30d0bae 0x146376851d0dca) (w 0x1cfc2ea8deb1e1d 0x14c42c485810322 0x7842d3843083c3 0x17420f0c5810b12))))) (q (q (q (q (w 0x14c40c881e10b52 0x169c69341e18e7e 0xe3e55e8430865f 0x10c40acc5a302b1) (w 0x2d0a25cc73f0a5e 0x2ddc29245d78dae 0x19fc39c46b58236 0xd0473846f38b36)) (q (w 0xcc608470d8692 0x1c66650813d0286 0x546381835702a1 0x148238dc34b2199) (w 0x1b5c37086f5196a 0x1c9e2b484288e43 0x13d401980151629 0x1d9e09e814309f2))) (q (q (w 0x50401a80370c29 0x4bc07647d1983a 0x3a82076c4e90596 0x22e2165c59d0b3e) (w 0x232a3fac8bb00da 0x20860ad880580da 0x1972422c4a1129d 0x2d0242fc7b1105a)) (q (w 0x1674487488f8932 0xef430348a389b6 0xb6c16b81970d9a 0x1c47343bd868e) (w 0x8bc10248a580da 0xdea453c19d181e 0x197c66e48ab868e 0x22be21d83fc915b)))) (q (q (q (w 0x1682458c43f1d41 0xa1424048b3929a 0x326c1e684028903 0x24863358604921f) (w 0xc62491c34719b1 0x136427a492f9bee 0x310c3e5834e9267 0x99423e81669277)) (q (w 0x1614549493d8a3e 0x25165f4828a9283 0x252e1cb864d122d 0x25363098c8d0c21) (w 0x17424a7c18d1531 0x15fc2e84951888e 0x27da4b8c5a312cf 0x1bdc73f498b8c8a))) (q (q (w 0x267601a813e932b 0x1bc409a836d0605 0x26e6263835a934b 0x268e29881231345) (w 0x1a5a4a5c5731295 0x2706312861f04c6 0x25324e1c6f714ad 0x14024e4c7eb0fbe)) (q (w 0x191c40d49d98a52 0x136c7ba85129413 0x285e2c985ba8a27 0x2d62d581870169) (w 0xfac37585610861 0x18ac6ba4a198bbe 0x7c41828bd50c06 0x177c18383c1037a)))))) (q (q (q (q (q (w 0xb7c19b8604943f 0x36dc2728338866f 0x276e6f889da944f 0x28a67e0867f12c1) (w 0x3a516c0f50a09 0x13ca038c07d00e2 0xfac11f407d92a6 0x254e1da8d20847f)) (q (w 0x3492517c6610bfd 0xa14102495392a6 0x28de14288aa9463 0x38ca524c6cd1539) (w 0x31f4291855108f2 0x147a526c6ed09c2 0x2e7a52bc47b08fe 0x16b42184a6f80d6))) (q (q (w 0x15c01c814094eb 0x1644035815c94f3 0x1bb41f58a7c950b 0x2a1e2c2906a94fb) (w 0x2a6c54389710861 0x292e02b8a4a92e3 0x31da549c5df1075 0xd0c19d4a9589ca)) (q (w 0x16f422f84a6952f 0x10d41d644a78b82 0x2aa6245907c954f 0x38ca55ac5a31b0d) (w 0xf948084abd8b5a 0x28b61db8a2c95bf 0x140a573c3951c21 0xb6a578c4e501e2)))) (q (q (q (w 0x3a57cc22d0456 0x170257dc02901c2 0x41b20a6c56f029a 0x47429146698cd2) (w 0x2c0e1dd8d3095fb 0x272658d8c151391 0x2ff42d68bf70a45 0x2c1609a84e11a8e)) (q (w 0x31f2261c4c3214d 0x2407d4b099722 0x1ce42da8380963b 0x2cb62b68b14964b) (w 0x6344b8c52912e1 0x2d0615d833a9677 0x1aaa5a1c2871db1 0xd9c3b84b5984fa))) (q (q (w 0x2b9485143678de2 0x156c37547718536 0x38606e80e10a42 0x155452680e50dd5) (w 0x138407085030a0a 0x8fa072c5df0dda 0x19847fb423f8dda 0x39600580e4949b)) (q (w 0x149a5adc26d0d81 0x28425aec1350de2 0x331a5b1c06100ae 0x111c2c74b678de2) (w 0x10c4256858e96d3 0x29c0b344ad888e 0x2dde3318ff696d7 0x22a5c2c6472069))))) (q (q (q (q (w 0x1644787408b8fa6 0x2e465b28c969717 0x2e4e39686ad0e55 0x2e563728d190dc2) (w 0x26fa3b8c73d0ee1 0x98c3124b978246 0x1bb41f285df0c5a 0x32ca349c6930d2e)) (q (w 0xaec1954b9f810a 0x27265bd89c88657 0x2e96264863d1a81 0xf7211fc62b047d) (w 0x2ede201840b006e 0x2ee62cd84890b75 0x15ea5dfc3f11a3d 0x14822bdc07b07c6))) (q (q (w 0x16142184bc18dda 0x17ce11885f2978f 0x158a58ec00d1639 0xe022b1c5011dda) (w 0x8b41c04bcf9786 0x2f6e0ba8d3e97ab 0x12f25efc3c11845 0x99c34b4be38cf2)) (q (w 0x9c22883c297cf 0x191c4f68ea8804f 0x1b3438d4451873a 0x25e40a149ed940e) (w 0x82433b8ec097d3 0x11625fdc2851aee 0x1a2409f4bfd9b46 0x304e2ce89128d13)))) (q (q (q (w 0x195a61ec0150751 0x243232bc755104a 0x10942bb445788ae 0xfa477145778afa) (w 0x155487943e98dde 0x6e428384530cea 0x13940788a5f0bfe 0x3c37783b5223a)) (q (w 0x15f62ef83e92116 0x34624dec4eb1379 0xa144c688f9164e 0xc1c48688d51142) (w 0xe543228663060a 0x177c0dc86030c02 0x15f6316857d11de 0x18824c6c4eb138d))) (q (q (w 0x1bbc07582fb17ce 0xbfe17f875e938f 0x177c0dc857d1e0d 0x1d7e13383028afb) (w 0x2c9e37781ef151e 0x10c41f98ae1138d 0x20ec181847b065a 0x3416185df0dde)) (q (w 0x39c27484e50dc2 0x43cc33a40e789d6 0x180422783c3065b 0x3ac1ac82df0c06) (w 0x88c00585df0dde 0x13ac27484e50dc2 0xbec073862081d7 0x39e2ef86ef01d6)))))))) (q (q (q (q (q (q (q (w 0x4bc2188ae107e5 0x1884181847b1512 0xcd4382800d1076 0x177c16180e70dd6) (w 0xcb2075c2250dde 0x37843018601089e 0x3ac17f80f105c6 0x1bac19c87030e0a)) (q (w 0x177c377822301ce 0x10bc38340e78586 0x1c4467e887e81d7 0x2704207840d0b9a) (w 0x10c42aa855b0e8a 0x15f437586f501d6 0xc1407880e31bc2 0x1914123866305ce))) (q (q (w 0x375c3018601089e 0x1bbc0f782270372 0x39c00582c30bbe 0x18043318be681c7) (w 0x2c9c181822705c6 0x11ec07382c301ba 0x177c07186211076 0x91c17340e38dde)) (q (w 0x2c9a075c1b90c02 0x38c07582270256 0x38e16185df01ce 0xb9c11384ed1599) (w 0xfcc6f08663085e 0x240de908b0c02 0x2e4c6e085fe81cf 0x1a5c4ee865f216a)))) (q (q (q (w 0x188402683ef164e 0x1bbc1f481f31076 0x3c2ef8dd70586 0x422c00742ff81c6) (w 0xfcc41d432d87d2 0x27740f78a8f0d22 0x6f48458de105ce 0xb0c2ef82ff0012)) (q (w 0x240426a8fe285ff 0xbfc47788f911aa 0xfbe174830512da 0xb9c33a8359044d) (w 0x18046f083bf01d6 0x6f484580e70c06 0x187c54781f3001e 0xb0c2ef86ef0c42))) (q (q (w 0xfa400740e781c6 0x3ac301802b1bc2 0x38c16185df0372 0x1ab435785cc881b) (w 0x154c21683c30bfe 0xcd437584ed0ab2 0xc24181853f07de 0x7cc41d804d1512)) (q (w 0xb0c2ef86ef07d2 0x3c073867701c6 0xfa6206822701c6 0x10c42ac85530b99) (w 0x1a2c35686af0dd6 0xfbc29f86750662 0x18046f083bf05ce 0xc240de908b0c06))))) (q (q (q (q (w 0x177c377822707d2 0xbfc07386770586 0x422c1f942ff881a 0x2c9c41d804d001e) (w 0x177c17f81ef0d22 0x39e07380e30586 0x138c7198a2f0861 0x13418183350dd6)) (q (w 0x89c161861d07e6 0x39c2ef89e119ae 0x3fb217fc68b0dde 0x294400743e983e6) (w 0xfa60f983e907df 0x177c07182ff0c4a 0xfba17fc6ef01ce 0x18821f7c00f037a))) (q (q (w 0x39c07185df07d2 0x2c9c54443e98dde 0xfbc0f9883b009a 0x39c07182c30bbe) (w 0xcb417f40e787d2 0x38c2ef83e901ce 0x177c07183ee81cf 0x1bbc1f88ee285ff)) (q (w 0xd643458674865b 0xefc17386010862 0x177c007802b1802 0xfa47f6860287d3) (w 0x7bc20682271436 0xb0c37786250c3e 0x39c19682ff01c6 0x1c7c33a43e98bbe)))) (q (q (q (w 0x89c37581ef07f6 0xb9c2188a1b09ce 0x180c3008de1077e 0x1bbc206800f037a) (w 0xcb417f80e30586 0xfa41f583e50bbe 0x18ac44440e381ce 0x19ac38340e781c6)) (q (w 0x2d1a17fc42d066a 0x3b2196c6050372 0x139c4fd40ed85c6 0x10c41df892087d3) (w 0x287442d43f3837a 0x1cdc7e487ea881b 0x122c206885d16c6 0x2bd2206c4070806))) (q (q (w 0x2ea47e088b31f1e 0x224c46382850e6e 0x34c1ca840d10ca 0x2174422883e881f) (w 0x1bd4207832c89ab 0x366437584330cd6 0x13a421883050612 0xfa41f9800f025e)) (q (w 0xb0c2ef86ef0e12 0x186c1e4862f0c5a 0x142c1f583f101c6 0x4f442d432d81ce) (w 0x1354432440f82e2 0x74207825b0d12 0x358c337844905ce 0x6f41df8605066e)))))) (q (q (q (q (q (w 0x4bc28d800f0dd6 0x1bbc18183050202 0x18bc31682c30bbe 0xfc4071861b0c56) (w 0x2d1a12dc0e7065a 0x181219bc25b0cde 0x1c1a207c1bd077e 0x3c27486eb066a)) (q (w 0x177c3778337081e 0xcb421683f10586 0x33c4424425b84b6 0x62c1be8863118e) (w 0x100c43e433782e2 0xcf419b85d3090e 0xbf429085430e8a 0x15542ad8c25060a))) (q (q (w 0xe5401586eb05ce 0x6f4218860509ce 0x18b416185df0dde 0x38c30d83c90c56) (w 0xcb412d80e707d6 0x2864076860485fb 0xbf400783c309d2 0x18b416185df0dde)) (q (w 0x3b612d83f101c6 0xbf620683fd09f1 0x121c2008a410ba5 0x216c17e8c2b066f) (w 0x1bd43a2887510fa 0x1bac4de85ad0a86 0x34c274843101c2 0x34442840e18586)))) (q (q (q (w 0x28740b88487066e 0x216c5e28c2b146a 0x1d1443a887d108a 0x139c37585550ab6) (w 0x3840078431003a 0x19d46ba823d05ce 0xc1407685f91ac6 0xb0c2ef86ef04b6)) (q (w 0xf24315862f0c5a 0x39c1f583f101c6 0x3bc455340d1865a 0x30ac00c8231035e) (w 0xa1450e837b1e26 0x38616883051192 0x219a076c3051191 0x34444a88d701c2))) (q (q (w 0x18b42f180e70612 0x34607183c90c5e 0x1efc67484db0a2d 0x125424587cf0fb2) (w 0x3c4c6158019154e 0x3b4070c285143a 0xc2447283c910ce 0x18b42f1889511ae)) (q (w 0x3b606880e30c5e 0x3b607680d10bf9 0x225c4348a1d11b1 0x23b403688f684b7) (w 0x38c31580d101da 0xc0c02682be81a3 0xb0c0de81b9168e 0x21f4070885a81db))))) (q (q (q (q (w 0x18bc31685e310ea 0x13bc07183090792 0x4fa070c0e701a2 0x1a9c12a81df0072) (w 0x18143e786450f36 0x30ac0cb8019154e 0x1ac1ca8a731e26 0x21a446c825b050a)) (q (w 0x178c17480e1112e 0x18bc31685df0c12 0xc2406884ef0792 0x3ef2070c0e701c6) (w 0x1f3c1d680010032 0x96e3e087bf0f3a 0x1914076c0ed0c09 0x1254245825b0a26))) (q (q (w 0x1ac50e83951856 0x56c46388cb11aa 0x39c07088631122 0x18242f182e9060a) (w 0xf24317862d0bbe 0x1bbc071861b0612 0x10c2070c0d109de 0x2f7c0f8855508a6)) (q (w 0xeec17f80ec82b7 0x4bc6db8d991432 0x30e4375815b001e 0x3841f883eb09c2) (w 0x177c377861b01a2 0x1c1a068c0e30586 0x13841dd85070b16 0x149c2b08c570ac2)))) (q (q (q (w 0x3440978db7144e 0x177c16184e10dd6 0x114c6ba40e18dde 0x6f40f882e70e3a) (w 0x11fc5f340ed97be 0x7cc29386291b32 0x3b2097c6ef026e 0x3c407040ed81f2)) (q (w 0x1bac09780ed001e 0xb0c2ef86ef09c2 0x38606880e30c56 0x3b60dc836105cd) (w 0x89c33d81ef0ebd 0x4be06882c30dde 0x158409780ed0e0d 0x3c41618db7144e))) (q (q (w 0x4ac2ef86ef14be 0x1c1c21786968257 0x7c400781f30c52 0x88c0dc82e7048e) (w 0xb0c2ef86ef0442 0x4ac06880e30c56 0x10b450f8cde826f 0x1bac095812f0e0e)) (q (w 0x56e37785df0586 0xc0c123c1bd19bd 0x56c198833505ce 0x177c16186eb0256) (w 0x3fb4173415b8dde 0x18640f9867b0662 0x344071813702b6 0x177c16186eb0256))))))) (q (q (q (q (q (q (w 0x141a09bc3090dde 0x1a4471984310b16 0x1c0c076867b044e 0x1bac06881370e02) (w 0x4de37785df0586 0xb7c1b291230861 0x162c396415b89c6 0x56c12382e684b7)) (q (w 0x19ec09782270d22 0x34416185df0dde 0x40d209bc1370256 0x21f44448ea10916) (w 0x1c5c389854b10ea 0x14242a085b11116 0x181419e864508a6 0x10cc27785df05ce))) (q (q (w 0x58a0adc0070776 0x282c47b41638dde 0x6e46e24247912e 0x1bbc0f98b30857f) (w 0x10ac06880e30c56 0xeec15f8137044a 0x220217ec3050bbe 0xc240de8fb902b6)) (q (w 0x18b416182fd001e 0x384071862b0c5e 0x89434b415b8256 0xbf4098812e85fb) (w 0x3e400781f30c52 0x38c31586ef02b6 0xafc215812b01a2 0x2352098c5df0776)))) (q (q (q (w 0x56e33b882112da 0x91a17ec96d1115 0x1ac1d0879f03be 0x225c46c88f71e36) (w 0x1cd437e82fd000e 0x2f9c22d896d171a 0x178c174830502b6 0xc4315862f0c12)) (q (w 0x1bbc0f986290cee 0x18b407080d10bbe 0x56e161816301c6 0x21a4003896d10e5) (w 0x18a433b80e102b6 0x1bbc2ef80d103e6 0xd6409b40e18612 0x287c18282e70cda))) (q (q (w 0x3e418481bd03e2 0x177c09880e1001e 0xc0a070c12b0586 0x21d2095c62917ce) (w 0x19dc4b641318c5e 0x219c53981c50c52 0xa1437788d711de 0x2d7c67d8738826f)) (q (w 0x1a9c1bd82331ca2 0x122c24a86290cee 0x3c4c5fd8039038a 0x1bbc035813f14e6) (w 0x4dc43e885b050a 0x18b42ef85e310ea 0x18bc07380e101a2 0x39e7dc830901c6))))) (q (q (q (q (w 0x4de433806d10d1 0x4d40adc5fd10fd 0x387c15f416381c2 0x169c097843106c2) (w 0x149c2a187030b8a 0xfa42748a810dd6 0x3840b1830902b6 0x39c071862d01a2)) (q (w 0x4be37785df0586 0xfcc00781f30255 0x3840b1815b07d2 0x39c071862b01a2) (w 0x4bc37785df0586 0x77e0dc902e8257 0x91e39485c70e59 0x2774123866d168d))) (q (q (w 0xb0c30c86910606 0x147c37785270dc2 0x58c0ad812b0b4e 0x38c06880e101ce) (w 0x8245658aea857f 0x12d406542fd93aa 0x436c42142ff815e 0xbf4449889110ba)) (q (w 0xac4011801d05fe 0x91c0de866d05ce 0x7bc0f989dd001e 0x1b8415f8629038a) (w 0x56c2d385270a3e 0x38418281630612 0x18b4315862f01a2 0x177c16180e701c6)))) (q (q (q (w 0x8e095812f0dde 0x18a40f7858d1f5d 0x1d242a185d714ae 0xfa4095842b0046) (w 0xc140b1830902b6 0x18b431580d101c2 0x177c16180e701c6 0x208c43d40238dde)) (q (w 0x138c58e850481a3 0x38e1ce89ee81c3 0x39e18182c30641 0x1a7c23485471399) (w 0xdec39b873504a2 0x24e437b8ca3087e 0x189c386412b868e 0x1bdc5c28a9d0d02))) (q (q (w 0x58e1da8b76825f 0xcba0f9c4bb0841 0x19c404f42478326 0x3fdc71188ac813f) (w 0x10fc4e542b18cbe 0x1bdc49c87131f6e 0x11a437b87150a8e 0x22ca15fc96d1226)) (q (w 0x130217ecfc1092a 0x217c35242ff956a 0x3acc5f28a22860b 0x27dc1cd89f4865b) (w 0x2a2c3d788af0eb2 0x8bc389432f8d0a 0x2d2219ac34906f6 0xcbc28682bb1d9a)))))) (q (q (q (q (q (w 0x244c5b983010b3a 0x377a197ca8d079e 0xcde45789f70872 0x3e4a058c6090161) (w 0x62c88d43658b52 0xe8629a896a8737 0x26e20a8c36902a1 0x13a457e43bb8316)) (q (w 0x10362978ade87fb 0x3fea207c73d2119 0x1b5c85a44d58e7a 0x1f61ce807c89d7) (w 0x2112276c1390d11 0xec4526450783f6 0x188412c84848a1b 0x191478c42598d82))) (q (q (w 0x3f6c36a4485867a 0x3c6411989de8a27 0x15d44fb451b8696 0x14fe3df88031daa) (w 0x8fc53f83b10861 0x151c38a440d881a 0x36e44a745418df2 0x154e03688e88a97)) (q (w 0x24a2acc4931f11 0x2322005c00b001a 0xee4301455b900a 0x49c00745618c5a) (w 0x15f619282ee8aeb 0x1bb42ef862d12b9 0x197c577825e8b8b 0x1cec67945c78e7a)))) (q (q (q (w 0x6d487a82588b9b 0x177c376861f037a 0x9663158ff719ba 0x175e2d489511531) (w 0x17e6036800711d5 0x22ca30cc6f11181 0x17e447a461b99f6 0x118422f89608bf3)) (q (w 0x21fc058888a88c3 0x228400388948163 0x102455384068c3b 0x16962d289668c4b) (w 0x18be2e884470ba9 0xf1a33dc1cf17c5 0x33ba344c417089a 0x216234bc4e30afe))) (q (q (w 0x14cc63746ad82ea 0x1c162998b968df3 0x3c0a383d01f16bd 0x36e463a471f87ca) (w 0x138c2bf8d0a8ebf 0x2e641e48c7a8f37 0x135c26c8e129007 0x2c22402c4f909ea)) (q (w 0x2fa485d48218b52 0x2c3c4dd84309087 0x1594457872b0e02 0x1a6c59b87490b82) (w 0x20dc21983dd1d66 0x1e8c3d287c10fc6 0x31240e281db0f3a 0xd441948e29171a))))) (q (q (q (q (w 0xcf41bb85b11116 0x210c1168b351dde 0xe045f28d05020e 0x18240bb912916ea) (w 0x3b542b88710906f 0xd04624832d130a 0x182441b86f712da 0xe041168b3517ca)) (q (w 0xcb6443912902ee 0x13e4754843f1629 0x2aec2184837873a 0x1dfc72f48439bf2) (w 0x1b4c26b84d90852 0x4f46a18142908b 0x228613c8c6c9127 0x2486262852f129d))) (q (q (w 0x3bf478c49518e82 0x1f6461e495d8caa 0x27da449c1431126 0x189c20549678aca) (w 0x294c17743998732 0x25ae83287108c4f 0x1b94690801f1389 0x26ee3318e189373)) (q (w 0x20b421486591e19 0x4963a08124937b 0x8242db80bf0951 0xf7401d803d0282) (w 0x1efc3ef87f30e6e 0x3d1450e845d0fd6 0x1bdc1ce806b1766 0x169c6e147f3980e)))) (q (q (q (w 0x15944c549c787d6 0x16ec21c87109397 0x1cf406249ef8ae2 0xabc2648ac4818b) (w 0x124c1cb8f6a855f 0xcae37f832a93eb 0x3b524fdc64f16b1 0x165c2dd4a0b8b2a)) (q (w 0xf241644597891a 0x200a164ca451d52 0x1842054803839e 0x287e08390589433) (w 0x7140284a23900a 0x1aa4117894480a3 0x42c17949458d4a 0x28be23e8f2a944f))) (q (q (w 0x37aa4d3c73b134d 0x18ec4ab841d0892 0xd561aa887692af 0x1b1423c86290c7d) (w 0x10c413384b31fb2 0x1c0414d8a15018a 0x426403a86650dae 0x37fc6b489811f7e)) (q (w 0xc441ae858719e6 0x99e231861080eb 0x21da14fc4c5053d 0x10ec515431186ba) (w 0x18a62bf8d1a86bb 0x28ae0e78bab0e69 0x3262529c0071115 0x10f44494a578206))))))))) (q (q (q (q (q (q (q (q (w 0x335a2f8c5f10bde 0x2a92449c5df0c56 0x1cec4d54a5f8d1a 0x52c04483189357) (w 0x154e00385528113 0x393a540c35d1309 0x2a4453d4a8d893a 0x2a460938bbe951f)) (q (w 0x3a552c2bd1681 0x198c7034abb9a06 0x2b161c3894706de 0x3a565cb2b18a5) (w 0x2fa45954acd9aae 0x95e5f2825695bf 0x2b86003806d11d9 0x3242575c34316a9))) (q (q (w 0x17ac6484afd887a 0x258c51e84f90032 0x257e091895e961f 0x2c9e64a8f3b1309) (w 0x3dc4bec58512f9 0x4b42924b318a76 0x2d561f184169683 0x2c1238ccc410e31)) (q (w 0xae47734b058a56 0x13c021841896b3 0x2e1683284f496ef 0x19a25c9c0651099) (w 0x25440ad4b97854e 0x2f7c2c2812497bf 0x2f9e1f0901097bf 0x32ba5fdc3951af9)))) (q (q (q (w 0x10c40c685350e82 0x15fc0924c0182b6 0x496444815b1802 0x492600cab50861) (w 0x25f2092c88912a2 0x2f7c092497d8a6a 0xe42092c87d1112 0x13d427c835d09ae)) (q (w 0x1c5450982370342 0x261251ec6f7147a 0x312c43b4bdf9eee 0x3c6411982da984b) (w 0x16644404c418696 0x312e2b7887e988b 0x1b0a626c01d001d 0x11fc381871d18b6))) (q (q (w 0xf7c17c851d0dd6 0x135488984af1a52 0x1bc439e84e10a56 0x11fe4178a1285f3) (w 0x23ec0d082f911ce 0x23c217cc73d1132 0x2e0c42746eb914a 0x17c2417c89710d2)) (q (w 0x21342ed81a102ea 0x1b42a9861d10ce 0x17e4375882f000e 0x45c09f45f18e12) (w 0x1f5c1d48c3d0006 0x196c412882b0eea 0x303c21e82f11dfa 0x176c0d08e111c2e))))) (q (q (q (q (w 0x1dd63788b048753 0xea644a83a911d1 0x2e0c42981a108fd 0x1c241d4887508ff) (w 0xd3a1d4c8890e7a 0x284456b8efd0f8e 0x1b4c36784d905ae 0x284c27c84f50032)) (q (w 0x199470f84590aca 0x116638484330976 0x27422c858d09a9 0x5540fb80090062) (w 0x88c191817f06ce 0x1dd409a873d06ee 0x5566238226813b 0x1cf41858ba1013a))) (q (q (w 0x10ac25d838c813b 0x135462d858d0e3a 0x88e39e87030e02 0x103c5d0809d0be1) (w 0x23aa04ec73d0616 0x88c04e88670752 0x17c428582f90eea 0x1adc09282e91742)) (q (w 0x1cf41b6830b0bc2 0xc34444887d081e 0x19942ab858c813b 0x220439e87750e52) (w 0xc34051817f09aa 0x55639e815505a2 0x13ac6888b970861 0x1bbc0aa86df0e02)))) (q (q (q (w 0x1adc092809d0c62 0x276444887d0e7a 0x1a340f786e702bd 0x55631886ef13c2) (w 0x226447d85f511cd 0x21b42fa886682bf 0x11fc5c9417f90ba 0x225438c889a83df)) (q (w 0x5fc0af814303de 0x15940c485f10eea 0xc340b886b7024a 0xa6c11280c502aa) (w 0x1cf41b6830b013a 0x57e444887d081e 0x22140d08c0f110d 0x3140aa86b710ea))) (q (q (w 0xc2c04e829b044a 0x191443e840f06da 0x222439e815f0e5e 0x22141788874813b) (w 0x154c4794155867a 0x1adc0aa809c82bf 0x5fe288888082ab 0x36b485886e7184e)) (q (w 0x21f40aa86370cbe 0xdb439e86b705a2 0x222404e8ae506be 0x15c478f409d8616) (w 0x2ffc148837c82ab 0x88e4c6843083df 0x328a112c3bf0861 0x31447cf429b8d9a)))))) (q (q (q (q (q (w 0xd7e0998bbe85f3 0xb5a1b3c3490f61 0xbfc2e7429b8536 0x22121c6c5a9026a) (w 0x2ac43b43a993fa 0xefe53c8e6c8157 0x116634583eb012d 0xb9a23fc10105dd)) (q (w 0x3a6a26ac2c701e2 0x191c72044eb8b26 0x16365338bde8aa7 0x4042f8c1c518c5) (w 0xbca38cc93513d6 0x101238ec2ef154a 0x15d463e440587ba 0x20ae1a58a968aeb))) (q (q (w 0x4762ba811d18f9 0x2b1a2bac12316a5 0x2e742df482f955e 0x32411d80a090bb) (w 0x1bf445940a1819e 0x22661718de0912b 0x1a2c3468e372131 0x164e2c98f309137)) (q (w 0xbbc38e864f2079 0x263633f8ed4914b 0x424a4f0cc051ea9 0x18240e28f8d049a) (w 0x88e166822294f3 0x2a5e1a58e470e25 0xb5a552c5a911e5 0x37d434c4a499492)))) (q (q (q (w 0x5c40ba8849174a 0x28c60e78a30955f 0xfda563ce330a01 0x10b44944ad79f66) (w 0xb4e169851e885b 0x15d2494c061027d 0x147a582c3df0a66 0x18c46b74b53971e)) (q (w 0x14d46dc85ce9727 0xf7c6c04b978d2e 0x1b3c83382d887bf 0x2f0c3544b9d8da2) (w 0x327c0494bbf8d02 0x1b430e4bc3819e 0x14e41da84448c3b 0x26ae25f89aa888b))) (q (q (w 0x21da5efc18321d5 0x15a42de42c7858e 0x2a5e3698a96987b 0x311e3408b330d51) (w 0x2b22059c73d0165 0x125420542338466 0x49c61a4c4f86ba 0x3de07b887698af)) (q (w 0x3ea173c2e710ed 0xb4407f40fb85a2 0x3c6078887681ff 0x21da079c0f310ed) (w 0x3e443b42e185c2 0xb8e171887681f3 0x21da183c30710ed 0xb0c43b43098612))))) (q (q (q (q (w 0xb1616288768587 0x21da1acc35910ed 0x6e443b41b5836a 0x6f60de88768373) (w 0xc72190c2d10641 0xb4418d431d85a2 0xc6616883188637 0x70a0dfc2d1037d)) (q (w 0xb7c43b41c385a2 0xd861b0887685bf 0x21da074c2d101d1 0x295443b4ab39566) (w 0x27764ee887694ab 0x21da49fc93f10ed 0x319c43b4c399872 0x31766af887698b7))) (q (q (w 0x21da4b4c96910ed 0x334443b4c619baa 0x31b61688d2098cf 0x21da635cc6b10ed) (w 0xb4471f49899312 0x31c6168902698df 0x21da63bd08b10ed 0xb442204a6394c6)) (q (w 0x7c60f888768883 0x405a051c2d10145 0xb444974c7b85a2 0x2bc65788876925f) (w 0x21da54aca9510ed 0xfcc43b43ef87de 0x3ae075887687e7 0x21da5fec2d117f9)))) (q (q (q (w 0xb4407040ed81da 0x2c761688b1c81c3 0x21da0efc1df10ed 0x1e6c43b40238046) (w 0x96612c88768f37 0x2224dcc2d11371 0x135443b408985a2 0x254e168895289ab)) (q (w 0x21da598cb3110ed 0x224c43b407580ea 0x226644c88769127 0x111243bc89b10ed) (w 0x26b470a42d185a2 0x4c5234445874e 0x41c7f04015802a 0x90416382e69137))) (q (q (w 0xe1c4a38333019a 0x3361cd80af1cd2 0x18b463885df0ac1 0x253213dc27b0bbe) (w 0x1632163c5db0cf2 0x191c7538f0d1fba 0x22ca2b0cc070dee 0x1bdc39a891308d2)) (q (w 0x11847e6840898e3 0x3206595813e98fb 0x2b0e47b8ac3109d 0x141a644d06105b5) (w 0x2a7c2044c8b8d36 0x66416d4a9f8412 0x210e39f8842991b 0x41944c283a30aa5))))))) (q (q (q (q (q (q (w 0x305a2a9c6471e1a 0x13845634c178a5e 0x1b946924ac78a52 0x10840228c3907de) (w 0xd9a022ca95082e 0x43443ac43678682 0x13841d04c918676 0x14942b184308743)) (q (w 0x14bc36b8d0318f6 0x39aa2b1c3a109c2 0x14941c74c938cf2 0x361a1c7c3e70a5e) (w 0x149421885a30ac6 0x14bc0068af101ba 0x14bc55d400d8742 0x360068d5709c2))) (q (q (w 0x3bc0078127071d 0x140c00683a11d76 0x10c2006c4e10a5e 0x342c2857f1682) (w 0x10647308c4c81df 0xedc566438f89fe 0x2fdc2d3838f0a0a 0x138429784311b72)) (q (w 0x3bc00685850afe 0x16042c48bf6801b 0x1d6417a865881df 0x1d543d78f75104a) (w 0x75c15d83371516 0x1a1417982ef0c1e 0xbd64898b7512da 0x24e478c85411161)))) (q (q (q (w 0xe860e78a26871f 0xb9a2a0d08511c9 0x171c22686e31dc2 0x1cf44c0825f081e) (w 0x20442d045638622 0x1b5439b854d0fda 0x3bd469e8e568cb3 0x3eaa2e6c00d0b9a)) (q (w 0x15dc22184ab02e6 0x5c32b84f7080e 0x2fa470a80190026 0x326454587f71016) (w 0x246c4b182310f5e 0x1a143418679056a 0x1bfc37e86f70d96 0x13e421b80c28dc7))) (q (q (w 0x5c0528181051a 0x3bfc5f480190026 0x1d3c3dc87570f22 0x8c440788131032) (w 0xb6426b88b30b42 0x1b5432c87371236 0x75c307860d0dc6 0xad44f58ebd1d9e)) (q (w 0x29634286830cf2 0x240447c83651189 0x46c38540c391de 0x2ad4719411b8a5e) (w 0x13842948e571a52 0x10de3498c02851b 0x15bc27c835d161d 0x66481146598dee))))) (q (q (q (q (w 0x198431b85fe8dc7 0x1f2c41646618762 0x2112385c65b069e 0x1d5e27a84f9087a) (w 0x82a3f6d077051d 0x6d4303405580aa 0x311c50548458c76 0x282e2b28ae29163)) (q (w 0x2aee1398ea50d51 0x44a566c7250ce9 0xbb4179803b057a 0xdac3bc81cf1732) (w 0x2c547544ae38f56 0x213c2438dce95e3 0x2c3e31e8ba50d8a 0x6ec3028249005d))) (q (q (w 0x293c0e78886805f 0x23046ac88c48377 0x6442c741bb8376 0x138c0dd81010296) (w 0x92600388808377 0x138443a88890376 0x10641f18a710422 0x108431b862d0856)) (q (w 0x363c5cf82e50a72 0x6ee1728319076a 0x225c4488a210c39 0x242c36889b48c3b) (w 0x65c12982d508ae 0x1c4f286750c0a 0x232a129c4ef0bc6 0x94e12988f71ee6)))) (q (q (q (w 0x94c440800701a1 0xfe42b2861d0aca 0x10ac1e4863709a6 0x3c372802f0422) (w 0x108431683e314e2 0x2e7c17283b50832 0xc3429c84e11b1e 0x2b3417340d18376)) (q (w 0xbc06881bd03e2 0xf8c538800f0422 0x106437286e90856 0x2e7c29c84210c6e) (w 0x21e2017c3b51b1e 0x21d444488871462 0x1704350820481a3 0x234c45a81cf0faa))) (q (q (w 0x3444aa88d1119a 0x18140b8855d032e 0x2cc42b284530296 0x178c1848c5d01ee) (w 0x18dc17286e507f2 0x13427184310792 0x18b4270802f07ee 0x14e41da84190842)) (q (w 0xc62068cd8f173e 0x14e427e814b030a 0x208c1be41bb8362 0x162c0a581710376) (w 0x13841fb804d09fa 0xed420c84210c5a 0x10c40688b9f0a72 0xb946c784e3005e)))))) (q (q (q (q (q (w 0x21d45cc88868377 0x1ba436d8ff910f2 0x3440dd8bfd0cde 0x10c41fb8b77009a) (w 0x106431683c9005e 0x14e41da82e50842 0x2e7c27084e30dca 0x138c256802f9b1e)) (q (w 0x1b44589882681a3 0xb6c16b8199033e 0x7c6139867c8377 0x8463878a171da9) (w 0x2614420843307fd 0x8443558593050e 0xd2c440891103e2 0x121c26981bb0686))) (q (q (w 0x220c44388751112 0x18dc31680311116 0x34475d82d1001e 0x138c0178db909c2) (w 0xed44ab40319b1e 0x2e7c27186e50a72 0x922068c02f1b1e 0xc6068803109c2)) (q (w 0x3174440800716d1 0x13840178db90062 0x92460c402f89c6 0x1aaa018c44709a2) (w 0x128c14381f10422 0x21d444488410b2e 0x222c5918343110e 0xf8c88988811106)))) (q (q (q (w 0xc62b280310832 0x1a5c2c28db91151 0x3c03c8cc9076a 0x14e40178a2d1b1e) (w 0x6ee2588ba281a3 0x84620c804908a9 0x15442ab811f16d5 0x444c0c1821116d2)) (q (w 0x1e429c80310376 0x47e3168d4e8063 0x1064889855116d1 0x49c1f383df0a3e) (w 0xc601880790a72 0x15442ab814702cd 0x10745b4804d0092 0xc431d83cb05ca))) (q (q (w 0x1e408f8d251566 0x28b46c7800f01a2 0xed40178cc90a72 0x34665984208063) (w 0x220c2e0817115ad 0x15442ab83e7024f 0x1e4218811f083a 0x332422384870aca)) (q (w 0x18dc06884af098a 0xbc0188d8f145a 0x28b400783b50a72 0xbe6c78539005e) (w 0x220c42d8ed31081 0x105c24384c50992 0x159431b802f076a 0x33fc37789868063))))) (q (q (q (q (w 0x138c2aa8d2515f6 0x447428681970b1e 0x142c0038c1907ee 0x231203cc5b10062) (w 0x3ec74b89f712c6 0x163c01488810aa2 0x34940cb86450cbe 0x1b6c83185ff0cc2)) (q (w 0x18dc01783b50db2 0x6fa068c5b10aca 0x36242c7830b062a 0xa44b18c7b10f2) (w 0x27dc3228607032e 0xef443d85b10aca 0x222c01786371bb2 0xf941da8d7b2226))) (q (q (w 0xc403c80d11102 0x3462c386ea80f3 0x59a08fc0791105 0x11ec36281478b96) (w 0x10c4109847908fa 0x3ec63d81bf01be 0x17fc692801f0486 0xed436c86db20c6)) (q (w 0x1a5c2628637005e 0xa7a0ddc8390b0a 0x7404842118e82 0x17544dc81931a4a) (w 0xbc1da8cb10422 0x1d0441c84c50c6e 0x8462ef90f28123 0x13140a38a410ba9)))) (q (q (q (w 0x359406f80dd00a6 0xfdc23e8cb1001e 0x1a5c2c281bb0422 0x376018811f1072) (w 0x21c00e89b91a49 0xef44314147876a 0x10c44398be70122 0x1a5c2c2814701ba)) (q (w 0xed4068811f1072 0x1e40188637005e 0x24600688828063 0xfda018c0790062) (w 0x163a03cc42b0a1a 0x1b9403d86611072 0x384692883d12a6 0xed40188009163a))) (q (q (w 0x3ea018c637005e 0x142437284e52232 0xbc1da80310a02 0x12bc2bd40318c6e) (w 0x13942188c6d001e 0x2d5206ec637076a 0x3a070c431095e 0x3ee1da8031152a)) (q (w 0x38607084bb113d 0x47e63b86e5127d 0x47c1da80e101f5 0x49a070c6370062) (w 0x159434b842f090e 0x34cc2ef889f0aae 0x18dc08f800f0db2 0xc42808551152a)))))))) (q (q (q (q (q (q (w 0x3ee07084e3076a 0x216c0a1817102cd 0x14042a88557005e 0xfc020805309c6) (w 0x38400780fb083a 0xc454a8637023e 0xb8c4e2403f876a 0x3842718d25007e)) (q (w 0x216a018c6370062 0x132401fc983005e 0x50c032884081c3 0x1324070885b10ea) (w 0x83404b40e1805e 0xed488e8ff70d5e 0x38401884110c6e 0x2154620815481f7))) (q (q (w 0x16646f185bf02ea 0x216c74188811e46 0x1324243852b005e 0x6d40cb803101f6) (w 0x249443c411f81c2 0xbc01f885b1102 0x211a01fc3070a56 0x49e5878e4d02ea)) (q (w 0x1bdc62082b5164d 0x16d4093886f10c2 0x2abc4ad41278ae2 0x16fc09382e90616) (w 0x3ddc4fb8c45077a 0x151410b81c5007e 0x191435d86af0d72 0xbc08f86070862)))) (q (q (q (w 0x12ec26484870c6e 0x3840fd8415095e 0xc429580fb076a 0x3ee3568872807f) (w 0x1c4348175109d 0x24c42ff411f81f6 0xed432f901d108a 0x17042b2888b0c6e)) (q (w 0xfc08f80e1090e 0xbc018852b0992 0xfe01885351106 0x38601885351105) (w 0x106c02180410605 0x1360268094823f 0x25633181b90c0d 0x49e018852b1101))) (q (q (w 0x242a0a3c0e11a8a 0x39345028dd30c1e 0x51c439810b131e 0xbc32f81270b32) (w 0x21120a3c0e10c6e 0x51c303819712c6 0x18520ddc637076a 0x23d40e7820720de)) (q (w 0x7347f9420d912e 0x27bc50284eb1ba6 0xe8448586f71b4e 0xfe443a810b0b32) (w 0x6ec106885b000e 0x3fdc30385d9032e 0xbc1da81470bfe 0xfc018852b0c6e))))) (q (q (q (q (w 0x138c06e414781c2 0x1c6a2887281bb 0xc4295802f10d2 0x378c44041bb81c2) (w 0x27dc32286c10cee 0x3f1c07d420d8556 0x166489585bd02e2 0xaac10688f9118a)) (q (w 0xc42958637005e 0xed40a380e1007e 0x197c15240fb8aca 0x3ee01f863701f6) (w 0x836018852b0491 0x84c14b89b10835 0x181c3a386c70d7a 0xfc29a86371fee))) (q (q (w 0xc407d820d076a 0x23e469588d48423 0x159429589f70427 0x38410681bb0062) (w 0x3ee108864501f6 0x181c32289671115 0x6ee31b83b5203a 0x83601885351831)) (q (w 0x432c37782f719fd 0x10c41fb85551102 0x1e427d80e1041a 0x18dc1da801f0836) (w 0x24018852b007e 0x1e607d81bb037e 0x8e407dcc190d31 0x18dc03c822102c6)))) (q (q (q (w 0x6ec018803f0a6a 0x21e4018852b0492 0x244c4624079828e 0x14ac45d80070b32) (w 0x51e018814701c2 0x1b1c35e825d01f5 0x3ee2b289f70c8a 0x159407d821310e5)) (q (w 0x19dc5ad40fb8e8e 0x39c0e28613040a 0x1b642ec8ce1168e 0x17fc0cb81bd112e) (w 0x197c80e80070bf2 0x8c35b830701f6 0x14d4295802f028e 0x25401880e1007e))) (q (q (w 0x1e61da863700f2 0xb62026c04d023d 0x39e44083c918fe 0xfc07382150835) (w 0x3840cb80310a56 0xed42ff8663037e 0xa631b89c50052 0xb6436689f1024d)) (q (w 0x378a073c0e1032e 0x221c4fb8c4102aa 0x3ee440888b1eee 0x47e0078b470099) (w 0x4074303864501f5 0xed401485df01ce 0x384018852b0c6e 0x55482787b08053)))))) (q (q (q (q (q (w 0x15a42b8834b0852 0x225c7bb89f71e32 0xf244f288f911ea 0x116c688801f0836) (w 0x3740db86450cbe 0x198436d84d3123a 0x39dc6f689c50bfe 0x14ac31b83b50052)) (q (w 0x1e4070803f0062 0x1b6c272811e8053 0xfc73b8ded18ee 0xed431b809500f2) (w 0xc60a380290586 0x2d1c02682e320c5 0xed431b8095007e 0xa401881470586))) (q (q (w 0xa601880291872 0xc639190b313b9 0x376463580f1001d 0x2bc00e8454807f) (w 0x8bc3c08c2e809b 0x40cc1c185710ad2 0xd1c49c8ca302ee 0x165461e40798dee)) (q (w 0x3767528734812b 0x3a1a073c6451795 0x8dc1bd40fb807a 0x13da08fc2810d4e) (w 0x41943b7412789a6 0x51e78c864f130a 0x1a920b1c22b13bd 0x14c45b341bb893a)))) (q (q (q (w 0xe540cb8a46841b 0x3d8a108c5ff0c02 0x1f745db421389b2 0x311c72a8fa6842b) (w 0x2f541be422f8cf2 0x1b243ee894c8473 0x90e5c687350f4e 0x93e599824f1f4d)) (q (w 0x25b2129c73b1a19 0xa963d7829f8d0a 0x15f417981d31689 0x74c4f542d1820e) (w 0x27ac01c893483a7 0xbde1cb84f885cb 0xc0e27c84350ecd 0x154a1dec6791391))) (q (q (w 0x281c7f890571d4e 0xf7e32386f70797 0x8521f1c3c9197d 0x127455442158f82) (w 0x1b24662872c87cf 0x8dc2f943f78dea 0x102c22e8cbe87ff 0x10561f289a28823)) (q (w 0x1604402845b0861 0x149a210c5650b12 0x1b8438084491bd6 0x25a439785d30dae) (w 0x40436984f50aca 0x218439f82f305da 0x46a215c311004a 0x1ca208dc5a90e7e))))) (q (q (q (q (w 0x251c33681b915de 0xc443b883930622 0x115e2c4899a88a7 0x1cfc29781590a95) (w 0x37e222ec5f702b6 0x11e639f8587031a 0x11e623c85290491 0x216c23c81e102b5)) (q (w 0x12b65e4861688f7 0x344c0b5812d02ad 0xe4c1ab8ae5016e 0x2de2d3842f0e7e) (w 0x2da0b5c47910fd 0x19b438189470526 0x1084397872b063a 0xba416b833d143e))) (q (q (w 0x17f409c82b50e7e 0x2de0c6847b02d6 0x6a427c8bd715e1 0x39f2149c39d173a) (w 0x1a0405281fd073e 0x1aac4f58b7519e2 0x12d432288530d4a 0x174c3978905090e)) (q (w 0xa4c51185651fb2 0xb5c4b1833d143e 0x169c15a873f0b62 0x116c23d80b7031a) (w 0x117443e816b0bfa 0x26a407483e8814b 0x19947ce872e816f 0x10c2074c73f0b12)))) (q (q (q (w 0x1aec5e6416b83da 0x40ac059872f0ba6 0x246c19e818d0b52 0x5ac2fe80a50e7e) (w 0x3a6052873f01d2 0x5642188f9d1c3d 0x29439f8e570a52 0x1caa0b5c0071102)) (q (w 0x1cfc21885810e02 0xd5e48d833d014a 0x19ac2248aa51b49 0x1cfc1ab85890e5e) (w 0xd5e48d833d0a16 0x10862c489150e5d 0x108421885810859 0x178c39f818d0b52))) (q (q (w 0x29448d833d06ae 0x15042fe80a581d2 0x1574052c16b014a 0x235c7b0887482d7) (w 0x2940b582cf10ce 0x6f41e1435788ba 0x251a216c56308a6 0x23ac1c98877212a)) (q (w 0x21d47898a6f04da 0x12cc22e88d7059e 0x6342d484210862 0x5ac43381ed0622) (w 0x10be05285410e7e 0x1b1c36188770c7d 0x1cfc4a383870cce 0x387859e)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,16980287575),(5,900812294652584073),(6,123709488275657),(10,46732801024005),(13,9335025395928359600324),(17,127008962437172),(18,139103321989303),(19,116561655931021),(20,132506520821961),(23,125908377215129),(24,5132046388157991812474359244103732),(31,8449577176790337634356),(34,574473397201542205999301558324),(37,33852062992223840661471248),(38,66800826311576018872311941),(40,71939609662750368669941799),(42,216195324518277127),(54,712789),(56,84122438606985),(58,633901773564549396598755688500),(60,563003284097769497),(62,454914145604149284),(64,7969916788280344584325),(68,4381475898375874837300598340198453),(69,119989577323913041765015622),(72,118211795820640),(74,68725987041312),(75,1071984270166769830),(77,10805051408),(78,1139516820878655560),(79,9445872497405053116589),(80,62871669612198455084646532),(81,1139537709519003701),(82,1139534413735321653),(84,1085487370991141009),(85,8412152194057900466201),(88,68176633847892),(89,1139543211641413805),(90,123708950913159),(91,626472017155250470437030117429),(92,549707644132965457773498335366),(94,436900845800923153),(96,10773348932546904498180),(97,9297717512285738139702),(98,76473450290568017609179296),(99,391843407506776071),(102,2509136041802203035680354738041533294894522420),(104,1139532216122646624),(110,67073900716079),(112,1085493418573504608),(113,486444291267928137),(114,69823915677937673894011027),(115,130299712036944),(116,9335137992515239993397),(117,70126147164345635039248436),(118,9335083923479846879284),(119,9335065932723656401095),(120,117107988783156),(121,84122639835188),(123,117108257234996),(124,117107988668468),(125,21460573363691889757585447),(127,954845044417790005),(132,463922444504342535),(134,34155881083305463906639880),(135,252570296601189078507450646568),(136,12953329760),(141,9335065929424181928096),(142,8523395679932774555780),(143,62129789476909),(144,12012937238),(146,123708011053128),(147,14160666692),(149,68726322372661),(151,309519166071381282157492707369),(152,128108608659496),(155,117661972496408),(162,88859811120687052333850660),(163,309519165112046997085994041390),(164,79171347292193),(166,563003285440143392),(168,1139516821147631763),(170,37783027504065619404734508),(172,9445872500154771898583),(173,1753300),(174,4990022472863264430258459691393032),(175,139103523487844),(176,12684894273),(177,270246217769164845),(181,1139534413736124471),(191,2072790),(199,8302034753246343667857),(216,12282175552),(218,125905424130100),(220,125905692565556),(221,508967238280945737),(222,125905155432500),(223,774711505958502453),(224,563017030140862524),(225,1026915284114505781),(228,3173213809135472132100),(233,30240126918663),(236,9076811516241478590662),(238,55530236583941),(239,9335083949869669654580),(240,1139534415212847257),(241,1826926),(243,74357129229057803178680328),(246,1153060607929049172),(247,1819489987142688800),(248,508963388110790697),(249,72846340893921841952358536),(262,8302034750498168823961),(263,100067437764742),(264,8707908163813706997813),(265,549493036313665555),(266,252566972018359216770139103300),(271,220455974060076),(273,9076816011044274528403),(274,1031444175261311109),(279,62129319837743),(281,508963385963290661),(282,88255274419400942389862404),(284,4362444832),(287,1085494519158989007),(289,33249260456033940211613740),(290,508963386433019926),(291,77379554463065167384551569),(292,16980295893),(295,60480052142127),(297,76473450434700800018800841),(299,495426198734946318),(300,4888650045273899197649841059971124),(301,9335178530960543686844),(303,9445872513900143747260),(306,67102983767830900373586054),(307,495452590437032015),(308,70125667467947571359662214),(309,3173168776439746789401),(312,4362559541),(317,76473081517822177854128181),(319,292766964148019217),(326,76473634920157584555679894),(328,1819489987679658030),(329,30528513243082823951491078),(332,633901772789642017670159401105),(333,563009331411779637),(335,8389451823),(336,369324308247527443),(338,1819522975847104556),(340,508966138433806377),(343,8892235973166716035207),(344,76473450461726246140805320),(351,563011532918104124),(352,79169199546393),(353,12282388532),(354,12550823988),(355,98531623726679228825583688),(356,609133602644171254339820191817),(357,3542202755249963958348),(359,12953395252),(360,19345063864337629121290247),(361,554664240915889296254937792662),(366,51682885181459),(367,12684927028),(368,12684795956),(369,11074183220),(370,3691421703),(371,846774597487591476),(376,55529364168745),(378,309518863544652350538161266710),(379,50583239761993),(380,34155733500347324243025952),(382,279803466603453438483109584944),(383,74357239914028594581651601),(384,463918595274366998),(385,3394583760066339667993),(386,2515298598550835377058386100469804),(387,12282306612),(388,12282175540),(392,139101174472756),(393,50583239622709),(394,72846340956972236735357093),(395,216195324652363781),(396,105565331456053),(397,105565331324981),(398,100066833662005),(400,105564391800885),(405,32989308706842),(406,3763572675938422685721),(407,37783027504060120504393772),(409,119859586490514),(410,68727664549933),(411,68724644716614),(412,1108009767241474203),(413,17531453724441157293981700),(424,4575067281746565644332),(425,30226281806193013062418436),(426,106115557081140),(427,76472860080327694110613526),(428,139100906020916),(429,8302025743298780012704),(430,68727664648261),(431,1040450275608510599),(432,139100905906228),(433,16980295764),(434,123709488275639),(435,1842040971433844782),(437,33854018585804027250196524),(442,77380587593326033643208864),(447,132505782591689),(451,5132046385739881860276874819133492),(454,609134509523300706302943297681),(455,4612118416224055574588),(456,33853944789827131569438764),(460,563005483926495240),(461,1013423728363749521),(464,463918594066292761),(466,8188207151),(468,1026867449184034857),(473,8560302678328783478967),(477,1013430876867469457),(478,279805582334349753724082651168),(479,138847336004556071919163742092154506379268),(483,574473094970082798742581878982),(485,37783433377477285139619905),(491,8302021240249244057760),(495,563012082606972993),(497,896271856888782856),(499,4575301488171192819785),(500,9335160511064878801074),(502,999917878962151559),(503,70126147164364874680680500),(505,76473007717344430653481012),(507,9335043396577402855492),(509,74357830281905344559308966),(510,9076770979995400216723),(511,55529901105197),(514,6612318096553315727870111797805062),(518,8892371100951109099721),(519,9335137994714801250492),(520,3726625152293264719880),(522,1040455223410761881),(528,77380587521269539922215072),(531,11342651444),(532,224306412503116),(533,344403144364598480347998509032337054154776),(534,42540427911503349566603646146125758516),(535,626470505961023902905543352356),(539,8855477612803018834121),(544,1139537705760907317),(546,55531041890309),(549,4868332964281059952614886513688712),(552,563012082606973001),(554,66800826099900788803485832),(555,9445872508951267483836),(556,8892375605649576943782),(558,139103322054849),(560,8389271631),(563,4058707082415199346758),(565,486445391383535689),(566,12952453172),(567,13429734148748914237484),(569,139100905013300),(571,626466576952128180762808254664),(575,10133889074),(576,4612194985665198825513),(578,15906349181),(589,563003284902903825),(595,831929559901807477600748306448),(598,67103352950386161659199511),(604,76472860093845647872565441),(606,7382818854),(608,123709689569425),(609,77380587593332631518183569),(614,999887088206897294),(618,959370085729984564),(623,14351972260597132320786),(630,900812294114713622),(643,8855468541822558871569),(648,2072663),(649,302088200883787143912926838834),(652,77380144848943670346965168),(653,68723168157741),(655,999917878962077846),(658,1013428127551529110),(670,436899746289295377),(671,2535581003922877761965156278419502),(672,14363033684),(684,436895898267099168),(685,117661972824128),(686,12953264180),(687,14832787541),(688,563012082606972981),(689,76473450452709699157786676),(698,972895730905170073),(699,1567320846489067604),(702,33539064520726),(710,2535603291982183741980529763196974),(722,9445746396066469290144),(738,1040457422434017446),(739,76473450452700903064961188),(742,9335137992516717682876),(747,9445746394417134674080),(750,213861857525859),(760,70126220933327874010824743),(762,454914145603985449),(764,139103657705574),(765,9445746396616157954208),(766,1753173),(780,1112515566226948150),(781,3542202751401538994252),(785,55531042119757),(786,97926681115942210632744964),(787,47833453879318),(788,8892344074954493010124),(791,9445746397715736666272),(808,17593863954439),(811,37480832969673354212917292),(812,309518863323345474195762356268),(816,1085493419445952713),(820,77380144830927622167199917),(825,77380587498685013277876277),(829,62129319632937),(836,574473095154568256077478568134),(841,8855513641600037798089),(843,1031448024424554697),(858,9445746393866841956377),(859,12953509940),(881,490921499461754888),(885,139103255052384),(889,7584096335),(892,8523395679382079217814),(898,968384431072116881),(899,2515288692007837601090940994756649),(901,307042983687456034620703195180),(902,37782437136186119910039598),(908,70126220933327874010046517),(909,562979093835259945),(910,247722171512832004),(911,70126220901798828529885329),(912,138003206561942),(915,15053106167432971141196),(929,1085494518219399313),(933,213856219611140),(934,4169401057655868891161),(935,216055242866692),(936,1787951593732325385),(937,16846291047),(938,213858904293420),(939,32946623172764510001225752),(940,222652312633348),(941,3318039),(942,224851335888900),(943,70125999554385140944257157),(945,3252489),(946,3318025),(948,11878801468),(949,3219725),(950,10805780496),(952,1139543212245393585),(953,1044961022799651021),(954,1139528917520556215),(956,3252503),(958,1153060608666992819),(959,3350807),(960,68723839295520),(961,1819489987478298665),(962,3318043),(963,3350811),(967,3318049),(968,3350817),(970,3252517),(972,3350821),(973,1013430326977044532),(975,3252519),(976,3285287),(978,3350823),(979,216057927548972),(980,14646976032994075500562),(981,217707194990636),(982,508958989997170729),(983,222105241501740),(984,224854020571180),(988,3285297),(990,3350833),(991,213861052039244),(992,216060075294796),(993,220458121805900),(997,3350845),(998,508962287793840169),(1000,3800484196624749502471),(1001,3252549),(1002,495452588557656105),(1003,3318085),(1005,3187015),(1007,3252551),(1008,3285319),(1009,3318087),(1011,222657145061452),(1012,14942268070955837972498),(1013,217709342736460),(1014,6166129832889946322975906448220165),(1015,14757800630218742456338),(1016,15052948535398095282194),(1017,2535578529856593758007219196338201),(1018,117661972742198),(1019,3318097),(1020,218259904036963),(1021,224307217989731),(1022,216060880781411),(1023,8388993063),(1024,55529699713069),(1025,8191327264450965594153),(1026,414377900197355526),(1028,436889300391763993),(1029,3318109),(1034,3318111),(1035,14905424110857367175174),(1037,59380406329385),(1038,8892371098750474723463),(1039,959377234770149510),(1040,1040455223477985412),(1041,138542827675701),(1043,2213848004917117108228),(1044,37480279499791652702765088),(1045,309503447969474753250602401796),(1047,609136625549358438073316745351),(1048,3006759),(1049,2213848004917117394950),(1051,32946955209650388519141380),(1053,8560329705973257527462),(1057,626465670073305037901212909728),(1070,307038449625372706996845379616),(1071,37480722248663321169739820),(1094,8993669139),(1095,508967237811183693),(1097,1085494519158644788),(1098,4538331439929351585868),(1100,70126147164364328548868148),(1101,30239321432071),(1102,62129319895113),(1104,562985690569449504),(1105,56630956449865),(1106,37783101241479225107726340),(1107,463926289976598566),(1109,68723839246384),(1110,1139543212379906212),(1111,51132458672198),(1112,2535603291982220667003220691370042),(1113,3542202753600629358668),(1159,463924642991120452),(1161,1024094),(1163,563009333223923780),(1164,770131),(1165,4026982453),(1167,105559626096665),(1168,9445818456958974894273),(1169,563003285440045109),(1171,8188207207),(1172,40133852315653),(1173,1044962112981884953),(1174,9445872497398072647721),(1175,4361215774716056541024262223462453),(1177,6174711827),(1178,3691421718),(1179,77380144848943670346776751),(1180,8389361724),(1181,2515258979331090100191407926362156),(1182,549710667369788644338594611334),(1184,77379554463064067738771616),(1185,1134995625105686592),(1186,279807697290302658488111005712),(1187,12953575596),(1188,60480052568134),(1189,563012081533165641),(1190,98531513046213137300832328),(1191,9445746394417134698689),(1192,1085491219684466881),(1196,84116934934568),(1197,35187996295192),(1198,68726255534125),(1199,8523368657784919367833),(1200,8389509214),(1201,3691421732),(1202,9076811512942943682583),(1204,9445872513898734166068),(1205,309521886043722883689045409836),(1206,1024110),(1207,999917878962102407),(1208,9445818456958974992544),(1209,25993934493259411985842180),(1210,12953264168),(1211,10268180520),(1212,30240126607365),(1213,30239925592079),(1214,1013427027905683604),(1215,463918595274367001),(1216,9445872508951536042172),(1218,3320765255823988736044),(1220,990910129816936500),(1221,15905824860),(1222,37783101327077308130345006),(1224,62127776047141),(1225,454916893846347846),(1226,68727060570172),(1227,10268098600),(1228,8560262140434176327816),(1230,21442154643463),(1231,56631627382820),(1232,125351573757993),(1233,123709488152729),(1234,968380035039117478),(1235,76473450493253093336817872),(1237,9335137992517187469517),(1238,5704810547),(1239,7584145502),(1241,8043753310768959438996),(1243,62129320009798),(1245,77380144830940816776470673),(1246,1010196855121254340687550840876),(1247,7969898747490334834833),(1248,74357793388417197140459718),(1249,68727060865116),(1251,8523409190181364228249),(1253,15906611325),(1254,33854018585810625662386222),(1255,108307264643142),(1256,770099),(1257,6308683814),(1258,900803498021822473),(1259,2292135137996457148764911801876486),(1260,8302025743299115630788),(1261,76171182117838041390915780),(1262,139100905914420),(1264,1787959291387576345),(1265,68726255132717),(1266,53332153090118),(1267,9335097462319832735945),(1268,9335097462319832735908),(1269,3691421734),(1270,4612194960922965811241),(1271,563017030140936269),(1273,454892702644117542),(1274,3579051198604076458009),(1275,8389492828),(1276,6644473924),(1277,563012081197359145),(1278,454910296507981865),(1279,8412616123095850721344),(1280,8855464076159572877366),(1281,508960090381426720),(1282,436896997308817433),(1284,563012082606710825),(1285,9445746394409080692769),(1286,508960090515308561),(1287,8255144021),(1288,218254266122244),(1289,50583239565348),(1290,9445602263833211363488),(1292,360328106927661061),(1293,9076816018191838306482),(1294,328801260268757017),(1295,40135865606151),(1296,68725651284021),(1297,3394583758416736870425),(1298,10133700633),(1299,47832447107097),(1300,68727060684848),(1301,60480052191273),(1302,7969952822025367265413),(1303,126457260597391),(1305,508960089106333704),(1306,4169401049959085973529),(1307,563012080190791721),(1308,8254881845),(1309,56628540219439),(1310,37783064348007572846321705),(1311,67627213692996),(1313,563003285440069692),(1314,454910296977907782),(1316,563012082606768181),(1317,328793011515498503),(1318,1085494519158907076),(1319,30240126844950),(1320,8560320698775009263749),(1321,14295203927),(1322,968391031027605556),(1323,2089231806845254059076751081005060),(1324,3726571094801937383449),(1325,9076770979996205498463),(1326,851278742642139177),(1327,72846303883324159557943441),(1328,131945757810729),(1329,4787215711312250152694669764755508),(1330,999917329071923353),(1331,563017031214342189),(1332,113260906021007),(1333,68010194893611054185111712),(1334,972895731307806868),(1335,3800358072196287201305),(1336,117108257235078),(1337,328789163828887577),(1338,122609976590540),(1339,508946894765105169),(1340,40878629223165041525382561119007465478),(1341,67077793439838),(1342,8523409190731657134287),(1343,1040455223679312073),(1344,309521885379608566890307633196),(1345,900799093062967305),(1346,4990005140187314409279372042436633),(1347,77380144799408472895103136),(1348,131957435981998),(1349,4095641104608263618604),(1350,4612194978517903646793),(1351,62129319952454),(1352,8523368657784918974599),(1353,8560329707622524969126),(1355,563017029201076269),(1356,9445746394417134698656),(1357,77380144799408473029337248),(1358,563017031214735420),(1359,4990062091780815136696132941717512),(1360,508946894630821896),(1361,508946894631018513),(1362,1026944425064693846),(1363,11953940565911451246596),(1365,109408319979558),(1366,9076811516241478590614),(1368,3468393252709913182252),(1370,9076811514592278274198),(1371,68727060881502),(1372,32946549349750620708782124),(1373,4169324478868675223593),(1374,8449613206687674122437),(1375,8892371100950437871782),(1376,4575229430576752214092),(1377,72543445031919023911673904),(1378,77380144830941367941734591),(1379,69219305198682468769243342),(1380,62129655570480),(1381,29319956349332572229263364),(1383,56631627399206),(1384,1139540462862303355),(1385,9335043396576530505822),(1386,8781650092015966797969),(1388,8855391997672062066729),(1389,72846304040972138493051015),(1390,8855337958878606925848),(1391,14646962521644095184919),(1392,139104327958615),(1393,18611443501404090506708285361907638296),(1394,139101174472878),(1395,887265758219247657),(1396,9076838540037124833374),(1397,68725651234869),(1398,30226466255621554296102916),(1400,30528513243084474560856068),(1401,9298185943824139460677),(1402,50583642480708),(1403,250093509938992619872183500836),(1404,3557171245),(1406,33853944789817235360546820),(1407,62126769250321),(1408,77380144799411771899838671),(1409,8449622214436684669076),(1410,118211393167513),(1411,508929300297359377),(1412,1040453574210543748),(1413,12953264182),(1414,77380587593334830742864048),(1416,4169401060404647960601),(1418,3136320334185749331972),(1419,508960089106317320),(1420,247720521641435143),(1421,508960089911697440),(1422,83572884037685),(1423,9076766467046702309459),(1424,46733808074805),(1425,68725651243061),(1426,495449291566358576),(1428,62126769381408),(1429,1787959290313760772),(1430,29319882602904070756810756),(1431,508963389520142377),(1433,8187682863),(1434,794715),(1435,1837530776884428881),(1436,35737685041184),(1437,9445818456958974992577),(1438,155037179535383),(1439,15053052131384536842321),(1441,508929300431577105),(1442,2361457992901419450412),(1443,12819292332),(1444,563003834994483255),(1445,3173083187703512612868),(1446,8191327264457543008388),(1447,4169419077551936315397),(1448,141304224686144),(1449,8191327264457341583492),(1451,508942496047636512),(1452,549493036447866899),(1454,999917328870719671),(1455,37480722248671019093557292),(1456,59929558425677),(1457,1787969185918369801),(1458,56631425687559),(1459,8191327264458147291289),(1462,14905216937577322717223),(1463,463926291654434857),(1464,418877101442629640),(1465,5838921747),(1466,3691192339),(1468,53332421550148),(1469,53332421550112),(1470,51132995616845),(1471,4501460462632102674469),(1472,1080994217999442092),(1473,53329065615377),(1474,37782068178787746623897644),(1475,9335178530958864982098),(1476,3136297815087563980804),(1477,972895730300821599),(1478,901179),(1479,118207634522244),(1480,463924641380319239),(1481,8892402627247341117606),(1482,5132046386949029094871831582154940),(1483,69219305207690767401296032),(1484,56629546901545),(1485,4575211414528975290444),(1486,55531981676597),(1487,110511187443849),(1488,9445818439365111021713),(1491,4169419068205819101221),(1492,53330676416537),(1493,8254840870),(1494,30224768984008543076139012),(1495,118210855485512),(1496,328785314934104086),(1497,3726625152843020312601),(1498,15089684372816524361732),(1499,98531217821736868141146180),(1500,53332488609865),(1501,1040453574143418569),(1502,990910129817329812),(1503,62128715857967),(1504,8523395679932775022742),(1505,4219236426774196490002951008534662),(1506,40134926139417),(1507,1013431426824708302),(1509,62129655570512),(1511,51681408966688),(1512,9445818463005818880122),(1513,770107),(1516,33853465129440271045066768),(1517,436889297707253777),(1518,118209782145156),(1519,7969682573058819367045),(1520,6494042131851214160008),(1521,7584145446),(1522,3691388975),(1524,247727118711201797),(1525,33852284393686771224117264),(1526,4501496501875354517541),(1527,9298059801247560761369),(1528,68725651152941),(1529,8523395679932775022793),(1530,68725584339004),(1531,981902929958609095),(1532,3959873574),(1533,1062977070776754213),(1535,35737282355232),(1536,74357239914028594380767382),(1537,1071983720276877513),(1538,22542136057861),(1539,68726255427661),(1540,68725651284027),(1541,463926292661289037),(1542,55529028624425),(1543,59380540940324),(1544,3726656680789526233092),(1545,8389353559),(1546,463924644199129120),(1547,70126220946838673564442760),(1548,138553499295951),(1549,59380540940356),(1550,56631627014151),(1551,475422778704764485921533329460),(1552,55531578957860),(1553,990910129817288852),(1554,77380587633869974691758132),(1555,968378385771675814),(1556,12684107808),(1557,360328107062009881),(1558,67076719501344),(1560,436889300592959505),(1561,454889953395154949),(1562,1040449725718405270),(1563,972895727079120967),(1564,117107988676660),(1565,9445872508951535780027),(1567,9076798002144061317270),(1568,8389042221),(1569,1837521980522930254),(1571,67077793251375),(1572,8188076111),(1573,116556621946973),(1575,4612235519709502054408),(1576,222657614962764),(1577,217709812637772),(1578,1957982),(1579,8523364153085175996551),(1580,14967038156),(1581,968391028007673908),(1583,9076798001593969721415),(1584,9335065929424986906676),(1585,70126220933327874010955926),(1586,9297978721614351212598),(1587,76473782494107423842164788),(1588,486444291670548557),(1589,968391031362986036),(1591,116558232870965),(1592,563002736019947596),(1593,72846340893919642727358599),(1594,8560262142083443769477),(1595,8560320698774203703348),(1596,463901001410486308),(1597,684630166488514613),(1598,68724778934280),(1600,1787959290313637892),(1601,436892599463739424),(1602,463924644064911433),(1603,549493036985049138),(1604,46733271146501),(1605,1031386441974095889),(1606,32988905971753),(1607,13466573575556983988228),(1608,8214556646256115929675977248096260),(1609,62129319632918),(1610,56628540227631),(1612,2089231806845254059076751080964100),(1613,56631426162767),(1614,114912320364612),(1616,55531511914501),(1617,563017030878896181),(1618,1013431426489106636),(1619,33853944789819433645621292),(1620,436900845800595473),(1629,9445872513900143747292),(1630,55531511914569),(1632,1108009217821393049),(1633,8892375604549394137252),(1637,508960090515644448),(1638,508960090381033489),(1639,972895730502000735),(1645,508960090515800137),(1646,1085497268072390820),(1649,9076770979996407218326),(1650,62128715882575),(1651,37480832969667857997201445),(1653,1031445275377049801),(1654,1044962113653235767),(1656,508946894630887441),(1657,9445872506202488479932),(1658,5132046386948807711423298992128176),(1660,77380144799411771564171424),(1661,6376087637),(1664,68726054076466),(1665,990910679573217413),(1666,53330676228118),(1667,549493036112338997),(1670,77380144799411771899830473),(1671,76473450434700800018350225),(1674,441397847553171511),(1676,8781695141208057897161),(1678,75321446023236),(1684,9076770979996205965462),(1686,972894631594926228),(1687,53330676359185),(1690,68723839262773),(1691,131957436178606),(1692,9076838537839242788999),(1693,9335137996365948010660),(1698,8389402711),(1699,1139528917520589001),(1700,508960090515251217),(1705,1130525566757953671),(1706,9445872508951536099516),(1707,123709488177287),(1708,8389533799),(1715,123710025187532),(1717,508963389050380329),(1719,8781695141207319584934),(1720,77379554490087314971697305),(1722,1135039063399170237),(1723,508967236401635369),(1724,1040449724912705683),(1727,12684009522),(1729,7969961801733610045576),(1730,33852284393686771089858576),(1731,9076798003793396162710),(1732,1108005919353659542),(1734,72846340934460285912645768),(1736,130299711848496),(1739,9335137994716412084412),(1740,7932955736241568268438),(1743,1139548160517439581),(1744,30829748465705265861550086),(1749,1837528577726980174),(1751,88859848212345678522023942),(1752,138004280434854),(1756,123709689569481),(1759,67103426629303556386209934),(1761,8302034750497363517593),(1763,1764713253186938012756388855562244),(1764,9335137994716411928752),(1765,563017030409134125),(1776,70126147164364328548991125),(1778,88859848225856477404135430),(1780,9076798001593970114583),(1781,119860794851527),(1785,18777313057047181392524342728432074756),(1793,114905475432480),(1794,122609573044256),(1796,954875284611965093),(1797,9335137996365679403184),(1798,8523364151435908554902),(1799,1139534415213011092),(1800,463926291520200745),(1801,27203967239142594794635270),(1802,55528894382085),(1803,463893304023654407),(1805,77380587593332631719485585),(1806,77380144848951916751347888),(1808,9335137992517187502225),(1810,47833453633555),(1812,33539064520742),(1816,47832447000584),(1817,1031444175731146949),(1819,139103322218702),(1821,6644531285),(1825,508962289807368260),(1826,508962288800735305),(1828,88255274419397643854831620),(1829,88255274414892394825711620),(1833,53332421533776),(1834,62127776063527),(1835,1139534415213011140),(1836,307043285955912527111399260236),(1837,14757823148216879308818),(1838,563017029805154349),(1839,10256777044790389964818),(1841,1040455223477985427),(1844,8302034716959037333646),(1845,7382425622),(1846,252556090025577527100190015492),(1847,14499523692989178331142),(1848,3505273228957730586668),(1849,4027015221),(1854,30829305680793252013326340),(1857,68723436593188),(1858,21762140573662811898560516),(1859,17531416839961858464342022),(1860,391835709717291015),(1861,508967237542551600),(1862,7382769751),(1864,495452587550883862),(1866,56628540252207),(1867,999917878961954963),(1868,55528894382121),(1870,14161494171),(1871,67103352950413652806238343),(1872,3542193746401240399948),(1874,61026586763311),(1875,67077793480783),(1876,55531042127945),(1880,6107619350),(1881,13503521126143398363185),(1883,68727060570165),(1886,47832447229977),(1890,9076870068535266394247),(1891,391853303446970393),(1895,56628540252201),(1896,463901001410486280),(1898,37783101318059662709833774),(1901,68723436609589),(1902,1071984270166507591),(1908,14647264289761727758386),(1909,51682885427219),(1911,53332152868889),(1912,2662693),(1913,47833453879321),(1914,1139534415213011077),(1915,252558206272996199300352745478),(1917,56630687752233),(1918,55531914371117),(1919,1842007985816510510),(1920,240188478282967622498522669102),(1922,31131795439656287464644612),(1924,3800484189480675614761),(1925,30225285519868054475153412),(1926,68726725238869),(1928,14965727270),(1929,328789163828871193),(1932,8389492796),(1934,162179173105668),(1936,30240126918697),(1939,34156176249234388490338350),(1942,17531453733450004876681220),(1945,27204004159657834113449988),(1946,1567320846489067599),(1947,14647174208971610841094),(1948,277317913642401565425711497232),(1949,67077122302031),(1952,8302025743299115614368),(1953,68725584339012),(1954,563005484866117705),(1958,454917444138770437),(1960,436891499951816712),(1961,3726683708984293662752),(1963,18610672678221916912980718385530798089),(1965,68727060930641),(1966,29017540436006924584230928),(1967,8389091381),(1968,40134926082070),(1970,563017030879060045),(1972,62127776325680),(1973,360328106927792153),(1976,490945691066671136),(1977,62126769537065),(1978,68726725271643),(1979,68726724976693),(1981,62126769537069),(1982,68727060570157),(1983,62129789599789),(1984,4575224926977527496780),(1987,4575224926977527496773),(1989,4169401049959085973511),(1990,30829748429675369062522886),(1991,4575301489820795904048),(1992,563017031214809165),(1995,7584145478),(1996,508946893221715985),(1997,7584145467),(1999,1819516376227160096),(2001,4575224928076703613006),(2002,8523409194030192042134),(2003,67627347927078),(2005,4575080794195117850668),(2006,292766964819337257),(2008,508950742452011053),(2010,11207630901),(2013,47831507476487),(2015,1153060608063275196),(2016,62128782958640),(2017,37936372719621),(2020,52232909922372),(2021,132506252427473),(2022,8389255239),(2025,441403896880578610),(2027,68725315878991),(2028,76473450434700800018735264),(2030,67077793480751),(2031,30240126869509),(2036,76473450434699699231654041),(2037,727939572700690847966047551493),(2039,9482765964655509372982),(2040,68726725025851),(2042,441397847553171506),(2043,1085497268072390852),(2047,3800452667032264458284),(2048,499956188252135446),(2054,4575224925327924543566),(2058,279805279438555332391464910852),(2060,4169292959168036388889),(2061,1044962120431878238),(2062,9335137994714801275044),(2063,35737685041193),(2064,224306680922183),(2066,1157557610485874752),(2068,7584071727),(2072,7305658333200229924999),(2073,67074571862063),(2074,508966136890007593),(2075,1783487578738401321),(2076,13429788191944442880044),(2077,62129655373872),(2079,1035923583082487951),(2080,77380587593330983257538613),(2081,1157564208629153856),(2082,123314603001751481291939888),(2085,62129655119919),(2088,1085493418036633764),(2089,1008928926910283980),(2091,62129655259183),(2094,1044962114592628775),(2098,37782363340203724858834988),(2100,1040432131183337622),(2104,88255274473445787856863236),(2108,72846340961463739788607638),(2109,4575080794195117850661),(2114,1736791),(2120,4295295000),(2121,74357793388417197140197542),(2123,247613700556333182251805229060),(2127,10773348929249242054660),(2135,8892267488468502978696),(2140,35736879570961),(2141,19647295310230786880356356),(2149,1044962118283829335),(2151,4706086072897458949499553295024261),(2152,328789163828887559),(2155,74357719601440902302277839),(2156,40134322102289),(2157,40136536694801),(2160,508967235126427693),(2161,2069028632356399463574783756935207),(2162,29140413915141),(2163,83569393803297),(2166,1783455692431409196),(2177,10133889077),(2178,3557064723),(2180,3726535069854014488582),(2181,8191286718314249896081),(2185,139103053717710),(2186,1040442027123286151),(2196,53330676514841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690492 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b4191833b0411 0x6741c38393018a 0x10b4474842f0346 0x7b421881030966) (w 0x1084167887500d6 0xd5c0c683110b52 0x15040b5886711ae 0x31639f845d014a)) (q (w 0x12845838ba711d1 0x213456c85071546 0xda40ab438791da 0xe6c06684cd02ce) (w 0x3141c384c1015e 0xb3c21088750862 0x4040c685a903da 0x219c46b854106ae))) (q (q (w 0x294188845d0e7e 0x11d486b40c582d6 0xaa42e985f9019b 0x190c21888f70b56) (w 0x19b404f800711e6 0x33cc3228fbf08ba 0x14a416788750dae 0x1c04188818d1086)) (q (w 0x1cfc052858712d2 0x1c56188d8813f 0x251c1c9829904da 0x11744218529013e) (w 0x1c041888cf30c8a 0x63439f858712d2 0x1cfc0c68075014a 0x210a03ac0c5014a)))) (q (q (q (w 0x5640528311031a 0x2a6c218409f8e7e 0x162439f8159031a 0xe7443640c5813e) (w 0x20fc0f6c40b0a0e 0x275409f886510e2 0x11c443a851f0202 0x2944a782cf090e)) (q (w 0x169c22e816b00ea 0x5640628431048e 0x27e39f809f0b12 0x21c441f8add03d9) (w 0xb3a062c9d510ca 0x13407e41ed814a 0x55c734404d81be 0x33c5e1800b0082))) (q (q (w 0x33e64887ae8083 0x288c40281cd0855 0x17242b2816b014a 0x21d403a809f0b86) (w 0x117443e845b03da 0x3f62c485810862 0x10c42d4818d0841 0x3f44b487010622)) (q (w 0x3f62123c73f014a 0x29bc4434299831a 0x3146f484ec8553 0x6342e984b508e2) (w 0x1b8436b845d02d6 0x1cfc05280fd12d2 0x169c0f6887500ea 0x91c2d38299048e))))) (q (q (q (q (w 0x1d603a85fd01fa 0xe744b1890f0525 0x29615a85db1722 0x3163948b810e55) (w 0x3f6602875903dd 0x22e3f58bd90115 0x1184341859f08cd 0x7b600e8a6c82d7)) (q (w 0x2922123cff112d5 0xc1c43a4293868e 0x40c083874a8533 0x427c3c982ef06af) (w 0xe1e63288b886d3 0x309a210cc4b1115 0x894661442b968e 0xad41b442258862))) (q (q (w 0x10be70b80fc885b 0x112603a80251175 0x114e08b800300dd 0xdf41b38b330701) (w 0x5e424d80950852 0x6d443a40958dee 0x6d66bc800e82f3 0x275a03bc07710e9)) (q (w 0x293c2458aa70a1e 0x1d2c4158abb0f9e 0x31c0cf81a11b8e 0xd0c26d84dd056a) (w 0x3402063c91b12c6 0x68415a87ab0ff2 0xb643688efc88bb 0xdf2230d07b1f56)))) (q (q (q (w 0x92a233cbff1dfe 0x11a41b5424b854e 0x274423cc735054f 0x10e444a447b8d9a) (w 0x395439a849b9752 0xf4743827720ae 0x19345e5403d88c6 0x12c62b98c70895f)) (q (w 0x2b481f44bb8ad6 0x13468738882899b 0x1ce45c68d770079 0x19e444e8f9717c6) (w 0x132c263888910fa 0x3564443403d890e 0xf7c4428023098f 0x2fd425843df90fe))) (q (q (w 0x138e28589390963 0x329c272c4250b41 0x20543428683048e 0xd2415287351226) (w 0x142c37b84e30682 0x244c67d8c70848f 0x142c1238c07054b 0x14bc3188688848f)) (q (w 0x1fcc43e8baf0776 0x91c4438023110a 0x21fc1ef88890996 0xc1c43a850b06ca) (w 0xc2416084d121ce 0xf843458ad4848f 0xf5c4be84310b56 0x132c88a85351872)))))) (q (q (q (q (q (w 0x1cd412a8a7287bf 0x167c1c783790e1a 0x21f403583991226 0x439c0b8888907be) (w 0x1344036815b0582 0x8c442830710ea 0xc241238881110e 0x4bc48943df8dee)) (q (w 0x8c44283df0902 0x22041838875110e 0xd7460d412f848e 0x1c341c743df8ca6) (w 0x1cd448986850d06 0x1bdc1ef838f8dee 0xf3c19b838e87c3 0xf8444280e110fa))) (q (q (w 0x1b40978d591112 0x439c123888102b6 0x13340b640e18612 0x2262097c1351b32) (w 0x319c1dd86df0c82 0xd942d483071c42 0x91e1618b4701da 0x10c4057804d02cd)) (q (w 0x3b412385890b02 0x4bc5a38365026a 0x13616183070b52 0x8ec199800b0191) (w 0x2bc292804102ce 0x1d4c396400b8b52 0x10c42c486711c42 0x1342f083e90016)))) (q (q (q (w 0xdc44ee8229007a 0x18240978373168e 0xc1c0b882c305d2 0x16a409a86f10582) (w 0x1344070888b02fe 0x190c6d8403d8612 0x19c471083bb0e5a 0x318a020c5a90b12)) (q (w 0x21f4321806b07c6 0x16a443a8e210776 0x2a026c88502fe 0x1342c08431096a) (w 0x2d1c1b882fb0082 0x5fc1b2887f026a 0x222480c887c8017 0x71471b8e210776))) (q (q (w 0x27740058d990736 0xf4443802320d2 0x222c0bf81350b52 0x5c416182c101c2) (w 0xc24268830710ea 0x2d72005c30910b6 0x3d6c4fb403d8b52 0x5c424385d30aca)) (q (w 0x13667d85a08083 0x3262628637134d 0x1fd2070c73b08ad 0x2012076c8bb000e) (w 0x20dc235412f85ca 0x8a631e887482cf 0x54211dc55d10b5 0x30e443f4151859a))))) (q (q (q (q (w 0xb362d783ec848f 0xaba058c06d0161 0x14d44a042af8312 0xc1e29c8a2c85f7) (w 0x93a1b8c00d19e9 0x1a044c6424f84a2 0xa6e1a3829a86e7 0x40ca1c7c2370e15)) (q (w 0x1bc41c6439b8dee 0xc63928030871b 0x371a0b5c3d502d5 0x176c3e843bb833e) (w 0xa8e151887487ab 0x21d2155c2ab10e9 0x18ec43a43e18c72 0xfb6319887487d3))) (q (q (w 0x21d222bc63510e9 0xb3c43a430b8616 0xab61568874859f 0x21d214bc29710e9) (w 0x23443a4295852a 0x23e0478874811b 0x21d2041c08310e9 0x1cc43a407f80fe)) (q (w 0x1ee03d887480e7 0x21d2187c30f10e9 0x7ac43a41e583ca 0x7a60f4887483d7) (w 0x21d20d9c1b310e9 0x21c43a41b7836e 0x109e2138874810f 0x7d210bc21710e9)))) (q (q (q (w 0x7ec0fb41f583f6 0x6fe0fd81be83ef 0x190a18fc1fb063d 0x7ec320448183f6) (w 0x24e0fd8092899b 0xc72190c1fb0641 0x7ec18c431d83f6 0xc6615d8ae283f7)) (q (w 0x138e1a586e31e31 0x1072275c1790c05 0x1cd2276c533011e 0xbc46444fb8d0a) (w 0x13aa27ec8cf118e 0x278c6c2450787c2 0x3f2284c20b040e 0x2ccc02540fd9d12))) (q (q (w 0xaec12a847a8097 0x1cd46e582ef05e6 0x4c16c447b8dee 0xfb410b450d827e) (w 0x1b4c84b453983d2 0x13dc21d83aa8a83 0x15462628c168a97 0x59a2a9cc1d1339)) (q (w 0x24cc3ac4555879a 0x16fc2cd8c428aaf 0x311c4c2457b8b82 0x1bdc2b8859b0b66) (w 0x161634189488b03 0xa5e1518297044d 0x44c3c980030359 0xcfc1a2875b0eaa))))))) (q (q (q (q (q (q (w 0x75c16b82d90522 0x75e15a82ed05de 0x16260a581fb011d 0x17ea2c7c4e113b1) (w 0x24a2c9c5b11286 0x28c2fc4093803a 0xd147bd45978a16 0x172601288608b87)) (q (w 0x1a4c23a882f04d1 0x1bb4601862d0bbe 0xe4736426987ca 0x77409f82b91e0a) (w 0x296403581a11d32 0xdc01d813e8b97 0x17861a382f08077 0x4c42ef81b714a1))) (q (q (w 0x17ce1e08a6c836f 0x7ca0dfc315037d 0x3e5a0f9c3b10c6e 0x9a218ac9af186e) (w 0xf0452a43b19af2 0x52c0fd80f28bef 0x17f612a8f8c8bf7 0x18160e78f111005)) (q (w 0x85c06582410385 0x31cc1568049009e 0x7b2004c0090992 0xcbc4b640498042) (w 0x32e4ca82be809f 0xeea0e1c01912c5 0x7b64b1891b0686 0x90628b84630a29)))) (q (q (q (w 0x5f21ddcbf90f05 0x2a4a0bec7a70f16 0x5f228ac1e90262 0x14413417d8682) (w 0x1bdc54587348a2f 0x19540d385ee8c2f 0x11c623885188c3b 0x339a28cce1d0a4d)) (q (w 0x176c235899f121e 0x18ce1cf8bac88d7 0xfea238c4710a31 0x1ca21fdc3ed03ca) (w 0x382c70445198622 0x1b7c14b85ff1a76 0x197c4c08cbb0662 0x169c580433187c2))) (q (q (w 0x1d401288b68c6b 0x1d401288b88c73 0xe54590463b9192 0x18f64c09041067a) (w 0xc431fcd551a75 0x962320c3e102f2 0x181a321c65f0046 0x174a332c3e102f2)) (q (w 0x34b4652444d889a 0x199e29b8d708ba7 0x199c54386290ba1 0x359a314c5370322) (w 0x18a454385a58b4a 0x33720c8c1910a6e 0x36e2314c1b30cc6 0x14d42ea85d10afe))))) (q (q (q (q (w 0x19b40d986008aff 0x1dc041800e8ccf 0x20e3ac8f9e80ef 0x59a335c6d120e1) (w 0x176c1ce8445121e 0x59e15a8c9503ae 0x102a336c22d1f61 0x13dc00984d707ce)) (q (w 0x19be0e1896309f2 0x295a041cb750105 0x15247e9467d9672 0x1a4e0b88d828a93) (w 0x10b22e4c5c910e5 0x17455046ad8cde 0x70c4bc8b1680bb 0xff61fe800e8d5f))) (q (q (w 0x246a35ccadf0279 0x36e41ad46bb9046 0x3d7c653829a8d7b 0xf541ec8dae8db7) (w 0xe8c72146e38bb6 0x1c2e1ca84f88e07 0x1c3e322870d8c0e 0x258c7af834b1e15)) (q (w 0x135c1f347239236 0x6d21f3cea909f2 0xf9422b84ed0772 0x40521dcc5c503d6) (w 0xb223a9c6af093a 0x391458a848b08fe 0x2bcc48384f71c2a 0x1ab2164c8e3056a)))) (q (q (q (w 0x238c50f82c90bc6 0x245a164c873121a 0x18043018645072a 0x3a23fc5df02f2) (w 0x11fa03dc07b010e 0x4cc818447f8262 0x4ce1f881eb00e6 0x35d2356cb731421)) (q (w 0x7448684767889e 0xb645fd84f883a3 0x1f3e1e98f8a8edf 0x258a0fbc26103ed) (w 0x1bec0e047d183fe 0x2bac3d541c18686 0xcea37dc9331422 0xcee5398f610206))) (q (q (w 0x3d8453981031055 0x1fcc59590368fe7 0x18b44f347f39ec2 0x40ec252482b8bbe) (w 0x19746478b78894b 0x1a9c246823716be 0x2d5a32ec6a91d16 0xb1450d482f8016)) (q (w 0x1aa4240905c9073 0x12846458a731856 0x2f1443e4287850e 0x20f60918bde8903) (w 0x122c20484651aed 0x11c0fb484380d6 0x7de18b8208808f 0xc5e4f68349105d)))))) (q (q (q (q (q (w 0x20be51b800b0701 0x2182422c3ab09ed 0x1c5a430c8b50aba 0x11be2b78a4308de) (w 0x1c4238bc2b50e35 0x26f238ac715046e 0x5342e084a70912 0x1fdc412846f06f2)) (q (w 0x30243d787550f62 0x40c682414d8ade 0x9bc0a6446f8eb2 0x5362b78bf10506) (w 0x1c7a253cc810f55 0xcf412d471b8992 0x162c280844f1236 0x325433e8d0484b7))) (q (q (w 0xcfc5f48177056a 0x3d5a2c5c91b02ee 0x1fc007467d80ce 0x5d486c407380e6) (w 0x27ac172875280ff 0x14b408e471f96ea 0x217642e85c090eb 0x293a43bcd3510f5)) (q (w 0xe447bb48919656 0x2c5e2421b8436 0x14b407b8d2c912f 0xd1c43d489989c2) (w 0x111c63d8502913f 0x30d420e8417010e 0xebc29584e107ca 0x156417c887a810f)))) (q (q (q (w 0x105e665887f075f 0x26dc02e83d30aa9 0x3dfc72c828b073a 0x1ef433c822f1d16) (w 0x12742ac8c43110e 0x105c1bb859b10fe 0x105e24e8ccb0b82 0x21fc6658975075d)) (q (w 0x3bfa20ec85b1112 0x111e1be8381049e 0x246c754839f0181 0x21f2454cbb712c6) (w 0x2bc4724441d883a 0x5402b866d16c6 0x50c1358c530f32 0x166c24e8b1b0af6))) (q (q (w 0x304882457b9996 0x314c578879516c6 0x30602b80150b36 0x16fc24484011711) (w 0x243e18588788803 0xbe462988c71656 0x37cc2df491191c2 0x540198911141a)) (q (w 0x4f458d8b7b0286 0x10c2488c8d711c2 0x147c37683eb1b0e 0x312c2c88547082e) (w 0x4f40808a031996 0x4e42a189111112 0x84a20ec5b1083a 0x22a458549118c1a))))) (q (q (q (q (w 0x17041d784f110b6 0x142c24e8609176e 0x105c43f8ccb0b36 0x165462587950fbe) (w 0x127466585c118a6 0xebe20e84331112 0xebc285857b10fd 0x12a1d7c87d1112)) (q (w 0xe0413a90710d9a 0xcfc148839f073a 0x111c59c837d176e 0x9d62ac8b7b0852) (w 0x397c172891103b5 0x87437f8e29171a 0x258c48d8231069e 0x6b45094417856a))) (q (q (w 0x2ac220eccbd1672 0x16fc2448b39179e 0x246a223c55916f6 0x12a244c96320f6) (w 0x9aa025c781012a 0x50c2ac850b0182 0x2c2c42d40958802 0x9d4625887b082e)) (q (w 0x1e8c3cb869b0b82 0x1f0c3bd87e70f92 0x314c3ef85950b36 0x1e5c20e40c18ab2) (w 0x201400085950fce 0x16cc848859b0ab2 0x3061d7850b0182 0x30606084472121)))) (q (q (q (w 0x18402b85590129 0x21f443f80c10286 0xde46c8872e812b 0x3bdc48d40c1867a) (w 0xe439c81671d4a 0xad4177896313d6 0x3a9439c416797a6 0x1d3a13ac48904d7)) (q (w 0x397c3bb84f90386 0xebe49982b505ca 0x261433689d105ad 0x2efc5e9856d0ace) (w 0xe7c1ce842c8803 0x16e4177813b0816 0x32f43194417856a 0x9d220ec93309f2))) (q (q (w 0x9d62da856f17a6 0x1d4a319c5c31f19 0xcfc195892701aa 0xbbc4f580390dfe) (w 0x17a45db40d5856a 0x1b5416c87e30ff6 0x76c06c87a30f4a 0x1bfc5c686790ea6)) (q (w 0x1c7a3a9ce55056a 0x13423bdcb8d0cf2 0x2544ad85b1132e 0x1e94487891e8f4b) (w 0x16d41d747a5812a 0x142c0bb887d02ce 0x1e9413a87a5012a 0x142c3d283af012a)))))))) (q (q (q (q (q (q (q (w 0x287c118841c82cf 0x246c16c887d082e 0x2543d282b502ce 0x9c303409590fe) (w 0x59e33181b30496 0x10cc1e680631711 0xe541e184030816 0x6ce30085ff005a)) (q (w 0x102c1cb8b8d10bd 0x6cc2ec86130402 0x3a2c0dd8f7f0c8a 0x178c3e7867903e2) (w 0x22c454641b3893a 0x28f4125c6f7093a 0x15bc0e089f71772 0x105e5c68faa8383))) (q (q (w 0x222a0d9c7090365 0x133444381b30382 0x6ce04a887d1112 0x221c43e8f091109) (w 0x6ea0d9c0950366 0xa1454f441d95a6 0x19dc3c4805902f6 0x165472c87bf100a)) (q (w 0x2ee42e085bb05ee 0x5ee24e85df0bc6 0x5ec2b3856d0e0d 0x127481a8d770cfe) (w 0x2f120bdcc8b0bc6 0x7040bd82f7923e 0x3eaa0bdc6ed10f6 0x2efc5e982d70332)))) (q (q (q (w 0x2d2c2c882b9220a 0xf2401d839f0a3e 0x3d8451a8f6b026a 0xddc186854310b6) (w 0x70443c85b102f6 0x25428581b3093a 0x21f444480950752 0x16d42338c4282f7)) (q (w 0x407c54541b38b36 0x2f4c39c856d0ace 0xde40e841c18366 0xea62e08313100a) (w 0x124c2db84670851 0xea65dc83a90b2a 0x1f9c3c181d11009 0x2f4c2dd8493166a))) (q (q (w 0xea60e08bb90752 0x36a233c1a100f9 0x1b348688e13022a 0x24645db898504aa) (w 0x53c80f87390e6e 0x1e1c3bf87830fba 0x159c62187e70f82 0x111c2dc8bd30ada)) (q (w 0x53c15044cd8366 0x1d6c3c28a11022a 0x1eac1cf84f100b2 0x1a1c20184090f5e) (w 0x133480f873908ca 0x6cc2238bd30b72 0x6641a740598ace 0x16208ac2d705b2))))) (q (q (q (q (w 0x18f202cc1c11012 0x221402c887b0e7a 0x2542b2842113fa 0x3fda02cc17b0a16) (w 0x197c1d488870e16 0x119c491888b110a 0x53e04a805902f6 0x222c44285c710f5)) (q (w 0x28f41ca8197067a 0x53c27c8a130626 0x1a6c02c84671772 0x16643e809502f6) (w 0xe0481085b90811 0x3eb40ff81fd1dfe 0x3c844f581b312c6 0x11945af414f8ada))) (q (q (w 0x7f45198e8b0d56 0x12243368e2903fe 0x127455d891b12c6 0xb9458a851282f7) (w 0x9d437f8c2d1d9e 0x15bc7ef82b50912 0x706790856d0ace 0x13e467d839702f5)) (q (w 0x5ee24e85bb08ce 0x5ec4fb8aeb0495 0x30340e0417b9772 0x3eb417290ba8383) (w 0x53c0e041fd9e42 0x22220a7c09500b2 0x3f7c49981fd02f6 0x53c5dc812e82f7)))) (q (q (q (w 0x3a2a02cc87d00b2 0x45a097c68104e6 0x1a0c39c414f96ca 0x1dcc21841c18b36) (w 0x1b1c35f86df0d1e 0x946128836a8497 0x2af213ac1310c01 0x197c10842a18b5e)) (q (w 0x2e521d4c5df0c56 0x440c18a44478c62 0x56431a843088cb 0x2352233c73b1356) (w 0x92a266c8cd0ade 0x2f82125ccbb0cbe 0x15bc4764295852a 0xd2c64644f1921a))) (q (q (w 0xdbe1b783928a27 0x3a125c7010495 0x13843768d39036e 0x171e3768d388b77) (w 0x17fe2d185a7158d 0x16821cfc39f1431 0x1d044b84607879a 0x112e056844a8c6b)) (q (w 0x95e4bd8e5504ad 0x198e1a1834b0f55 0x20e49a81070105 0x1a1e5d0836d0639) (w 0x1c4426b83970721 0x10c2380c4f509f2 0x439457e47079b12 0x13d427c87110da6)))))) (q (q (q (q (q (w 0x11c6cc470b941e 0x11e5178b5d0dd2 0x149629785251801 0x14a42c385ff08cd) (w 0x382c5fb83708ee7 0xdc6297873b02b2 0x5b2344c0ef0d11 0x61c6df8047808e)) (q (w 0x3a5c3788129156a 0x1e166e18a2f0a62 0x7cc8288085037d 0xd0c76a40858c6e) (w 0x2dd41388c98837f 0x4d402341f3856a 0x72c1278208808f 0x1e9665e88e68f13))) (q (q (w 0x169e2d38bc70bfd 0x268c54c85d71bd5 0x2cdc25745d7830e 0x23022ffc59518a2) (w 0x9d23e0c8fd06ca 0x4c431042758bbe 0x41e23e7c5df03d2 0x19b47d548a983d2)) (q (w 0x244637e87e69163 0x166c2c681bf1235 0x3a5424e84af0b2a 0x7e20dfcab70dee) (w 0x34ea0fcc217215e 0x32ea257ccbb0dbe 0x2b4113424b8496 0x4b40a8818902da)))) (q (q (q (w 0x251c61885bb10ae 0x180c33383950542 0x23dc46981310bbe 0xb640cb871f1212) (w 0x1c7c48640ad856a 0x396c48c40ad815a 0x1fe400186d502a3 0x3af43d5821f0e46)) (q (w 0xad437b80dd0a36 0x3af4056834309de 0x2b438f8904815b 0x76c71440ad9106) (w 0x1d3c1a7879d043a 0xbbc1ab81030f8a 0x3e3444843578462 0xd0c06e86630b1b))) (q (q (w 0x385411883570dee 0x16ee15a8a1f05b2 0x16343d540ad815a 0xad475282568b1b) (w 0x15a475387e684af 0x270c32387af0ae2 0x216a2b4c6f70686 0x23da056c91b015a)) (q (w 0xfe404a8ebd0e3e 0x164448c471f815a 0x440e18b0909ee 0x246c2dd88f1085a) (w 0x1c7c47388fd00da 0x1c7e1fc80ad0a86 0x219c036805910d1 0xfe4056871f10d6))))) (q (q (q (q (w 0x1c7e1728f8c815b 0x5dc4f5838117ca 0x5dc1be8345067e 0x39542a782fc8f8b) (w 0x3e341d28be504d6 0xb942e182d7067e 0x23fc75e82fd93d6 0x18ca2a7c2b50f8a)) (q (w 0x3544f5825705ca 0x153c438886b093a 0x1dec45840ad815a 0xad464a81bf093a) (w 0x2cac7a88c5281ab 0x246c06a8888837f 0x325424440d58b16 0x153e33c8b8d056a))) (q (q (w 0x220a2e1c22d21c1 0x2ada056c0ad01aa 0x2b442d40d58bfe 0x102401d8116815b) (w 0x27445b18599027e 0x1de424e82d70572 0x18ce14590448bff 0x1aaa2ffc5ff0f55)) (q (w 0x2d2c2f58bdb0516 0x1f743da849d176e 0xc2c46a477b8e9e 0x1f762cb87c5918a) (w 0x177436a8e5309bd 0x17fa2eec1ad0f26 0x166c39945ff9ce6 0x28e462348578cfe)))) (q (q (q (w 0x1f3a448c49d0bfe 0x221443c86ef8dde 0xc2c45d47cf910e 0x192c2f748b19196) (w 0x264416a86d10f9e 0x12744488f7f0cee 0xf743ed879285ab 0x217403088af035a)) (q (w 0x17be24e81431406 0x192e0308019162d 0x1edc0ba8633176d 0x1e643ca85ef0fb6) (w 0x17740d680050f26 0xfe4458809509de 0x192c33f8681093a 0x1ef43f245dd85b2))) (q (q (w 0x264c35583dd0516 0x15ec86c885d0c92 0xf7633f8681093a 0x4fc58b80d916fd) (w 0xa2c5d38bb68af7 0x1f9c3f587bb0fbe 0x15ec09d80db1c8a 0x12743bd83dd02ea)) (q (w 0xb64325867f0d02 0x15c01d840881b7 0x2cd406d85dc87bb 0x3eac37f8325064e) (w 0xf7416a866d0fba 0x2eda06dc681093a 0x1f7c59a8d451502 0x36c37b83430cc6))))))) (q (q (q (q (q (q (w 0xb5433686810cfe 0x1f6c5db40db893a 0x2d7c0d6843d0f26 0x223c2f58214864b) (w 0x1b3416c864b064a 0x2efc62385950b36 0x127433687dd1f56 0x36c4b68b8d0376)) (q (w 0x36e056888905aa 0x166c3f1843b176d 0x1d346658f9f05f2 0x8560bb849d1622) (w 0xb56654859102b9 0x36e06d82151111 0x8561e980570811 0x19e47bf822f0bfd))) (q (q (w 0x35647d54325893a 0x8bc7bf8325171a 0xc96444849d0cf2 0x332c0dd843f05f1) (w 0x22240bb86791622 0x220c05680db064a 0x6fc66540ad90b6 0x79a06dc06b1762)) (q (w 0x16d40bd887f09c2 0x28d41e4806b0b22 0x12220bdc6af01b6 0x221c376817b17a6) (w 0x222c2888881025e 0xd0c3f9417b815a 0x2b4357817b1236 0x12745428cca82f7)))) (q (q (q (w 0x5ee0bd8878837f 0x79e09a82d316b9 0xb4e1c5844b15c9 0xb4c20e867f1581) (w 0x13bc6118b1d0126 0x5d44208171072a 0x10ec2b283f9178a 0x24e0358b1719b6)) (q (w 0x24c169c05910fd 0xf240f385910b5e 0x3eaa049c3f9146a 0x24c44041e797a6) (w 0x5ec056888b0b2e 0x16547af89848127 0x27ec6278fcd1226 0x127451a80930dee))) (q (q (w 0x21ec056812f00d6 0x24e05688091112 0x336c20086fd1735 0x28d41e6849d14f6) (w 0x2c5c33c81bb087a 0x2e344c2412f80d6 0x3dfc21e812f0b2a 0x7c458b86790376)) (q (w 0x28d41e6806b093a 0x222405680931ab2 0xd1c0a340939106 0x1e9c3c581811086) (w 0xe946278a671ebe 0x216a056c06b0dee 0x191c44240938126 0x51e2fc890a825f))))) (q (q (q (q (w 0x24a20bdc2491115 0x2ab20f8c003022e 0x242c37685a9144a 0x1862124c529013e) (w 0x289467143258dda 0xc2c46243278a52 0x100c1ca8e570717 0x92419283270792)) (q (w 0x3d041eb8bc68493 0x242c42c8a7d0326 0x27e2708529013e 0x27c19289650279) (w 0x14a412484870942 0x2fa4041409f89c2 0xfc4446408390f6 0x15c03087c11696))) (q (q (w 0x16c477a8143027a 0x20c19283270186 0x20e04f84ef0b62 0xe54205813b1269) (w 0x27e049888b1cae 0x100c1e485a903b1 0xc940618e57072a 0x24c27785b1013e)) (q (w 0x222c2c38f40813f 0x5c4049809f090e 0x246a041c0930106 0x18ec337842d0b76) (w 0x1bb42d482c8813f 0xfe404f890b11de 0x9443c409f8126 0x27c43d838b0327)))) (q (q (q (w 0x122c578409f8126 0x27ac5ce87031caa 0x287c1a2858d06d2 0x9c415a891b0cde) (w 0x842124c87903b3 0x177c09886a50c8a 0xe743e788850cee 0xf2401e42c9910e)) (q (w 0xb2427b840309a6 0x1f3a01ec24903b2 0xe741f3424998aa 0x122c24a861b0492) (w 0x16c443f81d9007a 0x22040498083013e 0x21ec012831c807b 0x112446540838126))) (q (q (w 0x20e041803c813f 0x287408083c919c5 0x14a472b8395027e 0x3e3c81441d980d6) (w 0xe419d88051b42 0x16c443f8f6104e2 0x67c0cc8a731086 0x76201cc2851e26)) (q (w 0x40c0fe41d98dda 0x76444041fd926a 0xf404188870072 0x163201cc88b0126) (w 0x292c5f480dd1ebe 0x21e201ec6f714ce 0x1740c0408386ca 0x1ebc2c6878f0386)))))) (q (q (q (q (q (w 0x37428d8f5f143e 0x21ea02ec12b0dee 0xe401e8249921e 0x1bea01ec0391d6e) (w 0x311c1ee8fcd20ca 0x299c2508a77073e 0x243a164cf5f0dee 0x16c401e887b00ba)) (q (w 0xe409580390126 0x1767af84a6807b 0x299c04182b521ca 0x24c03586f7074a) (w 0x2b2193c039007a 0x24c2d8887f0592 0xf401c8bc5064e 0x22544d740399102))) (q (q (w 0x8bc1d2848b092a 0x15c0308826807b 0x8cc16d40ad8286 0x19e4119c5c315f2) (w 0xc9e31d88ee8593 0xcee7398f0b05b5 0x105c16b86cd0e69 0x3e5c37e860686d3)) (q (w 0x184a1c5c6790e6a 0xe2a07dc61101f6 0x2e3439c87af102a 0x8cc2d8803d0cf2) (w 0xe601c80930cf2 0xb5c36882b701f5 0x27c47c403d882e 0x6b60f881ac813f)))) (q (q (q (w 0x222a0f8c4171065 0xe2e01c82338b2e 0xf5e3cf8feb1421 0xe2e01c889d0715) (w 0x9221eec30b10f5 0x100675b83e79d7a 0x40dc0c08f9914e5 0x40dc455878d0f56)) (q (w 0x3eec09f810507ae 0x1ac5e285131d8e 0x35647af85b10802 0xe601c80930716) (w 0x191444382751109 0x1b340cb8a9d0e26 0x24e44f82d705b6 0x22221c5c6cb1d51))) (q (q (w 0x171c00740398072 0x244c153896c8803 0xcdc62086168813 0x11267af83cf1146) (w 0x112e2e4807510e5 0x101a01cc03910b5 0x4c36a82ef0a1e 0xad439187f90386)) (q (w 0x128648d866312c6 0xa3217ec2b505f9 0xa363788ef517ba 0x258c7af80c708b9) (w 0x23ea063cf210e2e 0x5d470a8901115a 0xad4033814306ae 0x258c0cb8a1f1236))))) (q (q (q (q (w 0x160c0548e1a88bb 0x6245d08375128e 0x127c16a40a98e7a 0x138437682d582ea) (w 0xdd603388811106 0x2b941c281e514bd 0xaac39e84c30152 0xdd4420888b07da)) (q (w 0x1172054c039110e 0xcb444141e5a1b6 0x23d2054c0a910f6 0x23921bac8fd012a) (w 0x213a1c2c8e7012a 0x23ca22ec851012a 0x2542dd88f9115a 0x1594059449f87f2))) (q (q (w 0x2e8447d89470f4a 0x127c4809043115a 0xfe41ba803906ee 0x65c22e831b067a) (w 0xdd448d896303ca 0x21e401c83f90152 0x1d0459d88808153 0xe42e6888a8167)) (q (w 0xdd60bf88f883cb 0xdd415a8d7f03c9 0x14c1f141e58152 0x714483821718c6) (w 0xbbc4f581670202 0xcf40cb8393128e 0x250c48d89630b52 0x1d0415580e9064e)))) (q (q (q (w 0xad42d883f906ee 0x794443831b07da 0x21e4054803906ea 0x14e415188a88153) (w 0x2d2c8828167832e 0x14c02b80610202 0xfb41748143027a 0x221c1ee888302ee)) (q (w 0x221202bc0a90072 0xcc439d887f0ce6 0x116471b83f90e76 0x222c01c83ed03d2) (w 0x2a402b888706ca 0xac419840579102 0x7a486540618e76 0x15e11980568153))) (q (q (w 0x28740e283c9157d 0x3fdc0cb8395040e 0x796035865f115a 0xefa18ec31d00ad) (w 0x441452c806b180a 0x297434343318342 0x247c39e8841134a 0x29640e2833102ea)) (q (w 0xba401c81e5110a 0x221c02b831d1106 0x27f443f431d9102 0x22040ec81e5110a) (w 0x15c01c8887063a 0x3c6202bc2331116 0x82218ec34b0caa 0xcc637b8b330ffe))))))))) (q (q (q (q (q (q (q (q (w 0xcc42718f5f0811 0xe402b869b00d6 0xd2e7c689ea8663 0x21ec3a0811112e1) (w 0x287c1a541118b62 0x1bdc06e851b1ebe 0xd2e1ee887900ae 0x2d8c884803b080d)) (q (w 0x1eac65382b90bd6 0xe6c62082d705b6 0x24e437b8ca3087e 0x4ac1a54375868e) (w 0x21e202bc33100ae 0x351444143319a6a 0xdd67af83748697 0x1a62033c06705a9))) (q (q (w 0x1b1c23a91130496 0x92e1f0865f0d7e 0x2dd459a8f331a29 0x122416b81dd05ab) (w 0x22142ed8b91056a 0x1824445873d0496 0xaac27782b5192a 0xe41fc809510f6)) (q (w 0x776441888100ae 0x922125c3e10c7d 0x2b141c941dd83ba 0x246c483833d07c2) (w 0x2cc4a188ef014a 0x40942d8860901d2 0x64c44540a58556 0x77402b8039014a)))) (q (q (q (w 0x2ce2c38466814b 0x29443d41938a52 0x16e465389f6814b 0x70c70a840b0926) (w 0x1ae449a8b2b0276 0x146c15a8c950f56 0x182c2a441dd9db6 0x329c7ba89f712c2)) (q (w 0x102c1e684970fce 0x6040e18e15080e 0x1e3c35c8b2b0276 0x3d7c3d787ab126a) (w 0x77428d82b5192a 0x194c10a81ac83bb 0x55462889f70926 0x1d6c3ca896d1226))) (q (q (w 0x31047af87af0f56 0x2d8c0a7813e82ab 0x13ec3d787ab0eb6 0x53e88282d90da2) (w 0x1bdc0a784fb02a9 0x3d7c01c869b03ba 0x220c05280571882 0x19147e58bd0829f)) (q (w 0x1a0c2d085451eea 0x1ebc4b68913102a 0x1d0414f85b10dee 0x53c1558c411ebe) (w 0x29605280570072 0x244c40a86830099 0x21ea026c7af12da 0x139439c40a5814a))))) (q (q (q (q (w 0xf3430784a9029f 0x2d8c0e1840b080e 0x1eac64c87f7102a 0x8c419f82910b16) (w 0x258c48d89eb16ea 0x55686d82b5192a 0x1e9c3da828f1751 0x7761278ba8835b)) (q (w 0x436c056833f0359 0x2b60ee81771672 0x460e866b16c9 0x1e545b1813f022e) (w 0x220c2e6887e835b 0x37942aa82158186 0xae428b9071067a 0x1e7c0d68003000a))) (q (q (w 0x1ebc3d5875b0f2a 0x6b605280570072 0xcf4642900d0429 0xdec36486cb0dfa) (w 0x1a1412787390e6a 0xe434d80ad02aa 0x5540d680a500ae 0x9c401c869b015a)) (q (w 0x6b64408057014a 0xb0444585a91c41 0x21fc27a8565042b 0x29401c88830106) (w 0x2ce444082d70da6 0x2b40aa81ad068a 0xe434d8057014a 0xe434d80a506ea)))) (q (q (q (w 0x2b607688c4814b 0x294058c4490161 0x2be47d540a580ae 0x3c4c16d82b7049e) (w 0x2f140bb819f21ca 0x3eac3058ff481db 0xb5c0cc8155882e 0x2d2c15c910501b2)) (q (w 0x1e24767813f01da 0xf4c5e2817700d6 0x824307896c81db 0x3b47af851317d6) (w 0x5dc03f806b0f12 0x2f4c5f540ed978a 0x79c41941ad83a2 0x2be478941ad835a))) (q (q (w 0x244c0d641e78332 0x5dc0768c2b0b6e 0x1e240f38bc500fe 0x1bf42d0407f80d6) (w 0x43940e4815481db 0x20cc09f8fab056e 0x1ac3c481e707a6 0x3b439a41559d9e)) (q (w 0x2054539860f0e72 0x20cc0aa829106f2 0x79c5e283d3079a 0x3b603f806b0f12) (w 0x20cc16b86d116c9 0x60405f820882ab 0x1f6436a87910c1a 0x186c4598aa70a9a)))))) (q (q (q (q (q (w 0xadc1948bd321ca 0x2f1420b8fab0d06 0x1e240aa807f0b96 0x1ac09f81e71d9e) (w 0x3b450e8c2b086a 0x12a479a8932835b 0x7447e18a110c4a 0x1eac3eb87f71016)) (q (w 0x436c138829106f2 0x30ac50e8435035a 0x1fc2e58bc501da 0x79c767878902aa) (w 0x3dd2076c06b027e 0x1a0c2d08425194e 0x1ebc39b8735102a 0x55407683430dee))) (q (q (w 0x3b3c3c485cb00fe 0x1a6c0f3806b027e 0x11e2d4804680ff 0x29402b807f0071) (w 0xe642d80570162 0x15e48d823112c5 0x1fe1a2816306f5 0x6a43d582e50d59)) (q (w 0x3744b18f5f0942 0x1c8412d40a58dee 0x13843b9852908ee 0x3b62ed861c8163) (w 0x55637b8a9713c9 0x1bdc59987ff13e5 0x1a43c4898482c7 0x6b619b808b0436)))) (q (q (q (w 0x6b40d08e830c2d 0x228c0b583371a8a 0x22a0d6c3cf00da 0x3b4271815500d2) (w 0x228c0b58337035a 0x22fa034c3cf00da 0x22dc46088bb1806 0x215460188528117)) (q (w 0x246a076c84b109e 0x2cd459b41559f56 0x31446a4828b0d56 0x1ed43d887af10be) (w 0x36ac66641ad8f4e 0x7264a287390d4a 0x7240e8c6770f9d 0x108c24c8fab1236))) (q (q (w 0x34520d6c7b1035a 0x16d43fe84f90fd2 0x2fa40e1879d0f46 0x27ac1728e7d03b6) (w 0x2f4c48d859516ea 0x39cc0e884168393 0x1aaa0d6c1ad0392 0x241a0f3c85f094a)) (q (w 0x1cd210dc8fb004a 0xa2c24889850dfa 0x1ed442f86a50d4e 0x9447e43438f4e) (w 0x22c10d86ef1216 0xd0c211814e86eb 0x20640aa83750cee 0x396a0a7c1ad0f62))))) (q (q (q (q (w 0x205436a85a109ae 0x1e743d187a10ffa 0x2dd44f582e503b6 0xadc5e98b8d08d2) (w 0x19dc5c641558dfe 0x53c0aa83750687 0x12645af414f835a 0x95c37e859b0d4e)) (q (w 0x1a0406e826b17ca 0x21e428a888482ab 0x55444387cf1512 0x5560a7824d0d36) (w 0x1a9c7e084391165 0x6b63408be504ae 0x2a2443c85150435 0x1ce40d683750d2a))) (q (q (w 0x1a040aa83a50dfa 0x53e34d814f049a 0x246c70a82e506ad 0x39f20aac2b512c6) (w 0x1aaa1bac9eb05ca 0x33321dfcf27166e 0xefc2f6828b0876 0x1ed43d889851e4e)) (q (w 0xb5c3688b350f4e 0x2e7436a43bf9f56 0x45c25180d910ba 0x4f40a1803300de) (w 0x1bc09f43dd9c2a 0x1b543f7800501b2 0x17ac2f384f9000b 0x16d42db828b0d56)))) (q (q (q (w 0x1de43d983dd02ea 0x1fac3df87c30ec6 0x34621eec2d91c2a 0xc2c45b88bb08ae) (w 0x170421d85ed0bb2 0xe8c2f4800487c7 0x1dac3b280990886 0xa2c3da87bb0f72)) (q (w 0x1aac1f181750b6a 0x2cd41ee84990c92 0x385416c888717a6 0x5541df82b70dfe) (w 0xe433f8677029e 0xadc42b83be800b 0x1420b82d70d9a 0xb62002c039029e))) (q (q (w 0x194409e409997da 0xefe22b8d6e8517 0x222c01288db11e2 0xf7633b887903d2) (w 0x221a1f1c09f11e1 0xe40a7815507ba 0xc9c4734005800a 0x16002836887bb)) (q (w 0x1b343e4834f05ad 0x1bcc1d28b350fce 0x1a04447821d843a 0xda618588b6869f) (w 0x13dc1ee87c11776 0xf8c22f86a50bd6 0x31a435244078b22 0x101c45944258c92))))))) (q (q (q (q (q (q (w 0x6b4212814f05b2 0x1b2436586fd0e72 0x1a041a783a50d9a 0x1601c814f000a) (w 0x147420f84e900f5 0x14bc53f8db90b52 0x53e1f284570dda 0x114a002c00510f5)) (q (w 0x6b609e81430516 0x1a921a7c6fd166d 0x1ec442f82f9167e 0x3dc43524407971a) (w 0x7460e884070932 0x21f220fc1e910f1 0x221c20f8881077e 0xd3c2df43bf8cee))) (q (q (w 0x223c3d882f90e66 0xcb40e883bf171a 0x1c7c4f541d182ee 0xd3e6dc8c1685f3) (w 0x237447d845714fe 0x107e04586ef11e6 0x3b4377808d11b9 0x2442045c08b083e)) (q (w 0x41c432480990922 0xae406c86a70d52 0x6b408b828900b6 0x50c09e875b0eca) (w 0x21f204cc7950516 0x3445cb40ed9776 0x3b446c88f311e2 0xc12061c0c310fe)))) (q (q (q (w 0x33ec2d0842308be 0x2202061c5910186 0xc4a068c87f01da 0x1f9c2bc8fc106f2) (w 0x3445ce870319f6 0x5c439c85910186 0x206417c83bf0132 0x1ec43d787ab101a)) (q (w 0x2660e8888704e2 0x1aa47e0849b0749 0x9dc82b86812052 0x1601c80050132) (w 0x2660aa81c90911 0x74c1ab81a91109 0x246c0cb88ad0132 0x231a061c2b512c6))) (q (q (w 0x17c44f540d186d2 0x9ac1f281010b22 0x26447188f905de 0x2661f682b50186) (w 0x30e43c809d10f5 0x2643e288890132 0x1401c8889110e 0x23444a888fc8133)) (q (w 0x351c62c40ed91be 0x44444141559776 0x233c07488fa8223 0xbbc0838357088a) (w 0xf7448d89630752 0x3a607682b50222 0x240446a90251241 0x2302074c0e911c6))))) (q (q (q (q (w 0x44648588d1013a 0x53c466830b1179 0xf8c074811101a2 0x1401c88890132) (w 0x1b9c8348d368133 0x20ec09a809718c6 0x230c22b83e503d2 0x25e470890911ee)) (q (w 0x149a068ca251869 0xe54223841b1c0a 0xb5c27b8565067a 0x2d2c15c80d91266) (w 0xa2c02980150202 0x34443f8143027a 0x29d2068c3e507da 0x116463182a30cd2))) (q (q (w 0x23140f481351152 0x21f41f280d10e8e 0x22041f685b1064a 0x5dc1968097110e) (w 0x53c47f409786ee 0xc6a068c8e111ee 0x22f2074c37705d2 0x2d2c2a8910502ce)) (q (w 0xa2c0808053002a 0x14e1f6813d0286 0x3fbc088c5a919f1 0x19dc0f14167917a) (w 0x7a409a8b9318c6 0xfb4029817102ce 0x222c0aa887f07ca 0x3a444080d110fa)))) (q (q (q (w 0x1401c8097110e 0x3447640058132 0x16d448c405391c2 0x70c5f484f709f2) (w 0x145445c4097885a 0x232404e88b88133 0x16b4043843081a3 0x23a2043cbbb0b5e)) (q (w 0x164480d40998132 0x3a64f58719038a 0x120b3c5a90325 0xe443e40058466) (w 0x21e22b80868393 0x21ea0e8c0570009 0x201a012c883004a 0xeac67d85790fa6))) (q (q (w 0x2c8433b87330876 0x22c36681a50626 0xb5c16d81770132 0x142c4438b391002) (w 0x21c124834504fe 0x1444381c907ca 0x2202002c1d10072 0x14043c1470146)) (q (w 0x43940fe40059116 0x3ed42e2408b856a 0x2f4c58f83528133 0xbbc7d581010206) (w 0x226c16b809911d2 0xf943768039181a 0x55415a90e51e42 0x22c0e48005110e)))))) (q (q (q (q (q (w 0x442a045c057000a 0x16446b40998b5e 0x28e3ba887880b3 0x22fc0cb839504f5) (w 0x7462fa8a1309f2 0x1b3415b88571275 0x3a642fa81d385b6 0x26421b88850342)) (q (w 0x210409a836d0312 0x2745c1869b10fe 0x78e43c887b0072 0x12e4415892d117d) (w 0x74439f85650d6a 0xf7401288b5117a 0xc82012c15503c6 0x221c0e4802506ee))) (q (q (w 0x3c72012c08b000a 0x82c0a2805500be 0x5160cc821904fa 0x74645f809d119d) (w 0xea416d82371036 0x5540a2888901a2 0x72480f8199220a 0x22c0028039110e)) (q (w 0x16043888b004a 0x9616c81d31425 0x38c2002c0051115 0x21e0858a4f0fa2) (w 0x16640bb82dd01f9 0x246c16a84888117 0x176c5c889630352 0x13bc44282b5192a)))) (q (q (q (w 0x21f42a788890052 0x28e051887c81fb 0x3f601c800501fa 0x22142228b2d1821) (w 0x3124207860d0daa 0x105c37f8e2905ca 0x21ec02b8489067a 0xad464a887f05ae)) (q (w 0x3f42a78889000a 0x3f6002803910fa 0xf633c82c90079 0xf411784990439) (w 0x367a0a2c0050592 0x1b7c16b876f067a 0xcf464441558422 0x15942b38aed0e5a))) (q (q (w 0x3cec27b84f50876 0x1b7c0aa86cd0da6 0x22240e8865f0422 0xe40a280c28333) (w 0x30e288888101fa 0x140618ecf0145 0x3f600388810072 0x197416b414590fe)) (q (w 0x2c6c0a186d10406 0x67c0d08679077a 0x8bc24c865c8393 0x74e33c841704e6) (w 0xc4c36685b514f5 0x67c0e481d305ae 0x9616480250342 0x14061850b028a))))) (q (q (q (q (w 0x18dc0e841458072 0xe3a0ccc8890332 0x206c16d83a3056e 0x6640d08e111d32) (w 0x3b3c02c814501a2 0xe400280c301fa 0x3a3401288e481a3 0x156c056809d0cf2)) (q (w 0x30c07e8ecf01a2 0x1b8a012c0050072 0xae483885db182a 0x1e7c0d6811700b6) (w 0x1d943ad87e30f2a 0x50c14587af0f56 0x5dc1388b39027a 0x942c5850b03ba))) (q (q (w 0x235a061c039000a 0x5fa068c8d900da 0xb1c20340c38186 0x1aa41a28499091a) (w 0x1f8c142867916ae 0xe405140fd83de 0x516882842e8147 0x197c145854102a9)) (q (w 0x21fc44488850c6e 0x68405180590072 0x301401c80fd028a 0x14767817717fe) (w 0x16628580c3004a 0x23941ca89ad02a9 0xa480e86370cbe 0x23dc0cb81a102be)))) (q (q (q (w 0x22c07e814511b2 0xe402c817717fe 0x960618025000a 0x166463863911b5) (w 0x111447d408b8122 0xdc4407824b0e9e 0x33ec2d090430452 0xc8c5e98889052e)) (q (w 0x41c08186790d06 0x65c177841720f6 0x258c02b8c95067a 0x142c02c82b51236) (w 0xb6202bc08b07ba 0x22f2048c541046a 0x2332051c8b50236 0x222404e90430222))) (q (q (w 0x152a04ec0590146 0x1d2c3eb855701b2 0x24604887930f2e 0x2a2c2c284630e71) (w 0x69c2a48f870dfe 0x24cc27b8c0b0daa 0x176c15c80d9220a 0xa2c00a80911696)) (q (w 0x186a00ac13d0286 0x1ce43648c9b0872 0x93c1d2822f2096 0x142c04e8679007a) (w 0xec2a98ace807b 0x540b8803c8123 0x22c1ee850b00ae 0x1b40038326802b)))))))) (q (q (q (q (q (q (w 0x5401ec6eb07c6 0x3b3c3ba88bc802b 0xeaa02bc059001a 0x1ebc3eb82430846) (w 0x72c7d383a48117 0x30e30d8bd28147 0x1f2c40381151e6a 0x10ec1d587d90fa6)) (q (w 0x2d2c06c893309ee 0x4f41458c050a82 0x1e240f840fd9d9e 0xb2433c800100be) (w 0x105c0458b208223 0x28e33c80a28117 0x28c20b8e730115 0x27433c82c90222))) (q (q (w 0xf7407e81711d9e 0xf4285801500ae 0x1a140e584bc80af 0xb6c15b84608117) (w 0x22c02b81a11d32 0x321c39b4015802a 0x12ac22184290dfa 0x27ac15a86830c1a)) (q (w 0x1ce4364826680af 0x2fa204ec7350486 0x19e432b805702e6 0x385400b8577013a) (w 0x1d643fb880b0386 0xb9413882911dfe 0x258c48d8c9516ea 0x5428582b500fe)))) (q (q (q (w 0x36bc34183d8802f 0x1434368805781f6 0x1d6c0018001022e 0x1e9c3ce87af0fc6) (w 0x267430a40a384e2 0x1d6401dc03b16ca 0x28c83886d10572 0x9c43d787550f26)) (q (w 0x2d2c742813e8147 0x1b4415c81a50076 0xd140b982d705b6 0x15a01dc0a31672) (w 0x1e9c3ce87af0fc6 0x142c00b803a80af 0x24402b40a3802a 0x142c13880fb9002))) (q (q (w 0x5c05185db002a 0x5e01c8005004a 0x25342d087df1021 0x1b2437e861108c6) (w 0x28e34287350e72 0x13dc26b85a11231 0x1ebc00c8683102a 0x1fc4b181f3013a)) (q (w 0x15a07ec2710146 0x176c07d40579002 0x5c13880fd0076 0x9400a850b0146) (w 0x15a00bc0050072 0xec04885db04e2 0xd8c03680fd0146 0x140128015002e))))) (q (q (q (q (w 0xa3446e40178072 0x21fa01dc8d7116e 0x2b9c72b4057801a 0x220c02b88d70076) (w 0x10e40f3403b9d9e 0xa1433c8ac90d52 0x94c31e8aa48147 0x222439d86b51c6e)) (q (w 0x1fdc285887d0146 0x9c480f88830f5e 0x54045803b2172 0x24488287588147) (w 0x28c0d085db1e9a 0xec138901f0f5e 0x5c0bf80150116 0x222c01c8005004a))) (q (q (w 0x72c7d38732800b 0xbec2d240158d0a 0x293a00bc5350afe 0x163402e8b2b006a) (w 0x9648d86631ebe 0xc70a81511dd1 0x3d7c331821f004a 0x37448d82b51882)) (q (w 0x15a404b40358dee 0x37448d8c41006a 0x310401a86590dee 0x27da01ac0050072) (w 0x244c59a83730b02 0x31047af803b92da 0x351401a82488123 0xd60028079000a)))) (q (q (q (w 0x38545c8806f00b9 0x146c15a8c950bb6 0xabc26481f880df 0x232442682ab011a) (w 0x8a403788850052 0x5c40ba88890cb2 0x1d8435c80d5032e 0x1eac3d887af12c6)) (q (w 0x325417486090eaa 0x21f476d851b056a 0xe400280350492 0x1c9a01ac00500f2) (w 0x374012406f8ae2 0x5a012cc410dee 0x1d7c5844017831a 0x1e7c0ed89ea811b))) (q (q (w 0x37401287ab0002 0x9247af8c410dee 0x398c1344025800a 0x344a888c8812f) (w 0x132051c88310fa 0x31047af80a3053e 0x946ac88891102 0x9601a80050072)) (q (w 0x92051c125118d 0x28c46d402587ce 0x22ec00688b88147 0x35641bb809281ab) (w 0x1409580248127 0x1674084882681f7 0xb6c65381a9130a 0x5ac14f82711882)))))) (q (q (q (q (q (w 0xd1c49c8f19087e 0x1401280fb0126 0x3ee00688808127 0xe6c19d40fd90fe) (w 0xa6c59082db0bd6 0x4261a38c891882 0x235c1b2891b116d 0x4241a380fd11b2)) (q (w 0x1401280390126 0x21f2012c0351106 0x28a201ac03901f6 0x68436d9065050a) (w 0x310413882db0736 0x24e1a38a210ae6 0x227a07dc4b11645 0x3f60028039024a))) (q (q (w 0x4d428f83e5098d 0x186a084c52f0b52 0x2adc0268f910f5a 0x3d7c62086f70cf2) (w 0x22fc04b88c0809b 0x1a6c2b0804d0212 0x14bc2d880fb01fa 0x9401a887f02b6)) (q (w 0x7fc4f5404d800a 0x3f7c06e896300ba 0x9437b8c41009a 0x19fc2d0404d800a) (w 0x244c4b6881519f6 0x3e4430d405d8f5e 0x9cc3408a2912c2 0x310437b80a300ba)))) (q (q (q (w 0x13446b80931ebe 0x9401c85b1006a 0x1e44414035800a 0x14243a88662809b) (w 0x6840b182f1220a 0xa44418b83110a 0x1367af804d1112 0x13602680911105)) (q (w 0x38446078b351571 0xc7474184091e76 0x17637b81a102c6 0x21fc2b78c410e15) (w 0x134441809100ba 0xd40028039004a 0x185a01ac03910fa 0x3a0c2048c130ca6))) (q (q (w 0x6840b1831d1036 0xa409288ce809b 0x310436d405d9112 0x24e4651839b087e) (w 0x1bdc026805d068e 0x1d6402f83d6809b 0x1eac6ac87fb16b2 0x3eec7af87af0f62)) (q (w 0x1bdc1d286f714ce 0x136043804d1412 0x1762cf8ce51fad 0xd443e804d2109) (w 0xd2c01c8005004a 0x1642d8005006a 0x2fdc2d782cd16a5 0x14142c19113076e))))) (q (q (w 0x96270852b177a 0xd609a86f10a49 0xe653f83e50119 0x1b9463a80cd1381) (w 0xf943768bf31612 0x17e03f809c809b 0x1ec6c68adb103d 0x1a6203cc5350452)) (q (w 0x25a03dc3b304ba 0x351c01240878a5e 0x2361878004804b 0x29c40078b030445) (w 0x18a427082271522 0xfec11f8531036e 0x48c6ed0bbe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1245237),(3,16980287575),(4,40047699456614585183402353135737806888),(5,100609676443681),(6,123709488275657),(10,56631157448745),(11,1153045213960806593),(13,9335025395928359600324),(17,127008962437172),(18,1139528917520556180),(19,116561655931021),(20,132506520821961),(23,125908377215129),(24,626470506219318860588716105780),(26,1013428127350202551),(28,70126220946842522392125641),(29,563012082338316332),(30,1139528361791193152),(31,8449577176790337634356),(32,77379554490037280816373793),(34,574473397201542205999301558324),(35,569520428081629025431142531113),(36,972895731307323525),(37,20771662165438844146949379631884861472),(38,72544109506581525924864201),(39,4612149937022662271020),(40,71939609662750368669941799),(41,8855450583501760004168),(42,216195324518277127),(43,123709488177236),(44,1139520663330553920),(46,68727060750415),(47,272377941655803012768088891438),(48,626470506182461410584500437032),(51,74356870952060642312527889),(52,37783064397548267923480617),(54,712789),(55,1837537373954220110),(56,84122438606985),(57,80274080735272),(58,139103321989175),(59,84122438541352),(60,72846304040970489225691176),(61,591805464962465121927456809137),(62,454914145604149284),(63,35737819324461),(64,7969916788280344584325),(65,123709488275510),(66,4888630236117096936823538732933161),(67,8855477612803689996489),(68,4381475898375874837300598340198453),(69,6912598057),(70,12281356328),(71,110511187370024),(72,596756922851258251223145586728),(74,7933054824773782511656),(76,7933032301282316173457),(77,10805051408),(78,4058747614261552726060),(79,1013427572224737344),(80,62871669612198455084646532),(82,309515840639807503607122985000),(84,8560329682326978748456),(85,8412152194057900466201),(86,117659959001142),(88,5132046384832818583202423997128757),(89,76473450434700799750365397),(90,123708950913159),(91,626472017155250470437030117429),(92,549707644132965457773498335366),(94,436900845800923153),(96,633901772789281669218575032353),(97,3542162218454667067451),(98,77380587633869427754631340),(99,2535581005736155810919907594772521),(100,9335137999664482885833),(101,68726322372668),(103,1480759518735630159382039777918980),(104,117661972889672),(106,8301940156755729874998),(109,279803768023093952167924670468),(110,67073900716079),(112,1139543211977056444),(113,486444291267928137),(114,69823915677937673894011027),(115,130299712036944),(116,8560329699925942526005),(117,70126147164345635039248436),(118,72846267102385315590504512),(119,9335065932723656401095),(120,117107988783156),(121,84122639835188),(123,117108257234996),(124,117107988668468),(127,954845044417790005),(134,34155881083305463906639880),(135,252570296601189078507450646568),(142,8523395679932774555780),(143,62129789476909),(144,12012937238),(147,14160666692),(149,68726322372661),(151,125352715100269),(152,128108608659496),(153,1040449721154461736),(155,117661972496408),(163,126458199507046),(164,79171347292193),(166,309518863434079988981044748329),(167,1040455223410761768),(172,9445872500154771898583),(173,1753300),(174,4990022472863264430258459691393032),(176,12684894273),(179,1139543211977138389),(181,68726389661775),(188,125905154768936),(189,14363041916),(190,2535538904591296874710678026518544),(191,2072790),(199,8302034753246343667857),(200,9445818456958840610969),(201,9335137992517187461333),(216,12282175552),(217,29319956425910261253578793),(218,8523364146484884848772),(219,1040457422299242536),(220,125905692565556),(221,508967238280945737),(222,125905155432500),(223,4990005140187978568627219251593241),(224,6913007695),(235,2089335803178282575892775856046104),(236,626467483646488388125866663961),(239,9335083949869669654580),(240,1139534415212847257),(242,626470506182461405077612863513),(245,127004801294376),(246,37782141844153106822406162),(247,1819489987142688800),(250,819750800901324841),(251,26391030841349),(253,105565330513961),(262,8302034750498168823961),(263,100067437764742),(265,549493036313665555),(266,596755109130442349918625734681),(267,8560081975006121230376),(269,8412584592953274302560),(274,72846340952475784269037701),(276,132506789158952),(284,4362444832),(285,12952436760),(287,1085494519158989007),(288,47834259382294),(290,508963386433019926),(291,81922609545268),(293,77380587593330981109792808),(296,33854018585804027250221100),(299,508950742049398831),(300,4888650045273899197649841059971124),(301,626473225712081155448010891317),(303,9445872513900143747260),(306,67102983767830900373586054),(312,4362559541),(314,1062976521021718568),(323,594281041702271853163058503697),(328,1819489987679658030),(329,563012082606809141),(330,6457081081462711713832),(332,12281348136),(335,8389451823),(336,1031446924644491461),(338,563002735751503948),(339,33854018585813373099032620),(340,8485831066918513311769),(342,132503030603816),(344,76473450461726246140805320),(351,563011532918104124),(352,79169199546393),(353,12282388532),(354,12550823988),(357,3542202755249963958348),(358,118761685901447),(359,12952436776),(360,19345063864337629121290247),(361,968390481539768373),(366,51682885181459),(367,12684927028),(368,12684795956),(369,11074183220),(370,3691421703),(371,846774597487591476),(378,309518863544652350538161266710),(379,864744459668365337),(380,30829748470212713913876520),(382,2292164853998045815012407669858344),(383,74357239914028594581651601),(384,463918595274366998),(385,3394583760066339667993),(387,959382182840967301),(388,12282175540),(391,12282175528),(392,139101174472756),(394,972895727079268455),(395,6752071343057886617641),(396,18611443501404090396009806521140846616),(399,105565331324969),(402,135804115271734),(403,1013426472713093184),(405,32989308706842),(406,3763572675938422685721),(407,37783027504060120504393772),(408,100063947268149),(409,119859586490514),(410,68727664549933),(411,68724644716614),(412,1108009767241474203),(417,1957947),(423,70126220946840323301646472),(424,4575067281746565644332),(426,106115557081140),(428,139100906020916),(429,8302025743298780012704),(430,68727664648261),(431,1040450275608510599),(432,139100905906228),(434,123709488275639),(435,1842040971433844782),(437,33854018585804027250196524),(439,9445602263833278537888),(441,4612194986215491715130),(442,30829637780737223708262404),(447,132505782591689),(450,67707668218673696745103400),(451,9298113876332685008950),(453,67626743799881),(454,68010194893611052574179473),(456,33853944789827131569438764),(460,563005483926495240),(463,382849953690755077),(464,463918594066292761),(466,8188207151),(471,3394588265863446962200),(472,72544072604082880648913049),(476,8523427204579470811176),(477,14905261975772955222054),(483,574473094970082798742581878982),(485,37783433377477285139619905),(490,463926289104052231),(494,954831297166606400),(495,563017030543646797),(496,132506789388328),(500,128108474212392),(502,132506789404712),(503,70126147164364874680680500),(505,76473007717344430653481012),(507,9335043396577402855492),(509,9076883578784056729640),(510,74356907868122318575288452),(511,55529901105197),(512,8523395679382683140228),(514,6612318096553315727870111797805062),(518,8892371100951109099721),(520,3726625152293264719880),(522,1040455223410761881),(526,626464157734965962655899828297),(528,138552692973661),(531,10268082216),(532,224306412503116),(533,968374537145385126),(539,8855477612803018834121),(544,1139537705760907317),(549,1013416029232005144),(550,77379554490082916723892384),(552,563012082606973001),(554,66800826099900788803485832),(555,128108608430120),(562,7969961775891730587701),(563,76473450434700800018809047),(565,2515296120555173560501327949799492),(566,12952453172),(567,122407318197095717618630660),(568,42540285934638239735802494555430191254),(569,139100905013300),(572,36876370028338093454901292),(573,37783064393052364340650006),(575,69823915254531130474790952),(576,109953914503193),(578,15906349181),(598,67103352950386161659199511),(599,77380587593332633129156772),(605,563002736221274197),(608,123709689569425),(611,15436062833),(614,9298167925025503092800),(616,123155503390753),(618,959370085729984564),(623,14351972260597132320786),(629,8560320698773867495464),(630,70125630542932577147363368),(632,9298239993615932465245),(638,7084238830028674629696),(643,8892362092100639424552),(648,2072663),(652,9445872513899807907892),(653,68723168157741),(655,999917878962077846),(670,436899746289295377),(671,2535581003922877761965156278419502),(680,72846340961486832418758792),(683,1824008432324231172),(684,436895898267099168),(685,117661972824128),(686,12953264180),(687,14832787541),(689,76473450452709699157786676),(698,972895730905170073),(702,33539064520726),(708,4381498184319708211448209474748469),(711,1013430876867567812),(713,633901470742776165685137473600),(723,8449622218285310992597),(738,1040457422434017446),(739,1040453574143393927),(742,9335137992516717682876),(745,68010231787098102293971092),(747,9445746395516713492633),(752,563005483121025065),(761,8449581681490282053765),(763,8449577176787116400692),(765,4381475898375874837300597534793769),(766,33551454891329966674599942),(770,972895723924676649),(779,4612149938672131063852),(781,3542202751401538994252),(785,55531042119757),(787,47833453879318),(791,9445746397715736666272),(794,8892344071655957995680),(800,5192923329040936266926642786893864),(801,626470506440724837014913581108),(805,4169401049956871249925),(816,1085493419445952713),(817,1783494176009527342),(818,8892393618947298459688),(819,9335097462319832473640),(829,62129319632937),(830,2271810629665761341916591599796233),(836,42041541450294679814041758599604732105),(841,7969961797884983705633),(843,1031448024424554697),(855,4169401049958079438853),(859,12953509940),(861,138542827626549),(862,8302025744948517216416),(889,7584096335),(892,8523395679382079217814),(896,2535603291679657148182740796514348),(898,968384431072116881),(899,9076770979995937505430),(902,8707908163809546305621),(903,8560320664683168890965),(906,68727664771117),(907,562980193548214313),(909,72846340961481333920702609),(910,247722171512832004),(912,138003206561942),(929,1085494518219399313),(935,216055242866692),(937,10322937016862058678005275367776053763666482487302),(938,213858904293420),(939,32946623172764510001225752),(940,222652312633348),(941,3318039),(942,224851335888900),(947,1135039063399112893),(948,11878801468),(950,10805780496),(952,1139543212245393585),(953,9335137994716412043477),(958,1153060608666992819),(959,3350807),(960,68723839295520),(961,1819489987478298665),(962,569520428339951001955044892713),(963,3350811),(964,56628003282952),(967,3318049),(968,3350817),(970,3252517),(973,1013430326977044532),(975,3252519),(980,14646976032994075500562),(981,217707194990636),(983,222105241501740),(984,224854020571180),(993,220458121805900),(998,508962287793840169),(1001,3252549),(1002,495452588557656105),(1008,3285319),(1011,222657145061452),(1013,217709342736460),(1014,6166129832889946322975906448220165),(1016,15052948535398095282194),(1018,117661972742198),(1020,218259904036963),(1021,224307217989731),(1025,8191327264450965594153),(1026,414377900197355526),(1028,436889300391763993),(1029,3318109),(1035,14905424110857367175174),(1038,8892371098750474723463),(1040,1040455223477985412),(1041,138542827675701),(1044,37480279499791652702765088),(1045,1139537714687353033),(1047,6752071343057886642217),(1048,3006759),(1051,32946955209650388519141380),(1052,9076816018191838306356),(1054,7969961797884983779461),(1057,4169319985165457760281),(1058,97926681120450758465617924),(1067,67077793390671),(1072,819690320177823768),(1082,8523395679382884524164),(1083,105561505325109),(1097,1085494519158644788),(1099,6751837129488111837209),(1100,968391031631585332),(1101,30239321432071),(1104,562985690569449504),(1106,37783101241479225107726340),(1107,463926289976598566),(1110,1139543212379906212),(1113,3542202753600629358668),(1161,1024094),(1164,770131),(1165,4026982453),(1167,105559626096665),(1169,563003285440045109),(1171,8188207207),(1173,1044962112981884953),(1175,4361215774716056541024262223462453),(1178,3691421718),(1179,77380144848943670346776751),(1180,8389361724),(1182,549710667369788644338594611334),(1185,1134995625105686592),(1187,12953575596),(1189,563012081533165641),(1192,1085491219684466881),(1196,84116934934568),(1198,68726255534125),(1199,8523368657784919367833),(1200,8389509214),(1201,3691421732),(1206,1024110),(1207,999917878962102407),(1208,9445818456958974992544),(1209,25993934493259411985842180),(1210,12953264168),(1211,10268180520),(1215,463918595274367001),(1216,9445872508951536042172),(1218,3320765255823988736044),(1220,990910129816936500),(1221,15905824860),(1224,62127776047141),(1226,68727060570172),(1227,10268098600),(1228,8560262140434176327816),(1232,125351573757993),(1233,123709488152729),(1237,9335137992517187469517),(1239,7584145502),(1241,8043753310768959438996),(1243,62129320009798),(1245,77380144830940816776470673),(1247,7969898747490334834833),(1249,68727060865116),(1251,8523409190181364228249),(1253,15906611325),(1254,33854018585810625662386222),(1255,108307264643142),(1256,770099),(1257,6308683814),(1261,76171182117838041390915780),(1262,139100905914420),(1264,1787959291387576345),(1268,9335097462319832735908),(1269,3691421734),(1271,563017030140936269),(1274,3579051198604076458009),(1275,8389492828),(1276,6644473924),(1277,563012081197359145),(1279,8412616123095850721344),(1280,8855464076159572877366),(1282,436896997308817433),(1284,563012082606710825),(1285,9445746394409080692769),(1288,218254266122244),(1290,9445602263833211363488),(1294,328801260268757017),(1299,47832447107097),(1300,68727060684848),(1301,60480052191273),(1305,508960089106333704),(1306,4169401049959085973529),(1309,56628540219439),(1311,67627213692996),(1314,454910296977907782),(1318,1085494519158907076),(1321,14295203927),(1322,968391031027605556),(1325,9076770979996205498463),(1328,131945757810729),(1329,4787215711312250152694669764755508),(1330,999917329071923353),(1332,113260906021007),(1333,68010194893611054185111712),(1335,3800358072196287201305),(1336,117108257235078),(1337,328789163828887577),(1338,122609976590540),(1340,40878629223165041525382561119007465478),(1342,8523409190731657134287),(1343,1040455223679312073),(1345,900799093062967305),(1351,62129319952454),(1352,8523368657784918974599),(1356,9445746394417134698656),(1359,4990062091780815136696132941717512),(1362,1026944425064693846),(1365,109408319979558),(1366,9076811516241478590614),(1370,9076811514592278274198),(1371,68727060881502),(1378,77380144830941367941734591),(1381,29319956349332572229263364),(1384,1139540462862303355),(1392,139104327958615),(1393,18611443501404090506708285361907638296),(1396,9076838540037124833374),(1401,9298185943824139460677),(1402,50583642480708),(1403,250093509938992619872183500836),(1407,62126769250321),(1409,8449622214436684669076),(1410,118211393167513),(1412,1040453574210543748),(1414,77380587593334830742864048),(1418,3136320334185749331972),(1419,508960089106317320),(1420,247720521641435143),(1426,495449291566358576),(1428,62126769381408),(1429,1787959290313760772),(1431,508963389520142377),(1434,794715),(1437,9445818456958974992577),(1438,155037179535383),(1441,508929300431577105),(1442,2361457992901419450412),(1443,12819292332),(1444,563003834994483255),(1446,8191327264457543008388),(1447,4169419077551936315397),(1448,141304224686144),(1456,59929558425677),(1458,56631425687559),(1459,8191327264458147291289),(1462,14905216937577322717223),(1463,463926291654434857),(1464,418877101442629640),(1465,5838921747),(1466,3691192339),(1469,53332421550112),(1470,51132995616845),(1474,37782068178787746623897644),(1475,9335178530958864982098),(1477,972895730300821599),(1478,901179),(1479,118207634522244),(1484,56629546901545),(1487,110511187443849),(1492,53330676416537),(1493,8254840870),(1495,118210855485512),(1497,3726625152843020312601),(1498,15089684372816524361732),(1499,98531217821736868141146180),(1500,53332488609865),(1504,8523395679932775022742),(1506,40134926139417),(1513,770107),(1516,33853465129440271045066768),(1521,7584145446),(1522,3691388975),(1527,9298059801247560761369),(1529,8523395679932775022793),(1535,35737282355232),(1537,1071983720276877513),(1538,22542136057861),(1539,68726255427661),(1540,68725651284027),(1542,55529028624425),(1545,8389353559),(1548,138553499295951),(1551,475422778704764485921533329460),(1552,55531578957860),(1553,990910129817288852),(1554,77380587633869974691758132),(1555,968378385771675814),(1556,12684107808),(1558,67076719501344),(1561,454889953395154949),(1564,117107988676660),(1565,9445872508951535780027),(1567,9076798002144061317270),(1572,8188076111),(1573,116556621946973),(1575,4612235519709502054408),(1576,222657614962764),(1577,217709812637772),(1579,8523364153085175996551),(1580,14967038156),(1581,968391028007673908),(1583,9076798001593969721415),(1584,9335065929424986906676),(1589,968391031362986036),(1591,116558232870965),(1592,563002736019947596),(1595,8560320698774203703348),(1596,463901001410486308),(1598,68724778934280),(1601,436892599463739424),(1605,1031386441974095889),(1609,62129319632918),(1610,56628540227631),(1614,114912320364612),(1616,55531511914501),(1630,55531511914569),(1632,1108009217821393049),(1638,508960090381033489),(1639,972895730502000735),(1645,508960090515800137),(1651,37480832969667857997201445),(1653,1031445275377049801),(1654,1044962113653235767),(1656,508946894630887441),(1661,6376087637),(1665,990910679573217413),(1667,549493036112338997),(1670,77380144799411771899830473),(1671,76473450434700800018350225),(1674,441397847553171511),(1678,75321446023236),(1684,9076770979996205965462),(1687,53330676359185),(1690,68723839262773),(1693,9335137996365948010660),(1698,8389402711),(1699,1139528917520589001),(1705,1130525566757953671),(1707,123709488177287),(1708,8389533799),(1717,508963389050380329),(1724,1040449724912705683),(1732,1108005919353659542),(1739,9335137994716412084412),(1743,1139548160517439581),(1756,123709689569481),(1764,9335137994716411928752),(1765,563017030409134125),(1776,70126147164364328548991125),(1793,114905475432480),(1797,9335137996365679403184),(1798,8523364151435908554902),(1799,1139534415213011092),(1801,27203967239142594794635270),(1802,55528894382085),(1803,463893304023654407),(1808,9335137992517187502225),(1810,47833453633555),(1812,33539064520742),(1817,1031444175731146949),(1819,139103322218702),(1821,6644531285),(1829,88255274414892394825711620),(1834,62127776063527),(1835,1139534415213011140),(1836,307043285955912527111399260236),(1837,14757823148216879308818),(1838,563017029805154349),(1839,10256777044790389964818),(1845,7382425622),(1847,14499523692989178331142),(1848,3505273228957730586668),(1854,30829305680793252013326340),(1860,391835709717291015),(1864,495452587550883862),(1867,999917878961954963),(1868,55528894382121),(1870,14161494171),(1871,67103352950413652806238343),(1872,3542193746401240399948),(1875,67077793480783),(1876,55531042127945),(1880,6107619350),(1881,13503521126143398363185),(1883,68727060570165),(1890,9076870068535266394247),(1895,56628540252201),(1896,463901001410486280),(1898,37783101318059662709833774),(1902,1071984270166507591),(1909,51682885427219),(1911,53332152868889),(1912,2662693),(1913,47833453879321),(1917,56630687752233),(1920,240188478282967622498522669102),(1926,68726725238869),(1929,328789163828871193),(1932,8389492796),(1936,30240126918697),(1942,17531453733450004876681220),(1946,1567320846489067599),(1947,14647174208971610841094),(1948,277317913642401565425711497232),(1949,67077122302031),(1952,8302025743299115614368),(1953,68725584339012),(1954,563005484866117705),(1958,454917444138770437),(1961,3726683708984293662752),(1966,29017540436006924584230928),(1970,563017030879060045),(1972,62127776325680),(1973,360328106927792153),(1977,62126769537065),(1978,68726725271643),(1982,68727060570157),(1984,4575224926977527496780),(1990,30829748429675369062522886),(1991,4575301489820795904048),(1995,7584145478),(1997,7584145467),(2001,4575224928076703613006),(2002,8523409194030192042134),(2003,67627347927078),(2017,37936372719621),(2020,52232909922372),(2027,68725315878991),(2030,67077793480751),(2036,76473450434699699231654041),(2039,9482765964655509372982),(2043,1085497268072390852),(2047,3800452667032264458284),(2048,499956188252135446),(2054,4575224925327924543566),(2063,35737685041193),(2066,1157557610485874752),(2068,7584071727),(2074,508966136890007593),(2076,13429788191944442880044),(2089,1008928926910283980),(2091,62129655259183),(2100,1040432131183337622),(2104,88255274473445787856863236),(2114,1736791),(2121,74357793388417197140197542),(2140,35736879570961),(2151,4706086072897458949499553295024261),(2161,2069028632356399463574783756935207),(2163,83569393803297),(2166,1783455692431409196),(2185,139103053717710),(2196,53330676514841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690492 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144ba812b10f5 0x21d42d185a68127 0x1844454097836e 0x1882030c0050122) (w 0xb940e28a790686 0x234c048c07f13d6 0x184461890d03c2 0x18637685df000a)) (q (w 0x642051c1590bad 0x23c2a840cd8e82 0x265c00240fb87da 0x382c19e876881fb) (w 0x10c444580e181c2 0x3a408083eb156a 0x14c409580fd126a 0x3a600283ed0dda))) (q (q (w 0x12084c9750009 0x3aa446441119982 0x231c08884d309c2 0x3ec3768109119e) (w 0xd3a074c0e9000a 0x222207dc08f08ae 0x220c443888101d2 0x22dc75488b881d3)) (q (w 0x33040a784d309c2 0x3ea084c6ed000a 0x42445f40fb94fe 0x4264408887011a) (w 0x3ec08482fd10f9 0x220400280e9110e 0x3a6441800512ee 0x2341dc809300c1)))) (q (q (q (w 0x220407480050262 0x24407e4061910e 0x2462ef86ed0262 0x341c3fc86631235) (w 0x1bdc06e811109a6 0x24e04688790dda 0x10c41ca812714f9 0x258c0cb89e90c06)) (q (w 0x2dc2ef80050a62 0x177c376813111aa 0x24c193808d10f2 0x24400280970bc6) (w 0x3a4030869b1102 0x220c443800512ea 0x24618788c480c3 0x18400380050256))) (q (q (w 0x24c18787f48127 0x24e03080050a16 0x24c04bc9590009 0x1e408c85888127) (w 0x1e600281870a6e 0x2de03080070d75 0x20744ba8a7100f1 0x2944634079800a)) (q (w 0x24c03080a58a36 0x3f6066800481d3 0x3f446a807901d1 0x24c1748883016e) (w 0x1e64448061000e 0x18409584411115 0x24c4ba855a8127 0x1428580790127))))) (q (q (q (q (w 0xc3c500407980c2 0x1a6c00283471e32 0x1403080070122 0x16440c385d48123) (w 0x27ac72a9029090e 0x2440958907021e 0x1c34d83770e8a 0x1403088830a6e)) (q (w 0x2444bb80048123 0x184285815b00f2 0x142c09580ac80f3 0x184003808d0d76) (w 0x24405280968123 0x1403c802f00c2 0x1c048897511aa 0x142c049800500c2))) (q (q (w 0x1e64438061000a 0x246002830f1175 0x315c27683b70369 0x14048845707ca) (w 0x211c0c180888123 0x48c2908591017a 0x2a44538830f116e 0x2204376852d09c2)) (q (w 0x1e40488377000a 0x2a443c40898c12 0x22430480790262 0xd1c14982be8123) (w 0x24418788bf015a 0x224304850b000a 0x14b42708bc08113 0x1ce42c8817b0123)))) (q (q (q (w 0xb5c19f82f904aa 0x24d4080807f05da 0x22415a8609000a 0x25d443d86090256) (w 0x4ac4654089800a 0x24e30480791a8a 0x22b406e838b11e5 0x258c138819705f2)) (q (w 0x156c03f8ced070a 0xfb4049888b01a2 0x22430480790b62 0x1abc8148374812f) (w 0x1e4570859916e6 0x15b412b8984814b 0xebc24e86f30ea6 0x2cd4052838511ee))) (q (q (w 0x1fc49a82ed05ca 0x156c049888b01a2 0xad40028139012e 0x22430480790b62) (w 0x9b412a8b248127 0x65c138821705f2 0x7144728963075e 0x156c03f82ed19da)) (q (w 0x4e4049808f08ae 0x2243048079000a 0x139c4af4093856a 0x23c4cc83c706fe) (w 0x141f283b90a66 0x224049809508ae 0x13204bc60900f2 0x25c002853318b2)))))) (q (q (q (q (q (w 0x23c22b83e51332 0x1404980950a66 0x136044860900f2 0x132049c08902b5) (w 0x1c1a026c00512ea 0x25e2998123160a 0x23c22b83e51332 0x24c19280950a66)) (q (w 0x182403c8089009a 0x10fc165404d800a 0xd1c78c89391226 0x25d46a284ef10f6) (w 0x1e64408a53000a 0x56a044c5111115 0xcc443d407980f2 0x159429e876c811f))) (q (q (w 0x24e00285030296 0x29c41e282cd0035 0x14b41fc809301ea 0x52200dc00509c2) (w 0x8a4414800f0012 0x21f43418731060e 0x176c36a801b00be 0x36403b90710bc6)) (q (w 0x1e5472f80d30006 0xa443d588890eb6 0x96c4438c9508ca 0xb5c390833f1116) (w 0x1fc49a8b350202 0x138429684ef056a 0x13443d80050272 0x21e404780790a16)))) (q (q (q (w 0x61c64e8f408007 0x161c72b83951346 0x34463887711aa 0x2600288b5119a) (w 0xf2424389cf0b1d 0x22dc4d181871e82 0x24e406a85650037 0x1469a8347117a)) (q (w 0x1de03c850b09de 0x24d408080b11111 0x1194441888b001a 0x142c03080050a5a) (w 0x35400d407f80f2 0x1fc46288bd0b0e 0x14001800900ee 0xe27780790a16))) (q (q (w 0x21fc1d78f011235 0x4e464a805f0d06 0xad404a83f9000a 0xc44380790a16) (w 0x2643d8879009a 0x1bf41d78f352019 0x1d6440584d90426 0x75c2ed8e15102e)) (q (w 0xad464a82e510fe 0x18400180050272 0x6e03c850b0012 0x48c18a8fef0145) (w 0x6c46288bd0a62 0x142c0048061000a 0x26dc467401b80f2 0x104c46986d9219e))))) (q (q (q (q (w 0x3fa406f8ab5001e 0x63c49e86bd06b6 0x14c46ab80ef125e 0xf242d481870246) (w 0x1cb202fc0051346 0x121c4698d5301ce 0x29ac2e7846707ea 0xebc48d8565067a)) (q (w 0x268c0c385a900be 0x22d446688d50a62 0x1409c801b1192 0x240308003009a) (w 0xe04780790a16 0xa004c02f1109 0x222a001c00512ea 0x6e002888303c2))) (q (q (w 0x221a001c08d0005 0x13600188791d9e 0xb4a02fc1fb0005 0x1402030c52d0a66) (w 0x221441182a12226 0xc4e88e9905ae 0x1bc409484e11a52 0x17c0028a650b22)) (q (w 0x123c420407790f6 0x21fc5bd85bf0fce 0x26fc0a481ef18a2 0x25c21980030252) (w 0x268203cc0050de2 0x222441680850cb6 0x221c00a8a8f0f62 0x16441e4887f1246)))) (q (q (q (w 0x4a43788b670a46 0x407c1388433000a 0x159c7ff40158006 0x21fc27a88870366) (w 0x9c480f801509a6 0x1bc400280970866 0x5603b800300be 0x20420c81491c05)) (q (w 0x25c03c80ff0056 0xf9437c8b9f0b22 0x4a437880151af2 0x21ec03b800500be) (w 0x56441807705a6 0x220c00a80610009 0x10c425f8744802b 0x14c453585d10b9e))) (q (q (w 0xae2d480051346 0xac2b289391115 0x208c02f86f1156a 0x540c381230a62) (w 0x41a405c402b800a 0x24f43c28333138e 0x52c74f8071173e 0x2ad474b81870006)) (q (w 0x1ba429881230de2 0x18600285a9041a 0x5b4613847d14d1 0x1c674b893d0666) (w 0x130422a80af1c6d 0x3fc00e8071071a 0x2ad4374806118de 0x1bc41b28e97041a))))))) (q (q (q (q (q (q (w 0x268c298802b00be 0x16a400281870246 0x25a00ac87b002a 0x762ef86ed0cc2) (w 0x38342c886e515d1 0x24d40e281010df2 0xf94376800513d6 0xc60688848057)) (q (w 0x5a41c48ac480bf 0x433c4b7800f02a6 0x25c21886d90b5a 0x14cc00180850c6e) (w 0x2c1400a81850246 0x17e43c805f000a 0x142998465110d 0x17e02f88791112))) (q (q (w 0xc3402f802b10f1 0xae1698015000a 0x48c6c48d291365 0x13845488a710dda) (w 0x17e002852d009a 0xaa030c3eb0ae9 0x6c00a402b80be 0x184218401b8056)) (q (w 0x1409186ed1b12 0x1de015888280e3 0x14c403884330549 0xac00d887f00ee) (w 0x134285800500be 0x1418680148037 0x6e0bd80158036 0x6a015c0151101)))) (q (q (q (w 0x7b2026c87910ee 0xc79085991dd6 0x334444405f8056 0x17e02f8883000a) (w 0x31a004c00910f9 0x1c5c2778009009e 0x17c00280031412 0x21e400d804d0056)) (q (w 0x2400a815a8013 0xc03482be8013 0x21f400d83470056 0x17844428005005e) (w 0x6c75b801b0006 0x21fc00480050362 0x200a001c02b00da 0x181444340058b22))) (q (q (w 0x5629688790013 0xff200dc003084d 0xae3768a9107d6 0x444c01580150035) (w 0x13842fb888b1312 0xc18480030a5a 0x9e40fb874e802b 0x35c0898ae30eee)) (q (w 0xbb417983d30576 0x1a0c0e78b990d0a 0x540bd402f9456 0x1360018838802b) (w 0xfec2838e33044e 0x1bb42ef8893047e 0x3e6c1a8404f8006 0x17e0019129065a))))) (q (q (q (q (w 0x14d431689db0089 0x1a600185df076a 0x10da038c003059d 0x1de0068ceb1832) (w 0x19e473581010629 0x1fe00a885a80f3 0xc39684ff05cd 0x11cc268837c8103)) (q (w 0x1b9c040833d0ee6 0x19941f08d3b0dbe 0x20600181790cbe 0x8e451d805f1111) (w 0x2160bb832d1752 0xd7c03cc079110d 0x383c29482471112 0x138427780851106))) (q (q (w 0x5404080858006 0x21ea00ac07f1116 0x54040c003059e 0x2360018298802b) (w 0x23e24a85451165 0x54049c08d10f1 0x1e44580071102 0xfc29582cd2225)) (q (w 0xa443e401599d6 0x21f400180148053 0x9145658d6a802b 0xf041508400812b) (w 0x171c5c7409789c2 0x222a052c5af0132 0xce40ab4015802a 0xaa2054c1650b5a)))) (q (q (q (w 0x1df436f8a63032e 0x1cf4188898104be 0xc32f880910f6 0x1b0c25b8846815f) (w 0x6e4113868f0d6e 0x1b7c889806714c6 0x97c3be872f0dae 0x1cf43b883111876)) (q (w 0xbdc001865f09c2 0x1c03f81e5015e 0xe02057c88b002a 0x252058c17714c2) (w 0x2c5c32581bb087a 0x1ac53788890cf2 0x40409082e6816f 0x444c0528099037a))) (q (q (w 0x26600184e11846 0x149c052c0a70151 0x2640788c5b048e 0xf241ca81df128e) (w 0x210451a8b170312 0x1bb42ef80671112 0x21ec23980b7110e 0x1ac27084ef0162)) (q (w 0x6fc44440678006 0x138443c81770de2 0x247c0df409980ce 0x138446988b50de2) (w 0x2a6001846c814f 0x2bc0338099014e 0x1c00a807f1116 0x19c3b9888280cf)))))) (q (q (q (q (q (w 0xc5444340999116 0x14a40ec8c5b1112 0x29e00188831c1e 0x25c50e812d18bd) (w 0x1bb427083950542 0x40405285c6815f 0x3c407c813f001e 0x29600186ed09c2)) (q (w 0x5403f80a71115 0x5ec04c8067000e 0x5607c85f2800f 0x5e439d83e1095d) (w 0xd6461d40678006 0x109c42d407f8006 0x351400340998006 0x14d46dc8044814f))) (q (q (w 0xc1da83e90d2e 0x16444018886808b 0xac71940b19226 0x1384548800f01ca) (w 0xc2fb8a550a5a 0x2204003852d0162 0x65c173400f8132 0x71c17682050566)) (q (w 0xcf41a0825106d6 0x25b477d82bf066a 0x1a6c015c0030dee 0x2c0c3cd843108b6) (w 0xc003853701ee 0xd0476a86aa8163 0xa141c0837b0082 0xac2c8859d0d02)))) (q (q (q (w 0x2c43a2891312da 0x1e6c218845b0e12 0x220c29b80f71606 0x2c60018007014e) (w 0x2de1e7832f0fa9 0x1b0419b820f1db9 0x304c345862b0722 0x2d432280b711a2)) (q (w 0x173c2b289f70e2a 0x1bdc174869b0966 0x16ac0c3800708b6 0x10c427785e309fa) (w 0x14dc07b8b030f36 0x12d442440b58006 0x1d1446985d51916 0x13f40c385ab016a))) (q (q (w 0x1e6c58184310162 0x3c05388830a6e 0x1c2427785e301ee 0x216c0018099000e) (w 0x29e001823a801f 0x1d9c301400f801e 0x1c384813104ea 0x21ea058c00302f2)) (q (w 0xbba05ac0030aba 0x12a05bc2f316da 0x1bdc5d48177066a 0x13ac26a80968173) (w 0x2e443d40978162 0xc167800f000e 0x220c00386f71e76 0x2e402788868173))))) (q (q (q (q (w 0xcb403888d2817b 0x2f605c800f017a 0x2f447e804f11fd 0x2ea2027c8810172) (w 0x5dc19a8c490096 0x4c404b404b8dee 0x5e46ac88870bbe 0x2204001869b000e)) (q (w 0xa4444404f809e 0x3c777804e812f 0x14c47b404f9106 0x31c2029c4ef0052) (w 0x180419b86451eea 0x2ab428f86d90792 0xbd408088810a52 0x1bdc48983350b22))) (q (q (w 0x1c02985b102f2 0xb02029c00307c2 0x91c44088870266 0xe0417682b305ce) (w 0xd041b5825104aa 0x13bc02982bf067a 0x1cd4234833502f2 0xc00389130dee)) (q (w 0x3c027887b1112 0x56001801480a7 0x14e00182cf00a5 0x189c179860f11bd) (w 0x42c37b87351256 0xa402288e08173 0xaec1e885fc817b 0xbbc313833505e6)))) (q (q (q (w 0x42c37b897f0e6a 0x21ec00380bd018f 0x13c007805300e2 0x191413a888680a7) (w 0x19fc40c85a11eea 0x1cd46ac83a506ce 0x5e437b89951226 0x2042d88003000e)) (q (w 0x2e409888de817b 0x11408580c71926 0x212205cc0bd000e 0x7ac10b8073059e) (w 0x19d41f78cf1047a 0x13ac22784d5072a 0x177c09882750162 0x1a6c0bc80070e12))) (q (q (w 0xc0444340738006 0x42c05c887d00e6 0x13c0298045017a 0x11e44894045801e) (w 0x13e37b8bff0f02 0xba4029c377063d 0x1ce0078139008a 0x3b443c4822b1e71)) (q (w 0x2c603581cf14de 0xd747258ef10759 0x2c405f8f6b0032 0x1ac0e78a6f1da2) (w 0x221c00cc0030dee 0x13bc0038097178a 0x2f1404b40b18bc6 0x3fdc4e58c228173)))))))) (q (q (q (q (q (q (q (w 0x21044a380af014a 0x177c0358007123e 0xc0ba81711126 0x18d444140a59102) (w 0x5c4052888110f6 0x29604b80b10172 0x208200cc0191789 0x222200ac529002a)) (q (w 0x333c55b40a5814a 0x23d201fc03f0a56 0xfc44340af9ab2 0x2bc001800710fa) (w 0x21f201fc007014a 0xfc052869b00ee 0x1cc44080070e12 0x25201fc00f008a))) (q (q (w 0x29203bca6f0c96 0x1140398007098e 0x3cdc6294095801e 0xc49c891305a2) (w 0x1bc5e987b0815f 0x28d44fd80af0b6a 0xe9463e81bf093a 0x1be03586f7189e)) (q (w 0x1bb403780151105 0x182400380a509c2 0x1cc01f80951102 0x2dc200ac00f008a) (w 0x3daa01fcea106ba 0x1c541c8843906ba 0x351401f86f713ee 0x178c04b806b18fa)))) (q (q (q (w 0x42c75886f709de 0x27bc871406f800e 0x1bdc5028599144e 0x236c316892a812b) (w 0x25c034887c812f 0x25434d8709110e 0x42c758806f00ba 0x3d72034c0070742)) (q (w 0x322c0a08c4f1a8a 0x1bc02e806900d6 0x1cc02286f71d62 0x1c00780150216) (w 0x560018308801f 0x3c43c804590b6 0x1a676a903480bb 0x225a007c00f10f1))) (q (q (w 0xa14417406f8006 0x21ea003c0071112 0x1c039c0030d6e 0x1ca003c08d0052) (w 0x3c046800700de 0xc35b400780ba 0xa66cf870c801f 0xa419e90e706f9)) (q (w 0x17632f8d3b0dbe 0x13c204ac70f13ed 0x25e3848939132a 0x23ac002c0051225) (w 0x18dc04a40a59172 0x65c63c8886815f 0x53443c856f015e 0x1a6c00385e3014a))))) (q (q (q (q (w 0x23aa052c01d0a66 0x2b8a057c8d7005e 0x28ac14f8e5d1e76 0x2bc2b78c090dee) (w 0x2c6003869b1116 0x237c4fb8bb90ead 0x1a6c057856f0162 0x262a057c0071116)) (q (w 0x19dc02782590b6a 0x1bdc4898735066a 0xc304869b000e 0x1c02027c88b015e) (w 0x24e45dc86f70692 0x13c45c8387116e 0x222c34d80070bc6 0x13e04c888b014a))) (q (q (w 0x2e641e48b8b13a5 0xa2052c8eb039e 0x1c1439082e305c2 0x34bc30288550246) (w 0x1c05280030a66 0x7431b85330cbe 0x2b4439a401d90f2 0x190c456867705be)) (q (w 0x1dfc3f240298562 0xaf45b283d90226 0xbb417986830c16 0x73c515802f1732) (w 0xa434d8887014b 0x21e400180070cbe 0x7604c804f003a 0x2202014c5330c09)))) (q (q (q (w 0x2200ec85b003a 0xe02004c5330762 0x24438828521ce 0xdca004c01d0132) (w 0x15bc4fb896d1812 0x260048880809f 0x23b4278870111c1 0x312419a83410076)) (q (w 0x222c2f186f7012e 0x1c43f403b800e 0x3042b28756812f 0xe04057c49d206a) (w 0x22241428f730de6 0x16c43a4809710fa 0xddc04c80090076 0x216c05a8879003a))) (q (q (w 0x166c2d98e588013 0x184a00ec6791ad6 0xee33c81cf1c76 0x24058c0072109) (w 0x73c6168eb28013 0x1e0c1dd8329171a 0x20d40bb838106fa 0x16c33c828e8173)) (q (w 0x28443dd814303b6 0x38a46298c510f3e 0x15b41a88bd3171a 0x16e001822d0ade) (w 0x16f42e0859b0605 0x2dd45f2810700b6 0x5dc1c0813d06fa 0x2e205ec09700b7)))))) (q (q (q (q (q (w 0x11bc0bb8381050a 0x5dc05e8b19180a 0x108205cc00910f2 0x2d444c040bd800e) (w 0x2e42b280bd08e6 0x2d841c840bd8006 0x1c544fb8b351892 0x1a6c2f1888b0dee)) (q (w 0x21ea05fc0bd012e 0x30b418140c18172 0x5c41b740cd8b82 0x334001873d0622) (w 0x1fc28c82270dea 0x158c3b8873d0372 0x2f405f865f0182 0xc0038009012e))) (q (q (w 0x28447e1847e817b 0x1fac468869f09f2 0x2cd46ac896d05a2 0x193c326885716ea) (w 0x234c49c89f70dee 0xc2d884cd11aa 0x2e405e809700e2 0x3f0c50840bf8012)) (q (w 0x193434f87eb09f2 0x25b462482d11112 0x27dc38a8b75166a 0x222c62586f71272) (w 0x2404b80bd0172 0x2fe00180bf000e 0x3962060c9e10fd5 0x300c21b867708b6)))) (q (q (q (w 0x19fc70940cd8bc6 0x4fc2da8103083a 0x3dac1cf80db1136 0x159c2b2806b093a) (w 0x116c2dc80c081a3 0x744438437019a 0x222444080d110fa 0x178c2b3856d08e6)) (q (w 0x76001806d0e12 0x31dc050804303e9 0x18b424184750d22 0x300c21b85c51056) (w 0xec43e88870bbe 0xee001806d1102 0x221c33b80511c95 0xf2403b8e590f2a))) (q (q (w 0xe7c2c8859518a6 0x28cc5dc89f50a86 0xfe4035849d19b6 0x2204420809b0076) (w 0x1b438485b10bc6 0x744448ccd0272 0x25c00380bf0102 0xc00480b9017a)) (q (w 0xe547a1400990f2 0x38dc2598640803b 0x6c435873b00ce 0xb9a01dc0030012) (w 0xc07840438006 0x1de00180f280a3 0x6aa04dc0030699 0xc16140a18006))))) (q (q (q (q (w 0x2f600182c48173 0x6ba05fc00306b1 0xc0dc40c18006 0x34600181bc819b) (w 0xd52069c00306c1 0xc52a40d58006 0x36600189dc81af 0x309206dc0030f51)) (q (w 0xc1a840dd8006 0x2ae00180aa81bf 0x2622072c00318d5 0xc60f40e78006) (w 0x3be0018b4481d3 0x3aa078c00307e5 0xc61c40eb8006 0x8e001802281e7))) (q (q (w 0x224a07ac00304b1 0xc63040f98006 0x3de00180f681fb 0x13aa018c0030061) (w 0xc0bc40ff8006 0x43e001855c8213 0x2182005c0030015 0xc44c41118006)) (q (w 0x222c01d88888007 0x44e01788da8077 0x44c08ac5310c09 0x25c03688810052) (w 0x28a014c03b0012 0x233481280a38a62 0x2408788810052 0xa604b806d1116)))) (q (q (q (w 0x1814297802f10c9 0x21ac09b844b10c6 0x1b400480070052 0x23da014c03b012e) (w 0xa447f8871022a 0x25c03680090076 0xbe00488828053 0x1a0c17683350631)) (q (w 0x156c37b8a2b0d0a 0x1c08781cf00da 0xa404c802f022a 0x28a014c85b012e) (w 0x28e445803b8e76 0x3e407a868d044d 0x28c4374113800e 0x1cec440807f0226))) (q (q (w 0x28e445806d0cbe 0x25b41a08349054d 0x7d2089c2bf1226 0x18847628113049a) (w 0x89208ac96d0cee 0x16a46c48b0901a2 0x8fc31585310246 0x1bb408a40d18dda)) (q (w 0x6c44385df0c56 0x25c014802f0146 0x28c06888d08147 0x28e017810f0052) (w 0xcf410281970085 0x44c15f826f038e 0x456003815a81a3 0x25c03680a31101))))))) (q (q (q (q (q (q (w 0x3b1450a81f48147 0x28c42d41178c42 0x2ad4078811c8147 0x14c42ef81230b52) (w 0x3c629880610dda 0x21c4017806d11ee 0x28c0148909012e 0x3440808c3e8233)) (q (w 0x4403b801b0e3a 0x244c19a8591023a 0x1bb408c888b0dee 0x234c03688f70a62) (w 0x28c4848871021e 0xa604b8029005e 0x2e12051cb7d09e9 0x34617686d30576))) (q (q (w 0x934714823101dd 0x7140fa8f19040e 0x3d476286210c8a 0x1bb431585df000e) (w 0x1bf42a387368233 0x38dc25980308237 0x42439d80670496 0xc6017888b07c2)) (q (w 0x1c43f84bb0129 0x4241f080310012 0x4e402940318a16 0xc608a80290062) (w 0x14bc30240538102 0x2420683f901da 0x19e0298031005e 0xbb434186d31f45)))) (q (q (q (w 0x73c5d5873513a6 0x24003803107ba 0x23540f288c68103 0x1d4445409591a2) (w 0xbc040809501db 0xa403380530062 0x178c00c88d68103 0x8ac0684019800e)) (q (w 0x29bc63e8ed10f12 0x6443e81cf00d6 0xa402980670062 0x7445940198102) (w 0x1342188433149a 0x19dc3468961044e 0x1bb40358c7d0232 0x231c2ef80f9047e))) (q (q (w 0x76285800911a2 0x1c07a8485022d 0x256376862b0bbe 0x1acc218844d1fed) (w 0x89c1c9804d0d62 0x251c04a868d01aa 0x8fc37685a9031a 0x1d0444385df01f2)) (q (w 0xbc00c8097003a 0x14c03380810062 0x21e444481150052 0x71c11880de8033) (w 0x22ca00ec2090416 0x33ec23186cf0146 0x19e46b587d50c26 0x296c48c4029839e))))) (q (q (q (q (w 0x40e4279403189a6 0x12541cb88250d4a 0xf340ea89850eaa 0x3e5c5f186cb0dfa) (w 0x19e45c6811f124e 0x14e2978078809b 0x272033c0ed10f5 0x47c43f81d5009a)) (q (w 0x1c2f18d5917c6 0x203a026c0190cf2 0x118c45985a11cde 0x1b2436586fd0c22) (w 0x1cd45ba89af020e 0xba03cc6791cd6 0x136285804d00ce 0x221c0268d590031))) (q (q (w 0x1e1c59e82ee809b 0x10a415d83410656 0x2f40214081930a 0x62c14a80d9044e) (w 0x238c3338aff1096 0x37840178019118e 0x113c1e18021004e 0x1c07f81090c02)) (q (w 0x10c404789d2812b 0xf241f581c50806 0x19dc33f861f0c42 0x3cb2047c6ed0a16) (w 0x23c08f8e6b171a 0x2f4074408fa0ae 0x62c3338295044e 0x33c404788d51092)))) (q (q (q (w 0x378404c8009012a 0x9c1ca864500e2 0x113c1e180210022 0x21c00381090c02) (w 0x3fc00c869b005e 0x9e02685df0262 0x424c15981c505d9 0x1c2433a822101d6)) (q (w 0x180407f844f004e 0x1bb404381311bc2 0x1c084804d0bbe 0x9e01780190d36) (w 0x216c01780f10099 0x21c43e408f9116 0x25600c869b010f 0x7345e98f8f1009))) (q (q (w 0x1ac5398843003a 0x1c7b9887f012a 0x64142802f0012 0x76013804d011e) (w 0x3da202cc05911c5 0x6045e2408f8916 0x9cc3d740958f1e 0xbac0a0409d84fa)) (q (w 0x1e3437e81810daa 0x12545088b150fd6 0x71c3d789910336 0x23c7898a73039a) (w 0x23e04a806b013a 0x19a04ec103027d 0x221a00ec02f003a 0x19e00c869b010e)))))) (q (q (q (q (q (w 0x40318fc30809 0x1b5415e8067019e 0x1fec81a83730a9a 0xd041b380410fca) (w 0x16447b98f7d0702 0x1d144898a290d02 0x142c34d85e312da 0xa141bb8709005e)) (q (w 0x7437b8027124e 0x12b474840638032 0x244c33f861a80cf 0x132051c94b12da) (w 0x6434d802f010e 0x1a7434f8a9e810f 0x244c63886771eea 0x1ac37b8c4f12da))) (q (q (w 0x2a6409182fe817b 0x14c40c387451092 0x1c24376885b021e 0x21c64580bd0d36) (w 0x2402685df0dda 0x7401780270a16 0x21e408a80630032 0x2200cc08d0013)) (q (w 0x9e42d801d802a 0x10ac39a81c51f4d 0x132436289bb0cee 0x2ea4697826d10b2) (w 0x18dc00c80090172 0x2434480874717de 0x9c004800b06ee 0x13240ca402f8032)))) (q (q (q (w 0x164413086c102da 0x2e345e982270cee 0x10ac09a83770646 0x33406f8b470172) (w 0xdf411c805d04da 0x25c09c8bff1752 0x197c00c80090016 0x2e1a026c8890c6e)) (q (w 0xdf40188721067a 0x25c004800b0de2 0x1765e280188063 0x174470865f0061) (w 0x2c003804d0a86 0x2401381350272 0x8c4438883005e 0x18dc03d40078012))) (q (q (w 0x2401180c91b92 0x11c437080dc805f 0x38843618e370d1e 0x9b4141883f0996) (w 0x4d41c085a90e76 0x2400c86f10016 0x1cec03f801d0cbe 0x1b842598470803b)) (q (w 0x1bc46cb825f1c6e 0xc632f873b0012 0x3a74541815d1095 0x1b0c0b7818b090e) (w 0x2d1c1318261008e 0xc406980d90856 0x8c05c826d0506 0x197c00c86f10016))))) (q (q (q (q (w 0x2409a873b00fe 0xbc00e83810b52 0x2224004800b1116 0x2c1c04007800e) (w 0x641428009003b 0x15cc4224007800e 0x1d642ab8bc509b2 0x44a011c0190bc6)) (q (w 0x1f4c3d780231c2e 0x30143d587950182 0x2ffc3c088a10bc6 0x240058097004e) (w 0x154011402f8032 0x1f4c060802f050a 0x30143d587af0f2a 0x9c450878117fe))) (q (q (w 0x2404b800b0bc6 0x2c444080070032 0x3c004400790f6 0x18c438d4007800e) (w 0x3942958b4c8013 0x13847068886801f 0x8e43e80198246 0x34bc024876d0bf5)) (q (w 0x48c0028019078a 0xc7c06b80030a5a 0x66003888b0132 0x1b740a48c290085) (w 0xf14694802d107a 0x14b409180252226 0x3dc07380d70006 0x29d2013c00709c2)))) (q (q (q (w 0x144079800f059a 0x3e012852b1a8e 0x21e400c802710b5 0x234200cc88110fe) (w 0x6c04883c916de 0x14b40918c590a3e 0x232446588630006 0x1c00c88cf0222)) (q (w 0x2ac025888a8033 0x50a007c00f000e 0x12c47180258cfa 0xdf45ba8be5045a) (w 0x1c0bb80ab1752 0x34543e18e5a805b 0x176c7a981c117a6 0xcb4442887d01be))) (q (q (w 0x8e45ba8be5166a 0x5dc05591290702 0x3c0168709000e 0x1d72007c01910f2) (w 0x137c3f887b30fda 0xb600381770156 0x3aca007c00f10fd 0x34542ed81db1062)) (q (w 0x38a45c68c2d005a 0x41c11680df0dfe 0xdf45ba8be5166a 0x23cc0258ba9027a) (w 0x2ac0bb800f1176 0x220c43d80070032 0x114055808c801f 0x220c00780070033))))))))) (q (q (q (q (q (q (q (w 0xb60558862801f 0x9c4458d590045 0x1a4a011c00f10b6 0x12741e285c10042) (w 0x14b42b2802307f2 0x3dc07380d70006 0xe003800f10b6 0x21e402f8d590659)) (q (w 0x5dc1c0828104ee 0x1c00780030156 0x21ec441888110fe 0x234142801c8007) (w 0x2332007c00f0006 0x54046800f005a 0x2e32001c0070006 0x1cda007c0df139a))) (q (q (w 0x762b285b507ee 0x3a010c0071109 0x15646418be508d6 0x2cd41c0837d0472) (w 0x31243ab400f873a 0x8e37b856f0e22 0x264208009110d 0x102c19e820106f5)) (q (w 0x16d42dc801d13a6 0x21f41ce800f197a 0x222c69780090042 0x294011885b1112) (w 0x2643c80990006 0x3e7a28c0718e1 0x204c31187e1176d 0x1cd423485a11f02)))) (q (q (q (w 0x159408d83f70e6e 0x24441401d873a 0x1ca433890528013 0x1c8428f80c50e56) (w 0x48c1fc8533175e 0x2bc46e4023800e 0xdc41b4027800e 0x4345a79035148a)) (q (w 0x8c013887d093a 0x13c1c0833d1116 0x6c1428f730cf6 0x1bcc34d874909de) (w 0x216c0018b350012 0x21e2004c88310f2 0x220c00380ab00b6 0x92001c0030012))) (q (q (w 0x2dd41c0823917ca 0x64001887a8013 0xe4408883000e 0x2ac053401980e2) (w 0x220c00c80070006 0x1f1c5a4809a8007 0x15347e48b2b0bca 0x1c544898c710e3a)) (q (w 0x1bdc49c8ca10e22 0x2745da4019980e 0x27840c080651686 0x8e21487eb0f22) (w 0x961d389f91e99 0xc6a280890005 0x189c800847a8007 0x220a013c10b1cd6))))) (q (q (q (q (w 0x136c57b40038006 0x36c0d18c330daa 0x1ac1ed402d8eb2 0x137471281410482) (w 0x3432017ce89020a 0x14bc26282290d12 0xc600381930e76 0x11e003801b10d9)) (q (w 0x5fc2e6816112e1 0xec44440498e76 0x38dc687403b8006 0x216a025c18b0e86) (w 0xee440888b0076 0x136001873b1619 0xbb4009803312e5 0x9bc0e38209040a))) (q (q (w 0xec002811308f6 0x5443c40058042 0x6c0018531000a 0x24da002c85b1102) (w 0x1cec71b87250966 0x4e06c829d01b2 0x1642d80050169 0xc2d480311115)) (q (w 0xc024888a802b 0x38c322804c8063 0x159400984cb055a 0x21f400482150582) (w 0x54018887f1116 0x2601080050006 0x242c2d486310071 0x3841e340138a5e)))) (q (q (q (w 0x14bc006863107ca 0x221c0038003098a 0x2429786050026 0x59c44540138006) (w 0x2cac87640158006 0x3d3417682f3114e 0xc62ed81cf0116 0x188c5ec811b15e9)) (q (w 0x1ac5d980338822 0xc2d888e315e6 0x12a01cc0070042 0xca01dc84b0b52) (w 0xec0358bb3073a 0xc444390b90072 0x24009801510fe 0x8400280030b62))) (q (q (w 0x16c4603861a8013 0x25b448984690006 0xbac55540138042 0x153408086d50a3e) (w 0xf7c43e808105ea 0x11a42c885db053e 0x1bdc19a896d1226 0x21fc00685290042)) (q (w 0x5600180050026 0x11ec44381011f49 0x1644009887f002a 0x2401080031226) (w 0x26ac01a88788013 0xc44585a90a5e 0x5600480928027 0x5443c800b0901)))))) (q (q (q (q (q (w 0x4e00480050026 0x22e2018c0570005 0x22da019c0030106 0xd600185b1001e) (w 0xf5430b856b0aad 0x147c5d78039980e 0x30143d785a9026a 0x21e4005878117fe)) (q (w 0xc1fc852f0062 0x235a01dc6f71b96 0xc019836500de 0xe40894033800a) (w 0x1e045ff8c050f5e 0xec01980350016 0x840028dcb002a 0x2600986f70012))) (q (q (w 0xc004895110f5 0x250c2d480b28027 0x16c41ee852912e2 0x339a00ac003204a) (w 0x1594071807d15ea 0x104424386230b26 0x1d4038806b1766 0x16400a839d10f6)) (q (w 0x1400185b1204a 0x5600980210012 0x21ec3a08b3b10fd 0x231a019c0030012) (w 0xc2d8800f00e2 0x15ac638400f8042 0x301c00185b10032 0xcc0078021000a)))) (q (q (q (w 0x160048013002a 0x14054800910f5 0x340a002c8891102 0x2c2453e80f30ba6) (w 0x14a427085a90b8e 0x3e3298f648013 0x183c0a383ed1255 0x42c73582f31de6)) (q (w 0x12009c50b015a 0x21e400ac021004e 0x21ec04680050026 0x222a009c09900e2) (w 0x6628585b1007a 0xaa013c0890009 0x21e400289130b3e 0x1141bb831f01ee))) (q (q (w 0x142c0ad8013004e 0xb74016402b800a 0x176c1ef816b1ce2 0x1eac00286f70042) (w 0x3014508402d8f5e 0x1ec43d587e5005e 0x1e04016802f9d12 0x372c0058e8917fe)) (q (w 0x5400280210dee 0x9c015801510f2 0x6400140158026 0x216a00cc015000a) (w 0xae00a8027816a 0xe6463e87e7016d 0x1d0400b887d00d6 0x42c758800310f6))))) (q (q (q (q (w 0x3f5a00bc0050042 0x25746108ea10d9e 0x16c400b819d0e2a 0x3ac437b800300da) (w 0x21e400280210216 0x64015887f00e6 0x4c002806d002a 0x4e33d80059112)) (q (w 0x56297853b10d1 0x7c02180bf1d39 0x20f42fd82650dd2 0x2c241f88cc100ee) (w 0x4c44380610dda 0x14c400d81231346 0xc2d48377030e 0x21e4445817f10b6))) (q (q (w 0x5e07d88868027 0x17546dc85450b41 0x5c142838102e2 0x16444ca83671032) (w 0x25b448986810cfe 0xc00285b11ab2 0x1434d87090e8a 0x282c1be401786ee)) (q (w 0x6600189131272 0x5400980171101 0xf2c43340158006 0x21a4436800d0c8e) (w 0x1bdc0028003002a 0x133a006c0070026 0x191c05d890300c2 0x1754317903502fa)))) (q (q (q (w 0xa141c081710082 0x1a041a485910036 0x35644b680191226 0x14c4002869b0b62) (w 0x1c243a280070006 0x22041bb80050d36 0x3642d800d0026 0x2c0028b290119)) (q (w 0x14a006c00d0027 0x560018005029e 0x5e002869b0109 0x5c43f8079110d) (w 0x3400280030b62 0x660048002802f 0x16c419e801d09f1 0xbca00dc39d0006))) (q (q (w 0x102c01b813b1cfa 0xe745ba839f0806 0x1a8c51f8734803b 0xdec13b801d0d42) (w 0x21f41ce801b06fa 0x5c304801910fe 0x34010888b002a 0x4e418f8879000a)) (q (w 0x3dd2006c377001a 0xd9c40c85a1025e 0x25b4340867f0196 0xc2d88d591226) (w 0x4c003800d000a 0x1d445f400d9102 0x16c448388cf0436 0x3443d4013800e))))))) (q (q (q (q (q (w 0x5e03888b4802b 0x663aa87930141 0x5c00180ed0029 0x21e200bc08d001a) (w 0x4c0028017165e 0x17ea00dc003001a 0x1644ff83c91a3a 0x16a409189a31612)) (q (w 0x3f41938187082a 0x1d443188d10a62 0x1c00185b11116 0x16c400483dc803b) (w 0x157c1ad401f813e 0x14bc53f8db917e6 0x1b241d2402b8b52 0x1ac04e808f0f5e))) (q (q (w 0xc2d88005012a 0x1f3420884950186 0x2bcc0358bb3050e 0x7c4a1802b00b2) (w 0x7400a80751216 0x1400b809f0d36 0xc2d8800d0026 0x1cc43c80070036)) (q (w 0x35640024013801a 0x53c00140158026 0x2443f4017910e 0x6e00a88870006) (w 0x5c00d845110f9 0x4c00a8021000a 0x23a42948066802b 0x35ac01481cf0b22)))) (q (q (q (w 0xc00285b10cf2 0x15944524017800e 0x2c2408086bd0022 0xf94552851f031a) (w 0x4c002852f14fe 0x240c001800d119e 0x23a2008c007002e 0x28c00380030012)) (q (w 0x5c481801111ba 0x1400185b1117e 0x2600380150026 0x8a008c00d004d) (w 0x16c40078f0d004a 0x191c753800d0006 0x3e00280130dee 0x1ac01f8f751225))) (q (q (w 0x16c4007803110fa 0x1bdc3238ea70006 0x5400480111386 0x2643c80050026) (w 0x2204004800d00e5 0xbb2006c0890013 0x6436880011f1a 0x39c41ae8c210bda)) (q (w 0x244c1a083490d02 0x191c4fb8f1912da 0x146ac86f70012 0x115c46e4001801a) (w 0x240c023892b018e 0x146ac80090002 0x1a2000c007001a 0x3dcc1c083410082))))) (q (q (q (w 0x28a434085910b3a 0x4142896d1226 0xddc3a280090006 0x3438480050d36) (w 0x1e046800190f2 0x2ffc6ac802f0089 0xa1418b83830682 0x14000800b000e)) (q (w 0xffa000c00d0012 0x16c429f80ef06ba 0x3f74753800300da 0x2400686470dee) (w 0x42c758857d000a 0x143238f190002 0x840138009001a 0x1ca001c8790002))) (w 0x30002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h28 h31 h44 h52 h58 h59 h60 h63 h64 h78 h79 h92 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690492 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,Z1831,(R Z2589 u122 122)⟩,⟨⟨Z180,(R (R Z3951 u14 14) u78 78),Z180,Z180⟩,Z1197,(R u101 Z1999 101),(R u63 Z2815 63)⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,Z1384,(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2358,Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),Z1870,Z2642⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4032,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1220,Z2030,Z2869⟩,⟨(R u79 Z544 79),(R (R u92 Z1446 92) u124 124),Z2219,Z3199⟩,⟨Z898,Z1728,(R Z2404 u15 15),Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3896 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),(R u37 Z1914 37),(R Z2698 u124 124)⟩,⟨⟨(R Z375 u136 136),Z4058,(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1256 u17 17),Z2052,Z2908⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1504,(R Z2274 u124 124),Z3310⟩,⟨(R Z932 u81 81),Z1758,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩⟩,⟨⟨⟨Z156,Z3924,Z156,Z156⟩,(R u85 Z1167 85),(R u37 Z1961 37),Z2791⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1326 92),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨(R u79 Z761 79),Z1544,(R u101 Z2322 101),Z3351⟩,⟨Z967,Z1797,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2594⟩,⟨⟨Z184,(R (R Z3957 u14 14) u78 78),Z184,Z184⟩,Z1202,Z2016,(R Z2829 u53 53)⟩,⟨⟨Z521,Z4150,Z521,Z521⟩,(R u92 Z1423 92),(R Z2169 u122 122),Z3158⟩,⟨(R u79 Z811 79),(R u92 Z1639 92),Z2369,Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3814,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2646⟩,⟨⟨Z332,Z4039,Z332,Z332⟩,Z1224,Z2035,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z548,(R u21 Z1456 21),Z2250,(R Z3206 u122 122)⟩,⟨Z903,(R Z1734 u33 33),(R u79 Z2415 79),Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z2765⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,(R u121 Z1274 121),Z2056,(R u57 Z2923 57)⟩,⟨(R u92 Z605 92),Z1515,(R u37 Z2281 37),(R (R Z3315 u124 124) u127 127)⟩,⟨Z942,Z1765,Z2474,Z3603⟩⟩,⟨⟨⟨Z160,Z3930,Z160,Z160⟩,(R u85 Z1171 85),(R u37 Z1972 37),Z2795⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨(R u79 Z773 79),(R u79 Z1582 79),Z2332,Z3372⟩,⟨Z971,Z1801,Z2551,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3753,Z35,Z35⟩,(R u92 Z1024 92),Z1849,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z188,Z4019,Z188,Z188⟩,Z1206,Z2021,Z2851⟩,⟨(R Z533 u15 15),(R u92 Z1431 92),Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z822,(R u92 Z1650 92),Z2382,Z3475⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,(R u21 Z1081 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2679⟩,⟨⟨Z336,Z4043,Z336,Z336⟩,Z1230,Z2044,Z2889⟩,⟨(R u79 Z555 79),(R u85 Z1482 85),Z2256,(R u63 Z3225 63)⟩,⟨Z921,Z1750,Z2435,Z3525⟩⟩,⟨⟨⟨Z139,Z3909,Z139,Z139⟩,(R u21 Z1133 21),(R u101 Z1938 101),Z2769⟩,⟨⟨Z405,Z4072,Z405,Z405⟩,Z1288,Z2061,(R u57 Z2927 57)⟩,⟨(R u79 Z656 79),(R Z1525 u14 14),(R u101 Z2304 101),Z3321⟩,⟨Z946,Z1774,Z2484,Z3633⟩⟩,⟨⟨⟨Z172,Z3936,Z172,Z172⟩,Z1188,(R u101 Z1985 101),Z2799⟩,⟨⟨Z495,Z4124,Z495,Z495⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2122,(R u121 Z3041 121)⟩,⟨Z777,(R u79 Z1591 79),Z2343,Z3385⟩,⟨Z981,Z1811,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),Z1866,Z2627⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4025,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1216,Z2025,(R (R Z2858 u117 117) u127 127)⟩,⟨(R u79 Z539 79),(R (R u92 Z1442 92) u124 124),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3186⟩,⟨Z894,Z1724,(R u63 Z2388 63),Z3496⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z2686⟩,⟨⟨(R Z349 u69 69),Z4054,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),Z2048,Z2899⟩,⟨Z565,(R u85 Z1493 85),Z2264,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z927,Z1754,Z2450,Z3548⟩⟩,⟨⟨⟨Z151,Z3916,Z151,Z151⟩,(R u85 Z1156 85),Z1957,(R Z2776 u53 53)⟩,⟨⟨(R u1 Z421 1),Z4104,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨(R u79 Z751 79),Z1533,(R u101 Z2313 101),Z3325⟩,⟨(R Z957 u17 17),(R Z1787 u33 33),Z2488,Z3641⟩⟩,⟨⟨⟨Z176,(R (R Z3945 u14 14) u78 78),Z176,Z176⟩,Z1193,(R u101 Z1995 101),(R u63 Z2811 63)⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,(R u92 Z1370 92),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z797,Z1620,(R Z2353 u14 14),Z3425⟩,⟨(R Z988 u81 81),Z1818,Z2580,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1001,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2591 u122 122)⟩,⟨⟨Z181,(R (R Z3952 u14 14) u78 78),Z181,Z181⟩,Z1199,(R u101 Z2000 101),(R u63 Z2823 63)⟩,⟨⟨Z515,Z4141,Z515,Z515⟩,Z1393,(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨(R u79 Z808 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2361,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1062 85),(R u37 Z1873 37),Z2643⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4034,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1221,Z2031,Z2875⟩,⟨(R u79 Z545 79),Z1447,Z2220,Z3200⟩,⟨Z899,Z1729,Z2409,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3900,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R Z1931 u166 166),(R Z2699 u124 124)⟩,⟨⟨(R Z376 u136 136),Z4061,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u121 Z1265 121),Z2053,Z2909⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1507,(R Z2275 u124 124),(R (R Z3311 u124 124) u127 127)⟩,⟨(R Z934 u81 81),(R Z1760 u97 97),Z2462,Z3561⟩⟩,⟨⟨⟨Z157,Z3925,Z157,Z157⟩,(R u85 Z1168 85),(R u37 Z1969 37),Z2792⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1328 92),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨(R u79 Z768 79),(R Z1547 u78 78),Z2325,Z3353⟩,⟨Z968,Z1798,Z2541,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2606⟩,⟨⟨Z185,(R (R Z3959 u14 14) u78 78),Z185,Z185⟩,Z1203,Z2017,Z2838⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,(R u92 Z1425 92),Z2170,Z3166⟩,⟨(R u79 Z812 79),(R u92 Z1643 92),Z2372,Z3470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u101 Z1889 101),Z2674⟩,⟨⟨Z333,Z4040,Z333,Z333⟩,Z1226,Z2036,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z550 79),(R (R Z1470 u31 31) u157 157),Z2251,(R Z3207 u122 122)⟩,⟨(R Z904 u17 17),(R Z1735 u33 33),(R u79 Z2417 79),Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u101 Z1935 101),Z2766⟩,⟨⟨Z402,Z4069,Z402,Z402⟩,(R u121 Z1277 121),Z2057,(R u57 Z2924 57)⟩,⟨Z613,Z1518,(R u37 Z2284 37),Z3317⟩,⟨Z943,Z1770,Z2477,Z3604⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,Z1180,(R u37 Z1973 37),Z2796⟩,⟨⟨(R u65 Z450 65),Z4117,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,(R u121 Z2109 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z774 79),Z1584,Z2335,Z3373⟩,⟨Z972,Z1808,Z2560,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1027,Z1850,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z191,Z4022,Z191,Z191⟩,Z1213,Z2022,(R (R Z2853 u117 117) u127 127)⟩,⟨(R Z534 u15 15),(R u92 Z1432 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z823,Z1656,Z2383,Z3488⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),Z1905,Z2680⟩,⟨⟨(R u79 Z343 79),Z4046,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1235,Z2045,Z2895⟩,⟨(R u79 Z556 79),(R u85 Z1487 85),Z2258,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z922,Z1751,Z2437,Z3545⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R u21 Z1141 21),(R u101 Z1939 101),Z2770⟩,⟨⟨Z406,Z4075,Z406,Z406⟩,Z1293,Z2064,(R u57 Z2928 57)⟩,⟨(R u79 Z657 79),(R Z1526 u14 14),(R u101 Z2307 101),Z3322⟩,⟨Z953,Z1775,Z2485,Z3635⟩⟩,⟨⟨⟨Z173,Z3938,Z173,Z173⟩,Z1189,(R u101 Z1986 101),(R Z2802 u117 117)⟩,⟨⟨Z499,Z4125,Z499,Z499⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3050 u124 124) u127 127)⟩,⟨Z794,(R u79 Z1596 79),Z2346,Z3386⟩,⟨Z982,(R Z1813 u97 97),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),Z1867,Z2630⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4026,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1217,Z2026,Z2859⟩,⟨Z541,(R (R u92 Z1443 92) u124 124),Z2211,Z3188⟩,⟨Z895,Z1725,(R u63 Z2390 63),Z3498⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1105 85),(R u37 Z1910 37),Z2689⟩,⟨⟨Z353,Z4055,Z353,Z353⟩,(R u57 Z1248 57),Z2049,Z2901⟩,⟨Z570,Z1496,Z2267,Z3304⟩,⟨Z928,Z1755,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3550⟩⟩,⟨⟨⟨Z152,(R (R Z3918 u14 14) u78 78),Z152,Z152⟩,(R u85 Z1158 85),Z1958,(R Z2777 u53 53)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4105,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨(R u79 Z752 79),Z1537,(R u101 Z2316 101),Z3326⟩,⟨(R Z959 u17 17),(R Z1788 u33 33),(R u57 Z2490 57),Z3642⟩⟩,⟨⟨⟨Z177,(R (R Z3946 u14 14) u78 78),Z177,Z177⟩,Z1194,(R u101 Z1996 101),Z2812⟩,⟨⟨(R Z506 u78 78),Z4133,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u92 Z1372 92),Z2144,(R u57 Z3112 57)⟩,⟨(R (R Z798 u14 14) u15 15),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2354 u14 14),Z3427⟩,⟨Z989,Z1819,Z2583,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3743,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z1841 u52 52) u164 164),(R Z2592 u122 122)⟩,⟨⟨Z182,(R (R Z3953 u14 14) u78 78),Z182,Z182⟩,Z1200,Z2009,(R u63 Z2824 63)⟩,⟨⟨Z516,Z4144,Z516,Z516⟩,(R u92 Z1421 92),(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨(R u79 Z809 79),(R u92 Z1633 92),Z2366,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u37 Z1875 37),Z2644⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4035,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1222,Z2033,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z546,(R u21 Z1452 21),Z2221,Z3204⟩,⟨Z900,Z1730,(R u79 Z2412 79),Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),(R u101 Z1932 101),Z2753⟩,⟨⟨(R Z377 u136 136),Z4063,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u121 Z1268 121),Z2054,Z2910⟩,⟨(R u92 Z594 92),Z1511,Z2276,(R (R Z3312 u124 124) u127 127)⟩,⟨Z936,(R Z1761 u97 97),Z2467,Z3598⟩⟩,⟨⟨⟨Z158,Z3928,Z158,Z158⟩,(R u85 Z1169 85),(R u37 Z1970 37),Z2793⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1331,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨(R u79 Z771 79),(R Z1550 u78 78),Z2329,Z3357⟩,⟨Z969,Z1799,Z2547,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1017 92),Z1845,Z2607⟩,⟨⟨Z186,Z4017,Z186,Z186⟩,Z1204,Z2019,Z2839⟩,⟨⟨Z528,Z4163,Z528,Z528⟩,(R u92 Z1426 92),Z2183,Z3168⟩,⟨(R u79 Z813 79),(R u92 Z1644 92),(R Z2377 u78 78),Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u101 Z1891 101),Z2676⟩,⟨⟨(R u79 Z334 79),Z4041,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1227,Z2042,Z2887⟩,⟨(R u79 Z551 79),(R u85 Z1475 85),Z2253,(R Z3209 u122 122)⟩,⟨(R Z906 u17 17),(R Z1737 u33 33),(R u79 Z2421 79),Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u101 Z1936 101),Z2767⟩,⟨⟨Z403,Z4070,Z403,Z403⟩,(R u121 Z1280 121),Z2058,(R u57 Z2925 57)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1521 u14 14),(R u37 Z2287 37),Z3318⟩,⟨Z944,Z1771,Z2482,Z3613⟩⟩,⟨⟨⟨Z163,Z3932,Z163,Z163⟩,Z1182,(R u37 Z1974 37),Z2797⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R Z2112 u97 97),(R u121 Z3039 121)⟩,⟨(R u79 Z775 79),(R u79 Z1585 79),Z2340,Z3375⟩,⟨Z979,Z1809,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3755,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1029 92),Z1862,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z192,Z4023,Z192,Z192⟩,Z1214,Z2023,(R (R Z2854 u117 117) u127 127)⟩,⟨(R Z537 u15 15),(R u92 Z1434 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z829 u78 78),Z1712,(R u63 Z2385 63),Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1084 21),(R u37 Z1906 37),Z2683⟩,⟨⟨(R u79 Z344 79),Z4050,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1239 57),Z2046,Z2897⟩,⟨(R u79 Z557 79),(R u85 Z1488 85),Z2260,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z924,Z1752,Z2439,Z3546⟩⟩,⟨⟨⟨Z149,Z3911,Z149,Z149⟩,(R u21 Z1142 21),(R u101 Z1940 101),Z2771⟩,⟨⟨(R u1 Z417 1),Z4077,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z660 79),Z1527,(R u101 Z2310 101),Z3323⟩,⟨Z954,Z1782,Z2486,Z3637⟩⟩,⟨⟨⟨Z174,(R (R Z3943 u14 14) u78 78),Z174,Z174⟩,Z1190,(R u101 Z1987 101),(R Z2803 u117 117)⟩,⟨⟨Z500,Z4126,Z500,Z500⟩,(R u92 Z1368 92),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3105⟩,⟨Z795,(R Z1601 u127 127),(R Z2351 u14 14),Z3422⟩,⟨(R Z983 u81 81),(R Z1814 u97 97),Z2573,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3767,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1050 21),Z1868,Z2639⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4027,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1218,Z2028,Z2862⟩,⟨Z542,(R (R u92 Z1444 92) u124 124),Z2217,Z3192⟩,⟨Z896,Z1726,(R u63 Z2394 63),Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u37 Z1911 37),Z2692⟩,⟨⟨Z371,Z4056,Z371,Z371⟩,(R u57 Z1251 57),Z2050,Z2906⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1500,(R Z2272 u124 124),Z3305⟩,⟨Z929,Z1756,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3551⟩⟩,⟨⟨⟨Z154,Z3922,Z154,Z154⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R Z2778 u53 53)⟩,⟨⟨(R u65 Z434 65),Z4106,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1317 92),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨(R u79 Z753 79),Z1539,(R u101 Z2317 101),Z3327⟩,⟨(R Z960 u17 17),(R Z1791 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3644⟩⟩,⟨⟨⟨Z178,(R (R Z3949 u14 14) u78 78),Z178,Z178⟩,Z1195,(R u101 Z1997 101),Z2813⟩,⟨⟨(R Z507 u78 78),Z4134,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u92 Z1373 92),Z2150,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z2355 u14 14),Z3428⟩,⟨Z990,Z1822,Z2586,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3745,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2593 u122 122)⟩,⟨⟨Z183,(R (R Z3954 u14 14) u78 78),Z183,Z183⟩,Z1201,Z2011,(R u63 Z2826 63)⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,(R u92 Z1422 92),(R Z2168 u122 122),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u79 Z810 79),(R u92 Z1637 92),Z2367,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1879 37),Z2645⟩,⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1223,Z2034,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z547,(R u21 Z1455 21),Z2222,(R Z3205 u122 122)⟩,⟨Z901,Z1732,Z2413,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z2764⟩,⟨⟨Z400,Z4067,Z400,Z400⟩,(R u121 Z1271 121),Z2055,Z2911⟩,⟨(R u92 Z603 92),Z1513,(R u37 Z2278 37),(R (R Z3313 u124 124) u127 127)⟩,⟨Z941,(R Z1763 u97 97),Z2473,Z3601⟩⟩,⟨⟨⟨Z159,Z3929,Z159,Z159⟩,(R u85 Z1170 85),(R u37 Z1971 37),Z2794⟩,⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1339 u122 122),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨(R u79 Z772 79),Z1580,Z2330,Z3359⟩,⟨Z970,Z1800,Z2548,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3752,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u92 Z1020 92),Z1846,Z2613⟩,⟨⟨Z187,Z4018,Z187,Z187⟩,Z1205,Z2020,Z2842⟩,⟨Z532,(R u92 Z1428 92),Z2185,Z3178⟩,⟨Z821,Z1646,(R Z2379 u78 78),Z3473⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,(R u21 Z1080 21),(R u101 Z1895 101),Z2677⟩,⟨⟨(R u79 Z335 79),Z4042,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1228,Z2043,Z2888⟩,⟨Z554,(R u85 Z1481 85),Z2254,(R Z3210 u122 122)⟩,⟨(R Z908 u17 17),Z1749,(R u79 Z2426 79),Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u101 Z1937 101),Z2768⟩,⟨⟨Z404,Z4071,Z404,Z404⟩,(R Z1282 u81 81),Z2060,(R u57 Z2926 57)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1524 u14 14),(R u37 Z2290 37),Z3319⟩,⟨Z945,Z1773,Z2483,Z3632⟩⟩,⟨⟨⟨Z164,Z3933,Z164,Z164⟩,Z1187,(R Z1983 u167 167),Z2798⟩,⟨⟨Z489,Z4122,Z489,Z489⟩,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2117,(R u121 Z3040 121)⟩,⟨(R u79 Z776 79),(R u79 Z1587 79),Z2341,Z3384⟩,⟨Z980,Z1810,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1038,Z1865,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z193,Z4024,Z193,Z193⟩,Z1215,Z2024,(R (R Z2856 u117 117) u127 127)⟩,⟨(R Z538 u15 15),(R u92 Z1437 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z883,Z1723,Z2387,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u37 Z1907 37),Z2685⟩,⟨⟨(R u79 Z346 79),Z4053,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1242 57),Z2047,Z2898⟩,⟨Z558,(R u85 Z1490 85),Z2262,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z925,Z1753,Z2444,Z3547⟩⟩,⟨⟨⟨Z150,Z3914,Z150,Z150⟩,(R (R Z1154 u31 31) u151 151),(R u101 Z1941 101),(R Z2775 u53 53)⟩,⟨⟨(R u1 Z420 1),Z4103,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1530,(R u101 Z2311 101),Z3324⟩,⟨Z956,Z1785,Z2487,Z3639⟩⟩,⟨⟨⟨Z175,(R (R Z3944 u14 14) u78 78),Z175,Z175⟩,Z1191,(R u101 Z1988 101),Z2806⟩,⟨⟨Z501,Z4129,Z501,Z501⟩,(R u92 Z1369 92),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z796,Z1606,(R Z2352 u14 14),Z3424⟩,⟨(R Z985 u81 81),(R Z1817 u97 97),Z2579,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3769,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1869,Z2641⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4030,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1219,Z2029,Z2863⟩,⟨(R u79 Z543 79),(R (R u92 Z1445 92) u124 124),Z2218,Z3193⟩,⟨Z897,Z1727,(R u63 Z2399 63),Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3895,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u37 Z1913 37),(R Z2697 u124 124)⟩,⟨⟨Z373,Z4057,Z373,Z373⟩,(R u57 Z1254 57),Z2051,Z2907⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1501,(R Z2273 u124 124),Z3306⟩,⟨(R Z930 u81 81),Z1757,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3557⟩⟩,⟨⟨⟨Z155,Z3923,Z155,Z155⟩,(R u85 Z1166 85),(R u37 Z1960 37),Z2790⟩,⟨⟨(R u65 Z437 65),Z4107,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1325 92),(R Z2086 u33 33),(R u121 Z2939 121)⟩,⟨(R u79 Z755 79),Z1541,(R u101 Z2320 101),Z3328⟩,⟨(R Z962 u17 17),Z1796,(R u121 Z2516 121),Z3645⟩⟩,⟨⟨⟨Z179,(R (R Z3950 u14 14) u78 78),Z179,Z179⟩,Z1196,(R u101 Z1998 101),(R u63 Z2814 63)⟩,⟨⟨(R Z510 u78 78),Z4137,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u92 Z1375 92),Z2161,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R Z800 u14 14) u15 15),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2356,Z3430⟩,⟨Z992,Z1825,(R Z2588 u122 122),Z3704⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
