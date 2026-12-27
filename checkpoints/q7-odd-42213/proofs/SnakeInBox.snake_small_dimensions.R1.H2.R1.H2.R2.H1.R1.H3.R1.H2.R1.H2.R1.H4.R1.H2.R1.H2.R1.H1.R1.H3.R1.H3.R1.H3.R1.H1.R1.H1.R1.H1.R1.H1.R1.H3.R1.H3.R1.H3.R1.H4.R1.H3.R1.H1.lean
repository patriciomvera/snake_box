import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2722759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214362166) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 14966989007) (lf 1007667)) (node (lf 684626317392527492) (lf 1466419) (lf 999917328870719638) (lf 17249018081)) (node (lf 10256777027746147745798) (lf 4094009373) (lf 17114587351) (lf 3162443)) (node (lf 1297054836503805968) (lf 6912794631) (lf 66527500755045) (lf 12080021532))) (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 7584096337) (lf 16712114405)) (node (lf 13892968591) (lf 32988906012692) (lf 8255168603) (lf 3227925)) (node (lf 14429905047) (lf 1564847) (lf 141302345474257) (lf 3342691)) (node (lf 811043) (lf 57179302821896) (lf 1925227) (lf 12080930868))) (node (node (node (lf 1105927) (lf 15772336214) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 1794259) (lf 1007675)) (node (lf 14161191059) (lf 34638307581975) (lf 53332555702301) (lf 3309861)) (node (lf 720660063086346376) (lf 17248526513) (lf 55531981545509) (lf 100065222246416)) (node (lf 125906229502117) (lf 1925339) (lf 7315693613) (lf 1925283))) (node (node (node (lf 13356032135) (lf 139653278580836) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 1761367) (lf 69827176546398)) (node (lf 10268876947) (lf 4228341787) (lf 12913288357932669026382) (lf 3309873)) (node (lf 51131384602653) (lf 1728707) (lf 61029808136231) (lf 98966247473176)) (node (lf 127004935774343) (lf 13758931085) (lf 140203773452495) (lf 1925288)))) (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 876591) (lf 16040714439) (lf 67076786634802)) (node (lf 112711552868493) (lf 3959873587) (lf 136904298930391) (lf 3195139)) (node (lf 118207768879251) (lf 103916332548268) (lf 53332690051105) (lf 3293515)) (node (lf 15100813465) (lf 127008023109831) (lf 8121032807) (lf 14362001436))) (node (node (node (lf 4630814725) (lf 1597547) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 123709085573265) (lf 16443547829)) (node (lf 7674566190327676371080) (lf 99517816152213) (lf 14832853203) (lf 3227927)) (node (lf 18143619768341) (lf 140200551866551) (lf 9445746397716005191888) (lf 3244399)) (node (lf 1859747) (lf 745549) (lf 1007723) (lf 1335363))) (node (node (node (lf 2617434119) (lf 125359358771296) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 14832836819) (lf 17114816699)) (node (lf 7748434236364146507923) (lf 34088551759894) (lf 15101305051) (lf 3309863)) (node (lf 972865490711134344) (lf 140750240579760) (lf 468429893160960036) (lf 123154966773776)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 1957999) (lf 16644333688))) (node (node (node (lf 1677795335) (lf 136354877866086) (lf 1677795335) (lf 1677795335)) (lf 1450033) (lf 52232641372183) (lf 141304358985967)) (node (lf 12147957909) (lf 16845873339) (lf 15101321435) (lf 3211583)) (node (lf 14966595727) (lf 5167947781) (lf 495453140528185382) (lf 117657945423896)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 1144045712696983726) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 12214730806) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 8781650092566125265038) (lf 2007219)) (node (lf 9731956871) (lf 12148170899) (lf 15101272217) (lf 3293443)) (node (lf 100615582834823) (lf 1432179320012849198) (lf 53332622934048) (lf 3178845)) (node (lf 10805780625) (lf 1035941177349128326) (lf 8121098345) (lf 876572))) (node (node (node (lf 13221568645) (lf 16643981379) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 123159329751184) (lf 1153058410180968664)) (node (lf 7674638256168252833928) (lf 1098981675319574676) (lf 14967070875) (lf 3326235)) (node (lf 144128933447761928) (lf 17114325167) (lf 9445746397715736690848) (lf 3187075)) (node (lf 55528894275589) (lf 1695949) (lf 2056427) (lf 15033172003))) (node (node (node (lf 10134560903) (lf 15033303136) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 16443482329) (lf 8255152189)) (node (lf 29139004465171) (lf 104465887019174) (lf 53332690034775) (lf 3244331)) (node (lf 1270064576834273307) (lf 140750106263712) (lf 9003074085041039229092) (lf 15771762704)) (node (lf 56628540137479) (lf 7315628109) (lf 69826572574799) (lf 12215189558))) (node (node (node (lf 9739988966106397196292) (lf 16643981419) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1369155862660481040) (lf 51682885550102) (lf 1153061709118554334)) (node (lf 30238247673875) (lf 16845856923) (lf 140202833862863) (lf 3326271)) (node (lf 999903581619568790) (lf 13758931077) (lf 131407143297191) (lf 10201423896)) (node (lf 128104984289447) (lf 7449747535) (lf 62129722695729) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 62128917192783) (lf 1859795)) (node (lf 13892722831) (lf 6863008549520194945170) (lf 1794139) (lf 3244301)) (node (lf 14429642899) (lf 17114325179) (lf 123710025179345) (lf 3318163)) (node (lf 1335331) (lf 5436399625) (lf 136904835899561) (lf 17046683676))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 5839151123) (lf 140754200363224)) (node (lf 3025491222364862709779) (lf 1499191) (lf 6510321755) (lf 3293473)) (node (lf 17593863929864) (lf 12819243169) (lf 106993846205060452603936802) (lf 9663963152)) (node (lf 125905692598437) (lf 1695939) (lf 62129722662957) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 15301697636) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 1098999269854691476) (lf 8188035132)) (node (lf 29139004465157) (lf 855784546461073558) (lf 69825498701903) (lf 3178801)) (node (lf 33537319477275) (lf 680003) (lf 9003074085041038983332) (lf 10200776728)) (node (lf 96218610196615) (lf 15906513101) (lf 110621361578709332567834702) (lf 15033761888))) (node (node (node (lf 84122371432581) (lf 16643981424) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 47832447000599) (lf 4094124061) (lf 14967070935) (lf 3293509)) (node (lf 18143888220177) (lf 5839118407) (lf 1071984270166769830) (lf 139648178307096)) (node (lf 128104447385737) (lf 7449862223) (lf 508967238012370992) (lf 15772057652))))) (node (node (node (node (node (lf 155653) (lf 13087719478) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 16040730831) (lf 811091)) (node (lf 756683911430455428) (lf 3691421747) (lf 15101272279) (lf 141304291852512)) (node (lf 10256777044238822162438) (lf 11658617006051033448476) (lf 17114587343) (lf 3195211)) (node (lf 1297089471455658000) (lf 56630687948871) (lf 7047274597) (lf 12214255644))) (node (node (node (lf 4630585349) (lf 15435874371) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 6510223377) (lf 2040053)) (node (lf 927837190414786694) (lf 29140413874196) (lf 6376087579) (lf 3277077)) (node (lf 118209782145159) (lf 17114325167) (lf 123709890896033) (lf 3309933)) (node (lf 1351843) (lf 57179973926920) (lf 893035) (lf 12214255651))) (node (node (node (lf 1543577607) (lf 14362214486) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 1728659) (lf 8523833435)) (node (lf 12013723795) (lf 34088551858214) (lf 6510321693) (lf 3211559)) (node (lf 7969714099905612644488) (lf 17248526497) (lf 59930162274341) (lf 9664225296)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 110016382146554406048989228) (lf 917539))) (node (node (node (lf 7305658333200028598407) (lf 15435915366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 52232641470535) (lf 69827176546366)) (node (lf 12147925139) (lf 4501284810151336230938) (lf 12913288357382577635406) (lf 3326257)) (node (lf 51131384569877) (lf 1859779) (lf 495453140528414790) (lf 100065759117336)) (node (lf 127005875364007) (lf 15906611405) (lf 140203773452463) (lf 1376368)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 13893165199) (lf 2056437)) (node (lf 94567664820356) (lf 3691405331) (lf 123709622509721) (lf 3227907)) (node (lf 10268893319) (lf 1564735) (lf 53332689952801) (lf 3342667)) (node (lf 1319057) (lf 118211393151111) (lf 66528037642341) (lf 15033171996))) (node (node (node (lf 9463472261) (lf 1925315) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 123709085556881) (lf 2007221)) (node (lf 7674638247921714299016) (lf 103915996881045) (lf 16846135515) (lf 3277079)) (node (lf 13745439023113) (lf 12819292335) (lf 8302034753247350751392) (lf 3285391)) (node (lf 1351717) (lf 876623) (lf 1941739) (lf 1597603))) (node (node (node (lf 4764917767) (lf 126458870415456) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 14564352149) (lf 16846119099)) (node (lf 1220629) (lf 279253416822489110) (lf 15101305037) (lf 3326247)) (node (lf 972865490711117960) (lf 140750240579744) (lf 486445941139210276) (lf 125353990062096)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 69826572574823) (lf 17046683683))) (node (node (node (lf 1140924421) (lf 139653412798566) (lf 1140924421) (lf 1140924421)) (lf 62125695688721) (lf 51682885648454) (lf 141304358985919)) (node (lf 12147925125) (lf 12819325083) (lf 123710025162959) (lf 3244351)) (node (lf 14966513807) (lf 6778560517) (lf 131407277777063) (lf 123155503644696)) (node (lf 97318121824421) (lf 1695823) (lf 1076488969238724782) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 1712209) (lf 2056419)) (node (lf 96216999387271) (lf 12550856883) (lf 16711884953) (lf 3326211)) (node (lf 118207768879239) (lf 1432213954964701230) (lf 53332622835744) (lf 3211615)) (node (lf 123705863905425) (lf 1035945575395639430) (lf 136904835916005) (lf 1925148))) (node (node (node (lf 10000375941) (lf 16644595832) (lf 10000375941) (lf 10000375941)) (lf 11879686285) (lf 123159329734800) (lf 140754200461544)) (node (lf 1204243) (lf 1098977826827436180) (lf 14698569883) (lf 3178785)) (node (lf 17593863946260) (lf 12819341489) (lf 9445746396616225063072) (lf 3219847)) (node (lf 10773348923200854310916) (lf 1679555) (lf 1941613) (lf 15033720928))) (node (node (node (lf 11208302727) (lf 136354475212896) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 14564237461) (lf 7315628093)) (node (lf 15944596496389) (lf 104465887019158) (lf 69825498701915) (lf 3260715)) (node (lf 1270064576834265106) (lf 1597507) (lf 8707908163813707907236) (lf 9664593936)) (node (lf 10846928735012479320070) (lf 7315496973) (lf 69826572574767) (lf 1376323))) (node (node (node (lf 84122371432583) (lf 16644923512) (lf 84122371432583) (lf 84122371432583)) (lf 11879702697) (lf 122610110881991) (lf 1153061709118554302)) (node (lf 47830433718291) (lf 1548349) (lf 15101321423) (lf 3350935)) (node (lf 999903581619568782) (lf 15369543813) (lf 1071984270166999238) (lf 15771828248)) (node (lf 128104447402121) (lf 6375989319) (lf 62129722499121) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 15033172035) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 6510223437) (lf 1859763)) (node (lf 113811198713999) (lf 1482805) (lf 6376104027) (lf 3326221)) (node (lf 118209782145171) (lf 12819292335) (lf 141302345490649) (lf 3162467)) (node (lf 303139) (lf 5436383241) (lf 136355080093924) (lf 1376291))) (node (node (node (lf 13221666949) (lf 125358687682646) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 6107586579) (lf 2056315)) (node (lf 10134659219) (lf 34638307680295) (lf 53332555816989) (lf 3178789)) (node (lf 88520954929289) (lf 17248542897) (lf 15504023779) (lf 10939924496)) (node (lf 99517145063557) (lf 1794255) (lf 7584194637) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 15772450916) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 1098997070428668052) (lf 7248511036)) (node (lf 10182728842672787832836) (lf 4228358203) (lf 69825364451415) (lf 3211569)) (node (lf 51129237069845) (lf 811075) (lf 1892455) (lf 10200834072)) (node (lf 127005338443943) (lf 14027432077) (lf 110620845065368920025317422) (lf 15302197348))) (node (node (node (lf 92918464454789) (lf 17046683760) (lf 92918464454789) (lf 92918464454789)) (lf 11879686289) (lf 999917878962176150) (lf 141304358969569)) (node (lf 47832446984211) (lf 33538661785629) (lf 17114587355) (lf 3342661)) (node (lf 53328528777241) (lf 6912860231) (lf 1071983720075411622) (lf 286748)) (node (lf 792726454291169416) (lf 7449731087) (lf 508966138500743216) (lf 12080513076))))) (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 385069) (lf 14027448463) (lf 811059)) (node (lf 9887797121270329483268) (lf 3959857203) (lf 16711885015) (lf 3162371)) (node (lf 10268893331) (lf 12685107381) (lf 9371954918371161194702) (lf 3244363)) (node (lf 10805780625) (lf 56630687883271) (lf 66528037642343) (lf 548892))) (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 7583965201) (lf 16712114357)) (node (lf 26940249612297) (lf 32988905898004) (lf 4501428942933745877018) (lf 3162391)) (node (lf 7896026202252887867526) (lf 2089151) (lf 141302345441489) (lf 3342701)) (node (lf 1368227) (lf 57179973910536) (lf 909419) (lf 12215148598))) (node (node (node (lf 2617319431) (lf 136353804124246) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 14698602707) (lf 8523833403)) (node (lf 14161207443) (lf 34088551858198) (lf 6241755165) (lf 3227943)) (node (lf 972865490711134356) (lf 17248428193) (lf 486445941139456068) (lf 13087408144)) (node (lf 125906229436549) (lf 1679437) (lf 130307497500845) (lf 1335408))) (node (node (node (lf 1122313) (lf 15772467302) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 52232641470487) (lf 69827176415294)) (node (lf 99516071190661) (lf 12819341499) (lf 123710025195735) (lf 3178813)) (node (lf 2213753419977885646860) (lf 1613893) (lf 495453140528414758) (lf 10201096216)) (node (lf 127005875298439) (lf 14832738445) (lf 131407143362735) (lf 16644374648)))) (node (node (node (node (lf 1335429) (lf 12214689846) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 16040845519) (lf 2007267)) (node (lf 112161729912964) (lf 12282405043) (lf 136903762043033) (lf 3252619)) (node (lf 12282175639) (lf 69823216705591) (lf 53332622934096) (lf 3162451)) (node (lf 15100813457) (lf 127008023044231) (lf 7584161893) (lf 15301640220))) (node (node (node (lf 10000343173) (lf 917571) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 123159329751244) (lf 2039929)) (node (lf 7674638256168252850316) (lf 846776247694688404) (lf 14832853147) (lf 3195163)) (node (lf 18143619768329) (lf 140200551833775) (lf 9445746397716005191840) (lf 3342703)) (node (lf 29140078338053) (lf 876635) (lf 1958123) (lf 14362001443))) (node (node (node (lf 4765048839) (lf 15033262176) (lf 4765048839) (lf 4765048839)) (lf 3154436111) (lf 14161584277) (lf 1144052309766652090)) (node (lf 15944596496403) (lf 100617327796375) (lf 123160135155916) (lf 3162411)) (node (lf 1269787) (lf 1153025970829394080) (lf 128108474179749) (lf 126453501706256)) (node (lf 1368103) (lf 6241755205) (lf 62129856897103) (lf 17046986878))) (node (node (node (lf 1677795333) (lf 917611) (lf 1677795333) (lf 1677795333)) (lf 62125695672337) (lf 51682885648406) (lf 141304358887615)) (node (lf 810731505810817156) (lf 16845889723) (lf 140202833862871) (lf 3277119)) (node (lf 855771900466610318) (lf 11953940561512599404548) (lf 128108608413863) (lf 125354526933016)) (node (lf 92919941079177) (lf 5436465223) (lf 1144045712696787118) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 139650191573046) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 6510223439) (lf 2056403)) (node (lf 113809185431687) (lf 12282388627) (lf 136904298930329) (lf 3350935)) (node (lf 118209782161559) (lf 12819325111) (lf 53332488618016) (lf 3244383)) (node (lf 15100813465) (lf 5436399685) (lf 128108608659625) (lf 917532))) (node (node (node (lf 11074117765) (lf 17046683715) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 1728595) (lf 140754200461528)) (node (lf 1543675923) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3211553)) (node (lf 13745371906056) (lf 12819341473) (lf 1859683) (lf 83572547584016)) (node (lf 99517413531813) (lf 1794253) (lf 7584194661) (lf 15301640227))) (node (node (node (lf 13355786375) (lf 139653010145376) (lf 13355786375) (lf 13355786375)) (lf 4058562945784431820814) (lf 1098999269854691524) (lf 8188166236)) (node (lf 29139004497941) (lf 100617260679318) (lf 53332690001999) (lf 3309867)) (node (lf 14698111123) (lf 565315) (lf 9003056068993060733092) (lf 136349106503696)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 69826438291535) (lf 1597608))) (node (node (node (lf 92918464454791) (lf 17046683755) (lf 92918464454791) (lf 92918464454791)) (lf 11879702673) (lf 119311441649815) (lf 1153061709118423230)) (node (lf 30238247673863) (lf 33539064504349) (lf 17114603743) (lf 3178821)) (node (lf 999903581619536014) (lf 1026932878448541828) (lf 1071984270166999206) (lf 10201464856)) (node (lf 97318121808009) (lf 7449731143) (lf 508967238281003088) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 7583965261) (lf 1728691)) (node (lf 11745222791) (lf 33538661720085) (lf 6241869907) (lf 3244303)) (node (lf 12282159239) (lf 1564855) (lf 123709890961617) (lf 3228003)) (node (lf 319523) (lf 57179973926980) (lf 136355080093864) (lf 1376419))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 12470404365078690807826) (lf 1040507)) (node (lf 10403094675) (lf 34638307680279) (lf 6241869853) (lf 3195173)) (node (lf 119307280507017) (lf 17248542881) (lf 8634112179769926238370) (lf 11275468816)) (node (lf 125906229469349) (lf 1925327) (lf 7584194605) (lf 1925155))) (node (node (node (lf 11208417415) (lf 15301738596) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 1098999269451923604) (lf 2089087)) (node (lf 10182836931262867980292) (lf 4094124083) (lf 69825364418639) (lf 3244337)) (node (lf 33537319477269) (lf 1614019) (lf 61029808365607) (lf 10939990040)) (node (lf 100616656707719) (lf 14832738501) (lf 110621361578709332567638062) (lf 15436415078))) (node (node (node (lf 92919001325701) (lf 139654620758136) (lf 92919001325701) (lf 92919001325701)) (lf 11879653521) (lf 972895731106496662) (lf 17249067257)) (node (lf 47832446984199) (lf 4094074925) (lf 140202699579599) (lf 3211591)) (node (lf 53328528777233) (lf 6912925767) (lf 1908841) (lf 1335324)) (node (lf 1044931881915957412) (lf 4058707078566841466894) (lf 1007715) (lf 136351522422836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157516910646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876589) (lf 14966972615) (lf 679987)) (node (lf 95117487743109) (lf 3557187603) (lf 14564384921) (lf 3187075)) (node (lf 100615582834835) (lf 12685058221) (lf 1843297) (lf 3260747)) (node (lf 1319065) (lf 98531217821735768159698950) (lf 7584161895) (lf 1597468))) (node (node (node (lf 4630683653) (lf 1925187) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 62128917192721) (lf 2007269)) (node (lf 6493974569610265067656) (lf 103915996995749) (lf 14967087323) (lf 3211543)) (node (lf 1253401) (lf 12819325111) (lf 141302345441441) (lf 3211631)) (node (lf 1466531) (lf 647245) (lf 876643) (lf 1597475))) (node (node (node (lf 4764803079) (lf 139652339056726) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 14430134419) (lf 17114816731)) (node (lf 12013756563) (lf 30239925518358) (lf 12839366271999406604316) (lf 3260711)) (node (lf 972861642219094152) (lf 104466222547104) (lf 486445941139456036) (lf 117657408552976)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 130307833036972) (lf 16643981347))) (node (node (node (lf 1140924423) (lf 15435956326) (lf 1140924423) (lf 1140924423)) (lf 8781505959783715618958) (lf 47834326425623) (lf 69826371108926)) (node (lf 10268876933) (lf 12685107355) (lf 140202833862875) (lf 3309885)) (node (lf 3394471143134332141580) (lf 6778626117) (lf 468430992672604198) (lf 13087473688)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 140203773255855) (lf 17047027838)))) (node (node (node (node (lf 1597573) (lf 15772074038) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 16040714383) (lf 2007251)) (node (lf 1216014781417381894) (lf 12550840499) (lf 16711950553) (lf 3260675)) (node (lf 14429659287) (lf 69823216672815) (lf 436900847076114464) (lf 3277139)) (node (lf 1843361) (lf 963883583311200390) (lf 8121032805) (lf 15435874332))) (node (node (node (lf 11074084997) (lf 1597552) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 114912791199888) (lf 141303956185305)) (node (lf 7674638256168252850312) (lf 1098981675319574692) (lf 16846151899) (lf 3293467)) (node (lf 18143619751945) (lf 17114325175) (lf 9445746397716005126304) (lf 3252619)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 1925347) (lf 14362632278))) (node (node (node (lf 9597689991) (lf 15772418144) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 14832836805) (lf 8255283293)) (node (lf 29138736029715) (lf 105015642742935) (lf 1826911) (lf 3195179)) (node (lf 1270064574820999186) (lf 140750240481440) (lf 9003074085041039229124) (lf 9664552976)) (node (lf 56628540203047) (lf 7315497029) (lf 62129856897071) (lf 12080971828))) (node (node (node (lf 1677860873) (lf 1925232) (lf 1677860873) (lf 1677860873)) (lf 1369121227842879504) (lf 47834259308566) (lf 140204578824383)) (node (lf 1237015) (lf 12550824091) (lf 15101321431) (lf 3309887)) (node (lf 999887088542466190) (lf 15369609413) (lf 127008828350631) (lf 126454038577176)) (node (lf 128104447402149) (lf 6376005711) (lf 62129856946257) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 7583965263) (lf 2056371)) (node (lf 11745239183) (lf 12550824083) (lf 1117015867454570648) (lf 3211529)) (node (lf 12282159251) (lf 1564859) (lf 123710025212121) (lf 3277151)) (node (lf 15100813457) (lf 4765294601) (lf 136904835915945) (lf 16643981340))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 6107619411) (lf 136905574121688)) (node (lf 5570207763) (lf 1098981675319459988) (lf 1810525) (lf 3244321)) (node (lf 17593863946248) (lf 17248542909) (lf 6913040483) (lf 9663905808)) (node (lf 95119098552453) (lf 1925325) (lf 62129722662989) (lf 15302156388))) (node (node (node (lf 10134610055) (lf 126459138850916) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 990910679371776148) (lf 8188166204)) (node (lf 29138736029701) (lf 104465886920854) (lf 69825498701911) (lf 3326251)) (node (lf 119859250946194) (lf 581699) (lf 9003074083391570215076) (lf 139647641436176)) (node (lf 100617059377319) (lf 14832771277) (lf 69826438291503) (lf 14362673238))) (node (node (node (lf 92919001325703) (lf 17047576702) (lf 92919001325703) (lf 92919001325703)) (lf 11879686313) (lf 122609976533143) (lf 1153061708313116862)) (node (lf 47830433718279) (lf 4094124085) (lf 140202699612375) (lf 3227973)) (node (lf 1318945) (lf 1630279) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 128104984289445) (lf 5302181903) (lf 508967238281003056) (lf 12080472116)))) (node (node (node (node (lf 1409359877) (lf 15301640259) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 62128917192781) (lf 1126034062429536434)) (node (lf 13892706439) (lf 32988906012708) (lf 6376087635) (lf 3178773)) (node (lf 14429642887) (lf 17114325175) (lf 141302345474265) (lf 3309923)) (node (lf 417827) (lf 43985163288584) (lf 136355080077480) (lf 12080021539))) (node (node (node (lf 7231862348606289805445) (lf 14362173526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 1761491) (lf 1007707)) (node (lf 12013707411) (lf 30239992635415) (lf 6510321741) (lf 3227941)) (node (lf 119307817394313) (lf 12685025441) (lf 1876069) (lf 98965710602256)) (node (lf 125905424130181) (lf 1794243) (lf 7315693645) (lf 1335403))) (node (node (node (lf 13355901063) (lf 136354743648356) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 1098999269854576788) (lf 69826438225983)) (node (lf 99516071190675) (lf 8254890043) (lf 12913153249393756520526) (lf 3260721)) (node (lf 51129505521685) (lf 1630403) (lf 56631493189671) (lf 11275534360)) (node (lf 127005875314855) (lf 15906480325) (lf 110621361574202983892762670) (lf 1376363))) (node (node (lf 92919001391241) (lf 797232803100295312) (lf 999917878962077846) (lf 17249067233)) (node (lf 10256632912558071889926) (lf 4094074909) (lf 14967038159) (lf 3227975)) (node (lf 53328528744465) (lf 5839052807) (lf 62129454243941) (lf 1376284)) (node (lf 1044928033423917192) (lf 14027448519) (lf 1007699) (lf 139650057355316))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a43fc37d08d5 0xada440c0fb01fa 0xb4a156c2ad0c22 0x18f43324883851a) (w 0xc64191821e910b 0x221e2ff86648633 0x1442444c4fd08f1 0x18342ac488b897e)) (q (w 0x1aec0d945538aa6 0x156600386850d0e 0x4ca446c61b0ae9 0x172c331488f81f2) (w 0x224e30a86709123 0xb1244ac06f026d 0x13a41e148978c02 0x181c236489989e6))) (q (q (w 0x117c30784569137 0x117e14182c488af 0x6a44ec10f08f5 0xa8244fc1050216) (w 0xa4c0ab48a181aa 0x1cac36348a3852a 0x22960c481488d8f 0xc5e18b8321043d)) (q (w 0x158a190c1870291 0x3a422c48a78a6e 0x22ae0c788529153 0x5b2456c7330e05) (w 0x19fc29648af864a 0x22ce0c784f51163 0x1ffc21f850108f5 0x16142fc48b58fde)))) (q (q (q (w 0x22e61928674916f 0x22ee192831d1029 0xb4a45ec32f05ad 0x1d8c3bc88bf865e) (w 0x230e31e86609183 0x1982462c4ef08f5 0x232623588c78bfe 0x198a457c187115d)) (q (w 0x18ac45448cb8c7a 0x6f442d821e9153 0x18a466c1a3036a 0x1ccc35648cf83c2) (w 0x3fe35380fe8d5b 0x1e02468c1b5043d 0x9dc10f48d381d2 0x235e14182a291ab))) (q (q (w 0x936128824d0585 0xb0a128c0e90f9d 0x1c6438448d9839a 0x236e10583af0daa) (w 0xac246ec1dd05a9 0x6a46fc0e30522 0xfec46448e181c6 0xc941a743f787ee)) (q (w 0x1a5436b43fb830e 0x10fc22c46d78416 0x238e0ee82d69193 0xc940ba48e5863a) (w 0x23a6302854891cf 0x1aa244ec5011139 0x172c33346a98e5e 0x23b630882d491d7))))) (q (q (q (q (w 0x87a477c28d0561 0x20cc00d48f1845e 0x77c2bc48338f92 0x23d60eb82d691e7) (w 0xb4a194c329043d 0x6543f848f7863a 0x23ee0ca883891f3 0x23f60d181a503fd)) (q (w 0xb5247fc6430cc9 0x61c0a049018c3a 0x1b5636a820a9207 0x239e0c784f511cd) (w 0x43c3d78819113d 0x130c17f8658913f 0x238607588e0920b 0x1962483c5b50cb5))) (q (q (w 0x12c428249098c7a 0x12c60ba816d080e 0xa7a282c64b0c3d 0x19e43bc464b85fe) (w 0xb0c235830b09ae 0xebc45687269217 0xd941ce490d8bb6 0x188c2b68636921f)) (q (w 0x244e397868a9223 0x24560ba81770a25 0x11c433280ef0616 0x245e31e842109ae) (w 0x153c2aa823b0b8d 0x8d411d82029233 0x101c48b423b8b8e 0x1841af838f0816)))) (q (q (q (w 0x2444242876906ee 0x246e25b845c922f 0x1dd2489c9130e09 0x12fc2864917922e) (w 0x247e30b8678923b 0x22043b188c1065e 0x3bc3bc87650eb6 0x187c33582d29103)) (q (w 0xc2c16148c1852a 0x6c4608763122a 0x1a343458881003a 0x119448e83af0e0a) (w 0x1de43b2877101de 0x7621b8607086a 0xaca460c4c30a29 0x73416348d191a2))) (q (q (w 0x24761b98918922b 0x1d8c490c1df0ebd 0xd7c303801d122a 0x15c403081cd034a) (w 0x1dd421087690ade 0x248e141829e803b 0x87c14186491215 0x1dcc0de81b90ec2)) (q (w 0x8ec032839e9217 0x6940ed890b0aa2 0x1dcc48c8365039a 0x1d8c3af87750842) (w 0x15c42b683771242 0x1cbc382490b8ade 0x220448983ae9243 0x1dc4235846f09a2)))))) (q (q (q (q (q (w 0xe741b3836b0eca 0x151a440c58d0842 0xbcc32b49138bfa 0x249e14682b2924b) (w 0x7448588810ed9 0x18cc48b87790eea 0xec41f5840b080e 0x24442428769071e)) (q (w 0x1841bb835f0c46 0x11aa00ec5710ada 0xa3c10f488189ae 0x244630282c29217) (w 0x1a4a48bc2830585 0xa4406446938d2a 0x24a6149861e8d2b 0x1952495c293043d))) (q (q (w 0x1894319492d8c7a 0x24c62108512925f 0x101c499c35f071d 0xd3249ac0610a02) (w 0x16d4408493785e6 0x108428a49399012 0x19c430586329277 0x24d62b8856d126a)) (q (w 0x18ca49ec407071d 0x192410f493f8c46 0x135c07c84709283 0x25162de86569287) (w 0x1a4a3c6210c65 0x1452345c68d0d16 0x1114282468d82fe 0x25261e786548a0b)))) (q (q (q (w 0x6940f1892b05a5 0x253614682ae9297 0x87a4a7c2910035 0x5ec3c0495183b6) (w 0x25562da865492a7 0x1a324abc1c11299 0xd942aa468d8842 0x256e210839c92b3)) (q (w 0x1512368c6d10415 0x1c141d7495d8bfa 0x257e182821e8e0b 0xadc15881bb129d) (w 0x185c17488d0856f 0x17fc32c48d18b62 0x25862e28550929f 0xac24b1c0390561))) (q (q (w 0x31c14c4965846e 0x259e037873c818f 0x4e24b4c6010cc9 0x1a14003496b80da) (w 0x5ec49d46858d0e 0x25b607c846e8d0f 0x14424b7c2f3068d 0xc7c339497182f6)) (q (w 0x25d631e895492e7 0xd1a4a0c5b11281 0xc2c16449778316 0x25ee14182c692f3) (w 0x25f606584b708b1 0x6a4bfc0f9058d 0x1874148845d0062 0x6d411882b30406))))) (q (q (q (q (w 0x6a4c0c8e1056e 0xacc30f81bb0886 0x13344c0890b11c2 0xe3c1d883bb077a) (w 0xadc31b88d1090a 0x18942b7856d03b6 0xd7c0d2806111c2 0x10d444087e6856f)) (q (w 0xba4172861f0cf2 0x249c1588237043e 0x6941bb81e7051a 0x18942b7857100c2) (w 0x181c163456f8fc2 0xddc468c46f1103 0x78c3eb87d101f2 0x1f5c1c784070ade))) (q (q (w 0x15b40e68637090a 0x1844708625003a 0x141c15b835f034a 0x15be1b98554856f) (w 0x2342470c60708dd 0x130c32a48d181f2 0x35c09c490b8b6a 0x26062428636924f)) (q (w 0x24ca4c1c6230ada 0x24143c4498580c2 0x744c1863d1286 0x24143c1498386ee) (w 0x19624c1c63d1306 0x262615089878c02 0x262e4c1867d1029 0xe3e1af8981071d)))) (q (q (q (w 0xa824c6c5b50fb5 0x264606a898f85fe 0x26563cc89938506 0x260c4c5867d003a) (w 0x262e26b850c9307 0x265e31e89050efd 0x260c0ef867d0fce 0x266e1b984569333)) (q (w 0x1f9a4cec6230c6d 0x187a4cfc7d709ae 0x14424d0c443052a 0x26643e749a389ae) (w 0x23443f44999856e 0x26640ef89830fde 0xadc00e8377039a 0x188c2b686330712))) (q (q (w 0x74311838e803b 0x18da00ec0610ada 0x124c4ce42b78926 0x260e05e816e871f) (w 0xe3a4ccc0650745 0x11ea00ec01d0ada 0xbbc30f49a5887e 0x11dc49e42f185e2)) (q (w 0xbf432b447786be 0x22b4389493d8b7a 0x269e27188ad875e 0x11aa051c25f0145) (w 0x247c45f49a98bfe 0x188431b491f865e 0x26b631286369357 0x24ea4afc30712bd))))))) (q (q (q (q (q (q (w 0x6143ab49af8986 0x130c0be85109363 0x1084261850c9367 0x21542478638936b) (w 0x24d62b6801d126a 0x15b44dbc48f1339 0x15424dcc01d10aa 0x14aa4ddc55507be)) (q (w 0x3543c549bd87fe 0x270621f845a937f 0x24d649a867d1371 0xa8c4dcc6050a8d) (w 0x260631189809387 0x11bc4e2c6030ac5 0xd2c13a895e938f 0x9ec18c49c9869e))) (q (q (w 0x18d24e5c34b06a2 0x10941d149cd8912 0x274604b80ae939f 0x18d24e9c5cb0cc1) (w 0x1a044eac623091e 0x276629d857693af 0x178c10f49db8b26 0x96c118827e93bb)) (q (w 0x27324efc34f0696 0x278631289cd8d02 0x25324f1c4eb08f1 0x19d24b1c28d12c6) (w 0x14dc2b249e589ea 0xa3c0e482ae93cf 0x18416a49e98422 0x6ac15649eb80be)))) (q (q (q (w 0x27be20485ec93db 0x27c62ea85d711b5 0x15d24f9c6030acd 0x7342b249f58a76) (w 0x27e6029814893ef 0x15924fdc5cb13cd 0xbc15949fd8b96 0x22624ffc0e50296)) (q (w 0x14c244cc7ed0ff2 0x16d432b4a0189de 0x28161bb857a9407 0xb40a24a078b92) (w 0x12dc22b4a098292 0x28362c989aa9417 0xc5c12bc257069d 0xc5a507c30712be))) (q (q (w 0x28461a5835104f6 0x9d4133c09704cd 0x257c50783171427 0x15da507ca11060e) (w 0xb4250ac1cd06ee 0x27cc2374a1783c6 0x286e1be84709433 0xb4250ec315043d)) (q (w 0x120c4d24a1f863e 0x288e1b285489443 0x2896016802f0559 0x11ba513c37d1085) (w 0x9644784a2986fa 0x28ae02a857691e3 0x2742516c0e908b5 0x186c15749d18682))))) (q (q (q (q (w 0x10941d24a2f8c1a 0x183430d82b29463 0x18ac21f8a2c9467 0x28de12d8672946b) (w 0xb42349c693000d 0x25ca12bc31b04ae 0xdf42b449738c16 0x25e04b81749473)) (q (w 0xaca194c32d0651 0xb4251dc629038a 0x97416a4a3d84c2 0x17e251fc28d1106) (w 0xaca520c4250b96 0xc2c16b496592ca 0x172c2fb4a43839a 0x27b617989ec948b))) (q (q (w 0xb42523c5c90cf1 0x97c0ba4a498616 0x17ea525c32b05ae 0x14dc2b34a4d884a) (w 0x220a528c37d149f 0x172c51c4a53863e 0x295e340863494ab 0x30430f4a598c4a)) (q (w 0x63c18b834e94b7 0x297e212873494bb 0xc22530c25b1281 0x116a531c20d042e) (w 0xc7416b4a658062 0xb14185867494cf 0x1bda534c6010c76 0x22fa490c3af1242)))) (q (q (q (w 0x155a535c28d021a 0x1640514a6d8c26 0xa660d382988147 0x17aa326c5b10c99) (w 0x16b42f445eb8b5a 0xe461af83908bd3 0xdd229ec3630a79 0x6940f3437586ba)) (q (w 0x7a60d281e883cf 0x17b21c9c35f0725 0x16ac2e345ed8b5a 0x7260d181c88b8f) (w 0x72a0e3c1a3038d 0xbbc06341cb8346 0xbbe2438a34818f 0x27ba478c1a311e1))) (q (q (w 0x168c2e149ef8b5a 0x74e0ce81d28b87 0x10f20eac19d03a9 0xd541b6443d86b2) (w 0xe1e1ab838686db 0x177a2eec5a50bb9 0x16942ec45df8b4a 0x176e2d285da8bb3)) (q (w 0x6ca29cc5a70a71 0x47447241b38336 0x15be313856e91cb 0x2942516c62b1459) (w 0x16ac11d4a358b06 0x27a610d89e88477 0x27ea508c18b1421 0x13741fb49fb8afe)))))) (q (q (q (q (q (w 0x2476313891c87ef 0x283a4f8c5a513e1 0x161c5204a0f8316 0x15660cd85589483) (w 0x1a348c691000d 0x1a3c00346898d12 0x1a3e366820a800f 0x82a366c6cf0415)) (q (w 0x1c041d7420b8da6 0x1b4e38183ae8d9f 0xeba380c707075d 0x1c2c1d747038e12) (w 0x1c1e387843c875f 0x14e221ec70d0879 0x1c8429c47098e3a 0x1c3638f85388e17))) (q (q (w 0x1a9229cc71b0a71 0x1cc434746a58e62 0x1b3e39886ce8d1f 0x14e221ec7310879) (w 0x1ccc35e45398e62 0x1a2639986888d7b 0x1b4a366c7330d99 0x1cbc35046d38e66)) (q (w 0x1afe39786be8d43 0x1bda362c72f0d89 0x1cbc37f46f78e5e 0x1c2639787088dff) (w 0x1a36fc72b0dbd 0x1cac10540078e56 0x1c0639587008417 0x1ae2357c7190d5d)))) (q (q (q (w 0x1c6437c46b98e32 0x1a4638c86908df3 0x1bc2381c7190e05 0x1bcc35846f18de6) (w 0x1b2e37986ca8d63 0x1b8a34dc6f30d35 0x20ac00d46e38de6 0xee61dc801a8de7)) (q (w 0x6a1b0c3610035 0x1e9c00d435d86ba 0x1c66414801a8e1f 0x6a1a9c3530035) (w 0xd8c00d435f86be 0xece1d9801a86c7 0x6a1dfc3bf0035 0x208400d471b8faa))) (q (q (w 0x1c7e41b801a8e3b 0x6a390c82f0035 0x200c00d472b9032 0x1cc6412801a8e5f) (w 0x6a399c7670035 0x1fb400d4767903a 0x1d163a2801a8f4f 0xf0a00dc7870035)) (q (w 0x1eac1e140198032 0x3e00783c28f0f 0x1e1a00ac0150785 0x1f0437943c38f82) (w 0x14f60d4853c8de7 0x1c3a063c1a7018d 0x1efc38c470f8332 0xd4e3d483528e33))))) (q (q (q (q (w 0x258a1b1c1a906c5 0x68438547878c4a 0x1c360d0870c8e17 0x1c2229cc1a10a71) (w 0x1e7438d47098342 0x1c763db871c8e37 0x1c8238fc7cd0e3d 0x1ebc39547218f8a)) (q (w 0x1cbe3d2872e8e57 0x1cca398c7bb0e61 0x1ecc3b347338eba 0x1e963d087a68ecf) (w 0x6a39dc73b0e89 0x252c16b47458efa 0x259401781c88f4f 0x6441947ab8566))) (q (q (w 0x1f56439800f002a 0xa823f6c1df0aed 0xa4415948038506 0xca41694819837a) (w 0x384073871a903b 0x20962da8a4c9043 0x1a2a414c37d0fe9 0x11b4238843906fe)) (q (w 0x1fec2e587f49057 0x20de0dd82b2905f 0x162c43d494b851a 0x110c1ae496390c2) (w 0x1fca528c4571152 0x41c38d4a6f8b1e 0x16445264a718222 0x29ce0ef8574949b)))) (q (q (q (w 0x19dc530c23114c1 0xc941a7834b0cea 0x9ec50e4a758a02 0x28761a8834b04ea) (w 0xaba53bc2810589 0x27a41478a798072 0x151c2fe865493d3 0x29f621083a494f7)) (q (w 0x29fe31184850c69 0x27a614789e90561 0x2a0613d8275043d 0xd1a541c0f10d15) (w 0x134c47f4a858616 0x106420f83ae91ff 0x2a262db85f4950f 0x17da545c0d30271))) (q (q (w 0x1aaa546c5a30b4a 0xb12547c103000e 0x2a4e0788a918516 0xa3454ac12111ed) (w 0x2a662698510952f 0x1a8a54dc6070589 0x12ec54c4a9d800e 0x2a7e1f0808c9533)) (q (w 0x2a8607180eb06a5 0x1a42551c0eb08b1 0x172c2b14aa5819a 0xb0a554c537154f) (w 0x5438f4aab8c02 0x17d2556c877001e 0x16942fa4aaf8b66 0x151c3da4ab18b46)))))))) (q (q (q (q (q (q (q (w 0x2a0a559c19b0342 0x172c2fa4a8381ea 0x207c2da8544956b 0x195a55bc35506b6) (w 0x280a55cc5a30b52 0x1b941814abb8c7a 0xb7e16f868f0dcb 0xd441a3831f0d05)) (q (w 0x2afe31f8a86957b 0xb6c189820b0dd9 0x19542d482de9583 0x16a432a42df8cb6) (w 0x2b1614486089587 0xbe4563c6410cb1 0x46408f88329593 0x91c12486629597))) (q (q (w 0x91c1228aab159b 0x2b3e37183ae9557 0x2b4612382450591 0x196a561c5a31585) (w 0x257432a4ad3844a 0x37256ac5bf078e 0x12c2b340dd953a 0x92412289e6953b)) (q (w 0x2b6629b854695af 0x2b6e1f983f90ac5 0x152254ec0491539 0x14dc2a24add804e) (w 0x2b8620a870495bf 0x2b8e1e683d10a95 0x2b9624e80b70879 0x2b9e2d485a50cc1)))) (q (q (q (w 0x2a72574c3d10a89 0x10fc22e4aeb8a6e 0x144c1f8866095db 0x89432b4aef89b2) (w 0x257432b4af18b82 0x2bd620a83a295e7 0xd7257bc0b501b9 0x108c1d24af9807a)) (q (w 0x17044898af095f7 0x6400a871c95fb 0x89c5694aff801e 0x2c06267888495a7) (w 0x11fa57cc1a315f1 0x198a581c377099e 0xf742664b058c8a 0x1c8c2e14b0788b6))) (q (q (w 0x1cb42ed4b098e06 0x3c00a872a9617 0x19e2586c8410032 0x10fc2404b0f8c26) (w 0x2c4e19286769623 0xdd258ac36b0741 0x2c5e22c845b07ba 0x133258cc00b01c6)) (q (w 0x130c2884b1b8776 0xf740078374963b 0x1c0a58fc45908b6 0x1c12590c4d909a6) (w 0x2ab2591c4d909a6 0x1162556c8770032 0x22fa592c43f090a 0x16d42fd4b278242))))) (q (q (q (q (w 0x2cae20486789653 0x283c4e4826312bd 0x144a507c18b1422 0x19c443b4a118846) (w 0x68c1574b2d8b62 0x16b45964b2f834e 0x2cc630b82b2965b 0x2cce07783770901)) (q (w 0x1d1259ac2bd0c11 0x283c3a94b3781d6 0x543904b3990de 0xd7a59dc86f0032) (w 0x18fc32a4b3d81c6 0x2cde0718b36967f 0x15dc2b9826103cd 0x2d0e26785129683))) (q (q (w 0x116a29ec5af0a79 0x29e41584b4581c6 0x2d1e13185ea94f3 0xd825a4c63d1121) (w 0xcac50b4b4b888e 0x2d360378afa942f 0x15125a7c069026d 0x19e25a8c3670b7e)) (q (w 0xd541ce4b538a02 0x2b6c2894b5586ae 0x1be637c872295b7 0x2a0c391c1d1058d) (w 0x2d5e36a86d10d22 0x2b6c1f883ed0ac5 0x2d661bb839c95b7 0xb425adc7270bb9)))) (q (q (q (w 0x13dc23c4b5d83ae 0x19e42e4856496bf 0x2d8632c863b0bfa 0x19742b989350ae9) (w 0x2d8e2048390926b 0x132405d800f06bd 0x17c22a845b0996 0x11de02f847696cb)) (q (w 0x19ae33582ed0c99 0x2c725b3c4210a19 0x5fc5084b6982f6 0x2bc015808c96d7) (w 0x3bc16b402b815a 0x2dbe2e588c296db 0x23233dc67b0c69 0x2bc119803307ca))) (q (q (w 0x188c22d40338152 0x2dce2da85f696e3 0x2dd6082810b0e35 0x55a5bbc5b515e5) (w 0x1541c84b7985ce 0x11ec23e84eb16f7 0x122c08788c496fb 0x28ae0298a2a96ff)) (q (w 0x11ea5c0c67d0c69 0x15c40f44b83822a 0x52a0f4c06104c2 0x240423e4b8580f2) (w 0x101c1c84b87822a 0x111c5c4c47d08f6 0x42c03c871a888f 0x2e2e0a2814b020a)))))) (q (q (q (q (q (w 0x1cc0c2810b0291 0x17341bd8562971b 0xf42a681c8971f 0x514028814a9723) (w 0x52c1a182ac9727 0x5125cac031007a 0x25940e44b97821e 0x24c25ccc2b30393)) (q (w 0x27cc43f4b9b82fa 0x3bc16b81cd13e7 0x16244428a1b0616 0x16443f14b9d86fa) (w 0x15cc00e8574973f 0x2e8629d8550803b 0x1c6a51ec2631479 0x11f25d1c117023a))) (q (q (w 0x73451a4ba5887e 0x3ac071871a974f 0x2eae0f289da9753 0x17ea5d6c40d0bd5) (w 0x2ebe13485b50842 0xb4405d805d0e35 0x14ec00e4bb185a6 0x164c3194bb38b26)) (q (w 0x2ede2e88660976b 0x20ac07980f70d25 0xff25dcc705075e 0x17441bc83f787ee) (w 0x2eee1be83a287fb 0x2ef60c58a81068d 0x19d25dfc5b50be9 0x2a5c4cf4bc18cfa)))) (q (q (q (w 0x2f0e0378a30933f 0x2e925e2c06f139d 0x15fc2a34ba58246 0x13442884bc78a6e) (w 0x12fc49d4bc98972 0x6740cf82c29797 0xd641ab896c979b 0x207c2c58ab6979f)) (q (w 0x2f4e29d861e97a3 0x11625eac63d0c11 0x188c5ebc4550076 0x2f6e0bd813297b3) (w 0xab4158829115f1 0x205a5efc45d17bb 0xa0c3044be1979e 0x20b25f1c35b06b2))) (q (q (w 0xd541ab839d0b22 0x22a624888a897cb 0x256a5f3c48317c1 0x2fa61aa83570b22) (w 0x14aa5f5c81b105a 0x6f41564bed831a 0x10fc243889c97df 0x26f627589bc913b)) (q (w 0x2fc61ac835708dd 0x19da0f5c1eb0ae9 0x3c1a94bf389e2 0xbc0a54bf58032) (w 0x2fe6314881897ef 0x52a5fdc1870289 0x13d433b4bfd830e 0x30065f4881a97ff))))) (q (q (q (q (w 0x6ca601c2ff1005 0xa0c4504c058d7e 0x2f862448be09143 0xd2a603c06f0271) (w 0x101c23e4c09830e 0x6540a24c0b88f6 0x303e242847a981b 0x30460c2807f0281)) (q (w 0x116a609c17b111d 0x11621eec45907ba 0xe244444b07960e 0x305e2e48562982b) (w 0x125460cc6810c71 0x18c62c986309837 0x11ea60ec4cb08ad 0x158a60fc47900be))) (q (q (w 0x121460f4c218b0e 0x47c2404c23887e 0x309e02e847c984b 0x11aa614c5c5038d) (w 0x19d2615c35906ae 0xa825a3c671168e 0x1dc1004c2d8196 0x30c61c58480985f)) (q (w 0xd1a619c4230109 0x12b422c4c35862e 0x185460f44b38966 0x2f962098be4986f) (w 0x14ba61cc10b0281 0x2f9c4004c3b89ea 0x2f9c248876497cf 0x209c00a8bf497cf)))) (q (q (q (w 0x30f612085c697eb 0x208a61fc53b0aa9 0x20d42b188890712 0xd5c32d89090bde) (w 0xbcc5f74c4186b6 0x12dc2648bf51882 0x18a421f845907ba 0x2f4440b87d316aa)) (q (w 0x16445f38801179e 0x64c0a54bf5905a 0xe8421280650e86 0x16441aa835716aa) (w 0x2fd43b2882d17ce 0x3106032814297eb 0x310e1aa83570741 0x1640574c4580ca))) (q (q (w 0x2f940cb827d03f6 0x1bc3e98743037a 0x16445e88c4300ca 0x2fd40748aa10eca) (w 0x100c33b4743905a 0x31046214aa18802 0x205c5f8859101de 0x1d940c4882d113a)) (q (w 0xa8441a80cb01aa 0x1e145f182ff0c7a 0x1fac400828317ce 0xd645ea47438e86) (w 0x18d44184bd586b6 0x1d0c41886230e86 0x2f9611f85c697c7 0x1d0c418868117c5))))))) (q (q (q (q (q (q (w 0x2f9e2228c1e97c7 0x30825fac5970c6d 0x20d42e5835b06ae 0x1d945f088009843) (w 0x1d0c4188be3092a 0x2d562be8b548e87 0x188c5e782b70ec9 0x1d0c40d842116aa)) (q (w 0x2d544c042b79002 0x206c21082b7102e 0x152215bc82d0e86 0x1d0c5f548018b1e) (w 0x11e215bc2b71062 0xeec25387438722 0x23225aac3dd099a 0x11ea464c0e9090e))) (q (q (w 0x77c0ff4bcf888a 0x454237881697c3 0x2f8e1ac835701de 0x22f22eec24f0bb9) (w 0x18d25f5c0ef039a 0xaca620c6230926 0x77c16a4c478c56 0x311e0748c469893)) (q (w 0x2e1e0298055170d 0x15f42c8838f1061 0x311662281489897 0x312c62281951801) (w 0x2e046108822988b 0x20c2610c627141a 0x20c2610cc21188a 0x308424984911802)))) (q (q (q (w 0xe3c2be8ab69803 0x20b46008bd11062 0x308614082a09803 0x3002622c4cf0a55) (w 0xaca5f1c2b717c6 0xaca600c28d0c52 0x312e31481bd01be 0x2a9a626c4ed0ce1)) (q (w 0x71a553c35b06ae 0x16242b14c4f8472 0x30060de8c0098a3 0xb1a629c4530aa9) (w 0xe345a54c559136 0x233a5a5c47f08f6 0x17b2467c38d0122 0xa3c157425b84b6))) (q (q (w 0x9cc46a4c57837a 0xf4424d83ae91ab 0xc3418788da98b3 0x159c12781d298b7) (w 0x14ec3f64c5d8ac6 0x19541e6839c98bf 0x144a630c5bb083a 0x2e3a631c3a3025a)) (q (w 0x63c53a4b8f8b0e 0x643994a758cfe 0x31963b9800f002a 0x1a5622180e30d29) (w 0x55a4c1c0bb1305 0x164443342eb85d6 0x226c1624c678b12 0x3543ca4c6981f2))))) (q (q (q (q (w 0x21bc0078b3a98d7 0x943498c589677 0xa7c32c82a10cae 0x28c08682d698db) (w 0x2d7e2228b5e8147 0x24120b7c2eb02dd 0x17142ab42eb8c7a 0x317e2ca8c5e98df)) (q (w 0x196a602cc050da1 0x103c2f54c718456 0x31c414f440f84ca 0x185c12b4c7185fa) (w 0xb1c026846e84af 0x192c3bd4c7381fa 0x31d62cc879a8c97 0x1dc03e88190e1d))) (q (q (w 0x67c0ce82c69033 0x31e60728a3a98ef 0x2ec63dc11d0e1d 0x1e1c312828d0562) (w 0x14f41768a5a98fb 0x7740ef821f0e1e 0xa343de8199036a 0xdf42b34a5b8c4a)) (q (w 0x2d7618d8b5c98ff 0x6643cd8c7d12be 0x257a63ec28d0f7a 0x1ef463e8a3f0332) (w 0x1e6c0de8a5a9903 0x32043c382b1055e 0x31f44418a3f05aa 0x31fa51fc625051a)))) (q (q (q (w 0x19ea52dc1a1033a 0x6744fe4c7d892a 0x124c5164c7f8342 0x320e2da8ab29903) (w 0x27f43dc4c858f6a 0x6743cd85950f86 0x20da4fec57d0342 0x237241bc62b01d6)) (q (w 0x16d43e148dd8246 0x27f4559c7b51566 0xca416849fd8afa 0x664159896503de) (w 0xb52643c28d0f7a 0x38c38781dd023a 0x27f43e5828d190e 0x1e6a644c79b0c56))) (q (q (w 0x18ac64480eb190e 0x311a4fec9fd0f96 0x3943874c87851a 0xc744414c8981be) (w 0x6ec01681fe9917 0x2ec4fe82cf18f6 0x27f62da8a7a859f 0x17463dc8370e1d)) (q (w 0x322c05d82cf05a2 0xd9440042cf851a 0x182425b843508ba 0x66c0cf863d1212) (w 0x18ac15882f30342 0xb3c60087b5051a 0x31ea0d0ca3f0f8e 0x1f2c45f8117023a)))))) (q (q (q (q (q (w 0x27d20d0c28d0342 0x6843cd42cf83c6 0x2006463846c8343 0x2f32463c61d0565) (w 0x1d446749f58616 0x28fe07c8c76919f 0x19da63bc3cf0739 0x151a63dc5c9099e)) (q (w 0x16cc5d04c8b8b6a 0x3236244867a9743 0x274a647c67d14fd 0x31d46424c91899e) (w 0x12143e186370afa 0x296c3dc4c758c4a 0x1eb42be879b0b2e 0x135c4e94c8598ea))) (q (q (w 0x135c3304c938c7a 0x24ba64bc63d192b 0x32141c7492f8cfa 0x321451f875a990b) (w 0x6843d18c750f5a 0x1dec21188c098eb 0x14045104c858e72 0x42403e870e9933)) (q (w 0x122c0ca81450296 0xcfc0ed81fa9937 0x6ec0a582ad12be 0x42423a870f00fa) (w 0xe3464487bd0332 0x64450887388e1f 0x11ec0a284cf02ee 0x121c6448c9b0f62)))) (q (q (q (w 0x1c3e3cd838d0e1e 0x23241ee84a70999 0x141c31580e9090e 0x284624384788e73) (w 0x2dfc3d8870f0e72 0x1ce664488188e1f 0x1f0a387c43f0e1d 0x326e63a87c70b22)) (q (w 0x28ac0188bbd0101 0x171c11d8211060e 0x6f42a8855507be 0x664314853b0b2a) (w 0x1e6c5e6830b0f7a 0x1c3e38781a10f46 0x63c0c58c850f61 0x2aca5e6c34702ee))) (q (q (w 0x320a387cc9b0e1e 0x31d43e387b50b16 0x68451f87a28f6b 0x20641ef823a947f) (w 0x6f407485510aaa 0x28fc3cd875b0b2a 0x1f0c3da86290a76 0x30d211dc70f0f5a)) (q (w 0xc1462b470f830e 0x5e409c48198c52 0x2d8426187b09567 0xbcc53a85010ef6) (w 0x1eb463f8bcd0f96 0x16140cc819d147e 0x8ec3dc8c750f8e 0x1ec426789b4833b))))) (q (q (q (q (w 0x1eb43e58b7f0cf2 0x1f1c2c28a5b18fe 0x1dec11d87b918ea 0x322415986170c3a) (w 0x6f431481d904c2 0x18a403b87388477 0x7ec12e823a8e73 0x206446a81bd0e72)) (q (w 0x2fba11dc7bd0332 0x66411d895f01d2 0x27d40ce423b8f7a 0x6843d1823b0eb6) (w 0x1ef40cc881911aa 0x1f0a0ccc79b0f86 0x24ca0ccc1990f6a 0x6862ba819d8812))) (q (q (w 0x6643cf819b0c95 0x17242fa4199833e 0x67e0d087ec8337 0x200211dc29305a1) (w 0x3bc30d8471140e 0x97626b82d705a2 0x52a244c4890c71 0x189c22c464b80fa)) (q (w 0x1d6e06588d68e73 0x1d923bdc4cf1261 0xd6c386476597c6 0x1c261ad87088e1b) (w 0x14e2385c35b0e15 0xf9c61e435b86b6 0x1e6e3118b248a73 0x23223cfc43f181d)))) (q (q (q (w 0x160452747a38c56 0x1ec62c089e68f5b 0x2a8a3dac58115d5 0x47c46747b98c56) (w 0x1f0e2d18c588f7b 0x2b623e3c57f1551 0x18ac58c47cb8b02 0x111e00884469033)) (q (w 0x2ce2464c0e914a1 0xec5ca48cf8f8a 0x27d63158bde8077 0x2c6a503c22315f9) (w 0x13741fe4a3f8762 0x10cc1d8843087fb 0x10ce1488c4a8863 0x2b5240cc4431031))) (q (q (w 0x105c1fe4a4f8792 0x1d2c2c0874c87fb 0x6640698aa494a3 0x2a8e0d882a294b7) (w 0x2a9621c80f308dd 0x24442b24aa986fa 0xdd2488c249048e 0x15361ee803d0a9a)) (q (w 0xbc3d5807706c1 0x158a3d5c1a30c3a 0x2b6629b8ad586fa 0x2bfa575c0f90269) (w 0x1140e94afd90b6 0x1dc0ee81fe95ff 0x44c084871e9633 0x1b4c38984e09637))))))))) (q (q (q (q (q (q (q (q (w 0x2ce625b8514964b 0x2d861b385b70a89 0x3ac59e4b958c06 0x3ec14582c6967b) (w 0x2f7e12785de979b 0x512072c0e51709 0x311a5c2c10901be 0x726074862b0392)) (q (w 0x2d525f1ca351071 0x3a431587a3090e 0x7340ed884b17c6 0x21244af88d503f6) (w 0xa3c03e800d109e 0x187407481bb055a 0x6540a54b55906e 0x1f45fe4be38922))) (q (q (w 0x135c5cd4c0f81d2 0x1e4c420875110de 0x19cc13e88d510ee 0x130c4844c35869e) (w 0x312e0be8514987b 0x1d4262bc4c30846 0x3c05687931736 0x13ec0b58b3b085a)) (q (w 0x1a0c33c84cf0a06 0x5ae0068c350682 0xc5c3c98c3d10ed 0x7ea27dc2f3064a) (w 0x16b44af88d504c2 0xfc1b8816a9677 0x13ec1478b3b0c2e 0x6ec1568307106e)))) (q (q (q (w 0x97c0b9416b801a 0xf0425384ad12be 0xdc22e83e5099a 0x30d41a081fb02d6) (w 0x2cec30e86170c56 0xc1c41b84fb051e 0x5ae00681bb055a 0xdcc2ab8539007d)) (q (w 0x61c0b581408683 0x121c249834116aa 0x1f40dd8a33181e 0x5ae074862b0012) (w 0xd741a0c4cd08b9 0x7fa27dc3b3077e 0x17402f857b0b36 0x18741488b3b09f6))) (q (q (w 0x18ac1598a33034e 0x130c32d4b3b860a 0x16442c7885c96ab 0x42c08284fa9737) (w 0x4f459d81a30c56 0x303e074816b0926 0x303c221810b06c1 0x5ac0748b3b0346)) (q (w 0x13ea59dc13d0926 0xacc0d3861d0216 0x18ac59d8433037a 0x240a59dc16b01d2) (w 0x69c30e84fb00ee 0x18ac21981bd0566 0x303e59d816b01d2 0x7ec10181e10b35))))) (q (q (q (q (w 0x13ec03b8141067e 0xacc0d3861d0522 0x124c0b580e90c56 0xcd41a18672986b) (w 0x110c43b87ab0282 0x1334261845d1212 0xedc1e0879306ea 0x3a431585b10b5a)) (q (w 0x3a4481433585e6 0x1eac27d49039676 0x1eae0d180e90c56 0x15e21a0c3750681) (w 0x19a430f4c3d8bc6 0x108421187528cd3 0x2f1a63ac51518b3 0x1e543c78bc78b6a))) (q (q (w 0x27f43a94c7f8f1a 0x31fc0be874b14a2 0x1e5c0be875494a3 0x1a0c61e8c7514a2) (w 0x31d6261873694a3 0x294461e84c318fd 0xd041d889330d06 0x1a540aa8317069e)) (q (w 0x1fc03b87ab0886 0x240c09f81f903da 0x6ac19a895f11aa 0x2cec6078c350346) (w 0x3a43158307060a 0x4fe249848702d6 0x1c3a19ac5e30cf1 0x18ac597821904e6)))) (q (q (q (w 0x3a409f82ad036a 0x14540bb8c389207 0x1dc210845d096e 0xedc379886f06ea) (w 0x2fbc0b58903043e 0xa3c148861d165e 0x4fc15681b50562 0x293209fc62b01d2)) (q (w 0x294643789038b6a 0xa3c0da88d50e1d 0x3a431582b1055a 0x2cee09f87b3109e) (w 0x280a607c1d903f5 0x502489c5b51226 0xa440828c4703da 0x30d607481d90ece))) (q (q (w 0xdf41d1842510a1 0x30f43414c399072 0xec44998c391096 0x5540fc858f0682) (w 0x10cc34a8c471092 0x1d243b382910886 0x19409e807f00ee 0x214c24380e90c56)) (q (w 0xc1c18b834f0926 0x61c61a830511aa 0x213c3d98b3b12be 0x1d9a1a0c16b027e) (w 0x50459dc10b020a 0x3a409f81870682 0x7e45fe413f82d6 0x80461787aa8683)))))) (q (q (q (q (q (w 0x52a3d5c1bd02d6 0x1eaa0fac33f03ea 0x4fc0fa81bd1032 0x303c10f41f581d2) (w 0x13ec1e0807711aa 0x69c30e8291160e 0xab41598307060a 0x4fc0b580e90c56)) (q (w 0x3a40f68bfc867f 0x2ad227dc33f027e 0x61c5c947ab8b6a 0x1874148845b06ba) (w 0x5ac074862b0562 0x5ae19f81a3027e 0x13ec0b5834103e9 0x4fe074813f067e))) (q (q (w 0x5ae2bd85ad13b9 0x5400780190e75 0x127c28641f58ea2 0x93c2fc433f893a) (w 0x17fc5db4341848a 0x277619289e489f7 0x1c1a4f2c1df143d 0x124080449f893e)) (q (w 0x20625fec2c50586 0x11fa5fcc0e317f2 0x11fa607c05d00c2 0x2d2a617c05100aa) (w 0x5c00584ef0232 0xf3c2dc88da986b 0x30e60cc85490a8e 0x30f632184db0cc1)))) (q (q (q (w 0x236a63fc8970cc5 0x320e0cc84db09ba 0x3216306861908b9 0x1a124f8c19913e1) (w 0x66400346858332 0x1a260cc8688800f 0x1a2a349c1990d25 0x664348468b8332)) (q (w 0x1b560cc86d48d23 0x1b4236bc1990dad 0x66434746d18332 0x1b360cc86cc8d1f) (w 0x20aa105c1990415 0x66416f482b8332 0x2a3e0cc8a8e85bf 0x37246dc19911b5))) (q (q (w 0x66457b40dd8332 0x2b060cc8ac095ef 0x2d5a541c1991505 0x6645dc4b578332) (w 0x316e0cc8c5a9773 0x3012636c19918d9 0x105446d41998332 0x1ddc2438844980b)) (q (w 0x121424987689913 0x1dd2644cc891937 0x1b240ea4c9d8926 0x1a4436a4c9f8d22) (w 0x328e36481d29943 0x15d2652c88d05a9 0x329e29d81df0b2a 0x74e36886c503a5))))) (q (q (q (q (w 0x26aa654c4210bf1 0x543b349ab8b32 0x32ae4278019001e 0x1cca656c693075d) (w 0x28961578a250522 0x32be0e7830f122d 0x32c6100802f03f9 0x254252fca5f0ee9)) (q (w 0x4541694951834a 0x4544d24cb38c3a 0x1b3c38884c6996b 0x2d2c1c8847e996f) (w 0xa8401285589973 0x70c2a94559853e 0x18f415087fe9977 0x17d265ec6590c02))) (q (q (w 0x32fe2e8866107de 0x1374660c37908d5 0x3fe34480fe9987 0x784662c38d0aed) (w 0x13542688704998f 0x24ae0eb892a9993 0x2072665c2d705a6 0x19e2495c2d71256)) (q (w 0x3ac22e4ccd8652 0x165c3f04ccf8c56 0x334e07c82c499a3 0x33443194cd58506) (w 0x15ea66bc33b0c46 0xc9443b4cd983be 0x337618f887699b7 0x221266fc59110dd)))) (q (q (q (w 0xc9443b8ce189ae 0xbfc3c94ce38616 0x339e02a893299cb 0x153c2bc836516b1) (w 0x216c1618627039a 0x16b41418a4d0b6a 0x2d6621285af0b56 0x16b45ac8a73101d)) (q (w 0x240c57e4a738b5e 0xc2c1348a730b2a 0x7d466b887319be 0xedc1e083bd04fa) (w 0x203a539c7e110de 0xabc4a6828119a6 0x15e40fb87e096b3 0x181c0e6896d06ee))) (q (q (w 0x16b407c82c50592 0x112c30f4cd396b2 0x16bc2d8828d11de 0x334c6324ce98c56) (w 0xedc24184911082 0x334e31583c1077a 0x2334675c5950aa1 0x17ec3f085b510b6)) (q (w 0x87410c82690842 0x32ac31585af0b56 0xedc1de830b19a6 0x1fe4674880f0782) (w 0x337c199886f14e6 0x28b2669ccd710e6 0x2e4c1588bdd0c3a 0x7aa66bc62b01d2))))))) (q (q (q (q (q (q (w 0x7ae2d785ad03ee 0x33a62ba80610ae5 0x116c57c81eb1722 0xab4158861d0522) (w 0x18ac2d785ad0426 0x16bc2d68ce895f3 0x236618588d89723 0x2d661c68b591081)) (q (w 0xaa45ac88d90af5 0xc2c2d785ad0502 0xabc0f587e08553 0x335c632862b0552) (w 0xedc1de83c10672 0x2be407180eb0de6 0x29cc3fc833319a6 0x7944f5857a8553))) (q (q (w 0x1bcc154880f051a 0x334c57c80eb01c6 0x1fe419985af0b5a 0x29440fa42a994e6) (w 0xef41db826904fa 0xe3461243338782 0x2366499857a8673 0x203a4f5c11505a9)) (q (w 0x2ec0a54a5188be 0x4443794a738292 0x16144374af9820e 0xc2c5a4886e96b3) (w 0xc9443b82a910ca 0x30962e58b728553 0x334e611843f0e85 0x236a674c5ad17fd)))) (q (q (q (w 0x19f43394ced8b7a 0x33c632f82c899df 0x33a2679c0e717c5 0x17ec213884f0cfe) (w 0x9f40fa82690b6a 0x21bc1db83c1077a 0x33bc4398b590fc2 0x33a62d885ad0552)) (q (w 0x33d62d885ad0ce5 0x4fc14485590ff1 0x3f425c865311b6 0x168450d850d01f6) (w 0xedc1de8cab104e 0x133c33c4cf78782 0x173c2e68cf719f3 0x17ec45b85bb0b7a))) (q (q (w 0x16c42d68cef10e6 0x33d433f8cab084e 0xedc1e083bd03ea 0x16b42d88b5299ef) (w 0x22bc45182d296a7 0x33dc40780a3021a 0xf041de8b531082 0x5fc67c85128147)) (q (w 0x32ac21380a318ca 0x7d41348cf50cfe 0xedc1e083bd04fa 0x21cc5ac87e110de) (w 0x16c42d682a919de 0x9a452040a399d2 0xf041de827d03ea 0x21bc0518877076e))))) (q (q (q (q (w 0xdf41ce40a38fc2 0x16c421f861e8553 0x228e315828d0b5e 0x22be0518cd110c9) (w 0x24cc42786810911 0x22bc2b98b91003a 0x21942d783bd0b5a 0xddc2bc44898146)) (q (w 0x290607c8c54915f 0x1f84037827d0ea1 0x12244398cdf0746 0x2d661bb857296a7) (w 0xccc57e4b5396a6 0x122443987e10b2a 0xedc1de83c10667 0x2d4a244c0a310ca))) (q (q (w 0x9f40fa886f084a 0x219424485af0b5a 0xef41e08c650146 0x25b2244c7e1076e) (w 0x32aa5a9c2c70c0e 0x154a5c8cc1b003a 0x21ca0f5c5ab03d6 0x12245c88cdf99be)) (q (w 0xf042d780a310ca 0x12262d683b7077a 0xd942128b590739 0x21942d785ad03d6) (w 0xef413e81f50146 0x7d20f5c3b70782 0x2bf4134827d104a 0xf04437848903d6)))) (q (q (q (w 0x7ae3f083bd076e 0x11b20fac0cb1005 0xccc0f5448981f6 0x21941de83b70782) (w 0x3840a240a38146 0xcce02e89f883d7 0xf0608480e1028d 0x25b2412c62b0c3d)) (q (w 0x33624fcc0f91536 0x271a5acc5af0b5a 0x288c22e4b9186fa 0x16c427686789447) (w 0x13d433c4cd98b5a 0x33d621b846a99d3 0x33de114822d0a8d 0x313267cc11505ad))) (q (q (w 0x24ea626c5ad0b62 0x48416b491b9236 0x30962bf8c2499f7 0x27ca67ec61105a1) (w 0x3f450c49f386fa 0x43c23f4a19870a 0x2db61858b6c99ff 0x1cb2613c061184d)) (q (w 0x1841c84d018dae 0x340e0d5829e80c3 0x2102682c5cf11b5 0x18f432b4d079302) (w 0x342e2e589c69a13 0x11c2686c4210be9 0x10841be858718c6 0x19f4649887698c7)))))) (q (q (q (q (q (w 0x16bc2d6801d10ca 0x24fc340884f10de 0x135c4984d079a0e 0x344625b893a9a1f) (w 0x344e62e86910d91 0x1f82668ccd11a0d 0x1f1a68ac85b0b32 0x336c67747c786fa)) (q (w 0x336e2d685b110ee 0x18f426b89d310dd 0x14045964cdb99b6 0x219466d884110ee) (w 0x108455a4cdb99a2 0x21bc68bc5b519df 0x2194683857d19b6 0x15f468b4cdb99a2))) (q (q (w 0x2d2268bc8651a0e 0x345c4374d198616 0x334466d867d10ee 0x33444eb884e99a3) (w 0x336e0bd879299a3 0x33466838cd11a29 0x1e4a67dc31d19f5 0xb6c46d4d078986)) (q (w 0x345e210898a9a2b 0x52268dc4cd08a9 0x16c1c84d1d80e6 0x347e0d5855680b7) (w 0x4ca690c4b90a19 0x135c5ce4d2381e2 0x34960678cac973b 0x1982693c285053d)))) (q (q (q (w 0x2bda694c4d90baa 0x120c2954af7804e 0x136c6564d2b89de 0x10dc26d846a9a5b) (w 0xa1c5474d2f86fa 0xe941e685149a63 0x2ba428a4d338836 0x33a2574c41b06ce)) (q (w 0x126c32a4ce9865e 0x3dc3494d358c7e 0x20943fc4d3781e6 0x190417b8656904b) (w 0x34ee11288da9a73 0x33a62d685b119d1 0x2d6416b805f1265 0x21da5acc3bd03be))) (q (q (w 0x21945b78ce999d2 0x21bc42787e116b2 0x2e5442d4d3d88c2 0x1b0c2be85950da6) (w 0x13ec43281d50af2 0x209c2d085ad13a6 0x17fc0e687e110de 0x5ac50d886489f7)) (q (w 0xddc21b84fb10ee 0x11b40e6824b009a 0x203c07c8c5508e2 0x1f04109830b1a7a) (w 0x13ee3b985af043a 0x13ec69e888519b9 0x3374634880e99bb 0x2f5a27dc77309f6))))) (q (q (q (q (w 0x280c25b885b0c4e 0x1bcc4b7863d1212 0x10fc2418c35183e 0x63c437830b0146) (w 0x18f44e9886509de 0x21bc27d8841109e 0x213c1858cd910ee 0x209261ac4fb1082)) (q (w 0x3bc16282810506 0x16bc2d8843f1442 0x21dc33f8c4c904b 0x21044278885189b) (w 0x24c227dcc3509f6 0x21bc27d877319b6 0x17e411385f489f7 0x25161798944986b))) (q (q (w 0x2d3a66ec37f0d15 0xdfc1d14b4f81ee 0x34fe1b3839c9a7b 0x3e4023804516a5) (w 0x216c0d5891296a7 0x23bc60082b305e6 0x350643787e1051a 0xd1a6a1c6cd0d85)) (q (w 0x16841858c5b128a 0x18f443780a3104e 0x174c02681d4928b 0x27e45a488cb0592) (w 0x16841d786cb128a 0x13743b9886f104e 0x29da4a2c4fb09b6 0x29de1a382b10616)))) (q (q (q (w 0x20dc07188e50de5 0x18ac3f0828d1a82 0x19540b08792906f 0x18f44a285bb0cae) (w 0x1dcc07c817710de 0x21dc33f8b1291cb 0x16b441b880f11ca 0x239642784fb099e)) (q (w 0x251417985bb0cad 0x28c31e818f14ee 0x25163b980f910de 0x251443b867f1659) (w 0x203c07c81330196 0x1fe431588e5106e 0x210442784fb099e 0xc241a348378ee6))) (q (q (w 0x17d24a2c31d11cb 0x29de2dd86550792 0x197c53b893d18b5 0x168431e84dd09b6) (w 0x335443784fb104e 0x19fc33b4b138ee6 0xc2c5898877165b 0x2512589c80f19aa)) (q (w 0x28c10e8213031e 0x2c4c41b829b109e 0x1dcc2d68841106e 0x20de42784fb099e) (w 0x25161f783f30739 0x155c46d8b1386ca 0x216c46685bd0936 0xbcc50186570cb2)))))))) (q (q (q (q (q (q (q (w 0x197c53b818f068e 0x864185830f061a 0x16bc2d585a1043a 0x21bc27d80a3104e) (w 0x209431587e10c7a 0x13ec26788a3101e 0x33a410cc837109e 0x209440745ab909e)) (q (w 0x21dc66c830b0b56 0x213c27d84cf0432 0x4845104219906e 0x20966a181d48b57) (w 0x216c25b80cb0e71 0x21bc50186590542 0x228e1798c208e73 0x213c27d84cf0b55))) (q (q (w 0xa0c672873889f7 0x120c21f84fb101e 0x1fe441b884f0c7a 0x213c41b8c4d0432) (w 0x336c683893a8433 0x164443787730432 0x866668887310de 0x216a27dca5510c9)) (q (w 0x2be44378a0318f2 0xc741a3888305e6 0x8640ca863d0146 0x320c5db4739851a) (w 0x12f42dd85bd18b6 0x21bc32c86570f26 0xc34187834705e6 0x28c41385a10616)))) (q (q (q (w 0x1dce10c81950c7a 0x5123c9c0e90431 0x86441bc1950922 0x27b450148738f26) (w 0x21bc41385a11872 0xa241278a3b10b6 0xb2437982810c0a 0x3bc082810b058a)) (q (w 0xfe426d879310e6 0x18f43b988850cc6 0x1ce639c880f0432 0x5245048c2f0de5) (w 0x2e14277810f0432 0x65439c88410916 0xdf443247398432 0x10941a047738746))) (q (q (w 0x2196070821890b7 0x862439c03108ad 0x219437948cd8922 0x1f845ac84fa90cb) (w 0x118408682d7039a 0x13ee10c831d10de 0x28240a28b8710c9 0x210424581150292)) (q (w 0x13ee10c819509f6 0x52c082807d0de5 0x23343f08bfb1726 0x8640ca88030196) (w 0x13ec40787390ff2 0x213c39c87f919ca 0x1ce60e682c889f7 0xfea432c8970cb1))))) (q (q (q (q (w 0x213c10c80a30cfe 0x337a1fdc4fb10ee 0xfee1fd84fb99a2 0x141c10c813f0fc1) (w 0x17f42b2484f87f6 0x23362e589d310ef 0x61c0518683069d 0x33441fd85070432)) (q (w 0x239252ac3fb19c6 0x84c18f8a6b030e 0x295410c80a3043a 0x2be612985f891cb) (w 0x1a2a5acc84f0ff1 0x130c06d4b8781fa 0x2ede1fd8219024e 0x2edc2868abf0cb1))) (q (q (w 0x3f434286930d3e 0x209c2d08bcd18aa 0x1a7c06d45a187f6 0x1dca55fc6850d3f) (w 0x339c3a8816b084e 0x7340fd806500fe 0x8743e082130b42 0x118405185af077a)) (q (w 0x6ac3f0821914aa 0xfec150829f004a 0x2d64472880f0506 0x84e5ac886f19ca) (w 0x159210ec1d11431 0x19e22d0c24b04a6 0x295410984cf064a 0x51a109c5ad0b62)))) (q (q (q (w 0x121c0a345ad81ce 0xa8437980cb00fa 0xb5c140829503ba 0x1c35545af85a6) (w 0x12405a802517fa 0x200c22f8917053e 0x4542d745b18506 0x1f8410988410616)) (q (w 0x16be42787f90432 0x8640bb84870289 0x30443a846ab8196 0xfec35585130846) (w 0x7ea1fdc0cb0432 0xb1c37981cd00fa 0x28c07781130212 0xa7c0d583fb0432))) (q (q (w 0x16bc40782831006 0x1fe43f082131082 0x121c23e40a3909e 0xb5c65981df00c2) (w 0xef618e8219077a 0x209c1de85b1101d 0x28c1098841024e 0x8643f0884f0ff2)) (q (w 0x3bc08a8a50877b 0x84c4208219077a 0x28e42787f90146 0xbba1dec1ab03f5) (w 0x210410c83b706ea 0x2fbc15681bb0426 0x1f8405182f30f26 0xfee11685fa876f)))))) (q (q (q (q (q (w 0xedc3fc8ce50145 0xede03b83208147 0x86421f848708f5 0x28c26782131082) (w 0x8641098841021e 0x84e0d588d68147 0x17e2051c4fb0145 0x11ba10cc3f907de)) (q (w 0x13ee69b8693070a 0x195a2d7c3f51185 0x1ba418945b18b82 0x1bce32086568d57) (w 0xd323a8c5f510d9 0x66c33c477384d2 0x1f0611285fa8f27 0x1f861d7837f0d25))) (q (q (w 0x1b9c18182050625 0xc0e34486910dd2 0x1b9e4668a4311d5 0x87a3fcc1e50aed) (w 0xb5418a831b034a 0x182218ac0a305a6 0x17d2407c5a90b4e 0xeba413c3ed07ea)) (q (w 0x24403148418c86 0x191416d866480c7 0x1c36381870c909f 0x1b42437c2f71a4d) (w 0xa2415e82bf04aa 0x23ae33f8c3a91cb 0x17ea50cc0430745 0xd46274a43879e)))) (q (q (q (w 0x290c1d740358aae 0x6941684a43950e 0x3ec05c4a51834e 0x2d6607d846e94ab) (w 0x2a425dbc31f0ce9 0x28c18c4a9181f6 0x87e051821e8633 0x247218bc0a3062d)) (q (w 0x28c3d3491d8146 0x246605189188f4f 0x23c24afc0a312bd 0x28c19448f18146) (w 0x29760518a5c8653 0x20724e4c0a31391 0x28c007481d8146 0x28760518a1c801f))) (q (q (w 0x2a024e5c0a31395 0x28c00a4a818146 0x660518018802b 0x283a58fc0a3163d) (w 0x28c5b24a0f8146 0x2ef60518bbc96cb 0x1c3a46ac0a311a9 0x28c665470f8146)) (q (w 0x30860518ccc97fb 0x24aa4a8c0a312a1 0xaec30440a38146 0x1d9405a80fe9257) (w 0x30e64af82ac81ff 0x1daa562c6411589 0xd1a626c187031e 0x3c3d24c4f84d2))))) (q (q (q (q (w 0x332e08688f698f3 0x47416b4ccd851a 0x336650f872e99a3 0x27b653d89ed0cb5) (w 0x2c92372c68f0dc9 0x543984cdb98b6 0x279266fc00f0032 0x62c39b4ce3851a)) (q (w 0x339e33f885099cb 0x31ca4f6c5b513d9 0xc1c18c4ce98506 0x6400a8c789a0f) (w 0x19e03383a298f3 0x602693cc710ab1 0x69466c4d4184d6 0x5c0d3800d0026))) (q (q (w 0x28e19780a299b3 0xcbc45f86170ce9 0x1adc6a086d09a87 0x3c00c871a9a83) (w 0x5be0b781749a8b 0x317204fc10b013e 0x180414f4d47953a 0x30fe2ca8c3e9a93)) (q (w 0x11ba6a5cd490cb1 0x15226a6c0fd06fe 0xcc419a4d4f8a6e 0x35462e48676866b) (w 0x354e28a84270e69 0x355631481bd187d 0x238a6abc0ef117d 0x6f44a648e38222)))) (q (q (q (w 0xc9c10f494d8c52 0x543a243278656 0x3fa6acc00f0032 0x18226adc46b0096) (w 0xa546244d5d8c7e 0x351600a8d449abf 0x2a446b0c24b03a9 0x77c1684d63979a)) (q (w 0x359e0c788069acb 0xc5a6b4c1dd19a1 0x3026604835104ee 0x198a1e4c3c90739) (w 0x27bc6534d6b8ba6 0x8ac14f4d6d98be 0x35c62e985f69adf 0x1ba636686e90621))) (q (q (w 0x313a6b9c6c50e09 0x15944314c4f8616 0x169c2d281cd03be 0x35de0868c0c9aeb) (w 0x35e608e81171065 0x165c0d0c1a10aed 0x25664ac83a09af7 0x1b926bec9ef0ae9)) (q (w 0x36061298d7f845a 0x291a5aecb5d12bd 0xa345ae4d83899e 0x3616207817296bb) (w 0x22343f6826313dd 0xb5430d82d70b2e 0x36262cb86329b0f 0x20ca6c5c06f0ea9))))))) (q (q (q (q (q (q (w 0x196a6c6c1050216 0x10ac3ea4d8f896e 0xf2c1ce4d918852 0x3656082872e9b27) (w 0x1c7a4aec95d12a9 0x42c1904d9780ee 0x366e5668d709b33 0x87a6cec5cb15a9)) (q (w 0xac4156828f036a 0x33b62dd8cec9b3f 0x2f026d0c1050f49 0xd0464f4da3864a) (w 0x369e2f386789b4b 0x1c826d4c06f0745 0x1a409a4dab820a 0x36be2e485789b5b))) (q (q (w 0x19e26d8c5e11265 0x6ca6d9c175081e 0x77c6bd4db58d82 0x2ff61938bfc9b6f) (w 0x1c7a6cac10b1b29 0x22326dcc10b020a 0x77c62482d70cda 0x2f826ddc597111b)) (q (w 0x9a42fc4be18b2a 0x36fe1798a849b7b 0xb1c6e0c24b1581 0x8ea6e2ccd51b87) (w 0x36da11dc8d50676 0x16644a3433b823a 0x36de2cb8638928f 0x37025c8c0ef1721)))) (q (q (q (w 0x75c5d64dc185fa 0x182c50f8bb712e6 0x32c40e549738c22 0x371e17e8ac0975b) (w 0x37261c283831959 0xe8a6d7c3771b5d 0x6745a04dcb8846 0x2d0605d82d4833b)) (q (w 0x21e26e6c26105ad 0x8026e7c85f0b1a 0x212247ec8fd11aa 0x15d26e8c8510b16) (w 0x35f42bb4dd38bc6 0x294618e8a509bab 0x374e10f89511ba5 0x5226d7c1cd1b5d))) (q (q (w 0x2ecc4054dd7821a 0x34126ecc5c90b96 0x99446c4d058b9a 0x2a7a04ec0a1013a) (w 0x121c65a4037806e 0x23660868d9484cb 0x2e52318c6210c61 0x19fc4ee4a9f8b1a)) (q (w 0xf0624383c093bb 0x334a5cac5851489 0xa2c52a4cb5890a 0x334e5978d9e94ab) (w 0x302204fc011013d 0x168c6764c09830e 0xd5e1ab8dc899db 0x272682c5a51a09))))) (q (q (q (q (w 0x73c488409d84be 0x160028d6284bf 0x290a488c30d1609 0xb6c181435586aa) (w 0x290e2c18ad88607 0x27a52ac43914a9 0x2a341aa409f8776 0x27b62c589ec86ab)) (q (w 0x177a56cc22d0bed 0xcc46d34d639a02 0x178449a4d958a06 0x79a49ac53b0b26) (w 0x186c16940a18142 0x21842c0886a9b3f 0x37262c487f49b4f 0x202a6edc11d0e3d))) (q (q (w 0x163c3b64ddd8b12 0x186c1498dd29bbf 0x374e0ef832905a2 0x37863e2858b0f6d) (w 0x20426f1c2631ad9 0x16443fd4de58b22 0x36860858da09bcf 0x1e926f4c0f30265)) (q (w 0x10a42954deb822e 0x37be01c84569bdb 0x87a6f8c17b0efd 0x2640ba4df383c6) (w 0x88c2fd4df589e6 0x36ec6c34df78456 0x96410f4d8783be 0x33ae29d8cea84b3)))) (q (q (q (w 0x17d20cfc1df033d 0x6fc2b74df9883a 0x28ac0cf4dfb8a76 0xd8c1af87ec833f) (w 0x378e6f18ca69bfb 0x136c21b86430949 0xebc2db8df8894b 0xbec36a45b7987a)) (q (w 0xdac47442f585ea 0x1c1217dc1b11546 0x11b44158437153e 0x23a61ea83748c87) (w 0x128e25186ad02a1 0xb42356c2850541 0x1724185857b0c36 0x11c4400888706ee))) (q (q (w 0x28142354a9f88da 0x281633388870b92 0x31fc2e488af13f1 0x1ce607c873901f2) (w 0x1b0c23681590945 0x327c0ea843914aa 0x92c034806d05b6 0xb1c57581331006)) (q (w 0xae415b828319aa 0x10e464f44a381f2 0x36be6d78800915f 0x22ba6fcc94318aa) (w 0x31a462a846d061e 0x22be07c82b9056e 0x37e626b80f91bf1 0xb1c6ffc04d08e1)))))) (q (q (q (q (q (w 0xddc1d04e0181fa 0x3816201857a9c07 0xd72703c5910be9 0x38261e180150032) (w 0x1f82705c37306de 0x1f861d283a306ce 0x2fc2706c1171bf9 0xb5a621cc430256)) (q (w 0x3543cb4e0f80be 0x384e37a836c9c23 0x3e462a8dff115d 0x165c6c38632915f) (w 0x37fe06a87989b0f 0x19a70acd890fcd 0x10dc2364067884a 0x2afa70cc4db1c2f))) (q (q (w 0x9414f4abf8eca 0x10e42444e1b957e 0x144c54c8ae08913 0x10e42364ae19116) (w 0x357a07fcabf01fe 0x39c3b34d5f820e 0x1b5c5854e1d81c2 0x387e19387a69617)) (q (w 0x1c82710c0d91545 0x35444e34e2381c2 0x3e406a8bda9c4b 0x389e30e82d097b7) (w 0x288a69fc41b1a7d 0xeba511c4350c06 0x110430f4e29886e 0x69c0d483c31c57)))) (q (q (q (w 0x38be076845c9c5b 0x1cf2718cba705a1 0x9f43ab4e33980e 0x372e0378dca9c6b) (w 0x2fca71bc61508a9 0x5e444a43238646 0x38ee64f82c69c73 0x271a650c2891941)) (q (w 0x179c1914c7b98f6 0x2e3c21b8cac8647 0x271a2f3ca291552 0x37fc1504e3d8b92) (w 0x271c1858d509c7f 0x390607c89f91aa3 0xd82721c0bb01d9 0x3e409b4e458786))) (q (q (w 0x392626784709c8f 0x1b52720c0f91c82 0x93c46d4e4b861a 0x1e3c0bd876e9c9b) (w 0x130626085149c9f 0x8f40154e518836 0x5f439a402b815a 0x122455f40ad8eb2)) (q (w 0x394e0868a66847b 0x39564e985ff10fd 0x1e8272bc1e505a1 0x3a422e4b2f965e) (w 0xa0407782d29cb3 0x130620f84c09cb7 0x50272ec2111779 0xe0c4534e5f80e6))))) (q (q (q (q (w 0x10e42374e618b9a 0x198412985da9cc7 0x221e2ff88870bb7 0x397618e8e5d0f4d) (w 0x25e2732c68b0d6d 0x9f40fd4979839a 0x12ec5434e678e76 0xeba25dc5130a22)) (q (w 0x39c3d24e698836 0x388e0738e229cd7 0x190a70dce1b1005 0x3ec5c3464386f2) (w 0x16945218862970f 0x168c2d287509cdb 0x1b4c1278b5a8ea3 0x2d6e7368a43146a))) (q (q (w 0xe8c1ce802306d9 0x39b437b8cc89cdb 0x1a2c5c38e629cdf 0xe741b583671992) (w 0x2202731c37d043a 0x2d62440cd4d008a 0x1c434b86890872 0x8741ce83a30046)) (q (w 0x15ea038c76506fa 0xdf472046978c26 0x35c067869296b3 0x386e1418e1a9ce3) (w 0x39ce30184630ac5 0x15a273ac0910e3d 0x45c6ed4e7786ee 0x84011854a9bb7)))) (q (q (q (w 0x39ee2c8887a9cf3 0x1e5273ec58f0f19 0x16244354e7f8b22 0x3a0e2c4876e9d03) (w 0x390272ac4cf1ca9 0x2a6c5144e859052 0x3a1e2678a1a9537 0x365a744c0eb0e65)) (q (w 0x88c5ca4d9781c2 0x2c560368b149d17 0x3a3607b838508e1 0x344e1be8aa91a25) (w 0x271a553caa71059 0x15a2747c0f7070a 0x299a748c9c70582 0x271c2b480ef039a))) (q (q (w 0x286c32f89c69d27 0x2bfa74ac0f913f2 0x107438b83a30d8e 0x10dc2b38b2509c2) (w 0xdf450d8a290c06 0xda403683a08d8f 0x138459287130d12 0x11c421b85a507f2)) (q (w 0x8744b682b7138e 0x2aa41be82b901f2 0x173c2e686c695ff 0x28a44e383590b4a) (w 0x296c4b5435986fa 0x1b1e36186c90d12 0x15d24bbc27d12ed 0x11c24c2c573130a)))))))))) (q (q (q (q (q (q (w 0x25ac34846438c86 0x2d455f496b94b6 0x7141b985569d2f 0x51403c8daa9d33) (w 0x6145c68e230296 0x191418686649b57 0x3a6e20485ea9c47 0x2ae274ec59110d9)) (q (w 0x65c74fc34d05e6 0x1094426874f0cfe 0x1d44134831f0842 0x21d474e886d151a) (w 0x10843a84e9d901a 0x18ca750c86d0ea3 0x77c2cb8dbb11da 0x36ee33e834e91db))) (q (q (w 0x2132751c5931301 0x21b42c68c8d0ea2 0x21d475188590c46 0x3a744384751907e) (w 0x20323a8c8630ea2 0x28ea74ec83f0242 0x27dc16b4ea381d6 0x169c2d2831f0b12)) (q (w 0x1d444068e9d10ea 0x21c464788748ea3 0x11e23a8c83f0ea2 0x11e24fbc43f0906) (w 0x16244314e9d8c1e 0x31426bac1df1aea 0x299a628c5a70b4a 0x20fc3ef81211aea)))) (q (q (q (w 0x4843cf4a67901a 0x299c4388ae7099e 0x1d46406883f0ea2 0x2afa533c0d70d15) (w 0x1d943458705097a 0x13a4264852a957f 0x35d62798dec89d3 0x170a1e9c3d30109)) (q (w 0x73c4f343cf879e 0x4dc59983a29bdb 0x1b41418d309667 0x4cc09c82a10086) (w 0x69c0d4861e9a63 0x3a9e2738bb69d4b 0x14ec2bd81a51be5 0x3aa66fa873e9be7))) (q (q (w 0x3aae1ff80150721 0x199e26c85d10ccd 0xe4a154c5870551 0xe242b9439388ea) (w 0x16d42ac4ead8bc2 0x7c0994eaf8b7a 0xe144684eb1826e 0x65c057438583a2)) (q (w 0x116c25484cc9d67 0x1152254c62b08ae 0x3ade7058eb58996 0x3ae6308861d07b9) (w 0x15ba07fc23d01fd 0x11b211ec1c51466 0x1b4424e8709166a 0x388c2e8825319da))))) (q (q (q (q (w 0x18f4461888513a6 0x11941624b358b7a 0x1c2436a8289158a 0x1c143818d6b1692) (w 0x2cd426e849b18b6 0x2cd62de83d10c7a 0x159a6b5c4b9075d 0x1ed409b8045008e)) (q (w 0xd7c1b08478808b 0x3af626187449d77 0x155220fc41f1511 0x98c6524a898b26) (w 0x3afe10681e30f4e 0x1964760c63f19d9 0x3b02761c4c31592 0x34142fa4ec18c82))) (q (q (w 0x389627a8e249d8b 0x236a718c31d1c61 0x1f46fe4ec796a2 0x357c0ef81ff1632) (w 0x357e4af8cd29633 0x3b260d281a90aed 0x3b2e27e84f718f1 0x1c6a766c5990f6d)) (q (w 0x122c2984ecf8b32 0x69400981a09da3 0x165438d41a18352 0x10dc24d846a9da7) (w 0xf261e683c89dab 0x17ce2da85f31cd9 0xf0a456c8ad09bd 0x3b5e298852d07ae)))) (q (q (q (w 0x115a716c6471c59 0x69c6234d8f9b1e 0x150c6c74ed98346 0xf741ba4d8f86ca) (w 0x3b761f988da9db7 0x6cc0e887b5058d 0x1ea436886bf0d16 0xe042b447b58f7e)) (q (w 0x16241d14edf83a2 0x2e2621f8b889dc3 0x4c3ae855b090e 0x3400b872b113e) (w 0x1d12771c75d0026 0x2fec4c7c0cb131e 0x1d74009800d002e 0x2b2406887b49dcb))) (q (q (w 0x130c401892318e2 0x1df41418e2105fe 0x12443d98a35039e 0x1ed63ae82831dca) (w 0x263a51ac2ff0e89 0x263e009800d002e 0x34414184c31a4d 0x349e3d482ff1006)) (q (w 0x1d1469388370f65 0x263c009800d002e 0x8743da875d0506 0xa0c4c747b58b12) (w 0x1f243ae8493028a 0x1ed63ae81870f6a 0x306c3d98c930f89 0x371c63648378eba)))))) (q (q (q (q (q (w 0x11c42ff84390cbe 0x73c1be8a29138e 0x1ea416282c7043a 0x1ed407782830f7e) (w 0x1cea4c7c57d1dc6 0x9f403287c5139e 0x1e740fe88fd06fa 0x4c00680170b12)) (q (w 0x349e10d81a50346 0x124c5c088370f99 0x263c69387c90c46 0x27da41bcee30eba) (w 0xffc1c8498f8722 0x2d245b689c69a4f 0x236416b4b6d8b96 0x5c41b872f063a))) (q (q (w 0x1d740d28013001a 0x1e84623875c906f 0x20de0d381a3106e 0x1d7446cc67d1881) (w 0x1f142e688b69b8f 0x6940d181fb04d2 0x20cc77080650e36 0x4c00680171b8e)) (q (w 0x371e41b837b082a 0x158c2fe89d30f89 0x5c2c387209c43 0x13647108013001a) (w 0xdec6e387cd0baa 0x3b343ce4dc7906e 0x11fa710c57d114e 0x133c26e872b113e)))) (q (q (q (w 0x3b36009800d002e 0x17541bd8e211835 0x1d7441b8dc70f66 0x1c7c3118c7c9837) (w 0x4c00680171836 0x306e6e387b30eba 0x122c2768b5f1dad 0x38961928e249c43)) (q (w 0x311c3d287b501de 0x336433f8e210f5e 0x1ecc0ca81a3034e 0x16241bd875d1b8e) (w 0x5c0068c1b1066 0x4c41b83eb0722 0x137446147b58ab6 0x122c76688c29837))) (q (q (w 0x1f342ea8c1b0e56 0x371c3d983910f6a 0x1d74009800d002e 0x1ed641b83eb0ab6) (w 0x20de33f84ed1da1 0x26ee0d481a31375 0x171a60dcecf0f91 0x155a623c5511376)) (q (w 0xde42384aaf955e 0x2946528872e9b8f 0x3886009800d002e 0x311a0cdc19b0af5) (w 0x311e0d481a3041e 0x130c3be4ecd9da6 0x3b46210850d1d9f 0x243e1bb890f0aad))))) (q (q (q (w 0x3b5e36686db04dd 0x3b861d180a504dd 0x2552771c0ed16e1 0x19e4369863b097e) (w 0x398c2ef83250e4e 0x133c71087bf0f52 0x3b441fc85c91a6a 0x16342fd85f50492)) (q (w 0x398e32e85b50842 0xebc03786e304dd 0x1ea428484bf1666 0x269a772c4cf0f7e) (w 0x3b944aa85fd16a2 0x1cac21f84870e66 0x3400b865d1cc6 0x34d43df87a90026))) (q (q (w 0x92476883f9140e 0x10842c685fb0bea 0x3b943994ee78b6a 0x24b4395843f090e) (w 0x5c77387cd09ae 0x281c69a8013001a 0x17d41248ed107f2 0x16d4210858d0bf6)) (w 0x1dcb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1324114371378864147),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,729663412976517148),(14,9187550532977523703905),(21,62871669742819887916654734),(25,66800826099900788803485832),(26,604186074244249544311061151885),(27,13221855373),(29,9482599339720264851589),(34,299612925378856203508879925255),(45,126457663250575),(48,126457663250599),(49,7305658333200229924999),(51,508963937195270151),(56,31435871731116694447521808),(75,8191210148874247389329),(78,1040455773099253903),(79,999912927468396679),(80,7637771794018120884358),(81,9408663730893022838934),(86,684626314707345432),(99,100067639189659),(110,19949194611137382822494212),(114,7969808679346279424133),(127,28412966620526596182818820),(159,123157450399897),(181,631419243840446821342454792354),(183,8191336241416805433486),(204,32040223829836485148057604),(205,571996609764312226408547811408),(206,591805464999363113123472277638),(207,70126220951341721758015625),(208,127558852722851),(217,1315106069726666756),(227,810742502202318980),(228,8412530547011920011396),(229,1026919682631049348),(233,32038674285319895036256262),(234,1324114368627269638),(243,819750800968704134),(244,131404995559591),(245,972865490711134355),(250,81917643251765),(261,1806001728584532012),(265,90713400713236),(268,508963938873499696),(270,468430991934283783),(271,102266259734690),(285,9482450709936640147618),(286,1044961019779252357),(294,30239925592079),(296,92369245610036),(299,1153059505598488736),(300,860289795288826018),(301,139654017433777),(302,69822476669742844266422359),(303,468430989786751023),(306,122060220588185),(307,8781505959783715618961),(332,837769598330101906),(340,508963388580823108),(342,103366241058964),(347,1491011),(359,8781695141208258961583),(367,3984911079677370925084),(373,69825498357789),(375,118210654806169),(376,1099002567986733211),(378,14905446626656480772125),(381,468429890140667909),(385,2555747037188128539523617407418372),(394,100617260728470),(395,12819202210),(396,140200551743650),(400,118757524684936),(401,1153061707440578735),(403,105015642783906),(404,1148522920622260386),(409,972869339471618183),(410,1148555359436914863),(412,1040453574143393927),(413,75264155684703895750516887),(415,53332421533776),(416,508963937866604583),(425,80273342496835),(426,1010193228048634083570570797104),(427,262474421489161483201370275844),(428,311995045891706633424367697942),(429,213861857525859),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(438,1459221259950268420),(442,125358017388676),(450,463918594066161671),(451,12027736550504854511622),(455,16712007833),(456,126457663250566),(457,1035947224662728838),(471,15053020595190753755202),(473,923326993851793540),(475,972870438513459335),(476,932334193106534532),(478,792726454290939941),(479,986377388634980484),(480,118207768846472),(481,119860593524899),(484,57180846399558),(487,13429734148748914237484),(489,9887945740058032709636),(494,1098997070428741780),(507,38387453479846891496267846),(509,4169432579004164341805),(510,69826572378191),(519,16040902799),(527,4169459613798752854093),(536,15034097808),(537,1031423831812808851),(542,1751949738842415122),(547,1035946675980648595),(555,120960776175764),(559,34088551882774),(571,14966907031),(580,51682885427219),(591,1801492083522560018),(593,3763527634444456501268),(594,572007736318550042),(596,8265114234704732004500),(600,628941247698974383220416757902),(601,1098998720098427028),(605,1010193228122421062063626649629),(608,508960089374457885),(628,1013430327178821792),(637,1012666085185398941849200246788),(642,9003029041897000100018),(668,1941645),(670,15436906723),(678,73753072152123709762871444),(681,1062977070777794724),(684,247607957346947703477347958790),(695,1044961022799282309),(720,468430992672546863),(725,123709958054071),(726,972861642218995845),(727,69825297244231),(728,67076987781165),(731,67793203930858071529951519323565178946),(737,13429734148748914294828),(739,15906472108),(748,13503584177088541540430),(749,906210496653181138927253831743),(750,13503584177088541343783),(751,13503584176538181550126),(755,153825244208539187341524065171864236900356),(756,139654017630382),(757,131407076245678),(758,139654017433774),(761,97927160843895160598741041),(792,1153058409308528856),(801,279806489139381418887819214852),(805,7969754636150751002757),(806,139654822838458),(819,572019281593229374),(820,77682892848727232232439986),(821,141304090280127),(829,1148554810553540824),(834,1751936540138848260),(835,508960090381066265),(836,1769950938648330244),(837,1787965337157812228),(838,508960090381033489),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(842,99516138307731),(843,1130534363857469606),(845,3350797),(847,14314799515183727394820),(848,3252501),(850,3186967),(852,3252503),(853,1765480327390117934),(854,32989308690452),(855,3318043),(856,3350811),(860,3318049),(862,3219749),(863,3252517),(866,3252519),(867,89160714310927763967721478),(869,3350823),(870,1769972931565568044),(871,14352044320389790793794),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,1842030525603495980),(879,3285297),(881,3350833),(882,32038784983802034472189980),(883,55313890842610679671480414),(884,3910993502292410744876),(888,3350847),(889,7248248891),(891,3252549),(892,2990405),(895,3252551),(896,14794766178158820032578),(897,14942340130748496445506),(898,14610298737421724516418),(899,1801489334743490578),(900,218259904036963),(901,224307217989731),(902,262474119626695511910847709250),(903,846773498512949401),(908,80273342496875),(909,92368775725188),(910,1026900988382969956),(911,1143994578694602878),(912,80273342496880),(913,463901001544548359),(917,963850593599782998),(919,819735405523927094),(920,1035908187637710950),(921,684627416702812184),(924,70126220505415531538866201),(925,657604719426961424),(929,69521425955105635693084806),(930,80273342496796),(936,7181353014),(941,81917307691044),(946,548888),(947,1008886589873487968),(953,1153025970829262897),(957,122603130593312),(963,1121499673590669445),(969,631424986090479969307869380688),(973,136903963369620),(975,136904097587350),(977,120960708944025),(978,810728206269186100),(979,1040435979809554582),(981,4685981958661636661328),(982,544992186539229222),(984,544996034964398118),(986,10939588632),(988,990910679371653253),(990,1040449722765156487),(992,4169450606598088532013),(993,15053034108739421585474),(995,572019281996062807),(997,544994935452770340),(1002,1117012568181407864),(1008,144297005587169337887797071298041693143044),(1014,8560329705973257527465),(1020,8560329705973257527431),(1024,572017632124526614),(1025,32989040254996),(1031,7181320242),(1036,125358822563987),(1038,9408663734191759048854),(1040,92369245610118),(1042,32040297616812779986280454),(1043,508966138500735047),(1044,1035926876180766772),(1045,14647138180723541983236),(1047,1035926878865449012),(1049,1116972980930379896),(1051,9408852905719489626265),(1056,123315119627687931564097602),(1063,69825297096763),(1069,508963935651946513),(1074,414365254605529110),(1079,3959857188),(1081,990910675210543237),(1083,554003234286264358),(1087,56631157776466),(1088,391843405627465735),(1089,104465887043734),(1090,8523595838),(1091,110621398472192531379150926),(1092,9408812373322977894598),(1093,53332622811168),(1094,77682892794679635771465878),(1095,391843406298685460),(1096,572024230469492798),(1097,1153061708313116883),(1098,17593863946257),(1099,67624126308374),(1100,1013432525396541492),(1101,51682885394454),(1102,17114521753),(1103,84122774044758),(1104,270246217769000985),(1105,103915861745684),(1106,1013428673683046536),(1107,495453140528439366),(1108,1013430876531761305),(1109,136350247354464),(1110,262472306053458114634320543810),(1111,38387158331941710465277956),(1112,9408852909568586088608),(1113,140202833838296),(1114,7969804170247281492020),(1115,4464621033075656753200),(1116,140754603163870),(1117,12818825270),(1118,140200014823574),(1119,140200014921878),(1120,53331682918429),(1121,8523726942),(1122,1013428677844287638),(1123,1098994319703179412),(1124,66498889887485050399801476),(1125,8523726910),(1126,4685981958661636603942),(1127,140749635977232),(1128,391851654179504153),(1129,84122639171612),(1130,102266461036706),(1131,30240126828564),(1132,17114800281),(1133,262470492037476332793191841836),(1134,968374537145360519),(1135,134153036538003),(1136,47833453846550),(1137,855784545856987271),(1138,8032106581893267862889342724923406),(1139,140202833264782),(1140,125358352932996),(1141,1148541614803255456),(1142,9408961000904961892502),(1143,1098981675453816980),(1144,105015844151461),(1145,8781695141206178586793),(1146,855784546259771542),(1147,12282380438),(1148,810736453881167924),(1149,963858841211764822),(1150,1044937379474096264),(1151,69825498669118),(1152,116010759012502),(1153,544997684097187857),(1154,67076719288349),(1155,62129185718332),(1156,8523579452),(1157,549501283724959773),(1158,2271904730338006202848682145497134),(1159,604186074244249545959254327376),(1160,69826370822199),(1161,508963939275997220),(1162,91812912316438),(1163,34088551882790),(1164,9003056068993060798660),(1165,73752223511790236077924384),(1166,1044961022799609989),(1167,1148548761762848918),(1168,11990861078954968186946),(1169,32989040255012),(1170,12684574828),(1171,238708374114467845),(1172,9224471039422762541239),(1173,4501446951832817950759),(1174,8523710556),(1175,140204444549301),(1176,62128917299232),(1177,117661570228358),(1178,1148554809681158351),(1179,1153025970023956541),(1180,125356540272694),(1181,62128917282848),(1182,67077793030189),(1183,17181909224),(1184,1148555905367113890),(1185,4685909891719534927897),(1186,57180980633668),(1187,140754200338601),(1188,67076383940677),(1189,9002835366219214913669),(1190,1031427681043259561),(1191,6174695484),(1192,1040433780048076967),(1193,810701262730567705),(1194,67077793423452),(1195,9003042535651304448173),(1196,604184865318429912084599324680),(1197,508963939007643716),(1198,4169450606599498072132),(1199,103915996954786),(1200,73753035317191154129543332),(1201,1144039658134380649),(1202,1098977826827509908),(1203,92368640614409),(1204,69825297104947),(1205,122406174350330066272141318),(1206,391858252256043033),(1207,104465417109565),(1208,436900847075696665),(1209,9445881518349880844457),(1210,69826572492892),(1211,104466222489745),(1212,105014568083478),(1213,30240126844950),(1214,1098997070427824149),(1215,391843407506751513),(1216,16712007895),(1217,999887088206897294),(1218,8781695141208057888974),(1219,6174507059),(1220,50581561843732),(1221,572010485164728400),(1222,125355600781421),(1223,8486515705882772881542),(1224,29140413816857),(1225,30240126771225),(1226,1143983578276077593),(1227,92367500353589),(1228,75323526479942),(1229,1031445275443626117),(1230,16712007896),(1231,9371770247693338419295),(1232,1126034062429315219),(1233,572010485164728352),(1234,122060287959190),(1235,311992929939422362203222278210),(1236,67626274054214),(1237,136904567357609),(1238,136904768684213),(1239,62128916791325),(1240,1144002826306830352),(1241,53332622417937),(1242,62128917299229),(1243,16712007905),(1244,486445941139071012),(1245,1099005867796832419),(1246,68010194893611054185111712),(1247,1008859096646098965),(1248,1098997070764212372),(1249,3984965149811403948052),(1250,495453140528291910),(1251,4058752127208035762198),(1252,9445588749185166082193),(1253,9445881487009235861649),(1254,136905574064343),(1255,508963937195270152),(1256,77681158607051135227404424),(1257,572024230469492830),(1258,17181909217),(1259,2040033),(1260,1044962122512515238),(1261,1121523316177813670),(1262,17114808545),(1263,9445809430515112214672),(1264,136904298913973),(1265,8302007728900404797638),(1266,1148544910854865065),(1267,495453140528439334),(1268,9003038032051945513128),(1269,968374537145335961),(1270,6678387953955746127964),(1271,139654017376430),(1272,314470321470415540720478142508),(1273,468430992404308006),(1274,8117513251720191443078),(1275,123709958054086),(1276,391851654649405465),(1277,572019281996062758),(1278,508963939276259364),(1279,73752444805181622010978437),(1280,9445746394417134698656),(1281,67077793423420),(1282,69823804758733514997424190),(1283,57181383041069),(1284,972865490711134341),(1285,118760410349661),(1286,136904701681880),(1287,140749636386961),(1288,999917328870719641),(1289,1071961176664227985),(1290,1044962122310148135),(1291,127005875388591),(1292,468418346409451527),(1293,56631157776406),(1294,9445579743085422968977),(1295,140200014921894),(1296,123709958054038),(1297,73752592230474738093940772),(1298,604171565363247490315808981016),(1299,117655261208647),(1300,56630687973398),(1301,1044962122310688903),(1302,972892981387763865),(1303,124807187701924),(1304,508963937061052424),(1305,124806717800596),(1306,657599221734023221),(1307,9445881521095975510191),(1308,495453140528324646),(1309,1031423832416747653),(1310,131403921899695),(1311,15034196175),(1312,423386197419933721),(1313,60480052568151),(1314,4685981960860727042096),(1315,1148555358832672879),(1316,100617260679231),(1317,999899734335553686),(1318,544997684566949905),(1319,57181383303245),(1320,734167012603887670),(1321,140200014946454),(1322,391843405895991315),(1323,136905574064344),(1324,136904298922165),(1325,14942159953224739758086),(1326,1153045211477541026),(1327,83572548050968),(1328,9408970012502665863330),(1329,12685050031),(1330,9002984000948427366533),(1331,119988322805674200805818374),(1332,9445881505698315427862),(1333,140200014946457),(1334,9261364533069014925476),(1335,1026919679208005684),(1336,824251101054427268),(1337,972865490711109768),(1338,140202833797282),(1339,549501284328996941),(1340,1098981675319574661),(1341,486445941139406884),(1342,508963939007627272),(1343,17181909207),(1344,102266460979345),(1345,14647012062339038109700),(1346,103365905481791),(1347,123314603042287727034376258),(1348,75264635322576059558822052),(1349,144131132672245765),(1350,62129588469808),(1351,25994340335139282386731012),(1352,47832917008403),(1353,34088551653395),(1354,14429905074),(1355,14429905077),(1356,572010485097168925),(1357,463918594536169494),(1358,468430992672219143),(1359,69822218338743175975985174),(1360,1153061706366836926),(1361,454892702778163205),(1362,47833453633555),(1363,69825968529475),(1364,56630687506451),(1365,69822679752751),(1366,1144034165945630846),(1367,4949474988140540958164944306372688),(1368,62129588469840),(1369,130618134431408136),(1370,4685981960860727042128),(1371,125351909720131),(1372,876604),(1373,69826572492860),(1374,9150593970242843967648),(1375,2150165698411241641351949769031684),(1376,4649056922774018572332),(1377,876636),(1378,53881573171255),(1379,6174507067),(1380,6174498845),(1381,1117010915222388856),(1382,69827176046639),(1383,11252991316006586122306),(1384,30239858483222),(1385,6174416941),(1386,495453140528414807),(1387,468430992873758767),(1388,4169459613796068098093),(1389,3837386691975785865248),(1390,3837377684772437008389),(1391,486445941273698372),(1392,980486898419940586668159139869),(1393,468429892825489444),(1394,1751951388109856789),(1395,8523702366),(1396,3837377684776531107872),(1397,391843405828882440),(1398,1098999269787467924),(1399,572024229395554336),(1400,67076987691053),(1401,486445941139210300),(1402,468427692862652424),(1403,20856405592772658254225414),(1404,4169432579004298559535),(1405,468427692124020744),(1406,1026940575633997924),(1407,38085000704551694606196761),(1408,14966317118),(1409,972895727079120967),(1410,69826370846779),(1411,9003020034148056842388),(1412,2271899778577775274351287710793772),(1413,277332120402588641210264829996),(1414,981902380337037398),(1415,1148548762098712766),(1416,122060220711062),(1417,108308875436111),(1418,468429891281559557),(1419,9003038047446651535492),(1420,70126220757662197494333593),(1421,9371914347487110922366),(1422,53332622442525),(1423,73752887693693471329730708),(1424,122408425186410819356295234),(1425,119688342092277903713206338),(1426,311992929976338370547801489474),(1427,140202162446514),(1428,508963939276161072),(1429,9408965499558397796542),(1430,1148548761964495038),(1431,134153036390452),(1432,1130537659036631188),(1433,549710364953614057675222622216),(1434,2576145827059780384436795417837623),(1435,99515802632220),(1436,121502545084448),(1437,1008890439305035872),(1438,896315842521899142),(1439,7248511067),(1440,824256599484965011),(1441,122602056712224),(1442,9002984000951648952467),(1443,9445881521098660233422),(1444,69826572509246),(1445,69823657410009289765077124),(1446,468427692124086289),(1447,47830903496711),(1448,57181383442509),(1449,391843405828792327),(1450,59380137951261),(1451,144296838723706290810476723457673614475268),(1452,77380660763244850986803225),(1453,38217860739756093822885803305158148162),(1454,851280947035054242),(1455,1148538315999994054),(1456,508963939276308557),(1457,131407076188294),(1458,4949465081598428824118705165451415),(1459,62128917299292),(1460,53332622417945),(1461,53332622385169),(1462,453136229485945146385466318918),(1463,69826572509278),(1464,1121515068565520532),(1465,508967238012543024),(1466,92369245626500),(1467,508963939276062780),(1468,119859452272786),(1469,126457663250569),(1470,69521536635570077949935753),(1471,123709488251033),(1472,140204444647640),(1473,8191327264458147291289),(1474,7969961813278951940243),(1475,14647106643980540108804),(1476,1035946675980648582),(1477,7969750132551123632273),(1478,118757524643975),(1479,62129319985231),(1480,680104023852638295),(1481,972865490711117959),(1482,4686017992406793510960),(1483,972895727750684820),(1484,73752887527039391577047172),(1485,15301812329),(1486,6752080354657738432599),(1487,11275280489),(1488,9003056070092773425261),(1489,100616589467780),(1490,972895730301067399),(1491,91816133959767),(1492,99517077823622),(1493,9187519006128649724039),(1494,574473093641755076055350427813),(1495,797199263431696481),(1496,7010587004609248796804),(1497,1121527164602982497),(1498,1153058410180960485),(1499,1153061709118423223),(1500,2150168177918503742550628370685956),(1501,468430991934488584),(1502,855787295776981137),(1503,508967238012543056),(1504,1148555360644874430),(1505,508963937061117969),(1506,508963937195335697),(1507,62129320009764),(1508,53332421566496),(1509,62128917159968),(1510,47832447107091),(1511,999919528296767638),(1512,125352446664771),(1513,9224471042172816867506),(1514,8523374642),(1515,1098999269854691461),(1516,1121517267991543941),(1517,3579060193707361017881),(1518,9002898420463094104198),(1519,13503584176538181550119),(1520,8523427186985137373320),(1521,123705326993544),(1522,15906472125),(1523,999919528296767623),(1524,66528037576771),(1525,140200013783063),(1526,8302034753247350751377),(1527,1031427680908943508),(1528,5839020054),(1529,9445881514501254799550),(1530,1121530463137759401),(1531,7969736621752241520773),(1532,118759403888787),(1533,118757524684948),(1534,824253301151514774),(1535,1153061708313141438),(1536,1031424932129874068),(1537,30240126771220),(1538,2150175605558518084890695901233196),(1539,17593863929873),(1540,1153024870042583193),(1541,972895731106570390),(1542,1013428673683046548),(1543,999917878961823879),(1544,761192459732680849),(1545,3579060193705750372372),(1546,9408879927867479834831),(1547,1076417492459208774),(1548,136904768757976),(1549,70428378335504921005162616),(1550,1013428677173084308),(1551,999917878962176135),(1552,77078245444448234050519202),(1553,136904097587335),(1554,572019281996062768),(1555,972895731106242695),(1556,71637304344289428509073540),(1557,6308945987),(1558,81917643235378),(1559,999917878961578119),(1560,8191322758109539254407),(1561,81001608947363808570089476),(1562,508967238012370989),(1563,1130525566757953671),(1564,815247201072857236),(1565,9445881507354093682848),(1566,69826371084375),(1567,9003051565391419875492),(1568,17181909145),(1569,468422194498838549),(1570,8302025743848535490655),(1571,134155989721251),(1572,1040432131183288470),(1573,436899746758762513),(1574,10805313560),(1575,103364830945329),(1576,66527634972742),(1577,73753035317191154934775957),(1578,423386197419933718),(1579,6509797393),(1580,9664471121),(1581,2576128490155799620174094440783916),(1582,88859885128367218314625030),(1583,1040457421293019305),(1584,549501283926122566),(1585,4169428084752600719385),(1586,981897982155882520),(1587,15436030057),(1588,423386197889835033),(1589,61576208130069),(1590,20272877106370138091793196425368715270),(1591,73752924623204367514050724),(1592,50581092057133),(1593,391858251249369095),(1594,79171347521552),(1595,490949539357368390),(1596,981897982156111924),(1597,5192928265382676990855906528378902),(1598,1148554810553540761),(1599,572017629976780822),(1600,1121511769090990233),(1601,2576128491667288936085707345477676),(1602,124809335308436),(1603,100617461989529),(1604,119305065381912),(1605,508963939276308516),(1606,1148554810553540823),(1607,17114800343),(1608,1004372544080191591),(1609,572019281996030039),(1610,572024230268117079),(1611,69826371133527),(1612,140202833797270),(1613,136903760986136),(1614,136903761199128),(1615,30830043577577798159613956),(1616,2150098842696874529921138170052612),(1617,1819483939358957574),(1618,8781695141205171814550),(1619,1071983720276615337),(1620,508967238012510256),(1621,1008926177124515936),(1622,262470492037476332790507159556),(1623,572013781216305199),(1624,1044931881915957381),(1625,968389931113570457),(1626,1121522765952377038),(1627,262472305979671133941301526556),(1628,549710667369995814319500083332),(1629,8707908163811694452869),(1630,1144013267573112852),(1631,4686022496006420889679),(1632,51682885648463),(1633,69824827506767),(1634,8560329705974398238855),(1635,8560329705974398263431),(1636,119687567288493311217205314),(1637,12282380441),(1638,12282405017),(1639,990907379897245829),(1640,104465886920839),(1641,9002857884217687482516),(1642,391847256133115929),(1643,972880885753053337),(1644,17114095670),(1645,17614218290707897049534109230584750124),(1646,14647106646730057334788),(1647,1035947774888738918),(1648,69825498636350),(1649,1148544910854889641),(1650,10804756496),(1651,141304357847136),(1652,391858251249393671),(1653,9003074084491282948260),(1654,34156176199688194714189870),(1655,4685981960860727042145),(1656,4685972946511357853718),(1657,123705326895237),(1658,51683154124870),(1659,468429893160902701),(1660,968378385771577497),(1661,14429905062),(1662,134702926586022),(1663,999917878962077849),(1664,1652879341253935148),(1665,90713736257586),(1666,279808000370424893023302664236),(1667,1148522921024987298),(1668,8523710524),(1669,38387564205356126589992982),(1670,508967238281003105),(1671,572019281593294880),(1672,121503618965536),(1673,2109625644049759123721647493791748),(1674,2150158270771006118244577354039340),(1675,572019281593335895),(1676,105011884204135),(1677,73752740119740881653301444),(1678,7969714099905612619911),(1679,9003074083391570214949),(1680,53332622925904),(1681,247715573369307155),(1682,17614096554156082120614521895129235460),(1683,126457864577158),(1684,572024229798355023),(1685,1013430876867526816),(1686,21103644603738431038246131261432184836),(1687,69825901322327),(1688,25994340362177373765050388),(1689,468427692728123400),(1690,7248535643),(1691,15089828501747556081668),(1692,7248240693),(1693,2150158270771006118243477641109550),(1694,468422195371114503),(1695,468429893093924934),(1696,8032114009533614246626035360825368),(1697,1153061707239055510),(1698,119860593524904),(1699,88859885128367218314625047),(1700,67623992074276),(1701,50581561843748),(1702,47834259185671),(1703,468430992873914404),(1704,5192928275054083547768540738609174),(1705,45944494316609227370790936),(1706,1040457421158785193),(1707,140200014921751),(1708,119860593524764),(1709,232759024547737345529512894468),(1710,53882177339442),(1711,9002826355171669590164),(1712,1324114369768120326),(1713,311994441502579288907440308268),(1714,1040435979809603753),(1715,100066363441206),(1716,104465886945415),(1717,123314344747336098625716290),(1718,9371986446864738533545),(1719,490925348289396781),(1720,4685981960860726591535),(1721,10884056434532395089986),(1722,8302025743848468381841),(1723,1013428675696337044),(1724,1116993323036344440),(1725,75264155684703894810968198),(1726,76775349875234925918404774),(1727,32947139568993738032529436),(1728,274855635860932423614562992156),(1729,1148555356684542047),(1730,8818579617206003564698),(1731,9187577554022310420630),(1732,1153058410180960425),(1733,1116971880478351369),(1734,1116976830361927800),(1735,7969660028117345337381),(1736,9150598490336890331256),(1737,490949539155984452),(1738,140204511453359),(1739,76773025234158532221239422),(1740,118757524570247),(1741,4686022496006420889647),(1742,4685981958661636636759),(1743,124807321936022),(1744,810732055700734004),(1745,140204511797470),(1746,2292169807571370293487072987627524),(1747,9371981942711529709673),(1748,468418346409467921),(1749,118757524643952),(1750,13745371906055),(1751,574473998380395573308752715798),(1752,9408915964910768808070),(1753,77078245408419437501218966),(1754,1819509227992162308),(1755,1153058409308422313),(1756,1143998428126150782),(1757,1148554806929260704),(1758,797199263834374224),(1759,96767761178685),(1760,4649056922774018629671),(1761,311992928758700120052307689494),(1762,20937491084450417059085756914458632214),(1763,51682885623830),(1764,1035926878462746676),(1765,468427692258304017),(1766,1076464776828543126),(1767,136354743648361),(1768,1026943868463816800),(1769,77077581330114941900103842),(1770,9371990951566763212966),(1771,972878135564640392),(1772,616563357282479176532825481270),(1773,1144014920800567422),(1774,1035927977974374454),(1775,1026904286045216792),(1776,125355265302633),(1777,9371986446865275478185),(1778,100063679160374),(1779,98964167532596),(1780,391830761445163027),(1781,6752319061932744146996),(1782,4058752127208975163439),(1783,990910678431998085),(1784,92365486563353),(1785,71939609694265668510605484),(1786,8301967182756507205777),(1787,508963937866588197),(1788,70126220505421030774726681),(1789,1044962122512277637),(1790,574474000446768720772995268740),(1791,1143983578141630485),(1792,423386197420032007),(1793,109408386842632),(1794,8523413690482456838310),(1795,544997684701659216),(1796,981897982156251268),(1797,125908712800453),(1798,574474000446768720773330813060),(1799,896320791733649543),(1800,1116958681842524181),(1801,1747451636101980164),(1802,9445877016950216646782),(1803,51683154124822),(1804,69825095983126),(1805,18135916674773720695455750),(1806,1008890439170834528),(1807,1040432130780577942),(1808,1335350),(1809,69825297080375),(1810,633902377436618397519471755286),(1811,116011228913830),(1812,123314344702294604793872450),(1813,1126034062429610162),(1814,9408938476311299063971),(1815,604181237839859694206606000260),(1816,824256595256713303),(1817,756683904383131668),(1818,1144011623473594384),(1819,1130537661654302916),(1820,15944596504593),(1821,2068969204282230954725107117899780),(1822,8818012098225100079126),(1823,9371513475986406916121),(1824,633902372972501819284898897945),(1825,810731505945059460),(1826,65894242622850078675615876),(1827,391843406298685448),(1828,122601385541654),(1829,122106193731488467680346156),(1830,2251609936497372893390938084573223),(1831,1035911484024823841),(1832,53331481591837),(1833,12282282137),(1834,1004372543476129879),(1835,1040435979809603719),(1836,9003002015350158434457),(1837,104465885978647),(1838,8523242539399945306257),(1839,5903647236803349586055),(1840,4169432591651232735311),(1841,9408573626460318474327),(1842,1301576577401798660),(1843,418473909751162196524767674384),(1844,123314344747334449559617602),(1845,6641516999201841528884),(1846,11953958589105986699334),(1847,17614380562366242903174474958121779266),(1848,15089733919008555704326),(1849,4058752127208572772435),(1850,9371603594714238976126),(1851,896276805966422054),(1852,486445941138726917),(1853,139646433435753),(1854,125352446599196),(1855,8121032732),(1856,1144040757646008425),(1857,1035911485299957784),(1858,42540468449073062679424203170161000473),(1859,122602459422742),(1860,6678405983749633261592),(1861,38387859393796452441759781),(1862,463922444504342535),(1863,4058752127208035393543),(1864,33249297426088228964261943),(1865,6752003784118224216134),(1866,38387232159450402956697625),(1867,1033125767164584837124),(1868,9003074083391570092165),(1869,131407076188334),(1870,1103503968993730758),(1871,1153025970023956587),(1872,7181500513),(1873,125906229543045),(1874,137455329755299),(1875,9445881521098324664503),(1876,557135586600159664677950226448),(1877,1035947775090065607),(1878,9408884439714182652111),(1879,279807394542320903619929587718),(1880,17593863946245),(1881,8301971678658546483336),(1882,9003024536647769891012),(1883,604183958476455248320439894221),(1884,118761014583444),(1885,67103352950414751847989380),(1886,657599221734318173),(1887,1044962119425319062),(1888,4538408008819061309486),(1889,279807395686100108130711355421),(1890,18777536198221792417160497933645725740),(1891,17614380564842425028692158333682303020),(1892,127558852591779),(1893,9408843898519966613556),(1894,73752998423668368134422660),(1895,10939539549),(1896,89617781760094),(1897,8597223195766454009988),(1898,51133398310982),(1899,3910970979345934680080),(1900,12148039833),(1901,73752887684682972667216004),(1902,2150170653798176453410861072367660),(1903,495453140528062471),(1904,752698978908615518205776330785),(1905,616559429306893882326422536324),(1906,977370736921190497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722759,get4 s2722759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c742da8ecf1259 0x3b3e009800d002e 0xddc1ce8367134d 0x398c395843f08f2) (w 0xfe47728ecf0f9a 0x16342da8d350bea 0x4c00680170e3a 0x133c21087bf0f52)) (q (w 0x2cdc15a4e639da2 0x12fc46d8d390f42 0x195c32a82f30986 0x1ea40d18013034e) (w 0x16ec4d34ecf8f7e 0x3b3a772c7bf0f52 0x108477286570f82 0x18ec623857d1da2))) (q (q (w 0x34395843f1d4a 0x398c3138013002e 0xfe47058aae8f83 0x189c0d481a307d6) (w 0x2a4c65082c4955f 0xe940368069025a 0x155c44e83650e66 0x19642d985bd1582)) (q (w 0x1f0425c8d350a2a 0x1efc3d481a90346 0x3884557863b0cba 0x1cac21f8ea50c8e) (w 0x15f40098017001a 0x3b447318627188e 0xa2c18147c18842 0x4b416382c90506)))) (q (q (q (w 0xe94036806902f6 0x155c44e83650e66 0x34d428a86590b66 0x4c00680170972) (w 0x19743d481a90346 0x189c21f8ea50c76 0x17ec12485f48607 0x1f041a083031dca)) (q (w 0x3b447108421155e 0x191c32e8c470afa 0x34395843f1d4a 0x398c3138013002e) (w 0x1f0670585568607 0x195439d85b30132 0x5dc284817f02ea 0x68c009800d002e))) (q (q (w 0x2abe31384cf0352 0x2abc28a897d111d 0x189c752863b0c8e 0x17842d987c0955f) (w 0x17243dd87c18bea 0x10d422086791452 0x49407c8aaf0c2a 0x3400b8733092e)) (q (w 0x141c0d481a30026 0x15f426782b90842 0x11847318627188e 0xc0c3168ed1064a) (w 0xed471641259c42 0x17243e043038776 0x1f0631381a90346 0x49c3da8ed30f75))))) (q (q (q (q (w 0x4c0068017024a 0x306c7318627188e 0x311c009800d002e 0x1932092ce630c4e) (w 0x86c65a8ea50776 0x33b47034aaf887e 0x20cc465830d061e 0x5c39885cb155e)) (q (w 0x1f343d48013001a 0x171c487857a955f 0x19341dd83b50bda 0x1cac21f8aaf1d4a) (w 0x1f3426984d709b2 0x189c623857d024a 0x3400b820f1cc6 0x6a40d281a30026))) (q (q (w 0x3884210821b042a 0x1e92092ced1099e 0x12e459f420f9006 0x6c44dc8aa2921f) (w 0x4944ea87b29373 0x2abe09287b30d02 0x11e4693818f1401 0x29162bf8a449403)) (q (w 0x2cfe2be8c471bc1 0xbcc5018ecd0f6d 0x18ec0098017001a 0x306e21f862b1d4a) (w 0x263e1dd84e5131d 0x193433f84ed1401 0x1ecc241821b131e 0x3a94009843f024a)))) (q (q (q (w 0x86e315843f1836 0x263e398837d16d9 0x22cc3e68b3514a1 0x196425b87bf0f52) (w 0xacc22981250f66 0x280c3db8557034e 0x195c2d981a90346 0x18ac10d87af05e6)) (q (w 0x280600b8013001a 0x1940bc8e670f39 0x287c3978aeb111e 0x32c500863d0f9a) (w 0x18ac76c87330566 0x1d140d281a3034e 0x1ebc0098017001a 0xa6c3158b2f0436))) (q (q (w 0x86e4c9877c8347 0x16143dd8d7d1d91 0x8540d481a50afa 0x5c0068aaf1066) (w 0x35b438d4a018026 0x5c006872f042a 0x2cd4397898f0026 0x280c32c86570f6e)) (q (w 0x18f43df87a9034a 0x5c0068a010f9a 0xc7416842158026 0x85417f877c8f53) (w 0x5c00981a30f4a 0x390466c4215801a 0x20cc3da858506fa 0x3400b8013155e)))))) (q (q (q (q (q (w 0x4943d982150cfe 0x189c18187c08efb 0xc0e2fa85b50f6e 0xf0e26584c90785) (w 0x1ed633f818f1875 0x1ede6f08627167d 0x1144224863b1d49 0xf0c27885310cb2)) (q (w 0xbfc33f87b5096e 0xffc70243c3831e 0xc0a224c1a9034a 0x1124499857b0b92) (w 0x1df43dd83c30826 0x6a40d287450f6e 0x68c3d281250f66 0x34557883308c2))) (q (q (w 0x6a610a8013002e 0x1cac10ac43f16fd 0x1d7400b800d0026 0x86c0d481250f66) (w 0x5c00681a30f4a 0xc7416c41258026 0x69c092872f0242 0x340d4872b034a)) (q (w 0x1cc2006c013002e 0x17242e581cd0af6 0x4843978c7f0592 0xd7c1b1848101de) (w 0x27da009c00d06c2 0x496006835f09da 0xd841af877b0901 0x16ec32a41a3801a)))) (q (q (q (w 0x69e2cb8dfc834b 0x11f20d4c461113d 0x6a4006836106be 0x13643e141a9890e) (w 0x1b6c1378b6b0d1a 0x17d411386cd0dae 0x172c10dc4211952 0x32ac27789f68607)) (q (w 0xd4c38c83030787 0xecc1df83b906be 0xc340d48733001a 0xd7c1e14303861e) (w 0x341d983bf0772 0x120c313845a8787 0x15cc13085ec8893 0x76c38d475d8aee))) (q (q (w 0x3bc09481a28ef7 0x1e920d1c283058e 0x3406581a31872 0x5dc603873a8347) (w 0x83a3bec34712ee 0x68c3be82f312be 0x79c0f781f10786 0x6a4399830b0e5e)) (q (w 0xd7c1dc865d0eba 0x1dec0e68363001a 0x79e2428b708347 0x68c0f7c1df0e35) (w 0x1c6c09088f48347 0x68c2bd85ed0616 0xee432e836306be 0x86c1e141f1801a))))) (q (q (q (q (w 0x90c2e483530e32 0xc340d1857b0bda 0x1d742be81a90e66 0x341af83b90cba) (w 0x68e0f8872f06c6 0x1eaa0d4c3030e5d 0x6a20f8c4210b0e 0x4840d187310b0a)) (q (w 0x341b0835f0902 0x73467d81a8841f 0x161410784cf119a 0x2dba0d4c1a30e62) (w 0x68c398820f899e 0x86e2cc89188347 0x1f540d184851d75 0xecc1df83b90352))) (q (q (w 0x120c22a41a3801a 0xc0e31584548353 0x68c44284cf0025 0x68e0bd8d588027) (w 0xf0e0098c8f0e3d 0x1dee00985010e3d 0xd841ae86271235 0x3bc09980cb001a)) (q (w 0xd841af877b0902 0x3400d477d801a 0x319200dc77d02f6 0xee4230801b113e) (w 0x1dec24083b3077e 0x6e006836106be 0xecc00d8a751955 0x1c7c00683bf0772)))) (q (q (q (w 0x49438f401b8026 0x3af44aa41258026 0x172419286790c76 0x20cc2c584210bea) (w 0x16d40928cab0786 0xee4009871f0ef6 0x1c7400683b3077e 0x29841a540138036)) (q (w 0x282a00dc677069e 0x135446d41258196 0x144c12484bf0972 0xf0e2fa85fb0a2a) (w 0x24f417e81af1a91 0x1df619289768ef7 0x12dc2618b3708b9 0xa3430f47b78c56))) (q (q (w 0x2bf46aa871a8f77 0xefc2c3858d0e62 0x341d983b906ba 0x1ccc140897e8f7f) (w 0x1cbc0e6838f0cd2 0x165c2b9875d0c66 0xd7c1b181a71af6 0x4c586862506c2)) (q (w 0x341df83b30772 0x3e41c285e68cd3 0x14dc2a2836b06ce 0x24bc2cc871d0b6a) (w 0x1ccc334873106a6 0xee40098b0d1902 0x1efc38c83bf0766 0x1f06006835d06c2))))))) (q (q (q (q (q (q (w 0xdf43e08d0b0e3d 0x1ccc07c86690e62 0xd741b087bf1902 0xecc1dc8013161a) (w 0x24ea3dfc00d077e 0x320439987b70346 0xecc1dc835d06c2 0x27ea0d1c00d077e)) (q (w 0x1664168871d039a 0x19ec31b866b0e3e 0x68c655848f13aa 0x1efc397828d0c3e) (w 0xd841b186690e62 0x341df83b30772 0x18d20d1c71b0c4a 0x25fc3994495892a))) (q (q (w 0x7341418669871e 0x69c6bd85970e5e 0xefc1dc8013161a 0x341d981a30f4a) (w 0x2e9c45e466b86c6 0x3bc39880f90e5e 0x124c63e8d1a8f7f 0x1cc451487bf18ca)) (q (w 0x4c58683610cd6 0x86c38e83bf0772 0x341ae83b30c46 0x19ac39847bf86c6) (w 0x1c743df871f0f8e 0x2c341ae83630436 0xefc1d983b90026 0x2c32335c623001a)))) (q (q (q (w 0xecc1dc80130f8e 0x3b8a3dfc00d077e 0x1f06311848f18fa 0xd7422a84b70ca9) (w 0x342ff862306c2 0x1a43f048cd8b6a 0x10e426a8cc90d16 0x15141b58367086e)) (q (w 0xc946dd45458c06 0x5dc0bf873b04fa 0x16342a28a1a8e77 0x144a2a2c4210b6a) (w 0x1ccc39d854508ca 0xd4c38c88cd0926 0x32ac2108013161a 0x1c743df871f0f82))) (q (q (w 0x19ac1b186230436 0xee41ae83610346 0x68e00683bf0766 0x165c39781cd0cd1) (w 0x68c39881a71af6 0xee40098b0d06c6 0x181c00683bf0766 0x346a0d1c71b0cd6)) (q (w 0x4c1b0835d092e 0x68c00683bf0766 0xbfc06a8988834f 0x38bc25b87450437) (w 0x341b0835d0536 0xb5c39745458e66 0x3a5407781cd0616 0x39cc51485691692))))) (q (q (q (q (w 0x16441be85cb13a6 0x2c340d188330c7a 0xefc1d983b90026 0x366c46d4669801a) (w 0x131425e82f90602 0x12dc22e8b370cd7 0x1c744aa85b51406 0xff433487311aaa)) (q (w 0xd741a987190c7a 0x4c586859106c2 0x341df83b30772 0x1cba334c1a31066) (w 0x2cdc0b0888f19c6 0x280c25b845d0196 0x4c586836112aa 0x1c7c1df83b30772))) (q (q (w 0xd746aa871d0cd2 0x35cc0ea4161801a 0x25b4163824b06f2 0x1cbc07c88971a9a) (w 0x17fc31f87bb16a2 0x584300863b0bfa 0xd8c3988d550e3a 0xd841ae83530e32)) (q (w 0xee40098b0d0b22 0x20cc00683bf0766 0x2bfa0b0c71b0346 0x355c1ac473b8a0e) (w 0xee40098b0d0b22 0x20cc00683bf0766 0xa34397871f0346 0x19a40b0873b0e5e)))) (q (q (q (w 0x164438d85450f4a 0xecc1dc8013161a 0x68c419800d077e 0x5860d385070e66) (w 0x107420b8e2919d1 0x15ec2e485f503aa 0xd4c38c83630e62 0x16d431587a506be)) (q (w 0x20cc2c886270e3a 0xee40098b0d0346 0x73400683bf0766 0x2aa458a8b56834f) (w 0x1b5c36281a706fa 0x3354163824b0da2 0xd4c38c80f90506 0x16d469c87330ef6))) (q (q (w 0x18ac3d286270e3a 0x4c586859102c2 0x341df83b30772 0x3a320d3c1a31066) (w 0xd9c6898d051a6a 0x2b7c5218537162a 0xd662da8d3906fa 0x15ec2b981df0b3d)) (q (w 0x10dc69a846a8a8b 0x90c4f285ec8cd3 0x7bc2bb859f1dae 0x17242fa85f7084a) (w 0x1cbc1ac87310a8a 0x16d43bd8d39034e 0x18ac31387a50e3a 0xd8c39981610c22)))))) (q (q (q (q (q (w 0x16441af83530e32 0xecc1dc8013161a 0x68c419800d077e 0x69e25e8d5882c3) (w 0x12445168a350f49 0x1084268850c83df 0x19640f78cab06b3 0xd841ae863f034e)) (q (w 0xecc1dc8013161a 0x69e0b0800d077e 0x39b41be8ed30e61 0x332431389190dee) (w 0x19542868afd0b76 0xd4c38c836312aa 0x4c586859106ba 0x341df83b30772))) (q (q (w 0x7be21081a31066 0xee40f784c31ab1 0x7be00683bf0766 0x1d14397c2ff1405) (w 0x1e9422a86270e3a 0x7bc6558491145a 0xecc1dc816106c2 0x1cc6006835d077e)) (q (w 0x1cc425b8a350cb1 0x32ac2488a2d0f4a 0xee41b0835d03de 0x58400683bf0766) (w 0x189c681855683df 0x196c2d985b515fa 0xd741b1874505fe 0x341df83b30772)))) (q (q (q (w 0x13321b1c1ef0c02 0x28b4074845d0922 0xd741b187a50c56 0xefc1d9816106c2) (w 0x18ac72c4363801a 0x236c2848cc0899b 0x17ec0d782490786 0x108425f85470bea)) (q (w 0x12443138cab0e3a 0xd4c38c845708ba 0x19042ff85fd034e 0x13343d281ef0c9e) (w 0x16440b08363096e 0x4c58681a31066 0xd841df83b30772 0x1e94616800d06ba))) (q (q (w 0xd8c25b8651099a 0xd840b081ef0c02 0x22c2009c00d06ba 0x17fc2374161832a) (w 0x69e1468a3a8347 0x7be34a844305e1 0x230a1a9c6471c55 0x195a1b0c2190ba2)) (q (w 0xd8e36b8ced0602 0xa34529805d143d 0x32fc3358a02877f 0xf0e2da863d125a) (w 0x133608381110e55 0x194603b807d0e55 0x114335c0cf0d11 0x108c1e947198a6e))))) (q (q (q (q (w 0x1ac434d815302ce 0x21d428a83cb075e 0x196431f8ac9106a 0x36432d8d4b0456) (w 0xa6c17f8cbd01a2 0x1f9a0a9c4d50986 0x33a440a810d1822 0x20d443a8cc90d16)) (q (w 0x16ec43d43d38ef2 0x196c32c85ff07a6 0xbfc65e80d101b2 0x5f43ab84c30536) (w 0x2a74514415382a6 0x20d429f85591d02 0x54c23543d390d6 0xf4c43085bf06ae))) (q (q (w 0x17f4300887510d6 0x8ac32c863f0bfe 0x36406880d50cb6 0x352c14d8cbd0196) (w 0x21ea0a9c4c305fe 0x189c67543578b6a 0x1f9c0a9835710c2 0x352c32d81ab0b66)) (q (w 0x32020a9c4c305fe 0xd5e24986231db6 0x15f41e9cc8b10f5 0x21844358537071e) (w 0x124c3f381bd17ea 0x1a6e3ff86230356 0x2fd4435857f10f5 0xf4e29b83d28e3b)))) (q (q (q (w 0xc0425e84c511b5 0x6ac1e9473185f2 0x188c38e8bf510d6 0x21ea1e9c1bd10c2) (w 0x1de438ec17b135e 0x1d16210887a8e77 0x160c29b8b610bcd 0x1a4689458381f2)) (q (w 0x130c3cc45e780da 0x5ec3cc47bb9276 0x21543dd887a8f7f 0x21f41e9848f0f77) (w 0xf4c24788550f7e 0x21f434d87790ffe 0x106c25f851487a7 0x15362a6845a8d37))) (q (q (w 0x37ba1e9c3d30fcd 0x38473a47c1807a 0x225e0c28143014e 0x36e40a48d970289) (w 0x22c40738bf69163 0x246e24988cd8312 0x5dc2118b3908b1 0x22c43ab844301c2)) (q (w 0x1dc017807f0e3e 0xc82458c6230926 0x211a4bfc0e71b72 0x10d421f80ef1452) (w 0xe3c4bf854d028e 0x188c2498bf510d6 0x21f448d88551162 0x179c5dd454d8fce)))))))) (q (q (q (q (q (q (q (w 0x215442385370842 0x21ac430857d10f6 0x251c31989d514fe 0x22c631188351b12) (w 0x29fc42383850b05 0x165c43d886110d6 0x160e41a88750b32 0x18ca48dc4d508e1)) (q (w 0x22c410980d70b06 0x1eea109c7790c46 0x21543df82130d02 0x153410987790d02) (w 0x79a109c87d0fce 0x47c38f41e7887e 0x84c1e9454d8232 0xc54149821e8427))) (q (q (w 0x21844b1891287a7 0x3ad4556458390f6 0x10fc27584e51c16 0x6f43f347bb8c4e) (w 0x205446e87e69163 0x1ffc06581ab11ae 0xa8c14080390e3e 0x263e0d580cb0ffe)) (q (w 0x2ec3f381b90629 0x20541518281131e 0x6ac45887ff11ae 0x132c75543158196) (w 0x22c629685310992 0x116c01e8b1b1819 0x189c18a843f090e 0x145421189b0931f)))) (q (q (q (w 0x116425b814302ee 0x121c22d803d1636 0x215418a8627087e 0x2bec3ab4143931e) (w 0x116c1b287e700fe 0xc54313843f090e 0x50c032898f10aa 0x129c2038e0a8287)) (q (w 0x3a044c7cb4b08fa 0x116401e8b1b0286 0x84c3e6848708b6 0x50e18a8627087e) (w 0x11e24c7c43f131d 0x15324d8c573081a 0xc5421f845b007a 0x2c0c28649d58c4e))) (q (q (w 0x12dc1b28745073a 0x11644ea82131cf6 0x189c18a843f08b6 0x21543dd8a20862b) (w 0x1e6218ac9d5062a 0x120c42a871d8e3a 0x50e0a18779062a 0x299a064c6170191)) (q (w 0xe244f14315819e 0x10fc272847a8f77 0x278e21f88c493ab 0x1d5c3bc807f112d) (w 0x1e6458e89b302f6 0x11ec0e584cf045e 0x2c5c1ba862b07c2 0xf421f89e310aa))))) (q (q (q (q (w 0x21ac6d38d4e8397 0xf42a681ca845f 0xddc3a2839c8397 0x2ac0b480b08e8b) (w 0x5a60fb875c8157 0x2ac0fc81ed0aed 0x21ac3a2848102d2 0x2d3429a85370eae)) (q (w 0xd9421f81ab0a92 0x1534055c8550ef2 0xdd41d883e107aa 0x72c243848312c6) (w 0x1c7a0b4c03d10c2 0x114c3bc80e1076e 0x1f9c01e814302d2 0x8bc43041cb8426))) (q (q (w 0xf841ea80aa845f 0x258c1ba84ef09fe 0x72c093822f1696 0xd9443081ab0f9a) (w 0x1f9c0b48453007a 0xf42a682130286 0x2ae3158b44807b 0x21ec22b84b713f9)) (q (w 0x72e5e3887a82d3 0x115425b89fd10f5 0x270a1bac43f0356 0x1ffc2da81690196) (w 0x6ac43d83750c56 0x50c430803d12c6 0x77c67d41698426 0x31741ca851486eb)))) (q (q (q (w 0x1c6457686c3096e 0xa343ff82a30196 0xae441a82810c22 0xede29b804506d6) (w 0x1c1426784b90a1d 0xe541bd868b0902 0x1c7c2b380b306ee 0xedc16a88dd039a)) (q (w 0x10fc41a8875008a 0x1efc1b583670a6e 0xede4b188610356 0x1f341db81b717f9) (w 0xdd4435822f0242 0x215424387790356 0x1b2c3e143758906 0x2d0c59943b798ba))) (q (q (w 0x5a21cbc397072a 0x50c3f3803d06ea 0x127428843758426 0x12e428843e1893e) (w 0x4dc15f8566893b 0x1454304839b072a 0xf8424e87c30942 0x1a2c00386930e0a)) (q (w 0x3343cc42bf95b6 0xafc07881330943 0x1141178ae906d6 0x21d42ad85370f96) (w 0x1de423081ab106a 0x5a42418855090e 0x84c0a1896310c2 0x357a022c375102a)))))) (q (q (q (q (q (w 0x1ffc36a862b0486 0x4cc14182890196 0x8be43a87cd058e 0x145215fc3e11ab9) (w 0x1c1c20a86090c9e 0xaf400382bf0e0a 0x358411780f11506 0x8be364883510ea)) (q (w 0xf8603480f5026d 0x18ac3ff86531245 0xe6c28a84b715da 0x327a1cdc5470a92) (w 0xb1c12584a18942 0x32c1cd86050a6e 0x20d47588133026e 0x5340b2450f87c2))) (q (q (w 0x25dc042869505e6 0x1e640dd8e510e3e 0xa8c3de86990ffe 0x1b409587571506) (w 0x3bc0d5883500de 0xb846198166810b 0x1a641898ac10a2a 0x1bbc5418243096e)) (q (w 0x296c0698d5f08ba 0x1f343ff87990c56 0x37fc065883510ea 0x21ac04281391a66) (w 0xc2c1f0843f0a6e 0x21844b1850f057a 0x11411740858356 0x1524574836b0d22)))) (q (q (q (w 0x143c07880850a8e 0x215423081ab106a 0xdd440a83e10906 0x258c0b484870ef2) (w 0x50c43087e7007a 0x239415f40858426 0x1c1404782710bb2 0x1a7420a84230842)) (q (w 0x1ffa047c7290dba 0x235c24087bd167a 0x4ac1cd84cf0eae 0x23c1d1851300de) (w 0x21d43e68549072e 0x215421f84610356 0x1c54180ef0906 0x214549804510d6))) (q (q (w 0x1de41ba881507c2 0xf44b18169090e 0x84c0a188610fce 0x32a443d4007906a) (w 0xb0c64f8245049e 0x120c42a80070c0a 0xf840428a93008a 0x121c3bc8375102a)) (q (w 0x84c0a1896302d2 0x138c4454007906a 0x1c5400383a70752 0x215423088351506) (w 0x5a424387790906 0x1e62003c375102a 0x1c036813901a6 0x1e0b484870ef2))))) (q (q (q (q (w 0x4dc30280cb0735 0x21400382c50266 0x215424387790356 0x258c43081690906) (w 0x20541098143007a 0x1284163400786ea 0x32c1cd86050a6e 0x20d47588133026e)) (q (w 0x17f42d8404587c2 0x25dc17982ab0736 0x4ac3ab88d70ffe 0x814022831700de) (w 0x2163e682210356 0x133c3ab818b012d 0x12dc28a85110846 0x1ffc3158d5f08ba))) (q (q (w 0x4e4065879901aa 0x1140778317010a 0x1f340038221040a 0x121c3bc843f0356) (w 0x21840b4848310aa 0x50c3f3803d12c6 0x1efc1ba88150426 0x120c42a84870ef2)) (q (w 0xc2c22f400782d2 0x237c0ee871e807b 0x1f9c0dd8dda808b 0x23f41498d64810b) (w 0xbfc152408f83be 0x6ac3cc809781aa 0x21604281438ffe 0x23d416b895f0089)))) (q (q (q (w 0x1f9c0da81bb064e 0x1f3404281430c56 0x5e44bb8756808b 0x327a042c7990266) (w 0x3ac43cc80cd0396 0x9cc163834702ee 0xac466982810486 0x6ac41a80850196)) (q (w 0x2054003884701f2 0x1040de8861008a 0x6ec31588df0e3e 0x2160da87cd062e) (w 0x6f404282f30b05 0x2aa042c1ab0426 0x370449140ab8886 0x3e443a8cd5058e))) (q (q (w 0x2143ff81ab0506 0x11440a8007108e 0xc042de865a808b 0x11602287e6810b) (w 0xda0a1c4911199 0x50c3bc40378472 0x370c1624143808a 0x1ffc0a98798829b)) (q (w 0x211c0a18855027e 0x1143bc8213000e 0xf1c1b640078fce 0x188429d8a88808b) (w 0x54e24689ac8287 0x11620b2c4f91c15 0x59e315844301c6 0x5a611282230549))))))) (q (q (q (q (q (q (w 0x11645eb8e4313a9 0x111431384c90906 0x10041eb8c788397 0x28542384205894e) (w 0x3072109c0f91482 0x132463c422386de 0x9a44928350845f 0x8e631e85b5184a)) (q (w 0x916215842918f1 0x1e92138c9df0ce5 0x2e02155c1130212 0x27bc65242bf8c46) (w 0x3aea1a8c4751d7e 0xdd65a5811f0232 0x22d2076c00901d9 0x63c11c439781de))) (q (q (w 0x15a40e68b6c8737 0xea62e48bbe874f 0x11721e3c18b069d 0x4843f444458176) (w 0x16d42bf8ade8943 0x143e550853089c7 0x1fc426186870ec1 0x1ff446c8781091e)) (q (w 0xafe3fe82bf0ff6 0x152600e860d0c6d 0x1ff450685870fe9 0x160c2c687f28b07) (w 0x15242e48d0c8b07 0x16c63f985b50b2e 0x34322ecc1190771 0x1fcc2da85b1105e)))) (q (q (q (w 0x1f3c3fe82bf0ffe 0x1f3c3fe89ab0b06 0x130c3c045838ff6 0x1fbc327cd170b63) (w 0x1ffc3fe8583090a 0x1fea15fc7fb057e 0x18845da45838c9e 0xafc4eb87f08c9f)) (q (w 0x23e441b42bf8ffa 0x3adc63c46878fe2 0x12bc30f46958c4e 0x2fe05d80bf08f6) (w 0x12ac4c780c30c3d 0x10fc05f845908b6 0x12d205fc53b0c4e 0x382c27c81550192))) (q (q (w 0x30e21f8453089e 0xa6205fc00b017d 0x2e9430f85ed042e 0xe342578ecb0af6) (w 0xed421f8c27183e 0xe461f87ce8193 0x3243d2837308b6 0x189c21f87a1017e)) (q (w 0x16543e740398a76 0xf8c0aac54f0193 0xe463c8e0b08aa 0xe629d8627087e) (w 0xe41c480c91361 0x17b201cc53b087e 0x15cc0ed840d0a02 0x165429d84730aee))))) (q (q (q (q (w 0xf142828c78895f 0x1bd44a88e6d052e 0x1a42e486850aea 0x1fac1d18e0700da) (w 0x1fec210853f1bce 0x30fc0dc83770166 0xe24061854f0b66 0x12bc08c843f0902)) (q (w 0x121c3b084830fe2 0xe46638dfb0f4a 0x1f3c2ca86270a76 0x2d7c5f383908073) (w 0xa5e62b873e8187 0x1a2a257c1210901 0x512282c06d00d2 0x38400581891b42))) (q (q (w 0x1a664a987608017 0x10b234ec43f1421 0x1c1e1eb86dd947e 0xb1c16286c31ac1) (w 0x10fc3dd822e8e2b 0x1c1e1eb87070a3a 0x3e40ba831d0fd1 0x101439f8e3901de)) (q (w 0x13243c08c79048a 0x1fbc1eb82050a46 0xf5c36e87610e0e 0x8be1eb822e880b) (w 0x1904135826d1d8d 0x25542fd85fd0c7e 0x37ec1dc426d8b6a 0x16542bc81e10016)))) (q (q (q (w 0x1fdc3f5826d0fe6 0x100c1f584130f42 0x1f3c214873f07fe 0x379c25b851d045e) (w 0xf5c36e84050ff6 0x8be0878bce8017 0x9b61928d850cf1 0x2222202c9530a29)) (q (w 0xc2c3b947079126 0x20bc5a482f30bf2 0x100c38387ff1212 0x148c2648c791d56) (w 0x81425b84130a42 0x1fd43fd8de707ae 0x8161eb86dd0016 0xf5c102851d0db9))) (q (q (w 0x31e41928aa0840b 0x1b741eb85210992 0x9ac641451d87ae 0x1cfc4e985bb0bf2) (w 0x9143fd882f1592 0x262c3f884c90f02 0x18f4484892d045a 0x8143f7851d0ffe)) (q (w 0x1fac6f3800b0fea 0xafc25b84130fee 0x100c1ff87068017 0x8be246822e840b) (w 0x1476242843f08f1 0x1c8a290c4cf19fd 0x13fc63c4523953a 0x4643d246dd89f2)))))) (q (q (q (q (q (w 0x187416684808e0f 0x11e41bb8562859b 0x1b5238cc4350c06 0x176c33247238ba6) (w 0x19841fa839c8bb7 0xe1a394c4d9082a 0xe1e1ce83a5008e 0x1d1626c84150a19)) (q (w 0xb6c32a8d811185 0x1dce31e88851212 0x1fc447c84910665 0x2bc20980708f7b) (w 0x372462b873f04fa 0x16409384870fde 0x7743f481e10fea 0xccc03b87bd057e))) (q (q (w 0xafa02cc781030e 0x9f414b47bd9bce 0x1e0402c80770402 0x9f41de8a7a852f) (w 0x315c39f85b50986 0x1fec14b85950fe6 0x1ef43c0805900ee 0xafc316859a852f)) (q (w 0xc6447187e8877b 0x345c21087ff00e2 0x7ec1de81b90ff6 0x315c39f827d0402) (w 0x16403b81270f42 0x1fd43de87810986 0x52202cc7ef052e 0x121c0a442979b42)))) (q (q (q (w 0x2c29643bd8226 0x124414b47c38a62 0x241de80590fe2 0x11f202cc18700ee) (w 0x46c16a4297871a 0x39c53243bd852a 0x1f3607388728f97 0xaae155807d0f9d)) (q (w 0x121c21f86dd08f5 0x14342f787fa90e7 0x1e465c84cf1186 0x1e0462b873f00e6) (w 0x1e8449688730762 0x118415588b5096e 0x380c23e4873890e 0x222621f845706ca))) (q (q (w 0x15439f85211365 0x234c07087a5171a 0x1fc443987cd1112 0x1942438de7042a) (w 0xf742538e088a43 0x1e94070879b03ce 0x1f2c23e8c0b00aa 0x14843fe86230f3e)) (q (w 0x79e1558487087e 0xaae276867f0f85 0x43c24381e70641 0x1e7c05d835e83cf) (w 0xa5a28ec51d1846 0x1e7e21f8521823e 0x1e023e6c62d057d 0x1d84439c4b712e2))))) (q (q (q (q (w 0x31e2444c4cf03ce 0x1fc427588938996 0x1c1a444c4a71112 0x10843fd4707823e) (w 0x22d61bb839d112f 0xd941b8870708fa 0x379c21f87f108ae 0x238e114854a919b)) (q (w 0x222427788cd0db9 0x3452444c7cd0ffa 0x2d242dd84d3048e 0x1fec4178b6f1952) (w 0x1d14484892d045a 0x1fdc3f580390fea 0x12dc3e687fd1bce 0x25543fd40398fe2))) (q (q (w 0x12dc01c87f30c7a 0x116445a8e9c8073 0x379c21f83650072 0x1f343fe88890fe2) (w 0x14440bd87728073 0xb241448e4c916b 0x134c62d88cb058a 0x22d426c88cd916a)) (q (w 0x8b42df81210fd2 0x1fcc484892d01de 0x115c31384b708f6 0x1fac3f8803908b6) (w 0x79c3b0843f0fee 0x1c1c75440399112 0x11241b283731786 0x25545a487f30616)))) (q (q (q (w 0x79c3b0818f0ff6 0x10fc3dd87f50c7a 0x31e43e687fd1bce 0x239601c84b70992) (w 0x1bc2098bed0e7d 0xd941bb83a1073a 0x239422c84571d3a 0x79c3b0843f0072)) (q (w 0x22243e687fd1bce 0x115c1b887068073 0x10fc01c888908f6 0xc0446684a08e0f) (w 0x1e04439890909b2 0x1c1c25b84cb0fe2 0xe41e2847b01de 0x10fc3fb87eb1112))) (q (q (w 0x11ea01cc1e70ec2 0x10fc3fb88b5099e 0x12862d881e70ec2 0x230c129884f0621) (w 0x1c0c377863d0cca 0x231425087f08ccb 0xf0c3fd44a1887e 0x379c3fb87eb0ddf)) (q (w 0xec434a87810fe6 0x1f343fe83b5087e 0x1a660f386988d2b 0x3bc34a87f10266) (w 0x32c0f387610942 0x4407644a18072 0x4cc07789a481db 0x32c3b0878102f6))))))))) (q (q (q (q (q (q (q (q (w 0x128436e81e70072 0x13942758c788d2b 0x2640198d2a89cb 0x5e4032873f048a) (w 0x1d84099813502ee 0x26f236ec0cb03ce 0x1bc39f818d0066 0xffe20583ff00ca)) (q (w 0x4e40bb898302dd 0x3bc23f840b07fe 0x32c0f387610dba 0x1fc4272803918f2) (w 0x1fca01cc4a10d2a 0x1fac01c81cb0dde 0x1ff46f381e70fee 0x1e0434a87f10f9a))) (q (q (w 0x5be0bd88c08073 0x120c3f881e70ec2 0x1fc444b87810072 0x225201cc0390906) (w 0x2c8c57041cb82fe 0x12862d887f087ff 0x104c1bb8da90ec1 0x1f0c29481970e7e)) (q (w 0x120c276867f13ee 0x379c01c87ff03ce 0xc943c941e7857e 0x189c1b98aec857f) (w 0x12dc0f384a089cb 0x2f6428e879a83cf 0x30c228ec43f090a 0x14143824695823e)))) (q (q (q (w 0x1bbe26488928dbb 0x1c1e604877d0d05 0x17b2239c4730cf1 0x35c335477d84c6) (w 0x19e430b82d08cd7 0x1f0e08783208f27 0x196c2fe85231d5d 0x161440180d10cb2)) (q (w 0x962427c2ff0506 0x11f212cc2e50462 0x235a23ecc0b16f6 0x21ce49380d70042) (w 0x4d201ac03507d1 0x3543c4488992ce 0x38e439f48938ed2 0x1be4022489581aa))) (q (q (w 0xa41158543079e 0x1be62ad8b5a879f 0x11c423586031a8d 0x24cc2038b2a916b) (w 0x230613182d8880f 0xac2167c1e3059e 0x220a172c28d05ca 0x18a406082e5018a)) (q (w 0x23bc05d88828183 0x30430f82e905da 0x306314828d0a76 0x8fc062c0e30569) (w 0x78c10f81c10aa2 0x5c314828d0a76 0xa345a042e58182 0x8fc15a42e585ca))))) (q (q (q (q (w 0x8fe31481c10aa2 0x8fc10f8117059d 0x14ec00b80c105ca 0x15bc1ae4017851a) (w 0xd7c0e280c18aaa 0x14ec2ba857303ca 0xad60d080170c52 0x714172c0130e41)) (q (w 0xbb631480c18182 0x70411f844d0aa9 0x27bc33783290c3e 0x15dc02f82cf05b2) (w 0xa3429d82ed03ca 0xad40d080170c52 0x14ec00b80c08343 0x343e240178c52))) (q (q (w 0x1fe200bc017001b 0x68400b80c1871a 0xa343d440178a76 0x8fe08b835e8343) (w 0x68600b856d0341 0x87c6f981e31181 0xad60d0800d051a 0x38c14681ef12ca)) (q (w 0x37ca0f7c53b0c52 0x2594182895f147a 0x34314828d11de 0x45c0f742d98342) (w 0x19341dd85ec83df 0x18a40e08c6e85db 0x17b41948e5686bb 0xd7e006828d042e)))) (q (q (q (w 0x15ec1af811d0569 0xb6407583b303ca 0xec40f781a1001a 0xad629d836f06ba) (w 0x18a4193895f12ad 0x541a9877c85b3 0x178446587e686bb 0x18a4146830b06ba)) (q (w 0x15ec2e482b50b2a 0x5c0d0853b03ca 0x5200bc28d1cae 0x69a0d0c5e106a6) (w 0x7bc00b82e501d6 0x189c705854e802f 0x69c6148142834f 0x7be2c9853b1c16))) (q (q (w 0xad607080e70771 0xd4e26484cb1a89 0x3a221aec29311e1 0xb6c6bf435f81c6) (w 0x17fc32a86590767 0x31a4520846d0496 0xb8452a444d81f2 0x1b1409786eb0626)) (q (w 0x2aa41cc8d610a2a 0x135c5e68a910496 0x35455942e18912 0x15b60858e5e8627) (w 0x71415882910025 0x66a0e2c2ad0c52 0x14d42378377072a 0x66e2a585470c06)))))) (q (q (q (q (q (w 0x15ce3d685dd114d 0x30122eec62717a5 0x222c28885130972 0xb146b082c68c9b) (w 0x17f460b86788cdf 0xda46c946eb8c76 0x1b541e48691125a 0xb0a1b4c5d713e2)) (q (w 0x11941448ac50aba 0x2a4454d84db06d2 0xae415b85a5110a 0xda2161c21d06fa) (w 0x197c244887f086e 0xdf410e82c3061a 0xb0e15c82b70b4a 0xfc42e1836b0739))) (q (q (w 0xda62d2870307fa 0xf2449683cb18ed 0xfc450c868a8b87 0x10dc21c88db06d2) (w 0x1c94461847108d6 0x1b5436b86d11906 0x221412988c286d3 0x1c962ca8dfa8e43)) (q (w 0xe4a191c67f0645 0x454266439380be 0x1ea631588de899b 0x8ba2d5c4ef0b55) (w 0x3a41af422f89f2 0x1f160c68df486bf 0x8f23fcc6291d31 0x65441b423d81d6)))) (q (q (q (w 0x222e3238ea6906f 0x350a224c43f0891 0x13f410248c18cfa 0xb6618d82d8840b) (w 0x26c218dc1871bad 0x161c6ce48c58712 0xece2d183b2919b 0x397246fc5a51615)) (q (w 0x3a41ab48e5821a 0x23be1bc891a86af 0xf0a415cc2b1055 0x17c42f943c38b16) (w 0x17ce61586428be3 0x19922dbc58d0b6d 0x25e42ba464395ce 0x3c17246658cee))) (q (q (w 0x203c386860891e3 0xebc26d85da8e1b 0x248a407c8410e5a 0x210617e8d090456) (w 0x33b41b184c71259 0x1b3c38883af0c7a 0x34241808cb686c7 0x126c32c44c7925a)) (q (w 0xfc446f47118c7e 0x14344f882530bde 0xb1246fc8851186 0x307a16ec2dd05b6) (w 0x98c2f448f989da 0x47c1c581750822 0x10a4275852a8bd3 0xfce1f985ae91fb))))) (q (q (q (q (w 0x24220d2c3cd0349 0x230a0afc15d02be 0x15a21f8c3f107de 0xe822d7c24b04a6) (w 0x2002022c3a3008a 0x101c0b5491b8ac2 0x23e6f1808e880f 0x98c499805f0961)) (q (w 0x12c64f78409013a 0x8c4138825704fd 0x95e18f834f0696 0x9c63e5861d13fd) (w 0x12ea021c0431101 0x37434586931992 0xd5c30e81c881bb 0x132445441c9941a))) (q (q (w 0xbc463427f8882 0xbe31580e90f96 0x231a1abc60b1661 0xa3416a44bb8c1e) (w 0x220652d8d228f97 0x11ca454c58115bd 0x33dc68441e983d2 0x5643b944738b82)) (q (w 0x12e425285111212 0x135c390415989ae 0x144649d87fa894b 0x17e20f3c1e70d32) (w 0x2b5234cc50d1b06 0x17f431f85bb1a0a 0x32b23b9c6590cb6 0x293c1d246698cd2)))) (q (q (q (w 0xde457a48c786ce 0x238647082c4924b 0x317a493c37108ad 0x31a2476c8ed08ea) (w 0x141409b49518616 0x17ac4a0867892a7 0x24b41d9865892af 0x67c04743b38c7a)) (q (w 0x1e02047c53b0b2a 0x1fdc04787f30786 0x1f343fe84610fd6 0x23e3e787fb0ffe) (w 0x1ffc04780390fdd 0x16540dc8b18811f 0x77c45e808e833f 0x2040188cba92c7))) (q (q (w 0x7f45f08279046a 0x17c6e981b9033e 0x2060ef8c5f0b2a 0x12dc377868d0fe1) (w 0xddc2a2845d0bc2 0x1ff4537808f0746 0x2043fd84250f9a 0xc7c67e87a112c6)) (q (w 0x279430e861b03be 0xb43b0873f011e 0x19403e807b0062 0x9e4481873e833f) (w 0x77c0fd87fb04d2 0x23c4b180810fe6 0x8d63e687fd0f42 0x8d4028819f1bd5))))))) (q (q (q (q (q (q (w 0x16d40cd419f92c6 0xa543d281230fde 0x6ac0db87fb13ca 0x1fcc07781df033e) (w 0x23c4b1808114de 0x2063e687fd0f42 0x5ac2f184770cf1 0x185c30d8293043e)) (q (w 0x1e8404083291aca 0x2064b181df011e 0x5ba047c67f1115 0x2504494416b8842) (w 0x15c433c419b843e 0x2043e7419f8902 0x8d620a85128103 0xddc41489f70fdd))) (q (q (w 0x15c65f587fe882b 0x12fc28683cb0ca9 0x2e0c30b81e88d1b 0x32cc45f88bd0902) (w 0x1fba0f4c31f022a 0x16c4288490383ce 0x225e44b850c8a23 0x1bac4aa81a51cdd)) (q (w 0x135c3fd839d0ffe 0x20a444b84cf0a16 0x1fac3fb81e70fde 0x1f343fe8589063a) (w 0x69628880810fea 0x27cc649857108e1 0x1f343fe85891052 0x69428480810fea)))) (q (q (q (w 0x6963fd89030a22 0x185c2b481cd143d 0x19dc5db84150b92 0x2043fa8dc9063e) (w 0x1f343fe81a50fe2 0x1fbc4148e92882b 0x1fd46e48039105e 0x2063e687fd0102)) (q (w 0x1ffc27a867f0829 0x2060d287f10102 0x153c2ab81bf0b39 0x105659088c2834b) (w 0x1fc401c85830fdd 0x106426a850c8a23 0x16c43f887fb0833 0xb8455245698fe2))) (q (q (w 0x4dc0218eb10d26 0x1fac3fb8e6901f2 0x1fc43b08bc90ad2 0x1132170c0810fd2) (w 0x1fdc170850b02f6 0x2043f487f10ec2 0x16c43f88761080a 0x38473542e18fe2)) (q (w 0x11a41d180650282 0x1ff46f384210a1a 0x61c07787fb0f9a 0xb8402c84a10fe2) (w 0x5f43c044058f9e 0x1fec21084a10a2a 0x91c165444d8fe2 0x18ec76086990682))))) (q (q (q (q (w 0xbcc32c865b0c02 0xc94226873f0e0e 0x1e842108591080a 0x1ffc04087e90fd6) (w 0x1fc43e687fd0a22 0x1f3c3fd84a10ad2 0x79c3f842cb85c2 0x12440f3c2cb0fde)) (q (w 0x1ff46e48e848597 0x1fd404087e90f9a 0x4cc44a878085c3 0xe5c202c177032e) (w 0x79c23084830556 0x3d46d642ab8ffe 0x16602c87ce872f 0x2c226c8b303cd))) (q (q (w 0x13c40c785308943 0x128433f844d0dde 0x165433244a183ce 0x255430987f30f9e) (w 0xb842f08a690ce2 0x12dc28f86ef0a2e 0x79c248876101f2 0x1fa43fd84a10fde)) (q (w 0x10140f3450b8102 0x101428588ea880b 0x1d8404087e901f2 0x12840f387ef0922) (w 0x1b2c33744058ffe 0x19dc2e48a77075e 0xc2c1bf8379086e 0x31a4238889b08da)))) (q (q (q (w 0x1fec53487eb0fee 0x142e04087e901f2 0x87c53b822119b5 0x19dc32485c90bc6) (w 0x1fdc3d0830b0cea 0x141c04087e90fd6 0x3402110c7fb03ce 0x17d42fd8bdf044a)) (q (w 0xd041448ced0cae 0x1fdc11082c9058a 0x3e453484130fd6 0x1fec170855b0a16) (w 0x149428c80810fd2 0x12443b08de7080a 0x1f343fe84a103ce 0x38ea110c7ff0fde))) (q (q (w 0x2b44303804300da 0x8642378aa50746 0x552164c0f906f2 0x2f0c313853b06ca) (w 0x25542d9873f0fe6 0x126424d8d35048a 0x29a428582c90442 0x149428c82e10ab6)) (q (w 0x379c07c84050826 0x1fbc25084910ec2 0x1fa43e687fd0fd6 0x1ffc3fd81e70102) (w 0x2c22687fe82ab 0x8860aa81e70906 0x88434382ab0ec1 0x5543ff81e70a0e)))))) (q (q (q (q (q (w 0x17e41138ed682ab 0xe40aa42218bea 0xf0c4698bfa844f 0x1f343fe87eb0fee) (w 0x91616581550ff6 0x1b5c46984bd0109 0x9143f9870b0446 0xaf43b086090596)) (q (w 0x10dc23680ef01f2 0x221471183c506c6 0x1fac3fb84cf1132 0x174c2ad863d0a0e) (w 0x2043f481e70ba2 0x5543fd82270fde 0xaf60708bfa8557 0x1e94073864b0f9d))) (q (q (w 0x79c0c78059057a 0x1044050857a80b3 0xdcc22b800b0dde 0x368408580e70c96) (w 0xaac0c785c900b2 0x2e29d81e70102 0x172402cc0c90af1 0x3266788a408143)) (q (w 0x1d8407c80a1039a 0x1fa411387ef0016 0x322005c1550102 0x73402c40a181f2) (w 0x2c24887610142 0x89c3f781e70b92 0x2e0aa80810fd2 0x17ec2a5839512d9)))) (q (q (q (w 0x11cc50382290c06 0x1d8407c82dd0dca 0x16d455d81e70922 0x5543fb87eb0786) (w 0x1ff404087e90ff6 0x9143b040598f9a 0x1b9416e80ef01f2 0x14ac20985fb15e2)) (q (w 0x25541e184b700b2 0x2c3f98abb0b6a 0x1fac3fb818f0556 0x174c31e80810fd2) (w 0x89c3f787fb02aa 0x379c0f387cd0ffa 0x131a005c7cd0ffa 0x320c61e84dd0b7a))) (q (q (w 0x230c02cc0390fde 0x232c53b830d061e 0x1fac3fb800b0f7a 0x79c28380810fd2) (w 0x2e0aa863d0ff6 0x141c3f587f700b1 0x18f453b805983ce 0x230c465830f061a)) (q (w 0x32641787fb1b92 0x1ff404087e902aa 0x1c32005c00b0f9a 0x3bc2328289048a) (w 0x27e447083630ec2 0x1fdc3f784db0b86 0xddc0f385070fd6 0x174c31e855b0016))))) (q (q (q (q (w 0x1fec04087e90ba2 0x89e1138155110a 0xd8c01c8cf50fdd 0x141c3f587f70b86) (w 0x174c005837703ce 0xc343fd81550ba2 0x2043f482270cbe 0x1f343fe8de702aa)) (q (w 0x1fec02c88c28017 0x29dc186830f02aa 0x1fa431e800b1196 0x1ef43fd81550102) (w 0x1fa43e687fd0192 0x16a005c1550102 0x27444af40398816 0x10b4200809e80b3))) (q (q (w 0x1cc05780a707b6 0x9c4464405b8122 0x27e4af800a8103 0x2342064c3cd1291) (w 0x191c33a415586fa 0xa2418682e283cf 0x314c15642278c8a 0x3fa122c62b145e)) (q (w 0xba410f42899c02 0xb2606488da8557 0xa5a165c4cb124d 0x4ec13842978226) (w 0xf1a09dc62b027a 0x414172413d9502 0x9c62b08942820b 0x1d6a170c3250691)))) (q (q (q (w 0x97c12a42e38356 0xc3c12685d7039e 0xf1e4398a82872b 0x2b1a1e6caab04a9) (w 0x1a5c33c440185ee 0xbfc2618986880b 0x181c4c8440b9322 0x48c08d82e4889b)) (q (w 0x128617f8d088933 0x14416b450b8efe 0x16cc250451180a6 0x147e54b800a8a2f) (w 0x2bb2292cd3911b5 0x8ac15245698c4e 0x237a2b8c2fd1a12 0xbe40ac892d0d1a))) (q (q (w 0x130c31e89090602 0x22146df890882b3 0x18f46ec8c948b07 0x19f44088807102a) (w 0x16c632788050d02 0x17b2332c4c30f05 0xdbc2e346878cfa 0x14ec31081430aa2)) (q (w 0x16c20e3c1c70b26 0x34922d8ca0d090a 0x383c5d5469781ae 0x33c2ac46cb83ca) (w 0xcec6c346ef8542 0x24d40f780188e0f 0x18844d082ed0c8e 0x71c108820d0a76)))))))) (q (q (q (q (q (q (w 0x100c21642ed802e 0x1c1c47683508807 0x18840ef89ab18be 0xee21a8c5930a76) (w 0xec45d5891d05da 0x164c29d868713de 0xbb6327867d001a 0x98c4ed86cb1265)) (q (w 0x121417681e30bca 0x14ec00e8351141a 0x1f620f1c5b10b26 0x10b650682ed891e) (w 0x10b2327c4e703cd 0x78e2d8835103c6 0x1df423a866d0c71 0x15d462484090676))) (q (q (w 0x18343088cfd0fda 0x1c1a19dc1df0b2e 0xd4630d87ed08ea 0x77c446866d05a2) (w 0x11d62cb86330c6e 0x77c168835105ad 0x8ea1a8c5970c6e 0xcec31981df001a)) (q (w 0x144706423b8b2e 0x3411d8cb10402 0x1fb430d8c4903be 0x11d41a8826313de) (w 0x8fa131c5970676 0x77c006823b1962 0x23cc652805f0b2e 0x8ee2cb81df04c6)))) (q (q (q (w 0x143211fc4851009 0x19f46c442638cca 0x163406b89b88677 0x205426b826286a3) (w 0x10842cb893f0cfa 0x8fc11d88071022 0x267211dc48f0476 0x100a11dc23b0b2e)) (q (w 0x8ec3e8423f87b6 0x100e55d87e684c7 0x100a23ac48f14b1 0x1f6c24786230cf6) (w 0x8ec0f1877f05fe 0x8ec3f184750016 0x11d611d87e28807 0x257a2d8c9250fc1))) (q (q (w 0x18ce1468787142e 0x1d62332c31d19a1 0x19ee28a866d8986 0x196c365c4c30efd) (w 0xbfc3bf47078b6a 0x1f6c23a87070e17 0x2ec223ac23b03c6 0x343198b99063a)) (q (w 0x11d4005828d0c4a 0x1f64131823b03c6 0x36da0f1c23b0806 0x18945fa423b8d02) (w 0x31614880c484c7 0x80a201c4d11c2d 0x11d6032806f1c6a 0x7f2319c2ff16a9))))) (q (q (q (q (w 0x3852383c1db04e6 0x2fd43f3470d8c46 0x1d6e2da895c8e7f 0x121439fc6230e7d) (w 0x211c3df8e468ec3 0x1de423a81e30ec2 0x21543f3862f0926 0x1c386873f091e)) (q (w 0xdbc5f2824488eb 0x189429d85510286 0x2e428285b08287 0x33241d786b102a2) (w 0x17fc286817b09aa 0x255432d829d06ce 0x29ec3ad8d39121e 0x10842da858d06a2))) (q (q (w 0xa0c07c82b9056e 0x84c0f145b183c6 0xd446e38bb88427 0x6f40a143518b6a) (w 0x11d4311833a8287 0x1cfe08281448e1b 0x1d6e07e837f08e1 0x135c210866d0a19)) (q (w 0xcec23a866d8eea 0x1dac2cb89810ed2 0xe3c3118bf5091e 0x149649e8524871f) (w 0x12fc64b85d30ba2 0xadc210850d0972 0x135c31e81e30572 0x165c1c747618b6a)))) (q (q (q (w 0x1e061758788871f 0x295a3c3c11305c9 0x1e864288c9d0c46 0xe3c3af86811881) (w 0x2fca3d2c38f0fb2 0x1e1c5a547bd8bc2 0x1efe1798aba8f0f 0x1e1e3c381091695)) (q (w 0x96c1068a630e1d 0x183430788c50d0e 0x18e40a986370a92 0x1974246800d0f4a) (w 0xb94027816c82a7 0x28243e18b8516f2 0x2a0b6c187021e 0xbcc065816d1006))) (q (q (w 0x8bc0878347028a 0x5b624681e3030e 0x43c5048b010f0d 0x1234185800d030e) (w 0x4e0708012845f 0x8bc0b68baf0fc5 0x54c2be87a5071e 0x2824009814482a7)) (q (w 0x10fc0c3810f0a42 0xe3c0a987da8027 0x11d20a9c48d141a 0x27220a9c153191e) (w 0x14920b6c9cb1a0e 0x16942e885d30c7a 0x8be15c82b7192e 0x234c0e4803b08ad)))))) (q (q (q (w 0x12fc620822f0016 0x143425b84c30972 0x11d41c781e309ae 0x16d43d2842111b2) (w 0x54c1c787d70926 0x124c506838f0fb6 0x7ba01dc38f0fc6 0x1d7a0a9c1a1076a)) (q (w 0x244a01dc38f0076 0x6862da8af31b1e 0x6145c680e50e7d 0x3e0078e4481cb) (w 0x12ea0e4c2630e35 0x7243dc80eb0f82 0x26d43bf416782ce 0x11d43eb84d70fc6))) (w 0x1f6413186251702 0x295c0b3879f04c6 0xb3c00b0c4a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1324114371378864147),(3,17047003262),(5,1474612),(6,163),(7,8043730788922128744582),(9,1040450275608043633),(10,119860593524871),(11,127008962437301),(12,119860593524883),(13,77380661425339424065208480),(14,9187550532977523703905),(21,62871669742819887916654734),(23,972877035583119493),(25,66800826099900788803485832),(26,40546241087151246336802813209816236200),(27,13221798029),(28,15436669071),(29,16711999512),(30,105007051874326),(33,47832446869511),(34,11953958589105315053572),(44,636364051308989922481179598984),(45,8264934066527495397511),(48,126457663250599),(49,7305658333200229924999),(51,508963937195270151),(56,31435871731116694447521808),(64,4949452702196965860979854053286022),(66,62128581353501),(71,140202833830071),(75,29139474292761),(78,1040455773099253903),(79,103915527094324),(80,4685972942113311342617),(81,9408663730893022838934),(85,118760410620051),(86,684626314707345432),(95,69823915677937673893593235),(96,8560329705974398378119),(97,77077507502626044578029774),(98,1098981675319459987),(99,100067639189659),(100,8187912261),(110,1260136399559208892119734373530681077569470468),(114,972877035583209617),(118,98966248267911),(127,28412966620526596182818820),(130,84122774061188),(146,118760409899029),(157,815235655328145541),(158,1153025970695061649),(159,123157450399897),(161,75264192600718289925480617),(166,38085074302354262623354902),(169,23295459119893787808466026213735573064541858226308),(170,463918594066268185),(172,314468810091798113995318525981),(175,69821203193877),(176,9408852909568586088601),(178,1031446924644434117),(179,1121523315573981236),(180,29140346839060),(181,62128916766745),(182,9445881483160945164433),(183,53331682893849),(204,32040223829836485148057604),(205,631423172849414610433667858594),(206,591805464999363113123472277638),(207,5172633488774476053746941877870742),(208,7969660034716764250172),(209,67625804152854),(210,614092012668444265344075858053),(211,8707908163813708087502),(212,9003024538847128731844),(217,1315106069726666756),(226,8449455562004655816817),(227,75264155698196002196750468),(229,53327991848977),(233,32038674285319895036256262),(234,1324114368627269638),(241,16711999542),(243,1153061707239350462),(244,9408839394918929858713),(245,972865490711134355),(248,572019281996062817),(250,81917643251765),(258,9445881502405955821775),(261,1806001728584532012),(263,122604070248551),(265,75264192600716632402878489),(266,15101255833),(268,508963938873499696),(269,50581091885081),(270,468430991934283783),(271,102266259734690),(272,279807698249713506401535770640),(273,1031448024223162516),(275,571990141984759834),(282,53332622827552),(284,9445453611506242216037),(285,1121523315909525673),(286,127558718234757),(287,131406673617037),(290,8560320693825529356452),(294,30239925592079),(296,92369245610036),(299,9445881484260859445392),(300,105016045478050),(301,139654017433777),(302,69822476669742844266422359),(303,468430989786751023),(305,1121523315305259177),(306,122060220588185),(307,8781505959783715618961),(310,9408965503957450621082),(312,314470321470447071964445335577),(319,123709756448921),(324,232759023551595153349777989636),(331,8523368657784918974599),(332,837769598330101906),(340,508963388580823108),(341,1130507421997170850),(342,103366241058964),(346,932334193576419462),(347,1491011),(350,118757524684947),(351,77078245372330711595155536),(353,38387490418379831751663660),(356,2474716442137541236529160457142316),(357,1013428677172691077),(358,8191322751510859112615),(359,70126220964835477874401430),(364,1031429330310701218),(366,33539064520726),(367,3984911079677370925084),(368,140754602655920),(369,90719708962869),(370,9798992004),(373,69825498357789),(374,136903761657952),(375,118210654806169),(376,1099002567986733211),(378,14905446626656480772125),(381,468429890140667909),(385,990910679371776181),(393,238706724847099912),(394,14647012061239526465542),(395,12819202210),(396,140200551743650),(397,118759537975432),(400,118757524684936),(401,140202833731759),(403,105015642783906),(404,1148522920622260386),(409,972869339471618183),(410,1148555359436914863),(412,1040453574143393927),(413,1148554810553589929),(415,53332421533776),(416,508963937866604583),(424,153825244167964465521006679420902375104534),(425,123709890871464),(426,1010193228048634083570570797104),(427,138000857333908),(428,508960090381574231),(429,213861857525859),(430,860288146155643045),(431,99515802632216),(432,572019282062991408),(433,21103786607843057990042468324678778926),(436,172881555277472244730351835987772319318060),(438,1459221259950268420),(442,8523395679932774629508),(450,463918594066161671),(451,98531291680774055686422596),(456,126457663250566),(457,126458401448087),(458,4685941425712012869679),(459,30238247649287),(461,9445746345482021298277),(467,453124441942681558888263376966),(468,1076422440328667216),(471,15053020595190753755202),(473,4685887360526050508828),(475,148380394030805228115620728096892842852358),(476,932334193106534532),(478,118209782268051),(479,140200014946439),(480,118207768846472),(481,38387859393795352796086301),(483,119988322814696793961603095),(484,57180846399558),(486,38387453335714109019439118),(487,504463087085592613),(489,824254400864469142),(494,1098997070428741780),(496,30238717452295),(504,8523489359),(505,8523472967),(507,38387453479846891496267846),(509,4169432579004164341805),(510,69826572378191),(511,980486898419940576772554489885),(512,6174498869),(513,53332421566486),(514,77077802691065268636467366),(515,347129557320021743379505153261877096366214),(517,53329870954521),(519,16040902799),(522,122408425204430165802319938),(524,508960090381541455),(527,4169459613798752854093),(534,1121523316177567840),(536,15034097808),(537,1031423831812808851),(542,1751949738842415122),(546,9003002015350158188691),(547,1035946675980648595),(548,1031448024155979924),(550,45633289560089),(555,120960776175764),(559,34088551882774),(569,572014334059495469),(570,139654688727166),(571,14966907031),(574,8486475169637499846793),(580,51682885427219),(586,1153058410180911257),(588,118209782145156),(590,53332622925856),(591,1801492083522560018),(592,69826236555293),(593,3763527634444456501268),(594,69825498636335),(596,8265114234704732004500),(599,999917328870719671),(600,628945781798108852471207616672),(601,1098998720098427028),(608,508960089374457885),(611,2576133446752324185997357005422637),(614,824242854582845526),(625,62129320009796),(626,1031445275376517253),(628,1013430327178821792),(637,1012666085185398941849200246788),(642,1787965337627672585),(645,92367500443701),(647,633902377437149884405962490016),(648,104465886683271),(651,130300651151389),(654,1121518367771648162),(655,14429904948),(657,3837386691972967055367),(658,20273019115432268041168146584536784942),(668,1941645),(670,15436906723),(674,74962182506742967994728631),(678,1144032512986611838),(681,1062977070777794724),(684,247607957346947703477347958790),(692,1031445275376910484),(694,720660062952104071),(695,1044961022799282309),(696,69822545502228),(697,7423673912400549873440004898406470),(705,792721503871025244),(720,468430992672546863),(725,15101255863),(726,972861642218995845),(727,468430990793498671),(728,338959621203807758085274492953909088493593),(731,8275537589216073184806884866637890),(737,69825968316486),(739,15906472108),(748,7933032285888549273732),(749,110621398517234025747955790),(750,1126026915805282482),(751,13503584176538181550126),(755,257522661627167861782427672585),(756,5152301558848911588035202412298375),(757,131407076245678),(758,139654017433774),(760,11953999126450166874161),(761,34156065568772145859969028),(792,1153058409308528856),(793,59380137893917),(801,314465183056012789434508877878),(805,7969754636150751002757),(806,262472608247911428357827690528),(807,1153061707440677054),(808,7895967656007152246870),(818,12282282119),(819,572019281593229374),(820,17946728093939495054625374286634860548),(821,14499438108649850052614),(822,684616968858951704),(823,10847144912743133528070),(829,684600475043233816),(834,1751936540138848260),(836,1769950938648330244),(837,1787965337157812228),(838,67076719624269),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(842,999917328870793351),(843,2150158270771006118239077379776518),(844,5172633476378964512527236532404272),(845,6510190624),(846,122060220711065),(847,14314799515183727394820),(848,3252501),(850,3186967),(852,3252503),(853,1765480327390117934),(854,32989308690452),(855,3318043),(856,3350811),(860,3318049),(862,3219749),(863,3252517),(866,3252519),(867,89160714310927763967721478),(869,11275083869),(870,1769972931565568044),(871,14352044320389790793794),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,1842030525603495980),(878,262470492037476332790977019913),(879,3285297),(881,3350833),(882,32038784983802034472189980),(883,55313890842610679671480414),(884,3910993502292410744876),(885,77077212210552893074104390),(887,247607957346947703477348016134),(888,3350847),(889,7248248891),(891,3252549),(892,2555860939762476901350322098241602),(895,3252551),(896,14794766178158820032578),(897,14942340130748496445506),(898,14610298737421724516418),(899,1044962118888399012),(900,218259904036963),(901,11274788917),(902,136904701190270),(904,6376087612),(906,14462706751190205644806),(908,67103352950386161726840915),(909,92368775725188),(910,139646433239065),(911,1143994578694602878),(912,8523595823),(913,122106193763040056773656620),(914,127008962322565),(916,4686022491057880162372),(917,963850593599782998),(919,549501283724599325),(920,32039965665502442018947101),(921,684627416702812184),(924,70126220505415531538866201),(925,1143997876692328477),(927,7969714099905478312068),(929,69521425955105635693084806),(930,69825498677327),(936,7181353014),(941,51682885427207),(942,9371990951566763475142),(944,5050891957994979995612095969943605),(946,548888),(947,1008886589873487968),(953,2292169807874044564838937711296556),(957,62129185398829),(958,139654017433791),(960,963840145755914293),(963,69823657410009289765101700),(969,9408911456361728368806),(973,136903963369620),(976,136896714637336),(977,120960708944025),(979,1040435979809554582),(980,12617949331),(981,4685981958661636661328),(982,544992186539229222),(984,544996034964398118),(986,140202833838288),(987,7748515315999771992157),(988,990910679371653253),(989,8523409190731657134287),(990,9445881510652964102334),(991,103912372576357),(992,120960775921797),(993,118761685459080),(994,1013423728363749521),(995,572019281996062807),(997,100617462005910),(1002,1117012568181407864),(1020,1062975421308903557),(1024,572017632124526614),(1025,32989040254996),(1031,8275537588913694137928542201675842),(1036,125358822563987),(1038,9408663734191759048854),(1040,92369245610118),(1042,32040297616812779986280454),(1043,508966138500735047),(1045,1787980734951243780),(1049,1116972980930379896),(1051,1148541614467711129),(1056,69822679785517),(1063,299615645461909786437234368541),(1069,508963935651946513),(1074,414365254605529110),(1079,3959857188),(1081,247727118711201797),(1083,554003234286264358),(1087,56631157776466),(1088,1002751381126467643290396286982),(1089,104465887043734),(1090,8523595838),(1091,110621398472192531379150926),(1092,756683903913345044),(1093,1153061707440677047),(1095,391843406298685460),(1096,572024230469492798),(1097,963853888912793621),(1102,17114521753),(1103,84122774044758),(1104,270246217769000985),(1105,103915861745684),(1106,1013428673683046536),(1107,495453140528439366),(1108,544994935452770372),(1109,136350247354464),(1110,262472306053458114634320543810),(1111,38387158331941710465277956),(1112,77379738971042150021128352),(1113,140202833838296),(1114,88859885128365020432351286),(1115,4464621033075656753200),(1116,140754603163870),(1117,12818825270),(1118,140200014823574),(1119,140200014921878),(1120,1148554809076801686),(1121,8523726942),(1123,57181383270408),(1125,8523726910),(1126,572019281996038231),(1127,140749635977232),(1130,102266461036706),(1131,30240126828564),(1133,262470492037476332793191841836),(1134,968374537145360519),(1136,391851654649405462),(1137,3984965149812410785837),(1138,8523242539399945330833),(1139,140202833264782),(1140,125358352932996),(1143,53332153065494),(1144,981897982155833478),(1146,855784546259771542),(1147,12282380438),(1148,9408852906269715611783),(1149,963858841211764822),(1150,68010194893611054184792209),(1151,69825498669118),(1152,116010759012502),(1154,67076719288349),(1155,62129185718332),(1156,8523579452),(1157,549501283724959773),(1158,2271904730338006202848682145497134),(1159,7248552027),(1160,69826370822199),(1161,508963939275997220),(1162,91812912316438),(1163,34088551882790),(1164,9003056068993060798660),(1165,38387195225429858958237718),(1167,1148548761762848918),(1168,11990861078954968186946),(1169,32989040255012),(1173,4501446951832817950759),(1174,8523710556),(1175,140204444549301),(1176,62128917299232),(1177,117661570228358),(1179,1153025970023956541),(1180,125356540272694),(1181,62128917282848),(1182,67077793030189),(1184,1148555905367113890),(1185,4685909891719534927897),(1186,57180980633668),(1187,140754200338601),(1189,9002835366219214913669),(1190,1031427681043259561),(1191,6174695484),(1192,860239211713191961),(1193,14647012049694654382098),(1194,67077793423452),(1195,631418941461453996091661189282),(1196,604184865318429912084599324680),(1197,508963939007643716),(1199,103915996954786),(1200,73753035317191154129543332),(1202,1098977826827509908),(1204,69825297104947),(1205,122406174350330066272141318),(1206,391858252256043033),(1207,104465417109565),(1209,9445881518349880844457),(1210,69826572492892),(1213,30240126844950),(1214,1098997070427824149),(1215,9371918851086604107902),(1216,16712007895),(1218,8781695141208057888974),(1220,50581561843732),(1221,572010485164728400),(1222,125355600781421),(1224,29140413816857),(1225,30240126771225),(1226,1143983578276077593),(1227,92367500353589),(1228,75323526479942),(1229,1031445275443626117),(1231,9371770247693338419295),(1233,572010485164728352),(1235,311992929939422362203222278210),(1236,67626274054214),(1237,136904567357609),(1239,62128916791325),(1241,53332622417937),(1242,62128917299229),(1243,16712007905),(1245,1099005867796832419),(1246,68010194893611054185111712),(1247,1008859096646098965),(1248,1098997070764212372),(1250,495453140528291910),(1251,4058752127208035762198),(1254,136905574064343),(1255,508963937195270152),(1257,572024230469492830),(1259,2040033),(1260,1044962122512515238),(1261,1121523316177813670),(1262,17114808545),(1264,136904298913973),(1267,495453140528439334),(1268,9003038032051945513128),(1269,968374537145335961),(1270,6678387953955746127964),(1272,314470321470415540720478142508),(1274,8117513251720191443078),(1275,123709958054086),(1276,391851654649405465),(1281,67077793423420),(1282,69823804758733514997424190),(1283,57181383041069),(1284,972865490711134341),(1286,136904701681880),(1287,140749636386961),(1289,1071961176664227985),(1291,127005875388591),(1293,56631157776406),(1294,9445579743085422968977),(1295,140200014921894),(1296,123709958054038),(1297,73752592230474738093940772),(1298,604171565363247490315808981016),(1299,117655261208647),(1300,56630687973398),(1301,1044962122310688903),(1303,124807187701924),(1304,508963937061052424),(1305,124806717800596),(1307,9445881521095975510191),(1308,495453140528324646),(1309,1031423832416747653),(1311,15034196175),(1312,423386197419933721),(1314,4685981960860659916848),(1315,1148555358832672879),(1316,100617260679231),(1317,999899734335553686),(1318,544997684566949905),(1321,140200014946454),(1325,14942159953224739758086),(1326,1153045211477541026),(1327,83572548050968),(1328,9408970012502665863330),(1329,12685050031),(1332,9445881505698315427862),(1333,140200014946457),(1334,9261364533069014925476),(1336,824251101054427268),(1337,972865490711109768),(1339,549501284328996941),(1340,1098981675319574661),(1341,486445941139406884),(1342,508963939007627272),(1344,102266460979345),(1345,14647012062339038109700),(1346,103365905481791),(1347,123314603042287727034376258),(1349,144131132672245765),(1350,62129588469808),(1351,25994340335139282386731012),(1352,47832917008403),(1353,34088551653395),(1354,14429905074),(1356,572010485097168925),(1357,463918594536169494),(1359,69822218338743175975985174),(1360,1153061706366836926),(1361,454892702778163205),(1362,47833453633555),(1363,69825968529475),(1364,56630687506451),(1368,62129588469840),(1369,130618134431408136),(1370,4685981960860727042128),(1371,125351909720131),(1372,876604),(1373,69826572492860),(1374,9150593970242843967648),(1375,2150165698411241641351949769031684),(1376,4649056922774018572332),(1377,876636),(1380,6174498845),(1381,1117010915222388856),(1382,69827176046639),(1383,11252991316006586122306),(1384,30239858483222),(1385,6174416941),(1386,495453140528414807),(1387,468430992873758767),(1388,4169459613796068098093),(1390,3837377684772437008389),(1393,468429892825489444),(1394,1751951388109856789),(1395,8523702366),(1397,391843405828882440),(1398,1098999269787467924),(1399,572024229395554336),(1403,20856405592772658254225414),(1404,4169432579004298559535),(1410,69826370846779),(1411,9003020034148056842388),(1412,2271899778577775274351287710793772),(1415,1148548762098712766),(1416,122060220711062),(1417,108308875436111),(1418,468429891281559557),(1419,9003038047446651535492),(1422,53332622442525),(1423,73752887693693471329730708),(1424,122408425186410819356295234),(1425,119688342092277903713206338),(1426,311992929976338370547801489474),(1427,140202162446514),(1428,508963939276161072),(1430,1148548761964495038),(1433,549710364953614057675222622216),(1434,2576145827059780384436795417837623),(1435,99515802632220),(1437,1008890439305035872),(1438,896315842521899142),(1443,9445881521098660233422),(1444,69826572509246),(1446,468427692124086289),(1447,47830903496711),(1448,57181383442509),(1449,391843405828792327),(1450,59380137951261),(1451,144296838723706290810476723457673614475268),(1452,77380660763244850986803225),(1454,851280947035054242),(1457,131407076188294),(1458,4949465081598428824118705165451415),(1459,62128917299292),(1460,53332622417945),(1463,69826572509278),(1465,508967238012543024),(1466,92369245626500),(1467,508963939276062780),(1470,69521536635570077949935753),(1472,140204444647640),(1475,14647106643980540108804),(1476,1035946675980648582),(1477,7969750132551123632273),(1478,118757524643975),(1479,62129319985231),(1480,680104023852638295),(1481,972865490711117959),(1482,4686017992406793510960),(1483,972895727750684820),(1485,15301812329),(1486,6752080354657738432599),(1487,11275280489),(1488,9003056070092773425261),(1489,100616589467780),(1492,99517077823622),(1494,574473093641755076055350427813),(1497,1121527164602982497),(1500,2150168177918503742550628370685956),(1502,855787295776981137),(1504,1148555360644874430),(1505,508963937061117969),(1506,508963937195335697),(1509,62128917159968),(1510,47832447107091),(1512,125352446664771),(1514,8523374642),(1515,1098999269854691461),(1516,1121517267991543941),(1517,3579060193707361017881),(1518,9002898420463094104198),(1521,123705326993544),(1522,15906472125),(1523,999919528296767623),(1524,66528037576771),(1527,1031427680908943508),(1528,5839020054),(1530,1121530463137759401),(1532,118759403888787),(1533,118757524684948),(1535,1153061708313141438),(1536,1031424932129874068),(1537,30240126771220),(1539,17593863929873),(1541,972895731106570390),(1543,999917878961823879),(1544,761192459732680849),(1545,3579060193705750372372),(1546,9408879927867479834831),(1548,136904768757976),(1551,999917878962176135),(1552,77078245444448234050519202),(1555,972895731106242695),(1559,999917878961578119),(1562,508967238012370989),(1563,1130525566757953671),(1566,69826371084375),(1568,17181909145),(1569,468422194498838549),(1570,8302025743848535490655),(1573,436899746758762513),(1574,10805313560),(1575,103364830945329),(1576,66527634972742),(1578,423386197419933718),(1579,6509797393),(1580,9664471121),(1581,2576128490155799620174094440783916),(1584,549501283926122566),(1585,4169428084752600719385),(1587,15436030057),(1589,61576208130069),(1590,20272877106370138091793196425368715270),(1592,50581092057133),(1593,391858251249369095),(1594,79171347521552),(1597,5192928265382676990855906528378902),(1601,2576128491667288936085707345477676),(1602,124809335308436),(1603,100617461989529),(1604,119305065381912),(1606,1148554810553540823),(1607,17114800343),(1608,1004372544080191591),(1609,572019281996030039),(1611,69826371133527),(1612,140202833797270),(1613,136903760986136),(1615,30830043577577798159613956),(1617,1819483939358957574),(1619,1071983720276615337),(1620,508967238012510256),(1621,1008926177124515936),(1622,262470492037476332790507159556),(1623,572013781216305199),(1626,1121522765952377038),(1627,262472305979671133941301526556),(1628,549710667369995814319500083332),(1631,4686022496006420889679),(1633,69824827506767),(1634,8560329705974398238855),(1636,119687567288493311217205314),(1637,12282380441),(1638,12282405017),(1639,990907379897245829),(1642,391847256133115929),(1643,972880885753053337),(1645,17614218290707897049534109230584750124),(1646,14647106646730057334788),(1647,1035947774888738918),(1648,69825498636350),(1650,10804756496),(1651,141304357847136),(1654,34156176199688194714189870),(1655,4685981960860727042145),(1657,123705326895237),(1660,968378385771577497),(1661,14429905062),(1662,134702926586022),(1666,279808000370424893023302664236),(1668,8523710524),(1671,572019281593294880),(1672,121503618965536),(1675,572019281593335895),(1676,105011884204135),(1677,73752740119740881653301444),(1678,7969714099905612619911),(1679,9003074083391570214949),(1680,53332622925904),(1684,572024229798355023),(1686,21103644603738431038246131261432184836),(1687,69825901322327),(1688,25994340362177373765050388),(1689,468427692728123400),(1690,7248535643),(1691,15089828501747556081668),(1692,7248240693),(1693,2150158270771006118243477641109550),(1694,468422195371114503),(1695,468429893093924934),(1696,8032114009533614246626035360825368),(1698,119860593524904),(1701,50581561843748),(1702,47834259185671),(1704,5192928275054083547768540738609174),(1705,45944494316609227370790936),(1707,140200014921751),(1709,232759024547737345529512894468),(1711,9002826355171669590164),(1713,311994441502579288907440308268),(1715,100066363441206),(1716,104465886945415),(1717,123314344747336098625716290),(1719,490925348289396781),(1720,4685981960860726591535),(1722,8302025743848468381841),(1723,1013428675696337044),(1724,1116993323036344440),(1733,1116971880478351369),(1734,1116976830361927800),(1736,9150598490336890331256),(1738,140204511453359),(1740,118757524570247),(1741,4686022496006420889647),(1743,124807321936022),(1745,140204511797470),(1746,2292169807571370293487072987627524),(1748,468418346409467921),(1749,118757524643952),(1751,574473998380395573308752715798),(1752,9408915964910768808070),(1753,77078245408419437501218966),(1754,1819509227992162308),(1756,1143998428126150782),(1758,797199263834374224),(1762,20937491084450417059085756914458632214),(1763,51682885623830),(1765,468427692258304017),(1766,1076464776828543126),(1767,136354743648361),(1768,1026943868463816800),(1770,9371990951566763212966),(1774,1035927977974374454),(1775,1026904286045216792),(1778,100063679160374),(1780,391830761445163027),(1782,4058752127208975163439),(1784,92365486563353),(1787,508963937866588197),(1788,70126220505421030774726681),(1792,423386197420032007),(1795,544997684701659216),(1797,125908712800453),(1800,1116958681842524181),(1801,1747451636101980164),(1803,51683154124822),(1804,69825095983126),(1805,18135916674773720695455750),(1806,1008890439170834528),(1807,1040432130780577942),(1809,69825297080375),(1810,633902377436618397519471755286),(1811,116011228913830),(1816,824256595256713303),(1817,756683904383131668),(1819,1130537661654302916),(1820,15944596504593),(1822,8818012098225100079126),(1823,9371513475986406916121),(1825,810731505945059460),(1828,122601385541654),(1829,122106193731488467680346156),(1831,1035911484024823841),(1832,53331481591837),(1833,12282282137),(1834,1004372543476129879),(1835,1040435979809603719),(1837,104465885978647),(1840,4169432591651232735311),(1842,1301576577401798660),(1846,11953958589105986699334),(1848,15089733919008555704326),(1851,896276805966422054),(1852,486445941138726917),(1853,139646433435753),(1854,125352446599196),(1855,8121032732),(1857,1035911485299957784),(1859,122602459422742),(1861,38387859393796452441759781),(1863,4058752127208035393543),(1864,33249297426088228964261943),(1866,38387232159450402956697625),(1867,1033125767164584837124),(1869,131407076188334),(1871,1153025970023956587),(1872,7181500513),(1873,125906229543045),(1878,9408884439714182652111),(1879,279807394542320903619929587718),(1880,17593863946245),(1881,8301971678658546483336),(1883,604183958476455248320439894221),(1884,118761014583444),(1889,279807395686100108130711355421),(1890,18777536198221792417160497933645725740),(1898,51133398310982),(1902,2150170653798176453410861072367660),(1903,495453140528062471),(1904,752698978908615518205776330785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc05482330119 0x2a600a88f0811b 0x11d43ed89750fc5 0x98c3128b81141a) (w 0x59e0058167096e 0x1f6200cc0190151 0x12c42ba40a98b2e 0x50c0b341c98aee)) (q (w 0x78417241438016 0x357c6ea80eb01c6 0x257c51781ef801a 0x151a117c00d0e0e) (w 0x16340f782338a6a 0x1cc44ba41ef8b6a 0x90c1fe863d1406 0x212411781ab03de))) (q (q (w 0x24bc23a87d90286 0xae415b878b0152 0x2144426862503c6 0x121441c40a98016) (w 0x59a054c1670152 0x1e22054c0a9091e 0x121442181ef82d6 0x98e05481670076)) (q (w 0x325c2e482330039 0x76054858d0b6a 0x8ce0bd84c31345 0x6ac386801d0f2a) (w 0x98c2cb833b045e 0x2c31280a90076 0x74119878c803b 0x98c2cb870d0286)))) (q (q (q (w 0x11d200ec0a90076 0x98c005892f1bf2 0x50e0f1803b0152 0x98c0f180f90395) (w 0x1cf2054c0a90076 0x18bc00680a9141e 0x2c00e81670286 0x2a62688d20803b)) (q (w 0x33b2007c015001d 0x2fd43bf40158ba2 0x59e27c8caa8287 0xec00e899303c5) (w 0x188c2428142845f 0x9cc5d687068287 0x50a119c20d03b6 0x8bc3c44143845e))) (q (q (w 0x325c38641438286 0x8be0a185a50fbe 0x1a4131c66b0e29 0xae415b81370266) (w 0x50c2ad80f90506 0xe3e00e81e30076 0x276c6ea840902a5 0x84414c820d0c42)) (q (w 0x7414d8009038e 0x11842c9819d0022 0x78c15c853b0286 0x165c6fc870c8013) (w 0x460a1803b03c6 0x1f6c5d989150011 0x3e400e82830022 0x1b3c709400983c6))))) (q (q (q (q (w 0xec00481428023 0x244eb88488013 0x1a0448a81c882a7 0x118400e8283128e) (w 0x78c01d814301f2 0x197421685930a76 0xcec1768630833b 0x18840ce84750cfa)) (q (w 0xe3c0bb800902a6 0x8cc48a8dd48013 0x74141829b0676 0xec0a181e301f2) (w 0x54e31180090a7e 0x7411787610e19 0x123c31b419d8286 0x84c28485b0838f))) (q (q (w 0x54c3ef89b70fb2 0xe3c0a1803b003a 0x12fc1a841538012 0x11d46d185b1099e) (w 0xadc21087610152 0x740f180f90572 0x2401d8143071e 0x2a63ef81530c26)) (q (w 0x183405481c70fb1 0xbfc32b40a982a6 0x2a4247823a838f 0x84617f878a8393) (w 0x7419d84751576 0x6740e481530c1a 0x62054c0090152 0x18ec4ee415389ce)))) (q (q (q (w 0x1dfc17f8657033b 0x165c00485b5003a 0x142c23a41c98152 0x242da801d0392) (w 0x1f62004c0a90b2e 0x2a42cb80091be2 0x54a004c03b071e 0x65c299852d0856)) (q (w 0x242cb87e2803b 0xbf46b786568153 0x78c0548df882a7 0x214201dc1430076) (w 0x11d401d8009136e 0x1c343f1403b8152 0x26004803b0cba 0xee34081950471))) (q (q (w 0x2a054c4211331 0x382c22a414382da 0x2b342fc416d86a6 0x16d42dd8e6c8393) (w 0x1d7c0b5877e83c7 0x275c3ec87e30926 0x70418382ae8427 0x8be0bb85148383)) (q (w 0x8ce31182131701 0x2e2a11dccd70015 0x1d7c39e8b8d1042 0x1f643bf817b02fa) (w 0x84e0bb821313ae 0x1f6214ccc910a39 0x1f8c4eb82131a22 0x1f8c68787d685db)))))) (q (q (q (q (q (w 0xa643f389d70fb2 0x18f400487dd0f3a 0x8cc10982ed0fce 0xd9427142138fc6) (w 0x1f9a14cc7db0467 0xf7425442ed8a02 0x1f8a183c62b1752 0x1d7a19dc7db120e)) (q (w 0xd46005840b113a 0x18ac33a803d0015 0xc2c432438f8c16 0x2c1c22c84ab0cea) (w 0x102c17f875f1042 0x3bc1c78c1f0a0e 0x10b6261843f08f6 0x2c1c22c84ab1171))) (q (q (w 0xe3c216800b1752 0x11ec0778c1f0a0e 0xcdc5ee438f887e 0x257c2f1826c885b) (w 0x10b433c8bdd0686 0x2c1c22c84ab0966 0x141c3ce8ba9060e 0xd441c7843f183e)) (q (w 0x1f6c17f890684db 0x9b431586270016 0x1f9c26182ed0fc6 0x15642df870484db) (w 0x34406c8c730d16 0x200c32d85ff0c7e 0xa0c17f8c710cb2 0x944609875e81a3)))) (q (q (q (w 0x39439e42518196 0x342072c75f18ae 0x5ac072800b0832 0x130c3ef87d30fc6) (w 0x94407242ed8196 0xbb46018c130016 0x19641f689a881cb 0x1f5a176c2ff01a2)) (q (w 0x2fea072c26d01ca 0x18ec19a426d821e 0x714179895f0cb2 0x1cf4038856d0fba) (w 0x2e7c3ed8c570842 0x5ac3af818713da 0x1354068800b04a2 0x130c3f189b5099e))) (q (q (w 0x1e743ef87d30fae 0x1f8a0e2c2130fca 0x1d7c0bd84c31276 0x1f9c07281c5090e) (w 0x7163db800a81cb 0x1dfa128cad115f1 0x208475c40e581ca 0x121c45e88bf184e)) (q (w 0xcea183c43f022a 0x1c6c53c8ea305e6 0xefc146862b0236 0xcd6205800b1106) (w 0x1dfc18f83070ebe 0xc7c19a877e860f 0x13dc27e8d44866b 0xc1c19a875f03d2))))) (q (q (q (q (w 0x26320f4c6cb0fa2 0x8dc38d865b0ade 0x7942b582ff052a 0x22f46cf83d311ca) (w 0x292c6d9800b117e 0x5f439e8ccd021a 0x1f8c33c879d02ee 0x5f63f1893b063e)) (q (w 0xbfc0f2ca790015 0x22fc32c8a7105e6 0x5f430586170c76 0x3646ad846c82fb) (w 0xa0432c82a10bfe 0x43400588bf05fe 0x1d7c0be84cf14d6 0x7a43eb86cb0fa2))) (q (q (w 0x28ec4f687da82fb 0x294c5d48ba30fc6 0x102c00583bf051a 0x1f9436587d102fa) (w 0x185422d417d8426 0x5f43bf41e98c16 0x4d2072c7e701ca 0xd3a0bec06d01ae)) (q (w 0x120c29842379b7a 0x3943ec867f09da 0x14d448c43078fce 0x16742da8ad50fb6) (w 0x2e7c3de85f70fba 0x132c1a9844f08a2 0xcd63f285310a5e 0x3943ec84f50fcd)))) (q (q (q (w 0x9a449b87728677 0x2b243de83350fba 0xd4c2e48b9f010a 0xcec2978677096e) (w 0x1dfc3f3867f0fa6 0x3943ec83070fae 0x1f9c19282130fca 0x19dc2e48236810b)) (q (w 0x146420987e70cfe 0x84c3f28b9f010a 0x1f9c19280e50fb2 0x2a841a988b2846f) (w 0x3943ec867f064a 0x63c3f38237010a 0x2163f180e50fb2 0x1f72072ccb712e9))) (q (q (w 0x8de3f180851692 0x29dc26e830f06c5 0x30f446188cb1222 0x2a9433443078c7a) (w 0xcd603680690732 0x20842438189172d 0x242808cb48677 0xe3e55486dc86a3)) (q (w 0x51211ac4d50469 0x13dc06143d396ea 0xa4400540c38776 0xfb655485048523) (w 0x3472216c60b14d9 0x1d7c41084910222 0x39c16544518fa2 0xbdc39142cb8922))))))) (q (q (q (q (q (q (w 0x18f449e8a030b6e 0x136c53b83ae88b7 0x21bc36a87210ba6 0x1a44360845b0366) (w 0x24f407b80f31a6e 0x25c0c1445b8c7a 0x1b4c21280290d6a 0x11a453b85f90742)) (q (w 0x1c842e98acd09b6 0x11d6036863d07fa 0x221423485c31905 0x12a610586ed0622) (w 0xbdc37982851d5d 0x1b409c84750952 0xff42c8893d08b6 0x3dc07980f90c7a))) (q (q (w 0x220c005845b01ae 0x3bc07c87d1063a 0xff42c887df0fa6 0x3ce10987e5010a) (w 0x170c2388aa51a59 0x7262e981c888b7 0xbdc1428abb0ddd 0x54223ac63d127a)) (q (w 0xa1c06780b91322 0x1a2c35784db08c6 0x11d436886d51056 0x24f422d83990392) (w 0xff45f880690c7a 0x162474a40b98b22 0x10741d2415186fa 0xbfc11d44a98192)))) (q (q (q (w 0x20dc33f82048957 0x6d60da800a840b 0x2a157c2af0015 0xac400542b38566) (w 0xc16182800a8563 0x2a074c0e90015 0x37c00542ad855a 0x38e071800a81bf)) (q (w 0x2a075c0eb0015 0x18ac00544b18c4a 0x12ee314800a8967 0x2a0ddc1bb0015) (w 0xa6c184428d851a 0xa9e153800a8613 0x2a147c28f0015 0xa6c06341bd837a))) (q (q (w 0xbbe177800a818f 0x2a273c9650015 0x28cc00544f7945e 0x13f614d8a6289f3) (w 0x2a28cc9e90015 0x206400545219106 0x14be59b800a8a5b 0x2a298ca0f0015)) (q (w 0x27d40054533919e 0x15ae5f7800a8a93 0x2a2b6cbdd0015 0x1ee40054593933e) (w 0x1676600800a8b2f 0x2a2d8c7a30015 0x4fc00544338866 0x16de5fc800a827f))))) (q (q (q (q (w 0x2a312cb3d0015 0x28940054629925e 0x18be667800a8c57 0x2a318c9ed0015) (w 0x2534005466b96ba 0x1abe3fc800a8d0f 0x390a11ec23d0015 0xc0c00546cb8536)) (q (w 0x1b3e4f0800a8607 0x2a055c0ab0015 0xefc00546dd8f52 0xb6616c800a877f) (w 0x2a01ac29b0069 0xa6c076435f86be 0xa6e751800a81db 0x2a00bc0170015))) (q (q (w 0x1f2c005427f84fe 0xd5e1ab800a8e0f 0x2a386c94b0015 0x321c005402f805e) (w 0x16602c800a8e1f 0x2a122c2450015 0x4ec00540c5818a 0x206040800a8277)) (q (w 0x1a7a005c1c10015 0x30a0e0cae5016e 0x1c0c6da40c38916 0x22141fc88ac8d3f) (w 0xc4a38ac63d0cc6 0x57c09b431380de 0xc7c33f850e82bf 0xccc15a44f189e2)))) (q (q (q (w 0x1e22199c14505ae 0x329c41d850f8786 0x20f42e48817107e 0x1c6e3eb88430b96) (w 0x34d416d8acd1a75 0x232c6848cbf0bee 0x1c8e31e8a771186 0x2824070804f0e55)) (q (w 0x43418d8d7702ea 0x230c18584cf0922 0x20e447d871b1196 0x13340518256809f) (w 0x6426582cb003a 0xd2c1a7888b0462 0x124418f867f09e2 0x740278846803b))) (q (q (w 0x763d7883911f6 0x25cc421803b108d 0x188441d8009107a 0x21143eb8681092a) (w 0x116200ec839003a 0x1244220827f03ea 0x110c5c9872a8077 0x23ec22b845906e6)) (q (w 0x13e31384910a0e 0x196c31f85bb0d3d 0x13c25b8c710cb2 0x14fc111801907d6) (w 0x32c2488817107e 0x200c141829f004a 0x13e283801d100a 0x32c24881a11075)))))) (q (q (q (q (q (w 0x141c00e88051006 0x13e3b4804f0147 0x10a404d82750055 0x2ac26580831c16) (w 0x1cac040852d0866 0x2f8c0a28b930276 0x12cc074823b013e 0x141c47d87af009e)) (q (w 0x28a015c7690922 0x132413f803b0c4e 0x1da400e88050056 0x130c068402b8a0e) (w 0x1354176850c8077 0x130c32c85a90076 0xee17f82b9056e 0x13e324828f0c3d))) (q (q (w 0xa9c22e83e30aad 0x266a040c36f0c3a 0x3346f4408381ce 0x215c4ba88668137) (w 0x36bc23840a390d6 0x3e439c865f18aa 0x34664b83068157 0x4ee338833d0cf1)) (q (w 0x13b441b83d702c1 0x1454211874683eb 0x2112111c1770322 0x326c31a423193ae) (w 0x95e2218b168477 0x326a13ac6111995 0x20ea13fc845024e 0x211c13f89ab0f56)))) (q (q (q (w 0x10842c3823b0cfa 0x20f409382751086 0x211411888390012 0x136462d8b488477) (w 0x2dbc2de85bb09a6 0x211c2108587156a 0x20fc4a3867d1086 0x20141188839102e)) (q (w 0x2114004883d0476 0x9d662088448477 0x9d433e8cef108d 0x20ec42185b50afe) (w 0x20e4004883d0476 0x8c63eb88450462 0x304441d8725113d 0x196c3a3883d0b6a))) (q (q (w 0x20e42618c57109e 0x200c3c480cb0056 0x205c3d782f3013e 0x245a11dc231024e) (w 0x1e22127c24f04a6 0x20e43a3827598ae 0xd2c1a3867f04fa 0x211c19288430476)) (q (w 0x19042da81988477 0x9fe32c8c710cb6 0xd1c33f8309027d 0x83410b8273069e) (w 0x164442383250476 0x8ee3eb82311086 0xacc0408be50d5d 0x20625d81bd09f2))))) (q (q (q (q (w 0x1d1c0c482751071 0x20444f8c110282 0x1f5c2b584330ca2 0x102c3c4408181d2) (w 0x155c120803e84eb 0x180432b41c38386 0xbfc3c142418542 0x110c220800e854f)) (q (w 0x250c48d88ae801f 0x35c26b80f91482 0xbb634686428597 0x19ca18dc3290ce5) (w 0x1264290433d8632 0xe0c4e2846a87af 0x2002219c4d50b9a 0x135c0ac446b89ae))) (q (q (w 0xa6c5d1852082b3 0xb663ce828d05b2 0xb643e88b350fc5 0x214684863d0cb2) (w 0x12563ed87d30fbe 0x43c19d8c2f1149 0x1dfa19dc48309de 0x307c31282831322)) (q (w 0x120c21f879d13ee 0x1d7c2d587d109de 0x1c2c0d044cd8676 0x116425986270fb6) (w 0x120c21f8353099a 0xa62266c7e3173e 0xa6622c84570c4e 0x1f1404c85e90bb1)))) (q (q (q (w 0x65c11b865d0616 0x10a4275879d010a 0xdcc5e1873d046f 0x25d43ed844906ca) (w 0x2e7c14c84b7010a 0x1f743f1833b0ebe 0x10fc24184cd0f76 0x38cc0bc877e8893)) (q (w 0xb401944d58e7a 0x23f421482370132 0x1d7c065818f09aa 0x10fc24187bb0676) (w 0x1f12016c449099a 0x4d43e880ef063a 0x14ac019806515d6 0x1f5c0c684f30132))) (q (q (w 0xce0658429005a 0x39c03980950119 0xcc3af82b50326 0xce21483b10f3a) (w 0xf4a039c1930296 0x64c019807300f2 0xda402688248067 0x54418385d30142)) (q (w 0x16ec3ed82d90fa2 0x1f8c4aa822d05fe 0x21431e892d1212 0x6346ba84b71592) (w 0x1f7c019875f0efe 0xb43eb85070fa6 0x38e407987e28067 0x1f5c039c73d0a0e)))))))) (q (q (q (q (q (q (q (w 0x12aa03cc77f005a 0xc74199408d85e6 0x2cd404187d116ea 0x2344848d09096e) (w 0x6543f183c30fb6 0x1dfc03c875f010a 0x1f5c3e9879d0fbe 0xce5cf8033005a)) (q (w 0x28432f8a91193d 0xb643e88307115e 0x3ac181837d11d2 0x1b403480b908b6) (w 0x1f4c3ef80f3026a 0xff401983530a0e 0x18f45cf87e30392 0x104c01687d7010a))) (q (q (w 0x300c3bf40798196 0x1e43af845101d2 0xcc007842f032e 0x16d428540798196) (w 0xc0c22a86270fb6 0x2143f1803306a6 0x1f6a041c07907aa 0x2341e182a51a3e)) (q (w 0x1f7c0ca80e90efe 0x32c04287e30fa6 0x183c03c83d907aa 0x2222041c0830c32) (w 0x10ac041875f01e6 0x1f8c28380cb00f2 0x1d7203cc02d0fae 0x116430686270b3e)))) (q (q (q (w 0xaa400783770fba 0x115c1b283d5073a 0x104c042865d00f2 0x1f8c01983530c5a) (w 0x3e01687d7173e 0x16d44c285c90e45 0x183431387db0b3e 0x1f7c14c84590fba)) (q (w 0x1e63f1862d0fa6 0x1f6c041c3c30efd 0x115c03c84411c16 0xcc1a987d30fbe) (w 0x2140168b9f0fc6 0x1f4c3ef808280f3 0x3112041c7e3010a 0x3cc039846d032e))) (q (q (w 0x145c01a408d8a0e 0x1dfc046875f01d2 0xdbc0b684350c32 0xed404187db0c4e) (w 0x1f5c3f1803306a6 0x1e4042800f005a 0x3c0ca84e8806b 0x1e601980350032)) (q (w 0x1d7c039819709d1 0xb43eb800f00f2 0x1dfc01980350032 0x107419a8136801f) (w 0x1ae452685fb0306 0x1b2411285bd0602 0x174c05081d5104a 0xb740a883fd060e))))) (q (q (q (q (w 0x1f4c3ef87e301f2 0xb43eb87d10a0e 0x3c248875f010a 0x316c11684c68067) (w 0x170c4fc84db09ba 0x2e7c019837f0eb6 0x141c3e987df0fa2 0x1f5c00784910ebe)) (q (w 0x2ef2019c085005a 0xbfc25982d90a32 0xcc18e877f00e6 0x3c248875f0f3a) (w 0xce179802d0fae 0x1bc423680f90621 0xd6486880f086e 0xd40798e1706c5))) (q (q (w 0x1f7c3e980851186 0x1f8a039c37d06f2 0xf44039871106c6 0xcc684863d0cb2) (w 0x141c248875f010a 0x3c1bc87df0fa6 0x1252039c02d0fae 0xcc3f184751576)) (q (w 0x1f4c248875f010a 0x3c01687d706fe 0xe6406a813480f3 0x164455d81c9092a) (w 0x32dc23484910ebe 0xde43ef87210e22 0x18f432c83d10a0e 0x3c04280331a12)))) (q (q (q (w 0x1f8c3e9802d0fae 0x1252039c07900e6 0x2aec2378cb7089a 0x1f4c3ef80f307fa) (w 0xf44248875f0a0e 0xcc32c8ed51a12 0x1f5c00780850c7a 0x1cc3f18079805a)) (q (w 0x1b541bf847480e7 0x16f42e98079092a 0x137438187e31576 0x1cc44286630e22) (w 0xcc684865907a2 0x12443af80850c7a 0x1f7c01687d7001e 0x26d43f1400f8fa6))) (q (q (w 0x3c3ec808509ae 0x93c331402d8efe 0x1f644cb80848067 0x3a41364073801e) (w 0x1cc01687d7090e 0x1414545868a805b 0x1f4462d8a9307c2 0x1d142c98b23045a)) (q (w 0x2a64728892d0cb2 0x1f7c261817b16d2 0x21431e865d0fa6 0x1cc00787d90efe) (w 0x1f92007c02d0ebe 0x2cca007c00f0426 0x1084703402d884a 0x7241a0887680e7)))))) (q (q (q (q (q (w 0xe40ba40798b96 0x245c024845e8107 0x17fc6488718810b 0x8b4471408d8b96) (w 0x266139800e812b 0x337a05cca1b1089 0x1042079c7d50012 0x10e4514416d8b92)) (q (w 0x16e0c2805a831b 0x20ca019c30f0065 0x616007807b00ea 0x3a0c9c3c30eb1) (w 0x13741fb41d58b3a 0x3a109c3f10baa 0x170c59041b98372 0x9ce4be8658846f))) (q (q (w 0x3a14cc687001d 0x250434c41df83be 0x56c113819885b3 0xcc401892301b2) (w 0xbfc31e89091082 0x3c407a868481b3 0xc3c4208e4a81e3 0xc0e69c86d482b7)) (q (w 0xc1e2ba8db10aed 0x3a199c4271895 0x2a0c1ff407f80fe 0x4e40998e5100da) (w 0xcee653800e866b 0x3a09fc13f001d 0x80c00741bb8376 0x6d60da800e8407)))) (q (q (q (w 0x5241a9c077001d 0x166400743698226 0xda60c3836887a3 0x3a0f0c1e1001d) (w 0xa4415941bd837a 0x1dc17240df81be 0x19e21ecca0907a7 0x7ec00743f796c6)) (q (w 0x76e0ed800e83f7 0x104630586170561 0xc6410f8a370691 0x109e4d5800e8633) (w 0x12442db802f07a5 0x3a017c00f17c6 0x106476143d391aa 0x4fa20cc4c30cb6))) (q (q (w 0x19ac007402f805e 0x172c1be83a6827f 0xbe074802e874f 0x6e33e801b1781) (w 0x43c3e1844707b1 0xf662468009030e 0x24087847d0f85 0x8c2214c43f091a)) (q (w 0x1dc6cc43d987b2 0x124c07080e705ca 0x192c5c9873e885f 0x10d62498127189a) (w 0x10bc21a84d707b1 0x200a1eccb6f0c5a 0xf64007427384e6 0x1e3c175802e87b3))))) (q (q (q (q (w 0x3ca217c00907b2 0x275c42540f39d6e 0xf6600483d9085e 0x36ac3a989b30f29) (w 0x10a411884d70926 0x1e82214c3d90c5a 0xf661ec8429024e 0x124c5c0897f0295)) (q (w 0x10a60c383d90c46 0x1f438f8db90579 0x2e04007842900ee 0x1de1ec86230926) (w 0x2c120ffc1ff001d 0x13fc0b342bd85b6 0x816245820482cf 0x3a5a16dc5bb1569))) (q (q (w 0x10a604283d9804a 0x21a2217c0091079 0x3a21ac5870b22 0x1fc0a0443991ba) (w 0x10e614684388883 0x3a223c8f5001d 0x77400744498e1a 0x11366b4800e83bb)) (q (w 0x11462df80c91151 0x21ec43084e310d5 0x116e35c818288ab 0x312236c7110939) (w 0x13bc0b340c58966 0x11be0048cb482cf 0x2a23ec57f1cc1 0x122c0fa400b8976)))) (q (q (q (w 0x1236006878683eb 0x37b224ac5a51ac5 0x242a2449d8bae 0x131e2d18b088957) (w 0x52009c4870025 0x16042b940158ba6 0x1661a18058899b 0x3ca109c3830425)) (q (w 0x16ec2f840f38c4e 0xb0e2c482c28707 0x104226ac58f118d 0x185c30584e70556) (w 0x9de13b800e8557 0x3a13cc279001d 0x9f400741b7836e 0x138e2ca800e84fb))) (q (q (w 0x3a0fbc1f7001d 0x1ec007407d80fa 0x1d603a800e80f7 0x3a0f9c1f3001d) (w 0x76400741d783ae 0x6fe0df800e83b3 0x3a0fcc1f9001d 0x7f400741ed83da)) (q (w 0x3e100800e83fb 0x1552100c5011621 0x15da273c4bb037a 0x77c16b44e983be) (w 0x13c6313855689d7 0x133421b84fb0e59 0x1336554837d0df2 0x1a3471183f50069))))))) (q (q (q (q (q (q (w 0x33842528c971286 0x60a01ac63d09ae 0x5f464f43f58d6a 0x22f2279c04d06fa) (w 0x1dc3b7450b83be 0x77c50f450d8012 0x20f42c388428a2f 0x6a228cc8450012)) (q (w 0x164442141a9887e 0xdbc31381a90a32 0x25c3ca45198996 0x14ec2aa84e70356) (w 0x16242c888670eea 0x189c2be849106de 0x124470887768a43 0x189c29d8555037a))) (q (q (w 0x123c290857d06de 0x24cc02f87a68a57 0x235a193c4e9064e 0xec419388130a56) (w 0x171426581a91376 0x153c2aa81bd0356 0xdbc313857d0a76 0x21e2295c521091e)) (q (w 0x123c290852b086a 0x21f42e4833c8a43 0xcf63e488cd15aa 0x14ae29a8613108a) (w 0x21a433f88cd10f9 0x362c4e745458a6a 0xcf22b9c7550ad7 0x184c29a81b90a8a)))) (q (q (q (w 0xed41d881a70aa6 0x6a442288690a42 0x21e4265836f0c4e 0x2aca19ec48f07ce) (w 0x2243cb87551b16 0x148464280cb0a56 0x189c0d484910eee 0x123c43c84cb06de)) (q (w 0x7dc0dc8a5c8113 0x21a43e4808909e2 0xcf424783e706de 0x5c422184448113) (w 0xc2404882e705ca 0x189c1b784cb1d66 0xc5c1a3808b07b6 0x6940fb81f90372))) (q (q (w 0x146c19e87c909e2 0xdbc31383e70a4e 0x23320fcc48f0112 0x19fc43e81f90a6a) (w 0x6a442288690112 0x21e4265836f0c4e 0x39540b84089891e 0x1f243da831710fa)) (q (w 0x110c22e80bd0176 0x1d42e282e510f2 0x10ac05883e900f6 0x6a4422819704fa) (w 0x123c265836f0c4e 0x24c03a8eb28177 0x38c04c808b05ca 0x13e4005829b013e))))) (q (q (q (q (w 0x6f42ab861b09ee 0xdbc26583e90112 0x2e24787c90c4e 0xed40058d910ae5) (w 0xdf424887770a42 0x189c0d4884510d2 0x123c43c84cb06de 0x21a41be85728017)) (q (w 0x21e400585390176 0x189c0d488450a42 0x12443bb84cb06de 0x39b2005c48f10d2) (w 0x1a4c38286fb082e 0x22603680690a0a 0x22e0ee8d7905ad 0xa3c1628a811509))) (q (q (w 0x384446b40938502 0x17140d583271026 0x138c0d384e70aaa 0x189c0d487c90762) (w 0x12443bb84cb06de 0x2c29d83b5091e 0xd1c29383488017 0x25b42af897a8177)) (q (w 0x154205ec60301f2 0x7e6313853b09c6 0xb92173c07d19e5 0x52653981490222) (w 0xb920f5c10703d5 0xb92184c14906a6 0xc220a4c1490a22 0x186c502430985ce)))) (q (q (q (w 0x3bc16b82d50616 0x6ca19ec1df153e 0xa1443782a1004a 0xd2635e86cd05ee) (w 0x7ea1b7c1bf03f9 0x132400c43b5836e 0x77409182d687b7 0xf9e07082e48247)) (q (w 0x11e023804b0269 0x2dda1f4c31f069d 0x10ae42488511ba2 0x16b2082c10b0209) (w 0x77445e410b80fa 0x32c0d041118222 0x6fc2b744439006 0x110a222c4e30a76))) (q (q (w 0x201c22288491ba2 0xf040a38767022a 0x51e42882ff1c3a 0x1b2a1ebc31f07ad) (w 0xdcc4e0444397ae 0x236046860888bb 0x11fa28dc3530641 0xdcc17740838106)) (q (w 0xa440de82b285df 0x3a290c4b30a5a 0xd7616b82d506ba 0xa4c16b81d7043d) (w 0xb920ebc81d0652 0x22fc45e829503ba 0x149e0de870e8653 0xdf41618e911195)))))) (q (q (q (q (q (w 0x1dc42988071082 0x7b44ac42c3805e 0x504313806503e6 0x7743d68e1d1092) (w 0x4346cf82d7039a 0x214c1be8187063a 0x214c2c482c300ee 0x6fc0ff41ed80ee)) (q (w 0xb0e0ef8e5283e7 0x1e2a295c1ed1096 0x14ac403884d01b2 0x176a06cc02f0a7e) (w 0x18f42df85b51906 0x342229ac6d70e5a 0x212442685350422 0x18f4019884101b2))) (q (q (w 0x14ac40381ed1036 0x2a8c0d88adc83db 0x180c2388b870b1e 0x7b466184dd07e6) (w 0x364424884d0da2 0x18f401982831082 0x214c29588071036 0x21463640d980ee)) (q (w 0xc3417b84dd1522 0x206c14180d91c46 0x14ac403863d109a 0x138c42440d9805e) (w 0x91c42885f70b6a 0x212a0d8c57d04a6 0x92c2be81b11472 0x162451c41b184a6)))) (q (q (q (w 0x92c425807710a6 0xdc2a741ed84a6 0x9f403f80b10aa2 0x1d2429d86270322) (w 0x16d420984251092 0x16442fb85f90b66 0x94c0d881ed10a2 0xde03b8853048e)) (q (w 0x22f2058c5cf10a1 0x2c451c81cd1722 0x214c2c480d910aa 0x245a058c84b00ee) (w 0x6c6425802f039e 0xdc0d880b1100d 0x6c614a88be8163 0xb9413b807d0769))) (q (q (w 0x186c30e82950336 0x145c08881df0c22 0x32c601878a8337 0x164442d41ed8282) (w 0x3bc0f6807f0e92 0x201c48b845f030e 0xdc05888510336 0x214c3d98243005e)) (q (w 0xde06c885500ee 0x9e014802711ad 0x30d42fa8ac11d5d 0x327c39389170bbe) (w 0xde41bf80270d12 0x109451880b30746 0x1fc3b387490b22 0x206c032835300fa))))) (q (q (q (q (w 0x21442ad8037109a 0x214c01780d90506 0x61c0f640b180ee 0x2c401780b381de) (w 0xa5636686aa84a7 0xed62da877b1a72 0xed442484e303e5 0x21340c381ed1676)) (q (w 0x94c162802f10a2 0xbc06c8283006e 0x2cc4bd41ed8162 0xbc05881ed039a) (w 0x2ce17b86ac8163 0x85c30b861b080d 0x145c08881df041a 0x201c0cdc31f0336))) (q (q (w 0x215423087b30162 0x3a1c3c940b181b2 0x22f4077837d1c7a 0x212c06c8855063e) (w 0x318466d41ed8162 0x19dc673815303e7 0x10dc2e484cf07f2 0x28a474884710346)) (q (w 0x213440d82c50616 0xbc14180d910aa 0x85e058884b06fa 0x2d443898c710691) (w 0x18fc59284e10792 0x213440d84650c12 0xdf4017803701b2 0x3aba129c0b11096)))) (q (q (q (w 0x31842928d0505ee 0x21fc2ff843702a6 0x213440d85cd04a6 0x212c1be802f006e) (w 0x744141855d0162 0x214407d802f1096 0x7b440380b1042e 0x8442ac4253839a)) (q (w 0x229c2b185fd02a6 0xdf410b80fb04a6 0x7b4403828303a2 0x2c4425802f1036) (w 0x1dc4298589039a 0x6c20f6c0b11096 0x2b042ac4107820e 0x206c48b8bcd1a9a))) (q (q (w 0x1eb401b80d9109a 0xbc2fe893d0c0a 0x16241be85670c06 0x212c03b885303da) (w 0x247c40340378162 0x28a426780ef006e 0x159c2e4860310fe 0x7b406c88551472)) (q (w 0xdf403b88530b12 0xde42880b11096 0x7fa058cb870be5 0x168476e40d986ba) (w 0x27c433188a71186 0x1e2a0d8c63d0a6e 0xc7c09141ed9326 0x87c0da82028423))))))))) (q (q (q (q (q (q (q (q (w 0x25ea029c1d900a6 0xb940e6810b01de 0x76624383c103f6 0x85e27688f90e85) (w 0x2582129c1970285 0x642f1821f0372 0x79c33b860b0c92 0xd7629d800d0cea)) (q (w 0x22c419182ab0275 0x85c47c84090c4a 0x13b421f848313ee 0x19dc20482168557) (w 0x13b421f848313ee 0xb9c0838148842f 0x52618f8491032a 0xf6a191c27d069d))) (q (q (w 0xf06312845907ba 0xf6e3de864f0031 0x101e28b861713b9 0x7d410280c30031) (w 0x1dbc4c9878e8187 0x14e02981fc83eb 0x12440ca81eb0611 0x2bc11f80a683d7)) (q (w 0x172420788b704d2 0xd4c03e82e4814f 0x77403a81fa815f 0x8fe01b8838840b) (w 0x166a184c22507f5 0xd4e0fd800f037a 0x185461b8b6308f1 0x148a1fdc6750cee)))) (q (q (q (w 0x26416c44658bfa 0xb661a3826904ee 0x11e6192850107f5 0x19d41a6864907a5) (w 0xf4e0358a30869b 0x2646548941148d 0x13761a3826904ee 0x29f4010801f11ad)) (q (w 0x194c76244e1804e 0xe3a276c4b9097e 0x10cc15483a30192 0x4ca1c7c37d0842) (w 0xae415b83c7878e 0x2b60568d528a57 0x31c432c84650ddd 0x396c09944658506))) (q (q (w 0xbf40cc45358542 0x151640188d70166 0x13022a9c5b50c65 0x8fc3b544c182f6) (w 0x28ac02f80d88aaf 0x14ec27189d9060e 0x10846d240d983be 0x156615c82b709c2)) (q (w 0x18a2b1c5910ee9 0xe340f08075023e 0x77c67c819a80c7 0x924137456f863e) (w 0x16d4594877b0bea 0x1bfc370838706da 0x108438287030dee 0xdfe1bf80668aef))))) (q (q (q (q (w 0x160636280050d15 0x164e34d8cc91261 0x8a40d98d411651 0x235c40180b30d82) (w 0xec24480ff0d22 0x9441da854481ff 0x2e1c002845f01b6 0xd72244c6a10d8a)) (q (w 0x16563de835d89c6 0x178c0ed83311425 0x16661ef8be48663 0x8341968dcd1841) (w 0x19e474d82cc865b 0x185c19682d705a6 0x16761848ac0865b 0x185c45e861d033d))) (q (q (w 0x19520cfcb270242 0xb1a2cfc827196e 0x195205ac28b016a 0x1db2116c659045a) (w 0x307c1fb428b805e 0xfde243843f0d3a 0xfec23d80ef0079 0x108433d403d887e)) (q (w 0x1d403d82e48b53 0x1454261879480eb 0x2bb41b2895a8b5b 0x17162da80888b6f) (w 0x175e030805d0901 0xe42224c4490931 0x1766243869d06d2 0x13b640180b309d9)))) (q (q (q (w 0x15a430485370ed9 0x24f427680cb0382 0x11844ad86eb06ca 0x108427082830eca) (w 0x5d20e0c4c3096e 0xe4402f81c1045e 0x10843b783770072 0x9fc25b8aec845f)) (q (w 0x248c31383730196 0xed42ce876d0a8a 0x25ec22f82e5039e 0x3bc08f85db8232) (w 0x1084192822f0402 0x1dbc3b8828309c2 0x17643b187750ed6 0x4ea117cc670cba))) (q (q (w 0x2bc1b2814b03d2 0x102415a810912b6 0x1a741b4847b06ee 0x20444038763090e) (w 0x2c1a084c00d087e 0x117c18583f70c16 0xda423d82b501de 0x341dd843f090e)) (q (w 0x5dc17984dc8277 0x1bac0e085150cb2 0x34192842106ee 0x80407785da8383) (w 0x138421086950382 0x1dd43b5876f0ee2 0x8bc08482830276 0x426633843f0cba)))))) (q (q (q (q (q (w 0x19fc061803d0ec5 0x12ba061c1090906 0x30c108843f0722 0xb4c1c98d1a8213) (w 0x19e41b2860b0c2e 0x10fc1bb840912b6 0x42425783bb0762 0x1dd418f843f0ed6)) (q (w 0x42663380c304ca 0xc7c084867f042d 0xc944ab40c38186 0x42600682770132) (w 0xe44030805506a5 0x175c028835280ab 0xa2a030c0550902 0xbcc0d581bd1226))) (q (q (w 0x12cc14886dd0566 0xc9405386788277 0x315c1a1873500f6 0xd5c1568759168e) (w 0xd7c09d82e50376 0x10fc316810900c2 0x1dac210876f18ce 0x5b203dc02f0eea)) (q (w 0x9a413e8ca90862 0x17402b805106a6 0x10fc316838b0902 0x18c4145405198ce) (w 0x28fc3ac84e50986 0x1441af813b05ca 0xbc3ba876b00f6 0xaaa02bcc670186)))) (q (q (q (w 0xf5a02ec00d0cfe 0x1ee146813f03ca 0x15e061805d00ad 0x30e403840b0f05) (w 0x264c3c58dcb0e6d 0xc940ba818b0186 0xddc01c839100be 0x32c272405f98ce)) (q (w 0x1e342a282e5096e 0x167408c811f08ca 0x1e440e78421076a 0x7d422f897b0f16) (w 0x3bc0be80c31326 0x10fc32e805f0902 0xadc6338057024e 0x4ee205879480bf))) (q (q (w 0x15c02f816d90a2 0x5a4276893a80bf 0xe8c2fd812d0256 0x120437a837703c6) (w 0x108421f80ef01e2 0x74434940f189c2 0x12fc25c83af0aee 0x151449180cf04fe)) (q (w 0x25ec12883b50b3a 0xa0c32e81cb08be 0x7d2095c4e10842 0x1184750812b01e2) (w 0xadc6338057024e 0x30c4c9878b07d6 0x15c0b6805f00ae 0xfec01e88ba80bf))))) (q (q (q (q (w 0x197402f84830cfe 0x3419682d2807b 0xf601e831f0242 0x6ac0de89131091) (w 0xa4436e82b305e6 0x166a02fc4b301c6 0x7f42d98031034a 0x172413085f503f6)) (q (w 0xd5c27c809f0cf2 0xb9407581bb055a 0x15403084810232 0x319c21f862d0212) (w 0xc600683250966 0x12cc1bb86250b6d 0x365404f4055801a 0x3ac0dd854906ae))) (q (q (w 0x154240811905ca 0x10840188051147e 0xf402e8c67087e 0x1d402c4051801a) (w 0x6ec3a482ad0a62 0xb94209842501d6 0x18b408480610062 0xc6006805d087e)) (q (w 0x15b41b982f30855 0xb9431780eb06ca 0x17c0188695147e 0x12cc633843f00a2) (w 0x1ea018c03d00ba 0x25bc2364051801a 0xfbc4d3827d0316 0x2da472885ad0ea6)))) (q (q (q (w 0xc943ca817b18ae 0x1184018886d10a2 0xadc02e80570cba 0xc601e84b300a2) (w 0x156201ec17f180d 0x1465498917010a 0x24e43c182a716a9 0xd140f3801880ab)) (q (w 0x117c0ec83710616 0x145425b87c108ae 0x305414b8c5900aa 0x111421f847b01de) (w 0x1f40a5819102ee 0x121c018848d01ce 0x1540a3878a80ab 0x121c14b848d00fa))) (q (q (w 0x1d8a02ac031087e 0x16602a80578186 0x17740d380c70969 0x16d43b684e30a76) (w 0x113c1ba40618b66 0x111429d86270a9e 0x16d4030876d09c6 0x108421f82bf0b66)) (q (w 0xb8c2aa4061801a 0x1ee2718e0b0ad2 0x209c36d8ee11261 0x93c24a86cd07f2) (w 0x16d45948d390bea 0xf8c03d40c38842 0x1db403dc4e3034e 0x191c49e80190186))))))) (q (q (q (q (q (q (w 0x18430586130c76 0xc4750855b0cba 0x73420240618eea 0x3bc22f897b0616) (w 0x10fc2f083890902 0x3d40e5826e818f 0x16741a486ef0db6 0x16d42e485f9048e)) (q (w 0x197415f86790b7a 0x14418584210506 0x30c03d878c81e3 0x18ec323893d0032) (w 0x1974078860b0c26 0xc42ad80c71d42 0x31c030813b0816 0x15401882b700b2))) (q (q (w 0x201c0f6876a80b3 0x123202ac05500b2 0x264c73f4059890e 0x111402c85631bca) (w 0x15601880551736 0xa1c1e484bd0b89 0x264409a89890482 0x1d8c3c182a701aa)) (q (w 0xadc23088110ea2 0x27dc1bb8c9901de 0x14a202cc89d00aa 0x182c2658b6507aa) (w 0xc2c33f867507b6 0x1eec4fb805908be 0x3bc018843f0906 0x16600680551932)))) (q (q (q (w 0x111400c80bf05c9 0x1eec02c8b9b0a32 0x118402a848311f2 0x1560068031087e) (w 0x7ea02cc5050741 0xc7c0cf406180ca 0x137202ac0550062 0x5dc1928331013e)) (q (w 0x1d6426180ad0a2a 0x15401787750842 0xbc3b5800d0062 0x2c4c4d3406580aa) (w 0x14545e5849b038a 0x27a03dc4211262 0x5fc26e87370662 0x5bc750807b02ee))) (q (q (w 0xadc32e84610842 0xc419c832500aa 0xd1a03dc00d087e 0x9f40c58331013e) (w 0xb205fc00d064a 0x1e2c3a4806f02f2 0x2fc032843f00f6 0x1e52016c03100aa)) (q (w 0x1d4c428806598ae 0x15401880bf005a 0xb940758448805b 0x77c21c83bd0e0e) (w 0x1eec1e0407b8966 0x10fc24188f913ee 0x3312061c00d0966 0x177414882e503c2))))) (q (q (q (q (w 0x3ab42aa8e0b0c8e 0x2e6c22281bd0a76 0x1ec061802d0afa 0x10fc01880550966) (w 0xc6541897a805b 0xf8402ac88112d5 0x30e313845c80f7 0xb92063c2510529)) (q (w 0x140401640f581ce 0x121c07483dc805b 0x15ea084c4b3087e 0x240430d8481081a) (w 0xe2408a81df13d6 0x48e18e81228257 0x244418685cb00a1 0x5a60ef8cfa828f))) (q (q (w 0x5b636580ed1711 0x1e5a0c8ca8312a5 0x13fc0b2419f8986 0x1e6c5ec816c82cb) (w 0x5b6004843f090a 0x16ac40941a7896e 0x74622184588383 0x1db20ecc2cf1ba9)) (q (w 0x103c33b41e783e2 0xdec1c0869683d3 0xa6014836c8403 0x69c108c19f10a5) (w 0xce422282e4842f 0x35c151422f887e 0x26f2128c36d0052 0x3b423f8cb91156)))) (q (q (q (w 0x12dc5eb845903a2 0x85c241843f0a0e 0x1cbc42f40ed801a 0x1e5c31e80ed0c4e) (w 0x3b643c821709de 0xe24172825b06dd 0x13a406083bd0aea 0x21f2060c53b03be)) (q (w 0x77c5be40ed81da 0x138c060425b877a 0x12dc24188b28183 0x3b60d380ed042e) (w 0xb9c1f341a7972e 0x122c0d3848b06d2 0x1dc0768211032a 0xd041e640ed81da))) (q (q (w 0x24ea0d3c30f049a 0x1e5c43c817b01da 0x1e5a108c8530eee 0x98614182179322) (w 0x99617b82fd0da1 0x70213fc04d0745 0xbfc3bb80d51006 0x96a0e0c7970422)) (q (w 0x120c21f80750236 0x846006821e8237 0x27a10fc00d062d 0x3450e409f801a) (w 0xa5600683b884b7 0x387a14bc00d1841 0x341ba42ab801a 0x9660068258856b)))))) (q (q (q (q (q (w 0x298215fc00d0a39 0x3429842cf801a 0x50e006814285c7 0x6a18bc00d0635) (w 0x3409e401b801a 0xc660068318827b 0xc9a0cdc00d0335 0x3416c431b801a)) (q (w 0xc9e006834c85b3 0x14a049c00d0125 0x341294053801a 0x4fe006813e84a7) (w 0x15ba0ebc00d03ad 0x384057400d801a 0x43e087832104da 0x70409384611912))) (q (q (w 0x9b617587968383 0x1e52196c2f719d9 0x12140e0433185d6 0x28e00480a28683) (w 0x109c3cc81f10f19 0x9921a1c93b02f6 0x20b4401849d078e 0x4845c4434590da)) (q (w 0x241a288110246 0x109c42e89810afa 0x1e52091c34310f6 0x48e1a1812302f6) (w 0x1e5421383430145 0x109c051812301aa 0x28e0e0834101da 0x1dbc3ba81e70ef1)))) (q (q (q (w 0x70400484270146 0x19f423c40a38682 0x28c1a081c10012 0xafc51f846e8147) (w 0x79e06187328247 0x273442a89751091 0x16ac40542bf8c46 0x109c15f43439096)) (q (w 0xafc4e68850857f 0x28fc1a842bf8c46 0x188c64681c102da 0x3b41a080a3057e) (w 0x28e0e080770382 0x3b614a81131815 0x134c5908a8705b5 0x5b6107847a8227))) (q (q (w 0x1620e0c2610eed 0x264404b82870052 0xa626287050dee 0x15d410685e50635) (w 0x14ec27181df1baa 0x21a421a83a680b3 0x21f4051884500b2 0xa0410b420d90f2)) (q (w 0x77c3bb831d05a2 0x362c0bc8130842f 0x85c43441318eaa 0x204c106885f0f8e) (w 0x211443e88790382 0x2c3ea41c18146 0x12f43cb400b81e6 0x200c059831081e7))))) (q (q (q (q (w 0x1c844428bb901ae 0x4d2106c7010dda 0x1c84374421788d2 0x2242130c4db110a) (w 0x34f214ac63d0dd2 0xebc0678e710a0a 0x14244778cc9111e 0xc1a15fc0f90842)) (q (w 0x373c738853b0082 0xafc44783af0afa 0x21c4418850911de 0x28c42280f910f2) (w 0x16d40e38796860f 0x29a430a800b10be 0x19fc3de864f0cea 0x734185830710a6))) (q (q (w 0x21a443c82c719aa 0x211440980f90506 0x1e5a005c4cf0146 0xeba005c00b098a) (w 0x200c3ad8e7111de 0x21c441881c781f2 0x28c42287771026 0xc464508812860f)) (q (w 0x20c41888dc7196d 0x211440980f910e2 0xc1e3bb83070146 0x214c33f895107b5) (w 0x2c18383c5097e 0x1ddc40988690382 0x3712005c0a3108a 0xc1e17e80f90506)))) (q (q (q (w 0x70432e884510e2 0x2c05188130eee 0x67c20388528017 0x3cc434800b0382) (w 0x2c10d87968017 0x12fc15f400b8eee 0x4bc1d140f389a2 0x21141be893b1006)) (q (w 0xc1c21085870146 0x2114438883101e6 0x3892188c5870146 0x3e443c858706fa) (w 0x211400587771026 0x704429867f0146 0x197400588130622 0x2e43bb88790382))) (q (q (w 0x204c051884501f2 0x1e5a188c00b0eee 0x1ddc429831b82d6 0x45c0ab434190f2) (w 0x141c45588e702e6 0xc7c33a8649011e 0x156c33b840f0cfe 0x2c1a0867f063e)) (q (w 0xd0427a83110382 0xa7453d400b8382 0x55e2d981f8811f 0x111a0e0cb690f2d) (w 0x39c6c643118656 0xc860c383210296 0x103c3ea84ad02e5 0x32145878a3f07ca)))))))) (q (q (q (q (q (q (w 0xdcc01f8539034a 0x154c42f4173837e 0x2c0738173034b 0x5ce3cb88790a0e) (w 0xb9404883330ea9 0x36340a0817501c2 0x2c3cb84c302e6 0x2a2048c4cf10f2)) (q (w 0x2a6051884506fa 0x189c33c83a910bd 0x10d405480910c16 0x133c43c842110d2) (w 0x2a60d288788123 0x2742aa81b90421 0x5d4225845305e2 0x14ec6c6814102e2))) (q (q (w 0x84204ec4e3088a 0x2a43cb417184ee 0x133c190809d0153 0x28c192800b030e) (w 0x130c625409d90fa 0x2c03f87550f2e 0x27431380a882e7 0x21e4210809102e6)) (q (w 0x9b443e8325030e 0x173449040918016 0x2762fd85f903c6 0x24443c819f16cd) (w 0x2a607080f48123 0xfc0ef83730b35 0x6dc04381fb0406 0xfe13c807f01ce)))) (q (q (q (w 0x21e28d80a90289 0xb9c24881951b1a 0x2e048800b10a6 0x80c2a882770b8d) (w 0x1e3c64987988123 0x1e0442340e18f2a 0x39c58e80e081cf 0x135c00580090146)) (q (w 0x38439d80a301ce 0x2c00480a301ce 0x1dd4649877881eb 0x38407a817b1c9e) (w 0x2c00480a301ce 0x264c1d3880681c3 0x212c41c878b0b0e 0x3842ab885110aa))) (q (q (w 0x1dc00580090146 0x5ac3b440e18016 0x39e05188430462 0x3d65b384cf0035) (w 0x26bc0bb84c3064a 0x1dd20b9c00b01c2 0x39c0b98bdb00ee 0x1dc3b140e78016)) (q (w 0x2c073881102d6 0x130c18f80f481cf 0x1dd207ac9af02ee 0x2c07080f50816) (w 0x42c19440f581ce 0x3840058493021a 0x1452073c0e701ea 0x1e443c28a1b01e6))))) (q (q (q (q (w 0x1e3c2c380f90842 0xc9419140f38012 0x5dc0bf867d0e6e 0x36a467240f381e6) (w 0x108428984cf0036 0x243c7858706fa 0x1e240798783063e 0xc5a07ac00b0146)) (q (w 0x140c13d82e90bd6 0x6c1a7813d09fa 0xc7c39b801b84b6 0x3d40bb817f0cfa) (w 0x2c00480f30f06 0x3ce3ca80a30f12 0x39c07980770eb1 0xc8a073c0e10016))) (q (q (w 0x5e418587490cfa 0x3544478cd502ee 0x19dc0778e3c81e7 0xdf433e831f1182) (w 0x2442584cf0b0e 0x1e2c079880710a2 0x38405185571072 0x22d207ac0e70016)) (q (w 0x206c5a7809b0d8e 0x24425858706fa 0x1e2c07a80f310a2 0x38405185571072) (w 0x6a04dc0e70016 0x5e43a4867d063e 0x3cc403809b02ee 0x39c2ab88390f16)))) (q (q (q (w 0x2c00480a301c2 0x1de03b876c8037 0x8e2005c9d70015 0x20541e888091ace) (w 0x123c3118b810c72 0x1a04004880b0a0e 0x2e005801a8137 0x239c27a832503d1)) (q (w 0x3a445a4401b81de 0x3861be80a38b96 0x1364292832d1005 0x10842c382db09a6) (w 0x39e5b7863d195e 0x80455a86f703c5 0x161c16d84d31646 0x39e0738b6f0842))) (q (q (w 0x3ce17281dd0cc9 0x2ffa07ac11d05c9 0x205445d88e7081e 0x47620b83a28217) (w 0x135c235827118a9 0x5ce6a888e0827b 0x2e820cfc25705c9 0x1e640fa8d0909c6)) (q (w 0x264c31389230356 0x6661878198834b 0x21240a380511082 0x6e642e88611736) (w 0x1de43b681571a11 0x6ac0d281e38ede 0x2ae40f181b91246 0x248c15081ab004a)))))) (q (q (q (q (q (w 0x14fc0d2c00b0506 0x1a2c13f82c68373 0xc3c3688a830a0a 0xa0c0a3842100a2) (w 0x1e640f4c2b9056e 0x354491802518d6 0x3a8414182a1019e 0x248c0d7800b1736)) (q (w 0x3543c581a50372 0x6920d7c2830542 0x6bc3ba87791576 0x13840a38198834b) (w 0x5ec19a414780a2 0x108418481e88333 0xa8a0d7c0cf01ae 0x10840d78309028e))) (q (q (w 0x16cc12385fa8373 0x138c29d85510b3a 0x21d4003842100a2 0x2c73d887b10d6) (w 0x7d616584a283d3 0x1824394849f110d 0x1c243968003004e 0x82c36b8545028e)) (q (w 0x21040fa8ea10da2 0xa0c151863d0066 0x51e00589931cfe 0x1414163804d0089) (w 0x1b4437b868b1506 0x39fc15c82b71d42 0xcc0a380d7019e 0x264c420863d05ee)))) (q (q (q (w 0x2c141862703d2 0x218442c81b8808b 0xa0c0228b9b10ba 0x662022c1ed0016) (w 0xc20a3c2b9056e 0xcc1328031904a 0x2a8c114863d05ee 0xadc14183970546)) (q (w 0x6bc63541b98572 0x1142c78ea10372 0x91c65441af8016 0x1084028859d049e) (w 0x163c75081af10f6 0x1b420d7c00b008a 0xc615c82b70062 0x215442689bf0371))) (q (q (w 0x992022c045035e 0x1afc2d980730ba6 0x1dc40d581b30aa2 0x138c00584210612) (w 0x1ce3b7876d0a76 0x1d640b1815d0a29 0x1db4313807311ae 0x1dd427084210ef2)) (q (w 0x1ce00585630ed6 0x576141824f034d 0x12fc25c8cbf0e05 0xbdc4ba85b50daa) (w 0xc24039815d0c7a 0x1dc43b587790842 0x69402285630eea 0x11600582b9056e))))) (q (q (q (w 0x1ce15c82b701cd 0xae415b80d50331 0x39c039879481cf 0x1ce00585891d42) (w 0x32a2073c2831c7d 0x2c2c4824f04be 0x1a4417a879882bb 0xc2456080851526)) (q (w 0x1084270815d01ce 0xae415b807310f6 0x1ce00585891d42 0x33c5ab822b1d15) (w 0xa0c49182a1004a 0x21615c82b70016 0x29dc2da82511785 0x264c31e87230306))) (q (w 0x1bdc15c82b70a56 0x244436a86b90da2 0xa0c2c483950b96 0xadc36883150016) (w 0x3b7c14183950572 0x2c2e589110b12 0x1cf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1324114371378864147),(3,17047003262),(4,2040039),(5,983093),(6,140203236188313),(7,127555161342088),(8,262473514794756239832709087236),(9,127008022667377),(10,38387564236884622717763642),(11,127008962437172),(12,14631420108),(13,1153061707776270359),(14,963870935839670358),(19,37936842579973),(20,144297005566894356831001654861626209443865),(21,68009973068750377034678296),(22,17114521721),(23,1253428),(24,17614339893547377029044560794801455108),(25,572024226576769071),(26,2576143350272859861498585235775513),(27,123155570753623),(28,15436669071),(29,436896996302168093),(30,53327991832593),(31,9150409314409771049093),(33,47832446869511),(34,9371954879330712477749),(35,39034340671495),(39,9408938480159858057268),(40,279805884713378596774899785753),(41,8560127016499953066036),(42,122406174453914507237597190),(43,1008906382290108469),(44,1144041314314797239),(45,1008903083823079559),(46,1148544363917926452),(47,8264803436296489664564),(48,96768164659209),(49,127008022601863),(50,7516987409),(51,508963937195270151),(56,31435871731116694447521808),(57,9371409913536076750873),(58,9799082121),(59,136904499298328),(60,4685981958661636489263),(61,14942159967518860746777),(62,10268778629),(63,10268844169),(64,1031441972680376372),(65,69521425955105634350530710),(66,21103786607845172503332065964869402649),(67,118757994471574),(68,153825244228826549612027259864821664989193),(69,9150440845103512715384),(70,4381532826993549812373213739237426),(71,32644834507276463297175573),(72,73753035317191154062360712),(73,56826118176921617894375446),(74,468429891147636781),(75,29139474292761),(76,1450159),(77,1121520014488117302),(78,18777495633402585113819650039411654704),(79,12685000756),(80,4685972942113311342617),(81,38387564205356126589993015),(83,39715351882928701570002029568596959312),(84,10268876934),(85,70126220505428727356121113),(86,5608458778882962325528),(87,10268852361),(88,8052396419138852539725946580033540),(89,3959857172),(90,30239120072723),(92,9150548896857805537302),(93,1013429225922199728),(94,3800475183379724541977),(95,140203235876916),(96,1144041314314805431),(97,1031443076353261701),(98,103365100068916),(99,20937633108372360988566276335548596246),(100,8187912261),(104,314470926191651838055609286711),(108,1148544913942167735),(110,1260136399559208892119734373530681077569470468),(111,1098968479300739124),(112,4685981958661636546615),(113,10000425012),(114,21103786607844569368731959791373008924),(115,2576145826152975321226089767206937),(116,10268876852),(117,10000310324),(118,65289927305011402011459716),(120,2843685332067944446800619729591924947734143001),(121,12282118276),(122,100615448576132),(127,2427557503053905486471591267940865712800380045483214684164),(130,10268893316),(131,140200014717075),(132,118211258556468),(133,77379738971020155358789686),(135,14497276057),(136,140200014717063),(137,67798842475391114488684736428662054978),(141,1013428125940457609),(142,508963937799684104),(145,136904231862487),(146,118760409899029),(149,1040449725315604633),(152,74958714018848137063612436),(157,61579161149465),(158,38387195238940656766492694),(159,12685074484),(161,1153061703077994548),(163,38387305919387505092927508),(164,140202833535129),(166,38085074302354262623354902),(168,4686017986907825692697),(169,67073766473773),(170,463918594066268185),(171,127008962281581),(172,38387305919405099762221085),(173,14905541226988338339893),(174,4169428084749983195183),(175,4685603612856791769096),(176,9408852909568586088601),(178,125909048418501),(179,122609976574048),(180,15503909047),(181,62128916766745),(182,65289927304980064184967271),(183,53331682893849),(184,12483698862),(185,5192928275054083547768540738543638),(190,29138736037893),(194,1116972981668618360),(198,56630687481875),(200,119988322814685248619692036),(201,376372159802149398922129850392),(205,1148544912935280793),(206,17114603643),(207,9003038047442490671236),(208,7969660034716764250172),(209,67625804152854),(212,1099002018902237380),(216,21103644626026188297274718012517597228),(217,1315106069726666756),(218,11611185204),(219,11611185285),(221,11074052148),(222,15369281588),(223,15369281669),(224,1116958684795879449),(225,604183958513249633632395526277),(226,7748515290158765678644),(227,144295842370696158860698959500151932493849),(228,4686022496006152257583),(229,53327991848977),(232,73752592536777790294515765),(233,32038674285319895036256262),(234,125906363514932),(235,140200014872726),(236,5152306513329668413574881880621206),(237,15503581351),(238,12282290311),(239,15503646887),(240,15503515783),(241,76772840762188354491482136),(242,1098981675117879348),(243,567041827919747936091359985688),(245,15100993689),(247,963832449174519833),(248,572019281996062817),(249,11145210121048857217280263794096177344239045632044),(251,15637815461),(252,129757876101284),(253,96768164659336),(254,127555161342116),(255,127554490237064),(256,2150190460838805019495259122638869),(257,127555161325704),(258,824255499839086727),(261,1806001728584532012),(262,172881056573550247822053275322953259982873),(263,122604070248551),(264,12483674284),(265,69825901289551),(266,15101255833),(267,3505273226206736711688),(268,508963938873499696),(269,50581091885081),(270,468430991934283783),(271,1564844),(272,279807698249713506401535770640),(273,7895931627206844579926),(275,571990141984759834),(278,8188035117),(279,1040457422903894162),(281,108309479481445),(282,53332153065504),(283,1002769819127108958464948879426),(284,9445453611506242216037),(285,7895927123609163317303),(286,127558717841460),(287,123159664861280),(288,59377654865940),(290,8560320693825529217076),(294,30239925592079),(295,61026586763311),(297,1153061707440070708),(300,12819341489),(302,69822476669742844266422359),(303,468430989786751023),(304,38387305892383501461143596),(305,2068969204282341653205597420691462),(306,1783483730649063470),(307,8781505959783715618961),(313,73752444935755218167455797),(314,963823652343029785),(315,1450157),(318,1450129),(324,232759023551595153349777989636),(325,125351036878872),(326,12282388532),(327,12550823988),(328,12013690932),(330,314470926044064349376068567084),(331,9408965508355497320620),(332,125906699345972),(333,125906027847732),(339,100059652210741),(340,508963388580823108),(341,127005875339414),(342,103365100077108),(343,1098981675118133300),(344,1098981675118002228),(345,1098976176620339252),(346,1040453574210543748),(347,1491011),(350,69826370838587),(351,10323037394718607438458514828106782655662573133849),(353,15503646873),(356,2474716442137541236529160457142316),(358,8191322751510859112615),(359,1148555909729329329),(364,5172484922971521391566108020670544),(366,33539064520726),(367,3984911079677370925084),(368,140754602655920),(369,17181057076),(370,9798992004),(371,15100747909),(373,69825498357789),(374,2576168106353267295535843028475958),(375,1031442522436575284),(381,468429890140667909),(385,14905455658594747138092),(386,12685107252),(387,38085074419451151805489177),(388,508963937866719277),(392,12282355862),(393,29139004497937),(396,9445881521095841366188),(397,1116958685869645849),(401,140750240350353),(403,9445881505702812811424),(408,69826505351221),(412,1040453574143393927),(413,130857387729079),(414,1040432127760121943),(415,53332421533776),(417,1035946118641090614),(420,14499618278475347378220),(426,1010193228048634083570570797104),(428,508960090381574231),(429,213861857525859),(430,77380661335271281956339902),(431,81922609283096),(432,572019282062991408),(433,21103786607843057990042468324678778926),(447,508963938336120839),(449,1459228408990449713),(450,463918594066161671),(451,98531291680774055686422596),(455,20273019110479903900817740177712103449),(458,4685941425712012869679),(459,30238247649287),(461,9445746345482021298277),(467,6752080350259759079511),(471,15053020595190753755202),(473,4685887360526050508828),(475,148380394030805228115620728096892842852358),(478,118209782268051),(479,140200014569524),(481,38387859393795352796086301),(484,57180846399558),(487,504463087085592613),(488,16712016101),(489,508963937061052421),(492,1365185175439756402694),(496,30238717452295),(500,1153061704621752480),(502,14647178713120188342281),(504,8523489359),(505,8523472967),(506,1765463832702189584),(510,69826572378191),(511,980486898419940576772554489885),(512,6174498869),(513,53332421566486),(515,140203236532407),(517,53329870954521),(519,16040902799),(520,138001326964788),(522,122408425204430165802319938),(524,34155733464313029330321437),(527,4169459613798752854093),(532,153521189556928375632842383381),(534,1130533264211607716),(535,136903559790678),(537,4169432591650964299855),(538,136354877808745),(540,118209782014004),(542,1751949738842415122),(544,720660063086346385),(546,15504023685),(550,12752183431),(552,549505681905721421),(554,1144040764491153476),(557,1824010627858006032),(569,572014334059495469),(570,38387564034195149212033030),(571,14966907031),(574,508963389520404559),(580,297082179395959032348822299669803351073446425014763524),(586,38085258954455229361668140),(588,118209782145156),(590,4685941425715099918383),(592,69826236555293),(593,3763527634444456501268),(594,69825498636335),(596,549501283926122504),(597,8781690635959162945719),(600,16712114228),(601,2007092),(605,16443547700),(608,508960089374433305),(611,277331515718263861816842534956),(614,171522419773474154223785378106888211865604),(618,66527232106504),(624,4169432588349610565637),(625,15638257893),(627,1044961022799544372),(629,127006345191574),(632,1062975421309026468),(633,1764745442952505436582666146332690),(635,124807187562548),(637,1012666085185398941849200246788),(642,1787965337627672585),(645,140203236188310),(646,16710942744),(647,529876724673536553009621418050),(648,104465886683271),(651,140203236188338),(655,14429904948),(656,118757189115956),(657,3837386691972967055367),(659,125906363555892),(662,125358822285364),(663,81922609283100),(665,140745004974096),(666,57430728210270980342489108),(670,15436906723),(674,32040223816329534690721796),(678,1144032512986611838),(681,508962289740062749),(683,123159664394264),(689,83571004743704),(693,614061785242782284627742760977),(696,69822545502228),(697,74958714018894321853972505),(704,119989651124392437494104068),(705,792721503871025244),(713,119687825583443839308808224),(714,77380661335271282157797566),(715,990910679371259956),(716,15906414781),(719,166076572593621144025153971314274547023900),(720,468430992672546863),(724,684609272277106712),(725,15101255863),(727,468430990793498671),(728,120960708714548),(737,69825968316486),(755,257522661627167861782427672585),(758,139654017433774),(761,34156065568772145859969028),(788,140204444549172),(789,604171564736004140367616573464),(793,59380137893917),(806,262472608247911428357827690528),(819,572019281593229374),(820,17946728093939495054625374286634860548),(822,684616968858951704),(823,10847144912743133528070),(836,1769950938648330244),(839,1751958533056086060),(840,1823994134176776196),(841,1842008532686258180),(845,6510190624),(848,3252501),(850,3186967),(852,3252503),(856,3350811),(860,3318049),(862,3219749),(866,3252519),(870,1769972931565568044),(871,136904298913844),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,1842030525603495980),(878,12617670708),(879,3285297),(881,3350833),(882,32038784983802034472189980),(883,55313890842610679671480414),(884,3910993502292410744876),(887,247607957346947703477348016134),(889,7248248891),(891,3252549),(895,3252551),(897,14942340130748496445506),(898,14610298737421724516418),(900,218259904036963),(904,6376087612),(906,314468810054886610900305330238),(910,139646433239065),(913,38387564232380474408632386),(916,4686022491057880162372),(917,963850593599782998),(946,548888),(958,139654017433791),(960,963840145755914293),(969,9408911456361728368806),(973,136903963369620),(984,544996034964398118),(989,8523409190731657134287),(990,9445881510652964102334),(991,103912372576357),(995,572019281996062807),(1024,572017632124526614),(1025,32989040254996),(1042,32040297616812779986280454),(1049,1116972980930379896),(1056,69822679785517),(1079,3959857188),(1081,247727118711201797),(1087,56631157776466),(1090,8523595838),(1095,391843406298685460),(1097,963853888912793621),(1103,84122774044758),(1105,103915861745684),(1108,544994935452770372),(1109,136350247354464),(1110,262472306053458114634320543810),(1114,88859885128365020432351286),(1117,12818825270),(1119,140200014921878),(1121,8523726942),(1125,8523726910),(1131,30240126828564),(1133,262470492037476332793191841836),(1136,391851654649405462),(1139,140202833264782),(1147,12282380438),(1149,963858841211764822),(1151,69825498669118),(1154,67076719288349),(1155,62129185718332),(1156,8523579452),(1157,549501283724959773),(1159,7248552027),(1160,69826370822199),(1169,32989040255012),(1173,4501446951832817950759),(1174,8523710556),(1176,62128917299232),(1180,125356540272694),(1181,62128917282848),(1182,67077793030189),(1186,57180980633668),(1191,6174695484),(1197,508963939007643716),(1204,69825297104947),(1206,391858252256043033),(1210,69826572492892),(1213,30240126844950),(1221,572010485164728400),(1224,29140413816857),(1225,30240126771225),(1226,1143983578276077593),(1235,311992929939422362203222278210),(1241,53332622417937),(1248,1098997070764212372),(1251,4058752127208035762198),(1257,572024230469492830),(1259,2040033),(1262,17114808545),(1267,495453140528439334),(1269,968374537145335961),(1272,314470321470415540720478142508),(1275,123709958054086),(1276,391851654649405465),(1283,57181383041069),(1291,127005875388591),(1293,56631157776406),(1296,123709958054038),(1297,73752592230474738093940772),(1299,117655261208647),(1300,56630687973398),(1301,1044962122310688903),(1308,495453140528324646),(1314,4685981960860659916848),(1316,100617260679231),(1318,544997684566949905),(1325,14942159953224739758086),(1327,83572548050968),(1339,549501284328996941),(1342,508963939007627272),(1350,62129588469808),(1351,25994340335139282386731012),(1353,34088551653395),(1354,14429905074),(1356,572010485097168925),(1357,463918594536169494),(1363,69825968529475),(1364,56630687506451),(1368,62129588469840),(1371,125351909720131),(1372,876604),(1373,69826572492860),(1374,9150593970242843967648),(1375,2150165698411241641351949769031684),(1377,876636),(1380,6174498845),(1381,1117010915222388856),(1382,69827176046639),(1383,11252991316006586122306),(1385,6174416941),(1386,495453140528414807),(1387,468430992873758767),(1388,4169459613796068098093),(1393,468429892825489444),(1395,8523702366),(1397,391843405828882440),(1399,572024229395554336),(1403,20856405592772658254225414),(1418,468429891281559557),(1422,53332622442525),(1423,73752887693693471329730708),(1426,311992929976338370547801489474),(1428,508963939276161072),(1430,1148548761964495038),(1444,69826572509246),(1446,468427692124086289),(1448,57181383442509),(1449,391843405828792327),(1452,77380660763244850986803225),(1459,62128917299292),(1460,53332622417945),(1463,69826572509278),(1465,508967238012543024),(1472,140204444647640),(1475,14647106643980540108804),(1479,62129319985231),(1482,4686017992406793510960),(1485,15301812329),(1486,6752080354657738432599),(1505,508963937061117969),(1506,508963937195335697),(1509,62128917159968),(1512,125352446664771),(1514,8523374642),(1515,1098999269854691461),(1522,15906472125),(1523,999919528296767623),(1524,66528037576771),(1528,5839020054),(1535,1153061708313141438),(1537,30240126771220),(1539,17593863929873),(1543,999917878961823879),(1545,3579060193705750372372),(1548,136904768757976),(1551,999917878962176135),(1562,508967238012370989),(1569,468422194498838549),(1574,10805313560),(1575,103364830945329),(1576,66527634972742),(1579,6509797393),(1580,9664471121),(1581,2576128490155799620174094440783916),(1584,549501283926122566),(1585,4169428084752600719385),(1587,15436030057),(1589,61576208130069),(1592,50581092057133),(1594,79171347521552),(1597,5192928265382676990855906528378902),(1601,2576128491667288936085707345477676),(1607,17114800343),(1609,572019281996030039),(1611,69826371133527),(1615,30830043577577798159613956),(1617,1819483939358957574),(1622,262470492037476332790507159556),(1623,572013781216305199),(1627,262472305979671133941301526556),(1631,4686022496006420889679),(1636,119687567288493311217205314),(1642,391847256133115929),(1645,17614218290707897049534109230584750124),(1646,14647106646730057334788),(1648,69825498636350),(1650,10804756496),(1651,141304357847136),(1654,34156176199688194714189870),(1660,968378385771577497),(1662,134702926586022),(1666,279808000370424893023302664236),(1668,8523710524),(1675,572019281593335895),(1676,105011884204135),(1680,53332622925904),(1684,572024229798355023),(1687,69825901322327),(1688,25994340362177373765050388),(1689,468427692728123400),(1695,468429893093924934),(1696,8032114009533614246626035360825368),(1701,50581561843748),(1707,140200014921751),(1717,123314344747336098625716290),(1720,4685981960860726591535),(1724,1116993323036344440),(1741,4686022496006420889647),(1743,124807321936022),(1748,468418346409467921),(1774,1035927977974374454),(1775,1026904286045216792),(1778,100063679160374),(1787,508963937866588197),(1792,423386197420032007),(1804,69825095983126),(1805,18135916674773720695455750),(1809,69825297080375),(1811,116011228913830),(1816,824256595256713303),(1819,1130537661654302916),(1820,15944596504593),(1828,122601385541654),(1831,1035911484024823841),(1832,53331481591837),(1833,12282282137),(1835,1040435979809603719),(1842,1301576577401798660),(1848,15089733919008555704326),(1851,896276805966422054),(1852,486445941138726917),(1854,125352446599196),(1857,1035911485299957784),(1863,4058752127208035393543),(1864,33249297426088228964261943),(1871,1153025970023956587),(1872,7181500513),(1880,17593863946245),(1903,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214073822515b1 0x21342e583951222 0xa0c039885110aa 0x1ce00580450b12) (w 0x1b5436b811316dd 0x172c0ae8c351222 0x1dc43b587790842 0x1142c480730eea)) (q (w 0x11600582b9056e 0x4d41d180470205 0xa1c4b4850509ae 0x2c2108be90542) (w 0x9bc1aa40478d52 0x14146998a7d02fe 0x199c3818047019e 0x1a3c37486d911fe))) (q (q (w 0x2fa436886d50dae 0x9bc2fd40478016 0xe1c54785430396 0x1a2437e86db0842) (w 0xa7c0128be90dde 0x1ce00582a1019e 0xd6c304833f0879 0x2b3a042c1b30d76)) (q (w 0x17ec304826f067e 0x72c1b385430a82 0x1a453e83a30096 0x33c0428be900e6) (w 0xa1414f82a1004a 0x2c21080470c8a 0x174426c86608097 0x348425f820c80e7)))) (q (q (q (w 0x1cc02584d71a2e 0x2c5f480470c8a 0x107c1d7404b8842 0xa7c01286930dde) (w 0x722039c2a1019e 0x12e210804b0c7a 0x1e3c3c6833b0f05 0x201402c883a810b)) (q (w 0x3540424113907a 0x5742dc854682bb 0x37dc14f82a50c0a 0x10840258c350b92) (w 0x338416483868097 0x99437486ff11fe 0x174c2e8863d05ee 0x1084025830917d2))) (q (q (w 0x724374415d8016 0x57415e863d1196 0x12e210804b0612 0xa8c0d580610271) (w 0x114025833080c3 0x16606080588097 0x5766338b9b1bca 0x1140ae8ea10095)) (q (w 0x102c3cc404b8016 0xe8a025c04b02bb 0x1ca0b1c38100d2 0xa144e98d2909a6) (w 0x30d403c80470c8a 0x162421081630b96 0xaf414a40478016 0x172c03c8c35008e))))) (q (q (q (q (w 0xcc400585890842 0x2c2c48aa71d42 0x11e022804b02ba 0x9f416a828100c1) (w 0x4cc603874901de 0xf0c3c5404b83be 0x206c42680591092 0x201c005885110aa)) (q (w 0x11c4258047008a 0x73473b82cc80c3 0x48437382d7099e 0x1ce2e5831d152a) (w 0x2c2c883a71072 0x201c42a806110a2 0x1da2023c045008e 0xc74275825d0242))) (q (q (w 0x1d8c0ef87790ed6 0x11c3b78045008e 0x1da4039876280c3 0x1dac3bc80611926) (w 0x11402385630eea 0x182c71b40458016 0x269c4a280f106ca 0x2fa4016865d100a)) (q (w 0x133c34d85911d42 0x24ec25c84b71262 0x164415f40478016 0x12e4498869b17d2) (w 0x11c02b800b1276 0x18b42c88ea1092e 0x11e0058045005a 0x2c205802d0f11)))) (q (q (q (w 0x3e463880c680c3 0x10842c8828300a2 0x142402b800b0802 0x2c2c88ea10cba) (w 0x11e022804700c2 0x12fc5f48307038d 0x15c0058b670972 0x3a8432e8061008e)) (q (w 0x11e00580450b22 0x145c308861d03a1 0x125c3c780518a16 0x102c3168045005a) (w 0x2c49d84b7008e 0x196c2da878c80af 0xcbc06c82d905e6 0x1860bb802d0a12))) (q (q (w 0x1845b384b700a1 0x11401684970f1e 0x102c21085910c5a 0x4ec02b80470016) (w 0x2cc0928400808f 0x164c09681a280a3 0xe8c26883ed071e 0x16245f4842118c6)) (q (w 0x9d43ca837d0016 0x3a84022802d0816 0x11e00580470b12 0x15e001810302f9) (w 0x128c07c83e104c5 0x12dc04740618506 0x32c22c85b50342 0x12c67e8e271092)))))) (q (q (q (q (q (w 0xb42c880d9063e 0x18440381df0016 0x214401688391036 0x2c92025c84b0016) (w 0x11c420b841d086e 0x92c27983a312da 0x3354067812f12f6 0x2c2c884a301f2)) (q (w 0xa044c8878a80e7 0x12c03988070a2e 0x214431684970cba 0xb441c881b109a) (w 0x11c425800b008a 0x23e73281828097 0x2e3c21b8c61075d 0x2f44b68e710346))) (q (q (w 0x16441f080f9111e 0x14d2063c37d0016 0xc7c3c580d505fe 0x206c42680c7100e) (w 0x2c428802d1072 0x10dc49e81f2818f 0x25b450d81a3171e 0x164407c8cd5017a)) (q (w 0x28a205ec37d0016 0x3c614086071aae 0x68c1d185ef0cad 0xa84094812f138e) (w 0x9f455e82f301e2 0xdf45e287490c5a 0x20e405e88070b22 0x2144426881b005a)))) (q (q (q (w 0x286a081c1770016 0x31a092c37d18f6 0x11c022804b0206 0x1dac2d48774808f) (w 0x35042fd404b808e 0x33242008c710b76 0x6041bf80ff0a12 0x138401d84890d6e)) (q (w 0x31e21087650506 0x172425584770f25 0x1db430d85b50bea 0x77c06c851709d6) (w 0x197419280c70ec6 0x1dac3ba84210ee2 0x158c022802d0ed2 0x11c025876f0016))) (q (q (w 0x36625c83588097 0x2b5c1c18a070605 0x1c0c04e80110dee 0x8e1d180230e0a) (w 0x159c024807103a5 0x68c2e78ad3014a 0x10042fa85fb0bfa 0x12fc2dd8bcb18c2)) (q (w 0x12615483a30046 0x364025843306fa 0x1dc43b587690842 0x11c3b285630eea) (w 0x1160058045005a 0x11e06a82ff1a61 0x21cc01984750061 0x12e31e893d07c2))))) (q (q (q (q (w 0x35c42f685b50109 0x21631e8243159a 0x11c02585ab0f05 0x2ada04ec0470f32) (w 0xadc41180a580b2 0x2760058591013a 0x1ae401383d30305 0x2cc1cb86d50062)) (q (w 0xcc42089930b22 0x116a018c00b0c7a 0x327c0ad804d00ce 0x33c094897b058a) (w 0x18f4019803101ae 0x2c4c982830b22 0x141c4c987990063 0x2b3410c88ac809b))) (q (q (w 0x1c5400a86e91186 0x86c05985bb097a 0x5631e80d50942 0x133c5e2837713ed) (w 0x1ba435c88850306 0x19e2c885070daa 0xd941a48bc307e9 0x19c17b80511576)) (q (w 0x18f449e8015010a 0xd0c3dd800b0b22 0x10fc283809d009a 0x5a440a40518906) (w 0x141c026834300a2 0x46c0fd404d813a 0x762028c1df04fa 0x14ec27182810932)))) (q (q (q (w 0x2adc0ef8bd5088a 0x13415b8823106a 0x44a026c00b0b22 0x205c02580678a1e) (w 0x12e005804d108e 0x205c01880670015 0x141c026804b108e 0x1b7c137404b808a)) (q (w 0x230c21284df0e2e 0x169443a8ab1151a 0xeac1038209075a 0x164402285070096) (w 0xe642d7404b8016 0x4e407386e900f2 0x24f45a485910166 0xe8a026c00b0c7a))) (q (q (w 0x22b410083f10112 0x16d431e8a7716de 0x2c2c885cb0e46 0x2a3c09b4067819e) (w 0x1e42d783810732 0x19c38882f70dd2 0x13406b80cf01ce 0x24f45b78b490b22)) (q (w 0x6ca026c00b0c7a 0x1acc35e86a500ae 0xe040c182a30d6a 0x16842d784250c0a) (w 0x39c374801500f2 0x16d431e893d1692 0x164402685cb0e46 0x23a02bc00b0166))))))) (q (q (q (q (q (q (w 0x1e42d784250702 0x19c38882f70dd2 0x15c00a80d7019e 0x18f449e804d01ce) (w 0x16445538b4916de 0x11c3cc40158016 0x11e2838015106a 0xb5c16980390599)) (q (w 0x205445d812102ea 0x13bc0bb855b132a 0x141c00a8847008e 0x1e4200ac04b008a) (w 0x542d188750942 0xb44c98788802b 0x101c40240398016 0x114005802d0072))) (q (q (w 0x54016883d002a 0xc8c3a340398016 0x239c077813500de 0x63c1928bff081e) (w 0x156c005802d0cfe 0xe601c8015008a 0x2c01c802d1125 0x141410b4015802a)) (q (w 0x32dc382820d0052 0x2aec15085bb050e 0xff42c889091a12 0xbfc3c740298016) (w 0x208c2b882610052 0x128c059850710d6 0x12a4676859e8073 0x10940378bc50392)))) (q (q (q (w 0x11e31e800b0b22 0xa4c025c09902e1 0x13618e82d1068e 0x11c3c18ce503be) (w 0x98401482f305fe 0x2cc28383fd0ae2 0x13445182d08053 0x11e0ef818f063a)) (q (w 0x29415b4057902a 0x164401c80570052 0x132014c00b0946 0x2ae40ef818f05e6) (w 0x128c0148863101a 0x3e45f880bc8053 0xe6005837d18a2 0x2d242b885af0dd1))) (q (q (w 0x20d468240578166 0x1804302893d15aa 0x264410d84c5097a 0x314405980570f32) (w 0xe4005859106fa 0x5402285070052 0xc601880608053 0x443828cdd0741)) (q (w 0x98407b84748023 0x15e31e893d1c32 0x2c2c884a90021 0x1b442dd8d9a80cf) (w 0x1a428284750e0a 0x2c31e893d0b22 0x12a4072806680d3 0x1644018805700d2))))) (q (q (q (q (w 0x35c00583fd0c7a 0x164462180cf01aa 0xc606a87910016 0x47202bc07300c1) (w 0x164426a8cb706f2 0x1a624d85f280c3 0x11428380310f31 0xc600a802901aa)) (q (w 0x34bc2e1808900cd 0x164431e83fd0f8e 0x1e64005837d18a2 0x3540678c430062) (w 0x164400a802901ae 0xc945ff40298016 0xc4c3a040318cfe 0xc4c3a640678f06))) (q (q (w 0x19e03384070f1e 0x202427a83250b29 0x9042da867f1016 0x65c13e83e9054e) (w 0x19fc00a84a300ce 0x15a039c0450052 0x197428380670f22 0x2ac4212874e80cf)) (q (w 0x15c1858e9e80f3 0x9f41f4878319aa 0x141c33f8067032e 0x1cc06a8c430cba) (w 0x540148591008a 0x264439b40578016 0x492033c74101e2 0x1644192810b01de)))) (q (q (q (w 0xe42ad865d0016 0x19fc283801500ae 0x42a039c0450052 0xfa4039408581de) (w 0x19fc033819704fa 0x11428380390052 0x5402b837d178a 0x14200ac00b0b22)) (q (w 0x25c40887530356 0x219c3ca89930626 0xe62d588108053 0xa600a80290089) (w 0x219c25180471021 0xa4421804518d6 0x264c3ca4029802a 0x5402288430072))) (q (q (w 0x236c2d788ca8073 0x34bc2e1857113e2 0x2cc1be85890426 0x26443ca40478016) (w 0x19fc5ac881101e2 0x6c2028c00b0b12 0x44303840118e2 0x3541f684fb196e)) (q (w 0x11c38283af01ae 0x16241098d2f0b86 0x460058aa906fa 0xe4008805110f5) (w 0x21b441680450a0e 0x1d62008c029002a 0xa600880159806 0x25d425b848317ad)))))) (q (q (q (q (q (w 0x33f4713876d0932 0xc740ef805909d6 0xe632e87750ec6 0x1143b787690052) (w 0x119c1d040298022 0x9c01086090cde 0xa0c2a287090002 0x200c13286c511ae)) (q (w 0x17cc32f82c4808f 0x99402382fb170e 0xa0c06888030066 0x1efc3b640478c7a) (w 0x1d8c0ef8059009a 0xa40c78047009b 0x2c2b187650cba 0x1143b787710eea))) (q (q (w 0xbfc3ac40298022 0x101c00a8762808f 0x1143b780290ef2 0x189c13940158022) (w 0x1d6417f8483087e 0x2c01687790c7a 0x1dbc01c876d0053 0x2c3b4802d0ef2)) (q (w 0x1d940c980450022 0x1da401687790ee2 0xe600887750016 0x14649181ab03c5) (w 0x7c21b84a906c5 0x1a8438480db0c12 0x14417f82f704ca 0x141c1a486c3000a)))) (q (q (q (w 0x197400a87710eca 0xa0c3ba893d07fa 0x2c2b180390066 0x1600880450c7a) (w 0x2b8c0138c830161 0xbdc14e82650a96 0x1455d85b512ea 0x543b887650066)) (q (w 0x158c01c863d127a 0x13400887750016 0x1dbc3ba865d031e 0xd72002c011008a) (w 0x195a00ac7bd09ea 0x1db42da819d008e 0x1de433f8325002a 0x1dbc3ba8045000a))) (q (q (w 0x16ac3b140058022 0x1db40148044802b 0x1dc43b287230b6a 0xb43bc85cb0ac6) (w 0x443ba800b0ed2 0x443b48045002a 0xe9c3b14015800a 0x1dd41be85630146)) (q (w 0x540058011000a 0xc9400d81248053 0x158c2ad80450cfe 0x54002800b0022) (w 0x1600880290ef2 0x46435802d1079 0x56402802d1029 0xa62d28c971099))))) (q (q (q (q (w 0x2152019c02d0f31 0x6c201cc839005a 0xcc3c440458876 0x162469f84cc8067) (w 0x8a446b404786fa 0x106c20a404d9006 0xe841d2897b0ac2 0x9c01080518202)) (q (w 0x16243b280030002 0x11434840218016 0x14dc2918b510c12 0x1b5435380210a8a) (w 0x1d9446b80b30d9a 0x162431e8caf0506 0x7c02840218016 0x16243b28003004e))) (q (q (w 0x8dc46140038016 0x2dc304855d0abe 0x1624141863d016a 0x4001401f8016) (w 0x1b54351801f01b6 0xbac65787650416 0x21bc21482c48003 0x2001c283061a)) (q (w 0x8400186cd0d4e 0xfe443f400185d6 0x17f42ff8abf15aa 0x31c40a981ad0792) (w 0x874026892301f6 0x2c2c4837d0506 0x68c0a9400385fa 0xe1be82830006)))) (q (q (q (w 0x7e430802d1075 0x86421802d10f5 0x12022c4bf1ad5 0x210c428804d842a) (w 0x15e005859100a3 0xb9202cc04d1085 0x12ac0fd838d036e 0x186c3be80af04ee)) (q (w 0x27ac67c83bd0556 0xb40ef81150256 0xaa033c0050016 0x14093878905fe) (w 0xae026805900ae 0x8fc425801300a1 0x12009c0050056 0xb9c082802b810e))) (q (q (w 0xdc026c491032a 0xa82009c0050026 0x14093829f07b2 0x7c2da8020806f) (w 0x352c2d981ab03f2 0x4c26182ff0c66 0x2c019800b0ab6 0x31c244859280a3)) (q (w 0x1d9401d85910842 0x2c0098005024e 0xa0c07e803680af 0x140938288806f) (w 0xa0c150829f004a 0x15c2c884e0804b 0x1202bc00b0026 0x15c3ca4059830e)))))))) (q (q (q (q (q (q (q (w 0x156c02880130076 0x4c028803b0f22 0x66c3cc40518ab6 0x4140a040578f06) (w 0x16c49c80a9088a 0x5dc03f827d0c66 0x108462b85150e82 0x130c00285071022)) (q (w 0x15c161855b0026 0x15e230800500a2 0x3442380c100cd 0x2c0288057002a) (w 0xfcc022400d800a 0x108c035898b073e 0x49c3b2864d0302 0x1b5435c86d7000a))) (q (q (w 0x388c4208ae7094a 0x9942c0802709ae 0x1d9401d84a5004a 0xa0c7008005024e) (w 0x14600984d715ce 0xc2c17986830695 0xec4428025030e 0x135c32e85070c5a)) (q (w 0x32012c0050016 0x1e0a028c55b00a2 0x4c00684d7067a 0x3417580510ab6) (w 0x43a028c55b0026 0x1443c48057890e 0x156c0098905000a 0x952006c00d0c7a)))) (q (q (q (w 0x93412f824f0b5e 0x1e3a009c283039e 0xe72028c00d0076 0x2e1c13e802718b2) (w 0xbcc132814d068e 0x1414181270eca 0x63470d402780b2 0x8740028127006e)) (q (w 0x9a01bc00b0b12 0xc01b8799064a 0x16241be8c510026 0xec0288005024e) (w 0x13411f40038016 0xe00280030027 0x1400181870475 0x108421980488007))) (q (q (w 0x49c3b2881101b2 0x202c1be880d000a 0x12dc0b04027801a 0x286c51484cf129e) (w 0x124401582a701de 0x2054013823f032a 0xc006880b1bba 0x12013c0050016)) (q (w 0xdcc0e14037821a 0x9dc0db82030b36 0x22fc0eb8d9f0c22 0x2a405782e5006e) (w 0x18b40888107063e 0xde002800d0016 0x8c2dd86330f31 0x364210843312b6))))) (q (q (q (q (w 0xdc435887b06fa 0x3409387651d42 0x1401381eb047e 0x8e006800b18ce) (w 0xdcc21684cf052d 0x2d9c01f80a7037e 0x1d1c00f85b30446 0x315c2a986330986)) (q (w 0x1cac0a4862d0f12 0x211c08380af0222 0xc402801d0842 0x8c0088843000a) (w 0x1b4a001c00b001a 0x170c45a86c31a5e 0x3774461837d0baa 0x135c012880b101a))) (q (q (w 0x1409387650016 0x140018013001a 0x2a4220874c8023 0x61c3c781dd1366) (w 0x14006810d1ca6 0x8fc0058b9d09ae 0x14008800303d6 0x1409380008017)) (q (w 0xc4208caf107e 0x6006800b107a 0x1244173889f0055 0x2c000883911f6) (w 0x1e040014001800a 0x140008805003a 0x600280570016 0x121c074852101d9)))) (q (q (q (w 0xe00082ef087e 0x24436e8a2b05c9 0x111427383df17ca 0x12ec29d84e303f2) (w 0x2e00081bd000b 0x75414d80e305c9 0x36000828d0872 0x10fc2298165183d)) (q (w 0x407180eb05ca 0x4e07580c28023 0x6417284a717cd 0x121c2d882ef01be) (w 0x2043b440038006 0x12ec00140198002 0x40848001037a 0x13dc00884f08007))) (q (q (w 0x24242d982f3055a 0x4600084c3125a 0x47c08c835f03cd 0xc2c62684ef0106) (w 0x1dd4005876f1692 0x1d64008876b0906 0x40de80190006 0x7600081588023)) (q (w 0x2f940488a2b0c55 0x138c0fc84e707be 0x172c3b780238a76 0x1ddc3ba856301a2) (w 0x6f4008802f0ee2 0x415c82b70976 0x1dc40ac87588023 0x16642aa40258002)))))) (q (q (q (q (q (w 0x6f425d84e303f2 0x26404f40278002 0x6f425d80228057 0x401740238002) (w 0x108462b8070806f 0x1dd42b1876f0eb2 0xb43b4876b0046 0xdc3bb80110ef2)) (q (w 0xdf472481728077 0x19fc2b1876f0036 0xb43b4803b0046 0xdc3bb80110ef2) (w 0x27c12184188023 0xc940c5834705e6 0xadc26180ad04fa 0x43ac802d0ed2))) (q (q (w 0xa4407182b28037 0x1a0c03285328047 0x214401dc0010cba 0x72c57b803c807f) (w 0x8201ec001169a 0xf41104021807e 0x2d242e58163061a 0x5bc75082b9056e)) (q (w 0x18f42c884210392 0xfc002878e807f 0x40de842102de 0x5e452d8c06800b) (w 0xb8c36a87490f16 0xc3c76f87230b7a 0xadc5a485cb061a 0x442685910572)))) (q (q (q (w 0x3140b3822e807f 0x7e401384e707be 0xfc425853b09c6 0x1600081bd000a) (w 0x1a0c00281ef1071 0x1600880210cba 0x1084013c16f0065 0x4401080050072)) (q (w 0xadc09e8034800b 0x32b2010c0f90572 0x1a6c11a83e1019a 0x1e540bd8c1301a6) (w 0xae415b840310da 0x2144008800501f2 0x3345a980dc8067 0x304c06981371586))) (q (q (w 0xadc0bd84c30982 0xd600080f90572 0x1e3c1be81a3071d 0x1cdc1718683017e) (w 0xd40e585911d42 0x3e415c82b70806 0x40198011000a 0x7340aa884a8073)) (q (w 0x1d410181fb09c6 0x1e2c71c874904fa 0xcc01c859100be 0x6f4008800501f2) (w 0x400940058002 0x288408c82e50027 0x10fc24184ef183e 0xe600288430067))))) (q (q (q (q (w 0xfe0008093055d 0x544684815710cd 0x50a024c001037a 0xbcc024887b19ce) (w 0x38e43a98197007e 0x12ec01c80f90f2a 0x1428381bd0022 0x14bc22c40398002)) (q (w 0x10fc24184b7183e 0x12600087890766 0x26413b828f0421 0x1c441798347055e) (w 0x5e4137836119b6 0x1b3402a86db02ee 0xadc39185bd0daa 0xc3c186830b0572))) (q (q (w 0x42c8863d14ee 0x63c160803e809b 0x2ae403c856505e6 0x133c024804d0b4e) (w 0x172c5b7830f1dbe 0x141c0de84bb1692 0x20f2024c0010b22 0xce024800b0066)) (q (w 0x13bc009854d1441 0xd2a024c02d0906 0xc9433f834f0056 0xcc0c78049108e) (w 0x172c068402b8002 0xce15c82b70b0a 0x138c055879101a1 0x164415c82b70f1e)))) (q (q (q (w 0x138c055404982a2 0xcdc133809e80a3 0x63c13e82e3007e 0x73402880010e9a) (w 0x6f425d85c90142 0xfa028c00101f2 0x2ae403c818f05e6 0x12471c805101a2)) (q (w 0xadc25d859102a2 0xac07c81bd0572 0x32dc11640498002 0x318421b85cd19b6) (w 0x28a46288e910346 0xadc1be8a1b1536 0x1463c785910572 0x318421b85cd1649))) (q (q (w 0x28a46288e910346 0xadc1be8a1b1536 0x1562c880f90572 0x1d3402bc67f04a5) (w 0x14471c805510d6 0xac07c80490016 0x4400285070072 0xae43c80058002)) (q (w 0x1400888530636 0x13bc56580828073 0x2d24283830b1156 0x2c434805d10fa) (w 0xe424180130056 0xae0008005108a 0x2cb2011c0010045 0xc2c2e4887d099e))))))) (q (q (q (q (q (q (w 0x23844e380a30172 0x118421a886906fa 0xe443c800b01f2 0x1600880050056) (w 0x24b411683cb098d 0x2bbc261816f1532 0x57c57540118c7a 0xa4010402b81f2)) (q (w 0x131449640218a0e 0x15a01cc5bb0053 0xc3b140498002 0x7741af4003801a) (w 0x1d8c0ea831d05ae 0xedc32b40518002 0x68c301894f07f2 0xdf45148041138e))) (q (q (w 0x3a0c179835f1436 0xa640ea80ef0ede 0xdc3b18051002e 0x400180190eca) (w 0x24ec0084003800a 0x2042008c4c302f6 0x1e0c261817b1276 0x1440380030033)) (q (w 0x274c2678c1e80a3 0x2c011880b05ca 0x18f40de84bb1022 0x20142418013087e) (w 0x4002801500a2 0x3a3c6518a388027 0x2d242e587030b5e 0x2c4058d2f06fa)))) (q (q (q (w 0xadc40883fd0072 0x1d0200ac783101a 0x19fc02480851c72 0x1e0c00a88150016) (w 0xc00280131bca 0x964288400380a2 0x2e0ee81fd03fe 0x12ec009c02301e5)) (q (w 0x40de828d0536 0x149c3bb40038006 0x400180051026 0x22c12c8204802b) (w 0x2c2be88790ae6 0xa6c422883306fa 0x6f400682990046 0x5c434828d0976))) (q (q (w 0x5400180051026 0x26402940038002 0x18dc1228305013e 0xf44011823d05ca) (w 0x400184bb037a 0x160e68a488007 0x2e000802f0ed1 0xaba006c14f044d)) (q (w 0x415940158002 0xbe00082b0802f 0x38a028c0010559 0x407540538002) (w 0x15e00084b080ab 0xa3202cc0010965 0x4147405b8002 0x17e000809e80bb))))) (q (q (q (q (w 0x792032c0010a59 0x42cb40678002 0x1c6000862880d7 0xb7a039c0010dc9) (w 0x40e240798002 0x20600086ce80ff 0xefa042c0010db9 0x41af40878002)) (q (w 0x22e000852e8113 0xb8a047c0010a3d 0x407440918002 0x13e000804e8127) (w 0x6ea04bc0010821 0x40da40998002 0x27e000813e813b 0x2fa050c0010515))) (q (q (w 0x169438a40018002 0x20443440a59196 0x2a62178844814f 0x3944069819107fd) (w 0x2ae0a380cd028e 0x164042806705c9 0x14c02a82e480cf 0x15404c801680a7)) (q (w 0x2740fd401780b2 0x26402840ad84ee 0x224058c2e5015f 0x134c0d84089810a) (w 0x19542c1876f0b7e 0x2240c5827d00c6 0xbcc18082f90e6a 0x130c6ef890918ae)))) (q (q (q (w 0x2843b887590c7a 0x18e00180370eca 0x1561728055015d 0xf439b86830121) (w 0x214058403d8082 0x1ac4549800c8113 0x1ca41d78c5b11b6 0x12fc03f85c106ca)) (q (w 0x196468482430972 0x22c04482f300be 0x1e343c18e7d007a 0xadc21f863d0f22) (w 0x36001865d011e 0xadc49685a30155 0xf6261817b011e 0x202440683c31021))) (q (q (w 0x23c15b800d007a 0x152006c0630006 0xf0c428403d810a 0x212440d884d0f16) (w 0x36001800d00ab 0x20ec40b83c31085 0x343c48003107e 0x21e44858796801b)) (q (w 0xc429863d10be 0x133c5b4400d801a 0xdc3ba87950246 0x47c0b6406390a2) (w 0x121421f879b00a6 0x226107812280ff 0x2243c78e4f1639 0xdc0048123099e)))))) (q (q (q (q (q (w 0x1e32044c00d00c6 0x12dc03f408b82d6 0x224424884b12ea 0xc006800900c6) (w 0x20e40f8884300c7 0x18b403180a91076 0x92006c003001a 0x8415c82b7006e)) (q (w 0xdc3364021801a 0x219c02d8e30804b 0xc004885d1022 0x86006803b0042) (w 0x32fc55d890f05d9 0x18f426b8bd10b16 0x143201dc0030b6a 0x443c640639926))) (q (q (w 0x24463a40118006 0x16d407c892d0396 0x9432e86830022 0xae415b800d0042) (w 0x216400e878c8023 0x70200ec003103e 0x94008801d0076 0x46010800d09ae)) (q (w 0x2da426b8b6f0f1d 0x44031800909ae 0x23da008c021001a 0x17c033401d80b6) (w 0x2142010ca171cae 0x4402a40258022 0x118c495403b8006 0x28c40089e71692)))) (q (q (q (w 0x15fc2e585370c7a 0xec42980091096 0x155c07c80251092 0xc00684610022) (w 0x279c0028b48801b 0x24425857f0b96 0x201c02d80251092 0x4401d8853001a)) (q (w 0x1f408240058006 0x12440c481450296 0x2172006c093000a 0x85400240118006) (w 0x6c2005c7750016 0x1428380a5061a 0x18f422882b9056e 0x1ea012c53708e6))) (q (q (w 0x2b2201dc2b9056e 0x9423986d5097a 0x2c7a02ac537093a 0x1eec029806b0992) (w 0x1642778339056a 0x18e0018483087e 0x9f403a8c0f001d 0x5e41798753007a)) (q (w 0x15425e803b0cb2 0x18c433859b004a 0x18b424180650f2a 0x13bc31e801110da) (w 0x210c002800b1736 0x23c408400b8006 0x12005c8430016 0x2c43c88430102))))) (q (q (q (q (w 0x11cc74888248017 0x181c301865f058e 0x25b4238830f061a 0x2c07c801113f2) (w 0x962df8028801f 0x1dc2014c0370eb1 0x11cc0d8403b806e 0xdc3bb40558a6e)) (q (w 0x1040298a2280cf 0x13ec34983cf096e 0xebc17c86f31592 0x2c541d083a300aa) (w 0x179c1098d2f1552 0x163c02c853706fa 0x106008800b004a 0x3c2c083f30e09))) (q (q (w 0x94015804300da 0x163c436882d0f2a 0x1dd407c8e1902a2 0x2c43c8011006e) (w 0x10401088668017 0x204402d831d0f2a 0x21e401b87750016 0x3d2005c86d105a)) (q (w 0x123c00b801d00ca 0x12007c05b000a 0x12005c00b13ae 0x172c3d8402180c6) (w 0x2640cf40258016 0x3b7c08f804d00a6 0x16424180830f1a 0x2d24185855b0a0e)))) (q (q (q (w 0x63c42c88c3099e 0x172c01b876d0b0a 0x202400180050016 0xaec04640418006) (w 0xbcc134880d0176 0x2aec0128b950e46 0xc2c02085b50a6e 0x142e58b490b0a)) (q (w 0x9615b800b0c7a 0x94001802110ad 0x218c1e1878e8083 0x9402080210016) (w 0x20442f4025856e 0x8cc0d440418006 0x10402c8975096e 0x29a020c00b000a))) (q (q (w 0x1401280410042 0x205c2874021811e 0x2c010883b107e 0x1a041cd40258006) (w 0x2114054800b1076 0xc0108005004a 0x2d4c03685808043 0x1e3401c802b0e0a)) (q (w 0x3e470c88590066 0x84050800b07fa 0xc15b88090006 0xec0068192804b) (w 0x252006c00b056e 0xf0c1b180730192 0x366c65f80050a0e 0x2c2c585b50c7a))))))))) (q (q (q (q (q (q (w 0x198c0c78c4e8057 0x2c00285a5151a 0xb7401540338c7a 0x16d468480f91c32) (w 0xf0c3c180210016 0x3424179800d0066 0x2c01285b50b16 0x45c188400d856e)) (q (w 0x113401e82e500be 0x3402d8017063a 0x96522800a801b 0x941348d19068d) (w 0x1428382f31156 0x34005885f0b6a 0x217c0058abb0006 0x4c2012c003001a))) (q (q (w 0x2b402881850196 0xae0f0800d013a 0x2c2bc83770ad5 0xce006875503c2) (w 0x7dc01985c916e5 0x9f4025805d002a 0xac10f834704d2 0x3442f802101f2)) (q (w 0x22ac2c680030016 0x141c179803d010a 0x217c40980670016 0x1e5c012886900b2) (w 0x2aec001800d000a 0xc006885f0016 0x1a046268238802b 0x1428380a10a1a)))) (q (q (q (w 0x2a012c0030016 0x30642be802101c2 0xae00a8005091e 0x1e3c0488e390e99) (w 0x9407c802b0d02 0x1400a80090042 0x5400580050136 0x2e04f803c800b)) (q (w 0x16c00b8d790039 0x140078005001a 0xb43bc40058006 0x1de2006c0050ed2) (w 0x3e00280370e3a 0x307c1b280531381 0x120c03184ef08aa 0x140018059087e))) (q (q (w 0x17c0ed859a802b 0x1d401f81fb0406 0x3e471c875704fa 0x1e640c78015108e) (w 0x205400380590046 0x3c42a80370ef2 0x4a00ac0050006 0x16c0038059002e)) (q (w 0x6a003c005002a 0xdc3ba4013806e 0x8d40238866802b 0x1d4c0bd80011d62) (w 0x6407c81cb0f2a 0xb44218011002a 0x4600282b7000e 0x21e200ac09d0631))))) (q (q (q (q (w 0x39e453e40118022 0x3200bc59106d6 0x360028037004e 0x9bc03c86e30089) (w 0x92450385f307f2 0x72c59480170bea 0xd43c687910b6a 0x34009801901f2)) (q (w 0x108415b80070b22 0x19a006c0030022 0x36008800d0636 0x3e40248e390ea5) (w 0x204442887750f2a 0x1c0168843006e 0x19a2008c879001a 0xe141be8b5106d6))) (q (q (w 0x14dc23e8aa91152 0x182009c5b50b22 0x2f0c037836b00d2 0x172401840178b22) (w 0x1d1c21280198bea 0x7c41c85b50092 0xc0028591005a 0x12471c874a8037)) (q (w 0x2024424878d01f2 0x1bca00ec0030142 0x297c00c401f85f2 0x16d401b876b0092) (w 0x6600d8591003a 0x5c503826b00f1 0x1e440248737149a 0x5e2da85910f16)))) (q (q (q (w 0x1d2400980011095 0x607c8e39109a 0x27741a782cf064d 0x4e27a83250062) (w 0x5c000867f031e 0xde424a400181f2 0x17d4503826b06fa 0x1d042128a4d178a)) (q (w 0x1e0c403801f0092 0x742da80190002 0xadc00385910036 0x60028011001a) (w 0x214c33f88ab0025 0x60068001000e 0x1c00080870015 0x1400788548003))) (q (q (w 0x25c02e8014800b 0x19f402b802f00a2 0x31646d440078002 0x323c51380910ea6) (w 0x243ba886710a2 0x1c42be867d006e 0x2122005c001000a 0xc00080770116)) (q (w 0x13c02582e0801b 0x2429e80070896 0x402b8b810cfa 0xbcc48340038006) (w 0xe01484c30006 0x19f40488da90e6d 0x108400080710afa 0x323c0f7816b06fa)))))) (q (q (w 0x1e3a003c0030002 0x24001800702d6 0xe00680050002 0x19f45e280910e91) (w 0xdc3b580710afa 0x212c647883906fa 0xc00280010012 0x89d70016)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h92 h96 h100 h106 h120 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4051,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨(R Z189 u100 100),Z1235,(R Z2222 u123 123),(R u96 Z3309 96)⟩,⟨(R Z534 u15 15),(R u62 Z1520 62),(R u79 Z2427 79),Z3661⟩,⟨(R (R Z798 u15 15) u32 32),(R u36 Z1775 36),Z2649,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u36 Z2028 36),(R u121 Z2974 121)⟩,⟨(R u79 Z346 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3415⟩,⟨(R u79 Z557 79),(R u96 (R u79 Z1587 79) 96),Z2475,Z3774⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2700,Z3984⟩⟩,⟨⟨⟨Z88,Z4128,Z88,Z88⟩,(R u85 Z1112 85),(R u121 (R u106 Z2096 106) 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z441 65),Z1358,Z2344,Z3495⟩,⟨(R Z612 u92 92),(R u96 Z1647 96),Z2551,Z3902⟩,⟨Z927,(R u101 Z1901 101),(R u62 Z2771 62),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z489 106),(R u21 Z1461 21),(R Z2406 u15 15),Z3550⟩,⟨Z687,(R u101 (R u65 Z1703 65) 101),Z2613,Z3923⟩,⟨Z972,(R u101 Z1938 101),Z2849,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z289,(R u57 Z1248 57),Z2255,Z3319⟩,⟨Z542,(R (R Z1551 u78 78) u126 126),Z2439,Z3668⟩,⟨(R u79 Z810 79),Z1808,(R u36 Z2655 36),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),Z2046,(R u121 Z2981 121)⟩,⟨Z401,Z1322,(R u101 Z2307 101),Z3425⟩,⟨Z566,Z1592,Z2482,Z3821⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4133,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),(R u106 Z2144 106),(R u121 Z3144 121)⟩,⟨Z455,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2356 106),Z3505⟩,⟨(R Z616 u92 92),(R u96 (R Z1654 u92 92) 96),(R (R Z2565 u58 58) u178 178),Z3909⟩,⟨Z932,(R u37 Z1907 37),Z2806,Z4012⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4151,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1182,Z2188,Z3239⟩,⟨(R u106 Z501 106),(R u85 Z1482 85),(R u79 Z2412 79),Z3608⟩,⟨(R u79 Z759 79),(R u36 Z1725 36),(R (R Z2619 u59 59) u179 179),Z3930⟩,⟨Z985,Z1957,(R Z2854 u120 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4061 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),Z2009,(R u121 Z2934 121)⟩,⟨(R u79 Z331 79),(R u121 Z1271 121),(R u106 Z2262 106),Z3325⟩,⟨Z546,(R (R Z1574 u15 15) u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u96 Z820 96),(R Z1814 u100 100),(R u36 Z2664 36),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4097,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R (R Z2062 u100 100) u120 120),(R Z3099 u123 123)⟩,⟨Z405,(R Z1337 u92 92),(R u101 Z2317 101),Z3449⟩,⟨(R (R Z587 u44 44) u140 140),(R u79 Z1599 79),Z2486,Z3866⟩,⟨Z903,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3999⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4137 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),(R u106 Z2155 106),(R u62 Z3168 62)⟩,⟨Z465,(R (R Z1389 u92 92) u123 123),Z2383,Z3521⟩,⟨(R (R Z642 u5 5) u15 15),(R u96 (R Z1658 u92 92) 96),Z2589,Z3913⟩,⟨Z956,(R u37 Z1913 37),Z2814,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4156,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1208 u20 20) u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3258 u123 123)⟩,⟨Z515,(R u85 Z1493 85),Z2416,Z3612⟩,⟨(R u79 Z773 79),(R u106 Z1756 106),Z2639,Z3934⟩,⟨Z1022,(R u37 Z1961 37),Z2872,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),Z2019,(R u121 Z2942 121)⟩,⟨(R u79 Z335 79),Z1282,Z2276,Z3375⟩,⟨(R u79 Z551 79),(R u96 Z1583 96),Z2466,Z3756⟩,⟨Z830,(R u36 Z1825 36),Z2688,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R (R Z3103 u92 92) u123 123)⟩,⟨(R Z429 u137 137),Z1341,(R u62 Z2332 62),Z3473⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1640 96),Z2511,Z3898⟩,⟨Z922,(R u101 Z1894 101),Z2766,Z4003⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u106 Z2166 106),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z476,(R Z1393 u123 123),Z2390,Z3545⟩,⟨Z674,(R u37 (R u1 Z1677 1) 37),Z2593,(R Z3918 u78 78)⟩,⟨Z968,(R u101 Z1934 101),Z2827,(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z178,(R Z4162 u120 120),Z178,Z178⟩,Z1220,(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨Z522,(R u62 Z1510 62),(R u79 Z2421 79),Z3639⟩,⟨Z788,(R u36 Z1770 36),(R Z2645 u123 123),Z3939⟩,⟨Z1031,(R u37 Z1972 37),(R (R Z2884 u64 64) u184 184),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨(R Z190 u100 100),(R u57 Z1239 57),(R u106 Z2250 106),(R (R Z3311 u120 120) u126 126)⟩,⟨(R Z538 u15 15),(R Z1521 u32 32),(R u79 Z2428 79),Z3663⟩,⟨(R (R Z801 u15 15) u32 32),Z1782,(R u36 Z2650 36),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u36 Z2029 36),(R u121 (R u106 Z2975 106) 121)⟩,⟨(R Z349 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3417⟩,⟨Z558,(R u96 Z1588 96),Z2476,Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),Z3985⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4129 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u121 (R u106 Z2100 106) 121),(R u57 Z3117 57)⟩,⟨(R u65 Z446 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z2345 62),Z3500⟩,⟨Z613,(R u96 Z1648 96),Z2560,Z3904⟩,⟨Z928,(R u101 (R Z1904 u69 69) 101),Z2776,(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z139,Z4148,Z139,Z139⟩,(R u85 Z1170 85),Z2181,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z495 106),(R Z1470 u157 157),(R Z2408 u15 15),Z3551⟩,⟨Z690,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u59 59) u179 179),Z3924⟩,⟨Z980,(R u101 Z1939 101),Z2850,(R (R Z4030 u20 20) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u121 Z2931 121)⟩,⟨(R (R Z294 u69 69) u78 78),(R u57 Z1251 57),Z2256,Z3321⟩,⟨(R u79 Z543 79),Z1553,Z2444,Z3670⟩,⟨(R u96 (R u79 Z811 79) 96),Z1809,Z2658,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),Z2052,(R u121 (R u106 Z2982 106) 121)⟩,⟨Z402,Z1331,(R u101 Z2310 101),Z3427⟩,⟨Z567,(R u79 Z1596 79),Z2483,Z3823⟩,⟨Z883,(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101),Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),(R u106 Z2147 106),(R u121 Z3150 121)⟩,⟨Z459,(R (R Z1367 u59 59) u155 155),(R u106 Z2366 106),Z3506⟩,⟨(R Z617 u92 92),(R u96 (R Z1655 u92 92) 96),(R (R Z2567 u58 58) u178 178),Z3910⟩,⟨Z934,(R u37 Z1908 37),Z2811,Z4015⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4153,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1192,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3241⟩,⟨(R u106 Z505 106),(R u85 Z1487 85),Z2413,Z3609⟩,⟨(R u79 Z768 79),(R u36 Z1728 36),Z2627,Z3931⟩,⟨Z1016,Z1958,(R Z2855 u120 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),Z2011,(R u121 Z2939 121)⟩,⟨Z332,(R u121 Z1274 121),(R u106 Z2265 106),Z3327⟩,⟨Z547,(R (R Z1577 u15 15) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨Z821,(R Z1815 u100 100),Z2675,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4098,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1105 85),(R (R Z2063 u100 100) u120 120),(R (R Z3100 u92 92) u123 123)⟩,⟨Z406,(R Z1338 u92 92),(R u101 Z2320 101),Z3469⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 Z1634 96),Z2487,Z3868⟩,⟨(R Z906 u20 20),(R u101 Z1890 101),Z2753,Z4000⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u106 Z2158 106),(R u62 Z3178 62)⟩,⟨Z470,(R (R Z1390 u92 92) u123 123),Z2385,Z3522⟩,⟨(R (R Z644 u5 5) u15 15),Z1659,Z2590,(R Z3914 u120 120)⟩,⟨(R Z957 u20 20),(R u37 Z1915 37),Z2815,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z172,Z4157,Z172,Z172⟩,(R u96 Z1213 96),Z2201,(R Z3259 u123 123)⟩,⟨Z516,Z1500,(R u79 Z2417 79),Z3613⟩,⟨(R u79 Z774 79),(R u106 Z1758 106),(R Z2641 u123 123),Z3935⟩,⟨Z1025,(R u37 Z1969 37),Z2875,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u36 Z2022 36),(R u121 Z2943 121)⟩,⟨Z336,Z1288,(R u37 Z2278 37),Z3380⟩,⟨Z554,(R u96 Z1584 96),Z2467,Z3765⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1831 36),(R (R Z2694 u100 100) u120 120),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4125,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R u57 Z2083 57),Z3105⟩,⟨(R u65 Z434 65),Z1352,Z2333,Z3488⟩,⟨Z596,(R u96 Z1641 96),(R u121 Z2516 121),Z3899⟩,⟨Z923,(R u101 Z1895 101),(R u62 Z2767 62),Z4004⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),(R u106 Z2167 106),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z481 u42 42),(R u21 Z1449 21),Z2394,Z3546⟩,⟨Z678,(R u37 (R u1 Z1678 1) 37),Z2594,Z3920⟩,⟨Z969,(R u101 Z1935 101),Z2829,(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4164 u120 120),Z179,Z179⟩,(R u96 Z1222 96),(R Z2219 u123 123),Z3296⟩,⟨Z528,Z1517,(R u79 Z2424 79),Z3641⟩,⟨Z790,(R u36 Z1771 36),(R Z2646 u123 123),(R Z3941 u78 78)⟩,⟨(R Z1036 u92 92),(R u37 Z1974 37),(R (R Z2885 u64 64) u184 184),(R Z4046 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4055,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨(R Z270 u5 5),(R u57 Z1242 57),(R u106 Z2252 106),Z3317⟩,⟨(R u79 Z539 79),(R u96 Z1527 96),Z2429,Z3665⟩,⟨(R u79 Z808 79),Z1785,Z2652,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u36 Z2030 36),(R u121 Z2976 121)⟩,⟨Z370,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3422⟩,⟨Z562,(R u96 (R u79 Z1589 79) 96),Z2478,Z3817⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u37 (R u21 Z2716 21) 37),Z3986⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4130,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨(R u65 Z447 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 Z2349 62),Z3501⟩,⟨(R Z614 u92 92),(R u96 Z1652 96),(R (R Z2562 u58 58) u178 178),Z3905⟩,⟨Z929,Z1905,Z2798,(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,(R u85 Z1171 85),Z2183,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z499,(R u85 Z1475 85),Z2409,Z3598⟩,⟨(R Z692 u142 142),Z1712,(R (R Z2616 u59 59) u179 179),Z3926⟩,⟨Z982,(R u101 Z1940 101),Z2851,(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R u121 Z2932 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u121 Z1265 121),Z2259,Z3322⟩,⟨(R u79 Z544 79),Z1566,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3697⟩,⟨(R u79 Z812 79),Z1811,(R u36 Z2659 36),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4095 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R (R Z2058 u100 100) u120 120),Z3052⟩,⟨Z403,(R Z1335 u92 92),(R u101 Z2311 101),Z3443⟩,⟨Z570,Z1597,Z2484,Z3825⟩,⟨Z900,(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),Z3997⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4135,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1141 21),(R u106 Z2152 106),(R Z3155 u126 126)⟩,⟨Z460,Z1381,(R (R Z2379 u78 78) u126 126),Z3517⟩,⟨Z618,(R u96 Z1656 96),Z2583,Z3911⟩,⟨Z936,(R u37 Z1910 37),Z2812,Z4016⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4154 u120 120),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1198,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3246⟩,⟨(R Z506 u78 78),(R u85 Z1488 85),Z2414,Z3610⟩,⟨(R u79 Z771 79),(R Z1737 u42 42),Z2630,Z3932⟩,⟨Z1018,(R u37 Z1959 37),(R Z2856 u120 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u36 Z2016 36),(R u121 Z2940 121)⟩,⟨Z333,(R u121 Z1277 121),Z2268,Z3328⟩,⟨Z548,(R u96 Z1580 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u96 Z822 96),(R u36 Z1819 36),Z2677,(R (R Z3957 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4101,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),Z2064,(R (R Z3101 u92 92) u123 123)⟩,⟨(R u1 Z408 1),Z1339,Z2325,Z3470⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 Z1635 96),Z2488,Z3895⟩,⟨Z920,(R u101 Z1891 101),(R u62 Z2764 62),Z4001⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1154 u151 151),(R u106 Z2164 106),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z471,(R (R Z1391 u92 92) u123 123),Z2387,Z3524⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1666 1) 37),Z2591,Z3915⟩,⟨(R Z959 u20 20),(R u101 Z1932 101),Z2823,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z173,Z4160,Z173,Z173⟩,(R u96 Z1216 96),Z2205,(R Z3260 u123 123)⟩,⟨Z520,Z1506,(R u79 Z2418 79),Z3632⟩,⟨(R u79 Z775 79),(R Z1761 u100 100),(R Z2642 u123 123),(R Z3936 u120 120)⟩,⟨Z1027,(R u37 Z1970 37),(R (R Z2880 u64 64) u184 184),Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4086,Z35,Z35⟩,(R u85 Z1073 85),(R u36 Z2023 36),(R u121 Z2944 121)⟩,⟨(R u79 Z343 79),Z1305,(R u37 Z2281 37),Z3385⟩,⟨(R u79 Z555 79),(R u96 (R u79 Z1585 79) 96),Z2472,Z3769⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z2698 u100 100) u120 120),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),(R Z2086 u42 42),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u65 Z437 65),Z1353,(R u62 Z2339 62),Z3489⟩,⟨Z600,(R u96 Z1642 96),Z2537,(R Z3900 u20 20)⟩,⟨Z924,(R u101 Z1896 101),(R u62 Z2768 62),Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4144 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R u106 Z2168 106),Z3211⟩,⟨(R Z484 u42 42),(R u21 Z1452 21),Z2399,Z3547⟩,⟨Z683,(R u101 (R u65 Z1692 65) 101),Z2607,Z3921⟩,⟨Z970,(R u101 Z1936 101),Z2830,(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z181,Z4166,Z181,Z181⟩,(R u96 Z1225 96),(R Z2220 u123 123),(R u96 Z3297 96)⟩,⟨Z532,(R u62 Z1518 62),Z2425,Z3644⟩,⟨Z792,(R u36 Z1773 36),Z2647,(R Z3942 u78 78)⟩,⟨(R Z1037 u92 92),(R Z1983 u167 167),(R u57 Z2923 57),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4056,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1048 21),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨Z285,(R u57 Z1245 57),(R u106 Z2253 106),Z3318⟩,⟨Z541,(R u96 Z1537 96),Z2435,Z3666⟩,⟨(R u96 (R u79 Z809 79) 96),Z1791,(R u36 Z2653 36),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),Z2031,(R u121 (R u106 Z2980 106) 121)⟩,⟨Z400,Z1319,(R u101 Z2304 101),Z3424⟩,⟨Z565,(R u79 Z1591 79),Z2480,Z3820⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3990⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨(R u65 Z449 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2351 u42 42),Z3503⟩,⟨(R Z615 u92 92),(R u96 (R Z1653 u92 92) 96),(R (R Z2563 u58 58) u178 178),Z3908⟩,⟨Z930,(R u37 Z1906 37),(R (R Z2803 u120 120) u126 126),Z4011⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4150 u120 120),(R u36 Z148 36),(R u36 Z148 36)⟩,Z1180,Z2185,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z500 106),(R u85 Z1481 85),Z2411,Z3603⟩,⟨(R Z695 u142 142),(R u36 Z1724 36),(R (R Z2618 u59 59) u179 179),Z3927⟩,⟨Z983,(R u101 Z1941 101),Z2852,(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u101 Z2000 101),(R u121 Z2933 121)⟩,⟨(R (R Z322 u5 5) u15 15),(R u121 Z1268 121),(R u106 Z2261 106),Z3323⟩,⟨(R u79 Z545 79),Z1571,(R (R Z2457 u44 44) u176 176),Z3703⟩,⟨(R u96 (R u79 Z813 79) 96),(R Z1813 u100 100),(R u36 Z2661 36),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4096 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R (R Z2060 u100 100) u120 120),Z3095⟩,⟨Z404,(R Z1336 u92 92),(R u101 Z2316 101),Z3447⟩,⟨Z576,(R u79 Z1598 79),Z2485,Z3854⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3998⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),(R u106 Z2154 106),(R u62 Z3166 62)⟩,⟨Z462,Z1384,Z2382,Z3519⟩,⟨(R (R Z640 u5 5) u15 15),(R u96 (R Z1657 u92 92) 96),Z2588,Z3912⟩,⟨Z954,(R u37 Z1911 37),Z2813,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4155 u120 120),(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R Z1203 u20 20) u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3252⟩,⟨Z512,(R u85 Z1490 85),(R u79 Z2415 79),Z3611⟩,⟨(R u79 Z772 79),(R u106 Z1755 106),Z2636,Z3933⟩,⟨Z1019,(R u37 Z1960 37),Z2862,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u36 Z2017 36),(R u121 Z2941 121)⟩,⟨(R u79 Z334 79),(R u121 Z1280 121),(R Z2274 u100 100),Z3352⟩,⟨(R u79 Z550 79),(R u96 (R u79 Z1582 79) 96),Z2462,Z3754⟩,⟨(R u96 Z823 96),(R u36 Z1822 36),Z2682,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R (R Z3102 u92 92) u123 123)⟩,⟨(R u1 Z415 1),(R Z1340 u92 92),Z2329,Z3471⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1636 96),(R u57 Z2490 57),(R Z3896 u78 78)⟩,⟨Z921,(R u101 Z1892 101),Z2765,Z4002⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R u106 Z2165 106),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z473,(R (R Z1392 u92 92) u123 123),Z2388,Z3525⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1672 1) 37),Z2592,Z3917⟩,⟨Z967,(R u101 Z1933 101),Z2824,(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z175,Z4161,Z175,Z175⟩,(R u96 Z1219 96),Z2214,(R Z3262 u123 123)⟩,⟨Z521,(R u62 Z1507 62),Z2420,Z3635⟩,⟨Z777,Z1765,(R Z2644 u123 123),Z3937⟩,⟨Z1028,(R u37 Z1971 37),(R (R Z2881 u64 64) u184 184),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2025,(R (R u121 Z2945 121) u123 123)⟩,⟨(R u79 Z344 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3412⟩,⟨(R u79 Z556 79),(R u96 Z1586 96),Z2473,Z3773⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z2699 u100 100) u120 120),Z3983⟩⟩,⟨⟨⟨Z87,Z4127,Z87,Z87⟩,(R u85 Z1111 85),(R u121 (R u106 Z2093 106) 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u65 Z440 65),Z1355,(R u62 Z2343 62),Z3491⟩,⟨Z609,(R u96 Z1646 96),Z2541,Z3901⟩,⟨Z925,(R u101 Z1898 101),(R u62 Z2770 62),Z4007⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),(R u106 Z2169 106),Z3231⟩,⟨Z488,(R u21 Z1456 21),(R Z2404 u15 15),Z3548⟩,⟨Z684,(R u101 (R u65 Z1698 65) 101),Z2610,(R Z3922 u20 20)⟩,⟨Z971,(R u101 Z1937 101),Z2832,(R Z4028 u20 20)⟩⟩,⟨⟨Z184,(R Z1231 u120 120),(R Z2221 u123 123),(R u96 Z3300 96)⟩,⟨(R Z533 u15 15),(R u62 Z1519 62),(R u79 Z2426 79),Z3645⟩,⟨Z795,(R u36 Z1774 36),Z2648,(R (R Z3943 u20 20) u78 78)⟩,⟨(R Z1039 u92 92),(R u101 Z1985 101),(R u57 Z2924 57),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
