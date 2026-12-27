import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s2722927 : Store4 := (node (node (node (node (node (lf 57349) (lf 8781505959783715618958) (lf 68725718605909) (lf 3309933)) (node (lf 44532435656713) (lf 35738221977645) (lf 9076870068535266394278) (lf 17046986878)) (node (lf 17593863929864) (lf 1614019) (lf 2023669) (lf 125358687682646)) (node (lf 127005875314855) (lf 5436465223) (lf 3187075) (lf 127005875314855))) (node (node (lf 2483200005) (lf 11879653521) (lf 14967070935) (lf 9664364560)) (node (lf 29138736029701) (lf 12953559213) (lf 16712016101) (lf 13087703092)) (node (lf 103364428988556) (lf 1630279) (lf 16443547829) (lf 138553901154406)) (node (lf 1044931881915957384) (lf 8781650092566125265038) (lf 3211553) (lf 1044931881915957384))) (node (node (lf 2617434119) (lf 1098981675319574692) (lf 14967054545) (lf 125354526933016)) (node (lf 47830433718291) (lf 11732417495893935570990) (lf 15906676941) (lf 12214689846)) (node (lf 319523) (lf 57179973926920) (lf 136905574121688) (lf 319523)) (node (lf 3288703013) (lf 712723) (lf 3326251) (lf 3288703013))) (node (node (lf 92918464454791) (lf 1107989974220161174) (lf 9003074085041039229092) (lf 1597603)) (node (lf 118209782161559) (lf 17114325167) (lf 17114718415) (lf 14362894422)) (node (lf 125905424130181) (lf 5436448837) (lf 1139548161054572732) (lf 125905424130181)) (node (lf 4228259887) (lf 1108007568553853078) (lf 3342667) (lf 4228259887)))) (node (node (node (lf 1106053) (lf 1369121227842879504) (lf 16980353243) (lf 3285391)) (node (lf 936845489248256136) (lf 11658630518499585720364) (lf 9076870067985174806694) (lf 1597608)) (node (lf 118757524684948) (lf 5704884293) (lf 2056439) (lf 136353804124246)) (node (lf 127005875298439) (lf 7449731143) (lf 3260675) (lf 127005875298439))) (node (node (lf 11074084997) (lf 12550840499) (lf 17114587351) (lf 136349106503696)) (node (lf 10182981044251920580612) (lf 139100905971885) (lf 893035) (lf 126455917625396)) (node (lf 120958896734348) (lf 6912794631) (lf 16712130743) (lf 16912449643)) (node (lf 876603) (lf 1513254010252525584) (lf 3227941) (lf 876603))) (node (node (lf 11208302727) (lf 1098981675319459988) (lf 14899970264) (lf 136349643374616)) (node (lf 47832446984211) (lf 106115691372719) (lf 15906480301) (lf 139650191573046)) (node (lf 1859747) (lf 876623) (lf 17114816731) (lf 1859747)) (node (lf 7315234853) (lf 5704818709) (lf 3277117) (lf 7315234853))) (node (node (lf 92919001391241) (lf 1531963) (lf 9003074085041038983332) (lf 14362632278)) (node (lf 12282159239) (lf 35738356162593) (lf 140203773452463) (lf 1925315)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 2089087) (lf 6641602578041397330052)) (node (lf 7449468967) (lf 16711884953) (lf 3227987) (lf 7449468967)))) (node (node (node (lf 1335431) (lf 11879702673) (lf 1810637) (lf 3187075)) (node (lf 1812127763) (lf 12953559227) (lf 8121032807) (lf 15436415078)) (node (lf 1269907) (lf 5704818693) (lf 2056371) (lf 15301697636)) (node (lf 97318121824421) (lf 14027448519) (lf 3350935) (lf 97318121824421))) (node (node (lf 13221601413) (lf 1482805) (lf 2089183) (lf 10939990040)) (node (lf 12147925139) (lf 1564735) (lf 1925347) (lf 138550545711156)) (node (lf 122056126677134) (lf 127008023109831) (lf 16577781975) (lf 138555109113976)) (node (lf 1532077) (lf 1712333) (lf 3211559) (lf 1532077))) (node (node (lf 13355901063) (lf 4161200150) (lf 15504023779) (lf 1376419)) (node (lf 10268893331) (lf 140200686117039) (lf 1957999) (lf 125357211287616)) (node (lf 55528894275589) (lf 1679555) (lf 68726792364093) (lf 55528894275589)) (node (lf 15906250925) (lf 6376054807) (lf 3293509) (lf 15906250925))) (node (node (lf 13758505101) (lf 16845873339) (lf 60480119693350) (lf 15436374118)) (node (lf 7896026202252887867526) (lf 35738289045536) (lf 16040730801) (lf 14362001492)) (node (lf 56628540203047) (lf 15906513101) (lf 8523595838) (lf 56628540203047)) (node (lf 11879702695) (lf 761947) (lf 3277149) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 12953460909) (lf 69825364451415) (lf 11275468816)) (node (lf 1220629) (lf 16980091067) (lf 128108608659625) (lf 16912810108)) (node (lf 14698373275) (lf 11953940565911115702276) (lf 16712114405) (lf 139653278580836)) (node (lf 792726454291169416) (lf 16040714439) (lf 3277079) (lf 792726454291169416))) (node (node (lf 1105927) (lf 3557064724) (lf 140202699579599) (lf 105563317338136)) (node (lf 12147925125) (lf 69823350956087) (lf 68726792429613) (lf 12214501430)) (node (lf 35736342700049) (lf 1035941177349128326) (lf 1121531563521933528) (lf 35736342700049)) (node (lf 1532067) (lf 712789) (lf 3195179) (lf 1532067))) (node (node (lf 1140924423) (lf 135802505322663) (lf 59380608049188) (lf 12215148598)) (node (lf 12282175639) (lf 17114325179) (lf 13503584176538449985582) (lf 136352327729216)) (node (lf 95119098552453) (lf 1925327) (lf 68726725247036) (lf 95119098552453)) (node (lf 15906218125) (lf 1108007568621101254) (lf 3195211) (lf 15906218125))) (node (node (lf 13892722831) (lf 1548349) (lf 131407277777095) (lf 16643981347)) (node (lf 18143619751945) (lf 12953567420) (lf 1071986469257216176) (lf 1925204)) (node (lf 100617059377319) (lf 14832738445) (lf 1148555359906676926) (lf 100617059377319)) (node (lf 11745419407) (lf 14967087323) (lf 3293535) (lf 11745419407))))) (node (node (node (node (lf 155653) (lf 1450033) (lf 68725718556749) (lf 3342701)) (node (lf 792713258540826760) (lf 68723839311925) (lf 8781695141208057757862) (lf 12080971828)) (node (lf 119307280490633) (lf 1630403) (lf 2056437) (lf 126458199326806)) (node (lf 127004935774343) (lf 6376005711) (lf 3195139) (lf 127004935774343))) (node (node (lf 4630683653) (lf 12953460881) (lf 17114587355) (lf 117657408552976)) (node (lf 46730922074117) (lf 139101174472877) (lf 15638241449) (lf 12080283700)) (node (lf 120956615032972) (lf 6912860231) (lf 17114800375) (lf 139653412798566)) (node (lf 1044931881915941000) (lf 1712209) (lf 3293473) (lf 1044931881915941000))) (node (node (lf 4764917767) (lf 1098981675319574676) (lf 14832836817) (lf 126454038577176)) (node (lf 30238247673863) (lf 106115691405495) (lf 15906676909) (lf 15772074038)) (node (lf 1351843) (lf 57179973910536) (lf 17114833147) (lf 1351843)) (node (lf 4094042157) (lf 745491) (lf 3178801) (lf 4094042157))) (node (node (lf 92919001325703) (lf 1107986125593821334) (lf 8707908163813707907236) (lf 688163)) (node (lf 12282159251) (lf 9371810785588751548590) (lf 17114718383) (lf 15302418532)) (node (lf 99517413499013) (lf 6241787981) (lf 1139548160517701820) (lf 99517413499013)) (node (lf 7449485359) (lf 16711885015) (lf 3178833) (lf 7449485359)))) (node (node (node (lf 1204357) (lf 106114751783081) (lf 1810651) (lf 3309935)) (node (lf 936845489248239752) (lf 11658900736126696767532) (lf 1908841) (lf 1376340)) (node (lf 118757524684936) (lf 6778626117) (lf 2023651) (lf 138552827412566)) (node (lf 6715398561535624495238) (lf 7449862223) (lf 3293443) (lf 6715398561535624495238))) (node (node (lf 13221568645) (lf 12148170899) (lf 1827031) (lf 138548129792016)) (node (lf 10182981059645083369476) (lf 16980091061) (lf 909419) (lf 12080472116)) (node (lf 10403111055) (lf 56630687948871) (lf 17114783975) (lf 16913358972)) (node (lf 10994736881380318609442) (lf 1712335) (lf 3309861) (lf 10994736881380318609442))) (node (node (lf 13355786375) (lf 1499191) (lf 14899970256) (lf 138548666662936)) (node (lf 47832446984199) (lf 12953575607) (lf 139104127590605) (lf 13087801408)) (node (lf 1351717) (lf 876635) (lf 17114816699) (lf 1351717)) (node (lf 7315365933) (lf 51132995510293) (lf 3211583) (lf 7315365933))) (node (node (lf 684626317392527492) (lf 4228358203) (lf 1892455) (lf 15301640227)) (node (lf 14429642887) (lf 35738221944865) (lf 9372022478413690945710) (lf 16644595832)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 69826438225983) (lf 8412490009117514285188)) (node (lf 4228243471) (lf 136354006220952) (lf 3277139) (lf 4228243471)))) (node (node (node (lf 1597575) (lf 106114751766697) (lf 2072797) (lf 3219847)) (node (lf 10134659219) (lf 139101174472891) (lf 8121032805) (lf 1376363)) (node (lf 1532059) (lf 6778560517) (lf 1859763) (lf 15772450916)) (node (lf 92919941079177) (lf 14966989007) (lf 3178773) (lf 92919941079177))) (node (node (lf 11074183301) (lf 33538661720085) (lf 140202699612375) (lf 11275534360)) (node (lf 10268876933) (lf 35738356244535) (lf 2056427) (lf 139650057355316)) (node (lf 122058542629014) (lf 118211393151111) (lf 16577781943) (lf 139654620758136)) (node (lf 1925293) (lf 14027432081) (lf 3227943) (lf 1925293))) (node (node (lf 13356032135) (lf 3691298838) (lf 1876069) (lf 12080021539)) (node (lf 100615582834835) (lf 17114341567) (lf 69826438291535) (lf 126456722931776)) (node (lf 10773132750418740527108) (lf 1925325) (lf 8389492828) (lf 10773132750418740527108)) (node (lf 12684992677) (lf 51682885550102) (lf 3211591) (lf 12684992677))) (node (node (lf 918828891648401540) (lf 12819325083) (lf 57181517430822) (lf 1925155)) (node (lf 1253401) (lf 35738154827808) (lf 15906513073) (lf 15301640276)) (node (lf 56628540137479) (lf 14832738501) (lf 1148555360443678942) (lf 56628540137479)) (node (lf 12819243183) (lf 6241869851) (lf 3293533) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 69825364418639) (lf 98965710602256)) (node (lf 29138736029715) (lf 106115557138605) (lf 16712016103) (lf 17047027838)) (node (lf 10403094669) (lf 125907840311429) (lf 16712114357) (lf 15435915366)) (node (lf 1044931881915957412) (lf 13893165199) (lf 3293463) (lf 1044931881915957412))) (node (node (lf 1543577607) (lf 32988905898004) (lf 14967038159) (lf 13087473688)) (node (lf 810731505810817156) (lf 69823350956079) (lf 13429720636300764741676) (lf 117659958689846)) (node (lf 158333969637392) (lf 57179973926980) (lf 136905708437736) (lf 158333969637392)) (node (lf 1925307) (lf 745557) (lf 3244331) (lf 1925307))) (node (node (lf 1677795335) (lf 135801968320663) (lf 57181383196708) (lf 12885426211)) (node (lf 14429659287) (lf 12819292335) (lf 17114718439) (lf 138551351017536)) (node (lf 125905692598437) (lf 1794243) (lf 139104127525053) (lf 125905692598437)) (node (lf 8707709976289488437388) (lf 999917878962077846) (lf 3244363) (lf 8707709976289488437388))) (node (node (lf 13892706439) (lf 35738222026805) (lf 128108608413863) (lf 16644333688)) (node (lf 17593863946260) (lf 106115624304816) (lf 130857723101360) (lf 16643981396)) (node (lf 96218610196615) (lf 15906480269) (lf 1148553160883421374) (lf 96218610196615)) (node (lf 12819226767) (lf 16846119067) (lf 3318163) (lf 12819226767))))) (node (node (node (node (lf 155655) (lf 35737416622097) (lf 1567303803656110156) (lf 3211631)) (node (lf 936828446616682632) (lf 68723839311917) (lf 9076843046387410583718) (lf 12215189558)) (node (lf 84122707067016) (lf 1859779) (lf 2007267) (lf 14362173526)) (node (lf 127005875364007) (lf 7449747535) (lf 3227907) (lf 127005875364007))) (node (node (lf 4630814725) (lf 7084346957107568115856) (lf 1827035) (lf 125353990062096)) (node (lf 46732801155093) (lf 16980123837) (lf 136904835899561) (lf 117659824472116)) (node (lf 120958896783508) (lf 6912925767) (lf 16712130791) (lf 16643981419)) (node (lf 483375) (lf 5436465169) (lf 3178789) (lf 483375))) (node (node (lf 4765048839) (lf 1098977826827436180) (lf 122060556402896) (lf 10201423896)) (node (lf 47830433718279) (lf 12953575611) (lf 16980484301) (lf 136351656640566)) (node (lf 1368227) (lf 745549) (lf 16980599003) (lf 1368227)) (node (lf 7315267629) (lf 1522266157846528018) (lf 3211569) (lf 7315267629))) (node (node (lf 92918464454789) (lf 1107989974220062870) (lf 9003056068993060733092) (lf 1335380)) (node (lf 14429642899) (lf 1581121) (lf 16040714415) (lf 15436636262)) (node (lf 125906229502117) (lf 7315529805) (lf 9335178535360133824700) (lf 125906229502117)) (node (lf 4228243495) (lf 14564384921) (lf 3211601) (lf 4228243495)))) (node (node (node (lf 1335429) (lf 11879702697) (lf 16980353243) (lf 3342703)) (node (lf 1543675923) (lf 11658900734477227950124) (lf 66527500755045) (lf 14362673238)) (node (lf 118757524668552) (lf 5167947781) (lf 2023603) (lf 139652339056726)) (node (lf 8486285992611741450374) (lf 7449731087) (lf 3318163) (lf 8486285992611741450374))) (node (node (lf 10000375941) (lf 12550856883) (lf 17114587343) (lf 139647641436176)) (node (lf 10268876947) (lf 16980091053) (lf 1941739) (lf 15772057652)) (node (lf 14966841499) (lf 56630687883271) (lf 17114783959) (lf 17046683755)) (node (lf 1433773) (lf 14027448465) (lf 3326245) (lf 1433773))) (node (node (lf 13355835527) (lf 34638307581975) (lf 14899937488) (lf 139648178307096)) (node (lf 10256777027746147745798) (lf 140200686117047) (lf 139104127590573) (lf 12885590080)) (node (lf 29140078338053) (lf 1486246157188972620) (lf 16846119099) (lf 29140078338053)) (node (lf 11879686309) (lf 50583239688212) (lf 3326271) (lf 11879686309))) (node (node (lf 9731940485) (lf 34088887476250) (lf 61029808136231) (lf 15302156388)) (node (lf 14429905047) (lf 35738289143856) (lf 16040960209) (lf 16913031292)) (node (lf 8412526040113556504708) (lf 14027432133) (lf 8523726942) (lf 8412526040113556504708)) (node (lf 7449600047) (lf 1794139) (lf 3178845) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 16980353229) (lf 83572547584016)) (node (lf 10403094675) (lf 12685107381) (lf 15638257893) (lf 1925288)) (node (lf 1794203) (lf 55531042086981) (lf 1126035163149254834) (lf 136354743648356)) (node (lf 97318121824393) (lf 14027448463) (lf 3277077) (lf 97318121824393))) (node (node (lf 13221666949) (lf 4026966052) (lf 14967070935) (lf 98966247473176)) (node (lf 12147957909) (lf 69823350956091) (lf 1941613) (lf 105565330604086)) (node (lf 122058542629006) (lf 127008023044231) (lf 16577650871) (lf 139654889193596)) (node (lf 1433763) (lf 14027432081) (lf 3309863) (lf 1433763))) (node (node (lf 7305658333200028598407) (lf 100617327796375) (lf 59930162274341) (lf 12080930868)) (node (lf 118207768879251) (lf 12819325111) (lf 69826438291503) (lf 12885778496)) (node (lf 10773348923200854310916) (lf 1695939) (lf 8389492796) (lf 10773348923200854310916)) (node (lf 15906218149) (lf 122610110881991) (lf 3342663) (lf 15906218149))) (node (node (lf 9731956871) (lf 16845889723) (lf 495453140528185382) (lf 1335403)) (node (lf 18143619768341) (lf 106115624304816) (lf 130857723298000) (lf 15435874388)) (node (lf 10846928735012479320070) (lf 15906480325) (lf 1148555360443678910) (lf 10846928735012479320070)) (node (lf 16040468655) (lf 778331) (lf 3211615) (lf 16040468655)))) (node (node (node (lf 1409359877) (lf 106114751733905) (lf 1576312102422495310) (lf 100065222246416)) (node (lf 46730922074131) (lf 12953559221) (lf 15638257833) (lf 100067638165556)) (node (lf 12684845205) (lf 112163408068740) (lf 16980549861) (lf 15772467302)) (node (lf 8560081976655523119240) (lf 14966972559) (lf 3162395) (lf 8560081976655523119240))) (node (node (lf 2617319431) (lf 103915996881045) (lf 17114587351) (lf 10201235480)) (node (lf 1237015) (lf 69823216705591) (lf 13429788191944845393964) (lf 125356540198966)) (node (lf 1335331) (lf 43985163288584) (lf 136905708437720) (lf 1335331)) (node (lf 1053944579064430754) (lf 696339) (lf 3260715) (lf 1053944579064430754))) (node (node (lf 1677795333) (lf 855784546461073558) (lf 486445941139210276) (lf 12886237248)) (node (lf 100615582834823) (lf 140200551833775) (lf 16040911055) (lf 139650862661696)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 1139548161054703836) (lf 99517145063557)) (node (lf 1433647) (lf 1108007568621101206) (lf 3260747) (lf 1433647))) (node (node (lf 927837190414786694) (lf 68723839311931) (lf 131407143297191) (lf 16912769148)) (node (lf 13745371906056) (lf 12953567408) (lf 130857454665904) (lf 16912449620)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 9408965512754617893054) (lf 127005338443943)) (node (lf 16040583343) (lf 1126021967399051418) (lf 3342687) (lf 16040583343))))) (node (node (node (node (lf 1161947396767268868) (lf 35737416605713) (lf 1567320846287716428) (lf 3244399)) (node (lf 936845489248256140) (lf 68723570810925) (lf 9076870068535266164902) (lf 12886278208)) (node (lf 972861642219094152) (lf 1613893) (lf 2007219) (lf 15772336214)) (node (lf 127005338427527) (lf 6375989319) (lf 3252619) (lf 127005338427527))) (node (node (lf 10000343173) (lf 12282405043) (lf 14967038159) (lf 15771762704)) (node (lf 46732801122309) (lf 12685058221) (lf 16712016041) (lf 125356405981236)) (node (lf 120958896783500) (lf 5839052807) (lf 16712130775) (lf 16644923512)) (node (lf 876591) (lf 5436448785) (lf 3195173) (lf 876591))) (node (node (lf 10134560903) (lf 9002857884217955877012) (lf 122060556402896) (lf 15771828248)) (node (lf 47832447000599) (lf 140200686117051) (lf 16980484269) (lf 138550679928886)) (node (lf 1466531) (lf 876621) (lf 16980598971) (lf 1466531)) (node (lf 4094009381) (lf 6241820693) (lf 3178813) (lf 4094009381))) (node (node (lf 92919001325701) (lf 9076653868811560468630) (lf 9003074083391570215076) (lf 14362001443)) (node (lf 118209782145171) (lf 35738356260897) (lf 140203773452495) (lf 1597547)) (node (lf 125906229436549) (lf 6241755205) (lf 1139544861982818492) (lf 125906229436549)) (node (lf 3154436111) (lf 136903762043033) (lf 3293521) (lf 3154436111)))) (node (node (node (lf 1597573) (lf 12953460911) (lf 16980353229) (lf 3252619)) (node (lf 172051) (lf 106115557187765) (lf 7047274597) (lf 15302197348)) (node (lf 155037179535378) (lf 6778691653) (lf 2056419) (lf 126459138850916)) (node (lf 8486322024707295297670) (lf 4058707078566841466894) (lf 3326211) (lf 8486322024707295297670))) (node (node (lf 11074117765) (lf 12282388627) (lf 1827023) (lf 10200834072)) (node (lf 99516071190675) (lf 9298023808194401697964) (lf 1958123) (lf 136351522422836)) (node (lf 104463940632718) (lf 12027736550504854511622) (lf 17114783927) (lf 17047576702)) (node (lf 1417379) (lf 14027448465) (lf 3162407) (lf 1417379))) (node (node (lf 11208417415) (lf 4161200166) (lf 14765719760) (lf 1376291)) (node (lf 10256777044238822162438) (lf 12953575599) (lf 9298226494919463764140) (lf 117660629778496)) (node (lf 55528894341157) (lf 1695949) (lf 2072701) (lf 55528894341157)) (node (lf 12685025453) (lf 1761367) (lf 3350935) (lf 12685025453))) (node (node (lf 11611021453) (lf 12819341499) (lf 60480119693382) (lf 15435874339)) (node (lf 118209782145159) (lf 35738289143840) (lf 16040960177) (lf 17047249022)) (node (lf 1368103) (lf 14832771277) (lf 8523726910) (lf 1368103)) (node (lf 4058562945784431820814) (lf 6376104027) (lf 3195229) (lf 4058562945784431820814)))) (node (node (node (lf 1597587) (lf 11879686313) (lf 1826911) (lf 10939924496)) (node (lf 801725406134829203) (lf 139100906021045) (lf 136904835916005) (lf 16644374648)) (node (lf 14698373275) (lf 55531042021381) (lf 16980582645) (lf 138553766936676)) (node (lf 128104984289447) (lf 14966972615) (lf 3227927) (lf 128104984289447))) (node (node (lf 13221798021) (lf 4026966036) (lf 17114587355) (lf 100065759117336)) (node (lf 99516071190661) (lf 35738356211759) (lf 68726792429645) (lf 13087719478)) (node (lf 122058542596238) (lf 963883583311200390) (lf 2039929) (lf 122058542596238)) (node (lf 1925295) (lf 1712273) (lf 3162411) (lf 1925295))) (node (node (lf 1122313) (lf 105015642742935) (lf 59380608049220) (lf 12214255651)) (node (lf 10268893319) (lf 140200551866551) (lf 13503516619794991923246) (lf 15772155968)) (node (lf 99517413531813) (lf 1794255) (lf 8389361724) (lf 99517413531813)) (node (lf 15906349229) (lf 122609976533143) (lf 3162443) (lf 15906349229))) (node (node (lf 11745239183) (lf 9224227824150620029082) (lf 60480052314150) (lf 1925283)) (node (lf 18143619768329) (lf 106115624304816) (lf 130857723297968) (lf 876628)) (node (lf 10847144907794593103878) (lf 13758931085) (lf 1148555360443547838) (lf 10847144907794593103878)) (node (lf 12819226791) (lf 6376087579) (lf 3244383) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 12953460905) (lf 1576329145188302926) (lf 13087408144)) (node (lf 46732801122323) (lf 139101174472885) (lf 136904835915945) (lf 105565196386356)) (node (lf 14832328853) (lf 125357547602052) (lf 16980549813) (lf 136354877866086)) (node (lf 1044928033423917192) (lf 16040714383) (lf 3195163) (lf 1044928033423917192))) (node (node (lf 4764803079) (lf 846776247694688404) (lf 17114587343) (lf 117657945423896)) (node (lf 30238247673875) (lf 69823216672815) (lf 16980484325) (lf 126456051843126)) (node (lf 303139) (lf 57179302821896) (lf 136905708339416) (lf 303139)) (node (lf 1417261) (lf 745559) (lf 3309867) (lf 1417261))) (node (node (lf 1677860873) (lf 1107989974220161190) (lf 9003074085041039229124) (lf 1597475)) (node (lf 118207768879239) (lf 17114325175) (lf 16040911023) (lf 1597524)) (node (lf 125906229469349) (lf 1679437) (lf 1139548161054703804) (lf 125906229469349)) (node (lf 3288719399) (lf 1108004270018969750) (lf 3293515) (lf 3288719399))) (node (node (lf 1187857) (lf 68723570860085) (lf 9076870068535266394310) (lf 17046683683)) (node (lf 17593863946248) (lf 12953551024) (lf 129757943038128) (lf 17046683732)) (node (lf 100616656707719) (lf 1695823) (lf 3162371) (lf 100616656707719)) (node (lf 16040452239) (lf 1810525) (lf 3178861) (lf 16040452239))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x97612e850d04c9 0x8fe11f85070491 0x58e05c8163054e 0x8fa124c22704c1) (w 0x6f2132c0b902ba 0x1ca163c2c705a2 0x140c2b142d186ee 0x29411b45638ace)) (q (w 0x14b421c83d88acf 0x118c28284688e6f 0x16042d2815488c7 0x1f2234c0070afe) (w 0x144c240473983fe 0x17c07f473b8a1a 0x10bc212835c8e7b 0x1d0629683dc8e7f))) (q (q (w 0x1d0e08880b10241 0x34606880d70031 0x1d1635884bf0d4d 0x6f23a3c5090ab9) (w 0x14fa162c2c5059e 0x176229fc5410a02 0x150c2b045418c26 0x1d2e17081bc8e93)) (q (w 0x9823a6c2df04b9 0x117a3a7c52f05be 0x14d41304751897e 0x1d5628b853c8ea7) (w 0x157a3abc42b07b9 0x1c4c0de47598a86 0x1d6e0a1815702be 0x1523aec2b90ae1)))) (q (q (q (w 0x184c2cf475f8306 0x1d8628682428b3f 0x93a3b1c2130379 0xbfa0f3c1eb03ce) (w 0x12fc2b141eb843e 0x16362c6859a8ecb 0xd342df85fb0bbd 0x149c29e459b8356)) (q (w 0x1da60bf82628ecf 0x15b23b5c22b0485 0x87c17b438d871a 0x1db60ab823e85ef) (w 0x17060d585910b81 0x1dbe165817f04b9 0x1dc6155851f0ac1 0x165a3b9c5470379))) (q (q (w 0x89c12145978c1e 0x1dde0e681bc8eeb 0x1bae33d86eb0031 0x1de620a84c50ac5) (w 0x8bc3bdc111012d 0x1dfe15582428efb 0x6f23c0c17904b9 0xae4178478385ae)) (q (w 0x1e1e21583da8f0b 0xff23c4c4bf09e9 0x103c222478b8a8a 0x16fe2df81aa8f1b) (w 0x1dc229ec5230a79 0xe64275478f8826 0xfe41b9835c89d7 0xfe6226844f072e))))) (q (q (q (q (w 0xbf23c8c5070ab9 0x1b840684793843e 0x98a068c0db0cd2 0x5140a386590a6a) (w 0x89c28f877e8f2b 0x1e5e15c824e8eff 0x18123ccc54d0a29 0x135c3cdc34d0a82)) (q (w 0x1e7e2a185728f3b 0x6f23d0c60f0b09 0x176a14bc2970552 0x1e861a680070f42) (w 0x15523d1c2830aa9 0x10341fe47a584f2 0xab40de47a7822a 0x9cc17142998532))) (q (q (w 0x163a156c1370262 0x2641e6458f8b22 0x1ea625a85528b23 0x15343d5c22d0a29) (w 0x1dae058876a8f5b 0x14ea3d7c22d0379 0x149429d47b18a36 0x1ed614185568f67)) (q (w 0x14ea3dbc2c305f1 0xc3c36847b98a2e 0x1ef6158824e8f77 0xe5c3dfc303066d) (w 0xd723e0c053087a 0x13f427b83910992 0x140c29d44c98606 0x11ec29287c10ae6)))) (q (q (q (w 0x74427a447d88fa 0xe5c19b47c189fa 0xe5e2a581bc866f 0xbfc17e82a10589) (w 0x1f1605e80fe8f87 0x159a3e3c30f0799 0x1f1c35e47c98506 0x1f3605287c68f97)) (q (w 0x16162c38585000d 0x161e0fb81f105f5 0x13dc27e8371099d 0x1f4608981328f9f) (w 0x1af23e9c30f0d4d 0xda42a947d5861e 0x6143d782608faf 0x89c12047af828a))) (q (q (w 0x1f6e0be81bc8fb3 0x8e23eec2b10add 0x1ed434147df814a 0x16ec0d547e18d0e) (w 0x176e2ed834c8b77 0x6f23f1c28f0379 0x4a23f2c2a7052a 0x74c12147e787fe)) (q (w 0x1fae08982768fd3 0x11823f6c05f0c31 0x15fc00347ef899a 0xac4124457f8b02) (w 0xe5e25983968b03 0x1a1a3f8c13f0fbd 0x4541ae47f38302 0x2f404c80fa8feb)))))) (q (q (q (q (q (w 0x1fe62a185748fef 0x21a3fdc0a10201 0x18442ce47fd80de 0x1ffe16c857c8b3b) (w 0x1e5a3f9c7f30d69 0xf5c19b480182de 0x15042fa43378606 0x152c3ff43d7869a)) (q (w 0x1ffe08881308a83 0x6f23f1c29b0fc5 0x1bfa148c2910542 0x200e38682a18772) (w 0x11ec23e853f07c6 0x4cc1cd87f488fb 0x1fd6181873f026e 0x2016232837508c1))) (q (q (w 0x1d9a403c391088d 0x734120476787c6 0x20260e8855f0a22 0x202e292849b0a75) (w 0xf62406c4e90379 0x10841ec480f884e 0x204e187845a9023 0x98a40ac4310aed)) (q (w 0x166a40bc05100a6 0x120240cc4d309aa 0xb24148481b88a2 0x1eda40ec2fd05fe) (w 0x86410781bd0522 0x1ab439f47b7903a 0x864162473f8d42 0x113240ec2f905fe)))) (q (q (q (w 0x3843ca481f8856 0xeac213844c9043 0xec4208844e9047 0x10842058448904b) (w 0xf7c23d8262904f 0x42c013810888f7 0x20ae24d853e9053 0x6f2416c0b5047d)) (q (w 0xbfc16182c90432 0xc941e9482f85f2 0x20ce20985609063 0x20d60138029047d) (w 0x1caa41bc4bf0abd 0x7cc3bb48398abe 0x20ee02584848eef 0x20f628285130489))) (q (q (w 0x113a41fc1f50ae9 0x163c003484186e2 0x210e29584808b1f 0x1212422c42907b5) (w 0x211e22884950a62 0x98a424c2b105f1 0x624131484b8092 0x213e03b8136909b)) (q (w 0x9123c1c2dd0f05 0x98a428c52102ce 0x214e113824903ee 0x92242ac3ab09f9) (w 0x1fa412248578a66 0x1d0621487408fd3 0xb6c12e81f9026d 0x216e1db808a90b3))))) (q (q (q (q (w 0x15d242ec32508e5 0xb1417e485f872e 0x2086125882090c3 0x218e15182930379) (w 0x972432c45108fd 0x138c1cb48678596 0x1d2c434c57b0aee 0x1d2e29584db0a82)) (q (w 0xa6e14d821905fd 0x1574435c50f08cd 0x6f416c857690db 0x14242bd486f872e) (w 0xc3c38b45798af2 0xe7e1cf87388af7 0xce2168c03105a1 0xc0418e43398606))) (q (q (w 0xc7e180831e863b 0x63a0c5c1450315 0x5140c6418f828a 0x133e25684ce831b) (w 0x5a20b5c14302d5 0x50c0b641698286 0x13ae25784ea82db 0x1dda39cc5290f61)) (q (w 0x12a425e47778286 0x12ee25484ba897b 0x5da0bac14102e9 0x4fc0a941778282) (w 0x136625584d882a7 0x55226bc4ab09ad 0x3a43b74155827e 0x1fbe28e87ee8edf)))) (q (q (q (w 0x21b242ec48f10b9 0xaa4404486d8a3a 0xfe618083f89013 0x13223d7c5330f5d) (w 0x106c1c644c98366 0x20662558818871b 0x1a234c13f08d1 0x160c003458b8b16)) (q (w 0x1e2c480068b07 0x6aa2c4c5b70355 0x16f40d545b78b72 0x16e62eb834c8357) (w 0xd322dec5d90699 0x177c1a645d78bba 0xd362f0834c8bb3 0xf122eec5e90789))) (q (q (w 0x18442d743c58bd6 0x162630885888b5f 0x169a2dcc6110b71 0x184c2f745a78c26) (w 0x160e30985828bbf 0x16f22dbc6130b6d 0x183c2d445bd8c26 0x16ce30785b28b53)) (q (w 0x1a2eec60f0bb9 0x18240d540078c12 0x175e30485d68357 0x17422d1c5fb0b45) (w 0x17ec2f345d18bf6 0x179e2fd85f28bc3 0x162a2f4c5fb0bf1 0x17ec2ec458b8bf6))))))) (q (q (q (q (q (q (w 0x17362e785cc8bb3 0x622d6c5cf0b59 0xd5400c45cf8dd2 0xc06180801886ab) (w 0x622f5c65f0031 0xc0c00c45ef8dce 0xc1618280188607 0x621a8c3510031)) (q (w 0x1a2400c435b86b6 0x17e637180188be7 0x622fdc6df0031 0x1bb400c46098d96) (w 0x184637780188c1f 0x62309c6e10031 0x1b9400c465f8d6e 0x18ee31d80188d13))) (q (q (w 0x62350c6a10031 0x5c1ae40198c3e 0x187e330835c802f 0xd72007c00f06b9) (w 0x19dc30f40138026 0x173e33b85ce86bb 0x17ba2f5c13d0bd5 0x52418245ef8cea)) (q (w 0x17ce32885f2860b 0x17ea2fcc66d0bf1 0x197430445fb8cca 0x183e33e860e8c13) (w 0x184a308c6810c21 0x196432f46138cd2 0x197e33886888c3f 0x1a8231dc6310c75)))) (q (q (q (w 0x185c00c46618caa 0x185e28f88088033 0x119a33bc7af04b9 0x1baa344c559096a) (w 0x1c9c0078013002e 0x1ade29984848d43 0xec427a46cb8302 0x7340b646df8982)) (q (w 0xc9c2c246e1833e 0x1c62371c3d30782 0x57412246e5861e 0x1c62373c51f044e) (w 0x124c35e46e98926 0x1bbe24986f28ddb 0x10b43d7c3ab0889 0x21c624986a69013))) (q (q (w 0x1dda439c4930e2d 0x6840cf825f05ae 0x14bc26d849d0e76 0x60424042d78302) (w 0xbf243bc4db10eb 0x13442b748798592 0x21f6019824090f7 0x1e861de83bb0f41)) (q (w 0x26411f814b08b5 0x7443b9487f879a 0x15da0e8c5630ac2 0x7540b547738a86) (w 0x144412082430066 0x16120b5c5630ac2 0x2c42fd41d5817e 0x246048810e9103))))) (q (q (q (q (w 0x1e9a441c2290fd5 0x25a3d3c545086a 0x2c4088822b01ca 0x33c0038598910b) (w 0x222605f8250910f 0x222e296843d0ee5 0x1582446c52d0ee5 0x6ac2e4488f8a8e)) (q (w 0x105c2b8428d851a 0x4c00b86089123 0x1b40454893801e 0x3c0098610912b) (w 0x1bc04148978e5e 0x30c0ea489980ea 0x12a42aa872883ab 0xa262e382889137))) (q (q (w 0x7860f081e30add 0x12a42dc85ff0979 0x171e2dc85e2897b 0x115a2f1c1c30ab1) (w 0x155a18ac4b7062a 0x10c239489d84fa 0x78c0ef8470913f 0xe1c1c5846e9143)) (q (w 0x227e020889e9147 0x1582452c36b0979 0x12ac2b648a78a22 0x22ae15a85709153) (w 0x15e2456c36b08ad 0xad417748af89b6 0x22ce01b83009163 0x3c00b80130bf1)))) (q (q (q (w 0x178e0e285e2916b 0x15c245bc51f0df9 0x50c45948b98562 0x22ee05e83da9167) (w 0x224a45ec0ed04cd 0xd9422b48938dae 0x181c26b48bf86c2 0x230625484568c0f)) (q (w 0x1d62461c4e10f3d 0x147c1548759898e 0x231e1b28552918b 0x18062ec86010975) (w 0x22c2306c60d09ad 0x61424048b184fa 0x4c30948c989be 0x232e3838017001e))) (q (q (w 0x217a466c2c710d1 0xb1e10c820f058e 0xbea189c313067d 0x151c2af42238446) (w 0x1e7c0fe886e90bf 0xcfa446c8c5111a 0x143c23f48c5860e 0xb8443448cf8ae6)) (q (w 0x1cbc00b889691a3 0x234e076874e912f 0x235610c820f0379 0x235e0a381430481) (w 0xf8246cc5110489 0x237605e88db8642 0x21fc46fc2790aad 0x21f643e824291c3)))))) (q (q (q (q (q (w 0x21e1088077010d 0xbc22eac5d5065d 0x12dc22b48e39142 0x10f42be48e58616) (w 0x23a6191833a91cf 0x93a475c4b70aa5 0x94a476c2b702e2 0x162c0ea88ef82e6)) (q (w 0x11ba478c5bf0b76 0x1362479c3850702 0xc3c47048f58c0a 0x81e10382f291c3) (w 0xf623fbc7f70491 0x7240a948f78866 0x21de24e887691f3 0xc5e18b80a30799))) (q (q (w 0x120247dc4d108e1 0x148c2b4847f08fa 0x11e41cc833888fb 0xcde028833688f3) (w 0x1f247ec0b50485 0x7ee099813103f6 0x21e247fc4bf0ab9 0x20bc149886311aa)) (q (w 0x2136299884c905f 0xb1e29584db058d 0x1d5a480c30f067d 0x20ea3abc3e501b6) (w 0x12d422b483b8092 0x241607083dc9207 0x1a42483c0e107bd 0x59423049098922)))) (q (q (q (w 0x1144230490b8986 0x238624988e0921b 0x17ca487c4a10a75 0x17ca488c0e301d2) (w 0x125c29d49138162 0x72425e49158a4a 0xe361c6838e922f 0x21421c7c1f10319)) (q (w 0x2e448949198172 0xa142f182f29227 0x246e0a0824e8bc7 0xcf248ec4d10fb9) (w 0x138c2bc491f8746 0x15e40ff81369243 0x248e1db844a83ff 0x15ca492c15f047d))) (q (q (w 0x201a493c52b09b6 0x10b42bc4807884e 0xe5409b492989c2 0x24ae1528562872b) (w 0x552496c4310af1 0xffc225492f8b52 0x24ce15c82ec9263 0x113249ac05f0201)) (q (w 0x22441ee4937875a 0x24e629285389123 0x24e2487c519121d 0x1441ee4497892e) (w 0xccc1ed493987b2 0xf8249ec0eb1277 0xf8c29c493f81d6 0xf8c1ef45398a4e))))) (q (q (q (q (w 0x149c19a8485009e 0x250e25f84609283 0x23fa4a2c31d08c9 0x21042b148ff8a3a) (w 0x13c627882fa9083 0x217a222c4290889 0x7cc27d485f897e 0x24ee06f893a928f)) (q (w 0x1e2a4a4c45108c9 0x147441b478b8842 0x252e15c8250906f 0x102c1fe494d818e) (w 0x25461418234929f 0x254e1da80710115 0x1d424aac4e509ed 0x14d413347518a3a))) (q (q (w 0x13660f484d892af 0x42a4acc18104c5 0x12c483495b81c2 0xb7c3b9495d8a6a) (w 0x126c3dc47738a5e 0x89c290824492bf 0x57c057824492c3 0x10a42b949638a42)) (q (w 0x230e21688c292cb 0x4da4b3c49108dd 0x130c2304969809a 0x25b60af896092d7) (w 0x17ea4b7c2ab048d 0x1be4009800f002e 0x220e16c888292e3 0x1d7a4b9c53107b9)))) (q (q (q (w 0x17ea3afc33500ea 0x9024bac0ad0166 0x1d8a4bbc15f0452 0x83427b47638416) (w 0x25e62b1829909be 0x11fa4bdc53304bd 0x14c43df497d8a56 0x1eaa4bfc4810906)) (q (w 0xafc2cd47ab8a66 0xdc0b44981857a 0x11cc0f4817482d3 0x29c2c7498388de) (w 0x5c31d4985813e 0x261e323800f0026 0x6f23c5c4090f15 0x15842ae81d704de))) (q (q (w 0x23de29688f69313 0x1f4198839d07c1 0x3841f283da873b 0x24be49785ba9317) (w 0xa1c11a81c90ab1 0x20a405685ea8ab3 0x504129498d8212 0x264607485ea931f)) (q (w 0x1f924c9c0b90bd5 0xffc2ab4995827a 0x2666251864e932f 0x4fc4cc88130cd5) (w 0x3bc3b449998916 0x26664cc86628ed3 0x98a4cdc13f1025 0x1f9411f499d81da)))))))) (q (q (q (q (q (q (q (w 0x5fc0588992933f 0x67a4d0c22704c6 0x26464c8815d004e 0x268e049899904ae) (w 0x268c12f804f1325 0x264e11389a10126 0x2664049825b1321 0x19cc4ca425b9326)) (q (w 0x89c4c985010482 0x9740f9819a9323 0x96c4cc899102f2 0x5e416d825c9323) (w 0x5fc04a85ea932b 0x6f416a825d04ee 0xcc11e8157132a 0x264c284825b1322))) (q (q (w 0xce1138673027a 0x267a04ac3b90cc5 0x5740cd425b82ba 0x97c07381f30bd6) (w 0x1da44cc817910a6 0x199a13bc2270a6a 0x96a429c09501da 0x9dc0198673027a)) (q (w 0x267a12dc0950cce 0x25c13981bd02ae 0x214c124825b0bd6 0x199c29a876904ee) (w 0x89c339813d012a 0x61440d40338066 0xce019864e812f 0x199a12dc1410f2d)))) (q (q (q (w 0x14ac3fc4277812a 0xac448d47f989b6 0x1d7e030875e9037 0xcea429c0c7131d) (w 0x129c29d498f86d2 0x149c28d864f1323 0xdd61ba831c9327 0x18ba13bc99304ed)) (q (w 0x12ec2aa485390a6 0x19c03185ea9327 0x4cc3278111020a 0x19fc05e82b10862) (w 0x50412d82531236 0x214c05a80330cae 0x11da2f5c0330cae 0x5042bc84d111b6))) (q (q (w 0x19ba23bc43d0a5a 0x199c21e8477115e 0x2f448d82b10bd6 0x96c33f814104a6) (w 0x25ca12dc0330cae 0x25dc0de447781b6 0x5f426185eb8fc6 0x11440af819b08c2)) (q (w 0x19ac327821f0a42 0x19cc09e848b0926 0x96c32d82770cf2 0x66c0be85ea8cff) (w 0x19cc09e821f0986 0x57c230825b0cb6 0x193c24c84510a42 0x96c17a865a8bd7))))) (q (q (q (q (w 0x236e4cd866290a7 0x17ae33f85eb0cd6 0x19fe241839112fd 0xa3e290828f12ed) (w 0x96c32d829d10a5 0x1d8c01986571036 0x4f412d865b051e 0x236a019c64f0ce6)) (q (w 0x19bc019866b091a 0xce13b86790bd6 0x4f624083990f7d 0x96e06e80630209) (w 0xcc329813f0471 0x9de1c9844e827f 0x11f204bc533012d 0x126c26d853b0a0a))) (q (q (w 0xe4e1f1853e851f 0x89223ec4a70a71 0xdc18e4225839e 0x194c3f886628bd7) (w 0x193e31780338066 0x194e26283b109fd 0x1de232dc40f1081 0x9e417f4663854a)) (q (w 0xcc1f2862e8cd7 0x2632019c0950cce 0x384019810b12ba 0x25632780950cce) (w 0x94c05e81090c9d 0x25432b80330282 0xa3a019c13f0132 0x123423940958a56)))) (q (q (q (w 0x506246889e827f 0x217a147c52b10ed 0x14d43b4462f8a3a 0x195e075875e8c9f) (w 0x23aa333c5010ec1 0x147c0b5466f8806 0xe76298839c82d7 0x25e223dc53308f5)) (q (w 0x142c2434673893a 0x8ac4b144838906 0x19e620188c6890f 0x1ad23afc52d1119) (w 0x54411c476181da 0x1fc6294853a8ed3 0x1dc62a2840d0ee1 0x17aa3dcc4a70f71))) (q (q (w 0x129c3f8481b86e6 0x214e1f584489083 0x11c242fc26b049d 0xc94237487783c6) (w 0x231e06380fc911b 0x145245ac7131169 0x158a46dc5430a5e 0x5d2154c4c70552)) (q (w 0x5fc0cf4175807a 0x35430848eb80c6 0x17d420f40df81be 0x14b41f0491b8b7a) (w 0x258e064825292bb 0x25de06a80af0211 0x14ac24484af1019 0x9de13b8448901b)))))) (q (q (q (q (q (w 0xf822b2c4130ac9 0x112a4bcc52d0852 0x20524c6c3b10822 0xfd41e2499585a6) (w 0x26661428556878b 0x332103c139040d 0x266e128824f0082 0x13e027805307b5)) (q (w 0x267e023804b07b5 0x3a4d0c4930675 0x20624d1c3b3075a 0xcc2bf48198066) (w 0x1e01980068aff 0x1e822c1c0330b05 0xcc2c747a18066 0x161601985848b1f))) (q (q (w 0x16fa2c5c0330b15 0xcc2e045bf8066 0x16ee01985ba8b83 0x16da2c4c0330b11) (w 0xcc0d545b78066 0x1b8e01986e28357 0x166a443c033110d 0xcc146459b8066)) (q (w 0x75601981d4851b 0x2602478c03311e1 0xcc4c249818066 0xce019892e930b) (w 0x24be05680b30dd5 0x26962c585b502ed 0x12024d3c58b0b7d 0x26a622881810932)))) (q (q (q (w 0x21024d5c0690331 0xf8c3aa49ad8a2e 0x26be2c7834c8eab 0x26c620a840d130d) (w 0x26ce0b882bf049d 0x26d629a80e707b9 0x26de0d080290335 0x113a3c8c5110f21)) (q (w 0x5143ed49b987ca 0x16e42f684048fb7 0xf6a1f9c3f31377 0x11a24b9c9730672) (w 0x11a611a82370042 0x135a4dec14f0469 0xc244d744d783c6 0x25662998958935f))) (q (q (w 0x12224dfc0c704a1 0x87c34a49c18302 0x117c2f584609387 0x271625884ad06a6) (w 0x1efa4d4c5331351 0x14cc43a49c78096 0x272624a848090eb 0x272e240805308fd)) (q (w 0x12bc0c488170911 0x65c34a49cd8962 0x274605a8104939f 0x3f249fc335127d) (w 0x14ac2ba49d3814a 0x18362e0860c93ab 0x117a4ebc0350639 0x4120b4c46102d2))))) (q (q (q (q (w 0xee437c40b38166 0x14402682ac93b3 0x277624e869493b7 0x11824efc2210c4d) (w 0x6ec0db87130eb6 0x21d23adc4b1095a 0x173a43ac4b1095e 0x9e411f80b90162)) (q (w 0x14ac2be82b105da 0x1b5c10184af0966 0x1a540c881831386 0x278e3cb872e93c3) (w 0x270c36b816f13c2 0x14ac4ed897e93c3 0x12bc4f084810906 0x92c2588359036e))) (q (q (w 0x14042b2497f9386 0xa0c0b7872b0902 0x12cc176824f04f2 0x80c25884ad095e) (w 0x15f24f0c9c30dae 0xac415c872f0a56 0x1ab24f2c4af0966 0x1b5c4f2897f13c2)) (q (w 0x25fe34a849d1386 0x1ab441cc2831071 0x25fc07686c293c3 0x279e13c883893cb) (w 0x1be432380a5046e 0x141c11383e50d5a 0x12cc4f2895907ba 0x14cc4e186d7095a)))) (q (q (q (w 0xf7634a897f0d86 0xac435689e705d9 0x279612e8507044e 0xf743df8051139a) (w 0x1b0c29981810912 0xd6425784b312fe 0x1b5c10184b1095a 0x1cba1eec6951386)) (q (w 0x1204361852b0eba 0x12bc02989dd10ea 0x1a544e186d70962 0xf724bfc3dd082e) (w 0x270c36b89e3087a 0x12bc258848102de 0x11ea4e6c9dd0a62 0x1b0c0c0887513ca))) (q (q (w 0x25fc3df83d5139a 0x12b41ac84b3066e 0x1a544e186d70406 0x14cc4e043d587ba) (w 0x120a1eec4b1095e 0x278a23dc4af13ba 0x11ec0b7819712fa 0x12c425783dd0d86)) (q (w 0xf5434a89c30dae 0x1cac14186ac87ab 0x4e4323856511fa 0xbc413c82210c4e) (w 0x12b425982b91266 0x14044e186d70406 0x4e44ef43dd8a1a 0x12b4259883888f7))))))) (q (q (q (q (q (q (w 0x2764383456584f2 0x12bc25988e69073 0x239e209856290eb 0x25fe13c82830e56) (w 0x1d6e38985210eb5 0x11660e381cb08b1 0x12bc259852d12c9 0x2706076825c92cb)) (q (w 0x11ca4e6c50704bd 0x16a42dd432d865a 0x277e200855293bb 0x1b0a4f1c9651071) (w 0x270615882b91382 0xf6a4f2c0ed07c1 0x276c19c49e781b6 0x92c1ea8359036e))) (q (q (w 0x276e1f089c313c6 0x276c4f183dd0e5d 0x143412043dd8856 0xf7434a49db8a02) (w 0x1a5423d82f087bb 0x80c1ee80db0c8e 0x1b5c4f1872f0572 0x89c4f043dd9386)) (q (w 0x1b5c25684b30a0e 0xbb44ce82791386 0x270c36b82031382 0x1b0c29a89e30e5e) (w 0x6321eec83907ba 0x63a0cac049032a 0x118212bc04f04ae 0x12c425681970322)))) (q (q (q (w 0x1e5c361447b87ba 0x270c36b83dd02de 0x12ce02983388963 0x26760cb819108c5) (w 0xd4c004831d0d2a 0x155a4e0c3dd095a 0xd439582830fce 0x147435682af063a)) (q (w 0x11ec3ad899d05a2 0x27040c681970442 0x6ec0db81b30e26 0xf541ee84ad06a6) (w 0xf6a0c6c9c30dae 0x10ac09c805f0f8a 0x191a0d9c9c30dae 0x88431381b312b6))) (q (q (w 0x6dc1ea83dd032a 0x217438384b10d2a 0x1c741ac84b3031a 0x6361ee816f07aa) (w 0x29413080d90c8d 0xa0c17682370562 0x14743cb872b0d86 0x11ec35685010a0e)) (q (w 0x5bc10187130eb6 0x65c4e186d70df2 0x25fc179419587ba 0x270c36b8203095a) (w 0xf9419287068367 0x1b0c4ed87f68377 0xac415c86ad047e 0xbcc17881b304f2))))) (q (q (q (q (w 0x191c09c81910406 0x189c0c6813f0376 0xf740b781950442 0xf5438e89c30dae) (w 0xac443a418d8d2a 0x2764141870705da 0x1ab4280851d0e56 0x1a540cb875b08f6)) (q (w 0xf744e186d70406 0x646389818d0e5e 0x10a4027898b031d 0xc840dd83250e0e) (w 0x5bc0db8191027e 0x1cbc1ea871d07ba 0x25941f5404f831a 0x13c0c6872f0a6e))) (q (q (w 0x21d412b88448323 0xc94383852d0852 0xd640db813f0966 0xf5438e83dd02de) (w 0x6360c8818d0e5e 0x1caa0c8c283046d 0x148428e86ad0f92 0x13c32386f9138a)) (q (w 0x63438989c30dae 0x20e2027c3dd139e 0x13c393851b0ece 0xf5442e871c831b) (w 0x146438983dd02de 0x1cba0cac04f0e4e 0x159436185231266 0x80c0ca87f10a76)))) (q (q (q (w 0x63435689c30dae 0xf740cb804f0e4e 0x6341f18706831b 0x65c02787270a7e) (w 0x16d2027c69507ba 0x8ea0c6c9830b16 0xc3c22b41958296 0x6ce0268338832f)) (q (w 0x6de050809b11e1 0x1be20ddc2cb05f9 0xd0c2518713061e 0xedc313805f0746) (w 0x13c27b848b09f6 0x191c34a84ad095e 0x95e05f80fa809f 0xabe22d88f908ad))) (q (q (w 0x17fa168c5ab02a5 0x171c1d443538b12 0x16c2c185c486b3 0x15ba1eac20900ba) (w 0xfbc2a943dd856a 0x304062858e88f7 0x31613f85548183 0x1612256c2790ac5)) (q (w 0x148423344af803a 0x175c2f884068963 0x5dc2db85b08a77 0xaec15a85be8acb) (w 0x17c605e82508b8f 0x42c414899f0b9d 0x104c49545cf809e 0x191e06d804e8c4f)))))) (q (q (q (q (q (w 0x191c08480ad0b9d 0x276438383e50856 0x19c059404f809e 0x2ce0658584815b) (w 0x11c2196c1730659 0x1662238c1e503da 0x116a003c99b000e 0x93a2ccc7c70466)) (q (w 0x16122e7c2b102de 0x10c43b94647814e 0x1ab615588328d2b 0x248a361c3890ad9) (w 0x10042ab46d78862 0x1c1e25c85548df3 0x1c4e20584111125 0x101a38ec29f02d5))) (q (q (w 0x17fc4c945ed8bda 0x16e42f684010b72 0x17b615c856e8b73 0xa2e14581ab0b91) (w 0x1726140814f0475 0x14240e8858704cd 0x13c28e856105f6 0x1c1e14287068b0f)) (q (w 0x16e2393c0b50efd 0x16e6200859b04fa 0xbfa395c27d0aa9 0x624242472f853e) (w 0x142445c82608eb7 0xb240a281bc8ee7 0x13c13082630586 0x1f1e1d183428f8b)))) (q (q (q (w 0x1ca23f3c3590685 0x229a3fbc4a90aa6 0x1522c3c5870a3a 0x11444be405580ea) (w 0x1f2414c49509b6 0xeac1db83b10026 0x20ce027844b026e 0x20e620184010bb5)) (q (w 0x21b2422c27f0469 0x12fc3b28279032a 0x114426d89c8832b 0x143c22f486d8a56) (w 0x229e24a845e90eb 0x229a47cc0c904a1 0x13c0de48a788a2 0xfe602783f8837b))) (q (q (w 0x19da162c04f0589 0x13c3e14677809e 0x1f3e02787ce8f87 0x1f9214cc04f0531) (w 0x13c3f147e5809e 0xa4602782908fc7 0x20723fac04f0fe9 0x13c3a5481d809e)) (q (w 0x1dde02787768e97 0x21823c1c04f0f05 0x13c4314861809e 0xa5e027829690c7) (w 0xb5a437c04f10dd 0x13c00742d7809e 0x74602781d0801f 0x5a009c04f0025))))) (q (q (q (q (w 0x13c3af4017809e 0x233602788cc8ebf 0xb1a46ac04f11a9 0x13c41742c7809e) (w 0x1ede02787b6905f 0x1d8a495c04f1311 0x13c3394763809e 0x259602789a28ce7)) (q (w 0x19c2027c04f0fb5 0x514336868110da 0x21b600786608fb7 0x16fa4bfc0e904b9) (w 0x16241444989856e 0x262e4c0891a8513 0x197a4c9c0170c1d 0x266e00780170026))) (q (q (w 0x21820ddc21f0375 0x21b24cec21f0536 0x25aa436c0170026 0xbe24b5c4a302b6) (w 0x130c231499f85a6 0x2706251815b1347 0x1a224e1c21f0f85 0x14442bb468984f2)) (q (w 0x14bc06c82df0e9e 0xb143b182f4938b 0x3c00b85f29393 0xbe41618762939f) (w 0x1d8c43c49d985fe 0x21e64ec829310c6 0x1e7a490c2e11241 0x15842b1850109da)))) (q (q (q (w 0x260a4ecc44b0a86 0x12644a449db913e 0x3c00989929293 0x11a40e082ec9327) (w 0xa042df4469846a 0x50c12249e184f6 0xb840ff49e3828e 0x14840af894883ff)) (q (w 0x276614c89d89293 0x27a610682170379 0x1f624f5c1130379 0x6f24f6c52102be) (w 0x1ab216ac2db05aa 0x147c15588fd0a22 0x23f61cc85728d5b 0x26f20ffc1ff13b1))) (q (q (w 0x104c0ff49bd8502 0x27be117895883ff 0x13da0ffc43103fd 0x27c624e84db042e) (w 0x6f24e7c013139d 0x127436542c38586 0x2124f9c9590a26 0x89c4ac407780ee)) (q (w 0x27de0f2817693eb 0x25ea4fcc311067d 0x44c4e4497b8302 0x1ca4fdc1251393) (w 0x48417a8379043a 0xde64e482c513f6 0xb124bfc17f12fd 0x272617c82ff0426))))))))) (q (q (q (q (q (q (q (q (w 0xa8c149876310c1 0xb2416142939392 0xb26200879c8587 0x1a9c3a284a309ed) (w 0x1d8e18889ae8e8b 0x26be04e80a30b1d 0x6621b1c3630675 0x120a4fdc29703e6)) (q (w 0x72411a49fd89da 0x15bc26b82ec93ff 0x28061d5844a89af 0x1f4616a87d10379) (w 0x21d2501c1e105d9 0x23fc25184bf0a3a 0x16dc2e582c090eb 0x28160e381548b97))) (q (q (w 0x422503c1970e21 0x4f42424a0981b2 0x1212505c49f027b 0x72c1444a0d902e) (w 0x27ea507c1ed0513 0x271c0d0423d847a 0xe640de821713f7 0x127c39d86cb03fa)) (q (w 0x98c116851304ba 0x127c3d94a118a52 0x1fbe0ad87ee9427 0xde250ac05f0c51) (w 0x99614e82650eda 0x1a821bcc4df0901 0xe5c441476d8816 0x2c43bd4397837a)))) (q (q (q (w 0x10bc500477b8456 0x285e1b2833a9107 0x118244cc0611131 0x20b250cc4bf0946) (w 0x14fa416c15f0556 0x28761f48a1b894e 0xe5a50fc5231321 0x18c30743978fca)) (q (w 0xdd42304a2180ce 0x2d43f2823e9447 0x289e28d880a944b 0x2642514c9af0699) (w 0x57c28d82450a1a 0x118401a83749457 0x142c4c8403588ca 0x129428d8a2b006a))) (q (q (w 0xd4122437582be 0x6f2515c50b0a1a 0x90c11f822902ae 0x85444c4a2d8fca) (w 0x21840e982fe9133 0x28c6004816c945f 0x67c0d081cd1416 0x682519c5050a02)) (q (w 0x7f414c46e18dc2 0x148c2a18814946b 0x5860b0831c946f 0x112239ec1390e79) (w 0x23444374a398826 0x139c295879e91a3 0x1db6208876c89cf 0xde251dc05f0c35))))) (q (q (q (q (w 0x151c51ec1bd009e 0x103c4364a3f8a1e 0x27a44fd4a418812 0x27cc116873b0732) (w 0x280a4acc18112b2 0x16c07e49f38576 0x280e268848293f7 0x282a508c1811421)) (q (w 0x205c1814a438302 0x100c200859a902f 0xd4e1a984ba948b 0x113a4e2c4311389) (w 0x14a45214a478762 0x1fc2524c0e91487 0x14fa252c4a50a32 0x20ec51947f1893e))) (q (q (w 0x141429481811486 0x112241dc49f1426 0x129441d4a138862 0x20ee26184fe894b) (w 0x28ce0a181450335 0x282a0b6c9b702d9 0x5cc4d34a0b8a4a 0x280e1908a029487)) (q (w 0x8dc11c828102a9 0x102420786a09497 0x26261598988949b 0x6f2527c1190379) (w 0x99c289822d06f2 0x2862528c53305aa 0x2418e4a198286 0x7460f981d094a7)))) (q (q (q (w 0x1cbc17c86170589 0x1cbe04982628c2f 0x1fae17d87eb11a9 0x295633d82930d2d) (w 0x12024a1c51d1285 0x147438a4a5789d2 0x1f7c502856694b3 0x18be31788d4940b)) (q (w 0x224e204840f1125 0x295a46ac4c713e1 0x13e29581bd009e 0x6f24f8c4c509fd) (w 0x45c1fe4a57898e 0x13d252dc503022f 0x73423044e589ca 0x36413341cd82d2))) (q (q (w 0x280e0b78a0289eb 0x15c42b682b51031 0x297e209874894bb 0x143c2a388c90379) (w 0x298e2a289ce94c3 0x19da486c4951219 0x162c4f0467785aa 0x132c20a855c94cb)) (q (w 0x299e2ec85c6882b 0x1d524aec43312b9 0x146424b47558a4e 0x28660a48a18892f) (w 0x1052464c5331191 0x10f43af44158a3a 0x29a629883e08ebf 0x28b2535c53513c9)))))) (q (q (q (q (q (w 0x50c5174a2d93c6 0x11de2158476945f 0x21da515c5011455 0x14443b9487782e2) (w 0x276620989d88ee7 0x2562536c2bd0add 0x147450c4959893a 0x29be247888c9433)) (q (w 0x257a23bc3e508ed 0x151c52b495f8a4a 0xa64538c5610ac6 0x29d618e846294e7) (w 0x99a49ac1391269 0x1f4253bc5090a22 0x4ca3e8c2d5109e 0x12a4503484f822a))) (q (q (w 0x29e6249868e940f 0x1a1253dc36d0639 0x74c0b44a7d8572 0x1e0a0e9c451121a) (w 0x13a46ac7f911aa 0xa3a027c9e90992 0x1c3a147c8d50292 0x104c33948d58922)) (q (w 0x12443544a7f897e 0x28b605a8a2c9503 0x147c14b888f0379 0x235624988d4911f) (w 0x52434084db1085 0x124c3204681828a 0x2a0e249866c9087 0x2a1628785050ac1)))) (q (q (q (w 0x1982543c3b90d15 0x137c27e4a8981c6 0x51c0a282629517 0x19de2998677151b) (w 0x45409589650109 0x4da091c1230257 0x25c24b2c42f00f2 0xbfa547c409081e)) (q (w 0x6f20e8c2f903a2 0x109442941f383e6 0xc0c36542f992e2 0x131417c46cb860a) (w 0xbe654786650ce6 0x2692095c06d0255 0x79402d805d0782 0x31c4df8253118e))) (q (q (w 0x231e501856c8ce7 0x120a1d6c3ad12e1 0x13cc276819d138e 0x13b624e844b1402) (w 0x28042768a310f7d 0x13b624e844b13fa 0xee41e7888305f1 0xbe61dc84130d16)) (q (w 0x15b437183890c0d 0x7b42b8438987a6 0xe261c486078ada 0xbe20e8c2a503a1) (w 0x164c05442f992be 0x8411a40a98afe 0x34c4f745938152 0x21603a80848dc7))))) (q (q (q (q (w 0x1a2a2c9c593046d 0xbe41e780d912b2 0x13b24e3c3b90cca 0x1a2c4b884c7084a) (w 0x1d9444185630ef2 0x5bc2c982790826 0x252c3cb88f90196 0xf3c4e386b90572)) (q (w 0x1bfc35182f901e6 0x199414944ed8772 0x24324e3c3b90b27 0x271c34549ef8a3a) (w 0x13b44fec6cd138f 0x12540e944ed8772 0xb8449541d3897e 0x143c41b42e18a86))) (q (q (w 0x28c621189269407 0x6f2538c86314e1 0x151c3f789e912aa 0x255625184bf0a1e) (w 0x13ea273c42d09cd 0x27a40de83ab098e 0x140417082d9151e 0x10c4490879f0af2)) (q (w 0xaa444742d98cca 0xb8615e85be8553 0x5a2447c4d114dd 0x1d9428782a3053e) (w 0x6f20b4c4bf11fe 0x235c32a42118422 0x2a4615888f891af 0xf4a454c8a90e59)))) (q (q (q (w 0x624edc32513b6 0x440a181451356 0x2ca4d5c015001a 0x29bc38d40b38192) (w 0xacc2b240c98956 0x2a4e1288253056e 0x21742de81e911e9 0x1b42064c0c914de)) (q (w 0xdb422f48f58926 0x1244391437186e2 0x2a561d589ce94df 0x15c23dbc7b70d0d) (w 0x23ba1e8c25107a2 0x26242dd858b0166 0x17418940b38566 0xc941e0818c8627))) (q (q (w 0x20c42b5846e831b 0xcfa54bc0c7137e 0x17d42c1830d00ba 0x12ac1c5841f1236) (w 0xcb423783d3077e 0x107e1e08325018e 0x170a2c1c08d0151 0x1a6a2c4c2090b12)) (q (w 0xaf42b845c394fa 0x16dc13d82349237 0x5dc4d285b102a2 0x23e412880cb137a) (w 0x13240de4177849e 0x15242a588c908fe 0x136c16389d50a1e 0x27d434942c7859a))))))) (q (q (q (q (q (q (w 0x127416342cd8e36 0x1c1439685350cea 0x1ca2464c71b0d82 0x232436a87a3051e) (w 0x1b0439684a90d26 0x3b4166428f8e36 0x1c14360828f0d56 0x11bc1908a6a851f)) (q (w 0x10a424886c10956 0xa3e147872d0e0a 0x15cc1ec893908f1 0x10a429e853f0a06) (w 0xa3c392853507c6 0xa3e39687050d82 0xb3635587a30da9 0x38412e81810d25))) (q (q (w 0x14f61cd813688f3 0x105c1f084790966 0x22a4070853504ba 0x1b0425587dd0ad2) (w 0x1c6e05286f688f3 0x2192464c4131401 0x24c43fb486589ba 0xeac22647f78756)) (q (w 0x1fde46487f693ab 0x107416085cd0bf9 0xd2c0d381a90692 0x6a625487a3034f) (w 0x6a435580ed0b01 0x14d4255856f0ada 0x1ca414786c10e0a 0xb0619c83e08353)))) (q (q (q (w 0x193c29a80e713ea 0x8f412f4581844e 0x1b9c14b802702f2 0x193c2c085ef10fa) (w 0x147c11385350cea 0xec44340278d26 0xf3407d81010622 0x8dc1de840705ce)) (q (w 0x177c0d3854f068e 0x12ac2b7841d0bea 0x1bdc45483490696 0x6a401386ab0e36) (w 0x11e42b486450fee 0x10ac3608705051e 0x12ac4b340278e0a 0x10bc1ca84468077))) (q (q (w 0x6a60708266834f 0x62a11ec3690975 0xa3e240847f00a6 0xd1e187848f08ad) (w 0xce21a4c4090891 0x23741a0434b9272 0x1e9c429436981fe 0x26521cac4090a6e)) (q (w 0xa4c34544078a5a 0x1bd2217c6650d9a 0x249c16c86f3111e 0xf94378868b11fe) (w 0x10241ca85450692 0x1bfc15c83d085b3 0xf94378842f05b2 0xa5a16cc349072a))))) (q (q (q (q (w 0x153c45b856110b2 0x293c099447981b2 0x15142ae892b03ae 0x21740b782628267) (w 0x141c28e86f30ac3 0x36433281330a02 0x46452b41338dea 0x1514099856307fa)) (q (w 0x11e427688590cca 0xb6435c869501b2 0xe541f286650de2 0x4ce1a484090a8a) (w 0x145216cc1fd05c5 0x158a1cac1470292 0x1a92151c4c70546 0x27321fec6a30772))) (q (q (w 0x17c31044798a02 0x17361dc85fa8b03 0x3400885df8cd2 0x21e434646e7802a) (w 0x1a2a38dc7a70cd2 0x21e454347f790f2 0x1c6e38d83b90cca 0x21e23fbc6650fed)) (q (w 0x3b43ca48538cd2 0xee4429824b10f2 0xee434648538fee 0x21e642987f710b3) (w 0x21e43aa88530d2d 0x221e481856290fb 0x22a62b3888f84f2 0x1a0c34788b7861e)))) (q (q (q (w 0x21f43fb863314f2 0x1c7642984130e3a 0xd7416180ed0b0d 0x133426588790e36) (w 0x1ca161c2a50c4e 0xb60938125005a 0x109c225839113c9 0x1c7443c85350586)) (q (w 0x208433441258826 0xb0e42c868a824f 0x25c2265c535120d 0x1b9a2c3c8cb0772) (w 0x496092882f1042 0xce238dc52d0f3d 0x273a38ec3910026 0x279a3fbc409081e))) (q (q (w 0x103c204844d0e3a 0x109c3fb471d87ca 0xcc44f3471d8e3a 0xf9438e87f7084e) (w 0xa9432d89ce8e3b 0xf94224842104ee 0x109c49b42778e3a 0x1d1e28087468e3b)) (q (w 0x196a1a4c4210691 0xa4a32dc3e5054a 0x9dc1a4865b06ba 0x14041ec427787ca) (w 0x11341c889e687b3 0x9de1f28277084e 0xf7a32dc50907bd 0xb2c3a947f78e8e)))))) (q (q (q (q (q (w 0x20be28488909043 0x11ca429c49d147d 0x50407f803d007e 0xae4445861090f3) (w 0xee435c487d8562 0xee436748918d76 0x109409949078d9a 0x259e1f4882a926f)) (q (w 0x129624f87390949 0x11e44db821705a9 0x1994420885d02de 0x210625384798dea) (w 0x1bcc42080e90bf5 0x1a2c1e784a50d16 0x5fc23c85fa9083 0x2644253850704c6))) (q (q (w 0x19944208a110a52 0x11e634583cf0de6 0x8bc29480e30ac1 0x28422b0c4790de6) (w 0x21061e7866501c6 0x11e442085610de9 0xf8c50d44798d16 0x23ac03386ca8ac3)) (q (w 0x1b8e3718181033e 0x28ca420c7550dcd 0x87c519485d894e 0x3450d85f291d7) (w 0x26461f380150022 0x1b9a4cac3b90cc9 0x2646318867b1322 0x17ca4dbc4bf13dd)))) (q (q (q (w 0x2736008800d002a 0x6a430f82b90d01 0x340a380150562 0x6a60a285310022) (w 0x1204268856f0d01 0x6a40a281490a62 0x4409e41a98ce2 0x1b9a09ec149028a)) (q (w 0x4400686090352 0xd9c1b141a9802a 0x279624e865086c7 0x26ea0d4c1a90ce2) (w 0xf5c20e49e786d6 0x27be214871a87af 0x17ea474c8f311d1 0x27d6008800d002a))) (q (q (w 0x19524f1c9e30ca9 0x14043ab4a1b816a 0x543098a1b13c6 0x18c44ca8011001a) (w 0x10cc21c835c8eaf 0x147425f84669437 0x1a233c1490286 0xb02003c09f014e)) (q (w 0x14b41a781a908d6 0x6e4171843d01b6 0x265430981b5024e 0x18c4008800d002a) (w 0xb8e1c3859a8373 0x9e414187790cf9 0x94a51fc2371467 0x16140aa81730282))))) (q (q (q (q (w 0x293e33a85bb0b52 0x93c53ec173000d 0x70452782b31533 0x27c0538a33046a) (w 0x18240d488ed147e 0x1d5c093861f13ea 0x343188991132a 0x1e5a54dc0150022)) (q (w 0x6a451f82b914fa 0x49c30f89f50c12 0x3431889950eae 0x67253ec0150022) (w 0x1f4251822100d2 0x26f421e81370cda 0xbb41598a4f01a2 0x8d453e86111536))) (q (q (w 0x28fc04f80a71466 0xd3c4e681b911da 0x6a40da81450286 0x187c4fa86090c26) (w 0x18c44c88995024e 0x1d5c00a8011001a 0x14b41cd83e080fb 0xd7419c895c836b)) (q (w 0x6d409b41b98022 0x184450d81b9036b 0x3400a82b10572 0x2a6411b41b98022) (w 0x1f406881b913ea 0x184c3ab81270c3e 0x18240d4846b132a 0x18c4008800d002a)))) (q (q (q (w 0x6e63d3835c8353 0x109c40385f107b5 0xf9443e84130372 0x44006861f0c12) (w 0x27c32341b9802a 0xa0c0dc867c8be3 0x1f43ab81a9024e 0x182431889950c26)) (q (w 0x1f6008800d002a 0x49e0b9832908e9 0x17e20d4c2f700f9 0x201c19c41b9861e) (w 0x4740d4812d07b6 0x476008846b023e 0xf6c0fd839b0261 0x184c08e842b025b))) (q (q (w 0x54008863101a2 0x87c0cc411d801a 0x5140a1811d0206 0x422081c63100fa) (w 0x184c328810307ca 0x44006863101a2 0x8744d540d1802a 0x18c432880d100fe)) (q (w 0xb02068c99500fa 0x40e296857909c2 0x235a08ec3910671 0x6a632a829f0a3e) (w 0x8760a481431009 0x5415c88bd0c3d 0x514008800d028e 0x9e42b342c18562)))))))) (q (q (q (q (q (q (q (w 0x20161ff83cc8c8f 0x264052896f0ca9 0x195246bc143028e 0x235e05288d70a3e) (w 0x10124aec36f0891 0x10162f380a5077e 0x187a2f3c3ff110d 0x5443e82c10a6a)) (q (w 0x1f42160c011001a 0x36c3c347d181da 0x147c46d478787ca 0x28c2c5487d844e) (w 0x108449c4887813a 0x152c027897c91b7 0x136c24e850f0a92 0x2dc309404f924e))) (q (q (w 0x3743094927815e 0x19c30940d381a6 0x11c447140dd80c6 0x17402d818c91c7) (w 0x21961988864831b 0x1f163e2822d0379 0x24e602d804101fd 0x203e2988331101d)) (q (w 0x25be0e581c505e5 0x25f602d80c301fd 0x13f235bc4510d6d 0xd8418c49918cfe) (w 0x26dc0b088a68633 0x145c52c41618a3a 0x25ce2158972932b 0x26ae26084a309fd)))) (q (q (q (w 0x1f4a4e6c1fd0379 0x27c24fac30710ea 0xec443649f1876a 0x15843414a1b8756) (w 0x28fe1dc86a29467 0x13fc27e81d71399 0xca419f49cd84de 0x296614882fa949f)) (q (w 0x21b253ec1150269 0x83c14843b5876a 0x24523e1c7c3103a 0x218c31749158a32) (w 0x14c4432420f841e 0x21961a588f68c5f 0x23de02e805b0b09 0x1a0a482c5351209))) (q (q (w 0x2a0443884bf02c2 0x2a6e2058a1a9533 0x23ba1c8c3910e6d 0x9541f04737913e) (w 0x23be03c886c84ab 0x29cc2b18a5b14ad 0xa643bc886d081a 0x10e438d440d8caa)) (q (w 0x1254317443989c2 0x154c507856c8c5f 0x1c6e2b8855704d6 0x272244ac0651129) (w 0x2a6c22449c98522 0x28c3d04a0f889a 0x233629688cc94af 0x14d411780e704c5))))) (q (q (q (q (w 0x2a7e25184f8953b 0x21b2550c1c708b9 0xce2551c421084e 0xb2c3b781810a7a) (w 0x70c178453d90ce 0x24ac0fe879e8387 0x269a3b7c5430aee 0x1fba3cfc8a110f2)) (q (w 0xc723f7c4510932 0x7ca018c03106ee 0x6640e7c26f039e 0x28400f823883e7) (w 0x1fb407e426f8ff6 0x32623580c886ef 0x282c00480630dc1 0x14943d987b10a0a))) (q (q (w 0x99a1f3c49f07ce 0x14cc0c2809703fa 0x1dd4049885683fb 0x14cc28a827104ea) (w 0x24e290822708a2 0x11840eb8035048d 0x11440c281bd02ca 0x24c00a8521044e)) (q (w 0x614113872e830b 0x75c12341858a66 0x75e290816508c2 0x75c0de80e303f9) (w 0x114400a8093030a 0xd44284093844e 0x28320c2c52102ce 0x89c22885330312)))) (q (q (q (w 0x62436585f28313 0x89c22881850126 0x616290890a8127 0x62629983350eb5) (w 0x340a1821d1289 0x125429084510126 0x3be077884c8127 0x18f40ebc3b90c7d)) (q (w 0x99e1dc870883fb 0xfbc3ce42758df6 0x15c42b781e30716 0xdac2a7889b05da) (w 0x1b2e14185570f46 0xa22370c22d0eed 0xa7c30b426b84d6 0x229c40d89b68513))) (q (q (w 0xdac3cd429f897e 0xfbc2ab855509ae 0x15bc2b8838b0aae 0x19c44f2868089af) (w 0xf341ff88a88c2f 0x19543368a83061e 0x235c1ca851f0a3a 0x1734309852d0cca)) (q (w 0x4400680150a86 0x124c24887da872b 0x185e2b486168e5f 0x4fe09f84d908dd) (w 0xef447b83a90685 0x4fc19489af126a 0xd342de85e50c0a 0xc541dd88e90bb6)))))) (q (q (q (q (q (w 0xffc49144d9861e 0x10a449a83cd0032 0x1796008800d002a 0xffc21489230031) (w 0x9e417785570272 0x29432a8521048e 0x51c00a85e50132 0x19b40a18011001a)) (q (w 0x19d4397861709b2 0x1a2412345e58ad2 0x2941e586550a42 0x5240a181470132) (w 0x12d42584147860e 0x50c3da85530caa 0x10a449141498292 0x24d400c814907fe))) (q (q (w 0x3400a8307028e 0x185c26c866d0022 0x17942b486750e5e 0x19941ca867d0562) (w 0x51e03e865d0dce 0x94a0a4c0f505dd 0x15fa258c25113ee 0x16c02e85a5077a)) (q (w 0x104c28e876e89b3 0x181652b83cc8bcb 0x162c2a9830d142d 0x135440c85bf06c6) (w 0xbb40e28554861b 0xefc18641c5850a 0xcb41e882bd0782 0x263a186c4ab064a)))) (q (q (q (w 0xd961b1855306ca 0x248a069c0e101a5 0x3b441043d18826 0x19b629a88bc8c2f) (w 0x74a33aca1912a9 0x104c0e841d38a3a 0x1a26249890083a3 0x6d2163c52f058d)) (q (w 0x142442941b5887e 0x1b9e0e789cc887f 0x1832135c4a904d5 0x1424530460d8956) (w 0x58625f81608e5f 0x1e7a3adc48d10f1 0x24cc3674775891a 0x1c823bbc70d0d76))) (q (q (w 0x294358479b8922 0x12a4166479f8c96 0x3c1818828859b 0x1ec644b80170026) (w 0x13e424081f1051d 0x1ece2a48a30851f 0x1f6e20584250895 0x81a3fdc78310d1)) (q (w 0x14bc3fd481b850a 0x2086218804e8ff7 0xec43d884931169 0x136c3d987c10756) (w 0x6be0d785690916 0xec418e802b0345 0x130c4e0815b09fe 0x6bc48488d5042e))))) (q (q (q (q (w 0xec422541af8916 0x25240af8a228f63 0x11223e0c4510a42 0x27fc2aa482987fe) (w 0x87c53c484d850e 0xc0c265861e90a3 0x214e1f785568997 0x1c0442bc3b90de5)) (q (w 0x3fc06189ae90f3 0x26bc12b48978202 0x225c02e805b0b1e 0x225e05b823e84af) (w 0x147425f886b106d 0x2286190878690d7 0x207a250c4a10a71 0x25ca40fc42b12ba))) (q (q (w 0x1e1c1f2810b0096 0xee437a410b81b6 0x24061fa83d6917b 0x1c0a485c42b07a1) (w 0x28044cd48bd917a 0x22f43d384130762 0x22f421584130896 0x1b0e1c386c29257)) (q (w 0xe161c283830ad9 0x144c116896b0379 0x7940f68474928b 0xd0418c833e9293) (w 0x255621b884e8633 0x11321c8c3910899 0x293a1b7c44906de 0x23a42ed87a111ee)))) (q (q (q (w 0xf624aec3bb077a 0xee4385434b8696 0x25ce34c86fd0ac2 0x263e38583b90df9) (w 0x15fa4d3c3b11325 0x8415785a5011e 0x4544a749cd88b6 0x2ce47680b2929f)) (q (w 0x10de2a484370aed 0x61c241804d0401 0x140c46c404d892a 0x4344bb8a20830f) (w 0xf9437e83b90e16 0x80637e83b90e16 0x15de1dd83bd0ec5 0xf32100c0b50401))) (q (q (w 0x3543a045778aee 0x80434c40d587ca 0x1d0624684568403 0xc3c1e6836b0f41) (w 0x100420183588ec7 0xca44728a2891b3 0x17564d785d492ef 0x7660ec837b099d)) (q (w 0xdee25c84590aa9 0x1764305813f0c01 0x30405580fc827f 0x30610d82108157) (w 0x84651f8a330d49 0x3fa22cc5190941 0x12ec4ef44a191ee 0x155a25cc603069a))))))) (q (q (q (q (q (q (w 0x29a2135c55304d6 0x1abc34483210856 0xaba267c6a30422 0x17426c88710fa6) (w 0x1a8c22980ed099e 0x2512267c2110d5e 0x15bc158866d0a0e 0x11444d4837909a2)) (q (w 0x60424e84cf0d4e 0x28fc35285330caa 0xf2c38d44cf8d66 0x133e26786828a33) (w 0x11de26784770c69 0x11dc341865512b1 0x11de267863501b2 0x1a7a267c1810e9a))) (q (q (w 0x66a305c2130e7a 0x18d430d860b093a 0x2f40c0806700ca 0xb5c23b460b899e) (w 0x11c3058a888e37 0x2a22305c4cf0e36 0x182c0ac82d7008e 0x15f20acc477099e)) (q (w 0x6f440684e9066e 0x25ec2888513045a 0x14cc32a81590f06 0x566267818108ee) (w 0x17416bc4d9055d 0x56434143378202 0x11de01881da82b3 0x10f4267c3e5141d)))) (q (q (q (w 0x10ac26783fc89d3 0x56454044cf87fa 0xf822bec2110d5e 0x20544948a770966) (w 0x56435982df087a 0x182e1fe80ed0a6a 0xce238dc34f0fe9 0x5641f0871b12d2)) (q (w 0xff421580ed0a6a 0x1f4c4e086828e37 0x1e0e02f833f060e 0x1a22406c4c3153d) (w 0x1a9c3e9831305ae 0x1a0c10886af101a 0x1e0c30d83b70436 0xff41f0832109d6))) (q (q (w 0x1c6c16d82d50ad2 0x18d40ac86550856 0xff40768535099e 0x11d20acc60b0afa) (w 0x252417881df03c6 0x5660ac86a283c7 0x86e12988dd08e5 0xed216bc6c30f39)) (q (w 0x1c447743b5875e 0x884034808b0112 0x13a435243b5876a 0x41a274c6a30772) (w 0x44408f866100ce 0x24ec06d83b5025a 0x1044551840b10da 0x36c417894e8223))))) (q (q (q (q (w 0xae421584471436 0x13a435981590d3a 0x44634f83fd0222 0x1a0a08fc3e507f9) (w 0x1d92088c11f0222 0x1034358411f83a6 0x4b621484e109c6 0x24d41ff89230c35)) (q (w 0x1a8c3e989cd0c0a 0x114c472846f0646 0x10a408886350d56 0x56434e81270d3e) (w 0x1aa410886af1502 0x10a432a886e83a7 0x1240c743b58a5a 0x56c0cd81a3081b))) (q (q (w 0x1a9a223c2170946 0x5641da844703a6 0x4b427184d10d06 0x1aa4540841e825b) (w 0x1abc0ac86a50d3a 0x18d409681d38422 0x18d2096c5690222 0x74e2b4811103a6)) (q (w 0x12d435381970d45 0x13f427d8a810946 0x152c2a489e91436 0x74c214852d0ae6) (w 0x8443578655025a 0x28ec1a1412d8d06 0x13ec0e9c3a3076e 0x1a9c3e98197096a)))) (q (q (q (w 0x154c3958a44876b 0x12d40e284d509a6 0x128c3a284f70ade 0x1a0c35583b508a6) (w 0x18d435182b90d52 0x4b4359869d0222 0x1abc54081590d3e 0x4e430d44478422)) (q (w 0x1a7410182210f0a 0x1a0c088863502b2 0x1acc22384e98d3e 0x13442f64447825a) (w 0x1a7409686b3088e 0x13f2096c1590d3e 0x2a642f684d103a6 0x104c4fa84e90ca6))) (q (q (w 0x18d40ac869d0d46 0x1a0c096849d0222 0x44610886af0d3e 0x18340e9c1e90f2d) (w 0x100c16444478716 0xe2c22381a5113a 0x1a8c2b781c50ae2 0x1aac15c81110d62)) (q (w 0x11ac0ac869f0d3a 0x20843594111825a 0x1954341812d0222 0x4b602e83428223) (w 0x13fc4bb83a30ec6 0x134425a813f024e 0xed40cb83bb11d2 0x56434e86ab0fa6)))))) (q (q (q (q (q (w 0x2a0435486a711ca 0x6fc35182110d5e 0x10a432a88cd0432 0x101a09fc1110d66) (w 0x6960888a1b0a92 0x233410c883b027d 0x44435984290caa 0x1f4c4988604827f)) (q (w 0x239423783230d46 0x1a7409386ab0d4e 0x8443578a8102b2 0x1ac409f84a30d52) (w 0x2a6c26884e11482 0x1a942148655009e 0x1a8c34186b30772 0x13c40683b4809f))) (q (q (w 0x1a94214821f119a 0x1a0c35986550772 0x13e54d81110d46 0x10a408881af1199) (w 0x1abc35183b90d4a 0x112a09fc6550422 0x10a409f804f034a 0x1acc35183b90d4a)) (q (w 0x4fe215844a809f 0x181c1af83bf05ad 0x1cfc1e9856d1062 0x1a94063844b082e) (w 0x56434e86ab027e 0x23fc3e9413f809e 0x84435781330a8a 0x3f420e85188267)))) (q (q (q (w 0x176c2de81d50bea 0x1aac1dc83090622 0x1a8c0ac869d00be 0xd0409986b10d86) (w 0xfb402f873f0686 0xedc1d88a1b0c36 0x444172813f0746 0xec44d5404f809e)) (q (w 0x1a0c10f873f0267 0x844357811110e2 0x25ac51e413f809e 0x56622885030a9a) (w 0x21b40ac813f129d 0x44410f81330c5e 0x21c434183fd0a62 0x122c10886af1502))) (q (q (w 0x27ea027c655009e 0x4fe2bb81338186 0x20720acc413009d 0x564358855704f2) (w 0x13c1ff81110caa 0x13c2678634809f 0x44626c8152809f 0x13ea0acc39b0365)) (q (w 0x13841d58579039e 0x102420788cb085a 0x19a447f84bf106e 0x10b450041a58a86) (w 0x6ce3f1804e835f 0x846204854511fd 0x232a164c4930e01 0x1f5a16bc409081e))))) (q (q (q (q (w 0x10b4465430986ce 0x12540c243678846 0xaf4136418588a2 0xb3e1678290876b) (w 0xff628385030fd5 0x253a0e6c4ef0399 0x21dc0f74407884a 0xafc0f384d502e2)) (q (w 0x7be13781d483cf 0x290a212c27f0aad 0x796128825303ca 0x972216c4290ff5) (w 0x1b8a023c049008e 0x3b429e4447893a 0x15540e4823a899f 0x80432544e9850e))) (q (q (w 0x10fc14f88fe8403 0x9ec2b3443f8fde 0xc6e18d800e89d7 0x13be35e87d508ad) (w 0x18ca283c2850b81 0x11e437843e987d2 0xf8c252885908f3 0x3c2252c9151056)) (q (w 0x12943428a1d0ac2 0x187a005c0090016 0x14e4282894101ca 0x3c624d800b1122) (w 0xf8c2828a491221 0x2c078882b1016 0x11e450888588017 0x24544158a8d07c6)))) (q (q (q (w 0x1aea005c5250016 0x1ae434285610772 0xcc4241400b8016 0x2e444040f189ba) (w 0x14661dc870c894b 0x1a6c29ec3e30fe1 0x82c0cd454b8a32 0x152c37f456182fa)) (q (w 0x14fc40083e68a97 0x127c31e800b122a 0x32c010858a87cf 0x8d411b89bd1312) (w 0x32e127825312c6 0xf9e1f380950a95 0xf9c36686651385 0x15ce4b3863e87cf))) (q (q (w 0xf9e2b983b907cd 0x9441278041000d 0xf9e29e83e68ae7 0xf9e1f383e91055) (w 0xbb21f4c87f009d 0xc3c34541df83be 0x15f6513804e8a7b 0x16ea2edc7e5009d)) (q (w 0x15943cb4205840a 0x18163f8868a8beb 0x5f4105816d0ac1 0x19443e1416d835a) (w 0x22ec38e83768ac3 0x207c4e784270662 0xf9c2be80a5104e 0x5b44e4437787c6)))))))))) (q (q (q (q (q (q (w 0xddc24f88eb0c0f 0x125a1bbc57d0462 0x18121bbc37707c6 0x155a1bbc37707c6) (w 0x112224bc2831052 0x10ac40784970e26 0x257c4b983e30afa 0x127c303437786ee)) (q (w 0x15f433482310d1a 0x1bc224bc91506ee 0x1b3c14183e70ace 0xddc385857d092e) (w 0x24540ec437792be 0x8841db84ff0116 0x257c1f3868b0b02 0x31c07e83b900ae))) (q (q (w 0x125e1f383770016 0x252c36689c30d15 0x31c2be8497014a 0x4f42a583e70016) (w 0x126c2928377079e 0x23f41a5400b812a 0x1c0204ac50307b2 0x3ac304434b8856)) (q (w 0x149c40840e581ca 0xf6621089ce86ef 0x13a08bc435022d 0xa7402743e78ebe) (w 0x125e41189ce886b 0x13a24dc7a909f5 0xa7613c829d0ace 0x17602e80a101f9)))) (q (q (q (w 0x1ff4041804b0239 0x1a5a041c15900de 0x291a24fc6910016 0x149641189cf081e) (w 0x1e322a5c4270f5d 0x104c225457d8762 0x181621388c88b03 0x15d627189470ae9)) (q (w 0x13a21ec43d11a1 0x10cc43240b5816a 0x8ac027443386ae 0x112c4c68a948457) (w 0x182e1dc89c68c0f 0x186e1928491152d 0xa6231ac96f0f45 0x25c43bc8071010e))) (q (q (w 0x19941db88830fb6 0xecc1d646558826 0xa9e153804e875b 0x13a0abc157009d) (w 0x91402742418482 0x58e0b1804e848b 0x13a124c249009d 0x91c02742438486)) (q (w 0x8fe11f804e848f 0x2ea330c743009d 0x2e402740bb8462 0x2c6058804e8173) (w 0x13a057c0af009d 0x146c02740b7816e 0x147e28f804e8a37 0x13a290c521009d))))) (q (q (q (q (w 0x89c027415d82ba 0x8a6114804e844f 0x13a14ac295009d 0x594027415f82be) (w 0x59e0b3804e82cb 0x13a155c2ab009d 0x1f6402746838efe 0x1a7e11887e08d3b)) (q (w 0x13a351c739009d 0x20d4027429b8536 0x1a9e3f4804e8d4b 0x13a14bc297009d) (w 0x221402746a9907a 0x5ae0b5804e8d57 0x13a357c913009d 0x246402746b1924a))) (q (q (w 0x1b8e4b6804e8d67 0x13a389c961009d 0x199c0274487890e 0x1c6e3b8804e8ccf) (w 0x13a38ec8e1009d 0x1e3c02747278e4e 0xe5e1cb804e8e73 0x13a39fc77b009d)) (q (w 0x2674027474393da 0x1ab6356804e8e8b 0x13a132c265009d 0x28ac027475f944a) (w 0x1dae3b5804e8ee3 0x13a1bac375009d 0x8c4276477b905a 0xaa6154804e89db)))) (q (q (q (w 0x13a3bfc9d1009d 0x24c027478390fa 0xa26144804e8127 0x1e7a166c2310599) (w 0x1f04027478d8462 0x47e118811e8f1f 0x13a0c3c187009d 0x804027479f912e)) (q (w 0x1ebe493804e8403 0x13a3e0ca2d009d 0x8c40e644a5894a 0x13e0c2804e839b) (w 0x1f7a0b6c23102d9 0x2c37a4185803e 0xf9421942318df6 0xa940f5868c8867))) (q (q (w 0xa9633487c283d7 0x15bc2b8838b07ad 0xe1436183408fa7 0x3a407186128faf) (w 0x13fc1b684628fb3 0x12d40cb436d8982 0x77a2afc55f0fb7 0x1c0a065c0cb1312)) (q (w 0x91a0efc2310772 0x1192118c229052a 0x9f428347e18d52 0x108c20589228a0f) (w 0xae43a286cc8847 0x214c4f347458cca 0x10723f1c5570aaa 0x141c2fe87e587ea)))))) (q (q (q (q (q (w 0xf3c37b84d50fc6 0xae42b8856f09a6 0x94c46383d28fd3 0xc24193891e8fd7) (w 0x262c2b2844d11ee 0x213404d82530b76 0x105c20d84190ce6 0x1fac3a282bf057a)) (q (w 0x186c37a849d137e 0x1bdc063868b07d6 0xc9e29b86f101e6 0xac415c87f90dfd) (w 0x182c378441993fa 0x1d164c0856e8c17 0x88432b88950bf5 0xbc409c8621076e))) (q (q (w 0x71437a860d03c2 0x9f436583270d56 0x15c42b7838b0fc6 0x1fa434586f70572) (w 0x17dc20e4657864e 0xfd62b883f50bba 0xf3c44881250d99 0x1b6c0dd868a8bbb)) (q (w 0x9520ddc5dd0d8e 0x14d44338617099e 0x1b1c34c842b01da 0x1a1212ac98f0db6) (w 0x218c17b44cf824a 0x95426781250cb2 0x6f4116826085ef 0x197448380ed0a6a)))) (q (q (q (w 0x133e3a986b4845b 0x1e441f0839b1125 0x14d411684c7099e 0x241c076842b026e) (w 0xafc17b82550d6a 0x8b615881dd0576 0x956280850d0489 0x7fa17bc4290721)) (q (w 0x1c2a0ffc70d017a 0xe4613c828311ce 0x133e3848a1d0d19 0x7a60f481ed049d) (w 0x1ac2086c0b50219 0x7b613c868d016a 0x37410184a30345 0x1f022eec15f090e))) (q (q (w 0xac40b78199107e 0xb94176877704a6 0x3740f680bd0d76 0x1c4c12a8187090e) (w 0x17740af8521016a 0x121c06e80b5020a 0x1ac434641998d1a 0x66436780b5086a)) (q (w 0xb4c3c9868c8333 0xa9436741ed8d9e 0x130c0b28462890f 0xa5e27282968bbb) (w 0x163a0b4c87502d1 0x7a42b7403f807e 0x139613d823683d3 0x1e1c12e81a70965))))) (q (q (w 0x15c415885c301c2 0x1a2c1dc868d07ca 0x38623586330ad2 0x221c25c804306c9) (w 0x1cf449a85c70b82 0x242449186191036 0x1a2c15a82bb0d26 0x1a5c26986990856)) (w 0x114c22c85710ada 0x10e07082c308d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,212951378718396210410770571270),(5,2040039),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(19,7181353014),(22,8117486230121823289488),(24,1613965),(25,32040223829836485148057604),(26,9003056068993060470933),(29,66527634972742),(31,1842011281465352196),(33,623990998920328663064912838721),(35,104465886683271),(38,71939609694261269792940167),(39,127008962355252),(42,7305658333200229924999),(46,29138736037893),(59,936844939492425864),(62,12886237208),(65,1035937327514755217),(66,936828446482432135),(67,114360954527884),(72,155037179535383),(73,127008962437172),(74,77078097902025242429817047),(75,8781695141208258961583),(84,3099161102320341663748),(85,8296188897092454597129663573721092),(86,92919001432197),(87,84122639949876),(88,10000425012),(89,2150190459931704790379820694519812),(90,10268876852),(91,84122639835188),(92,10000310324),(93,684629066775560245),(96,102266460979345),(98,68726724976693),(100,38084963802053049397657676),(101,67128163972646423129277604466977529900),(104,10939588632),(105,824242854582845526),(106,140202162200723),(110,7895967656007152246870),(111,9371914347487110922366),(114,968379483135443008),(119,1040449723704950919),(120,1044962121573064870),(129,77077507502623843809411206),(133,14430093465),(134,118757524570164),(136,25691592326373262003085316),(139,1126020867820282043),(142,126457864577158),(143,9335092958719802409013),(145,66496491662127333733630085),(146,16980123831),(147,495453140528062471),(149,698140965102223493),(150,468418346275250181),(153,30238247649287),(158,1108013067185864867),(159,32039928803546088658378772),(160,544992186538844167),(163,1148523470914871417),(164,2398355985746165424149),(169,1315079681447600132),(170,1315106069726666756),(171,95119098552372),(172,15436669071),(174,92919806599220),(175,125905424130100),(176,1139537714687344809),(177,11610923060),(178,125905692565556),(179,125905155432500),(180,76473561146694287958245569),(181,9335079442970970488884),(182,70126220960337375603793973),(186,1324087980348203017),(187,2150187988283678254020764511936558),(194,382835107062423557),(195,137999716352052),(196,8560329705974398378119),(197,819750800968704134),(198,3837386685925585788937),(199,1035927981531652230),(200,68723839246356),(202,9335083946571133788180),(203,59380608049237),(204,1031441972680376372),(210,1148557008570073174),(212,139101174259764),(213,1806001728584532012),(215,17114562767),(217,869298643609600052),(218,1148536116372553878),(219,2150190451166623618251340910895125),(220,8412372896833289756741),(221,558494188187418678),(222,102266259734690),(225,292768064733552672),(226,68723839320109),(230,604186981049308247016554692661),(231,105016045478050),(232,139104597057698),(233,572018179933921327),(234,1787959290313760772),(235,117657945415704),(236,138554371768461),(239,126458199474278),(240,8523227183),(241,3837386676580475330592),(242,262474420308425729700408737796),(243,572014334193360943),(244,69823149563951),(245,139102583791702),(246,140202094542912),(247,14646962521644095184919),(249,57733181517058012800630920),(253,8191282194922742087814),(254,14362542104),(255,9335016360686188675095),(256,138546787024920),(258,119687567144357779625836561),(259,292766964148019217),(263,1139536612759576738),(264,16980418779),(269,74357129228999522687311910),(270,1099005867796832419),(273,106115624304785),(274,7084401001952498221200),(275,12282388532),(276,12550823988),(277,12013690932),(278,69827310379055),(280,1098981124422664244),(286,1639370194458026028),(287,103365100077108),(288,1098981675118133300),(289,1098981675118002228),(290,1098976176620339252),(291,9002857882567748780084),(292,1107989974219931700),(298,135800693096500),(299,1842018980529963033),(301,824251650810216583),(302,104465886920854),(306,869287647687901236),(307,136353804124245),(309,4612100384781706362926),(311,29139205824517),(314,16644751480),(315,139102650900633),(324,139101174251572),(325,37480611406061045989883948),(326,37480611392548597437677612),(327,4990062093292194452270971035762856),(328,106115557081250),(329,139101174309026),(330,12685107252),(331,626468995061985794956127911988),(332,139100905914530),(333,12953428020),(334,106115556352025),(335,1139544861647347933),(336,17046683735),(337,139102986444973),(338,14362878038),(339,12684992564),(340,1139531663682060340),(341,16980090932),(342,76774980764688875326193806),(343,10773366968937525706756),(352,9335020864835638796351),(353,1753256),(354,106115691282594),(355,9408884439711967797410),(356,1026938370905677910),(358,105561505751093),(359,106115691421858),(360,1819482839713095684),(362,105015642783906),(363,1139532216122589270),(364,9372022455321329352886),(368,122106193731488467680346156),(369,262472003637472711597468532780),(379,140202229817551),(380,139103724306519),(384,887298196832829572),(385,896305396087570564),(386,124804368744580),(388,8389238853),(390,314474553005995162341541863468),(393,468429891281559557),(394,563007134804648013),(395,454914145603756037),(396,97926828761958441661038596),(397,1031444175261311109),(398,13691822212),(399,15302434948),(403,64682217385393862585278489),(406,468430991934283783),(411,257522056684557132460414148628),(412,126457663250566),(419,59380540940373),(420,139102919524567),(421,125359291662422),(422,1837526928123871308),(424,923326993851793540),(425,32947139744644019507281964),(426,932334193106534532),(428,3911115112128344326160),(429,986377388634980484),(430,119860593524899),(433,57180846399558),(434,68726456688710),(435,1148540514888941654),(436,609133602643964077208531836936),(438,1044961021390094500),(439,14899937485),(440,9003056068993060839629),(442,136904566972468),(443,1121516718235771078),(444,9076843046387410395302),(445,68726456885293),(450,8523489359),(452,4685932413567103057924),(454,38387453479846891496267846),(455,1035925232349929606),(456,8707827020394528219189),(457,16712007895),(458,1148557004140126233),(459,1148513574035144756),(462,69823398966405338145874054),(463,131401304367238),(470,119860794368084),(474,571990141984759834),(482,1801492083522568210),(488,16980361361),(490,14811038588906117376638985),(491,3911137635074820390988),(492,1004420928229703848),(494,69826370871355),(499,1148557007630123060),(500,56823350899569048402034740),(505,3911128624576493879323),(506,4685860350474903339026),(508,118761216073925),(510,1103488024330076322),(514,122407170722233866495664149),(515,2048219),(518,1035927981531652233),(522,139105000005837),(524,9335092880645349171255),(527,4649047937566741291033),(529,17114554513),(530,68725651234869),(534,1148536114761793698),(535,16979230784),(537,9408947489558740263065),(538,12953559092),(539,140204243116222),(540,140204712845519),(542,1148553159339507874),(543,9335151506615073841314),(546,1148538865755807952),(547,8523220013705361375385),(556,16711983319),(561,1062977070777794724),(563,139103590449315),(564,30225543846351477412085766),(568,57181517373487),(571,8707750515283405938852),(572,1121521665903616084),(573,68726725271643),(574,136905573982377),(577,1071984270166769830),(579,14362001472),(587,981903480452645032),(589,1071971072335650908),(591,11275272294),(592,1787946645930033170),(594,81922609545268),(598,139104060407869),(599,1787940598146211846),(600,1324114369231110150),(604,1010196854899893411803036221484),(605,1639370194458083372),(606,4575283472122610548780),(612,8781695134059420057773),(613,534855082711522775972787028022),(615,117658012811350),(619,38388006936220543641698364),(620,161084157927433),(626,35738087759892),(627,140204712976591),(628,68723033874452),(629,382841706414252057),(630,1144053409075879989),(631,8412535012124344885302),(632,1076475222860218556),(634,9076653868811560468633),(643,15089999660526313381934),(652,139652339056725),(653,16712114228),(655,16980549684),(656,16443547700),(658,1139530566989439144),(668,136905574121687),(669,4575269962973801201740),(670,11275116613),(671,16712007896),(672,1148553160883421371),(677,120960776331471),(684,68725651185709),(687,76473782561643820227534933),(688,1581224),(689,139104060407996),(690,32040297616812779986280454),(691,46733271146521),(697,25995041347460474903658517),(698,9408965512754483560623),(699,3911124121526621863942),(700,140203706269886),(701,1135032458745126981),(702,139103120851149),(703,213856219611140),(704,16980361424),(705,3099161103420054618116),(706,218254266122244),(707,119861130412236),(708,3910970979345934680080),(709,222652312633348),(710,3318039),(712,81919790981188),(713,139101174308948),(715,3252503),(716,31435797966661147397955637),(717,32039854985043497118449708),(718,3186971),(719,3219739),(721,3318049),(723,3219749),(724,3252517),(726,3350821),(727,3186983),(729,3252519),(731,1769972931565568044),(732,20771337617173416109866833921016447020),(733,1783483730447679532),(734,1769972933713313868),(735,1819512527466643500),(736,1842030525603495980),(737,1144014372185055295),(739,14905541226988472623148),(740,454899300049461268),(741,32038895686787773938122796),(742,80273342496855),(743,12819161143),(744,3318085),(746,252565763055637102942576877574),(747,1806001730732277836),(748,1824016129241759820),(749,103915527094324),(750,1044961020786090036),(751,963859940253941892),(752,3318097),(753,563000535318634528),(754,9408979023552896024738),(755,9334899235208362172484),(756,3318111),(757,13691822245),(758,69826370871351),(759,80273342496875),(760,1787975784867209222),(761,92368775725188),(762,2576128493782097382601223768997894),(764,1026900988382969956),(765,80273342496852),(768,32947139744651717431099436),(770,16980304079),(771,122060556419240),(772,864771401797632064),(773,139102583791700),(774,4095636594410358423596),(775,1134987379439861884),(776,1143994578694602878),(777,963850593599782998),(781,4686017986907825692697),(783,819735405523927094),(787,16980476097),(791,127008962699471),(794,562985691106353184),(797,684627416702812184),(803,103909553512473),(807,968374537145360519),(809,139103791849648),(810,16979730516),(811,38388007003764642447548441),(813,1130522268155822230),(815,1035908187637710950),(816,103363959160884),(817,16980222145),(819,135802303709236),(821,12953452605),(822,968378385771675814),(823,68726255427661),(825,459414994438791188),(826,1139548709803647145),(827,127005875339414),(828,68725181653069),(831,71939646596776409890603142),(832,127558852305022),(833,139100503048244),(836,544991085953859592),(842,17114833079),(846,1098981675453677620),(847,864783495821230133),(848,1117012568181407864),(849,136904768413748),(850,103363288014900),(851,1098976177224319028),(852,124805576818740),(853,14429610036),(854,16979796020),(855,92368977051700),(857,125906027847732),(859,8560329707622524969126),(865,8523472967),(869,4686036000755103023157),(875,17114562705),(879,130857454837965),(880,860288146155643045),(881,1031424931324395572),(882,1144039658134085701),(883,1044949475578585250),(884,1144039658134380649),(885,1116972980930379896),(886,1026920778719633462),(887,125352446599252),(892,68725584339004),(899,68726255263789),(909,16980336692),(910,4612231009513811648564),(915,139100503089204),(917,68726725025851),(919,76473819401112416920371362),(923,57181517307911),(924,16980590644),(925,1071984270166614182),(926,35735805804561),(927,10067533876),(928,544994935452770372),(929,1031427681043161140),(930,314470019349641102605624467500),(931,139104798736604),(932,1148557009576755388),(933,1148544913472061602),(934,140200014823574),(935,140200014921878),(936,1139538264443338948),(938,16980582615),(939,10939170840),(940,1148557009576493229),(941,4464575992126815543303),(942,69825297129527),(943,783716505988833332),(944,968379483134885942),(945,269902968825057839341090422788),(946,139103590645948),(947,16712106199),(948,55528894136325),(949,134153036259380),(950,136354274590840),(951,77078356160953570572337314),(952,1112516666678607924),(953,1130504121851306078),(954,164714279950016637046879349429945071976452),(956,16980222140),(957,1139536611148767284),(958,100615381483667),(959,84122706968628),(960,855784546259771542),(961,1148557008368492596),(962,571992890495336480),(963,14430027929),(964,1139541563179573456),(965,139102919516314),(966,9297843628468399939605),(967,8560329707620578394164),(968,139104060407987),(970,118208439959606),(971,69823350890534),(972,9076897086833690108082),(973,1135033558257049705),(974,33551602663466231273193518),(975,846766900167876660),(976,3911092592480805240836),(977,68726725025845),(978,12684599404),(979,16980336855),(980,15905824860),(981,9224471042172615352503),(982,9076897086833690108087),(983,7895895596213285339188),(984,14899970253),(985,17114652891),(986,68725651284021),(987,100616589557824),(988,139104933036201),(989,1026926273861558336),(990,12818243622),(991,117661570228358),(993,1581218),(994,74356059173766546995822742),(995,114905944981512),(996,562996687028002841),(997,8412535003326976540692),(998,454914145603985433),(999,9298230997419579277484),(1000,8191322743263783567505),(1001,4685950425766522617918),(1002,1026920776303419446),(1003,69825968332808),(1004,963870935705747542),(1005,130299108040789),(1006,12818833518),(1007,46732801245209),(1008,73753035317174658703458356),(1010,192420910907470),(1011,262474723720575854461816274952),(1014,92368640614409),(1017,1040437078246555702),(1018,112163542253718),(1019,76473265944738765915865238),(1021,1148539963052490914),(1023,122055858217102),(1025,17047404670),(1026,121501739679764),(1027,990910679707410631),(1028,140202498261199),(1033,57181383335972),(1035,74356280534697629862477956),(1036,38387490413869084560539692),(1037,562985690569318417),(1041,14497276111),(1042,1769677),(1043,14698610903),(1048,56631157776406),(1049,8191345280504581963926),(1051,139105000005820),(1052,14610384314611744284750),(1056,16980582563),(1057,1026904286045216792),(1058,68723436593188),(1059,1040457422433992870),(1060,12953550911),(1061,9076622340863510519943),(1062,8389042221),(1063,122060489080982),(1064,1026926829791813737),(1066,130857454657712),(1067,15301640279),(1068,14362673237),(1069,96766755176584),(1070,136901010202787),(1071,33539064520742),(1072,106114684649634),(1076,9408947485158747242658),(1077,1139536612960993444),(1081,1135032458745421929),(1084,15302574180),(1085,16040058942),(1089,1802447),(1091,1824004580007124998),(1092,34088551653395),(1093,140204712845502),(1094,60480119693399),(1095,9335043350396437823549),(1096,14362787894),(1100,95119098388615),(1101,16912310332),(1102,68725651284027),(1103,57181517045767),(1104,14429659207),(1105,57181517635663),(1106,4575283473772683313196),(1107,1099008066954502340),(1108,626464154635858901331324870681),(1109,69825297129531),(1110,468429892825489476),(1111,140203236507838),(1112,572025876515348512),(1113,108312969494662),(1114,1026940575633997924),(1115,76472675126447619791298585),(1116,12818833502),(1118,15436791910),(1119,57181383303245),(1120,58830852235332),(1121,140204713099471),(1122,108308875231240),(1125,981902380337037398),(1127,77078097870501145153880262),(1129,140202162446514),(1130,126459139006569),(1131,1139500321626857493),(1132,37782842991582288160604176),(1133,1108005919353659527),(1135,12684599388),(1137,468430990457823264),(1138,68726456885325),(1140,57181517504580),(1141,127556302217379),(1142,56629211357231),(1144,2150190451166623586725042732548100),(1145,57181517520975),(1146,1026926276277772352),(1147,218254735982601),(1148,47832917008403),(1149,131398619684902),(1151,139105000005852),(1152,477433793075593292),(1153,130299108040772),(1154,999917878961954969),(1155,14362869824),(1156,126455112474729),(1157,16980304017),(1158,1099008066954502308),(1159,16712122597),(1163,4575283472122610548773),(1165,69825297080375),(1166,16040583295),(1168,17114579119),(1169,14899970193),(1172,17114456254),(1173,16980426854),(1174,17114710206),(1175,1116976830227726456),(1177,571992890830938160),(1178,35735805788177),(1179,139102918746196),(1180,21442624430087),(1182,999917878962151559),(1183,1108012516826079367),(1185,1139538264443338916),(1188,468430990793498671),(1189,69823350890518),(1190,572004985794387993),(1192,68723839246372),(1193,112711754195080),(1194,140202430939286),(1195,7932955736241568268438),(1197,972895729294188680),(1198,262474724200222725575656284164),(1202,113812205387921),(1208,119860593524820),(1209,16913473660),(1210,84122639843412),(1212,140202162569366),(1214,30238717452295),(1215,104465886945415),(1217,10847153946332009775110),(1218,1842018980395655174),(1219,981897982155882520),(1220,14905446628856175190060),(1221,262472003637481721545837961260),(1222,1818829),(1223,16913186940),(1224,71939646596776407676010630),(1225,1135026966690889852),(1226,139104663568484),(1227,14832083004),(1228,68725651284013),(1229,1035947774888738918),(1231,17114341564),(1232,544991085618315332),(1233,1044961020786090148),(1234,3763342978061292322820),(1235,1135026966892232828),(1238,139104932520105),(1240,1139532215585275928),(1241,69825901027375),(1242,999917878961954963),(1243,139103724937380),(1244,120960709165209),(1245,3911128627875431432268),(1246,55529699713069),(1247,47832917008409),(1250,17114259609),(1253,9076870068535266394247),(1254,3837377668280836333574),(1255,119860593524904),(1257,382835107062530056),(1258,14899937487),(1259,13691822229),(1260,1148557008099983522),(1261,10847153946333620658230),(1262,1319612968828518444),(1264,14905446628856040955950),(1265,134151358545972),(1267,4021867640762514702414),(1269,95669055668379),(1271,140204713033943),(1272,1139538262832316561),(1273,69823350931503),(1276,468421095188398085),(1280,14899970255),(1281,139103590703292),(1282,10773348945741916348420),(1283,125351507066965),(1284,118759537975444),(1289,17114562776),(1290,1116971880478351369),(1294,16711491737),(1295,140204444647593),(1303,12953452709),(1306,1139542110183596194),(1307,140204713124030),(1308,16980361432),(1310,609136625549358421578226147490),(1314,309517049787042102961060036652),(1317,10773348934746800029700),(1318,1139547059999326328),(1320,70126220757663846895992982),(1321,13691822215),(1322,139104865493112),(1324,869299193499730082),(1325,1103503969262198971),(1326,38387195225431508561436716),(1327,140204713083068),(1329,1139548708260118696),(1330,262462935623810849065494691844),(1331,314468809833471633321965903916),(1332,1040453574143295638),(1333,122060220711095),(1334,69826370822199),(1335,1144040757646008425),(1336,9335151500565344010402),(1337,1139544860908699810),(1338,8707908163812231250052),(1340,125355600846953),(1341,14027366532),(1342,122060489080974),(1343,1139537714687058082),(1345,125355265302633),(1346,139103456428220),(1347,1376343),(1349,1044962121103048879),(1350,135252212474006),(1351,139103053660244),(1352,105009199374355),(1353,32040297648342925180059654),(1358,118209782268051),(1360,3984965149812410785837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722927,get4 s2722927 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722927 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c08e838f09f5 0x10ac076895707c2 0x15b415885c309a2 0x12fc3c887470ae2) (w 0x15a423582c30086 0x198c3028a628087 0xec41ec405391fe 0xf944dc84491046)) (q (w 0x4762b0868681c3 0x10a43d840438086 0x10cc40489ce834f 0xda21c7c52d07ca) (w 0x1fb422581390746 0xe3c31989230c32 0x14b4343846b1212 0xf94224438f8852))) (q (q (w 0x1a5c0d3838e87b3 0x69e34d856108b2 0x29449a40438086 0x1a2c0218858871f) (w 0x11262a484068087 0x1e2408f81f50551 0x114424a83710ca6 0x229c01b831d0a3a)) (q (w 0x194428e84bf136e 0x170a0fac0430d22 0x15a43e485710126 0x1b7c4e743718d16) (w 0x18bc24a84db0f66 0x12ce34583b90d1a 0x12cc34d83710239 0x1a4431981f50d32)))) (q (q (q (w 0x38434640438086 0x10e021868b0772 0x12e2070c1c10469 0x170c2b741c18706) (w 0x136c34d41f58d36 0x25c3d681bc86e3 0x101a04bc53108a2 0xfec09a44b38a22)) (q (w 0x7dc0fc84b30a2a 0x13044e780970316 0x10c20b86510986 0x120423f83311396) (w 0x18ca04bc53108a2 0x24c4da83e50fbe 0xdc4598a7b051e 0x25c22f84610296))) (q (q (w 0x272c3458043082e 0x241201bc53108a2 0x1f243db409787ca 0x105c32880970c66) (w 0x148428e86990086 0x4da01bc68b006e 0x7dc0fc8253017a 0x5bc01b86850316)) (q (w 0x10c20b89cb0902 0x181a01bc53108a2 0x140c0218417080e 0x4d61b88036812f) (w 0x1a1c26f81cd14b1 0xac41ec86330f92 0x105c32881350ade 0x134434584510086))))) (q (q (q (q (w 0x1a6204bc097006e 0x112a04bc097023e 0x1a1c26f81b309e2 0x15a42b781f50562) (w 0x134402184170ca2 0xdc404b8093006e 0x2942b94037806e 0xde24a8036812f)) (q (w 0xf8c1bb88db0671 0x213c419411f8a4e 0xac415f868501da 0x77402184170ade) (w 0x4d601b869109aa 0x14920c5c1c305dd 0x18641c7863307ca 0x1a1c155868b07a2))) (q (q (w 0x1d9447f80530a8a 0x702029c043082e 0x1614194834106ca 0x28c45885bb0b82) (w 0x24d409c881b013a 0x1a1c49186190fda 0x1a2c24884170d26 0x114c2b086330d32)) (q (w 0x116434b81350086 0xf6402980370d22 0x12ba021c043082e 0xd941de83430652) (w 0x8f425d83cd0cf2 0xd02029c4910aa6 0xe0c2f6847502ea 0xfbc5228819070e)))) (q (q (q (w 0x180c2d880530806 0xa1428385b70b76 0xf72029c49104fa 0x27630083530716) (w 0xdc3488043034d 0x47a01bc68b10b2 0x14a021c00b06ae 0xe6c156869103ba)) (q (w 0x1d743c380db0662 0x1a4c2ab89050d0a 0xdc1ff84530d16 0xf94213856905ca) (w 0x14c22c869680a7 0x102c4e784130d32 0x1a6a029c0370822 0x1a341f2805305ee))) (q (q (w 0x104420589cf150e 0x18bc3464053806e 0x102c4e7868b0772 0xb6208fc0370822) (w 0x4dc1d0811312f2 0x109c075807b0262 0x237c11f407b8886 0x1ec35785f302ce)) (q (w 0x104420589cf0d56 0xffc20986990d3e 0xee434682e5006e 0x594216407b8d16) (w 0x1abc01c8576826b 0x59634586930132 0x16fc0bac4d50add 0x39c1f041a78b8e)))))) (q (q (q (q (q (w 0x221c2bb40e78a6a 0x69c07385f30072 0x59c09a869b1332 0x1a4c03d88df047e) (w 0xee434684270ca2 0x47c3488165113a 0xdfc31982e50d3e 0x1a64208840b139e)) (q (w 0xdc1ff868b0826 0x59c35585f280f7 0xccc08fc8df047e 0x5941dc868d00f6) (w 0xdfc02982e50d3e 0x1a64208840b139e 0xdc1ff868b0826 0xffc34f811e80a7))) (q (q (w 0x14c49e82e5006e 0xee4346842702ca 0x104420589cf06fe 0xffc20986990d3e) (w 0xde34582e5006e 0x106127804104a1 0x15da01bc0370239 0x164412340538be2)) (q (w 0x47e190868880f7 0x27bc4458a350ac5 0x29c3b441358826 0x59e0e58aa082cb) (w 0x18cc1f283490a49 0x166434c8567034f 0x14f434584b706d6 0x14f422b80370d1e)))) (q (q (q (w 0x5aa0e0c0370d1e 0x19bc34c84130556 0x70401b868f0d16 0x29e4247849e82d7) (w 0x5ac0e0c0370d1e 0x10ac4c6849682d7 0xb420e1c3e30086 0x5040e5c0a3110e)) (q (w 0x1f9a0e6c73d126a 0x72c19b80f70776 0x72e474845b0282 0x7d607e801f12b9) (w 0x72c0fa80a312b9 0x7240b58693039a 0x1d0434581c108b6 0x1a3c0e186970a7a))) (q (q (w 0x5944ae41cb806e 0x14f434586930396 0x70401b868f02d6 0xa0c1dd84bc8397) (w 0x155c25e41f5846e 0x7d411983bb078e 0x228434441f58392 0xd342d682af003e)) (q (w 0x72c31981f50776 0x1a5c3a0845b11d2 0x14f434586930386 0x5ac0e080370d1e) (w 0x7c19786888387 0x16b42e982af0002 0x204c1dd834d0b7a 0xd0c1c086888397))))) (q (q (q (q (w 0x18cc1f2810c83ef 0x15c00f815309b2 0x115c0e481cb03ee 0xf3c34586931026) (w 0x5ac01b868f0a7a 0x70c348800b0d2e 0xaac2b1416b8382 0x8dc1e385568387)) (q (w 0x5ac34581cb8506 0x104c45481a683f3 0x1a2c0b581f90d32 0x70401b868f0a7a) (w 0x5ae2a883cc806f 0xde16180370239 0xda08ec3b90549 0x4742c941a78416))) (q (q (w 0x7f20e0c03704ee 0xda0fcc1c10c0a 0x9d4420820b8526 0x8cc3aa8a548467) (w 0x82e332820a8467 0x119a0e8c51d03a1 0xd3c0e8800d063a 0x230445687a083a3)) (q (w 0x8f618781510b32 0x1c4409f83ff1401 0x8dc11c8133047a 0x7e40e88427014a) (w 0x4fe105811d06fe 0x235442884dd10a9 0x8cc0e8813f0916 0x5b60b68a70827f)))) (q (q (q (w 0x124c45a84091506 0x122c01b821f0ca6 0x46451e41d1827e 0xa8c0e881198a0a) (w 0x2a0c45a84090f16 0x124c09f853102c2 0x122c01b821f0ca6 0x2354108899a82c3)) (q (w 0x4fc10f865302c2 0x58601b84910916 0x5860b0811d0c15 0x746350800b1335) (w 0x14c408c867b02d9 0x1e2c151867b0e3e 0x123c0e884090086 0x87c329813f02c2))) (q (q (w 0x14e438a41198916 0x46401b416d932a 0x4660b0848b02da 0x1514329831b0639) (w 0x29342ae820f02d2 0x147422c84bf0cf6 0x4fc0b0848b0232 0x87c42e82928233)) (q (w 0xdc0b0811904ea 0x58649b89708233 0xc1c187886b0bf1 0xf3400780170026) (w 0xbfa0b4c3ff0812 0x5a42b1844b09e6 0x1f7c13c814b0856 0x5a609f8567014a))))))) (q (q (q (q (q (q (w 0x23fc32087db0c4d 0x5a44c384090a8a 0x58408e8119027e 0x704119813f0cc6) (w 0x4640d482888233 0x4fe0ae823e823b 0x1bfa0b4c30f0c81 0x26fc15882b9146e)) (q (w 0x123c2af416d8772 0x6a6005853703be 0x1bc40d485090f71 0x474483851f02da) (w 0x6a450e81fc8353 0x1ab40fe41a990f2 0x1d7420b8a388383 0x241c28f8a5f1006))) (q (q (w 0x70407983eb023a 0x195431041a98352 0x6a615581a88383 0x294402848f116d) (w 0x7f40b686f1061e 0x9d400581df143a 0x6a408e890710f2 0x1f7c474823c82db)) (q (w 0x74639b830f0ace 0x1bc20efc4930de2 0x1d8c37841f9861e 0xacc2b9420b8e0a) (w 0x82c37885f10b76 0x1d0422d88e902a2 0x23b439b81df03f2 0x124c48381a9137a)))) (q (q (q (w 0x5b43828879023a 0xf4022868883bf 0x1e5c0ff82528417 0xadc2b941ff8cd2) (w 0x27c0ff820b134a 0x7fe08e890702ca 0x236002808d1525 0xe420ffc1ff0de1)) (q (w 0x7fc11b8457096a 0x124c48381a903f2 0x77c0b68879023a 0x104c45b86f083bf) (w 0x21e40ef849303f3 0x7920efc1a902da 0x26fc04d88bd0566 0x1bdc07982f9018e))) (q (q (w 0xf0405941ff8772 0x2cc47c80a88167 0x162c06540b3865a 0x23420c804102ee) (w 0x5440ff80b3117a 0x241c4de8237046a 0xee437b811d0926 0x220c3bc8160811b)) (q (w 0xee404682790826 0x6a40b6887903be 0x1d22059c037011b 0x7f2065c4e7151e) (w 0x25340af878f0f3e 0x9e406586ff09da 0x147424c841905da 0x32e08e83b90d9a))))) (q (q (q (q (w 0x1d9441b8675151d 0xdc176815184f2 0x4741dc86cd0166 0x200c268892c82c3) (w 0x5b615882b908de 0x32c45e832502c2 0x4741dc86cd0166 0x10fc45e40cb806e)) (q (w 0xee4332851d0922 0xee43328a7e82c3 0x7f4234877a82ef 0x5dc45e832d137e) (w 0xba447c82eb08a6 0x2cc01b81610196 0x32e08e83b90d9a 0x4741dc816d0d99))) (q (q (w 0x5b40a882ee82db 0x32c0bb88bd064a 0x474366803702c2 0x10f2065c3b90166) (w 0xafc0f441518a5a 0x5b60f9825e82c3 0xda0bbc3b90c79 0x106c1c641a98dc6)) (q (w 0xda0efc38509a6 0x128c01b415b82b6 0x7ce3a1803683d3 0xda0ffc3ff0935) (w 0x7401f41818302 0x1b2a00ec3430676 0x30c2bf403f8572 0xf4258420b817e)))) (q (q (q (w 0x16bc105825313a6 0xb8201eca050b4a 0x296a105c2bf109a 0x1a401b420f8842) (w 0x18841dc862280d3 0xdd41c885668423 0xdc04684bf0de2 0x133c31f811d0d9e)) (q (w 0x26b401b408d8a6e 0xfaa046c08d0d76 0x30411281f109ea 0x1b7c27d844f0946) (w 0x134444188cb0762 0x151c2b8856d0562 0x23fc3a387910a8a 0x69438684bf0cd2))) (q (q (w 0x1aea060c08d03d6 0x112c20b80c10eba 0x151444188cb0762 0x7ac367841311fe) (w 0x13ea060c1a50e1a 0x19d401b41a590f6 0x3043b2883705ae 0x7c624e80368183)) (q (w 0x30405987270d75 0x98c03380d2844b 0x52c346817902da 0x1d1c3c882350532) (w 0x104c33483910ac6 0xdc0a5844681a7 0x12d41a3845d117a 0x124c334822501a6)))))) (q (q (q (q (q (w 0x1bc418780b30d76 0x34e26780c10e02 0xda0aec15d006d 0x4fc01b416d8346) (w 0x55e0ab8036827f 0xda031c063006d 0x57c01b41838306 0x1414289824282bf)) (q (w 0x34606886708347 0x2be057822b0489 0x3cc3ab80b504c9 0x5f401b4225806e) (w 0x2de05b813e82fb 0xda09fca1f006d 0xec44dc422b943a 0x67c01b42338822))) (q (q (w 0x86610c81da833f 0x1c0211ac38b0c19 0x160a11ec4930182 0x2c38142438042) (w 0xee412d85fa848b 0x1dfc01b80dd015a 0x2d43be8a0907ca 0x193c01b40ad81b2)) (q (w 0xa403b40dd844e 0x17ec31083ad00da 0x2b40bb83b90272 0x84203bc0e301d2) (w 0x4e4014802f0246 0x38c03b863f0c26 0xda017c0ad01d2 0x265c01740778f02)))) (q (q (q (w 0x9e42ed82d500ee 0x95435389e3131e 0x140411386830cce 0xbe29a8509080e) (w 0x3a43ec83b90949 0x96e1dc86128247 0xecc0424265894a 0x259409780130236)) (q (w 0x142420382590092 0x226401b411b80ea 0x84408d825d05aa 0x9940fe80110272) (w 0xbc05c80b10246 0x212017c0ad0a6a 0x19842fd80e91096 0x89c0b182a700de))) (q (q (w 0x1a9409581208237 0x21c2ed412180da 0x17ec03680878242 0x92407480e3094a) (w 0x46e332811b05aa 0x1b416a80870491 0x21e33480b902c6 0x1cfc30980490109)) (q (w 0x92413182d500de 0xee433480870fb2 0x8441db82270236 0x2b40fe8139005e) (w 0x58c40b8a6a810b 0x1aac546824905aa 0xbc04280ed0856 0x5fc01b402f844e))))) (q (q (q (q (w 0x21e4bf8036810b 0x1072056c0ed0491 0xc243a0411b868a 0xc0c5354121896e) (w 0x4ae25187508247 0x4be210842706b9 0x5fe180821d0639 0x8dc1b982790251)) (q (w 0xc418e80a50176 0x3cc0bf85210bf6 0x211c53d83f88177 0x2ec31880d107ca) (w 0x187a05dc301028a 0x2ea0bfc125023a 0xda05dc31f03d2 0x1734309419d833a))) (q (q (w 0x129c01b40bb8176 0x1f424e88ea843b 0x692068c03701a2 0x115c1db8221096a) (w 0x235c18789350032 0x184454182c10bf6 0x2ec23385f9072a 0x9963b1834684b3)) (q (w 0x183c32e8259006d 0x145c23e407d80fa 0xdc307807d0cf6 0x3cc068407d8bbe) (w 0x183c0bf807c81a3 0xdc09585f880fb 0x4ae05d83050926 0x10a44f784e313b1)))) (q (q (q (w 0xd441ad858704b3 0x9de307807d06aa 0x104c0ca88b70bf1 0x4ac2fd80bb014a) (w 0xd1c32f412b8c1e 0x1fdc29885f9096a 0x104c1ef865b11fe 0xf94265894b017a)) (q (w 0x9dc308812b130e 0x17ec181817f0c12 0xd44307835b0b0e 0x1a82095c07d06aa) (w 0xd6c2c3812b0eaa 0x1f41aa83510c1e 0x5fe1dc86f68257 0xd9a03ec01500f9))) (q (q (w 0x153408b41958852 0x9de21d893c822f 0x70a144c0ed0fb1 0x147414f41c38826) (w 0x13626f804c851f 0x10ca149ca8d0f89 0x12a41a9429f8a5a 0xa9e29087e08547)) (q (w 0x252160c4ab0f39 0x156c14b40958a02 0x7de24981f6852f 0xc320efc32b03bd) (w 0x29400342c38922 0x84e1098036800f 0xda10ac215006d 0x87c01b4217842e)))))))) (q (q (q (q (q (q (q (w 0x8861108036843f 0xda106c20d006d 0x19401b406780ce 0x186030803680cb) (w 0xda0bcc179006d 0x64c01b417b82f6 0x66e0cd80368327 0x1e1a01bc1a1006d)) (q (w 0xd541ad85870606 0x142439c41a186a2 0x10ac18180bd07c2 0xd541ad85870256) (w 0x944307807d06a2 0xf9c30486110572 0xd6c2c3812b023a 0x183c03e835106aa))) (q (q (w 0xd6c091858685a3 0x187c03e835106aa 0xa243b9412385a2 0x17ec1dc8123082e) (w 0xd6c2c385350a2a 0x147c113835106aa 0xb4430f87830c22 0x183c095807d060a)) (q (w 0x14840af84648247 0x130c16283fc8257 0x52c304846508c6 0x8dc11c82790506) (w 0x1e1c31d85fb014a 0x48c05d83050256 0xda144c1e90606 0x60424242d1843e)))) (q (q (q (w 0x4ae0f4812a85af 0x68216bc53305ad 0x248c03540d181a2 0xffc10f819d025e) (w 0x2940c885530c12 0x118c25a84c1028a 0x7a405d82890286 0x1ae09180d10c76)) (q (w 0x11fa097c4930bf1 0xc1426d86810606 0x5ac2b341438c22 0x2941878347028b) (w 0x1f7c22a814482d7 0x4bc0cb8145814a 0x17e4068863b0246 0x5ac091419780d6))) (q (q (w 0x2c32f80d10c76 0x65c375806b0bf2 0x5e4148406b8bf6 0xb2c3ca825d05ea) (w 0x50a0b5c24b01da 0x87c17e414383e2 0xbea0d0c2cb032f 0x50a144c279043e)) (q (w 0x1ac12d42cb8a56 0x19ac2b3406b8bf6 0xb8610e853e85b3 0x1d9a174ca8d0605) (w 0x1734309806b0a36 0x3fc31d42eb8dd6 0x1cc09442f581a2 0x88c0df898d07fe))))) (q (q (q (q (w 0x10d4478826b00e7 0xafc15e85fb0146 0x17bc23581030c22 0x1ac068863b0246) (w 0x264158842b0c12 0x9ac03985be8447 0xafc15e8887086a 0x197c45786110bf6)) (q (w 0x182408080990446 0x2f4091806b0bde 0xbd421580bf0186 0x1ce068863b0562) (w 0x18442bc84db0205 0x2f421580730572 0x93c039c2b105ea 0x17ec34485f88207))) (q (q (w 0x12242408321092a 0x88e17583050a62 0x4ac19f81b907e9 0x88c32f849108da) (w 0x134405f85710716 0xc1405d856f01fe 0xf3c03580d10c76 0x40c0b7807305d6)) (q (w 0x273418785fa80e7 0x124409581010bf2 0x18ec18280bb02e6 0x40c175806b01a2) (w 0xc0c1698146817f 0x197c26d84890af2 0x18442968429017e 0x5bc175830500e6)))) (q (q (q (w 0x10ac1f040738206 0xba4039861f0a6a 0x187c29a80ff017a 0x1ce068863b00e6) (w 0x2b205fc1e10b11 0x1c1c05f82f10562 0x17e409185ef1162 0x14d405d83050256)) (q (w 0x234c30840ad80d6 0x1ac02f8227015a 0x1824068863b00e6 0xeec19185d8815b) (w 0x17ec23785bf11ca 0x13442f1889d11c6 0x50c27d83ff0cbe 0x17bc2b4852d0dae))) (q (q (w 0x764175812f0bf2 0x8841db80570116 0x48c2a7805f0032 0x34431d80730256) (w 0x40e05d830500d6 0x1e144588707017d 0x2b430f81030c22 0x17c09185ef0c12)) (q (w 0x18ec039812b0bf2 0x2ec182806b01a2 0x2b421a82fe815b 0x17c00c822100d6) (w 0x1ce068863b00e6 0x1ac21a821f05fd 0x24042018576815b 0xe2c12880c301ea)))))) (q (q (q (q (q (w 0x2fe15c875d0ade 0x184429681430cbd 0x1ac017861f017e 0x18242f78123079e) (w 0x1cc068863b015a 0x23a409387a08207 0xc3c18a831709a2 0x4ac11085f90936)) (q (w 0x1b5c1ff81030922 0x641db80bf0c22 0x182401781390c3e 0xc1405d85ef015a) (w 0xbac03580d10c76 0x17ec03983cf0246 0x1ce16586108033 0xbaa056c01904b5))) (q (q (w 0x4f418140bf8926 0x64182853305ae 0x65c304410383e2 0x187c4df894d0562) (w 0x6430980730206 0x322039c0d10c76 0xf4c2b583bf1146 0x223419280c704a2)) (q (w 0xd342ca80aa8193 0xd0447983bf0bae 0x239418980c9031a 0x1ac2f783250782) (w 0x2fc039865f015a 0x184c09180d10c76 0x1ac09585f90032 0x1bf2039c0bb060a)))) (q (q (q (w 0xf3c06540ab864e 0x1b4110885a8177 0xc9402e89a480db 0x1adc3cd4045808a) (w 0x56c0ce40bf90e6 0x34652880c9842e 0x1e6c05f80510096 0x14633e808510e6)) (q (w 0x346076867d01a1 0xa4081ca9d0031 0x40e03381028053 0xc42b3827903b5) (w 0x85c26184630dfa 0xa4081864b14a2 0xe643df80d101da 0x14cc04984510902))) (q (q (w 0x19f4439879b017e 0x2fe19182648127 0x14ec094835f13ad 0xc42b382790776) (w 0x3461ff86fd0e52 0xecc03884c106f9 0xffc36d838f0c56 0x3cc3c683290aee)) (q (w 0x39a038c3230e52 0x184032860f0856 0x22c22083e081cf 0x1bc04183db01ce) (w 0x3b421587d1042a 0x263c33e86c70a6a 0x1b6c1c7862b08d6 0x39e0c289f88107))))) (q (q (q (q (w 0xa0447689dd1495 0x13ac041856703a2 0x3cc3c6872905ca 0x144049408381ce) (w 0x7a427c40518302 0x40e269846e8127 0x48e10b820d0379 0x1bc2094c3e30a95)) (q (w 0xbe445e412b8856 0x840aa412f879e 0x16dc13f8845046e 0x49431b413d8b4e) (w 0x98c37080368287 0x214175414784ba 0x6163a7874d045e 0xda0c6c36106b1))) (q (q (w 0x8e20cbc18103e2 0x8da011c0250046 0xdac151402584fe 0x51e0a3819e8373) (w 0xb8a0ecc2bb02e9 0x15bc237856d08e2 0x4403e42239032 0x23a448b407d801a)) (q (w 0x5b212dc34708b6 0x5ec02481bd02ae 0x7c40be83788597 0x4c00b801885a7) (w 0xb5e2078409001e 0x1af431b87d51151 0x250c32985ea85c7 0x9c4287812308be)))) (q (q (q (w 0x153c03e876511fe 0x9c60f4851d097e 0x137c106890309ed 0x191c3b242e983e2) (w 0x23a40b388a485d7 0x159c1a383cd0776 0x29417586d10f76 0x13ea0b3c4910a9e)) (q (w 0x12b42b342f58246 0x18dc17584ef096a 0xa5c501894285d7 0x153c03e81e902be) (w 0x111440489a6852f 0x13fa17bc3e5053e 0xbe60f484c3042e 0x18ac02f813906d1))) (q (q (w 0xd0a180c3a3076e 0x72412d88bf0222 0x204c22b83170776 0x542088c7170af6) (w 0x26344c941c980fa 0x1bf43c683e513aa 0x74438b425b931e 0x1c8437e864b0d8e)) (q (w 0xb2e165819a83a3 0x5c009800f00e5 0x1aa009c3ab001f 0x5e00a800d0022) (w 0x208c4138233001d 0x5f402689908467 0x296422881f109be 0x11443e7404d843e))))))) (q (q (q (q (q (q (w 0xbfc0d984df05a6 0xa6e10f81f10536 0x19fc241804b006d 0x1b9c28584df02fa) (w 0xbf417f829b0366 0x76a01bc21f03e2 0x1182025c06f042a 0x5f628e84cd02b6)) (q (w 0x18e031806700d5 0xf2c00e406b845e 0x55c3af41b3813e 0x6d44aa800e83b7) (w 0x7a42ee8150836b 0x5b403380728537 0x1d7c118820d0596 0x148405781e9016a))) (q (q (w 0x256c36340af82be 0x35606a806307ca 0x150c2f284150329 0xc0e495872085ff) (w 0x1b1c20982ff05c5 0x6d2171c52d0772 0x34403880ed05be 0x1e3419483230aee)) (q (w 0x14b417f864b0106 0x1c617183b9004e 0xca4191816504c9 0x192c041878d0e2e) (w 0xa7c2be800e8107 0x1b1c17188c307ca 0x3462968429002e 0x1dbc0b2c8c305ad)))) (q (q (q (w 0xf9414f809504b6 0x6d62968429002e 0x4d43d384c5001d 0x8dc0da864b1186) (w 0x4d629680170ace 0x23543cd816504e1 0x159c0fe41658a5a 0xee409a898f01a6)) (q (w 0x35404a8758826b 0x158a04ac42907ca 0x35621c84c705ae 0x35439080710105) (w 0x9c068842d012a 0x4d413c80170772 0x9cc3c5407182ca 0x354271800f037a))) (q (q (w 0x222c4f784390ef2 0x2754208800e8107 0x10a41f2829f05ee 0x56c025862a812b) (w 0x74449a81c90986 0x192c0b280710496 0x9e404180950f1a 0x2242025c017026a)) (q (w 0x131c05981950ff6 0x263c1c880c10ef2 0xee409a82790096 0xdbc007404b802e) (w 0x10a41f2829f13aa 0x12e0e5804a80e3 0x29f421180d7073d 0x26342bc858712aa))))) (q (q (q (q (w 0x3a041c4311252 0x18aa04ac929086e 0xffc22d86d7039a 0xbe408887170af6) (w 0x80429684290602 0x1c8403e8151037e 0x12c03e816507ce 0x1e603c800e80fb)) (q (w 0xeac27081ff035d 0x10a44c68449001e 0x1f4068c151042e 0x34008801880fb) (w 0x1f1a00cc07d002a 0x61c1578575003e 0x2d42d4875f04aa 0x23a425a88390296))) (q (q (w 0xc3c1a3871d08b6 0x6640698701131e 0xee424887050cd2 0x1f606080b2803f) (w 0x113420583ab0b0d 0xfac218898d1426 0x6445e801f0167 0x1bf200cc5370096)) (q (w 0x64332825901a2 0x12e4e286b8803f 0x1bc40418a910151 0x254411b802101e6) (w 0xcb406586fd0506 0xe5a010c4910de2 0x10c4490802103b6 0x7c05986650096)))) (q (q (q (w 0x6629b80190dea 0x7e00c8071120d 0x10e41f382d702cd 0x8636689070cba) (w 0x18e401080d10db5 0x197448386d3003e 0x50c32540198032 0x8621a899e803f)) (q (w 0x62025c4c314e9 0x6401080170f86 0x660f780fa802f 0x1184183851300f5) (w 0x12d4010c52108c6 0x3400880ac80e3 0x9e4038400d802a 0x9414380328023))) (q (q (w 0x199200ac2370472 0x1ea4230400d801a 0x8c40de40338a42 0x57c29082d3006a) (w 0x7c40068451009e 0x1ee114824080e3 0x1be03782150115 0x152041c52b119d)) (q (w 0xcd40c1806101d6 0x20c09184c880ab 0x14ac21885410e96 0x20e3d981f109b6) (w 0xc0a045c00d002e 0x8a43cc40a98f92 0x2ce02f83d4815b 0x3460af81e90339)))))) (q (q (q (q (q (w 0x22206ac1d504a5 0x3a03cc95300f2 0x8844a98079075e 0x12ac2f6802680f3) (w 0x69c07682928113 0xc423140d78426 0xc6261815b0432 0x118a079c1d50941)) (q (w 0x85c261815b08ee 0x10c412800e8223 0xffc021c3e30252 0x4d61f182e08253) (w 0x3a0a1c1290df5 0x596215898d1402 0x19241c7890b0c51 0x61e09481430307))) (q (q (w 0x1f4a0cac06100e5 0x1f2439841a78572 0x4a43248143030e 0x6bc4c6800e8253) (w 0x42a0a1c4290892 0x42e1f28787100e 0x1f0a094c3ff0252 0x14c449f4187801a)) (q (w 0x4b6188812c835f 0x3409487c30db1 0x8ca021c3ff0086 0x35c0b5412987ca) (w 0x27ac01640d78a6a 0xa1c2dd402d801a 0x340de416b84fe 0x6f600682c4836b)))) (q (q (q (w 0x176a0e4c00d0531 0x3414841cb801a 0x7460068860839b 0xf9a0edc00d10d1) (w 0x3416a41ef801a 0x7fe006839683fb 0x2942109c00d0ebd 0x343974215801a)) (q (w 0x8a60068a728433 0xb1a119c00d0551 0x343e84241801a 0x73e00681ce84b3) (w 0x54212dc00d059d 0x340574151801a 0x136006804c815f 0xda132c00d14b1))) (q (q (w 0x340914037801a 0x9ce00682ca8247 0xbd2148c00d0535 0x340414293801a) (w 0x20e01881bc801b 0x9e43e6871503d2 0xbec37d80a5046e 0x1bec052823704f2)) (q (w 0x192436c821f0086 0xa6e21582588533 0x1bea14fc41304e1 0x1cc20c1c2990306) (w 0xa6402181830f6a 0x41c13b892e8087 0xf9408580db0eda 0x1ffc03141078086))))) (q (q (q (q (w 0x10ac3c3810702b2 0x1db2031c04301b6 0x10c08587870662 0xae404b404380c6) (w 0x66c206816c80c7 0x10e09a8042812f 0x99206dc6fb04ce 0xb6c03b41079516)) (q (w 0xb7c4c6809480ef 0x279c2aa40958a5e 0xb042b6410b8aae 0x60e0c0821482b3) (w 0x51a0c9c1930209 0x7c40c0826300d6 0x61c36c406b8a66 0x63c5298462828f))) (q (q (w 0x7a4064815b0986 0x12e1b6804a831f 0x18fa04ac4310129 0x2343854267899e) (w 0x614071807284ef 0x1bc2071c18501d2 0x6b404b40e98086 0x2c1258a2f03a2)) (q (w 0x36c367821f043a 0x68402186bb0086 0x9dc3e480430d9e 0x2e07480db0086) (w 0x1b3204bc0650329 0x2c1dc80e9830e 0x6564c489be830b 0x944158843103b5)))) (q (q (q (w 0x26c2c58195037e 0x31c4be80fb0142 0x138400740fb8dee 0xedc110842309fa) (w 0x4e43108431131a 0x253437f852301f6 0x2c06d8185043a 0x243c23c40fb8d72)) (q (w 0x36c02180fb0a52 0x3ec1dc800a81f7 0x3ee1e886248017 0x2c06d822b0c79) (w 0x36c1dc826681b7 0x352005c00b0086 0x8da021c5bb0aca 0x16c1a040d58292))) (q (q (w 0x47436a40db8652 0x9c39687290bda 0x7ac36741498956 0x4cc1438042830b) (w 0x10bc37e4043846e 0x5e60bc825e832b 0x1bfa0c2c1850e15 0x51422b41d1814a)) (q (w 0x15c411a856e83b7 0xcf2133c5cb03d7 0x168c184813b074e 0x166c4a4856e850f) (w 0xefc1b284e91032 0x94192849103be 0x156411142998016 0xefc1b289bb084a))))))))) (q (q (q (q (q (q (q (q (w 0x2c192849103be 0x7c08e864a8553 0x406684b0803f 0x1f438540018006) (w 0x46405486d280fb 0x47a054c7210dea 0x1c5c0ce8a6900ae 0x93c01880bd02de)) (q (w 0xbec15881bd04a2 0x1f7c21582790296 0x87c08c81950ace 0xc60f8800b05ca) (w 0x1eec36885e70799 0x45c09140cd832a 0x3c40cd82d7001e 0x26dc066879702de))) (q (q (w 0x9e401881f10ef2 0x45e11c814b046e 0x18ac0b782210335 0x1bf436d838f0f2e) (w 0x7c411c814b022e 0x1e9c0b240318062 0x47637e81178826 0x1f40548031014a)) (q (w 0xffc14787ca8063 0x1afc35c80a505d6 0x1c8a018c0310d8e 0x7b438640a98116) (w 0x7b604586c8823f 0x24d4157c90b0c59 0x1cd408c81d10dba 0xb06005807d0116)))) (q (q (q (w 0xc6005803103da 0xa40c4851301dd 0x7c410f82d10336 0x9e406640ef8302) (w 0x3360ca80a50ace 0x70445b834b01f5 0x5920c4c271126a 0x3340c480a5126e)) (q (w 0x3bc00582d704e2 0x3360f8818101e2 0xcfc38b83071345 0x15c01483210d12) (w 0x96402a806f14d2 0x6040f8842b01da 0x1b6c1c7862b076e 0x2c07780cd0dfa))) (q (q (w 0x1c02014c0310606 0xa438580c103f2 0x2c495879a8053 0x14602886c68063) (w 0x3ea037c28f04e1 0x9bc1a588f50272 0x336005803d0232 0xf444f88421001d)) (q (w 0x23d41c786250442 0x1bb40c080ef01e2 0x8f403786ef019a 0x33600584930916) (w 0x58413485f50515 0x53413c8111036a 0xf42b387df0266 0x29400584930916))))) (q (q (q (q (w 0x14c422882d300a2 0x33438586fd10e6 0xa4245800b0062 0x14604586fe8063) (w 0x1ba2066c08b0e69 0x2a4066808b00de 0x52401840fb8016 0xa601480fb0ad2)) (q (w 0xa41e7812f131d 0xc602e83888053 0x246c25b83ef0fa5 0x3ee0628425057a) (w 0x1ef2021c7690085 0x9409982fb0aca 0x1bd4097c0a5053a 0x58442686d3043e))) (q (q (w 0x39c1c2832e8293 0x39e01e8133025a 0x20e026825b0105 0x39a096c1f10de6) (w 0x4b436640e7814a 0x213409e85d301ce 0xa401f814902c2 0x10c05280e881cf)) (q (w 0xfc0b080e701f6 0x4bc09640438052 0x39e0b0884d043e 0x1fc08981af03f5) (w 0x444072813b036a 0x9e400d826f05a6 0x159c01e862f08a2 0x39c21586cd0da2)))) (q (q (q (w 0x10c249813d0b42 0x7c40b0884d0a62 0xa4005803f0292 0xa74424856e8037) (w 0x6c37b84ab059a 0x6e014803f090e 0x44435e814509dd 0x77413281cd037a)) (q (w 0x87c35f81f104ce 0x29401284e90d6a 0x1bb201ec0290d72 0x2c35a803d0106) (w 0x1ae201ec6bf03e2 0xf6014803d0f92 0x10e27e891d020d 0x6e00d80270079))) (q (q (w 0x130c02b88c508c5 0x76a01ec0c902b6 0xf601e86d10f76 0x23d40888279046d) (w 0x60c5348321007a 0x92c3f9800b0ec2 0x10ac36680a503e2 0xa424381a10da6)) (q (w 0x1944a9403d8036 0xcd43fa839d00e6 0x4dc0d68217045e 0x3b410a866d14d2) (w 0x1bd409581f10302 0x1bc43e486cb0562 0xa400d803d0f92 0x82c143898a8037)))))) (q (q (q (q (q (w 0xa2444d403d909a 0x16c49c803d059a 0xac44d280450836 0x26c1df82530062) (w 0x31c4df81610142 0x1ad2018c54f0ce6 0x6c0148031030e 0xc40d089068063)) (q (w 0x171a018c01b079e 0x1b2c0c88405109a 0x155c1b582e5059a 0x6c01887a30506) (w 0x22c36e401b8052 0x904077870c8063 0x1a2438c403d83e2 0x674088832100ae))) (q (q (w 0x5bc21581bd14d2 0xac4128824f017a 0x1f7c14e814b05f6 0x87c01e81ed0dfe) (w 0x47c045803103e2 0x2c00d80a90016 0x342b386fe807b 0xf400580a90506)) (q (w 0xa84014c01b0052 0xf3c45e800d0036 0x272c039401b8052 0x46416c86fc8053) (w 0x104c175403d843e 0x6c2488125032a 0x68436340458016 0x59a01ec03d008a)))) (q (q (q (w 0x1b6c0ca800b0826 0x88a01ec01b007a 0x79400a88e50786 0x79c42681b700ba) (w 0x154a00ac00b0922 0xe9c2ec82a307e2 0x1da419f83430646 0x75407b813b0046)) (q (w 0x16ec00a85a30032 0x12440f380250b7e 0xfca00ac00b109a 0x29b41da836b09a6) (w 0x6dc13f80c5084a 0xbea00cc015014a 0x5413c84ab0fba 0xfdc3e94015846e))) (q (q (w 0xaf41da891b06d6 0x23c413f80c5084a 0x294050809b0dee 0x12440f3884d002a) (w 0x4a00ac21f0016 0x12d40d280138762 0x134c20e83ed08f6 0x16fc2b785710bd2)) (q (w 0x15ba022c0270b96 0x11402dc4d508e2 0x2c24884e9004a 0x1ae2022c015043e) (w 0x5402280a50342 0x6200ac03d0036 0x2c24881e7109a 0x17a426987e48033))))) (q (q (q (q (w 0x172c2df856f0ae2 0x1b5400c849100b6 0x6600584e9004a 0x5400c80a50d99) (w 0x8da00ac03d0036 0x2c018821f0cd6 0x2c00a808b03a2 0xea408d856c802b)) (q (w 0xd0c19f832308da 0x17842f488f70046 0x9ec4f085bb11e2 0x8dc3cb8889038e) (w 0x12440f382b90472 0x6600589350112 0x23dc07e889f019d 0x1bf2011c00b0922))) (q (q (w 0x260c05f80318382 0x8c00180051496 0x16ec2c685a90b66 0x6c49a84910b7e) (w 0x15ba001c00b002a 0xc00d84d5045a 0x5427280190112 0xa0411b40038036)) (q (w 0xc62001c0150006 0x162c47b83290eb6 0x352002c5bb0ba2 0xae44a5804114ca) (w 0x6604d80a103ce 0x17442c583290631 0xad42e380b30eea 0x124417782f3045a)))) (q (q (q (w 0x9b41fb810e8047 0x17142cf85b71156 0xea201ec2ed0412 0xcfc18c830b0206) (w 0x17842c5832901b6 0x78401e40458ba2 0x3e402285c705da 0x2c24880230272)) (q (w 0x16e04d80a1014a 0x1624880050b7d 0x140f0822d05e1 0x5d44f0405d8016) (w 0x4e407c82e7008a 0x124402d827b00ba 0x284052800b0112 0x9ec02e405b8136))) (q (q (w 0x1fe441800e80bb 0x16c14082070061 0x6c00a8003014a 0x76445880048007) (w 0xf402285c6800b 0x1244002813901f2 0x28414187c903b2 0x1600581910136)) (q (w 0x1bc435c829b0c41 0x6400281bf1036 0xc0c887c90922 0x6c00a800b0112) (w 0x1a54157870c8007 0x33449a82c103da 0x1600180150016 0x1200cc08b0e59))))))) (q (q (q (q (q (q (w 0x742002c0150322 0xc002800b0116 0xee415481ba8007 0x2c30d83250076) (w 0xa6449a8030800b 0xc9401d80050772 0x17401140158016 0x38417940238016)) (q (w 0x2841e080230502 0xc9401d83b90552 0x106c0c640238016 0x3e4418833f0682) (w 0x54011813901ea 0xec24883bf000a 0x2242002c00b064a 0xf3c20f82a1012a))) (q (q (w 0xc002800b0922 0xac40f540038036 0x7c012816105f6 0x18dc11b8279043e) (w 0x18e4077808b0c9a 0x2c00186430c7e 0x16cc0008154800b 0x5840b585970b52)) (q (w 0x52c4db82370c96 0x193432186450472 0xc31b800b0116 0x8dc0e382388003) (w 0x52c4db864a802b 0x1600a80048037 0x85c11087790059 0x3c40cd81dd1362)))) (q (q (q (w 0x9ec0b7814b0aca 0x8e4325804104f2 0xfc15c82370f2e 0x193432181f10c8a) (w 0x5600580030116 0x1904187888f046d 0xc16b863d00de 0x192c0f8818101e2)) (q (w 0x190c00a86370322 0x1eac0da40158006 0x192c28e817d0432 0x124c0f880010322) (w 0x54421845105a6 0x18fc298800b000a 0x1902000c0030c86 0x172411d84e90036))) (q (q (w 0x1400082810006 0x7a000c0030c86 0x1340b440058006 0x10402c82b10686) (w 0x82c12740158006 0x185400a89a50b16 0x29c02183a3076e 0x140b0863d013e)) (q (w 0x87c00081f10c8a 0x3bc045864d0c6e 0xc321863f0c72 0x9a411a40058016) (w 0xac40da856f0ae2 0x5840e6804d0222 0xb4c077863703e2 0x1934321853108a2))))) (q (q (q (q (w 0xc005863f0116 0x18e400580051086 0x213400f40058006 0xc31c80050006) (w 0x3c4107800e800b 0x6d403186370302 0x8a43bc8563098e 0x190418782e90392)) (q (w 0x7c431e806f0826 0x22c32680010c86 0x2c00280030c7e 0xf1c04783c4802b) (w 0x19b439d84d10ada 0xad431b81ab0302 0xfc4f985570562 0x5432582830d96))) (q (q (w 0x432181f10c8a 0xc31f808b0c9a 0x24ca000c00b000a 0x60a00ac28101c2) (w 0x5431b81f101da 0x190c0008015837e 0xc31f808b0c9a 0x190a000c00b000a)) (q (w 0xc000884300de 0x6e43d1401b8016 0x155c36582bb056a 0x124c00d864b0506) (w 0x22c32680050002 0x1400a80030016 0x2c31f808b0c9a 0x5da000c0030c86)))) (q (q (q (w 0x1932000c0010006 0x7c31c40058116 0x291402940158006 0xac42b7804109a6) (w 0x16ec13c82fb0c7a 0x26cc3228025046e 0x2c001808b0c9a 0xd9426984b88037)) (q (w 0x79419481270282 0x18f404f80a70be2 0x26cc32285bb0b82 0x1244001808b0c9a) (w 0x1c121401f8016 0xaf442282510082 0x22c326801b003e 0x540018639043e))) (q (q (w 0x18e2003c00b0002 0x1c001863701ae 0x22aa003c0030c7e 0x17f402985bb083a) (w 0x23c19d801d0652 0x22fc1b5823703ba 0x7d413c81c9068a 0x204c25a88e90ac6)) (q (w 0x104c3208347061e 0x1914325863d053e 0x1c001808b0c9a 0x5600580010922) (w 0x27440988a303e9 0xdac31e86f914ba 0x76414185570f46 0x12443228007002a)))))) (q (q (q (q (q (w 0x2c045864d0002 0x53c40940078006 0xc31e829f0c82 0x2c0008491000e) (w 0x4426864a8003 0x1d12000c003000e 0xc941b281df0586 0x1e0058491077e)) (q (w 0x600181770001 0xee40ef83bf0215 0x22c38c40038506 0x6e0bf8704802b) (w 0x61200ec08b1005 0x1aa00fc70b01a6 0x1c0c000802381b2 0xb6045870c804b))) (q (q (w 0x2c01286bb007e 0x96000801f090e 0x94018c1290001 0x1b0c1c289a0804b) (w 0xf3c01188908077 0x263a011c0250002 0x941e7803f09da 0x173c0cd403d8ad2)) (q (w 0x241c10f8a2f05fa 0xf3c01181f1007a 0xee40284023804a 0x94011803d8016) (w 0x8e01283cf117a 0x2ec448402588d6 0x1a01fc00b131e 0x22441dc884d0dee)))) (q (q (q (w 0x5c150803f0046 0xa003c00b004a 0x8c1dc89070dee 0x105c2c04003807a) (w 0xe942ec85b513b6 0xd0410883a3074e 0x6c125805700d2 0x22f41928491077e)) (q (w 0x2c0008007004a 0x161a00dc003131e 0x8e209898d1106 0x21420b88b904b9) (w 0x6c08289750046 0x400380d9126e 0xc4c783b9007a 0x68400340038016))) (q (q (w 0x10043e940038006 0x1b0c08140078806 0x1004201870507ae 0x1bc414184910aae) (w 0xc38180170e1a 0xcfa00dc00b004a 0x6cc19488d90102 0x13a41a689850796)) (q (w 0x15b452e84d30c6a 0x100c20084910036 0xa0c38187050aae 0x9400b870d0de2) (w 0xc24380030016 0xc40018001003e 0x342001c0ad0003 0x4106817b00c2))))) (q (q (q (q (w 0x40cc863e8017 0x6e00080ae802f 0xefc1b288b10b35 0x8e19281e303be) (w 0x66c0cf81cf008d 0x442a94025810a 0x1b3a008c0010aae 0xc6000863f044a)) (q (w 0x10d43b586a500e5 0x66c0b680490002 0x14840af81e9043e 0xfe35a803d8002) (w 0x9e400087a90041 0xce00080328043 0x106000829500f5 0x1cc05c802b054d))) (q (q (w 0x104091827302da 0x40af85210d56 0x10e1dc82768083 0x11600080af0c79) (w 0x9c416b83ab052d 0x40b140478002 0x13600082488093 0x8fa029c001048d)) (q (w 0x40a940598002 0x176000851a80b7 0x1482031c0010a3d 0x411340698002) (w 0x1be00082aa80d7 0x72a03dc0010d39 0x435140818002 0x21600086a88107)))) (q (q (q (w 0xfa2047c0010d55 0x40f740958002 0x27e000828c8137 0x199a050c0010d65) (w 0x438d40a58002 0x2b60008726814f 0x7fa057c0010e71 0x439f40bb8002)) (q (w 0x3160008212817f 0x8ca063c0010ee1 0x413540c98002 0x34e0008200819f) (w 0x13a06ac0010f5d 0x4058404f8002 0x2d600080b48163 0x8c205cc0010171))) (q (q (w 0x412a40d78002 0x386000815e81b7 0x70a072c0010449 0x40d140e78002) (w 0x3c6000815c81df 0x55a017c001005d 0x40f940f58002 0x3e600081a881ef)) (q (w 0x43205bc001016d 0x401b40fb8002 0x3f60008290806f 0x372081c001052d) (w 0x403840dd8002 0x600080d080e3 0xee40698047002d 0x100c2dc4017808a)))))))) (q (q (q (q (q (q (w 0x135426981c50022 0x193432284530ade 0x193407082b90116 0x1a429c86490116) (w 0x11400b801b03d2 0x5c01e8638802f 0x31c48740178036 0x6c00b81d6807b)) (q (w 0x1be404e4017808a 0x11e25c85070aaa 0x1c7c038c53100e1 0xee4038863e813b) (w 0x5c022801b0c86 0x2a3c1d58102802f 0x15c2022c6fd04e2 0xd8c29d407187de))) (q (q (w 0x1c42b784d308da 0xf2419f40718112 0x35c091800100ae 0x134c23685770132) (w 0x5cc0b780e100d2 0x22415c80710bda 0x11ac14f879b079e 0x33415c824f008a)) (q (w 0x11622c829f0e62 0x6d426080031325 0x18bc29882d3121a 0x1143908451009e) (w 0xe14f80e100d2 0x15bc25580070021 0x14a003c2b90cae 0x118401a84b50f4a)))) (q (q (q (w 0x116034850b0a1a 0x12ec048859d0bfd 0x100c20081a680a7 0x1c37d872500e3) (w 0xf3c07081e90006 0x46a048c459002e 0x154c2df82a30bd2 0x2440084099838a)) (q (w 0x7a400180070df6 0x116400b83cf01c2 0x604b80008123 0xc8c2c588f713f1) (w 0x25e52285bf0b76 0x1cac128805304d9 0x5cc04b405384fa 0x714029824f02e2))) (q (q (w 0x14422984030802 0x22242358a6f0032 0x7a407080110116 0x884000405380a2) (w 0x5bc126873d0c5a 0x291419184728003 0x24a04bc2b3056e 0x12d41db822111f6)) (q (w 0xa1440d85550c5a 0x24e028808b012e 0x24c019850b0435 0x23c53780530002) (w 0x10ac23581e901c2 0x63a000c08b0032 0x85c025836d0056 0x3840a880fd1242))))) (q (q (q (q (w 0x4399842903d2 0x116400b846b0122 0x35c0da40018006 0x14c4015c2d3006a) (w 0x1c0548451009e 0x7a40018001013a 0xf3c00b806901c2 0x2e4039400188b2)) (q (w 0xce06580c08007 0xee407081e9000d 0x200c019898f0156 0x1e00080170116) (w 0x5e0f480e10079 0x6000800704ea 0x1be2003c9210175 0x1f4a010c4010042))) (q (q (w 0x102019c56f0956 0x61c483403583d2 0x262000c001006a 0x56201ac403113a) (w 0xf6201840107ae 0x6e000801b0c6d 0x17c40d87d70b35 0x3ac03a82ac8083)) (q (w 0x194036400b8016 0x187400580730097 0x10ac04782b50082 0x1b0424881d90fa6) (w 0x100c0108569079e 0x1b14172801b0022 0x1b1c0f480e108b2 0x2e00086b9053e)))) (q (q (q (w 0x1afc228804f0055 0xa7c36380450016 0x403480e103d2 0x71402385708017) (w 0x4005803e8023 0x5e00b86c48017 0x2e000800b1121 0x2c364808b002d)) (q (w 0x25cc39840018002 0x5e02182748017 0x9d200dc2450e11 0x14437d40218196) (w 0xb601687088057 0x1ac05080b100e5 0x7a4012800101f2 0x600080f701c2))) (q (q (w 0x1e200bc01d002d 0x1d40308131022a 0x19bc3e9401d81d6 0x11b42ea40258776) (w 0x4040fb885f14da 0x784059809f0d12 0x1e14177818b12fa 0xc3c04482b91112)) (q (w 0x10613c8094807f 0x984039804903f9 0x14d403580ed011e 0x2c4001404381ba) (w 0x11602186bc8007 0x1c418780410aad 0x11e1e782748083 0x1c02024c00110f1)))))) (q (q (q (q (q (w 0x438b8001022e 0x13c1e78048809f 0xe2c01a80108093 0xae43ae85ed03b2) (w 0x437980490e22 0x440c386d08023 0x74c2f640118002 0xf444e860c806b)) (q (w 0x7143888011006a 0x17b43ae838b0572 0x437980010092 0xd401b86d0806b) (w 0x1242a780110e1e 0x11438040118002 0x442b80010022 0xd610e80828023))) (q (q (w 0x24aa00fc01f0c7d 0x142425a82d3068e 0x2bc07380c9150a 0x4a431e841300de) (w 0x7e00f80d30022 0x1bc438280250021 0x1c1401240378572 0x3540c980da808b)) (q (w 0xac4043804d04ba 0x1bc400880d9008a 0x7c09480371122 0x191415c8024808b) (w 0x7c02280110c7a 0x7c0218636803f 0x42200fc0450c7e 0x4a40184045816a)))) (q (q (q (w 0x61c31c4031803e 0x7e018801f0093 0x76025801d00e5 0xfc04781390c56) (w 0x10ac00f8011023a 0x19bc4804031822e 0x15bc25585710716 0x7c32b82b90022)) (q (w 0x10c36340318062 0x1ae201fc031022e 0xec533404b8086 0x9c3ea80250776) (w 0x10c000866f0e0e 0xc401f80110096 0x61c08b86da804f 0xaf41114031804e))) (q (q (w 0xce1bd81210066 0x33a01fc02701d1 0xafc01d8033007a 0x281c012830f0776) (w 0xc401f80010022 0x960088493004e 0x9401380430d69 0x9e03e8025830e)) (q (w 0xc620980a700fd 0x943678037004d 0x1bc2013c025054a 0x18c03d814b1026) (w 0xb2438586bb00de 0x40088025004e 0x15c10181968067 0x2f401780ff05e2))))) (q (q (q (w 0x60412f82b104c6 0x1bc201bc06b0a66 0x1c0c09082230776 0xbc4588705006e) (w 0xcc16486cf0e0e 0x9c35d8011003e 0x941528001004a 0x9408b800a804b)) (q (w 0x9c0468708804f 0x204a005c0250016 0x1c42ab828500b6 0x40405188870b56) (w 0x30c37d8725142a 0x23c215801c804f 0x4e4013873c803b 0x7c012801d0c52))) (w 0x940a3800b0022 0x27826a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229),(1,1220742),(2,83571340419096),(3,17114579116),(5,8523841622),(6,2089191),(7,14631420108),(8,1040484),(9,1786065),(10,125352782274660),(11,117656200904789),(12,8456708203),(13,117655798071382),(14,1761425),(15,8523530264),(16,1139547059528589367),(17,2576175536713955095383625148235808),(18,8523817046),(19,968343745853046839),(20,74357719601440902301761668),(21,16644030548),(22,136353804173398),(23,12281454625),(24,2072780),(26,2039991),(27,127005874462745),(32,2576175536713955086375877480030263),(33,1761463),(34,14496768150),(35,16643981399),(36,10201071640),(42,127008022601863),(44,12617810068),(46,2040053),(51,10268778629),(53,1499315),(55,2072765),(57,9798992004),(59,12282355862),(64,1548462),(65,16712007863),(66,15235055764),(69,2089081),(71,1761427),(77,17114833111),(82,16577429652),(86,16980041881),(90,1253525),(91,12617719941),(92,1220741),(95,1228947),(98,11678285977),(105,16912449560),(111,9371914347487110922366),(113,140200014545016),(114,1581209),(116,688192),(119,15235252372),(120,1351813),(121,14646962510098753273860),(122,1417381),(125,14496768136),(139,2072791),(144,563016480787832909),(148,1761433),(154,2040023),(159,17114800372),(161,17114562775),(163,16643981376),(187,10201260056),(188,1107989974220161199),(195,193),(226,68723839320109),(246,100064014835766),(248,1908967),(251,4464566976134622248968),(258,119687567144357779625836561),(270,2040041),(273,314468810350093065073837162540),(277,2039961),(299,1842018980529963033),(329,130857723101370),(353,314474553374961569013124489260),(361,135255434215599),(422,1837526928123871308),(457,16712007895),(548,2089179),(619,38388006936220543641698364),(652,139652339056725),(746,252565763055637102942576877574),(827,127005875339414),(836,544991085953859592),(882,1144039658134085701),(887,125352446599252),(899,68726255263789),(947,16712106199),(956,16980222140),(962,571992890495336480),(980,15905824860),(1037,562985690569318417),(1092,34088551653395),(1096,14362787894),(1112,572025876515348512),(1118,15436791910),(1138,68726456885325),(1140,57181517504580),(1155,14362869824),(1178,35735805788177),(1189,69823350890518),(1190,572004985794387993),(1222,1818829),(1223,16913186940),(1290,1116971880478351369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722927 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x9c09a80430d89 0x3cc1024027804a 0x4e445887851036 0x4e408088890146) (w 0x1b143148a150572 0x61c36c8043003a 0x1c94005801f0df6 0x9c2458393004a)) (q (w 0x443828040803f 0x61c36780350d76 0x94384800b0de2 0x7c00d848f003e) (w 0xa2005c0250022 0x2dc05280ef017e 0x252c0f88279017a 0xb0c26888bd09ae))) (q (q (w 0x8406981c50ade 0x1bdc05a83cf0572 0x19da00dc00b0772 0x1dc45e80c501ea) (w 0x34c38380d90046 0x6c44880ad005e 0x441dc83cf0dee 0x6e00581770016)) (q (w 0x1241e780e5120d 0x1bba00dc00b0036 0x2c00d80010772 0x7e1dc800a8037) (w 0x2a00dc01b0df6 0x1de40184021929a 0x2c1e7898f00de 0x4841df82228047)))) (q (q (q (w 0xdc45888bd091a 0x1c1c37b8891005e 0xee41e780230042 0xee407480110016) (w 0x2c023801b0016 0x8ac0bb800a8023 0x253435c401b8022 0x874041801f0016)) (q (w 0x61c48380110036 0x1c52005c00b079e 0x460058001002a 0x1cd2002c00b0009) (w 0xac00b808b022e 0x26c38440158016 0x2c00a87310e66 0x37a00ac015008e))) (q (q (w 0xf9407d804500ce 0x14045802d002f 0x4a4384401b8016 0x18b200dc01b0c92) (w 0xd3400e82570272 0xb418783bb11d2 0x64472802b0116 0x54008848d03da)) (q (w 0xa4a008c00b0036 0x6c41ff84e10f52 0x1c0a18013001e 0x542148449131a) (w 0x2c00887330e12 0x3e1dc802a800f 0x5e2003c00b000e 0x46297806b05ba))))) (q (q (q (w 0x22c1dc80430e19 0x4e00580070056 0xe001808100b1 0x1c00980e30e65) (w 0x3c400140158016 0x1ccc00880150012 0x1e00580070026 0x24d40fb85d50d11)) (q (w 0xe402a862d00be 0x1c8c372808f00e6 0xac38c870d000e 0x12000c0010016) (w 0x16005870d002e 0x2e4001808505a5 0x14000800901e2 0x1c391870d0a62))) (q (q (w 0x22c005800f0016 0x1c006871e8003 0x600580010e66 0x17409f800b0dfd) (w 0x1d9c28c40038002 0x17409f800b00ba 0x1b72000c0010006 0xe0058001030e)) (q (w 0x4001808b028d 0x17409f86dc8007 0x61c00580010006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h20 h28 h36 h41 h44 h58 h59 h64 h78 h79 h92 h100 h106 h112 h120 h128 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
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
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2722927 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1180,Z2335,Z3816⟩,⟨Z371,Z1511,Z2642,Z4016⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R u121 Z2930 121),Z4125⟩,⟨Z971,(R u37 Z1959 37),Z3318,Z971⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1227 120),(R u112 Z2409 112),(R Z3907 u106 106)⟩,⟨Z473,(R u78 Z1540 78),(R u120 Z2684 120),Z4037⟩,⟨(R (R u78 Z718 78) u80 80),Z1765,(R u121 Z2981 121),Z4152⟩,⟨(R Z1040 u92 92),Z2009,Z3470,(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1336 u92 92),(R u112 Z2466 112),Z3932⟩,⟨Z516,(R Z1574 u15 15),(R u120 Z2791 120),Z4059⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z3104 u92 92) u128 128),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1077 21),(R u57 (R u41 Z2080 41) 57),Z3525,(R u21 Z1077 21)⟩⟩,⟨⟨Z173,(R Z1390 u92 92),Z2589,Z3992⟩,⟨Z548,(R u79 Z1599 79),(R u120 Z2840 120),Z4084⟩,⟨Z925,(R u37 Z1906 37),(R Z3207 u128 128),Z925⟩,⟨(R u21 Z1131 21),(R Z2222 u105 105),Z3670,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1205 u20 20) u56 56),(R u112 Z2358 112),Z3823⟩,⟨(R Z404 u80 80),(R Z1521 u14 14),Z2646,(R Z4021 u20 20)⟩,⟨(R (R Z614 u80 80) u92 92),(R u36 Z1723 36),(R u121 Z2935 121),Z4130⟩,⟨Z982,(R u37 Z1970 37),Z3323,Z982⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1268 121),(R u112 Z2414 112),Z3915⟩,⟨(R Z481 u14 14),Z1544,(R u37 (R u21 Z2710 21) 37),Z4043⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z1775 36),(R u121 Z3029 121),Z4158⟩,⟨(R u21 Z1057 21),(R (R Z2035 u48 48) u56 56),Z3491,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1340 u92 92),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3937⟩,⟨Z528,Z1584,(R u120 Z2795 120),Z4064⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1880 37),(R u121 Z3143 121),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1083 21),(R u41 Z2126 41),Z3602,(R u21 Z1083 21)⟩⟩,⟨⟨Z184,Z1447,Z2593,Z3998⟩,⟨(R u79 Z555 79),Z1614,Z2850,Z4094⟩,⟨Z930,(R u37 Z1911 37),Z3211,Z930⟩,⟨(R u21 Z1142 21),(R u112 Z2268 112),Z3701,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1218 120),(R u112 (R u78 Z2370 78) 112),Z3866⟩,⟨(R u1 Z417 1),(R u78 Z1529 78),(R u36 Z2655 36),(R Z4027 u20 20)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1727 36),(R u121 Z2941 121),Z4142⟩,⟨Z1016,(R u101 Z1985 101),Z3328,Z1016⟩⟩,⟨⟨(R u65 Z68 65),Z1288,(R u112 (R u79 Z2418 79) 112),Z3921⟩,⟨(R u78 Z491 78),Z1553,(R u101 (R u85 Z2745 85) 101),Z4048⟩,⟨(R (R u79 Z772 79) u80 80),Z1808,(R u121 Z3039 121),Z4165⟩,⟨(R u85 Z1062 85),(R u120 (R u112 Z2051 112) 120),Z3500,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u121 Z2516 121),(R Z3982 u20 20)⟩,⟨(R u79 Z539 79),Z1588,Z2806,Z4071⟩,⟨Z903,(R u101 Z1890 101),Z3178,Z903⟩,⟨(R u85 Z1106 85),(R u41 Z2183 41),Z3639,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1482 85),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4004⟩,⟨Z562,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2895 120),(R Z4114 u106 106)⟩,⟨Z954,(R u101 Z1934 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z954⟩,⟨(R u85 Z1156 85),(R u41 (R u37 Z2281 37) 41),Z3746,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1223 120),Z2394,(R Z3900 u20 20)⟩,⟨Z459,(R u78 Z1536 78),Z2677,(R Z4032 u20 20)⟩,⟨(R u79 Z660 79),(R Z1737 u33 33),(R u121 Z2974 121),Z4147⟩,⟨(R Z1036 u92 92),(R u101 Z1996 101),Z3427,(R Z1036 u92 92)⟩⟩,⟨⟨Z88,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2425,Z3925⟩,⟨(R u78 Z502 78),Z1560,Z2771,(R Z4054 u106 106)⟩,⟨Z794,(R Z1814 u100 100),(R Z3099 u128 128),Z794⟩,⟨(R u85 Z1069 85),(R u57 (R u41 Z2067 41) 57),Z3519,(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 Z148 36),Z1385,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3986⟩,⟨(R u79 Z544 79),(R u79 Z1595 79),(R Z2830 u56 56),Z4076⟩,⟨Z921,(R u101 Z1896 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z921⟩,⟨(R u85 Z1112 85),(R Z2217 u105 105),Z3663,(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1500,Z2626,Z4011⟩,⟨Z576,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u120 Z2908 120),(R Z4119 u106 106)⟩,⟨Z967,(R u101 Z1940 101),(R Z3261 u128 128),Z967⟩,⟨(R u85 Z1167 85),(R u101 Z2304 101),Z3755,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1182,Z2346,Z3817⟩,⟨(R Z400 u80 80),Z1513,Z2643,(R Z4017 u20 20)⟩,⟨Z606,(R u101 (R u65 Z1698 65) 101),(R u121 Z2931 121),Z4126⟩,⟨Z972,(R u37 Z1960 37),Z3319,Z972⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1228 120),(R u112 Z2411 112),Z3908⟩,⟨Z474,Z1541,(R u120 Z2686 120),(R Z4039 u106 106)⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z1771 36),(R u121 Z3026 121),Z4153⟩,⟨(R Z1041 u92 92),Z2011,Z3473,(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1337 u92 92),(R u112 Z2472 112),Z3933⟩,⟨Z520,Z1580,(R u120 Z2792 120),Z4060⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z3132 121),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1078 21),(R u57 (R u41 Z2083 41) 57),Z3545,(R u21 Z1078 21)⟩⟩,⟨⟨Z175,(R Z1391 u92 92),Z2590,(R Z3995 u106 106)⟩,⟨(R u79 Z550 79),Z1601,(R u120 Z2841 120),Z4088⟩,⟨Z926,(R u37 Z1907 37),(R Z3208 u128 128),Z926⟩,⟨(R u21 Z1133 21),(R u112 Z2255 112),Z3689,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1213,(R u112 (R u78 Z2359 78) 112),Z3824⟩,⟨(R Z405 u80 80),(R Z1524 u14 14),Z2647,(R (R Z4023 u20 20) u106 106)⟩,⟨(R (R Z616 u80 80) u92 92),(R u36 Z1724 36),(R u121 Z2936 121),Z4131⟩,⟨Z983,(R u37 Z1972 37),Z3325,Z983⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1271 121),(R u112 (R u79 Z2415 79) 112),Z3916⟩,⟨(R Z484 u14 14),(R u78 Z1545 78),(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨(R u79 Z761 79),Z1782,(R u121 Z3036 121),Z4159⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 (R u112 Z2045 112) 120),Z3495,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1341,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3938⟩,⟨Z532,(R u79 Z1585 79),Z2796,Z4066⟩,⟨Z883,(R u37 Z1885 37),(R u121 Z3144 121),Z883⟩,⟨(R u21 Z1085 21),Z2135,Z3608,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z189 u100 100),(R u21 Z1449 21),Z2594,Z4001⟩,⟨(R u79 Z556 79),Z1620,Z2858,Z4098⟩,⟨Z932,(R u37 Z1913 37),Z3231,Z932⟩,⟨(R u21 Z1143 21),(R (R Z2273 u100 100) u106 106),Z3703,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1219,(R u112 (R u78 Z2371 78) 112),Z3868⟩,⟨(R u65 Z434 65),Z1530,(R u36 Z2661 36),(R Z4028 u20 20)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1728 36),(R u121 Z2943 121),Z4143⟩,⟨Z1018,(R u101 Z1986 101),Z3412,Z1018⟩⟩,⟨⟨(R u65 Z69 65),Z1305,Z2420,(R Z3922 u20 20)⟩,⟨(R u78 Z496 78),Z1554,(R u101 (R u85 Z2746 85) 101),Z4049⟩,⟨(R (R u79 Z773 79) u80 80),Z1809,(R u121 Z3040 121),Z4166⟩,⟨(R u85 Z1064 85),(R u112 Z2052 112),Z3501,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2541,Z3983⟩,⟨Z541,(R u79 Z1589 79),Z2823,Z4072⟩,⟨(R Z904 u20 20),(R u101 Z1892 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z904 u20 20)⟩,⟨(R u85 Z1107 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3644,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1487 85),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4006⟩,⟨Z565,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2901 120),(R Z4116 u106 106)⟩,⟨Z956,(R u101 Z1936 101),(R Z3258 u128 128),Z956⟩,⟨(R u85 Z1157 85),(R u37 Z2285 37),Z3747,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1224 120),Z2399,Z3901⟩,⟨Z462,Z1537,(R u120 Z2678 120),(R Z4033 u20 20)⟩,⟨(R u78 Z702 78),Z1757,(R u121 Z2976 121),Z4148⟩,⟨(R Z1037 u92 92),(R u101 Z1997 101),Z3428,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3927⟩,⟨(R Z509 u106 106),Z1562,(R Z2776 u56 56),Z4055⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z3100 u92 92) u128 128),(R (R (R Z801 u14 14) u15 15) u48 48)⟩,⟨(R u85 Z1073 85),(R u57 (R u41 Z2070 41) 57),Z3521,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1387,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3987⟩,⟨(R u79 Z545 79),(R u79 Z1596 79),(R u120 Z2837 120),Z4077⟩,⟨Z922,(R u101 Z1898 101),Z3204,Z922⟩,⟨Z1128,(R Z2218 u105 105),Z3665,Z1128⟩⟩,⟨⟨(R u79 Z344 79),Z1501,Z2630,Z4012⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1656 u80 80) u128 128),(R (R u120 Z2909 120) u128 128),(R Z4121 u106 106)⟩,⟨Z968,(R u101 Z1941 101),(R Z3262 u128 128),Z968⟩,⟨(R u85 Z1169 85),(R u101 Z2322 101),Z3756,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1190,(R (R Z2351 u14 14) u48 48),Z3820⟩,⟨(R Z401 u80 80),Z1515,Z2644,(R Z4018 u20 20)⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 (R u65 Z1704 65) 101),(R u121 Z2932 121),Z4127⟩,⟨Z980,(R u37 Z1961 37),Z3321,Z980⟩⟩,⟨⟨(R u1 Z45 1),Z1229,(R u112 (R u79 Z2412 79) 112),Z3910⟩,⟨Z475,(R u78 Z1542 78),Z2688,Z4040⟩,⟨(R (R u78 Z720 78) u80 80),(R u36 Z1773 36),(R u121 Z3027 121),Z4156⟩,⟨(R u21 Z1050 21),(R u36 Z2018 36),Z3488,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1338 u92 92),(R (R u112 Z2482 112) u128 128),Z3934⟩,⟨Z521,(R u79 Z1582 79),(R u120 Z2793 120),Z4062⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1875 37),(R u121 Z3137 121),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1080 21),(R u41 (R Z2086 u33 33) 41),Z3546,(R u21 Z1080 21)⟩⟩,⟨⟨Z179,(R Z1392 u92 92),Z2591,(R Z3996 u106 106)⟩,⟨(R u79 Z551 79),Z1606,(R u120 Z2842 120),Z4090⟩,⟨Z927,(R u37 Z1908 37),Z3209,Z927⟩,⟨(R u21 Z1140 21),(R u112 Z2256 112),Z3690,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 Z1215 120),(R u78 Z2365 78),Z3825⟩,⟨(R u1 Z408 1),(R Z1525 u14 14),Z2649,(R Z4024 u20 20)⟩,⟨(R (R Z617 u80 80) u92 92),(R u36 Z1725 36),(R u121 Z2938 121),Z4132⟩,⟨Z985,(R u37 Z1974 37),Z3326,Z985⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1274 121),(R u112 Z2416 112),Z3917⟩,⟨(R u78 Z486 78),(R u78 Z1546 78),(R u101 (R u85 Z2736 85) 101),Z4045⟩,⟨(R u79 Z766 79),Z1785,(R u121 Z3037 121),Z4160⟩,⟨(R u85 Z1060 85),(R u112 Z2046 112),Z3496,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1358,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3939⟩,⟨(R Z534 u15 15),Z1586,Z2797,(R Z4068 u106 106)⟩,⟨Z900,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z3150 121),Z900⟩,⟨(R u85 Z1103 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3612,(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1470 u25 25) u61 61) u157 157),Z2613,Z4002⟩,⟨(R u79 Z557 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2888 120),Z4100⟩,⟨Z934,(R u101 Z1932 101),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z934⟩,⟨(R u21 Z1144 21),Z2276,Z3742,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,(R u78 Z2375 78),Z3895⟩,⟨(R u65 Z437 65),(R u78 Z1532 78),(R u120 Z2674 120),(R Z4029 u20 20)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1729,(R u121 (R Z2945 u105 105) 121),Z4145⟩,⟨Z1021,(R u101 Z1988 101),Z3417,Z1021⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3923⟩,⟨(R u78 Z497 78),Z1557,Z2753,Z4050⟩,⟨(R (R u79 Z774 79) u80 80),Z1811,(R u121 Z3041 121),Z4167⟩,⟨(R u85 Z1065 85),(R u120 Z2053 120),Z3505,(R u85 Z1065 85)⟩⟩,⟨⟨Z139,Z1381,Z2560,Z3984⟩,⟨Z542,(R u79 Z1591 79),Z2824,Z4073⟩,⟨(R Z906 u20 20),(R u101 Z1894 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z906 u20 20)⟩,⟨(R u85 Z1109 85),Z2201,Z3651,(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1488 85),(R (R Z2619 u59 59) u179 179),Z4007⟩,⟨Z566,(R (R Z1653 u80 80) u92 92),(R (R u120 Z2906 120) u128 128),(R Z4117 u106 106)⟩,⟨(R Z957 u20 20),(R u101 Z1937 101),(R Z3259 u128 128),(R Z957 u20 20)⟩,⟨(R u85 Z1159 85),(R u41 (R u37 Z2287 37) 41),Z3752,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1225,(R (R Z2404 u15 15) u48 48),Z3902⟩,⟨Z463,(R u78 Z1538 78),(R u120 Z2680 120),Z4034⟩,⟨(R u78 Z703 78),(R (R Z1760 u100 100) u106 106),(R u121 Z2977 121),Z4149⟩,⟨Z1038,(R u101 Z1999 101),Z3441,Z1038⟩⟩,⟨⟨(R u1 Z91 1),Z1331,(R u79 Z2427 79),(R Z3929 u106 106)⟩,⟨Z512,Z1566,(R Z2777 u56 56),Z4057⟩,⟨Z830,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z3101 u92 92) u128 128),Z830⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 (R u41 Z2074 41) 57),Z3522,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1388 u92 92),(R (R Z2567 u58 58) u178 178),Z3988⟩,⟨Z546,Z1597,(R u120 Z2838 120),Z4078⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R Z3205 u128 128),Z923⟩,⟨Z1129,(R Z2219 u105 105),Z3666,Z1129⟩⟩,⟨⟨(R Z349 u69 69),Z1504,Z2639,Z4014⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R u120 Z2910 120) u128 128),(R Z4122 u106 106)⟩,⟨Z969,Z1957,Z3263,Z969⟩,⟨(R u85 Z1170 85),(R Z2325 u105 105),Z3757,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1196,(R (R Z2353 u14 14) u48 48),Z3821⟩,⟨(R Z403 u80 80),Z1518,Z2645,(R Z4019 u20 20)⟩,⟨(R Z613 u80 80),Z1712,(R u121 Z2934 121),Z4128⟩,⟨Z981,(R u37 Z1969 37),Z3322,Z981⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1265 121),(R u112 Z2413 112),Z3913⟩,⟨Z479,(R u78 Z1543 78),(R u120 Z2691 120),Z4042⟩,⟨(R (R u78 Z721 78) u80 80),(R u36 Z1774 36),(R u121 Z3028 121),Z4157⟩,⟨(R u21 Z1052 21),(R u36 Z2024 36),Z3489,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1339,(R u112 (R Z2483 u80 80) 112),Z3935⟩,⟨Z522,Z1583,(R u120 Z2794 120),Z4063⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1876 37),(R u121 Z3138 121),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1081 21),(R u41 Z2124 41),Z3598,(R u21 Z1081 21)⟩⟩,⟨⟨Z181,Z1393,Z2592,Z3997⟩,⟨Z554,Z1609,Z2849,Z4093⟩,⟨Z929,(R u37 Z1910 37),(R Z3210 u128 128),Z929⟩,⟨(R u21 Z1141 21),Z2259,Z3694,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1217 120),(R u112 Z2369 112),Z3854⟩,⟨(R u41 (R u1 Z415 1) 41),Z1527,(R u36 Z2650 36),(R Z4026 u20 20)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1726 36),(R u121 Z2939 121),Z4141⟩,⟨Z988,(R Z1983 u167 167),Z3327,Z988⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1277 121),(R u112 (R u79 Z2417 79) 112),Z3920⟩,⟨Z488,Z1548,(R u101 (R u85 Z2742 85) 101),Z4047⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1791 u33 33),(R u121 Z3038 121),Z4161⟩,⟨(R u85 Z1061 85),(R u120 Z2047 120),Z3498,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R Z3981 u20 20)⟩,⟨(R Z538 u15 15),(R u79 Z1587 79),Z2804,Z4069⟩,⟨Z901,(R u101 Z1889 101),Z3158,Z901⟩,⟨(R u85 Z1104 85),Z2170,Z3613,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1475 85),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4003⟩,⟨Z558,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2889 120),Z4102⟩,⟨Z936,(R u101 Z1933 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z936⟩,⟨(R Z1154 u151 151),(R u37 Z2278 37),Z3743,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1221 120),Z2382,Z3899⟩,⟨(R Z455 u105 105),Z1533,Z2675,(R Z4031 u20 20)⟩,⟨(R u78 Z654 78),Z1732,(R u121 Z2973 121),Z4146⟩,⟨Z1022,(R u101 Z1995 101),Z3425,Z1022⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3924⟩,⟨Z499,Z1558,Z2770,Z4052⟩,⟨(R (R u79 Z775 79) u80 80),(R Z1813 u100 100),Z3052,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1068 85),(R u120 (R u112 Z2057 112) 120),Z3517,(R u85 Z1068 85)⟩⟩,⟨⟨Z141,Z1384,(R (R (R Z2562 u49 49) u58 58) u178 178),Z3985⟩,⟨(R u79 Z543 79),Z1592,(R Z2829 u56 56),Z4074⟩,⟨Z920,(R u101 Z1895 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z920⟩,⟨(R u85 Z1111 85),Z2214,Z3661,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1496,(R (R (R Z2620 u49 49) u59 59) u179 179),Z4008⟩,⟨Z570,(R (R Z1654 u92 92) u128 128),(R (R u120 Z2907 120) u128 128),(R Z4118 u106 106)⟩,⟨(R Z959 u20 20),(R u101 Z1938 101),(R Z3260 u128 128),(R Z959 u20 20)⟩,⟨(R u85 Z1166 85),(R u37 Z2291 37),Z3753,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1226 120),(R (R Z2406 u15 15) u48 48),Z3905⟩,⟨Z469,Z1539,Z2682,Z4035⟩,⟨(R u78 Z704 78),(R (R Z1762 u100 100) u106 106),(R u121 Z2979 121),Z4151⟩,⟨(R Z1039 u92 92),(R u101 Z2000 101),Z3443,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1335 u92 92),(R u79 Z2428 79),Z3930⟩,⟨Z515,Z1571,(R u120 Z2790 120),Z4058⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z3103 u92 92) u128 128),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1076,(R u57 (R u41 Z2076 41) 57),Z3524,Z1076⟩⟩,⟨⟨(R u36 Z159 36),(R Z1389 u92 92),Z2588,Z3990⟩,⟨Z547,(R u79 Z1598 79),(R u120 Z2839 120),(R Z4082 u106 106)⟩,⟨Z924,Z1905,(R Z3206 u128 128),Z924⟩,⟨(R u21 Z1130 21),(R Z2220 u105 105),Z3668,(R u21 Z1130 21)⟩⟩,⟨⟨Z353,Z1507,Z2641,Z4015⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R u120 Z2911 120) u128 128),(R Z4123 u106 106)⟩,⟨Z970,Z1958,Z3317,Z970⟩,⟨(R u85 Z1171 85),Z2329,Z3810,(R u85 Z1171 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
