import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s2719406 : Store4 := (node (node (node (node (node (lf 57349) (lf 69823350956091) (lf 1941613) (lf 57349)) (node (lf 936845489248256140) (lf 181425459019852) (lf 136905708339416) (lf 936845489248256140)) (node (lf 10403111055) (lf 119311307415701) (lf 3277079) (lf 10403111055)) (node (lf 4362477615) (lf 17114587351) (lf 1245208) (lf 4362477615))) (node (node (lf 13221601413) (lf 35738221944865) (lf 7449927759) (lf 13221601413)) (node (lf 46732801122309) (lf 15906480269) (lf 68726792364093) (lf 46732801122309)) (node (lf 15369412773) (lf 9076798001593970114710) (lf 3309863) (lf 15369412773)) (node (lf 102266662445202) (lf 140752388325584) (lf 1884262) (lf 102266662445202))) (node (node (lf 13355901063) (lf 55531042086981) (lf 60480388137040) (lf 13355901063)) (node (lf 1252013892092182534) (lf 16040714439) (lf 69826371108926) (lf 1252013892092182534)) (node (lf 163831125229612) (lf 4501428942933745877018) (lf 3178821) (lf 163831125229612)) (node (lf 4228341811) (lf 130307497435301) (lf 125358687682646) (lf 4228341811))) (node (node (lf 13758505101) (lf 127008023109831) (lf 2056403) (lf 13758505101)) (node (lf 17593863929864) (lf 6107619411) (lf 3162371) (lf 17593863929864)) (node (lf 1433647) (lf 1810645) (lf 3342687) (lf 1433647)) (node (lf 106115557187765) (lf 9076870067985174806694) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1204359) (lf 12953575611) (lf 8389501005) (lf 1204359)) (node (lf 1543675923) (lf 1679437) (lf 8389615707) (lf 1543675923)) (node (lf 122058542629006) (lf 990910679573102740) (lf 3211553) (lf 122058542629006)) (node (lf 11879702673) (lf 2089183) (lf 126454038577176) (lf 11879702673))) (node (node (lf 7231862348606289805445) (lf 35738154827808) (lf 7449731119) (lf 7231862348606289805445)) (node (lf 12147925139) (lf 7449747535) (lf 68726725247036) (lf 12147925139)) (node (lf 161631296610310) (lf 14564384921) (lf 3244331) (lf 161631296610310)) (node (lf 33538661720085) (lf 6913040483) (lf 116561118134336) (lf 33538661720085))) (node (node (lf 1677860873) (lf 125907840311429) (lf 1007715) (lf 1677860873)) (node (lf 10268893319) (lf 8781650092566125265038) (lf 9445881521099197104318) (lf 10268893319)) (node (lf 4094042157) (lf 68725718605909) (lf 3195211) (lf 4094042157)) (node (lf 12550824091) (lf 1062975421309026468) (lf 136354743648356) (lf 12550824091))) (node (node (lf 1216014781417381894) (lf 117661570228358) (lf 1728691) (lf 1216014781417381894)) (node (lf 118757524684936) (lf 14295916691) (lf 3252619) (lf 118757524684936)) (node (lf 4228243495) (lf 14832804045) (lf 3342691) (lf 4228243495)) (node (lf 16980091067) (lf 7047274597) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 2483101701) (lf 17114341567) (lf 13429788191944442740780) (lf 2483101701)) (node (lf 7748434236364146507923) (lf 7315497029) (lf 17114833147) (lf 7748434236364146507923)) (node (lf 1351717) (lf 51682885648406) (lf 3178789) (lf 1351717)) (node (lf 106114751766673) (lf 140202699579599) (lf 1474612) (lf 106114751766673))) (node (node (lf 2617434119) (lf 140750441922736) (lf 131407143362735) (lf 2617434119)) (node (lf 14295441557) (lf 7449862223) (lf 1153060609606779068) (lf 14295441557)) (node (lf 15503515783) (lf 16711884953) (lf 3309875) (lf 15503515783)) (node (lf 270245118056103956) (lf 59930162520133) (lf 136352327729216) (lf 270245118056103956))) (node (node (lf 84122371432581) (lf 1630279) (lf 811059) (lf 84122371432581)) (node (lf 14429642887) (lf 663569) (lf 17249067261) (lf 14429642887)) (node (lf 11879686309) (lf 1567320846287667276) (lf 3342667) (lf 11879686309)) (node (lf 35738222026805) (lf 495453140528414790) (lf 138553901154406) (lf 35738222026805))) (node (node (lf 113809185431687) (lf 5436399625) (lf 16712130775) (lf 113809185431687)) (node (lf 1532059) (lf 1744981) (lf 3350935) (lf 1532059)) (node (lf 12819243183) (lf 69825364451415) (lf 3187075) (lf 12819243183)) (node (lf 139101174472877) (lf 8121032805) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 4630683653) (lf 1581121) (lf 130307430383788) (lf 4630683653)) (node (lf 46732801122323) (lf 15906480325) (lf 17114816699) (lf 46732801122323)) (node (lf 1315106069726666756) (lf 8191327264458147414166) (lf 3326245) (lf 1315106069726666756)) (node (lf 3557187603) (lf 17248788697) (lf 1572928) (lf 3557187603))) (node (node (lf 10134560903) (lf 6778626117) (lf 7449976913) (lf 10134560903)) (node (lf 7822230218758660702340) (lf 14027448519) (lf 69827243663455) (lf 7822230218758660702340)) (node (lf 127554490237064) (lf 6241869907) (lf 3244351) (lf 127554490237064)) (node (lf 99517749035156) (lf 486445941139456036) (lf 125358553464916) (lf 99517749035156))) (node (node (lf 1155085) (lf 5839052807) (lf 2023651) (lf 1155085)) (node (lf 18143619751945) (lf 1728595) (lf 17249050873) (lf 18143619751945)) (node (lf 15906218149) (lf 14832853205) (lf 3293533) (lf 15906218149)) (node (lf 68723839311925) (lf 9076870068535266394278) (lf 139654889193596) (lf 68723839311925))) (node (node (lf 2951695233922430500872) (lf 57179973926920) (lf 2039929) (lf 2951695233922430500872)) (node (lf 103364428988556) (lf 50583239802900) (lf 3178773) (lf 103364428988556)) (node (lf 16040583343) (lf 14967070935) (lf 117657408552976) (lf 16040583343)) (node (lf 16980091061) (lf 136904835916005) (lf 16980091061) (lf 16980091061))))) (node (node (node (node (lf 155653) (lf 69823350956079) (lf 8389501029) (lf 155653)) (node (lf 936845489248256136) (lf 1695949) (lf 140754200363224) (lf 936845489248256136)) (node (lf 12819062927) (lf 990910679573217476) (lf 3326231) (lf 12819062927)) (node (lf 4362477613) (lf 1827031) (lf 105563317338136) (lf 4362477613))) (node (node (lf 11074183301) (lf 35738289143856) (lf 7449927727) (lf 11074183301)) (node (lf 10182836929063844724740) (lf 1695823) (lf 68727664902236) (lf 10182836929063844724740)) (node (lf 15369281669) (lf 14564384981) (lf 3326247) (lf 15369281669)) (node (lf 1482805) (lf 140752388292816) (lf 2031736) (lf 1482805))) (node (node (lf 1122313) (lf 11953940565911115702276) (lf 60480388137008) (lf 1122313)) (node (lf 1252047976952643590) (lf 13893165199) (lf 9445881521099734106334) (lf 1252047976952643590)) (node (lf 1532079) (lf 14967087323) (lf 3293509) (lf 1532079)) (node (lf 12819341499) (lf 1062977070778040516) (lf 126458199326806) (lf 12819341499))) (node (node (lf 11610988677) (lf 118211393151111) (lf 2056371) (lf 11610988677)) (node (lf 84122707067016) (lf 5839151123) (lf 3187075) (lf 84122707067016)) (node (lf 3288719399) (lf 16980353229) (lf 3162467) (lf 3288719399)) (node (lf 12953559227) (lf 1908841) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 9798992004) (lf 140200686117051) (lf 8389500973) (lf 9798992004)) (node (lf 3422724115) (lf 5436448837) (lf 8389615675) (lf 3422724115)) (node (lf 122058542596238) (lf 1761367) (lf 3244321) (lf 122058542596238)) (node (lf 106114751783057) (lf 140202699612375) (lf 136349643374616) (lf 106114751783057))) (node (node (lf 1105927) (lf 106115624304816) (lf 69826438291503) (lf 1105927)) (node (lf 14295408787) (lf 6375989319) (lf 141304224768237) (lf 14295408787)) (node (lf 161635054764071) (lf 16711885013) (lf 3260715) (lf 161635054764071)) (node (lf 32988906012708) (lf 194620404039779) (lf 117660629778496) (lf 32988906012708))) (node (node (lf 9739988966106397196292) (lf 125908377182341) (lf 1007699) (lf 9739988966106397196292)) (node (lf 14429659287) (lf 1712209) (lf 9445881518900173848766) (lf 14429659287)) (node (lf 7315267629) (lf 68725718556749) (lf 3244363) (lf 7315267629)) (node (lf 16845856923) (lf 1062977070777794724) (lf 138553766936676) (lf 16845856923))) (node (node (lf 1216014783430656015) (lf 126457663250566) (lf 1126035161941164210) (lf 1216014783430656015)) (node (lf 118757524668552) (lf 14698602707) (lf 3260675) (lf 118757524668552)) (node (lf 7449468967) (lf 16980353237) (lf 3260781) (lf 7449468967)) (node (lf 12953559221) (lf 8121032807) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 4630585349) (lf 17114325179) (lf 139104127590605) (lf 4630585349)) (node (lf 1220629) (lf 7315628109) (lf 16980599003) (lf 1220629)) (node (lf 55528894341157) (lf 47834259308566) (lf 3195173) (lf 55528894341157)) (node (lf 12953460881) (lf 17114587351) (lf 105565196386356) (lf 12953460881))) (node (node (lf 4764917767) (lf 140750441906352) (lf 140203773255855) (lf 4764917767)) (node (lf 12147925125) (lf 6375989263) (lf 1139548160517701820) (lf 12147925125)) (node (lf 96768164659336) (lf 1117012018962530456) (lf 3277117) (lf 96768164659336)) (node (lf 32988905898004) (lf 55531981545509) (lf 138551351017536) (lf 32988905898004))) (node (node (lf 9731907717) (lf 5839118407) (lf 679987) (lf 9731907717)) (node (lf 1253401) (lf 14027448465) (lf 141304359002305) (lf 1253401)) (node (lf 12685025453) (lf 14832853205) (lf 3178845) (lf 12685025453)) (node (lf 68723839311931) (lf 495453140528414758) (lf 139653412798566) (lf 68723839311931))) (node (node (lf 11745239183) (lf 5436383241) (lf 17114783975) (lf 11745239183)) (node (lf 1794203) (lf 51132995624981) (lf 3211529) (lf 1794203)) (node (lf 16040468655) (lf 69825364418639) (lf 3219847) (lf 16040468655)) (node (lf 16980123837) (lf 860261) (lf 16980123837) (lf 16980123837)))) (node (node (node (lf 4630814725) (lf 35738356260913) (lf 138554371571884) (lf 4630814725)) (node (lf 29138736029701) (lf 13758931085) (lf 16846119099) (lf 29138736029701)) (node (lf 12148121765) (lf 9076798002144061571222) (lf 3162407) (lf 12148121765)) (node (lf 1378133375302656018) (lf 17248755921) (lf 1736788) (lf 1378133375302656018))) (node (node (lf 13355786375) (lf 6778691653) (lf 7449976881) (lf 13355786375)) (node (lf 1237015) (lf 14966989007) (lf 69827176546398) (lf 1237015)) (node (lf 127555161342088) (lf 8255152219) (lf 3277119) (lf 127555161342088)) (node (lf 846776247694688404) (lf 468429893160960036) (lf 126458065109076) (lf 846776247694688404))) (node (node (lf 9731940485) (lf 6912794631) (lf 2023635) (lf 9731940485)) (node (lf 17593863946260) (lf 5839167571) (lf 17249050817) (lf 17593863946260)) (node (lf 12684992653) (lf 16980353243) (lf 3342685) (lf 12684992653)) (node (lf 68723839311917) (lf 8781695141208057757862) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 2951695242168969035784) (lf 57179973910536) (lf 1153058410315186392) (lf 2951695242168969035784)) (node (lf 120956615032972) (lf 46734747664404) (lf 3326229) (lf 120956615032972)) (node (lf 16040452239) (lf 17114587355) (lf 125353990062096) (lf 16040452239)) (node (lf 16980091053) (lf 15638257893) (lf 16980091053) (lf 16980091053))))) (node (node (node (node (lf 141838207991812) (lf 1432179870104240174) (lf 7315693645) (lf 141838207991812)) (node (lf 936845489248239752) (lf 1794255) (lf 2056315) (lf 936845489248239752)) (node (lf 122056126677134) (lf 990910679573217428) (lf 3293467) (lf 122056126677134)) (node (lf 4362477585) (lf 17114587343) (lf 117657945423896) (lf 4362477585))) (node (node (lf 13221666949) (lf 35738289143840) (lf 8523735119) (lf 13221666949)) (node (lf 10268876947) (lf 5436465223) (lf 68727664902204) (lf 10268876947)) (node (lf 1368103) (lf 136903762043093) (lf 3162411) (lf 1368103)) (node (lf 33538661834789) (lf 140752254075088) (lf 2064508) (lf 33538661834789))) (node (node (lf 1677795335) (lf 125908377247941) (lf 60480119504944) (lf 1677795335)) (node (lf 10268893331) (lf 16040845519) (lf 9445881521099734106302) (lf 10268893331)) (node (lf 12483674284) (lf 9224371956933029675162) (lf 3342661) (lf 12483674284)) (node (lf 12685107355) (lf 1062977070778040484) (lf 136353804124246) (lf 12685107355))) (node (node (lf 13758734477) (lf 127007486173319) (lf 1859795) (lf 13758734477)) (node (lf 972861642219094152) (lf 14430150867) (lf 3195139) (lf 972861642219094152)) (node (lf 4228259887) (lf 1810637) (lf 3228003) (lf 4228259887)) (node (lf 139101174472891) (lf 7047274597) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1089541) (lf 12953575599) (lf 7315497005) (lf 1089541)) (node (lf 10134659219) (lf 6241787981) (lf 8523833435) (lf 10134659219)) (node (lf 35736342700049) (lf 52232641372183) (lf 3293473) (lf 35736342700049)) (node (lf 12953460909) (lf 14967070935) (lf 138548666662936) (lf 12953460909))) (node (node (lf 1543577607) (lf 140750441922748) (lf 140203773452495) (lf 1543577607)) (node (lf 10268876933) (lf 7449731143) (lf 1153060609606910172) (lf 10268876933)) (node (lf 161635054706694) (lf 14564368537) (lf 3309867) (lf 161635054706694)) (node (lf 32988906012692) (lf 15504023779) (lf 125357211287616) (lf 32988906012692))) (node (node (lf 9731907719) (lf 116561924366468) (lf 1007667) (lf 9731907719)) (node (lf 118207768879239) (lf 663631) (lf 9408965512754617893054) (lf 118207768879239)) (node (lf 7315234853) (lf 1567303803656110156) (lf 3260747) (lf 7315234853)) (node (lf 9224227824150620029082) (lf 1892455) (lf 139653278580836) (lf 9224227824150620029082))) (node (node (lf 9731956871) (lf 5436399685) (lf 17114800375) (lf 9731956871)) (node (lf 155035032051730) (lf 14430134419) (lf 3293443) (lf 155035032051730)) (node (lf 7449600047) (lf 16980353229) (lf 3285391) (lf 7449600047)) (node (lf 139101174472885) (lf 860263) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 4630618117) (lf 17114325167) (lf 139104127590573) (lf 4630618117)) (node (lf 29138736029715) (lf 14027432133) (lf 16980598971) (lf 29138736029715)) (node (lf 55528894275589) (lf 51682885550102) (lf 3227941) (lf 55528894275589)) (node (lf 1466419) (lf 17114587343) (lf 138550545711156) (lf 1466419))) (node (node (lf 4765048839) (lf 1613893) (lf 131407076245678) (lf 4765048839)) (node (lf 14295408773) (lf 7449731087) (lf 1153060608667254972) (lf 14295408773)) (node (lf 127555161342116) (lf 1794139) (lf 3326269) (lf 127555161342116)) (node (lf 103366241173668) (lf 59930162274341) (lf 139650862661696) (lf 103366241173668))) (node (node (lf 10268778629) (lf 6912860231) (lf 67076786634802) (lf 10268778629)) (node (lf 18143619768341) (lf 14027432081) (lf 17249067257) (lf 18143619768341)) (node (lf 15906250925) (lf 16980353243) (lf 3244381) (lf 15906250925)) (node (lf 68723570860085) (lf 495453140528185382) (lf 138555109113976) (lf 68723570860085))) (node (node (lf 13892722831) (lf 57179973926980) (lf 17114783959) (lf 13892722831)) (node (lf 14698111123) (lf 51132995510293) (lf 3244303) (lf 14698111123)) (node (lf 16040452263) (lf 1576312102422495310) (lf 1179664) (lf 16040452263)) (node (lf 12685058221) (lf 8121032805) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 10000343173) (lf 35738356260897) (lf 1957999) (lf 10000343173)) (node (lf 46730922074117) (lf 15906611405) (lf 2072701) (lf 46730922074117)) (node (lf 15369347237) (lf 9076770979996205891734) (lf 3211559) (lf 15369347237)) (node (lf 12550840499) (lf 122060556402896) (lf 1753174) (lf 12550840499))) (node (node (lf 10134610055) (lf 5704818693) (lf 7315726385) (lf 10134610055)) (node (lf 47830433718291) (lf 16040730831) (lf 69827176546366) (lf 47830433718291)) (node (lf 127555161325704) (lf 6376087635) (lf 3326271) (lf 127555161325704)) (node (lf 103366241058964) (lf 486445941139210276) (lf 136353669906516) (lf 103366241058964))) (node (node (lf 95117487743109) (lf 56630687948871) (lf 2023603) (lf 95117487743109)) (node (lf 13745371906056) (lf 6107603027) (lf 17249018049) (lf 13745371906056)) (node (lf 15906349229) (lf 14832804045) (lf 3211615) (lf 15906349229)) (node (lf 68723570810925) (lf 9076843046387410583718) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 792713258540826760) (lf 647245) (lf 140754200477928) (lf 792713258540826760)) (node (lf 120958896783508) (lf 50583239688212) (lf 3162391) (lf 120958896783508)) (node (lf 8781505959783715618958) (lf 1827035) (lf 136349106503696) (lf 8781505959783715618958)) (node (lf 9298023808194401697964) (lf 16712016103) (lf 9298023808194401697964) (lf 9298023808194401697964))))) (node (node (node (node (lf 1106053) (lf 1432213954964701230) (lf 7315693613) (lf 1106053)) (node (lf 1204243) (lf 14631420108) (lf 8523849851) (lf 1204243)) (node (lf 122058542629014) (lf 990909030104334484) (lf 3178785) (lf 122058542629014)) (node (lf 12953460911) (lf 1827023) (lf 125354526933016) (lf 12953460911))) (node (node (lf 13221798021) (lf 35738289045536) (lf 8523735087) (lf 13221798021)) (node (lf 99516071190675) (lf 6376005711) (lf 68727664771132) (lf 99516071190675)) (node (lf 56628003266567) (lf 16711885015) (lf 3195179) (lf 56628003266567)) (node (lf 33538661834773) (lf 1859683) (lf 2080894) (lf 33538661834773))) (node (node (lf 1677795333) (lf 117111747289221) (lf 59380607877168) (lf 1677795333)) (node (lf 118207768879251) (lf 16040714383) (lf 9445881521099733975230) (lf 118207768879251)) (node (lf 3288703013) (lf 1810525) (lf 3162443) (lf 3288703013)) (node (lf 12819325083) (lf 1044961022799544484) (lf 139652339056726) (lf 12819325083))) (node (node (lf 918828891648401540) (lf 127008023044231) (lf 1859763) (lf 918828891648401540)) (node (lf 118757524684948) (lf 14698586323) (lf 3227907) (lf 118757524684948)) (node (lf 7449485359) (lf 2072797) (lf 3309923) (lf 7449485359)) (node (lf 12685107381) (lf 66527500755045) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1409359877) (lf 140200686117039) (lf 68726792429645) (lf 1409359877)) (node (lf 12013756563) (lf 6241755205) (lf 8523833403) (lf 12013756563)) (node (lf 158333969637392) (lf 51682885648454) (lf 3326241) (lf 158333969637392)) (node (lf 11879686289) (lf 17114587355) (lf 139648178307096) (lf 11879686289))) (node (node (lf 4764803079) (lf 1153027620231151792) (lf 140203773452463) (lf 4764803079)) (node (lf 12147957909) (lf 5302181903) (lf 1153060609606910140) (lf 12147957909)) (node (lf 15503581351) (lf 136903762026649) (lf 3326251) (lf 15503581351)) (node (lf 29140413874196) (lf 1876069) (lf 126456722931776) (lf 29140413874196))) (node (node (lf 10268778631) (lf 125358017388676) (lf 811091) (lf 10268778631)) (node (lf 14429642899) (lf 663629) (lf 141304359002361) (lf 14429642899)) (node (lf 7315365933) (lf 1567320846287716428) (lf 3293515) (lf 7315365933)) (node (lf 1548349) (lf 61029808365639) (lf 136354877866086) (lf 1548349))) (node (node (lf 96216999387271) (lf 4765294601) (lf 16712130791) (lf 96216999387271)) (node (lf 1269907) (lf 14698569875) (lf 3326211) (lf 1269907)) (node (lf 4058562945784431820814) (lf 1826911) (lf 3252619) (lf 4058562945784431820814)) (node (lf 12953559213) (lf 8121032807) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 2483200005) (lf 1144019871287689390) (lf 130307497500845) (lf 2483200005)) (node (lf 46730922074131) (lf 15906513101) (lf 17114816731) (lf 46730922074131)) (node (lf 1315079681447600132) (lf 9076798002144061571270) (lf 3309861) (lf 1315079681447600132)) (node (lf 3959857203) (lf 14832836817) (lf 139650057355316) (lf 3959857203))) (node (node (lf 2582715319200744800263) (lf 5704884293) (lf 139654017433774) (lf 2582715319200744800263)) (node (lf 14295670933) (lf 4058707078566841466894) (lf 2089087) (lf 14295670933)) (node (lf 1044931881714614408) (lf 6376104027) (lf 3211583) (lf 1044931881714614408)) (node (lf 103366241173652) (lf 486445941139456068) (lf 117661971955796) (lf 103366241173652))) (node (node (lf 10268844169) (lf 6912925767) (lf 2056439) (lf 10268844169)) (node (lf 13745439023113) (lf 114912791199888) (lf 17249067201) (lf 13745439023113)) (node (lf 12684992677) (lf 1810651) (lf 3277149) (lf 12684992677)) (node (lf 35738221977645) (lf 9076870068535266394310) (lf 139654620758136) (lf 35738221977645))) (node (node (lf 11745222791) (lf 57179302821896) (lf 16577781975) (lf 11745222791)) (node (lf 12684796045) (lf 50583239802948) (lf 3326223) (lf 12684796045)) (node (lf 12819226767) (lf 1576329145188302926) (lf 116557896908816) (lf 12819226767)) (node (lf 139100905971885) (lf 991337) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 13221568645) (lf 35738356162593) (lf 8523735143) (lf 13221568645)) (node (lf 46732801155093) (lf 14832738445) (lf 68727732019293) (lf 46732801155093)) (node (lf 12148056197) (lf 9076798002144061472918) (lf 3227943) (lf 12148056197)) (node (lf 12148170899) (lf 140752388325592) (lf 1867876) (lf 12148170899))) (node (node (lf 13355835527) (lf 6778560517) (lf 7315529777) (lf 13355835527)) (node (lf 47830433718279) (lf 14966972615) (lf 69827176415294) (lf 47830433718279)) (node (lf 385069) (lf 8255168603) (lf 3350935) (lf 385069)) (node (lf 4228358203) (lf 130307766132933) (lf 139652204838996) (lf 4228358203))) (node (node (lf 11611021453) (lf 56630687883271) (lf 2056419) (lf 11611021453)) (node (lf 17593863946248) (lf 5704933395) (lf 1157564759124410560) (lf 17593863946248)) (node (lf 15906218125) (lf 16980353237) (lf 3318163) (lf 15906218125)) (node (lf 11658900736126696767532) (lf 9076870068535266164902) (lf 11658900736126696767532) (lf 11658900736126696767532))) (node (node (lf 936828446616682632) (lf 745551) (lf 140754200477912) (lf 936828446616682632)) (node (lf 120958896734348) (lf 119311307530437) (lf 3227927) (lf 120958896734348)) (node (lf 1450033) (lf 14967038159) (lf 139647641436176) (lf 1450033)) (node (lf 1564735) (lf 16712016101) (lf 1564735) (lf 1564735))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16822edc257061d 0x47c0de45dd87d6 0x121c25f45df8166 0x178e16d83108bc3) (w 0x1796251844b05ed 0x100c11d83f30779 0x82c10781448bcf 0x83e22584be8417)) (q (w 0xc5a2f4c09f0359 0x4622f5c4750722 0x138427185ed8a22 0x107c25e45ef800a) (w 0x116c23084c28be3 0x17d622983108be7 0xbe22fbc4910959 0x11d418d45f985b6))) (q (q (w 0x314064800a8bf7 0xc6422d831e8bfb 0x136426e85b28633 0x8241068144863f) (w 0x124426984b08413 0x17fe2b98548841b 0x12c22b5c56d0ad5 0x8442d346018922)) (q (w 0x181622783ba8c07 0x181e2d883ff0b59 0x12ea304c4870975 0x1836187860b8896) (w 0x12f2307c2db05f5 0x12442574611890e 0x185626886008c27 0x12ca30bc18d0289)))) (q (q (q (w 0x157c2a746198542 0x186e0a082810a5a 0x183230ec47108fd 0x14ba157c2af056a) (w 0xc1215ac14109e2 0x844085452f85ca 0x187e22883ba8c1b 0x512310c1f90961)) (q (w 0x15bc27f4623892a 0x189620f84c089ff 0x140a313c36b0609 0x5440a2450389e2) (w 0x18ae1f885868c53 0xbea316c4930689 0x14b40a0462f88a6 0x18c6236847e8a5b))) (q (q (w 0xd12310c3670c41 0x183207ac2ef01ea 0x7cc11942ef8712 0x18ce20184a88c1b) (w 0x76431ac487094d 0x18e605680ea8c6f 0x11aa31dc2990835 0x1244261449b8936)) (q (w 0x18fe2b784e68c7b 0x106a320c0050a52 0x190e1e183c702b2 0x106c0aa81590279) (w 0x1431f854a82b3 0x1004252463f8502 0x191e0ec84a48c8b 0xd12324c23b05ed))))) (q (q (q (q (w 0xd12325c0f306b6 0x7ec0a2464d81e6 0x71c10b464f83d2 0x13ba10bc10b020a) (w 0x55431d44ef89e2 0x4841e2813d078e 0x13c622783b6827b 0x121c251465185ee)) (q (w 0x195622782fa8ca7 0x11f232bc49308d5 0x764253465988de 0x197611d85ac8cb7) (w 0x51232fc4030b3d 0x76411446618932 0x199620584a48cc7 0x8cc11881ef0411))) (q (q (w 0x19a60f1822c8ccf 0x128a335c0bb01bd 0x19be243866d8806 0x139e27484e70009) (w 0x13a60d7845305f1 0x126a338c0f1020d 0x8ec2cf449b85d6 0x19d614884a28ce7)) (q (w 0x50233bc12f0289 0x11340d646418c82 0x196c0ec809f0cf3 0x14a629481408cb7) (w 0xa0233dc449076d 0x79c0a2454b8a96 0x112c25341e783ea 0x193233ec2f703eb)))) (q (q (q (w 0xf121c7c497071e 0x6141134417882e 0x19fe04f81ae8c9b 0x732047c08f0341) (w 0x10541e241a181e2 0x1a0611a82fa839b 0x12341c44d097d 0x1312270c4e309c2)) (q (w 0x92c1e344e38922 0x1a1607780fc8497 0x202343c1850451 0x1134253468980be) (w 0x3cc07e468b835a 0x1a3e172831a8d1b 0x72e0e581c908d5 0x11ae20581dd0949))) (q (q (w 0x17fe14085ff0ab9 0x5120e2c1c503f9 0xc4a0fec1e303de 0x8d4184469185b6) (w 0xc4c22783d08d27 0x1876193861c8d2b 0x12bc23181510369 0xb4413c415182aa)) (q (w 0x1a6603980828d2f 0x11fa34dc41f0975 0x17c07f469d8656 0x187626e861c8d3f) (w 0xc5a350c37f062d 0x131a351c2eb06f2 0x8d41e446a58712 0x1aa61d483d28d4f)))))) (q (q (q (q (q (w 0x10da355c1110379 0x100425746ad8582 0x1ac61c183a28d5f 0x1ace1bc8357073d) (w 0xf8235ac4030949 0x100c1de46b784a2 0x3a400e80e68d73 0x1aee1a38308803b)) (q (w 0x1af623783f90901 0x44423186af0779 0xc52357c1bd036e 0xc8c34746bf84ae) (w 0x1b0604986aa8d1f 0xc4a361c0f101f9 0x5c431446c584ae 0x8cc0db81bd033a))) (q (q (w 0x1b1e23381b48c53 0x6e2364c2d104f5 0x13bc002446788ce 0x1b2e1c0831889df) (w 0x1112366c25707a9 0x17ea367c2d1083e 0x107c22145fb8702 0x1aae0e786aa8da3)) (q (w 0x8c2369c2d1088d 0x95c34846d58412 0x1b660b986608daf 0x1b6e0f881e50289) (w 0x18a60f686290459 0x132626484570995 0x23a265c23b0b95 0x7dc0a8408f8392)))) (q (q (q (w 0x7261b982ae82a3 0x120fbc3ed0d9d 0x139400242af89da 0x16275800489cb) (w 0x502275c5250281 0x14ac0a044ed8a4e 0x66e298819a8283 0xa02292c5470501)) (q (w 0x153414045278a92 0x14c62a782808a57 0xeaa140c5510501 0x15a41d545478aca) (w 0x15362b383aa8a93 0x13f21d5c5630755 0x15c428d44fd8ae2 0x13ae2b884ea8a37))) (q (q (w 0xeaa292c5710a49 0x15cc28943ab8ae2 0x13962b984e48a27 0x149a276c57309d9) (w 0x15bc28a45278ae6 0x147e2b7851e8a2b 0x122a3c56f0a8d 0x15b40a040058ada)) (q (w 0x14ae2b6852a8283 0x1432282c55f0a09 0x157c2a1450d8abe 0x153e2af85588a87) (w 0x14c2157c55f055d 0x14fc29e45318abe 0x13de29f84f68a7b 0x148a28cc53f0a31))))) (q (q (q (q (w 0x14fc27d45238a7e 0x14d629f853489f7 0x4f2287c53f0a1d 0x11440d7413d87fe) (w 0x12a420083c88a7f 0x6640cb86408aa3 0xdec1c282868ab3 0x10640ae84b08abf)) (q (w 0x61420186d28ac7 0x159e12c84e68acb 0x15a6188831505c6 0x12b22b6c3f10b3d) (w 0xba400545638ac6 0x13240a986d88adf 0x844118822d098e 0x12f20a9c4750726))) (q (q (w 0x117c24283e1083a 0x15ce16580848ae3 0x1b3e1dc84490945 0x1b4e16f82dd0c7d) (w 0x188a317c62f0359 0x55625a84b102aa 0x512311c491098d 0xa0236cc1910316)) (q (w 0x6740d046dd880a 0xe34175864a8343 0x33c048438d8926 0x2a4077819f05da) (w 0x30c00285008123 0x1b7e1d884548c97 0x188a370c09305f5 0xa7420c46e388ea)))) (q (q (q (w 0x50429946e5895e 0x1b9e14e84b08a67 0x1ba61d4841f07a1 0x1102375c4d30c45) (w 0x100c1db46ed8562 0x1bc624386b48ddf 0xc1c14d8021049d 0x129a379c0b701fe)) (q (w 0x34400546f58916 0x59c25e40cf819e 0x90432846f782ca 0x74c37a4241881e) (w 0x1be633d84a28ca3 0xeda207c40f0516 0xa4c1de46fb8752 0x123c25f46fd851e))) (q (q (w 0x80411246ff8402 0x19ee33d84a48e03 0xef2013c0270015 0x123c25e47038942) (w 0x1c1e0ed86408e0b 0x81a380c1d30e01 0xb7417b42078a76 0xb9419283048a77)) (q (w 0x1c2e26786128e13 0x10d2386c1eb0379 0x1b8c31e870f82f2 0x1b9e373870a8dc7) (w 0x2a385c4870be1 0x18407f471185da 0x1c5603980808e27 0x10da38bc06d00f9))))))) (q (q (q (q (q (q (w 0xa641274719857a 0x1c7624484a68e37 0xa1a38fc38b062d 0x3021a9c35d06a6) (w 0x18221aec0050a02 0x136423f4721883e 0x18c626a863088ff 0xc22314c4db0c51)) (q (w 0x100c33d472386be 0x1c9e11d82768e4b 0x18ca394c1d90e49 0x134c271463383b2) (w 0xc6c15f826a8e57 0xafe23882ed063a 0xc76210825507a1 0x1cb6073803901d5))) (q (q (w 0x1cbe1fc83ad0785 0x1cc60f9836b0419 0x1cce23783f908f9 0x1cd605e80bf09dd) (w 0x1cde2a582810ad2 0x109412981c9056d 0xade28a854a8393 0x8b4264817303f9)) (q (w 0x110239cc6670422 0xc8c297473b8806 0x1b2602486c88a5f 0x1a5a39ec23b05f5) (w 0x13c417d46978092 0xea41f283b88e7f 0xcdc19e82f88e83 0x1d0e2438454867b)))) (q (q (q (w 0x1d1618180250609 0x9a31cc0550c71 0xc1c0de81b7033e 0x1d1e09081bc804f) (w 0x13223a4c1f30969 0x7c4257474b8712 0x1882257c4150922 0x7c07546218922)) (q (w 0x124410a86a48e9b 0x3823a7c4d908da 0xcc407347518092 0x11c4192831a8ea7) (w 0x1354236847c8eab 0xc5c020831a8eaf 0x98e13183188083 0x11c417283250081))) (q (q (w 0x1d6e06883208eb3 0x130e261870f098d 0x2c4313470f88da 0x1d7e09883d88ebb) (w 0x1d1a3b0c0c901c5 0xe241d0476383d6 0x98e06682628ecb 0xf1a3b3c15f0835)) (q (w 0xde43164769875a 0xaec15e84c88c5b 0x1db61b2839c8ed7 0x1112332c1db0cc9) (w 0x1dc60c2876f85a2 0x1023b9c15d0835 0xd5c1a2477585d6 0x1dde1fe8480868b))))) (q (q (q (q (w 0xc6a3bcc26b062d 0x1004223477b85d6 0xb2c1d0477d8966 0x1e061af83028eff) (w 0x17de1af84d10bed 0x29e09080a70371 0x1ab61ec86ad07b9 0x6823c1c301078d)) (q (w 0x99c38841a18426 0xc6e23b83190636 0x6d2388c173086d 0x185a3c2c121033a) (w 0x11cc1eb4787830e 0xf6c23b82688f13 0xcdc140478b87b2 0xcac23d478d8526))) (q (q (w 0x128c147827488f7 0xc723c7c409059e 0x135c0a9431d87da 0x26405084ee82a7) (w 0xd54175862c8f23 0x116c26886a48c5b 0x70c0a246a588c2 0x12c4256815d0387)) (q (w 0x15662ac81ac8f27 0x1c7e23a82eb0e3d 0xd723cac1dd094d 0x6b40d981990036) (w 0xb1c21a479785ea 0xd1c31a417b82f6 0x182e3058310886b 0x7c3ccc2990499)))) (q (q (q (w 0x1e7619386308f37 0x1e7e065801d0635 0x1e2e1ed82b90f15 0xc120f0c1e10f09) (w 0x57c20c478586c2 0x27c17c47a18542 0x1e9623083068f47 0x1a623d3c389073d)) (q (w 0xaec1d246998312 0x1ea624684548577 0x189a3d5c05501d5 0x1d9a3d6c2e50646) (w 0xb943aa42a18542 0x12be26984ae8eab 0x15921f2c3e50dd1 0x2415f456587e6))) (q (q (w 0x1b9e24886e6857f 0x1bba371c4750dc5 0x115c2b846e987e2 0x7261b981c88ae3) (w 0xf6e1ed845907bd 0x1b9a053c19f014d 0xa34207419f899e 0x72616681c887bf)) (q (w 0x12d4207c7a101fd 0x1d9e2a484548dcf 0x19223d0c115035d 0x134431e47af85b6) (w 0xb8c05e83128f63 0xccc1cf47b384ae 0x1ede12b83d08f6b 0xbe20b9c1730e31)))))) (q (q (q (q (q (w 0x97431f4719889e 0x9762f1830f017a 0x1576293855d06ed 0x113c11c8405076d) (w 0xd2c33a82f68f73 0x129c00c87068ceb 0x28a383c2f905ee 0xc1a27cc4e109f2)) (q (w 0xaec1cf47bb849e 0x1ef6267863c8577 0xc823dfc3670965 0x11123e0c4750702) (w 0x1e020b5c16302d6 0x76c25347c38646 0x5dc0ad81c28f8b 0x41c08280fb01fa))) (q (q (w 0xe401d8318820b 0x12341b884ba8073 0xdc41b9861a82b7 0x70e0cb85e882ef) (w 0xb5418cc2d3050d 0x1f1e02b85748bd3 0x1f26294851f0251 0x13023dec46d0f79)) (q (w 0xc9c23f47cb86e6 0x57c0ae80fe8f9b 0x33401c80e482bf 0x14942a9834c8073) (w 0x6b400b85ee81cb 0xa9c22045ef8356 0xf523e7c4250976 0x151c12c81270856)))) (q (q (q (w 0x186c140854b0f22 0xdcc129830e824f 0x1f4604484f88a8f 0x9a23e9c2370c7d) (w 0x99c3ad47d58076 0x1f5e205861a8eb7 0x1caa3ecc4510f6d 0xc9c134472b88e6)) (q (w 0x1f0e17287c284d3 0x88a3edc31d0a49 0xd2425147dd83b2 0x11740da47df8912) (w 0x1f86211861a836b 0x183a3f1c4870949 0x1f9e04f87e58476 0x1bba3f4c25707c9))) (q (q (w 0x8ec1db46ef8752 0x18ba3f5c3a90806 0x2c407347ed813e 0xfe01f826a8fdf) (w 0x18fa3f8c1cf0359 0x65c0d547f3812a 0x27c11d862e8feb 0xe0c191839c8fef)) (q (w 0xd2429d47f986c2 0x1fee0cc864a8a77 0x11123fec2010e09 0xcdc25147ff884a) (w 0x52430d48018912 0xea411d86e89007 0x11140a584408753 0x14ac2ab834e8297))))) (q (q (q (q (w 0x111a374c3730a57 0x10240724805851a 0xdc4403c635094a 0x462404c48706e6) (w 0x1ad4252801b0816 0xa34220480b8366 0x9d2406c4090946 0x8d4407c2a70556)) (q (w 0x80c100852c9023 0x19d616d86749027 0x1d2240ac2ad0501 0x1e9a3a4c4db06ce) (w 0xf4a40bc4d106ce 0x5b41e948198892 0x8ec302481b82d2 0xac415384448c0b))) (q (q (w 0x207e086864c903b 0xc4a410c0330fa1 0x188a411c5e30556 0x354411482589a2) (w 0xd240e0854b044a 0x122c32881d308aa 0xb6c15784e70a5a 0x1152411c097013a)) (q (w 0xab430448278676 0xcf42ad834e9053 0xa3c189830f0e6a 0x20ae16d82f905f6) (w 0x1c7213fc27f069d 0xaac292482d8692 0xcf41a7882b0aa6 0xb6c17c82fb051e)))) (q (q (q (w 0x136c1b387b49057 0x20c624584a4905f 0xbec189826f01b9 0x111a41ac2db1067) (w 0x9642774837830a 0x14cc0ef48398502 0x6fc0b682048a67 0x20ee31a86090bc2)) (q (w 0xa020cdc2af0335 0xdc41b984870cea 0x75c08981b2907b 0x130419d8814907f) (w 0xcee1578813097e 0x1ed240ac21d0d05 0x14f4102484189ae 0x188229ec16d0502))) (q (q (w 0x14642a4462189a2 0x8f4129863e9087 0x7b426d82328c7f 0xcee277833a908b) (w 0x211e15282ad0881 0x130424682ad0a55 0x6fc25f44c1897e 0x94c292448f891e)) (q (w 0x12fe147834f0aa6 0x94c12b85310a99 0x1152425c4551093 0x7cc2cc484d8a9a) (w 0x10461498410909f 0x21461a583490a95 0x9fa3fac1d50fe9 0x64410427d84fa)))))))) (q (q (q (q (q (q (q (w 0xb6c2f182f7061e 0x2086016827884ff 0x18fe11b82590c7d 0xcdc29582931009) (w 0x136c2da4805903a 0xcdc1a7485389a2 0x30418946fd8dfa 0x1414085010556)) (q (w 0x26405082db0f22 0x12e420f884c800b 0x10043bf84468973 0x1ec2280c491095a) (w 0xd723bfc473085e 0x1d0c2ae484d8112 0xc4c04582ab1092 0x2a045c84d09f2))) (q (q (w 0x1d0e07384f9818a 0x1ce2424c17f0455 0x19d430d473989ae 0x12a2328c6510f8a) (w 0x1b7a355c6cf0d56 0x7ac116449f893e 0x163a367c4d70422 0x1aaa36fc5970f46)) (q (w 0xa9c37646ab8806 0x1bb620188010aba 0x1b3c04987630b99 0x1b7a3b1c5f90f5e) (w 0x1d8c1b782db0e72 0x8cc0c6820a8dbf 0xdbc39c4763845a 0x119c0e785508e73)))) (q (q (q (w 0x8aa2a8c1210e8e 0xe6411648558c06 0xd9403386390412 0x1e1c07880fd01f2) (w 0xd9642a8193031a 0x139c15388210625 0x102c294855d0c7e 0x12a40b0833f0916)) (q (w 0xd940e781fd094e 0x8dc2a885970132 0x173417b82350032 0xb6c04987390bb2) (w 0x16642fc86df0f5e 0xcfe178882e8033 0x8c21b2c7870455 0x1e1a118c20b0f0e))) (q (q (w 0x183411680fd038e 0x214c04981f306ce 0x78424a86e4838f 0x61c0a8878702aa) (w 0xbe20a8c1ed108a 0x71e00c82db038e 0x12b20f0c2150289 0x1dac1c78287052e)) (q (w 0x193c24882150d4a 0xdbc1b383a10c02 0x71c00c88530b6a 0x71e04f85808033) (w 0x16c01441ed8b22 0x122e0ec84a883e7 0x167a2cbc5910b4a 0x8ec2a8c5a50aa2))))) (q (q (q (q (w 0xbdc11a85f90126 0xfec3b4460d85b6 0xf441fd85a08dbf 0x167c15582b10796) (w 0x6ac08883b50aba 0x129c416844d0892 0x16442cb81d90802 0x6430682f7046a)) (q (w 0xa442cb473985b6 0x6430682f70e72 0x75c296459785b6 0x165c2d2460d83a2) (w 0x158c14b83a08b2f 0x18420c4739895a 0x106607f84b300be 0x3bc0a280630015))) (q (q (w 0x18e07f80fd01e2 0x10742f9838f050d 0x104c2ba844105a6 0x140425681850802) (w 0xd9c1d082cb0ce6 0x6417b836f09a2 0x662cb849105b6 0x169a280c41d0991)) (q (w 0x193c30040198032 0x180636785988b2f 0xd2c19b880f0ab9 0x2072367c01905ea) (w 0x42c0398575030a 0xf223b5c36f042a 0x167c20081210d8e 0x1dac0f386ed0882)))) (q (q (q (w 0xbec11a82b1054e 0x180434880bb0d9e 0xcdc16d855d0556 0x18842d280190696) (w 0x1b3e09086de8c03 0x8c236fc1851009 0x135c3b181e303de 0x7be039807c83c7)) (q (w 0x1642118c4d10b2d 0x193c03145978c02 0x15843c882fa80c7 0xcdc2ae8377051e) (w 0x1586420859886ef 0x1582300c1e30b05 0xdbc23c830b05e2 0x17b22b0c019068e))) (q (q (w 0x129427083b5029a 0x6b40d9844d0036 0x27c05f80bd0fda 0x7643488581076b) (w 0xcdc2ae82ab0ac2 0x158600c834b0b2e 0x65c03c814903bd 0x6cc29a850f021e)) (q (w 0x542ad80e1035e 0xacc13e80130036 0x41bb82fb054e 0x6416d809f1056) (w 0x4b40b740158b2e 0x8740eb851b09d6 0x154c0cb83d10442 0x6cc15582b30562)))))) (q (q (q (q (q (w 0xd3c07081af0a7e 0x4c00d80010a56 0xbec00a882b051e 0xb6c2b08581013e) (w 0x562cb8019066e 0x1bac264847302f5 0x166410884d105de 0x78c2cc40798b4a)) (q (w 0x9f617a880e83bf 0x9f417d88210f2d 0x157415582a70626 0x54069833705b6) (w 0x165c0ec80190696 0x1044220401583be 0x155c15881830ad6 0x8ec1a7852b100a))) (q (q (w 0x168213ec337051e 0x9d412b82310efe 0x13441d082cb04fa 0xd1c1b780150b4a) (w 0x562d3801903be 0x106200cc0f106c9 0x6dc0de84630242 0x284426427d83f2)) (q (w 0x9fe13f82f88563 0xac2159c63f05f5 0x12d21b2c30f0066 0x3bc082415782ae) (w 0x104631085a486ef 0x24c24e86ab0aa1 0xb6c17b82350bf2 0x60441144198822)))) (q (q (q (w 0x1104222854d0816 0xa0415282ad0e76 0x27439a82af04ba 0x2f416d830f0066) (w 0x2f431f425d8bc6 0x2f412e82b28a1f 0xb6c18785e30b02 0x1064208834b0692)) (q (w 0x9762c881df002a 0x9fe16d80d304fd 0x9ec07182d10f8d 0x24c17a87d1001e) (w 0x3e05d803301a6 0x11cc21783fb07ad 0x1d1c2d0846703ce 0x94433982570242))) (q (q (w 0xb6c00782fb015e 0x15ec053800a801f 0x15e027805700aa 0x178c16d800f061d) (w 0x3bc005400f84fe 0x38c0828055009e 0x9740078590814f 0x7641da400f802a)) (q (w 0xbec0cc863e820b 0x97641682db035a 0x180213fc09f0c01 0xbec17c83490a1e) (w 0x9fc16d80150bc6 0xe2403c427f801e 0x542f1827f0176 0x1e600a82db061e))))) (q (q (q (q (w 0x76408282b104b9 0x27c15841058066 0xb6c12ec30f0066 0x9fe00780150bc6) (w 0x1ed2158c1cf0c29 0xe2426884790616 0xc3c08282f10b4a 0x178c16d82f9068e)) (q (w 0x54007807904fe 0xd9c3bf823080f3 0x1e5a208c3890567 0x34c2d283470562) (w 0xb6c17d82f90066 0x542f1830f020a 0x77c16d827f00f2 0x512007c5a7001e))) (q (q (w 0x186200ac64f0d86 0x9f408d806708c6 0x177c0de80ff036e 0xdcc1b8883880f3) (w 0x160404e80970cea 0x20f2082c00f090e 0x27408283130e6a 0x41600782db0b02)) (q (w 0x44433682f50d71 0x24c3a381bd0b0e 0x620efc48703d6 0x3f408d80198412) (w 0xbe41a381eb037a 0xf4083427d85b6 0xf600c82090212 0xf8413287d50265)))) (q (q (q (w 0x12f42d0841d0262 0x6d411581ff0e16 0xf408d818d0d8e 0x121c1b7830b0016) (w 0x3c05480b303d6 0xf62cc810504fa 0x1642082c01901f9 0x73c322403d807a)) (q (w 0x64c03341b5878a 0x41407c822b053e 0x46c08f80190412 0x1e200cc1eb037a) (w 0x542033c1f906ce 0x18a42d2407989b6 0x1e603c85a4820b 0x1e208dc73d0b95))) (q (q (w 0x16520a8c599007a 0xc2c0a88593067e 0xf601e836f08f2 0x139c29c88511075) (w 0xcc04481df013a 0x121c25d82ad0bc6 0x54616d800f061e 0xf40a880930209)) (q (w 0x11541e7854c820b 0x123c41881c1093e 0x14f20a8c4870976 0xb6c18784bb055a) (w 0x12ec156853102a2 0xd2c1a482fb061e 0xb6c24385e10bf2 0xf40828079001e))))))) (q (q (q (q (q (q (w 0x6201ec5910b32 0x1d8200cc03d015e 0x3141bb403d809e 0x164400c859880f3) (w 0x8cc0c682088033 0x1e1c36a40c5845a 0x31606281f103ca 0xd9c03c410589b6)) (q (w 0x77e11e87d28383 0x8ae04b809d09dd 0x20f42c082591066 0x8b600782db0626) (w 0x9ec02483190ae9 0x3f4144828d01e6 0x7e414082f7073a 0x25c115863f06ce))) (q (q (w 0xdcc1b8836f05b6 0xccc12c800f0b02 0x20d417884790616 0xb6c18985810b4a) (w 0x8ce0a3822881fb 0xbea07ec22d01f9 0x20f4115822d83be 0x3c1b9837105b6)) (q (w 0x2012132c0bf017a 0x9f637e8117028e 0x6ec22081950971 0xa3413e859f0242) (w 0x14440ef82f70526 0x1384157855b0502 0x160404e822b03f2 0x2fc132822d0b4a)))) (q (q (q (w 0xdc416d8581017a 0x3f607e800f06e6 0x6560de84670369 0x20d405e80bf03bd) (w 0xbec1b983710b02 0x3f400782db0126 0x6d621384bc81fb 0xbd43e286511026)) (q (w 0x6ee24386750a62 0x177c04581cf0d69 0xf403c800b001a 0xc4c12c80d306de) (w 0x28a006c371090e 0x3404480c10002 0xb6c0dd82f7068e 0x121c33a837306e2))) (q (q (w 0x34c41e850309f6 0x6007801901fa 0x168409083fb0329 0x3616d86c50ce6) (w 0x8ec13c82d100ad 0x2ec18680e30086 0x121c00082fb001a 0x607e800f05b6)) (q (w 0x9da006c0670b49 0x15e12c8313005a 0x15d2000c0010019 0xfec09c406785a2) (w 0x2bc00040798262 0x2144383400181fa 0x1784060820309fe 0xc3c01986ff090e))))) (q (q (q (q (w 0x22e00785e305b6 0x151c2f18089001a 0x4069800f05b6 0xd2442540a38032) (w 0x2a060c2db090e 0x21c071803d00aa 0xcc06980bb06ba 0xc3c05182fb047a)) (q (w 0x2bc00085e305b6 0xa0404e87348147 0x121c33a808b0692 0xb6c17d808905ee) (w 0x32045c00f0bc6 0x22c16d82fb0126 0x3600782db0a8e 0x1cd40cd85490f51))) (q (q (w 0x2f411e823b0c7e 0x1bfc12b8581001a 0x178c16d830f0066 0x28c00780190002) (w 0x3609087688003 0x160a000c0010b21 0x9ec02584db0dbe 0xa34279839f0b1a)) (q (w 0x28400284e50696 0x15c17d809f0132 0xdc41b7800105b6 0xc2c1998347001e) (w 0x18a00cc2f108f2 0x1662031c12f0262 0x20140c2808b820a 0x169413d84f30096)))) (q (q (q (w 0x2841a5828d09ca 0x15c17d80050132 0x34c1b8800105b6 0xb6c17b800f0032) (w 0x12f421d8222800b 0x129423588130033 0x88a025c48703b2 0xec409340578dee)) (q (w 0x18fc0cc80c08147 0x58c0bb40c18476 0x754250844307aa 0x11540d884b90a9a) (w 0x2c01581df0332 0x46405380ad014a 0x30418980bb08d6 0x14c41b7823d0476))) (q (q (w 0xdc41b984870cea 0x4007883d0a32 0x1417a834705b6 0x7540518454814f) (w 0x17e43298795034e 0x121c33a80a70c6a 0xdcc1b8800105b6 0x1ba2051c00f000a)) (q (w 0x141b880a3051e 0x16c03340a7801e 0x15409182790052 0xac189800b005a) (w 0xb6c0ef863f0ce6 0x1411a837306e2 0xdbc00081c10132 0x169405385f90126)))))) (q (q (q (q (q (w 0x202a014c00f0146 0x109c221402b83b2 0x14b4051c6f700cf 0xed40ee81d50942) (w 0x14ac2988487106a 0x16040f687a3051e 0x40d182db0052 0x14007837306e2)) (q (w 0x2842738850800b 0xa617d82f70132 0x14dc0a8802b0409 0x214429385310a2a) (w 0x121c33a82f50692 0x1824156802902da 0xa616d830f0066 0x123c04c80a10c81))) (q (q (w 0xa431a82f90f2a 0xc3c304803302da 0xb6c24385e10bc6 0xa60028001001e) (w 0xb6c2f1825d05f5 0x1d9a015c0050002 0xd740eb8199056a 0x12fc101848d0f2e)) (q (w 0xcc14782db0982 0x95c11d823d0dfe 0x6cc0a68446814f 0x38419d821d043e) (w 0x9bc26080a7017a 0xbd4007823d04da 0xb6c1878033051e 0x3e00080050bc6)))) (q (q (q (w 0x29e27685370409 0x1694015800f0115 0xd942f1400f8052 0xb6c17c87a3000a) (w 0x1ab2000c001001e 0xffc3ab400587fa 0xa63ea813a801f 0x732015c3fd0cb1)) (q (w 0x1242be40c1823a 0x3f604987e481c7 0x49e0a286610341 0x124426883890e71) (w 0x65611a867c82a3 0x42a0cdc4150289 0x42d1417182e2 0xf601e87428343))) (q (q (w 0x2a093c1e7024d 0x6c602a81a7809e 0xf120ddc63909f1 0x19cc17d41c18f32) (w 0x1742115c2db040b 0x6f40e787e90de2 0x4d207ec59f01fa 0x2a09ac12f0312)) (q (w 0x177c05480050262 0x4d40f381bd0d8e 0x16942cc85650aea 0xff432c84dd096e) (w 0x162cf81a101fa 0xff432f86fb0b41 0x169433985a70eae 0x160d080050b3e))))) (q (q (q (q (w 0x11740dc80930455 0x179c2d24005800a 0x162cf80050222 0xbec04981f90d5d) (w 0x68411d82db09b2 0x976237877681fb 0x162cf80fd0009 0x3409e879b0789)) (q (w 0x3609083ff075a 0xf1407ec15d0c75 0xffc23381bd078e 0x943cc413d8242) (w 0x1eda0aec3c7078a 0x16842d38265883e 0x3c09e815d074e 0xbc4006812107fe))) (q (q (w 0x11740ae81b8801b 0x1364006413d88b2 0xffc090813d08fa 0x160d082f1000a) (w 0x19a2006c4090fad 0x6360c687870412 0x193a137c0050b21 0xeb4387427d82f2)) (q (w 0xb54169864308be 0x11cc3d8427f89aa 0x1b1c0ae4293885a 0x80c02b429f8e8e) (w 0x100c11d867a80af 0x9bc158c1d9055b 0x76433c8646861b 0x175418685c88633)))) (q (q (q (w 0x604033433b8002 0xf63d5803c80cf 0x3a43a980a50361 0x18e42fe81b18662) (w 0xb6c08d433f8662 0xc3419f858d013e 0x46e2cf826f0676 0xcee1b981df0fd9)) (q (w 0xd76085817b0999 0x6ea1b2c6390015 0x106a0ddc3310192 0xf1c1e2829902be) (w 0x4441d6837782ba 0xd1c36281b30b42 0x6ec2c081ed0cb6 0xffc0d182db05e2))) (q (q (w 0x6ee13780bb03b2 0x18ba1d8c681078d 0xeb41d843b58036 0xec60d985a10222) (w 0xf3e0ec82db0d8a 0x121c0ec833b0d35 0x2fc1d8865b0692 0x16040f683cf017a)) (q (w 0x9bc0ec81a305b6 0x169c1ff81b10677 0x68426a811b0376 0x294005411b8b4a) (w 0x3a402a804f01ce 0x15615080fe809f 0x2961a583490c35 0xbea073c3ff0901))))))))) (q (q (q (q (q (q (q (q (w 0x13742cc41b18766 0x19c208dc11b0342 0x43434341bb8426 0x6360c686668763) (w 0x120c1ff830d0b3d 0x16040d0811b0662 0x16bc32e86ee861b 0x120c1fe83ff0c0e)) (q (w 0x418685830662 0xf2186c1a10236 0x120c1ff84cb0dc2 0xb6c186858d0662) (w 0x9ba01ec1a10236 0x3cc07d430d8fce 0x93401085e9004a 0xec42ba827f05aa))) (q (q (w 0xd1c2d383890742 0x167c1ff865b0676 0x34c0d0811b05e2 0x1664186826f03b2) (w 0x632012c5a5007a 0x120a012c0250236 0x75c08c403d87fe 0x204a08dc1ad035e)) (q (w 0x854271427f855e 0x8c2186c473085e 0x13640d0423186ce 0x1b5c2d0433b804a) (w 0xece0d0833b0056 0x1d4a0fbc18503ed 0x24c0d083b30176 0x9be13781a303da)))) (q (q (q (w 0xece2ed802b0b41 0xcc424183ff0455 0x884223422b8b02 0x68419d802a879f) (w 0x2fc116402b8b42 0x8ac01586d7017a 0x68416d837306e2 0xb6c1d9826f0676)) (q (w 0xa1a015c33b0342 0x8c2115c35506c6 0x68401585a70e9e 0xb1c10b4025804a) (w 0x1682015c431058a 0x12bc10541a18cb2 0x188a137c4c7045b 0xb1624884c5058a))) (q (q (w 0x64424a86e502a9 0x55611786d90316 0xa1a0c5c209045d 0xd0c143419186fa) (w 0x1de03b8144858f 0xf6216dc42f0e55 0xfdc000433b885e 0x7c410582da8687)) (q (w 0xa7416341f18db6 0x83430984c7058a 0x15b42488473045a 0xa7a105c5a70bba) (w 0x19dc19d422d8242 0x12c214ec473028a 0x84c0f0429f86b6 0xb16157860c83c3))))) (q (q (q (q (w 0x12b20cdc4950335 0x158a163c41306da 0x66c25a42db852e 0x12b20cdc64f0962) (w 0x55c0e642db85b6 0x6043064157882a 0xcee21087e0839b 0x1ee21adc4710f99)) (q (w 0xfac368436d87e6 0x10661c1879e8767 0x1c6a015c42d0055 0xc1c1e08027000e) (w 0x6dc23184b308d2 0x7e405b81bd06d6 0xefc3a2824e800f 0x116c18182990906))) (q (q (w 0x115c1af84ad0656 0x1062013c4d90d3a 0x1dfc3c943bf8652 0xae41eb43c18c46) (w 0x10c61f180248833 0x68222cc10d0ea1 0x10c401284d907da 0x53c22140258b46)) (q (w 0x68616983a0829f 0x157a0b8c171042d 0xd0c0124217858e 0x10c622f84b0804b) (w 0x50e14e81430461 0x156214ec199035d 0x118e41f81b3022a 0x11ea241c0bf0621)))) (q (q (q (w 0x7c4106447b89b2 0x8940e68226841b 0x2d407f41cd9026 0x17a403f448f80b6) (w 0x81a03fc0f30202 0x60423141018282 0xd7c05a86e68283 0x127e1678440840f)) (q (w 0x3fc25980210f49 0x12be1af80b5081e 0x11ee23783fd08f5 0x12e601285a30b36) (w 0x92a25fc1831025 0xf6a125c3ad0246 0x94409b83a102e6 0x17d4189804306de))) (q (q (w 0x5da09bc45301ba 0x6d41dd83b90522 0x113422881a50d06 0x1f2c0ad86dc82e7) (w 0x139c294842700ce 0x7440b987a10e6a 0x69605f80bd107e 0x2fc0d281410445)) (q (w 0x65c0b9414187e2 0x1fa0b9c1b3035e 0x1834231407f80b6 0x604213816e834b) (w 0x13d40968069034a 0x1a615784e70a42 0x9c411085710ef9 0x66418981ad04a2)))))) (q (q (q (q (q (w 0x7241e6806905c6 0x80c10e8462825b 0x4b40cc87f082df 0x374008804500d2) (w 0xf340a0817301b6 0x460e4883f08b2 0x4b611284bf0451 0x5ce170848d0681)) (q (w 0x56c1408405093d 0x1e8411f861e834b 0x109c0d24115822a 0x66408984ef0ab2) (w 0x152a089c1ad0366 0xc442b482e106da 0x89614a824e8447 0x18c04380b50015))) (q (q (w 0x5bc00880690262 0xf3406d80dd008a 0x169c0e4859f022a 0x166c1af845902a2) (w 0x8a61f183fb004a 0x2fc0a0c27f0281 0x5442d38229017a 0x454012859b06be)) (q (w 0xf8c1fd859f107e 0x12bc005408b8116 0x1a40e78131010e 0x7240b781130022) (w 0x3741e68047008a 0x5442d3856d0b3e 0x166c1af80db021a 0x6d41624011804a)))) (q (q (q (w 0x6bc10e844d0332 0x2ac00a40698366 0x44409a80790016 0x92c0a185a700d2) (w 0x11400883ad0182 0x4340218575008e 0xd7c04580db01ba 0x502008c0250b36)) (q (w 0x2fc05e83f5022a 0xf02034c59f107e 0x124423984d10712 0xac388802880f3) (w 0x5ca014c3d907ba 0x14c40bb835101da 0x183416785050a9e 0x12cc2008067088e))) (q (q (w 0x73c0eb81d10442 0x2a015c025093a 0x5402680678156 0x6cc08881350272) (w 0xc2c01484570056 0x169c2cc80250b36 0x4c403380628053 0xa6012859b0052)) (q (w 0x734096813f0c19 0x11c043c2af00cf 0x7242ba802901c2 0x2f405d845907ee) (w 0x92c1d680c1017e 0xd7c03c85a700d2 0x942cd85990022 0x4625c85910116))))) (q (q (q (q (w 0x1074014c75f0015 0x103c05a84bd0156 0x12d40ff8457090a 0x73c0aa84310962) (w 0x169c26d859f0226 0x942cd835f041a 0x19dc088813680d3 0x73c0f281ad0366)) (q (w 0xeb4060818b09b6 0x11c2ba819300d2 0x1141fb81c90092 0x8342d384db0116) (w 0x374012859b06be 0x115c055802880d3 0x12c410386e7083a 0x1cd40e781a50862))) (q (q (w 0xd7c2cf81150226 0xa605f80250b36 0x213c0cd8187045d 0xeb406082090432) (w 0x22c1fb81c90052 0xd7c10685a709b6 0x4403480250b36 0x1df2008c4b90b22)) (q (w 0x6b2014c1cf0442 0x1adc1874069832e 0x4600885808117 0x6ca055c0ab0d09) (w 0xb5a05ec1d70466 0xa54076c2b90bd2 0xa1c15e83e08227 0x7ec14a81130cee)))) (q (q (q (w 0x124c18386e70742 0x117c23084950227 0x24c1af836f08ae 0xd7c1b78739075e) (w 0x11840894115875e 0x1b9c16d81e908be 0xf72089c35f0742 0xc1c33b824501da)) (q (w 0x115c23084950926 0x1102076c3fb075a 0xec09d413787ee 0x10740bf83db0f16) (w 0x168c1fb8137088e 0x12b420081e90cee 0xe8416580ed0962 0xfec1af83ad02ae))) (q (q (w 0xf64160828681db 0xc1c33b824507ba 0x115c23084950926 0x167a09bc3fb075a) (w 0x4404980ed81da 0x456008811506de 0xd7c39c84570225 0x1074170808a8227)) (q (w 0x72414484bb0e6e 0x12142498387050e 0x4b2045c45708be 0xc4405f80d5055e) (w 0xa6418382d90b32 0x19dc04584ad0ac6 0x1b9c0e781fb03d2 0xd7c04a809b0226))))))) (q (q (q (q (q (q (w 0x44e1d7808b8126 0x4dc16383870321 0xd7c1d6815701da 0x24c089808b07f6) (w 0xd7c09b408b8022 0x22e08a808a81db 0x166a089c245050d 0x9ea045c0250116)) (q (w 0x456165839b0d26 0x26c05f80d5010d 0x8e441c4087812a 0xaba06ac27b04f2) (w 0x19e03380df008a 0x1943df824f0f49 0x54257840f01fe 0x96401b40658c9e))) (q (q (w 0x148c277806b0256 0x354167828109ee 0xde0b086990af6 0x25404d808700cd) (w 0x18417487ba80d7 0x13402980810016 0x15d401b80730312 0x19406c810d022a)) (q (w 0x25404d809300d6 0xdcc1b8808706ce 0x944164403787ee 0x424143831302f2) (w 0x6ac07780f508a6 0x204088800b00c2 0x1a640c48135009a 0xac08a857500e6)))) (q (q (q (w 0x25404980d9021a 0x19c1b9836f06ce 0x92c06080ed002a 0xfdc01b83ad07f6) (w 0x25404d8093079a 0xf6a00ac08706ce 0x94420e859f07f6 0x72418a860b0446)) (q (w 0x16640438063002a 0x22c1b3809b0126 0x942cd85a30022 0x4426d80c50023) (w 0x562a082428023 0x166c23d80110b21 0xa7c1434011804a 0x169c1b580788057))) (q (q (w 0xccc40b40378022 0x9418580370b7e 0xe543de40638022 0x67c0154065885a) (w 0x124418680650c9e 0x9401b85bf099e 0x160a008c0630022 0x442c0402b820a)) (q (w 0xdc417083108023 0x4419687ee806f 0x1c8c3a6800a80c7 0xcb4058862705d2) (w 0x18c00880c90022 0x19620086a680c7 0x1a52033c1050b51 0x8543c9406b8a02))))) (q (q (q (q (w 0x21e26480798922 0x22e19682e70eb9 0x542060c32d0575 0xe1414940c586be) (w 0x1a6c22585da8193 0x3b60b6810081ab 0x90a07ac4e70a15 0x4e13c82750026)) (q (w 0x13ba02cc05901fd 0xf0a08ac09b012a 0x1e02095c297052a 0x9d42ed823505b2) (w 0xe941cf82cb06de 0x4b612b835f065a 0x1a9209ac7350a89 0xe3a03cc4d100f2))) (q (q (w 0x1fa42cf413785ce 0x31606285a68273 0x4ee05f825f0d29 0xa1a062c1390189) (w 0xd7c26880c10116 0x169c2c085f70826 0x136c096408b818a 0xeca015c02b0b32)) (q (w 0x14740c18527081a 0xf5401881290f92 0x56c12b81c90d2a 0x17c41018201083e) (w 0xc620f87b70892 0xae1f7808b0056 0x22e2d387310b31 0x1394167804704f1)))) (q (q (q (w 0x5a4094851d0a4e 0x1edc1ea8449097a 0x107c0e4813b02b6 0xac12b87b30116) (w 0x10cc143402b87ee 0x1e41c48087071e 0x17dc20984d10462 0xc406285a706be)) (q (w 0x1c2c8402b8056 0x16841fb802a8063 0xc5a003c00700c6 0x191a015c2e50646) (w 0x134437140638802 0x21e1f486fa80f3 0x11c3fd408b8476 0x36c07081ad005a))) (q (q (w 0xbec20084f0805b 0x3063f681cf096a 0x1ec2062c46507c1 0xd6409b412d88ea) (w 0x10b41308788826f 0x11d41c088248273 0x50605b852e827f 0x50e2ce80250b35)) (q (w 0x1aa0a8c3f9078d 0x7c0ac406b8712 0x113403183ca82ab 0x7640d981ad0222) (w 0x55e16a876c80c7 0xc0a0acc3610739 0xcdc187416f86c2 0x10fc009417385c2)))))) (q (q (q (q (q (w 0x17fc1ba41838806 0x4b61c0812c830f 0x26604c82df05f1 0x17920c5c2b904d5) (w 0xc220c8c2370812 0xbd4254419b86c2 0x5061b08140833f 0xabc17083710905)) (q (w 0x26c04f8095069a 0x24c3c241a58a9e 0x73620484a28357 0xaba0c8c34b0321) (w 0x10da04bc097013a 0x2761ee83d702ea 0x3e20bac3230605 0x24c35d41e580be))) (q (q (w 0xef40d4867a83d3 0x5ba0d4c23b0e7a 0xcb40cd416f8656 0x7ee1bc80408337) (w 0x1822103c44b0625 0x1922106c81d084a 0x1e9a111c4a30896 0x181417b422989aa)) (q (w 0x8ce22686b48463 0x8fe23b82610d41 0x3ee07d81c501fd 0x5420e2c28b0485) (w 0x2c40cd4151875a 0x5240a381b28337 0xc1400f856e8497 0xd840cd872d01d6)))) (q (q (q (w 0x66e067831a81d7 0xe82127c383073d 0x51c3a04259886a 0xc820a3c4070766) (w 0xa640aa425f8196 0x55609183c5078e 0x422043c403010d 0x1dd4135427f81e6)) (q (w 0x11427342818e3e 0x17cc2f54289808e 0x9ba145c2bd0572 0x1f22137c4d308ea) (w 0xe0403c4035806a 0x1d54046800a80f3 0x1b4040408d8eb2 0xa4624b84c28103))) (q (q (w 0x131c3c981790c79 0xa4e26881798922 0xc943a2808d0e11 0xa6c126408d85ca) (w 0x100c39f40218042 0x32c07442958476 0xa5e175865681d3 0xa6e05480b30015)) (q (w 0x191a14fc1130785 0x660ec84870032 0x138404b82df0e79 0x11402385110a2e) (w 0xa4e1b38292812f 0xb062f0816d0c11 0xa2a0fdc2eb03f5 0xfd4393428b8722))))) (q (q (q (q (w 0x9961f68264858b 0xa72118c23b0461 0x10f40c1429d812a 0x30604f80c08307) (w 0xa86150815f01f5 0xeb436781210381 0x122419b84a68383 0x16a41a185aa858f)) (q (w 0xcac11442c98b62 0xe04020422986c2 0x1c2dd404188ea 0xcf40c342d7804a) (w 0xb4c1bf839c85b3 0xb6e1b3824e85a7 0x732155c2ab1051 0xa9c30441cd851e))) (q (q (w 0x5b41ea42a78552 0x71413b416982d2 0xa2c1d141c584f2 0x3ce07983448517) (w 0xf14010811d01f5 0x3ee1d682a10e5e 0xbe416e82df03bd 0xbb42fd41df85fa)) (q (w 0x1a8a154c329018e 0xf7c13d42e184d6 0x91c18442e38472 0x58c0b383d4848f) (w 0x89e0b4822702cf 0x1292173c04704f5 0xba61678409079e 0xbea148c2850521)))) (q (q (q (w 0xb0c01f42ed8da6 0x11cc24b84c6807f 0x1b1c3c181bc8587 0x1ec0e7805885eb) (w 0x12407080930762 0x1a3202cc185021a 0xe54084407b86b2 0xe2c148430583c2)) (q (w 0x3ce1be80f2860f 0x1dea184c1d50de9 0x13a2186c4750716 0xd0c2df430f813e) (w 0x5340d943118b8e 0x170a189c1dd0fc6 0xc040ae42d785ae 0x1af41d683fd02a2))) (q (q (w 0xc04307859a82a3 0x9a2180c093046a 0xcc404e80b90012 0xeb41fe846f001e) (w 0x190c141832b0d7a 0x16741d683fd0602 0x54409080230d7a 0x50c19780108013)) (q (w 0x1af40a881210012 0xc9c0a140098b3a 0x3ea007c6bd0656 0xe640aa80090382) (w 0x3c1fc83ad09ba 0x1ccc35e832b064e 0x3e04d87f28013 0x17ba011c1d10385)))))))) (q (q (q (q (q (q (q (w 0xa1a04ec1ad012a 0x2ac00540b98492 0x7b43f240fb891e 0x166c2ce83f3000a) (w 0x167c1958331064e 0x7b410240058012 0x167c33984f10013 0x16002825c82a3)) (q (w 0x1be20aac2d50749 0x2dc38641c18806 0xd4c12341c38b22 0xe4c0cd41ed850e) (w 0x63626e818c840b 0x70414a82f30351 0x2a0d4c3f30806 0xc6a0e0c31b019a))) (q (q (w 0x4220e0c1c1018e 0x792084c073042a 0x3bc084812703ce 0x17c09340a98152) (w 0x1ac207cc10901f2 0x61a0f2c6b30bd2 0x73c3604247891a 0x8ec15682950d72)) (q (w 0x18f2124c59107e6 0x164212ec42d0722 0x149400a41e783ce 0xaec1bd8286802b) (w 0x6b20aac155073e 0xcea0cfc67b033e 0x9a62218447051a 0x67a031c23500c5)))) (q (q (q (w 0x15d20cfc4030466 0x11c435142338762 0x7ae0f585908507 0xa42089c1130605) (w 0xa36002846d06f6 0x21a148c6f70889 0x26c06e4087846a 0x39433742bb808e)) (q (w 0x113c0d8867e85ab 0x62a0d8c09f08a2 0x17c344807d0076 0x5042c8403b807e) (w 0x2de05b859080fb 0x1a2a057c0af0b21 0xe2c140414183b2 0x1424087418b850a))) (q (q (w 0xa4621382908503 0x7540cb86f10139 0xeca04ec48708d6 0xfec11642f3829a) (w 0x734167827a845b 0x6e60dc8590839b 0x16420dbc1b70b21 0x2cc2c841bd837a)) (q (w 0x47e08f85908167 0x16420cec19d0b21 0x7e42c841218242 0x23e0d1808e83f3) (w 0x1642180c6c70b21 0x2442c8430388ce 0xc5637985908123 0x164218bc6210b21))))) (q (q (q (q (w 0x4f42c84127824e 0x460d18010827b 0xa8214dc29b0b21 0x68c00442a18346) (w 0xbd617a85908013 0x16420a8c1a302a1 0x3e42c840a98152 0x68e116859081f3)) (q (w 0x8b617d84530cfd 0xc6e2de80050b75 0x9e20c5c3290315 0x6ca190c2a70556) (w 0x7ca050c0a1076a 0x1bdc40140ad815a 0x1f3c2218801037e 0x203430486110fc6))) (q (q (w 0x18ac39241f3890e 0x942e143258b0e 0x90430d431b8636 0x90620187df014a) (w 0xcbe0f3869f024d 0x44e19182e50225 0x3aa198c303078d 0x4240f340eb865a)) (q (w 0x100c0f940f981f2 0x2ec1c1868e865b 0xcf60038142866f 0x1dba012c0250b49) (w 0x8bc0c9857507ee 0x16642d284db0db6 0x584101816502da 0x11740dc416183fe)))) (q (q (q (w 0x5b61c0828a82cb 0x6e611d87030461 0x6f2118c3ed0fd5 0xda4389428b8ee6) (w 0x16616880588683 0xd1630d80a50e39 0x1fb21a8c09f08b1 0x18e0ec809f00c6)) (q (w 0x3ce24b82eb01e5 0x2ce02d80b301fd 0x8b2175c2cd0881 0xf0c1e282350222) (w 0x7ec135422d813e 0x9ae23883270506 0x107c148816b1031 0x14142826a82d7))) (q (q (w 0xa0e215861084d7 0x46416e8237056d 0xc3c17c82fd0036 0x9f425a42b7813e) (w 0xd9c268812d027e 0x4fe1c082b2825b 0x9f613d82a50589 0xa1a152c4a105f9)) (q (w 0xd8c1aa81df0546 0xe1c0d041df868e 0xa8e20087488343 0x23e316808f052d) (w 0x5da14bc2bd0831 0x1c8440687fd0406 0x121c332841f0e16 0xace1a1859c82ef)))))) (q (q (q (q (q (w 0xb4441b42bd8b36 0xafc00e81a6858b 0x7600280cb01d2 0x3aa074c7ab0015) (w 0x6fc38240b18162 0x69e0b081b481d7 0x15da07fc29b01fd 0x6d62bc857d0686)) (q (w 0x68a0dfc33d0b39 0x135414641a383d6 0xafe16b831a851b 0x7b216bc475060d) (w 0x11cc12e40b5816a 0x14602880ac83db 0x62a056c49104dd 0xfcc156418b88ea))) (q (q (w 0x15e243805684bb 0x60a137c3f504f9 0xfd417141838812 0xab609083c684fb) (w 0x8ec04582a50fed 0x14c04242a5813e 0x97a02ec05d031e 0xd740858461007e)) (q (w 0x97e06584750726 0x5d216ec3830b6d 0x15140e2417585ca 0xbae21082ea85c7) (w 0x152c2a282cd0025 0x11c022828909de 0xbe60c487148027 0xc1e1d683fb0789)))) (q (q (q (w 0xc2c0088007057d 0x6b400b81188023 0x13b40ea81970fea 0xcc06e42bf8a26) (w 0x1dc005402f805e 0x41c08580ef01e2 0x1a60ea80688067 0xa0a03bc04d0e2d)) (q (w 0x19cc06040dd8406 0x16b2060c59f0b02 0x8ac0bc40ef820a 0x1de2078c47503da) (w 0x10623a83810082 0x8bc24c842f0c2d 0x105a083c4c70992 0xa1c2178145023a))) (q (q (w 0x131c16184c90932 0x7ec1704179875a 0x166c000859c83db 0x80e0ff825e83f7) (w 0x209a12fc18f03c1 0x5b403c42838672 0x1e619485a509a2 0x124426882170525)) (q (w 0x1e603c82bc82db 0xd1c091819500a1 0xa1c13182d30016 0x1f72028c32902ae) (w 0x1442ba81850406 0xaa40c5838103b2 0x1440cf859e80a3 0xfdc0fd83f703b2))))) (q (q (q (q (w 0x302028c59900f2 0x1694268836702da 0xfdc028807988ea 0x13441b381548183) (w 0x16142d28351036a 0xd0c23c80c10666 0x1f6c28840c180a2 0x53422881558232)) (q (w 0xc640d681b30696 0x2842c0809f0cb6 0xc920abc1d9105a 0x55c1d7823b054a) (w 0x10a4222415783b2 0x149427582cd0302 0x6cc0a681190a22 0x64404f80230632))) (q (q (w 0x764416858904ba 0x3040ec80a102ae 0x3ba011c3f700a2 0x4b40b684010116) (w 0x552060c5af08ea 0x6cc226845108d6 0x644050882d035a 0xbac25087188143)) (q (w 0x19541e940ef863a 0x11040b1816704da 0x1284052833b04d2 0x77407782b70692) (w 0xea40c880690142 0x160c04f80c10b66 0x14401182c90b5e 0x1692011c3f708f2)))) (q (q (q (w 0x3a2028c023062e 0xaa419480af0072 0x2861c080230073 0x20c0308071050d) (w 0x1c62f480618102 0x42c230803f0f81 0xfe23a838106ba 0x20c02f806f0289)) (q (w 0xb5c0f6839b0102 0x11d40268071050a 0x3e4029807e80df 0x2441c080d10016) (w 0xfc12f806e8103 0xa6c11980d10376 0xe5c36540838702 0x63c01d8689065e))) (q (q (w 0xfc0f082150206 0xe0411980f90102 0x34401f403b8106 0x20401f40838536) (w 0xee01d85808103 0x2c1ab85e900b9 0x128417b40af81fe 0x1114221844f04da)) (q (w 0x404211881b044e 0x74c0ed821d0436 0x20604180808183 0x1ba041c05f015d) (w 0x7841098083031e 0x207c2ba80910102 0xfdc25b85a10182 0x2842c0803b039e))))))) (q (q (q (q (q (q (w 0xfdc0fd80510046 0xe2011c59b0b32 0x14c00540398702 0x8e0f180228077) (w 0x32c18680b9078d 0x160419481c10246 0xeb41fd81390702 0x134407840518046)) (q (w 0xefc2c382b10b1a 0x8c02883f70702 0x34c031807880a3 0x1e2029c3fb07ee) (w 0xfdc069859f0562 0x1664011805100a6 0x8ec0d44051857a 0x10040d883b680a7))) (q (q (w 0x167c10584b50ce6 0x3240f8822b015a 0x18e1c084d7096e 0xfec09c821102f1) (w 0xfdc14a859f075a 0x71c2c080630b4a 0xefc1c084d708e6 0x14601180510566)) (q (w 0xf1c0ae82990515 0xeb41fd8121078a 0x100411a85e480c7 0xeb409083c5078e) (w 0x17c0c7808480df 0x1be1fd806e80f3 0x206011813f0b49 0x8c028813f00c5)))) (q (q (q (w 0x25c137852480c7 0xa5400b81170a22 0x160433d81db0372 0x1f7c111834b0072) (w 0x1664339865f0b3e 0x204028806307ee 0xe62088022802f 0x1bc1a3815d02bd)) (q (w 0xf141e382990836 0x8c1d683fb0242 0x8e01c85a500a2 0x8c2e080510491) (w 0xd0c00b80390b4a 0x5c0a982b2802f 0x5fc2b940178b36 0x5f2011c4430882))) (q (q (w 0x4bc10a80730312 0xc242944039885e 0x1f7a028c09909ce 0x572031c53b00ca) (w 0x67424d40658602 0x211c07284a280df 0xee026803a80e7 0x11d401582b90ff1)) (q (w 0x5c19182e50082 0x81409b80b48083 0xb94191823f002e 0x4ca020c0170082) (w 0x102021c17f0086 0x9cc17640418726 0x139c044811a809b 0x20e07585328103))))) (q (q (q (q (w 0x16c02f81e10065 0x166c1c1808c8067 0xa0c1a7405b868e 0x17a41a88574810b) (w 0xe0c1ce858104d6 0x16c193801d064e 0xd6c2d2401d868e 0x7600e85a280b7)) (q (w 0x39a02ec05d0289 0x6240f7408988e2 0x95412d800e812f 0x6e00d8242801f) (w 0x44a050c4770eb5 0xb9a056c37906fe 0x18742d140af847a 0x169418f82da816b))) (q (q (w 0x30600e85a3064e 0x16b2064c3270111 0x2342d480c900a6 0x2d40608383068e) (w 0x10a00ec5a3003a 0xc9c2d14043824a 0x234238847e811b 0x19bc2da40b58b46)) (q (w 0x18cc2e640c18b5a 0x22430e80c10c6e 0x23405a879d0b4a 0x166a00ec5a3003a) (w 0xb0405340098012 0x7f2044c3710bc2 0x135c08384c9085e 0x201a046c21108e6)))) (q (q (q (w 0x17a43b240b5890e 0x168c01385a48183 0x742ce80250b36 0x5bc3a28224804f) (w 0x13741d2869d08b6 0x137401e83610656 0xf62d185990656 0x168200ec01d0b39)) (q (w 0x202406a40cb800a 0x34c31885a681a7 0xf40ec801d0196 0x9c2d1832b05e2) (w 0x168c0c68598807b 0xbbc0bd874a81a7 0x166a06ac5a70c06 0x1f640d6403d807a))) (q (q (w 0x3a60ec841f07da 0x135414680c10ae9 0x76407485a70762 0x30632d8347013e) (w 0x32a074c2cd04f1 0x34c2d1803d0182 0x160200ec01d004e 0x762d1801d067e)) (q (w 0x9e2013c149029d 0xc22017c045005e 0xaea01ec06903d2 0x43a001c0030186) (w 0x95c03540c181ea 0x30e23b85a080d7 0x32e04987ad0b49 0xaa069c2cb0ff1)))))) (q (q (q (q (q (w 0x8d413a82510706 0xfdc06185a50f86 0x822069c0d3003a 0x8bc25a8009082a) (w 0xb432581cf05be 0x384023804501b6 0x136c2ba8193013e 0x132004c09f0ea2)) (q (w 0x22026c2cd059e 0x27c070804503be 0x34c2cc85a500ce 0xeac2a780848013) (w 0xa3c08c85110a2e 0xb7c04c82fb0e7a 0xbc3258199053a 0x27c00e83f7015e))) (q (q (w 0x114023804c810b 0x36c07080bd010a 0x34c004859b013e 0x4ac14b82868013) (w 0x1361d683fb011e 0xe82042c2a302a1 0x104c143837f06ce 0xfec026822d011e)) (q (w 0x136c2d08085075a 0x30c00e83f700ce 0x6ca026c5990b4a 0xf1c25581110052) (w 0x19cc1d683fb045a 0x83a014c09f046a 0xbf410e8221100a 0x19e04f87ed05f6)))) (q (q (q (w 0x4440d98815035d 0xfec16683c705b2 0x8dc3398029075a 0x17a41d08067046a) (w 0x15d41b3838d0706 0x741fb85a70b42 0x16942cd809f021a 0x16740698009009a)) (q (w 0xa619b80da8013 0x1824165836f02b1 0x13624384270522 0xc8c06181ab0051) (w 0x944015402985ca 0x1784087836f0d2e 0xfdc29680a70a1a 0xafc36482808057))) (q (q (w 0x75401e86f1046a 0x121c235804d0056 0xa4061801d07ee 0x15fa015c5a70646) (w 0xd1c127403d83ca 0x43426f803d0c6a 0x11e4015821903b2 0xa4191849d003a)) (q (w 0xaac3c686088053 0x150c0c1843b056a 0x198c38080570c6a 0x11ac0ec804b0c8e) (w 0xa42ce402b890e 0x46442184548053 0x192c0cc829d05be 0x36c0708045008e))))) (q (q (q (q (w 0x121c235809f00a6 0x169c00480290b36 0xaac0528050807b 0x1a5c0578291005e) (w 0x121c23583f705a2 0xbe00e809f00d2 0x109c10682d90c11 0x43c28482bf0dee)) (q (w 0x27c0c88053005e 0x74243846b07ee 0x2401e80290b36 0xcd42f48258805f) (w 0xd1405a82dd0aee 0x15c10f8201041a 0x43400c82e909be 0x11ac017821903b2))) (q (q (w 0x12741fb8479090e 0xf400e80090052 0x1aa404040098b4e 0x147c14481290332) (w 0x3ac29485330a2a 0x36c0168045008e 0x107c00e83f701c2 0xb2014c0cb0033)) (q (w 0xfdc01480270196 0x1892014c41f003a 0x69c16682cf048e 0xbe1fb816b02c2) (w 0x27c01680270031 0xfdc01780290b36 0x6ca00cc41f003a 0xa600e824b05e6)))) (q (q (q (w 0x172c1b080ad02b1 0xb2c01480930f5a 0xfdc0a58147004e 0xf6191841f003a) (w 0x6600480190b39 0x11340cb80a70979 0x11e20f8083035a 0xd61e8803507a5)) (q (w 0x11240d6821d0be1 0x1ff4026c03508a2 0xbc20f83f7008e 0x1eb42cd402f803a) (w 0xbc049809f0b4a 0xa404f859a805f 0xfdc0178027007a 0x132017c41f003a))) (q (q (w 0x107c00e87fd07ee 0x96c1f281c4807b 0x26c04a80d9055e 0x14b42a1803d013e) (w 0x107c00e87fd07ee 0x24017859c807b 0x9c01440198032 0x6600c85a6804f)) (w 0x29c0b5827102d1 0x1a4070802d03b2 0x121c235870b07ee 0x29803a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,10256777043689200467973),(2,2040039),(3,139102516093015),(4,9371630592668677349401),(6,4612176960270029504558),(7,31133160611322576867893269),(8,9334737114967692730421),(9,2109618213991561136791089859149833),(10,30226466282644251840389124),(11,17114497145),(12,9371630604763305254937),(13,11953940565911115702309),(14,983093),(16,14228693133),(17,5350186360097775386728),(18,8322211925),(19,38387453524891682050777108),(20,314474552710766164877414440980),(21,4686035990859498299424),(24,16980287540),(25,1148539960837677197),(26,33249297426094275472769068),(27,69825095983126),(28,140203236122769),(29,9799082121),(30,314467902216657112179839082521),(31,1148544363246633110),(32,17114521721),(33,90163242131465),(37,1819524076835184693),(39,14496768150),(42,1135037412990746772),(43,572025876515356719),(44,120950641336337),(45,16711868540),(46,936850988752576645),(48,8043717261626612711559),(49,8449626689443103203413),(50,70126147101300737210228788),(52,68723436593172),(53,77380661150554969770483734),(55,9076816018191838306356),(56,981881485521911943),(57,309521886043808458680780292167),(59,96766755176583),(60,114360820310152),(61,120410818969748),(62,14430150708),(63,698140965102223493),(67,108310284787813),(68,38388006868658302826790956),(69,59380540940373),(70,140203236507841),(72,14429610036),(75,96216999362696),(78,4686035977114797416454),(80,1040453574143393927),(81,572024230133956655),(83,288265014660677676),(84,1148539960636350516),(85,120960574783635),(88,1745049),(89,990895281846394932),(90,4686035994159308455996),(91,14295408692),(92,1031444175261311109),(96,2361331870119204274180),(97,16577650790),(98,9076870067984168173734),(100,16711983319),(103,14429642884),(106,1153047961397280894),(110,572025879065534511),(113,1116971880478351369),(114,418884249006489676),(115,136905708314840),(116,57179906818056),(117,69826370838587),(118,567514580172357676),(121,17114554583),(125,990909028627521670),(126,138554371514557),(130,2072769),(132,1148539962515472529),(138,1842001386330562566),(143,11074052148),(144,15369281588),(147,140199410892852),(154,1463717709329129476),(155,17114554581),(157,4058752127208035393543),(158,9113736533434378256436),(160,563000535318700052),(161,16980295892),(172,122060287942864),(173,69826371084375),(178,135800693096500),(180,468430990793498671),(181,572014334193565743),(184,9371945894126724235406),(185,51133398310982),(186,120960709206212),(187,4686036001857164992577),(195,427891448395448396),(200,8389304397),(205,1040453574210543748),(208,140752254001297),(209,1040457422232625204),(210,1002769818647417039807144206357),(211,572025330585247791),(219,103366039601204),(222,103365100077108),(223,16980295801),(225,117110941712436),(226,97926828761958441661038596),(228,8523538511),(229,1108009767241474203),(230,563017030610558984),(241,2089153),(243,12685000756),(245,12953559092),(249,572025879535648872),(250,68725651431484),(251,69825901109265),(252,16980090932),(253,117661972242536),(259,67625804152854),(260,12953575596),(276,17114800341),(280,68726389776469),(288,309516445619280200825825509420),(292,68726255427636),(306,69825901379671),(318,563016480653418504),(319,122060489080974),(324,218254735982601),(328,572024229865324591),(333,10000318516),(335,71335183677961896652873934),(336,9298226487220465991733),(339,69827377635407),(341,69827377619015),(342,1044961022799544372),(350,14363033721),(354,59380607754257),(355,68725852823612),(362,38388006913695949710278732),(369,123314270973865654329868292),(372,4612235514761699663905),(378,70126147123832480853164084),(380,114360954527884),(384,124807187562548),(385,124805576818740),(386,1148531715976937614),(387,129757876101284),(392,1144031967324389497),(393,572025875709927444),(394,8412706206641659805748),(396,563009331411722260),(398,6913015887),(400,572025879132758024),(406,572025879535616101),(407,9408830365177337749556),(408,8560320682279046381620),(416,959379433189441681),(417,8120885333),(434,118757524652166),(443,76170886956420413485908132),(454,16980336855),(468,563016480787832917),(472,35738154639377),(473,572023680378134576),(565,68727664451629),(581,563009333223759925),(638,3186967),(649,3219749),(660,217707194990636),(664,222657145061452),(673,3318085),(677,217709342736460),(679,3318109),(686,567505785891438668),(690,68726255263761),(691,1787976885586771972),(694,15301812329),(749,56631157776466),(756,14631444625),(782,16711868609),(794,69827377725500),(805,387322213545590788),(806,35738288914449),(809,69827377856604),(815,15301845101),(818,68727664549933),(821,83015275585544),(823,69827377799260),(825,15301517381),(842,4058752127208035762198),(843,57179302469649),(844,114360954527880),(858,68727664844860),(863,56631157776406),(866,56630687973398),(868,57179168251921),(870,495453140528324646),(888,69827377799228),(901,69827377815614),(912,69827377815646),(916,4612154448318535573557),(930,990910679573217413),(939,17114800360),(952,60480119382033),(953,138554371571901),(967,563017030610559046),(985,56630687506451),(996,261234070108037126),(999,572024230133956687),(1009,69827377856572),(1012,69825901404247),(1022,69826370871355),(1023,572014332650053680),(1030,563017031013433421),(1032,108308875436111),(1033,1819524072808636460),(1037,468430992672546863),(1039,35738288857105),(1046,68725584339004),(1060,106115624304689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719406,get4 s2719406 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719406 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3c153801304f1 0x121c4068721030e 0xfdc20f81f30806 0x3e04a809f003a) (w 0x96c138864b01bd 0x754053816b02d2 0x254015800f058e 0xfdc014809f0136)) (q (w 0x121c23587210e16 0xc08c4013803a 0x1424283851309fa 0x114412d810f035e) (w 0x5ac40d816905a2 0x121c235870b014e 0x4c20f81f30806 0xe00e806907ee))) (q (q (w 0x121c23580dd0079 0x96c06040298026 0x29c0b5816905a2 0x25400782c703aa) (w 0x4c01480030136 0x1c2c390848708d6 0x642d3801d07ee 0x107c01340038012)) (q (w 0x74020859c8013 0xe2404640038006 0xc00885a4801f 0x1c2ec4011803a) (w 0x1f22009c30b0622 0x11240d681a701d6 0x24366813b08a2 0x44009841f04ca)))) (q (q (q (w 0x2600e800307ee 0x7241fb80010169 0x340394019803a 0x12434b8291039a) (w 0x121c00e83f705a2 0xdf4104827e801b 0x1b403b807100be 0x15d40c980fb0076)) (q (w 0x342cc83610156 0xc4c0448019039e 0x1a41fb80010392 0xc2c15e85a7003a) (w 0x10e413d400d803a 0x6c1a6815b0512 0x15c2a1854f0a52 0x7641fb80010096))) (q (q (w 0x1024201840b003a 0x174c18385cc8033 0x100c0cc81110032 0x5040d681b30802) (w 0x1a400681d90632 0x9942ae85da8033 0x5cc2288453063a 0xc640a081ad0812)) (q (w 0x3400dc25703b2 0x2600180090032 0x1a5408a80d705c5 0x95c20f87e90276) (w 0xc00080130022 0x2404d801d07ee 0x152c2b38276801b 0x2fc04e4011802a))))) (q (q (q (q (w 0x121c23580370112 0x40e680108027 0x28a008c01d07ee 0x2742a585290812) (w 0x11ac1fb80450512 0x4200ac01d090e 0x4c00a81cd05aa 0x72424383f70002)) (q (w 0x4604a809b003a 0xac17481a50c69 0x400881d90096 0x46243801d07ee) (w 0x9f4072825301d1 0x169a009c3f70002 0x24001800d0022 0x4c14485548013))) (q (q (w 0x8e42458489069a 0x439484030d6a 0x360ec801d07ee 0x1692008c1350389) (w 0x4e00e8017000e 0x19340eb81d101d9 0xfdc08683b10ee2 0x4c0014015803a)) (q (w 0x3c2d040138012 0x167a00cc009001f 0x444013c5a1060e 0xc640d984010806) (w 0x4c00c859903b2 0x166400a85748033 0x51200ac4b7001e 0xbfc03a83050396)))) (q (q (q (w 0xf0c14f811d02b2 0xeb41fd80270bd2 0xa841c48039026e 0x3423983610b3e) (w 0x5c00385990b42 0x25400a801d001e 0xc00480190126 0x2ec03540078026)) (q (w 0x741fb821101aa 0xc00383cd096e 0x392004c00909ae 0xb1c0fa84210f1e) (w 0x1afc3628695040e 0x7412b83f70002 0x3c06b8010801f 0x764006801b0136))) (q (q (w 0x1ecc1fb80010b32 0xc004801d04ae 0x66a001c0070026 0xd8419182e50e8a) (w 0xc2c040078706 0x167402085a68007 0x360df85a48013 0xa007c0170b7d)) (q (w 0x3341b240118162 0xc009c04f018e 0x4415e40158652 0x540014011803a) (w 0xd0414340038022 0xc037401180f6 0x66185800c802b 0x169200dc00300f9)))))) (q (q (q (q (q (w 0xf1a00ec0030062 0x12741fd830701fa 0x9e0018121003a 0x2a4197803b0d31) (w 0xc1c480b706c2 0xae00181c28053 0x15e4014c5e90051 0xd842e38059026e)) (q (w 0x152016c00300fa 0x12741d68307004e 0xc05b8121003a 0xa609b8028804f) (w 0x1672017c0b10b01 0x1682018c00300fa 0x740bb8027804e 0x484015859906c2))) (q (q (w 0xa42ba402b8006 0x9c014c2570d2e 0xfdc1b0802b0b4e 0x9e2d1802f0062) (w 0x48407380b702c9 0xf12015c003004e 0xcc418182450ee6 0x2dc001801d093a)) (q (w 0x4841ff802b05ea 0x6f200ec003004e 0xffc001801d00ca 0x1672013c0030242) (w 0xc0db4025804a 0xbe00181bc8057 0x7e2018c003016d 0xc0f340378006)))) (q (q (q (w 0x1160018300807b 0x242023c0030605 0xc18a40498006 0x13600181ea8097) (w 0x4f2027c003024d 0xc14d40518006 0x156001824880a7 0xcba02bc0030165)) (q (w 0xc15640598006 0x196001812080bf 0x68a033c003023d 0x13401540038006) (w 0x18c0e780448057 0x1b40b84045905a 0x1ae16687fe80d3 0x1b62d4861d0b79))) (q (q (w 0x1be2d7861d0b9d 0x171a007c00f0b79 0xdda038c5c5002e 0xca40094073803a) (w 0x1d62e2858b0027 0xcc03c8097009d 0x422019c03b0bd2 0x1e4067804f00fe)) (q (w 0xe0401d85e90066 0x15f2019c0f30092 0xfa027c033103e 0x43402781ff0cd6) (w 0xce01980e30afa 0xfe17c80f7008d 0x18c1e488110a61 0x10044098035074e))))) (q (q (q (q (w 0x1c8440681f30cca 0x194243870b01ba 0x742cd841f0ffa 0x3440348060806b) (w 0xd9c2f480570016 0x12401d838d006e 0xd42d280378706 0xfdc20f87710aea)) (q (w 0xc2c004801d002e 0xd606485a30432 0x2e4165801500b9 0xf5c128826104ea) (w 0x7c04b8023083a 0x84162824d0aea 0x17c2008299046a 0x30c1d683fb078a))) (q (q (w 0xfdc03280350b42 0x5606485a3003a 0xc84035804307a9 0x11420f81870556) (w 0x16942d087210322 0x542cc81050006 0x3242d1800907ee 0xc2c00e859b00ca)) (q (w 0x1cc01f85748007 0xe6c2cc81f7007a 0x11f41cc85a709ba 0x9c02884810eae) (w 0x16840a1806507fe 0xc15e85a3000a 0x19c0174003803a 0xaa005c0530016)))) (q (q (q (w 0x342d140158062 0x7608285a4801b 0xd8400a84690095 0x167200ac003009a) (w 0x167a00fc5810026 0xdc2ba40218006 0x6c2cd86730d92 0x12dc01083f10b4a)) (q (w 0x168c001801f0432 0x6c120859a803f 0x1f3c21381d303b6 0x15b432f81f30fc6) (w 0x7c00184870b3e 0x22c2cd401f8b46 0x6c01084030b42 0x167400f805b000a))) (q (q (w 0x7c00e8598803f 0x8e00f8598803b 0xfac20f832d0b59 0x73c42440278006) (w 0x8420186f10766 0x7c38581ff004e 0x1240054027803a 0x6c2dd400b809a)) (q (w 0x99c062401b80aa 0xe0c00580a10262 0x6c0f9841d08ee 0x8c01083f10806) (w 0x16b2005c01d004e 0x6e00185c90c3a 0x5d2011c08b00d9 0x6c3378347010e))))))) (q (q (q (q (w 0x7c00d84030046 0x1c02a806c8047 0x2c00d802300de 0x1e2ce801d003e) (w 0x684008400b8032 0x73c01885650aea 0x7ec32987e3068e 0xc2c2cf856d0cbe)) (q (w 0x127410c84df000e 0xc25b84790016 0xd0c00a85b88017 0xc003800b0b5a) (w 0x166400a81fa8023 0x1c185801107e2 0x1682005c5a30016 0x14003859f0fd2))) (q (q (w 0x163a003c0030016 0x2e00385850082 0x32004c0070011 0x262d180090616) (w 0x2c058801300e1 0xb2005c075000e 0xea40074011800e 0x2c00480210022)) (q (w 0xcc2e24009800e 0x242eb800b079a 0x2c40074009800e 0x841f380090002) (w 0xa2005c0070b02 0x2c00385a707ce 0x841f38001001e 0x62d180070012)))) (q (q (w 0x162003c0070b4d 0x15942ba83610072 0x16842cf80170062 0x1c020800d0002) (w 0x1a000c5a30006 0x262cd80010452 0x24000805b0049 0x167c11885a08017)) (q (w 0x400280090016 0x78c00340018006 0xc00085988007 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h36 h44 h56 h58 h59 h64 h78 h79 h91 h92 h100 h112 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719406 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1557,Z2753,(R u1 Z3 1)⟩,⟨(R Z403 u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3102 u92 92) u122 122),(R Z403 u80 80)⟩,⟨(R u79 Z761 79),Z2158,Z3427,(R u79 Z761 79)⟩,⟨(R u56 Z1191 56),(R u112 Z2414 112),(R (R Z3924 u27 27) u91 91),(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z68 65),Z1620,(R u56 Z2812 56),(R u65 Z68 65)⟩,⟨Z479,(R u101 Z1941 101),Z3178,Z479⟩,⟨(R u84 Z924 84),Z2222,Z3505,(R u84 Z924 84)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u112 (R Z2485 u80 80) 112),(R (R Z4058 u27 27) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z129 65),Z1729,(R (R (R u56 Z2880 56) u64 64) u184 184),(R u65 Z129 65)⟩,⟨(R (R Z533 u15 15) u27 27),(R u101 Z1996 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z533 u15 15) u27 27)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2299 u173 173),Z3632,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1458 21),Z2586,Z4125,(R u21 Z1458 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1808,(R u121 Z2940 121),(R u78 Z288 78)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u57 Z2076 57),Z3317,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1129,(R u112 (R u78 Z2368 78) 112),Z3757,Z1129⟩,⟨Z1527,Z2646,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u79 Z1582 79),(R u56 Z2767 56),(R u65 Z25 65)⟩,⟨(R u1 Z408 1),Z1905,(R u57 Z3111 57),(R u1 Z408 1)⟩,⟨(R (R u79 Z774 79) u80 80),(R Z2169 u122 122),Z3470,(R (R u79 Z774 79) u80 80)⟩,⟨(R u84 Z1214 84),(R u112 (R u79 Z2418 79) 112),Z3933,(R u84 Z1214 84)⟩⟩,⟨⟨Z87,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 Z2816 56),Z87⟩,⟨(R u78 Z491 78),(R u37 Z1961 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z491 78)⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R u112 Z2256 112),Z3521,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨Z1305,(R u57 Z2490 57),Z4068,Z1305⟩⟩,⟨⟨(R u36 Z159 36),Z1757,(R u57 Z2923 57),(R u36 Z159 36)⟩,⟨(R u79 Z543 79),Z2009,Z3261,(R u79 Z543 79)⟩,⟨(R u21 Z1078 21),Z2335,Z3663,(R u21 Z1078 21)⟩,⟨(R u85 Z1490 85),(R Z2592 u122 122),Z4145,(R u85 Z1490 85)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R (R Z1813 u97 97) u100 100),(R u121 Z2944 121),(R (R Z322 u5 5) u15 15)⟩,⟨(R (R Z616 u80 80) u92 92),(R u121 Z2100 121),Z3322,(R (R Z616 u80 80) u92 92)⟩,⟨(R u21 Z1140 21),(R u78 Z2373 78),Z3774,(R u21 Z1140 21)⟩,⟨(R u78 Z1536 78),(R u36 Z2650 36),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u79 Z1589 79),(R Z2778 u53 53),(R u1 Z38 1)⟩,⟨Z455,(R u37 Z1911 37),(R u121 Z3132 121),Z455⟩,⟨Z883,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3488,Z883⟩,⟨Z1222,Z2425,(R (R Z4034 u27 27) u91 91),Z1222⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1657 u80 80) u92 92),Z2851,(R u1 Z102 1)⟩,⟨(R u78 Z498 78),(R u37 Z1972 37),(R Z3207 u122 122),(R u78 Z498 78)⟩,⟨(R u84 Z972 84),(R u112 Z2268 112),Z3560,(R u84 Z972 84)⟩,⟨(R (R Z1313 u58 58) u154 154),Z2547,Z4076,(R (R Z1313 u58 58) u154 154)⟩⟩,⟨⟨Z178,Z1765,(R u57 Z2927 57),Z178⟩,⟨(R u79 Z556 79),(R u56 (R u36 Z2030 36) 56),(R u112 Z3293 112),(R u79 Z556 79)⟩,⟨(R u85 Z1103 85),(R (R Z2355 u14 14) u48 48),Z3670,(R u85 Z1103 85)⟩,⟨Z1501,(R (R Z2615 u59 59) u179 179),Z4152,Z1501⟩⟩,⟨⟨Z333,(R u36 Z1825 36),(R u121 Z3028 121),Z333⟩,⟨(R u79 (R u78 Z647 78) 79),Z2117,Z3328,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1157 85),Z2394,Z3866,(R u85 Z1157 85)⟩,⟨Z1541,(R u56 Z2658 56),Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1606,(R (R Z2802 u117 117) u120 120),(R u1 Z44 1)⟩,⟨Z469,(R u101 Z1937 101),(R u121 Z3144 121),Z469⟩,⟨(R (R Z906 u17 17) u20 20),Z2218,Z3496,(R (R Z906 u17 17) u20 20)⟩,⟨(R u57 Z1245 57),(R u112 Z2473 112),(R (R Z4050 u27 27) u91 91),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z116 65),(R u36 Z1724 36),(R u56 Z2862 56),(R u65 Z116 65)⟩,⟨Z509,(R u101 Z1985 101),Z3225,Z509⟩,⟨(R (R u84 Z1039 84) u92 92),(R u37 Z2281 37),Z3609,(R (R u84 Z1039 84) u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z2563 u58 58) u178 178),Z4116,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z247,(R u36 Z1774 36),(R u121 Z2936 121),Z247⟩,⟨Z576,Z2064,(R u112 Z3302 112),Z576⟩,⟨(R u85 Z1109 85),(R u78 Z2362 78),Z3747,(R u85 Z1109 85)⟩,⟨Z1513,Z2642,Z4167,Z1513⟩⟩,⟨⟨(R Z376 u136 136),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3052,(R Z376 u136 136)⟩,⟨(R (R u78 Z718 78) u80 80),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3412,(R (R u78 Z718 78) u80 80)⟩,⟨(R u85 Z1170 85),(R u112 Z2409 112),Z3908,(R u85 Z1170 85)⟩,⟨(R u78 Z1545 78),Z2675,(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1562,(R u56 Z2764 56),(R u1 Z5 1)⟩,⟨(R Z404 u80 80),(R u101 Z1889 101),(R (R Z3104 u92 92) u122 122),(R Z404 u80 80)⟩,⟨(R u79 Z764 79),(R Z2164 u122 122),Z3430,(R u79 Z764 79)⟩,⟨(R u56 Z1197 56),(R u112 (R u79 Z2415 79) 112),Z3925,(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u56 Z2813 56),(R u65 Z69 65)⟩,⟨(R Z480 u14 14),Z1958,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z480 u14 14)⟩,⟨(R u84 Z925 84),(R u112 Z2250 112),Z3506,(R u84 Z925 84)⟩,⟨Z1288,(R u112 (R Z2486 u80 80) 112),(R (R Z4062 u27 27) u91 91),Z1288⟩⟩,⟨⟨Z141,(R Z1737 u33 33),(R (R (R u56 Z2881 56) u64 64) u184 184),Z141⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 Z1997 101),Z3258,(R (R Z538 u15 15) u27 27)⟩,⟨(R u85 Z1066 85),(R u101 Z2304 101),Z3639,(R u85 Z1066 85)⟩,⟨(R u85 Z1475 85),(R Z2588 u122 122),Z4126,(R u85 Z1475 85)⟩⟩,⟨⟨(R u78 Z290 78),Z1809,(R u121 Z2941 121),(R u78 Z290 78)⟩,⟨(R (R Z612 u80 80) u92 92),(R u57 Z2080 57),Z3318,(R (R Z612 u80 80) u92 92)⟩,⟨(R u21 Z1130 21),(R u112 Z2369 112),Z3765,(R u21 Z1130 21)⟩,⟨(R u78 Z1529 78),Z2647,(R u78 Z1529 78),(R u78 Z1529 78)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1583,(R u56 Z2768 56),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u1 Z414 1),(R u37 Z1906 37),(R u57 Z3112 57),(R u1 Z414 1)⟩,⟨(R (R u79 Z775 79) u80 80),Z2170,Z3471,(R (R u79 Z775 79) u80 80)⟩,⟨Z1216,Z2420,Z3937,Z1216⟩⟩,⟨⟨Z88,(R (R Z1653 u80 80) u92 92),Z2824,Z88⟩,⟨(R u78 Z492 78),(R u37 Z1969 37),Z3186,(R u78 Z492 78)⟩,⟨(R (R (R Z958 u17 17) u20 20) u27 27),(R u112 Z2261 112),Z3522,(R (R (R Z958 u17 17) u20 20) u27 27)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4069,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z162 u20 20),Z1758,(R u57 Z2924 57),(R Z162 u20 20)⟩,⟨(R u79 Z545 79),Z2011,Z3262,(R u79 Z545 79)⟩,⟨(R u21 Z1080 21),Z2346,Z3665,(R u21 Z1080 21)⟩,⟨(R u85 Z1493 85),(R Z2593 u122 122),Z4146,(R u85 Z1493 85)⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R (R Z1814 u97 97) u100 100),(R (R u121 Z2945 121) u122 122),(R (R Z324 u5 5) u15 15)⟩,⟨(R (R Z617 u80 80) u92 92),(R u121 Z2102 121),Z3323,(R (R Z617 u80 80) u92 92)⟩,⟨(R u21 Z1142 21),(R u78 Z2374 78),Z3814,(R u21 Z1142 21)⟩,⟨(R u78 Z1538 78),(R u56 Z2652 56),(R u78 Z1538 78),(R u78 Z1538 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u79 Z1595 79),Z2796,(R u1 Z39 1)⟩,⟨Z459,(R u37 Z1913 37),(R u121 Z3137 121),Z459⟩,⟨Z901,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3489,Z901⟩,⟨(R u84 Z1225 84),(R u79 Z2427 79),Z4035,(R u84 Z1225 84)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1658 u80 80) u92 92),Z2852,(R u1 Z103 1)⟩,⟨(R u78 Z502 78),(R u37 Z1973 37),(R Z3209 u122 122),(R u78 Z502 78)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z2273 u100 100),Z3602,(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2551,Z4077,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u84 Z179 84),(R u36 Z1770 36),(R u57 Z2928 57),(R u84 Z179 84)⟩,⟨Z565,(R u112 Z2046 112),Z3294,Z565⟩,⟨(R u85 Z1104 85),(R u112 Z2356 112),Z3742,(R u85 Z1104 85)⟩,⟨Z1504,(R (R Z2616 u59 59) u179 179),Z4153,Z1504⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1831 36),(R u121 Z3036 121),(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z648 78) 79),Z2124,Z3352,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1159 85),Z2399,Z3868,(R u85 Z1159 85)⟩,⟨(R u78 Z1542 78),(R u56 (R u36 Z2659 36) 56),(R u78 Z1542 78),(R u78 Z1542 78)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1608,(R (R Z2803 u117 117) u120 120),(R u1 Z45 1)⟩,⟨Z473,(R u101 Z1938 101),(R u121 Z3150 121),Z473⟩,⟨(R u84 Z920 84),Z2219,Z3498,(R u84 Z920 84)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u112 Z2478 112),(R (R Z4054 u27 27) u91 91),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1726 36),(R u56 Z2863 56),(R u65 Z118 65)⟩,⟨Z512,(R u101 Z1986 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z512⟩,⟨(R (R u84 Z1040 84) u92 92),(R u37 Z2284 37),Z3610,(R (R u84 Z1040 84) u92 92)⟩,⟨(R Z1339 u122 122),(R (R Z2565 u58 58) u178 178),Z4117,(R Z1339 u122 122)⟩⟩,⟨⟨(R u78 Z284 78),(R u36 Z1775 36),(R u121 Z2937 121),(R u78 Z284 78)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u57 Z2067 57),(R u112 Z3306 112),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1110 85),(R u78 Z2365 78),Z3749,(R u85 Z1110 85)⟩,⟨Z1515,Z2643,Z1515,Z1515⟩⟩,⟨⟨(R Z379 u136 136),(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z3099 u122 122),(R Z379 u136 136)⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3420,(R (R u78 Z719 78) u80 80)⟩,⟨(R u85 Z1171 85),(R u112 Z2411 112),Z3910,(R u85 Z1171 85)⟩,⟨(R u78 Z1546 78),(R u84 Z2677 84),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1574 u15 15) u27 27),(R u56 Z2765 56),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z405 u80 80),(R u101 Z1895 101),Z3105,(R Z405 u80 80)⟩,⟨(R (R u79 Z772 79) u80 80),(R Z2166 u122 122),Z3447,(R (R u79 Z772 79) u80 80)⟩,⟨(R u56 Z1202 56),(R u112 Z2416 112),Z3930,(R u56 Z1202 56)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u56 Z2814 56),(R u65 Z70 65)⟩,⟨(R u78 Z486 78),(R u37 Z1959 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u78 Z486 78)⟩,⟨Z936,Z2252,Z3517,Z936⟩,⟨Z1293,(R u112 (R Z2487 u80 80) 112),(R (R Z4063 u27 27) u91 91),Z1293⟩⟩,⟨⟨(R u36 Z150 36),Z1755,(R (R (R u56 Z2884 56) u64 64) u184 184),(R u36 Z150 36)⟩,⟨(R u79 Z539 79),(R u101 Z1998 101),Z3259,(R u79 Z539 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2325,Z3641,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1481 85),(R Z2589 u122 122),Z4130,(R u85 Z1481 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1810,(R u121 Z2942 121),(R u78 Z293 78)⟩,⟨(R Z613 u80 80),(R u121 Z2093 121),Z3319,(R Z613 u80 80)⟩,⟨(R u21 Z1131 21),(R u112 (R u78 Z2370 78) 112),Z3769,(R u21 Z1131 21)⟩,⟨Z1530,(R u56 Z2648 56),Z1530,Z1530⟩⟩⟩,⟨⟨⟨Z35,(R u79 Z1587 79),(R u56 Z2769 56),Z35⟩,⟨(R u65 Z434 65),(R u37 Z1907 37),(R u57 Z3117 57),(R u65 Z434 65)⟩,⟨Z794,Z2188,Z3473,Z794⟩,⟨(R u84 Z1219 84),(R u79 Z2421 79),Z3938,(R u84 Z1219 84)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1655 u80 80) u92 92),Z2849,(R u1 Z90 1)⟩,⟨(R u78 Z496 78),(R u37 Z1970 37),(R Z3205 u122 122),(R u78 Z496 78)⟩,⟨(R (R (R Z960 u17 17) u20 20) u27 27),(R u112 Z2262 112),Z3524,(R (R (R Z960 u17 17) u20 20) u27 27)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2516 121),Z4071,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1760 u97 97) u100 100),(R u57 Z2925 57),(R u84 Z173 84)⟩,⟨Z547,(R u56 (R u36 Z2017 36) 56),Z3263,Z547⟩,⟨(R u21 Z1083 21),(R (R Z2351 u14 14) u48 48),Z3666,(R u21 Z1083 21)⟩,⟨Z1496,Z2594,Z4147,Z1496⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1819 36),(R u121 Z3026 121),(R u79 Z331 79)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u121 Z2106 121),Z3325,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1144 21),(R u78 Z2375 78),Z3823,(R u21 Z1144 21)⟩,⟨Z1539,(R u56 (R u36 Z2653 36) 56),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u79 Z1599 79),Z2797,(R u1 Z42 1)⟩,⟨Z462,(R u101 Z1932 101),(R u121 Z3138 121),Z462⟩,⟨Z903,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491,Z903⟩,⟨Z1235,(R u79 Z2428 79),Z4048,Z1235⟩⟩,⟨⟨(R u1 Z104 1),Z1712,(R (R Z2855 u117 117) u120 120),(R u1 Z104 1)⟩,⟨(R u78 Z503 78),(R u37 Z1974 37),(R Z3210 u122 122),(R u78 Z503 78)⟩,⟨(R (R u84 Z1037 84) u92 92),Z2276,Z3604,(R (R u84 Z1037 84) u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2560,Z4078,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u84 Z181 84),(R u36 Z1771 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u84 Z181 84)⟩,⟨Z566,(R u112 Z2052 112),(R u112 Z3296 112),Z566⟩,⟨(R u85 Z1106 85),(R u112 Z2358 112),Z3745,(R u85 Z1106 85)⟩,⟨Z1507,(R (R Z2619 u59 59) u179 179),Z4165,Z1507⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z3037 121),(R u79 Z335 79)⟩,⟨(R u78 Z651 78),Z2135,Z3385,(R u78 Z651 78)⟩,⟨(R u85 Z1168 85),(R (R Z2404 u15 15) u48 48),(R (R Z3902 u27 27) u91 91),(R u85 Z1168 85)⟩,⟨(R u78 Z1543 78),(R u36 Z2661 36),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1609,Z2806,(R u65 Z63 65)⟩,⟨Z474,(R u101 Z1939 101),Z3158,Z474⟩,⟨(R u84 Z922 84),Z2220,Z3500,(R u84 Z922 84)⟩,⟨(R u121 Z1268 121),(R u112 (R Z2483 u80 80) 112),(R (R Z4055 u27 27) u91 91),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z125 65),(R u36 Z1727 36),(R u56 Z2872 56),(R u65 Z125 65)⟩,⟨Z516,(R u101 Z1987 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z516⟩,⟨(R (R u84 Z1041 84) u92 92),(R u37 Z2287 37),Z3612,(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z2567 u58 58) u178 178),Z4121,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z285,Z1782,(R u121 Z2938 121),Z285⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u57 Z2070 57),(R u112 Z3309 112),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1111 85),(R u112 Z2366 112),Z3752,(R u85 Z1111 85)⟩,⟨Z1518,Z2644,Z1518,Z1518⟩⟩,⟨⟨(R Z400 u80 80),(R u37 Z1873 37),(R (R Z3100 u92 92) u122 122),(R Z400 u80 80)⟩,⟨(R (R u78 Z720 78) u80 80),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3422,(R (R u78 Z720 78) u80 80)⟩,⟨Z1180,(R u112 (R u79 Z2412 79) 112),Z3915,Z1180⟩,⟨Z1548,(R u84 Z2682 84),Z1548,Z1548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1579 u15 15) u27 27),(R u56 Z2766 56),(R u65 Z19 65)⟩,⟨Z406,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3106 57),Z406⟩,⟨(R (R u79 Z773 79) u80 80),(R Z2168 u122 122),Z3469,(R (R u79 Z773 79) u80 80)⟩,⟨(R u84 Z1213 84),(R u112 (R u79 Z2417 79) 112),Z3932,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2815 56),(R u65 Z71 65)⟩,⟨Z488,(R u37 Z1960 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z488⟩,⟨Z955,(R u112 Z2255 112),Z3519,Z955⟩,⟨Z1294,Z2488,(R (R Z4064 u27 27) u91 91),Z1294⟩⟩,⟨⟨(R u36 Z156 36),Z1756,(R (R (R u56 Z2885 56) u64 64) u184 184),(R u36 Z156 36)⟩,⟨Z542,(R u101 Z2000 101),Z3260,Z542⟩,⟨(R u21 Z1077 21),Z2329,Z3661,(R u21 Z1077 21)⟩,⟨(R u85 Z1487 85),(R Z2591 u122 122),Z4132,(R u85 Z1487 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1811,(R u121 Z2943 121),(R Z296 u69 69)⟩,⟨(R (R Z614 u80 80) u92 92),(R u121 Z2096 121),Z3321,(R (R Z614 u80 80) u92 92)⟩,⟨(R u21 Z1133 21),(R u112 (R u78 Z2371 78) 112),Z3773,(R u21 Z1133 21)⟩,⟨(R u78 Z1532 78),Z2649,(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1588,Z2770,(R u1 Z37 1)⟩,⟨(R u65 Z449 65),(R u37 Z1910 37),(R u57 Z3118 57),(R u65 Z449 65)⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3475,(R (R (R Z801 u14 14) u15 15) u48 48)⟩,⟨(R u84 Z1220 84),(R u79 Z2424 79),Z3939,(R u84 Z1220 84)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1656 u80 80),Z2850,(R u1 Z92 1)⟩,⟨(R u78 Z497 78),(R u37 Z1971 37),(R Z3206 u122 122),(R u78 Z497 78)⟩,⟨(R u84 Z969 84),Z2265,Z3525,(R u84 Z969 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2541,Z4072,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1761 u97 97) u100 100),(R u57 Z2926 57),(R u84 Z175 84)⟩,⟨(R u79 Z551 79),(R u56 (R u36 Z2023 36) 56),Z3291,(R u79 Z551 79)⟩,⟨(R u21 Z1085 21),(R (R Z2353 u14 14) u48 48),Z3668,(R u21 Z1085 21)⟩,⟨Z1500,Z2606,Z4151,Z1500⟩⟩,⟨⟨Z332,(R u36 Z1822 36),(R u121 Z3027 121),Z332⟩,⟨(R u79 (R u78 Z645 78) 79),(R u121 Z2109 121),Z3327,(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1154 u151 151),Z2382,Z3854,(R Z1154 u151 151)⟩,⟨(R u78 Z1540 78),(R u36 Z2655 36),(R u78 Z1540 78),(R u78 Z1540 78)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1601 u91 91),Z2798,(R u1 Z43 1)⟩,⟨Z463,(R u101 Z1934 101),(R u121 Z3143 121),Z463⟩,⟨(R (R Z904 u17 17) u20 20),Z2217,Z3495,(R (R Z904 u17 17) u20 20)⟩,⟨(R u57 Z1242 57),(R u112 Z2472 112),Z4049,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z113 u131 131),(R u36 Z1723 36),(R (R Z2856 u117 117) u120 120),(R Z113 u131 131)⟩,⟨(R u78 Z504 78),(R Z1983 u167 167),Z3211,(R u78 Z504 78)⟩,⟨(R u84 Z1038 84),(R u37 Z2278 37),Z3608,(R u84 Z1038 84)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2562 u58 58) u178 178),Z4114,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u84 Z184 84),(R u36 Z1773 36),(R u121 Z2935 121),(R u84 Z184 84)⟩,⟨Z567,(R (R Z2060 u100 100) u120 120),(R u112 Z3300 112),Z567⟩,⟨(R u85 Z1107 85),(R u112 (R u78 Z2359 78) 112),Z3746,(R u85 Z1107 85)⟩,⟨Z1511,Z2641,Z4166,Z1511⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z3039 121),(R u79 Z343 79)⟩,⟨(R u78 Z714 78),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3390,(R u78 Z714 78)⟩,⟨(R u85 Z1169 85),(R (R Z2406 u15 15) u48 48),Z3907,(R u85 Z1169 85)⟩,⟨Z1544,(R u56 (R u36 Z2664 36) 56),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1614,(R u56 Z2811 56),(R u65 Z65 65)⟩,⟨Z475,(R u101 Z1940 101),Z3166,Z475⟩,⟨(R u84 Z923 84),Z2221,Z3501,(R u84 Z923 84)⟩,⟨(R u121 Z1271 121),(R u112 (R Z2484 u80 80) 112),(R (R Z4057 u27 27) u91 91),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z1728 36),(R u56 Z2875 56),(R u65 Z127 65)⟩,⟨Z521,(R u101 Z1995 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z521⟩,⟨(R u21 Z1044 21),(R u37 Z2290 37),Z3613,(R u21 Z1044 21)⟩,⟨(R u21 Z1449 21),Z2579,Z4123,(R u21 Z1449 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1785,(R u121 Z2939 121),(R u78 Z287 78)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u57 Z2074 57),(R Z3312 u120 120),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1112 85),(R u112 Z2367 112),Z3756,(R u85 Z1112 85)⟩,⟨(R Z1524 u14 14),Z2645,(R Z1524 u14 14),(R Z1524 u14 14)⟩⟩,⟨⟨(R Z401 u80 80),(R u37 Z1879 37),(R (R Z3101 u92 92) u122 122),(R Z401 u80 80)⟩,⟨(R (R u78 Z723 78) u80 80),Z2145,Z3425,(R (R u78 Z723 78) u80 80)⟩,⟨Z1182,(R u112 Z2413 112),Z3917,Z1182⟩,⟨Z1553,(R u84 Z2688 84),Z1553,Z1553⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
