import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2536143 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288703013) (lf 972894631594852500) (lf 3211529)) (node (lf 1207006484530044932) (lf 1368215) (lf 15101321435) (lf 3342687)) (node (lf 1237015) (lf 581699) (lf 130857387704486) (lf 16912810108)) (node (lf 1318945) (lf 6241755205) (lf 1859763) (lf 136354743648356))) (node (node (lf 4630618117) (lf 1433647) (lf 999917878962176198) (lf 3326241)) (node (lf 13892706439) (lf 12953395353) (lf 53332690051153) (lf 116557896908816)) (node (lf 1237127) (lf 13758931077) (lf 2056427) (lf 123158187999296)) (node (lf 15101075617) (lf 7449862223) (lf 8389615707) (lf 15101075617))) (node (node (lf 2617319431) (lf 4362477615) (lf 14564368537) (lf 3326251)) (node (lf 1543675923) (lf 35738221977645) (lf 6913040483) (lf 117657945423896)) (node (lf 155035032051730) (lf 15503909063) (lf 1957999) (lf 15436636262)) (node (lf 125906229436549) (lf 53331750395921) (lf 68726725247036) (lf 125906229436549))) (node (node (lf 13745036271621) (lf 1482931) (lf 53332555817045) (lf 3211591)) (node (lf 10182836929063844724740) (lf 16980091061) (lf 1099008066820260004) (lf 15435874339)) (node (lf 846764701211852940) (lf 118761216049288) (lf 59380607877168) (lf 123159664394326)) (node (lf 15503515783) (lf 6107619411) (lf 17249018081) (lf 15503515783)))) (node (node (node (lf 548883) (lf 7315234853) (lf 1098997070629994644) (lf 3244301)) (node (lf 11611021453) (lf 1482921) (lf 15101321431) (lf 3285391)) (node (lf 1252047976952643590) (lf 1630403) (lf 7047274597) (lf 116560312827956)) (node (lf 53330676293649) (lf 15906513101) (lf 16712114405) (lf 136354877866086))) (node (node (lf 2508919334607006007301) (lf 4228243495) (lf 999917328870719638) (lf 3309861)) (node (lf 1771031555610981269512) (lf 4228358203) (lf 53332622934096) (lf 126453501706256)) (node (lf 1253401) (lf 125908377247941) (lf 7315693613) (lf 15772155968)) (node (lf 811043) (lf 16040730831) (lf 16980599003) (lf 811043))) (node (node (lf 4765048839) (lf 3288702993) (lf 9150593986187843240088) (lf 3309875)) (node (lf 14161207443) (lf 11658900736126696767532) (lf 1876069) (lf 10201423896)) (node (lf 1794203) (lf 127007486173319) (lf 16040911023) (lf 16643981379)) (node (lf 1026919682631049348) (lf 15101206735) (lf 1139548161054703804) (lf 1026919682631049348))) (node (node (lf 9731907719) (lf 1466515) (lf 68725987057749) (lf 3195211)) (node (lf 117108257235091) (lf 1581121) (lf 1099008066820014244) (lf 12080971828)) (node (lf 103364428988556) (lf 876623) (lf 811091) (lf 15772336214)) (node (lf 11342766217) (lf 14295916691) (lf 1157563659344150720) (lf 11342766217)))) (node (node (node (lf 1597575) (lf 11879686285) (lf 47834326425623) (lf 3277077)) (node (lf 13758734477) (lf 1581209) (lf 14967070935) (lf 3277179)) (node (lf 10268893319) (lf 55531042086981) (lf 1925227) (lf 126455917625396)) (node (lf 1581217) (lf 1062963875027648652) (lf 16980549813) (lf 16912449643))) (node (node (lf 11074117765) (lf 4058562945784431820814) (lf 119311441764505) (lf 3227943)) (node (lf 97316511015053) (lf 8254906427) (lf 141302345441489) (lf 138548129792016)) (node (lf 17593863946260) (lf 1630279) (lf 68726792429613) (lf 14228676692)) (node (lf 10773132750418740527108) (lf 16040845519) (lf 16846119099) (lf 10773132750418740527108))) (node (node (lf 11208351879) (lf 106114751783057) (lf 6376087635) (lf 3277119)) (node (lf 1220629) (lf 12685107381) (lf 59930162274341) (lf 1376291)) (node (lf 10805797013) (lf 14564335815) (lf 7449976913) (lf 117661971955796)) (node (lf 11745435815) (lf 14027432081) (lf 140754267521246) (lf 11745435815))) (node (node (lf 92918464454789) (lf 33538661720085) (lf 12839492374438441861196) (lf 3342667)) (node (lf 10268876933) (lf 35738289143840) (lf 61029808136231) (lf 14228455508)) (node (lf 10403111055) (lf 1794253) (lf 2056437) (lf 126458870415456)) (node (lf 876591) (lf 8043744303020015894674) (lf 3227907) (lf 876591)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 47834259308566) (lf 3293463)) (node (lf 9731956871) (lf 2039961) (lf 14967038159) (lf 11275468816)) (node (lf 14429659287) (lf 11953868503918561476612) (lf 1007723) (lf 12885450816)) (node (lf 10805780625) (lf 7449747535) (lf 9298276040562678857908) (lf 10805780625))) (node (node (lf 13221798021) (lf 16040452263) (lf 14564384921) (lf 3195179)) (node (lf 7674638256168252850316) (lf 1548349) (lf 1153045214564843680) (lf 105563317338136)) (node (lf 10268876937) (lf 12027736546106338197510) (lf 130307497500845) (lf 15033983072)) (node (lf 125906229469349) (lf 1712209) (lf 68726792364093) (lf 125906229469349))) (node (node (lf 13356032135) (lf 1466419) (lf 14967070931) (lf 3227973)) (node (lf 29138736029701) (lf 139101174472877) (lf 486445941139210276) (lf 1597475)) (node (lf 12684845197) (lf 972891882010476680) (lf 60480388137040) (lf 14227955796)) (node (lf 127004935774343) (lf 1728595) (lf 16779165918) (lf 127004935774343))) (node (node (lf 10268844169) (lf 32988905898004) (lf 53332690001999) (lf 3277149)) (node (lf 12147925125) (lf 141300197728433) (lf 495453140528185382) (lf 15436415078)) (node (lf 122056529363094) (lf 1679437) (lf 2056419) (lf 138553498501216)) (node (lf 1532077) (lf 50583239802900) (lf 3318163) (lf 1532077))))) (node (node (node (node (lf 155653) (lf 4094042157) (lf 1098997070630109332) (lf 3293449)) (node (lf 9731940485) (lf 12013854871) (lf 15101321435) (lf 3162467)) (node (lf 47830433718291) (lf 680003) (lf 127008761233574) (lf 105565196386356)) (node (lf 35736342700049) (lf 7315497029) (lf 1728691) (lf 138553766936676))) (node (node (lf 2483200005) (lf 3288719399) (lf 999917878962176150) (lf 3178789)) (node (lf 927837190414786694) (lf 16711688361) (lf 53332690051105) (lf 117657408552976)) (node (lf 14429642887) (lf 15369674949) (lf 1941613) (lf 125357211287616)) (node (lf 303139) (lf 6375989263) (lf 8389615675) (lf 303139))) (node (node (lf 4764803079) (lf 3288719377) (lf 16711950553) (lf 3178801)) (node (lf 3422724115) (lf 68723839311925) (lf 106993846205060452603936802) (lf 123155503644696)) (node (lf 155037179789339) (lf 14430036103) (lf 7449927759) (lf 876611)) (node (lf 810742502202318980) (lf 5436448785) (lf 1153060609606975724) (lf 810742502202318980))) (node (node (lf 1188959098322862084) (lf 12550840499) (lf 68725987057755) (lf 3227975)) (node (lf 10182981044251920580612) (lf 16980091053) (lf 1062975421309026468) (lf 1925155)) (node (lf 87971266199692) (lf 647245) (lf 1007715) (lf 125358687682646)) (node (lf 1035923583082487942) (lf 5839151123) (lf 17249018049) (lf 1035923583082487942)))) (node (node (node (lf 9518817198302440767492) (lf 7315365933) (lf 1761367) (lf 3260685)) (node (lf 13758505101) (lf 1482905) (lf 15101321423) (lf 3252619)) (node (lf 10268893331) (lf 1728707) (lf 66527500755045) (lf 117659824472116)) (node (lf 1297089473536073744) (lf 14027432077) (lf 16712114389) (lf 138553901154406))) (node (node (lf 9463472261) (lf 7449468967) (lf 123709622509781) (lf 3326245)) (node (lf 2951623176328392572936) (lf 4094124059) (lf 53332622934048) (lf 9664552976)) (node (lf 18143619768341) (lf 117111747289221) (lf 8389501005) (lf 136352327729216)) (node (lf 1351717) (lf 14966972615) (lf 16980598971) (lf 1351717))) (node (node (lf 10134560903) (lf 4362477585) (lf 1794139) (lf 3326259)) (node (lf 12013756563) (lf 11658900734477227950124) (lf 59930162520133) (lf 15771828248)) (node (lf 14698111123) (lf 127008023044231) (lf 131407143362735) (lf 16644595832)) (node (lf 1368103) (lf 14027448465) (lf 1153060609204256956) (lf 1368103))) (node (node (lf 10268778631) (lf 12550824083) (lf 68725987057741) (lf 3244363)) (node (lf 12147925139) (lf 35738356260897) (lf 1892455) (lf 12886278208)) (node (lf 103364831641740) (lf 745539) (lf 811059) (lf 136353804124246)) (node (lf 792726454291169416) (lf 14698602707) (lf 3162371) (lf 792726454291169416)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 52232641372183) (lf 3326229)) (node (lf 918828891648401540) (lf 2040001) (lf 14967070935) (lf 3342715)) (node (lf 1253527) (lf 55530505150469) (lf 893035) (lf 12080472116)) (node (lf 1843361) (lf 1695823) (lf 16443547861) (lf 16913358972))) (node (node (lf 13221601413) (lf 11879702671) (lf 15101272279) (lf 3309863)) (node (lf 6493974569610265067656) (lf 12685107379) (lf 1153045214564909264) (lf 10200834072)) (node (lf 13745371906056) (lf 56630687948871) (lf 110016824868412175078228012) (lf 14362001475)) (node (lf 10773348923200854310916) (lf 14966972559) (lf 2072701) (lf 10773348923200854310916))) (node (node (lf 13355835527) (lf 97318390276241) (lf 8255168603) (lf 3326271)) (node (lf 29138736029715) (lf 139100906021045) (lf 486445941139456068) (lf 12080021539)) (node (lf 10805797005) (lf 14564253833) (lf 7449976881) (lf 123159530176596)) (node (lf 127005338443943) (lf 123709085556881) (lf 17181917422) (lf 127005338443943))) (node (node (lf 9731907717) (lf 32988906012708) (lf 12839492372788973043788) (lf 3178833)) (node (lf 12147957909) (lf 292768064666468384) (lf 495453140528414790) (lf 14362673238)) (node (lf 14966546575) (lf 1695939) (lf 2007267) (lf 15033262176)) (node (lf 876603) (lf 1744981) (lf 3252619) (lf 876603)))) (node (node (node (lf 2483101701) (lf 15906349229) (lf 51682885550102) (lf 3244315)) (node (lf 11745239183) (lf 12953493673) (lf 1827031) (lf 98965710602256)) (node (lf 1237139) (lf 11953940561512599404548) (lf 1941739) (lf 13087801408)) (node (lf 15100813465) (lf 6375989319) (lf 2039929) (lf 15100813465))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 15101272277) (lf 3244331)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 9445746397715736690848) (lf 10201096216)) (node (lf 14563877013) (lf 14430101703) (lf 139104127393965) (lf 15301640259)) (node (lf 125905424130181) (lf 6510223439) (lf 68727664902236) (lf 125905424130181))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 14967070875) (lf 3260741)) (node (lf 46730922074117) (lf 16980123837) (lf 130307497681061) (lf 14227767331)) (node (lf 10805747853) (lf 114362498449544) (lf 60480388137008) (lf 15772319828)) (node (lf 11745419399) (lf 5839167571) (lf 17249050873) (lf 11745419399))) (node (node (lf 11342585993) (lf 99517816152213) (lf 1576312652513886286) (lf 3342685)) (node (lf 14295408773) (lf 1153027620096835744) (lf 495452590436827174) (lf 1376363)) (node (lf 122056529363086) (lf 5436448837) (lf 2056403) (lf 126459138850916)) (node (lf 1532079) (lf 46734747664404) (lf 3326211) (lf 1532079))))) (node (node (node (node (lf 155655) (lf 7315267629) (lf 9002984002601856041108) (lf 3326217)) (node (lf 95117487743109) (lf 11946737814) (lf 123710025162959) (lf 3309923)) (node (lf 47830433718279) (lf 811075) (lf 130857387475110) (lf 12080144436)) (node (lf 53328528744465) (lf 7315628109) (lf 1126034062429536434) (lf 15435915366))) (node (node (lf 4630683653) (lf 4228259887) (lf 972895731106496662) (lf 3195173)) (node (lf 1187857) (lf 1116998272785121432) (lf 53332689952801) (lf 123154966773776)) (node (lf 1761431) (lf 14295801989) (lf 8389501029) (lf 126456722931776)) (node (lf 319523) (lf 14027448519) (lf 13946297033705294348346) (lf 319523))) (node (node (lf 2617434119) (lf 35737416605713) (lf 15101272217) (lf 3211569)) (node (lf 3025491222364862709779) (lf 68723839311917) (lf 15504023779) (lf 125354526933016)) (node (lf 1269907) (lf 15503777927) (lf 7449927727) (lf 1925187)) (node (lf 1026915284316102788) (lf 6510223377) (lf 1153060609606975676) (lf 1026915284316102788))) (node (node (lf 84122371432583) (lf 12148170899) (lf 68725718605909) (lf 3342663)) (node (lf 10182981059645083369476) (lf 9298023808194401697964) (lf 1099004218327990436) (lf 16643981347)) (node (lf 103364831690900) (lf 745549) (lf 1007699) (lf 126458199326806)) (node (lf 11342766245) (lf 14430150867) (lf 17248821441) (lf 11342766245)))) (node (node (node (lf 1106053) (lf 11879686309) (lf 52232641470535) (lf 3211535)) (node (lf 11610988677) (lf 2039989) (lf 15101321423) (lf 3187075)) (node (lf 10268893331) (lf 1859779) (lf 8121032807) (lf 123157382692916)) (node (lf 1319065) (lf 15906480325) (lf 16980549861) (lf 16643981419))) (node (node (lf 11074084997) (lf 4228243471) (lf 14564384981) (lf 3162407)) (node (lf 2951695233922430500872) (lf 8254890043) (lf 53332622835744) (lf 15771762704)) (node (lf 13745439023113) (lf 125908377182341) (lf 8389500973) (lf 138551351017536)) (node (lf 55528894341157) (lf 16040714439) (lf 2056411) (lf 55528894341157))) (node (node (lf 11208302727) (lf 11215908654132681342992) (lf 6376104027) (lf 3277117)) (node (lf 14161240211) (lf 12953559227) (lf 55531981545509) (lf 136349643374616)) (node (lf 14698373275) (lf 8486466157489704943750) (lf 16040714415) (lf 16912449603)) (node (lf 1324083581831888902) (lf 123709085573265) (lf 17249034479) (lf 1324083581831888902))) (node (node (lf 11342520455) (lf 1482805) (lf 68725718556749) (lf 3260747)) (node (lf 14295408787) (lf 35738221944865) (lf 61029808365607) (lf 1376323)) (node (lf 14966595739) (lf 12175328519692063703106) (lf 679987) (lf 138552827412566)) (node (lf 483373) (lf 14430134419) (lf 3187075) (lf 483373)))) (node (node (node (lf 106662426886276) (lf 12684992677) (lf 51682885648454) (lf 3211543)) (node (lf 1171471) (lf 1384601) (lf 1827035) (lf 83572547584016)) (node (lf 14429659287) (lf 55531042021381) (lf 909419) (lf 136351522422836)) (node (lf 15100813457) (lf 5436465223) (lf 16443547829) (lf 138555109113976))) (node (node (lf 11074183301) (lf 16040468655) (lf 123709622509721) (lf 3326247)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 1013431976446263456) (lf 11275534360)) (node (lf 17593863946248) (lf 56630687883271) (lf 139104127590605) (lf 14362894422)) (node (lf 95119098552453) (lf 16040714383) (lf 68727732019261) (lf 95119098552453))) (node (node (lf 11208417415) (lf 106114751766673) (lf 6376087579) (lf 3350935)) (node (lf 46730922074131) (lf 16980091067) (lf 486445941139456036) (lf 12885426211)) (node (lf 12684894363) (lf 14027366537) (lf 7449747505) (lf 125358553464916)) (node (lf 11342766215) (lf 15101206673) (lf 17181917406) (lf 11342766215))) (node (node (lf 10268778629) (lf 32988906012692) (lf 1826911) (lf 3293521)) (node (lf 14295441557) (lf 35738289045536) (lf 495453140528414758) (lf 15033761888)) (node (lf 87971266216078) (lf 1794243) (lf 2007251) (lf 15772418144)) (node (lf 10994736881380318609442) (lf 51132995510293) (lf 3260675) (lf 10994736881380318609442)))) (node (node (node (lf 4630585349) (lf 15906218125) (lf 119311441748167) (lf 3277083)) (node (lf 13892722831) (lf 12953493657) (lf 1827023) (lf 105562780467216)) (node (lf 14429642899) (lf 14295867589) (lf 1958123) (lf 116561118134336)) (node (lf 12953329809) (lf 7449731143) (lf 140754200461528) (lf 12953329809))) (node (node (lf 1105927) (lf 1071953480082833550) (lf 136904298930389) (lf 3260715)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 1153045214162190496) (lf 13087473688)) (node (lf 7969714099905612644488) (lf 15503843527) (lf 1067481769849749676) (lf 15302418532)) (node (lf 99517413499013) (lf 53331750412305) (lf 68727664902204) (lf 99517413499013))) (node (node (lf 1122313) (lf 3557187603) (lf 14698569883) (lf 3293509)) (node (lf 46732801155093) (lf 12685058221) (lf 130307497435301) (lf 15033172003)) (node (lf 12684894357) (lf 118760544960648) (lf 60480387940400) (lf 136353669906516)) (node (lf 15503581351) (lf 6107603027) (lf 17249050849) (lf 15503581351))) (node (node (lf 11342651529) (lf 12685058213) (lf 1576312102422495310) (lf 3211615)) (node (lf 14295670933) (lf 1597507) (lf 131407143297191) (lf 1925288)) (node (lf 122056529330318) (lf 6241787981) (lf 2056371) (lf 15301697636)) (node (lf 128655344124076) (lf 50583239688212) (lf 3350935) (lf 128655344124076))))) (node (node (node (node (lf 548871) (lf 4094009381) (lf 1098995421161226388) (lf 3178765)) (node (lf 112709673787525) (lf 1581237) (lf 15101321431) (lf 3309933)) (node (lf 1252013892092182534) (lf 1614019) (lf 1071983720075411622) (lf 13087703092)) (node (lf 53330676293657) (lf 14027432133) (lf 16980582645) (lf 15772467302))) (node (node (lf 4630814725) (lf 7449485359) (lf 999917878962077846) (lf 3227941)) (node (lf 44533509398537) (lf 1531963) (lf 53332555735073) (lf 125353990062096)) (node (lf 14429642887) (lf 15369543813) (lf 7315693645) (lf 12885778496)) (node (lf 417827) (lf 14966989007) (lf 2072827) (lf 417827))) (node (node (lf 4764917767) (lf 4362477613) (lf 16711884953) (lf 3277107)) (node (lf 10134659219) (lf 68723570810925) (lf 1053968771944571074) (lf 126454038577176)) (node (lf 1532059) (lf 118211393151111) (lf 16040911055) (lf 1597547)) (node (lf 1026919682362613892) (lf 12396644407632502292496) (lf 1153060609606910140) (lf 1026919682362613892))) (node (node (lf 92918464454791) (lf 1532083) (lf 53332555767885) (lf 3162443)) (node (lf 10268876947) (lf 174826577149998) (lf 9003074083391570215076) (lf 16912449571)) (node (lf 103364831690892) (lf 745551) (lf 1007667) (lf 14362173526)) (node (lf 11879653543) (lf 14698586323) (lf 141304224751841) (lf 11879653543)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 52232641470487) (lf 3178773)) (node (lf 13758472325) (lf 1581225) (lf 1843423) (lf 3219847)) (node (lf 118207768879251) (lf 1613893) (lf 8121032805) (lf 125356405981236)) (node (lf 1319057) (lf 15906480269) (lf 16980549845) (lf 16644923512))) (node (node (lf 13221568645) (lf 7449600047) (lf 136903762043093) (lf 3211559)) (node (lf 2951695242168969052168) (lf 4228341811) (lf 53332488618016) (lf 136349106503696)) (node (lf 18143619768329) (lf 8412670172895966150788) (lf 68726792429645) (lf 14227767363)) (node (lf 55528894275589) (lf 13893165199) (lf 2056379) (lf 55528894275589))) (node (node (lf 13355786375) (lf 97318524493969) (lf 8255152219) (lf 3326269)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 57731139018789) (lf 138548666662936)) (node (lf 12550627475) (lf 14564253893) (lf 1076488969238724782) (lf 16913031292)) (node (lf 1324114368157466630) (lf 15101206733) (lf 17248936159) (lf 1324114368157466630))) (node (node (lf 84122371432581) (lf 33538661834789) (lf 12839366271999406669900) (lf 3293515)) (node (lf 117110136283283) (lf 35738289143856) (lf 56631493189671) (lf 1597608)) (node (lf 10805764239) (lf 1679555) (lf 67076786634802) (lf 125359358771296)) (node (lf 483375) (lf 14698569875) (lf 3195139) (lf 483375)))) (node (node (node (lf 1089541) (lf 11611185293) (lf 51682885648406) (lf 3277079)) (node (lf 1216014783430647814) (lf 2039977) (lf 14967038159) (lf 9663963152)) (node (lf 10268893319) (lf 11953940565911115702338) (lf 876643) (lf 138550545711156)) (node (lf 15101075617) (lf 6376005711) (lf 16443416757) (lf 15101075617))) (node (node (lf 13221666949) (lf 11745419407) (lf 16711885015) (lf 3162411)) (node (lf 7674638247921714299016) (lf 1126003273486450842) (lf 1153045214564909216) (lf 98966247473176)) (node (lf 17593863929864) (lf 12027664488512300269574) (lf 139104127590573) (lf 15033172035)) (node (lf 125905692598437) (lf 8781650092566125265038) (lf 68727731888189) (lf 125905692598437))) (node (node (lf 13355901063) (lf 864788446912544936) (lf 4501428942933745877018) (lf 3178821)) (node (lf 46732801122323) (lf 12953559213) (lf 468429893160960036) (lf 548899)) (node (lf 10403094669) (lf 118761216065732) (lf 7315529777) (lf 126458065109076)) (node (lf 15503532199) (lf 1008921229322190992) (lf 17181819102) (lf 15503532199))) (node (node (lf 11342520453) (lf 29140413874196) (lf 53332690034775) (lf 3178845)) (node (lf 117108257235077) (lf 35738154827808) (lf 468430992672604198) (lf 15302197348)) (node (lf 999887088542466190) (lf 1053962173398220994) (lf 2007219) (lf 136354475212896)) (node (lf 1433773) (lf 50583239802948) (lf 3293443) (lf 1433773)))) (node (node (node (lf 1409392645) (lf 8707709976289488437388) (lf 122609976533143) (lf 3293467)) (node (lf 11745222791) (lf 12148088985) (lf 1843297) (lf 13087408144)) (node (lf 14429642899) (lf 15369609413) (lf 1925347) (lf 117660629778496)) (node (lf 15100813457) (lf 5302181903) (lf 2056315) (lf 15100813457))) (node (node (lf 1543577607) (lf 1450033) (lf 16711885013) (lf 3309867)) (node (lf 1204243) (lf 68723570860085) (lf 1859683) (lf 116558433779736)) (node (lf 1269787) (lf 13893165191) (lf 1135037413930401964) (lf 15435874371)) (node (lf 125906229502117) (lf 6510223437) (lf 68727664771132) (lf 125906229502117))) (node (node (lf 13745036271623) (lf 11289668610479358230546) (lf 1126021967331868826) (lf 3342661)) (node (lf 46732801122309) (lf 139100905971885) (lf 1099008066820260036) (lf 15301640227)) (node (lf 12684796045) (lf 118761216065672) (lf 60480119504944) (lf 138552693194836)) (node (lf 127005338427527) (lf 5704933395) (lf 17249050817) (lf 127005338427527))) (node (node (lf 1207006484530069517) (lf 9002857884217955877012) (lf 123710025195735) (lf 3318163)) (node (lf 117110136283269) (lf 565315) (lf 130857387704518) (lf 16644374648)) (node (lf 122056126677134) (lf 7315529805) (lf 1859795) (lf 15772450916)) (node (lf 1417261) (lf 1098997070630109380) (lf 3178761) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10522d2c5190b49 0x17223cbc33308f2 0xf6c20b47998572 0x16ec2b283f68f37) (w 0x172c2b885c68f3b 0x172e06e82748b8f 0x138e271857309d1 0x17ac2f686230365)) (q (w 0x8ec05144e98016 0x1e862c085008f3f 0x1e8e246848306ed 0x523d2c56d082d) (w 0xffc201803701da 0x10242ba84008f4f 0x10262bd84028803 0x170a3d4c58f0b86))) (q (q (w 0x1eb62c787ab8b4e 0x108a3d7c3db07f1 0x44400a47b1822a 0xcec21347b38216) (w 0x176c3d547b5890a 0xa7437547ab8b0e 0x1304279429d853e 0x169c2ef85c48f6f)) (q (w 0x178c2ed872c8f73 0x1eee34786688bc7 0x16723dec5a70b89 0x179425b47bf8b16) (w 0x157a3e0c197091e 0xd0c02d47c38a1a 0x1e542ef872a8f8b 0xa5437545e38bc6)))) (q (q (q (w 0xa3c35c47c78522 0x1f2e3e387c98d6a 0x10923e6c3410a05 0x122421147cf8682) (w 0x1f4e18e83fe8fa3 0x109a3eac3db07f5 0x1f6624d87d78686 0x41a3edc5dd0f79)) (q (w 0x6340ba46158c2a 0x1f7e18e84008fbb 0x12b23f0c5230b91 0x25e11680970746) (w 0x7f22fcc5f90c31 0x163c3ae46198432 0xa8437447e38b0e 0x1c2214ec29d0e06))) (q (q (w 0x19ba150c5910b1e 0x7d41b6863f0cfe 0x1f9e15c85c48fcb 0x19060fa85fd0c81) (w 0x17123f4c1d500b5 0x1ec23f5c2e10b22 0x63409e47b18936 0x3cc07a87088fdb)) (q (w 0x1fc62c784028fdf 0x1fce14582950dd1 0x1fd61ae838706bd 0x1bea3a5c74b0029) (w 0xd0c21247f7852a 0x1fee28786c48ff3 0x9a43fec145019d 0x75c28247ff81da))))) (q (q (q (q (w 0x9fc2c184069003 0x201607a86f09007 0x117a403c489084d 0x15b41fd48098b52) (w 0x18fe31f81f49017 0x52e1f7814b08bd 0x20360cb848f02f9 0x1ece08a87350f65)) (q (w 0x5418e80fb0801 0x1e9c1f383e906ee 0x203e0eb86f28f4f 0x1392408c1d70de1) (w 0x10fc3d348138646 0x1e9e02c8309067a 0x17c22e8c5a70ba1 0x2c31d88158d16))) (q (q (w 0x139410c853e902f 0xb7c0fe481989be 0x205433542df85a6 0x1ad240ac36d0016) (w 0x1a2c335481b83ae 0x207e2b184d4903b 0x137a410c14908bd 0x16ac2c248238a6a)) (q (w 0xb8c0fe482584d6 0x17f42fd482785aa 0xfdc2b484d28bf7 0x20a613385848bfb) (w 0x7f2415c43f0b39 0xb0c17b482d8b5e 0x167421f86f0905f 0x20ce1e284ac9063)))) (q (q (q (w 0x17c62f985f10015 0xfe22f9c58909bd 0x5e241ac2770ada 0xb0c2df4837828e) (w 0x20ee08081309073 0x7f241ec3830b75 0x51c0b3483f83a6 0x205e40b81f49083)) (q (w 0x374421c56704e9 0x1ba4422c8390586 0x18ec0fa48478dd6 0xfe42b285ba8c77) (w 0x212e2b184d29093 0x7f2335c66b06d9 0x16fa168c2dd05a2 0x176216ec3f70aca))) (q (q (w 0x1254410484d88ea 0x21461f5884f8b5a 0x2f2412c3ed1049 0x37413b4853831e) (w 0x215e0a382b690ab 0x2a42cc53709c1 0x1c022f5c5ed0bd6 0x5140bc45ed83ae)) (q (w 0x217606e87ae90b7 0x1484416485f88d2 0x21862cf884c905b 0x218e0eb828d0dd1) (w 0x21960d181a710a9 0x203c234885d10c5 0x17b640d83410bda 0xdda407c1d70dd5)))))) (q (q (q (q (q (w 0x176c2f6481b8292 0x218e2d385d290bb 0x20442f6885d09fa 0x204619684e48bdb) (w 0x59242ec0d9026d 0x162c3d34867828a 0x22405c45ed8bda 0x9d42b385be8f4f)) (q (w 0xfa4134858490d3 0x1ff607687fc90d7 0x17b23ffc3e90ffd 0x2d22f6c2970dfa) (w 0x5240b2486d80de 0x21c629285ba90df 0x108a2f6c2990bd9 0xb1c2de487387ca))) (q (q (w 0x1eec33e48758a5a 0x21b223ec47d06da 0xad417247bb8106 0x28e11b80a2856b) (w 0x1bd2436c1010831 0x15c42ce88778886 0x17b427e81d70ba6 0x21ee0eb86f490f3)) (q (w 0x5f40bc83af1035 0x12d23d1c3090f46 0xc3c200481b8912 0x21fe291855a90fb) (w 0x17b443c85e110f5 0x46c0a7817e90f3 0x21ee2b584d4829f 0x1064440c56909e5)))) (q (q (q (w 0x221604d80ba9107 0x5aa443c4c50a05 0x11fc21048898112 0xfb4212488b87d6) (w 0xb5c0fe488d823e 0x123c2ea42cd859a 0x223e26084f485af 0x12f2448c4c50a01)) (q (w 0x14942de4893879e 0x225e04d823c912b 0x140a439c42b10e5 0x17ec005404f809e) (w 0x226604d817c8bf7 0xd7a44dc0990175 0x15042ec489d868a 0x228626084f6913f))) (q (q (w 0x712451c09d076d 0xb3c0fe48a58646 0x207432c42cf85b2 0x71216cc31b06da) (w 0x1e7a0e2c031042e 0x1440514659876a 0xd36184834c8147 0x131a2a7c51d0a9d)) (q (w 0xc2c1f844c7861a 0xcbe183832e87e3 0x14f23cfc4330f69 0x146c29f453d8a36) (w 0x14ce28985328a7f 0x7320e7c1a5039d 0x69c12f41cd834a 0xc5e17f831684bf))))) (q (q (q (q (w 0xcda18dc2ff0635 0xc0419c43378602 0x6c60d181b08673 0x130a18cc2ff0631) (w 0x68c0d944c38a2e 0x1ed609187d88367 0x21623ecc5931025 0x6643dd48138b1a)) (q (w 0x20462c988108f77 0x1e623d1c1930f45 0x68c274481d8b1e 0x17de2fb800a89d3) (w 0x2a2f7c5ef0015 0x18dc0fa400b8bea 0x18de31c81f48beb 0x97a0fac63d03e9))) (q (q (w 0x192412f46398c8e 0x97e325825e8c7b 0xdb2323c66706d9 0x19b41b646498cd2) (w 0x199e337836c8c97 0x130a1b6c67106d9 0x1a0c26146698d0a 0x19b634885a48987)) (q (w 0x18b22d2c6930b49 0x1a342fa462d8d1a 0x191e34686468beb 0x1892261c68d0985) (w 0x1a3c2f746258d1e 0x18de34786368bdf 0x189a324c68f0c91 0x1a2c31846278d16)))) (q (q (q (w 0x198e34586628c63 0x182a32dc6890cb5 0x1a24005460b8d12 0x7d634481f48017) (w 0x180a325c6890c95 0x19fc30f46038cfe 0x197633f865c8c3f 0x17da337c67f0ce9)) (q (w 0x19fc33345f78cfe 0x194e32a86528ccf 0x18d2315c6550c55 0x195430246358caa) (w 0x184e32a86128c0b 0x1882327c6550c9d 0x195412f46218caa 0xdce1b9801484bf))) (q (q (w 0x52185c30b0029 0x1b6400a4307860e 0x19c63a380148cab 0x5217ec2fd0029) (w 0xc3400a43098612 0xdbe1b78014861b 0x521bac3750029 0x1cf400a46758dde)) (q (w 0x1a0e39880148cff 0x52342c71b0029 0x1cd400a46898e9e 0x1a363a080148d17) (w 0x52347c6bd0029 0x1c1c00a46918e72 0x5634f80148d27 0xdda009c01306ed))))))) (q (q (q (q (q (q (w 0x441bb400f801e 0xdde0d486688023 0x9da261c1a90985 0xc9418546698ad6) (w 0x163c201840107d2 0x97412d88168d3f 0x44009874a8d7b 0xc1a36cc78f001e)) (q (w 0x140a377c117021a 0x122c008470783ae 0x86c2e2471b8902 0x15ec39ac53d0e63) (w 0x163c2018401071a 0xe0c3f247398f52 0x135426b8513040a 0x1d0612582f48e7b))) (q (q (w 0x45c377830906b9 0x143c3874747821a 0x1ea628787828e9f 0x170a40bc50f0ea9) (w 0x43433a47358e6a 0x75c280410d822e 0x216632b8318822f 0x16ea0e2c1c502d5)) (q (w 0x20522b1c4d50ac6 0x14f2453c3df07ba 0x202c13a48a98432 0x22ae2d385d49017) (w 0x95612a825103f9 0x22b61dd83bf06d9 0x1582457c5270ab1 0x98c42b48b18fc2)))) (q (q (q (w 0x124c1f5882084c7 0x47406748b38b52 0x3ac0a2826507da 0x424005861684cb) (w 0x199c3438532916b 0xb2c0fa864c8a67 0x177c24d88aa8597 0x184600586108c9b)) (q (w 0x100a343c18f0d39 0x22e607e88b7885a 0x3c00880130d09 0x22f604180bc9177) (w 0x20c45fc0730179 0x230e2ef88aa9183 0x156244dc0691135 0xf2c05e48c58a46))) (q (q (w 0x231e0418073001e 0x232604c80890165 0x1562465c3bf095d 0x1b7a466c5130a2a) (w 0x233e0d181a909aa 0x1f5a468c3a10ab1 0x149426947d78246 0xc1439d874d11a7)) (q (w 0x11a425748d585fe 0x14642de879091af 0x11a42b148d98a26 0x14642dd48db8a4a) (w 0xf942cb88b891bb 0x1fe609187f89173 0x16fa46fc499084d 0xbfc1fb48e18b46))))) (q (q (q (q (w 0x98413f48e38606 0x239e0c882fa91cb 0x1082339c6470ce5 0x17ec32f48e98682) (w 0x23ae17f80250632 0x23b61f2842d0845 0x170246ec51311b9 0xc442fe48ef8406)) (q (w 0xaf4470452f8a5e 0x184630880e491e3 0x223a479c04709ed 0x135247ac2270446) (w 0xc4445348f78982 0x23e647183f907fa 0x23ee1cd83a109e5 0xc62479c04511e5))) (q (q (w 0x130426948fd86f6 0x19e406a847291ff 0x2406335864b0be2 0x171245bc3e5116d) (w 0x134a481c27f0afa 0x16444814905870a 0x241e1a084fe9207 0x16f2484c4c111e5)) (q (w 0x16f2485c5310406 0xe4183484b9096 0x14c440f890a921b 0x4c008867e8a63) (w 0x814477481f801e 0x242e1bd83f691df 0x1f3a487c5e90ba9 0x23923e7c3e5085a)))) (q (q (q (w 0x49414241c5838a 0x22ee39488ba9223 0x17f61bd837f0bf9 0x244e289851709a5) (w 0x1e7248ac0130611 0x1a2a1bfc37b06fe 0x1da4009800f0022 0x245e32882e68f3b)) (q (w 0xfda48cc5790bb1 0x16ac2e443dd87ba 0x10b41f288e89237 0x2f40b780b691d3) (w 0x24761cb84aa82df 0x1402486c0111219 0x11a4255491f8af2 0xf061e084ae9243))) (q (q (w 0x248e214857f0a05 0x245619d83431229 0x16ea492c37b09a5 0xcbc1ae49278b42) (w 0x147c263432f8fea 0xd7c0178356898f 0x24a615c85c08feb 0xbd2495c0990165)) (q (w 0x23ec256492d91ea 0x247648e84ae91f7 0x13ca497c05d03d5 0x23ee47d8399072a) (w 0x2f404c80830d09 0x1c434249318176 0x9642b7493380ce 0x2ec01580b8926b)))))) (q (q (q (q (q (w 0x91612282f68057 0xff249bc4910841 0x140249cc31501b6 0x16f243cc4ff10f2) (w 0x185c083493b8586 0xf2425d493d8016 0x25060358674927f 0x10524a1c3411119)) (q (w 0x51433a494588ea 0x2526292884a928f 0x10d621a81150fa1 0x19d2027c04d009d) (w 0x25224a5c013001e 0x14942e0494d8586 0x143c37b494f8586 0x254e2ef886292a3))) (q (q (w 0x15824aac09b02e9 0x1ac1854957878a 0x256e1e284ae92b3 0xd6a452c3251149) (w 0x195c18d495d8772 0x143437c495f8bd6 0x13fc2f6850092c3 0x258e26284e08bdb)) (q (w 0x19d24b2c4c50be5 0x19d24b3c11b0242 0x2294200496981d6 0x1a624b5c43f114b) (w 0xb6c3dc496d833a 0x25c606e83f892df 0xffa4b9c3e507fd 0x22924bac43b0646)))) (q (q (q (w 0x92c2af48a58876 0x130428484d492ef 0x25a607c896892f3 0x23be16288ef05ed) (w 0x1146226845107f1 0x235639d850f11a9 0xbfc18180dd07f5 0x25f6262858492f7)) (q (w 0xdc201497f8b12 0x8ec0be498187fe 0xc9420049838bae 0x7d4336498581f6) (w 0xbfc28784d2930f 0x65425a4989860a 0x12d24c5c3d50866 0x70413f498d87aa))) (q (q (w 0x151c19e84fe931f 0xf9421887b09323 0x101619184048863 0x171a4c9c2190385) (w 0x1374203499585b6 0x265e1a0835c89bb 0x1f624ccc58f0b91 0xc8c271499b898a)) (q (w 0x108c1d58424933b 0x267e21784228757 0x7aa4d0c5db1155 0x12ea4d1c1ab047e) (w 0x15c21149a5832a 0xe3429e49a78842 0x26ae0c984b69353 0x137a4d6c48d0965))))) (q (q (q (q (w 0x164c20249af8646 0x1f4e2c787d2880b 0x20ca4d8c3e5085a 0x76428149b3830a) (w 0x26624dac345098a 0xf3c25a49b78a46 0x26ee19184009373 0x14fa4dec3e90805)) (q (w 0xfa420249bf843a 0x270e26284e49383 0x25ba4e2c48d0969 0xd0428249c78b1e) (w 0x272e04581669393 0x26924e6c1930969 0xb0c13949a5891e 0x274604580bc939f))) (q (q (w 0x25ca4e9c1ab09c5 0x124c21149738646 0xfac21149d587d6 0x276614a86ec93af) (w 0x15fc272899309bd 0x3a44e049938aea 0xc0c180841881d3 0x27762d385d893b7)) (q (w 0x278623a89df8a82 0x70a4f1c07d06c1 0x9a417e4217842e 0x1c1c0dd8285068a) (w 0x131427282a503ca 0x8844c349e593b2 0x7f415682c30582 0x964133856f04e6)))) (q (q (q (w 0x1d0c36b83030e8a 0xa921b5c36b060a 0x8641b5828503ca 0x276427284df0356) (w 0x13ea1b5c26d05d2 0x176414285410396 0xc1418085790b02 0xc8c4f2873f06d6)) (q (w 0x11d4080826d05d2 0xc041818419082a 0x1cbc2cd85930e66 0xdae4ec86bb12f6) (w 0x148c0f5820f1331 0x7f44c482fd036a 0x15242f4834506a6 0x9a43d085d50a06))) (q (q (w 0xa142be858104ce 0x166c3a281d70876 0x4044bd872f05d2 0xc0c20c841508ea) (w 0x1bb44ec86bb0602 0x4ac15882f086a7 0xaec12d82750ade 0x6b40e6862f0c6e)) (q (w 0x228427984d70456 0x1cec1a9873f0a16 0xc0c180841906d6 0xbfc00387430dae) (w 0x1ccc4ec86bb060a 0x1c1414486ec800f 0x1e216800706a7 0x276435d897b06a5)))))))) (q (q (q (q (q (q (q (w 0x1bb2003c0070e5e 0x1e0038719051e 0x1a0a1a9c2c305e1 0x1d6c008800f0026) (w 0x13ee045816286d7 0xdb236bc3db0831 0x1efa39dc385089a 0x8ac0e64743887a)) (q (w 0x1c1a3dfc4f309ee 0xf2c45148a1898a 0x7f4413891a9147 0x35c06f85fa9237) (w 0xb7623482dc930f 0x3c00880130d1d 0x177416b49898d96 0xf3c00849e58af6))) (q (q (w 0x1af413a49e78792 0x25ce2c989728d7b 0x24f249bc3eb126d 0x9d413c825d004e) (w 0x94c0f5493d87ea 0x17024f4c071036a 0xed42a749eb8412 0x27ac13949ed8476)) (q (w 0x7ec17249eb858e 0xe5419c49ef83ee 0x68c0d389ce93e3 0x2ec0ad80b6939f) (w 0x176423a841682b7 0x22460ee889093e7 0x19524fac2890da1 0x15fc3ec4655801e)))) (q (q (q (w 0xbdc291879893ef 0x92c1e281890ac2 0x27e626289068f33 0x27ee2ec857b0851) (w 0x1b4a4fec4690f5d 0x101a4e7c9f5139e 0x1b424ffc5930646 0x273e4e786d5051e)) (q (w 0x137a500c2950da1 0x21943694a038712 0x110c2ce486593ea 0x281e23483f8940b) (w 0x1aca465c4671195 0x219643286b39402 0x1b42500c57b080d 0x93c4424a09852e))) (q (q (w 0x283603e813c9417 0x11ca507c3a70979 0xae41394a1186fa 0x163c0d181a70fb6) (w 0x273c37388650db6 0x233a509c9f50da6 0x195236fc6df0a1e 0xf9c1f48345067a)) (q (w 0x143437089ff1142 0x99c42b46558dc6 0x14042a481fd119f 0x1b8e37184c503ae) (w 0xd6c23a83b90959 0xcc4191807b0bb2 0x1b8427a84f70a82 0x19543cc86970dc6))))) (q (q (q (q (w 0x1b4436f85350a6e 0x25bc29186d5030e 0x9cc06882b91332 0x169c50986dd04ee) (w 0x68c0d381a50d66 0x219436d858f0352 0x282437289cf0dce 0xd720d1c9f50da6)) (q (w 0xc3c1ae41a58662 0x6a62cf85d4834f 0x230232ac3411141 0x1ace0cf869787aa) (w 0xdda35dc9d90d75 0xc142614377860a 0x1b461c789be8987 0x1aea369c3e5133d))) (q (q (w 0x10b44b946d592f6 0x3a622080e88db7 0x242236ec50b111d 0x164c4ba46df8a16) (w 0x13ee0cf84fa8dc3 0x1a7a371c5130e75 0x142c47b469f8876 0x14ce28985328dcb)) (q (w 0x14c2373c50f11a5 0x63c49845318402 0x14be236852e8e77 0xdfa2fec37d0bf9) (w 0x1ec357437f88da 0x1a434c48658dfe 0x1b43a548d392d2 0x119c1b648f78dfe)))) (q (q (q (w 0x15ec26e490988c2 0xb842e285c71206 0x4c48644dd81fa 0x8644d48406921b) (w 0x1fac48185c70af6 0x1fae2c780fd05c2 0x257a481c1af04ed 0x17742e849318346)) (q (w 0x207e3bf881e8ba3 0x26524afc5a70b09 0x40c20b49738bbe 0x17ac23b83e112eb) (w 0x68c18c86570c8e 0x40c199881492f7 0x20560d1879b082a 0x267e324867d08f5))) (q (q (w 0xfda4dfc3eb0851 0x3824e7c36d08ca 0x3860d185eb0c1e 0x25e24ecc5490a09) (w 0x15242ec49f58a4a 0x3c00980149413 0x12da509c6ad0022 0x8ac2af4a0f941e)) (q (w 0x122c25c422b8446 0x8142994a158792 0x912299c5590abe 0x14a43f242458306) (w 0x68c26b84d50706 0x222e1a0888a942f 0x172a50cc6650671 0xf3400745cb84b6)))))) (q (q (q (q (q (w 0x17744554a1b87a6 0x13fc32c817c943b 0x15cc2bf840689ff 0x12b41be84aa943f) (w 0x1cf60d1873c9443 0x2a2f5c1a30bd5 0x68c2f7400b8346 0x229e0d188a68bdf)) (q (w 0x17c22fdc1a30bf5 0x68c2fb45f18346 0x18fe0d1863e8bef 0x18ea320c1a30c81) (w 0x68c2fa463b8346 0x18de0d186368beb 0x23e20fac1a303e9 0x68c45a48f98346))) (q (q (w 0x1f960d187e4916b 0x2402165c1a30595 0x68c30849018346 0x23ae0d188ea8c23) (w 0x1af249ec1a31279 0x68c4c346bd8346 0x261e14a86ce8347 0x2844511c64b0cf1)) (q (w 0x1d8c4cd87649423 0x17dc31981cc944b 0x188e31181b2944f 0x1f3c1a082810a09) (w 0x18c2f585fe8503 0x732515c9031453 0x1a42516c63b0c62 0x1dd4009800f0022)))) (q (q (q (w 0x28c62fd836c945f 0x108a519c56b09e9 0x5aa51ac3ed023e 0x5aa0b4c16902da) (w 0x11ba0b6c21d0436 0x13a210ec6470cee 0x11be13982750046 0x1852274c27109b1)) (q (w 0xd2c28146158bde 0x30407041d983b2 0x11e423b866a81c3 0x3dc22084008697) (w 0x3fc20340f7864a 0x164c4d740ff8b2e 0xf1a4d7c51f0a36 0x14b43f246738ce6))) (q (q (w 0x23ae06988ea946f 0x27fa51cc28f0df9 0x28f60988a3b81a2 0x286251fc3c50abd) (w 0x147c08b4a418bf6 0x148442641178a3a 0x39c184451f8a3a 0x21360cc813d01e2)) (q (w 0x1352521c48f0bb1 0xbba522c2070416 0x6ac26a4a478586 0xaec16086409493) (w 0x293623488449497 0x18ea527c18705e9 0x16ea528c1b10c4e 0x23f647e85a108ca))))) (q (q (q (q (w 0x1f92529c115084d 0xa5c37e4a558a8a 0x25ee013897a94af 0x1f9252cc1ab04f1) (w 0x174a52dc5290a4e 0x23b252ec51d0a42 0x96c1394a5f824a 0x9a408d87fc94c3)) (q (w 0x35409947fd87d2 0x163c45b4a638206 0x299606e880a916f 0x299e29385fd0ac1) (w 0x290a40dc4331035 0x16ea521c51d0a42 0x1eba534c5a1089a 0x22b2535c79b0256))) (q (q (w 0x29b625584ad08c6 0x29be08181050bf5 0x29c62d182bf0b79 0x29ce28681170f0d) (w 0x17223baca430ee9 0x29cc3c74a438aee 0x12b2539c6fd14ae 0xc3c3ea4a75915a)) (q (w 0xcc406d835914ef 0x105408181050be2 0xf6c3cd84490cd6 0x1d1428883f308c2) (w 0x1b2c52b8775093e 0x1244bd4a798ed2 0x130444784d309e6 0x1e3c3a285110dca)))) (q (q (q (w 0x155c4d7877f14ae 0x172415c82f70aaa 0x1da453c875b0b1e 0x12ac510851b0a42) (w 0x1ab403d83bb0772 0x61c25686fd078a 0x1e1c24d87750d96 0x17644a98729022e)) (q (w 0x29cc37e851d0a42 0x28e42f441178f26 0x1dd42d9849f14ba 0xd4a08bca57022e) (w 0x19e42384353830e 0x10ec25a45118c96 0x45e28f81168a37 0x156228ec37d0ac1))) (q (q (w 0x494439451f8a4a 0x22b429585588a43 0x1b2e36f86d68d5b 0x45e08b82950df9) (w 0x225237ec6350399 0xf02394c63b0b46 0x8bc27a43c188d6 0xe742af47458452)) (q (w 0x17bc33089f10672 0x1e6c20a8103020a 0xe5c2af466187b6 0x60c3a0475b8742) (w 0x1dd604c86988ed3 0xf6c20a83010cc1 0x1e1e02380e08eff 0x1c042928a69133d))))))) (q (q (q (q (q (q (w 0x1dfc23a875b0ba2 0x1bd437d86ed14ce 0x5142d882b68ba3 0x19d416881fd0026) (w 0x98404c809b013a 0x224045877f822e 0x67c05e88c10176 0x1e3e125869907aa)) (q (w 0x1ad437a80db0ba2 0x28723c9c6f709d6 0xc542e84873891e 0x1bd43c783db07f6) (w 0x13ac3c986f70d6a 0x1e6c1cd84188ba3 0x17ec19a84188f1f 0x14ac2b0479394de))) (q (q (w 0x11341ee437f86fe 0x25ee32f836d0636 0x5f4028823703c5 0xfda0f1c193050a) (w 0x15ba482c311120a 0x7ce28c81f30c72 0x19ac178812b0f1d 0xaf42b78465055e)) (q (w 0x17c431f85a311e2 0x35406d83db0bee 0x197c18d89ce8c73 0x26be24781e28f1f) (w 0xd32365c3350d95 0xd6c05d83af0132 0x114433d8470939f 0xbfc20c841514de)))) (q (q (q (w 0xf6c1fc83fb0702 0x295e1b384709473 0x28e423883670671 0x41453786650cf6) (w 0xfec1c082ff0266 0xa1252ec3db07f2 0x9842e8835b09fa 0x12b44f884148ba3)) (q (w 0x29ce302806294cf 0xcc402e895d0ac1 0x1c0420c81330a4a 0x123c0f18a1d0202) (w 0xf6c1fd830f09d6 0xce20f1c6f504c2 0x198c20c81330086 0x1d6c1b6866b14de))) (q (q (w 0xbfc0f1866108a2 0xfec18a83f90702 0x26ba0f1c6fb07b6 0x17409983398202) (w 0xc3c20584eb139e 0xf6c1fd83d5047e 0x19861258699032a 0x41417685f10e51)) (q (w 0x298c099813714ba 0x23044b385d100ba 0xf540ca86610df2 0x92c12382410d32) (w 0x4a437a81e3047e 0xc5417f830f0992 0x9841ed83fb0df6 0xd2c3cb8a6683c7))))) (q (q (q (q (w 0x29bc2f8866506da 0x11840988103020a 0xc5437d81e3030e 0xfe41fd82ff0702) (w 0x145c0f941e387b6 0x18ec23288f083e7 0x16842df45d18cd6 0x1184335466188ca)) (q (w 0x105451084ab072a 0x12ba331c3db095a 0x11e41a589090bfa 0x17c400581f30cc6) (w 0x61c1ed810514de 0xce6275833883e7 0x7b40f785d10e01 0x114c2b7863d143a))) (q (q (w 0xcd41b685f10bee 0x1e6c20c84750666 0x13043c989050672 0x7be37d86ed07b6) (w 0x7162c882e10389 0x19d419cc08302d5 0x123c34c8179028a 0x2040f0822d0152)) (q (w 0xaa416282850c7e 0x1bec17a82f70572 0x23044a340a98326 0xa140bc81e107aa) (w 0x2ac34c848f045b 0x105450c8395073e 0xb160c986f907b6 0x1bec37682410ba1)))) (q (q (q (w 0x2ac1168698873f 0x11d41cf83970746 0x8fc2988081058a 0x714380852f0152) (w 0x17c42fb86090326 0x4ac096810514de 0x1bb406884c90202 0x35413081ef0df2)) (q (w 0x20613681e301b6 0x19ca0e2c1930389 0x1bb4292856114d2 0xfbc009422d8df6) (w 0x13ec0bb80cf013a 0x23044b38675028a 0x1a641ea822d047e 0x10c09a81810306))) (q (q (w 0x1c042978a41007a 0x106423a839b038a 0x1bd40f780810f36 0x344264826d07b6) (w 0x78c37680d501b6 0xfda040c11704c2 0x17ec484836d0622 0x1064021847908ee)) (q (w 0x61c0f981350f36 0x35437686fb0102 0x9b41ed81e301b6 0x71643987208103) (w 0x5241ea89e70cb1 0x20340bc84b90bae 0x45c0cb848f0bca 0x7be143872c83c7)))))) (q (q (q (q (q (w 0x28e433b839b0c8d 0xfec1c0845108e2 0x24220f9c3db07f2 0x11e4098822d94de) (w 0xb161ed83f90946 0x1baa1cfc2870e31 0x20604084fb850e 0x24c2297c5a30b79)) (q (w 0x55c05a45d18702 0x25a4469809902ee 0x1dfc0be41778d32 0x9fc0b581bf0116) (w 0xb444c786748bfb 0x7840ee814512d2 0xa1424789af02f2 0x20437b85950326))) (q (q (w 0x1bd43cd82610202 0x744984609822e 0x4dc0c386088c7b 0x1e6c08181050c7a) (w 0xfec1c086ed0102 0x24c2304c3db07f2 0xfec1c086ed0102 0x41408183db07f2)) (q (w 0x9842ca85fc8ce7 0x17f444c82d08bfb 0x60c34c83d502ee 0x19cc00b801d026e) (w 0xfec04086f70202 0x64c304847507b6 0x7416c4177822e 0x19ce20c81330736)))) (q (q (q (w 0x128c38cc01d026d 0xf6c1fd83f9058a 0xb140bb86f4858b 0x20430484510ce6) (w 0xfec1c086fb0dda 0x5d20bbc3db07f2 0x11443394609828e 0xfe41fd83810f36)) (q (w 0x5dc27d445187b6 0x290427589ae82ef 0x984376831b06c6 0x13ee1ed84150cbe) (w 0x197e11f86970ce9 0x1314054814509fe 0x26bc0f081790e02 0x1bdc142848f10e6))) (q (q (w 0x17ac30382610bee 0xcc437a81930dda 0x1c0227fc3db082a 0x13fc236867390e6) (w 0xf6c27d83f70dea 0x24a27dc6f501a2 0x5ac0e081bf0bfa 0x13fe38082e104fe)) (q (w 0x17f61b1836508f5 0x1a5e37686811262 0x2a40a2865f0145 0x26bc0bc817d03c2) (w 0x25ec2388393050a 0x64c33d86fb0dda 0x28e22684750dea 0x28c1bc846d09fd))))) (q (q (q (q (w 0x13ec23a869707ee 0x16541ed86f50326 0x17dc08080d10dee 0x1bb42f5860704c2) (w 0x242448584ae8147 0x198c23c834b0153 0x29bc2f886eb0146 0x414095812d050e)) (q (w 0x20437d86ed07b6 0x28e0bb80d501b6 0x139415381dd0c31 0x131412f850309be) (w 0x114c26186f90ade 0x25ec16c8657066a 0x1bb41ed831b1262 0xe6c19886f70df6))) (q (q (w 0x16541368117061e 0x53c33a425f8dee 0x8640e081fd0efe 0x137c272869903ba) (w 0x4d426281830a06 0x1e4c01e80430df2 0x17f433e86810bde 0xcc423a85950dda)) (q (w 0xde418786eb0832 0x1e6c37b825f022e 0x36c04083db0832 0x53e051817701aa) (w 0xe6c37d86ed133d 0xeda12fc44d0832 0x150404f8011079a 0x24c2ac867503fa)))) (q (q (q (w 0x5ac0a48145028e 0x7040df819302ca 0xe1438082e111ca 0x97c1bc846d06fa) (w 0x165437a814f07ee 0x5dc06880810dee 0x1064198879b08ea 0x20608b83db0146)) (q (w 0x17ec049c0a906d9 0x61c23b81350086 0x1bec37686eb0102 0xe6c0bb80d501b6) (w 0x28c3cd83db0832 0x21cc3864081850e 0x40c498409f8e2e 0x12ba051c301020a))) (q (q (w 0x6b413c40a9830e 0x204152414f8582 0x78a0bbc59b0252 0x1bd40bb81e38202) (w 0x279c4a5425f8f36 0x68450a84b9079e 0x1bd42f285d50b5a 0x45c0bb825f08ea)) (q (w 0x6860c3866282ef 0x68437588c512e5 0x199448489f1073a 0xc5453785f1102a) (w 0x105423083fb0702 0xf6c1fc84690e02 0xb143cd81050206 0x1bec37480dd02ee))))))))) (q (q (q (q (q (q (q (q (w 0x1ee20d0c0810dda 0x61c13c86eb0572 0x28c2c68137004e 0x4140d086f70c7a) (w 0x1e6c20a87010206 0xe040bb82c508d2 0x1bec06e83f907f6 0xf6c04086e90dda)) (q (w 0x28e15e852e8103 0x15ba0bbc1e10a05 0x15620d0c5190a2e 0x16a12fc395073a) (w 0x21cc3b7405b8132 0x19e432d831a857b 0x130a1bec38108e2 0xc6c16c86570666))) (q (q (w 0xe041be85b70ade 0xede15f8a6086fb 0xfea1b1c36314ad 0x1692261c3f90ba2) (w 0x1e1a27dc44f055a 0x1e6c1fb8415004a 0x147227fc6bb07b6 0x85a28ec511070a)) (q (w 0x113428e42178062 0x230c391451d8eb6 0x177c2ee87208b4b 0xe6c08384188ba3) (w 0x68c005836d0c2e 0x35c06f86bb07b6 0x41e2e888aa81af 0x174623a84790ef2)))) (q (q (q (w 0xc6e18d865d0c51 0x70a303c8c30e05 0x45c0fe46178a6e 0x186608b882683fb) (w 0x2062168c11705a1 0x45c1664629822e 0x195e08b87a2859b 0xb7a167c117059d)) (q (w 0x45c00742df822e 0x95608b8254801f 0x4a008c1170021 0x45c38d4013822e) (w 0x198e08b88c68cbf 0x279a33cc1171229 0x45c48d467d822e 0x1c6e08b8a1a8d2f))) (q (q (w 0x20fa394c1171219 0x30430a4117822e 0x3c349477f8d76 0x181e30387168f0f) (w 0x17241c7816d0a79 0x4c344438f82d6 0xf2433e800f0f2f 0x16441c747a3879e)) (q (w 0x1a321c7c2e10b4e 0x203600780130022 0x1a1a040c0810d69 0x81c0d846878322) (w 0x6c629288db0b82 0x6c4103c28f0e59 0xfdc188866b0c4e 0x9b41ed839f1272))))) (q (q (q (q (w 0x2043e5847708f2 0xe8428f81ee8363 0xfdc188899f072e 0x1cb20f7c3db073e) (w 0x7bc22988710536 0x10620d8c1b10102 0xa3c04041ef8662 0x1c0c4b886b88537)) (q (w 0xf6c0d8829b073f 0xe5c46841b18f8e 0x20662928a69133e 0x1e1a413c33110d9) (w 0xa6a3c3c0130022 0x24a413f429b8522 0x139427185810a46 0x1cb406883f7061e))) (q (q (w 0xe7c2ca86eb0372 0x6c414d872307b6 0x11d446187c70f5e 0x3c00986748363) (w 0x20fe1c185588537 0x1baa436c07b06b9 0x6c41ed839f0512 0x1b2c36341b18f8e)) (q (w 0x1c4406a8792873f 0x202365c3db0d6e 0x166c2f448c78512 0x1efa468c2e9093e) (w 0x20c01d48d391e6 0x234646881b091b7 0x27ac31384d10365 0xe0c2b3834b04e6)))) (q (q (q (w 0x1ba416185c10b7e 0xb0c2e048f38e02 0x17ec0218418920b 0x61c06a8a6f026a) (w 0x159c139490b87b6 0x231e14588c6921b 0x20e636788390d6d 0x2a4485837b06d9)) (q (w 0xf6c1fb802511c6 0x23440d449158f5e 0x11dc48a84751072 0xa5446381b108f2) (w 0x238c01288c711e6 0x6c41ed87af07ee 0x234603d835a8353 0x1e5e00780110f2d))) (q (q (w 0x18fa479c4451419 0xd7248dc2bb0582 0x374386492980fa 0xe8428f49478d86) (w 0x6a4188899f072e 0xc461ed83f711c6 0x148c4a5c9d304e5 0x1b142b389050586)) (q (w 0xfdc18788390d6e 0xc4446383db0362 0x1064082893092e7 0x25cc06a899f0736) (w 0xfdc01288e30352 0x25ce18887af07b6 0x1b2c2fec6810bf9 0x17f24bdc3311142)))))) (q (q (q (q (q (w 0x1c3c4bd841914de 0x25cc1c189050d6e 0x9447181a90622 0x6c43d783db07ee) (w 0x2062188c081118e 0xc441b281a911c6 0x2284365878e8353 0x17f638783db0662)) (q (w 0x17f420c8a6f0f1d 0x114c41c80dd0352 0x204188836706ca 0xf6c1fb802511c6) (w 0x6a646381b10f5e 0xb0c268890d0b7d 0xc4614a86e9120a 0x148c2df85671295))) (q (q (w 0x1bdc48282c306cb 0x6a4188830f0dd2 0x6c41ed83f7118e 0x6ca0d4c1a9052a) (w 0x3744c343118636 0x1c04463871707f2 0x24520d4c3db0352 0x135a1b3c47908ee)) (q (w 0x27b40be45bf8982 0x1c3c06e86c48bfb 0x224045853c8d97 0x1a523c7c16b0b92) (w 0x6040c784af078a 0x7f404889889073 0x5ac0b281470292 0x169c50485470c32)))) (q (q (q (w 0x35c1dc883e922b 0xcc419a807706b2 0x48408d84190d1e 0x1b1c4f6817d0202) (w 0x17642a08839122a 0xfcc04084490d6e 0x169c23a859b0816 0x1ebc0688477093e)) (q (w 0x20e61ed83f7061e 0xa5433a86190671 0x35a11dc23b0cb2 0x8ec01e801106f2) (w 0xed406881450292 0x44c0bc817d0bb2 0x63423b85a708ea 0xd9c3d788390fe6))) (q (q (w 0x1ebc50e894681af 0xd9e14a86f48673 0x11d406b833910e6 0x35e46381a90362) (w 0x156a0d4c0db1215 0x1d433a41b18b72 0x111425a813d0cfa 0x5e40a281490673)) (q (w 0x11a4236899e8cb3 0x23cc3744839889a 0x93c059483f8336 0x58c0b581710c32) (w 0x26c05941718106 0x252e226899e9217 0x1ada4b9c1a90589 0x24243038973052a))))) (q (q (q (q (w 0x35c23a847908d2 0x25ce46386e90e0a 0x22f24a5c94b01ad 0x26434980710e36) (w 0x5e40be81450292 0x8fc12581010d36 0x252c1cd875b0832 0xf6c0c9828f0e06)) (q (w 0x1c34374870508ea 0x231c06b846d12e6 0x22f64638973013e 0xa1427981d70ee1) (w 0xb0c13a82590ad6 0x1064080828f0e42 0x251c41c839b0742 0x1cdc45e826d07b6))) (q (q (w 0xa5406b84690dea 0x20e606b84690dea 0x17644a5c54112ed 0x6442d386950d72) (w 0x25ce06e86cf031e 0x63c2ec894b0d29 0xb1436786b90b4e 0x128423a89730322)) (q (w 0x252e45e80d70daa 0x150448a839f0a65 0x68c36785a70bb2 0x128423a80d101ba) (w 0x113423384791212 0x252c45e80d70daa 0x9dc12d8a16873f 0x157c26884cb0482)))) (q (q (q (w 0x150435c85330ab2 0x169c45585d90bbe 0xf6c1fd82c50d9e 0xe7c36a847908ea) (w 0x35c22684a108ce 0xbb428e42c5917a 0x9c2e8813704f2 0x11340f98511003a)) (q (w 0x1cdc1ed83fb0702 0x35c16286c3128e 0xb1641c88bd04da 0x157c154822f05cd) (w 0xe7e125874105ee 0x224265c14703f9 0x147630c816b02ca 0x261c38045339412))) (q (q (w 0x8ea48ac1290ba3 0x17641cf81450eea 0x634089817902fa 0x128c25082950b4e) (w 0x242448a87c70ca6 0x35c09486bb08f2 0x8ee23a8839058a 0x5f404c839f0d31)) (q (w 0xa540c68675021a 0x128411d80e701e2 0x24243e386530946 0x35c09486bb08f2) (w 0xb1211dc475058a 0x8ee11d86f5052a 0xe0434081a307f5 0xb16226899f08f6))))))) (q (q (q (q (q (q (w 0x148c2dc89d304f1 0xa3c40c85590e46 0x11344cf83a1072e 0x3741fd830f093e) (w 0x8ec45e83db0f96 0xe7e06b846d0102 0x244038871b0179 0x26c0fe868f1312)) (q (w 0x51c0a281490132 0x5f40bc823f0d2a 0xe4c23a875b0496 0x1344104862288f7) (w 0x159c01385bd0bd6 0x40c532827504f2 0x11ea311c0dd020a 0x1b5c08086230326))) (q (q (w 0x267c1cd839f0586 0x8ec24f88bd089a 0x1b5406b846d0102 0x80c164439f917a) (w 0x18840c5825b015a 0x4dc13b82790c9e 0x7401380210cf6 0xfec1cb83a306c6)) (q (w 0x3740f98001058a 0x127c45e80d707b6 0x21cc36740218476 0x17d40e78230815b) (w 0xbb417582c10c5a 0xe8433b825b09e6 0x19a413c839b0746 0x1444238813704ee)))) (q (q (q (w 0xe0400e80270002 0x1b541fd802103e6 0xf6c1cf80ad01ba 0x127c45e80d7089a) (w 0x41c10340218476 0x1f1c0104107893e 0x11d406883388317 0x19d40788338839f)) (q (w 0x73c1fd893d007a 0x11d40bc81450292 0xa5408081290d76 0xf6c4cf839b0832) (w 0x4a435d849f089a 0x11b411d8021031a 0x62c45e82c301ae 0x35c439891481af))) (q (q (w 0x1baa010c23b0042 0x13043df40d79186 0x11c53586148317 0x238c20a84ab004a) (w 0x1e6c3d780c107ee 0xa3c38140c187b6 0x7ce04088c7039f 0x6a4537871907f5)) (q (w 0x231c35b41a987b6 0x12b41ca8908840f 0x81c0c381a98352 0x7cc3cd84150602) (w 0x30601083db0182 0x1ec09b81850d39 0xcc4147835d00ba 0x3741fd8415061e))))) (q (q (q (q (w 0x20401083db0f96 0xfcc2cd840b0892 0x1dfa103c0c1093e 0x11c3d7823181be) (w 0x8ee3cd83db082a 0x68c3ea830f06ad 0x12b41dc83951212 0xfcc2cd840b0892)) (q (w 0x105419886d5093e 0xc3c43641a387b6 0xb2612c8284858b 0x1a5411882c50fa9) (w 0x20411d81a30312 0xfcc2cd840b0892 0x10540238331093e 0x304103879b07b6))) (q (q (w 0x6a44b841a38042 0x1b5420a81a3030e 0xf6c06082070f36 0x13fc1fc40c18042) (w 0x153445141a387b6 0xf1434e41a9893a 0xb163e380c0840f 0x17ec26684fb0add)) (q (w 0x125424e88ba86c7 0x9d44818362873f 0x68a1b1c3fb04ee 0xa2c37441a38476) (w 0xa2e04c869a8477 0x20ca1d1c7f30181 0x6a4008444d8312 0x22c041867503fa)))) (q (q (q (w 0x51c0a281490112 0x420d4c16502d6 0x55c24e80b507a2 0x2643ee817d092a) (w 0x6a407880e70cea 0x8c41fd893d0572 0x40409486bb031a 0xcc4226869900f2)) (q (w 0x1e6c1ed8415008e 0xb141d181290346 0x18620d1c0c10042 0x22c05e816b049e) (w 0xa5406041a987a2 0xa740f940c18346 0x7ce47a82f28347 0xddc29682410c71))) (q (q (w 0xe7428f85590abe 0x17dc40a836d072a 0x11c18080db14de 0x1e6c08183db082a) (w 0x27c41ce851e853b 0x29bc40a866506da 0xc043cd8047062a 0x115a162c3db082a)) (q (w 0xdfc14e42f38b42 0x29ac477863b0482 0x17c430d814105e6 0x1054180804701b6) (w 0x1e6c08183f911e2 0x60c14542f387b6 0x18f400b81370d26 0xa741fd82c50986)))))) (q (q (q (q (q (w 0x64c0be8179028a 0x123c179846d08ca 0x1adc3868103013e 0x10541808047118e) (w 0x841ed879b0202 0x1bd204fc1a30182 0x123c32c41a3853e 0x68c0c6829f01e6)) (q (w 0xfea0d1c79b0202 0x34409c813b034e 0xcc40d1870d107e 0xf6c3cd8101082a) (w 0x27e01080c1013e 0x4e637a828f0e41 0x130a09dc2c30c45 0x9dc1b181a3804e))) (q (q (w 0x4dc0c186a4834f 0xc3c1ae805d00f6 0x1054198813907f6 0xfcc22486c3128e) (w 0x842cd83db0816 0x30437a809f04da 0xa7609482308517 0x9c2de84d10985)) (q (w 0x9e41fd856704ba 0xa7414fc3db04ea 0x69c1fc429d8586 0xd9c14541a787f6) (w 0x6b4139428b8182 0x125451742c58582 0xd8e06e87ca85e7 0x9dc2db84cd0add)))) (q (q (q (w 0x9c1be436784ea 0xc0413a827706ce 0x27b425885d686cf 0x7a4407835d06b6) (w 0x64c247828502fa 0xd9c12c830f051e 0xfe419880c108ca 0x843cd810107f6)) (q (w 0xa2c040836307b6 0x123c08340c1813e 0x105414580810182 0xa7a060c02107b6) (w 0x1b54161813b0462 0x3741184107808e 0x1e6c1ed8415008e 0xa2a09dc09f0042))) (q (q (w 0x1e6c20a8107015a 0x27c06083db0042 0xa140f4835a815b 0x1b540d382590f46) (w 0x5e40a483fb061e 0xf6c1988193091e 0x11c080808110e6 0x40c1ed8415020e)) (q (w 0x30409d80ad0f36 0x206010809f0516 0x1aec14e40ad8f8e 0xa6a060c0470252) (w 0x30433941078022 0x843cd83db082a 0x27c1458081015a 0x1a32010c081052a))))) (q (q (q (q (w 0xadc0fe40818e0e 0x46c0908690813f 0x35406d85fa815b 0x20618680808183) (w 0x1c9209dc83703f9 0x1b743634231851e 0x19aa145c1cb03ae 0x69420a429b8c62)) (q (w 0x75c27a8784834b 0xa7628b85150396 0xa7e01088c70e25 0x24ec3c888730ee5) (w 0xa7c37d828f0e4e 0xd8e01085130a32 0x4c41b3c1010509 0x9641b184a306ef))) (q (q (w 0x37437d8971053a 0x14642b787f70d92 0x8414f851707b6 0xa7c1b3879a853f) (w 0xf6c2b78259053a 0x8437d85170a32 0x48408d874a8043 0x138c368803a853b)) (q (w 0xd8e19381bb053f 0x17da1bec24b147d 0x61c490437f820a 0xe8e4f6817a873b) (w 0x1c52226c1b71025 0x11c601082970512 0x98e0fe882d04c5 0x74c5048549123d)))) (q (q (q (w 0x170c1c484b888f7 0x169c2ee848f0e6a 0x13ee24a86d88963 0x7f227fc0671191) (w 0xb4413145118a6e 0x42e085867e84c7 0x106a27fc25309fd 0x28da28fc4790666)) (q (w 0x15342ec452d8a56 0x213c36c8615893a 0xf3c39a46218b06 0x18b62a386d88c47) (w 0x24ea27dc49d09f5 0x374318c2c31086 0x1b34327c4710c73 0x1e042928021052a))) (q (q (w 0x1052329c0210f2a 0xe941a646598662 0x194a33bc35d06c2 0x27b42ec4653852e) (w 0xc9c271467b82fa 0x148c14e86818376 0xd6a327c0210c9e 0x14c0508011063e)) (q (w 0x4ea029c74b11ee 0xebc29c834d08f6 0xc9c340835b0cae 0x5f4029800d00ee) (w 0x64c0bc81450292 0xf3c36c4053891e 0x5e40a480530792 0x1b34327848f0326)))))))) (q (q (q (q (q (q (q (w 0x1e54329840b052a 0x9c40540538042 0x14e14b805288f7 0x14e02982e90bd1) (w 0x4da327c8431129 0xa5c029465380ba 0x1a3602084f680a7 0x1c6e23684650fc9)) (q (w 0x843bac28f0e55 0xfea029c053052e 0x11a44b844cd899a 0x1ebe0c2895a8f47) (w 0x1f1e01082950d99 0xb5a3fbc5231275 0xf241e786d90b5a 0x1ddc24781930972))) (q (q (w 0x1f1c526802100a6 0x843ca84710e56 0x2512029c297051e 0x11d43d248158662) (w 0xcd41998a309033 0x130c01383fa9067 0x6243a044c384ee 0xc23382d8906f)) (q (w 0x20e626183fb07f2 0x9d413b82c10365 0x178e2d985e2907f 0x8402985dd0eed) (w 0x22f606e813090db 0xc5411648c7830e 0x8b61ed83fb07f2 0x11c406e8749118e)))) (q (q (q (w 0x21b42f187c708f2 0x11c218ac02100a6 0x178c3e38187117a 0x178e010805310da) (w 0x11c406e83db1071 0xd7a41cc47708f2 0x75c2a783a9075a 0x96414281e903a2)) (q (w 0x40408285d91072 0x11242d383150bc6 0xfcc23a886d093e 0x843a480530816) (w 0x8b218ac7c70252 0xeec256422d81ba 0x4c40c3822d0bc7 0x843a4822d830e))) (q (q (w 0x21b418a847101ba 0x20e601087750f8e 0x4dc08281030c79 0xfec1fc83810e92) (w 0x23261ed80dd030e 0x20e43ba88e38f36 0x11c43e3831510da 0x14ec36c43158042)) (q (w 0x21b612589569073 0x1f6a47ac54910c5 0x21cc02948f78c32 0x29ba484c0210eee) (w 0x11d4116491580c2 0x1d24029822d9156 0x11c43e380dd062a 0x9e2029c0211212))))) (q (q (q (q (w 0x22aa0d1c80b0346 0x2324463431588ea 0x1f1c01080531212 0x843ba805388e2) (w 0x41419a888288e3 0x231e30c85c48f8f 0x22aa3f3c7e704e9 0xec62d385d30762)) (q (w 0x1baa455c3bb1201 0x242614b88c98526 0x7f248fc2970df5 0xa5c375493d90ae) (w 0x137c30b84e4928b 0x70427246178b1a 0x15244a9494b864e 0x256e287876e92af))) (q (q (w 0x270a280c5490a01 0x1bfa4b8c3270376 0x25de4848973851e 0xb3a4bdc33d0a09) (w 0x5c49842cf92ae 0x185c1c081050206 0x1f5418783f90f36 0x1bdc37c80dd098a)) (q (w 0x255e1ed86ed0dd2 0x40c3ea87191261 0xa3c4ab4719820a 0xa1c010850f0a1a) (w 0x255c23a80d692af 0x35e14787cb12ee 0x824abc50d0ef5 0x25de484872b0a1e)))) (q (q (q (w 0x14060fe81170a01 0x22ec411c31f1045 0x261e135858507de 0xfda4bbc0d712ed) (w 0x261c342498f87b6 0x169c4da89910a02 0x1c942628971089a 0x1c8c2c6850d0dd6)) (q (w 0x35c395802112ee 0x233c0fe40d79212 0x24262d485c8919f 0x8b24bbc3cb0169) (w 0x8b606b86ed0df6 0x8b44c3c2990d69 0x120c083422d8dee 0x64c4d58893141e))) (q (q (w 0xf244d6499f8886 0x8b44cf86f4935b 0x8b406e8986845b 0x2d41198256845b) (w 0x176c1164233817a 0x170e29a85c2845b 0x233a288c5ab0a21 0x1572467c5c90a6e)) (q (w 0x1254083455d845e 0x176c4d083b1133f 0x161c2d385db0b86 0x1f92116c6e9045a) (w 0x14442e345c384b6 0xa12288c6190b8a 0x90448d45c583ba 0x22462a488908b8f)))))) (q (q (q (q (q (w 0xe424d7c54314a9 0x14d418f83d10116 0x279e4398776939f 0x1bfa4f5c18905ed) (w 0x11741f849f1845a 0x99c41482b7019a 0xade219888a819b 0x16721f8c491137d)) (q (w 0x165426e445d8b12 0x222e2f282d689bb 0x252a4dfc5891409 0xc0c453494b8b2a) (w 0x24c617f8930914f 0x2902070c6bb01c1 0xc0431e4a0d8602 0xd8e03b83628c7b))) (q (q (w 0xb62288c58d0a21 0x144c29642d985fe 0x28562898a5a8a5b 0x26ba419c3011065) (w 0x1ec0d449af8a2a 0x18862be86208353 0xce2467c58d119d 0x13743f5433991e6)) (q (w 0x18f6021863c89bb 0x233a27fc18f09fd 0x63c0b847eb8c32 0x8b6146822c82e3) (w 0x233e2c385e71409 0x8b211dc23b0d69 0x11340fe422d852e 0x16ae3f585790b56)))) (q (q (q (w 0x264442788390a01 0xddc2c0858304ce 0x75c2d381870b92 0x8b406b82b91073) (w 0x14d42a686d891e7 0x5fc0a485c90fd6 0x27b441d85a70bb2 0x1e0447184750bb2)) (q (w 0xae447987890a12 0x1e3402985a7030e 0x35a479c22d01ae 0x140241cc22d1072) (w 0xb5417182850b02 0x61c09888390202 0xa7216ac0d703ae 0x63c0be80b30106))) (q (q (w 0x176443286af13da 0xbdc23a823f0496 0xb543c4850911c6 0x61c02985a711e6) (w 0xb5611680d70f1a 0x14243c481d706ed 0x35c3c6818700a6 0xb542c687810aee)) (q (w 0x8b43668777045a 0x14c24f89e680a7 0x14e116871513e2 0x1c1a16ac57d0509) (w 0xa544f841ef83de 0x8b437f405380a6 0x14c171c289045b 0x15f644c813a80a7))))) (q (q (q (q (w 0x20e61e783c9001d 0x226624e85471145 0x7f2471c14902f1 0x23ce26280cd1122) (w 0x21e24bbc09d12ed 0x226243cc4c50a8e 0xa5c116433d867a 0x1b3414a822c9133)) (q (w 0x2264029871501ba 0x2424394405385c6 0x23cc29b881309be 0x169c262858d0c32) (w 0xfcc20589911122 0x8b62c684c51046 0x8428686f912a2 0xf244e242e380a6))) (q (q (w 0x204e1a283088e53 0x2266387850b0e21 0x69a479c1830261 0x40408281030592) (w 0x1d3c1ed86d50262 0x61c01081d70512 0x2426144874e834f 0x35c2d981a701ba)) (q (w 0x14c01087fb05c6 0x255e2878956834f 0x255c0d3887312b5 0xb8c14a80530042) (w 0x188e3118360834f 0x27162c082670a01 0x69a4f3c1d70509 0x61c38c422d845a)))) (q (q (q (w 0xbfc3c286c708a2 0x1f541ed83f90702 0x1324010822d0a1a 0x35e02980d7034e) (w 0x40426181d70591 0x114408281030ee2 0x1c343b986c30a1a 0xf6c3ea82ff01ae)) (q (w 0x69c26482e30042 0x22442d540d780a6 0x1c4406e86c6834f 0x8406b850d045a) (w 0xa54171405380a6 0x8b6286871081af 0x1dc2029c0d700a5 0xaec23740d78a1a))) (q (q (w 0x21cc02941ed83da 0x14c14482e280a7 0x1f8c41886fe80a7 0x97413b42e380a6) (w 0x9e40d786bc88a3 0x176c37f45ab829e 0x179c3a142e385c6 0x86401a896a8d7b)) (q (w 0xc8c3ec85f30c2e 0xd601a84008433 0xd14090806900b5 0xb3c3dc45f383c2) (w 0xcb401a8810859f 0x169c39887ac865b 0xba415246178b1e 0xb8e171859b0e33))))))) (q (q (q (q (q (q (w 0x1bc4375858f059d 0x1baa167c2e300a6 0x171c17a42e38bbe 0x3ec0b545c785e2) (w 0x2740be47318106 0x1ffc39886908e87 0x5f41d380ba8d23 0xca427343a7813a)) (q (w 0x2832194c58f0a6a 0xa5c3ae44e78086 0x213c316483180a6 0x18b629d84fb0bb2) (w 0x6bc3c083290c41 0x7f4110891b0bee 0x9dc13a81ab0c5a 0x16042c182670b92))) (q (q (w 0x1e3414282d504b2 0x40c082872b0e92 0x75c02987e30202 0x18b603d81708653) (w 0x90448bc1f5122d 0x61c194813092d7 0xb3c41882970e56 0x9d412c83768653)) (q (w 0xa5c395818703ae 0xca616783290572 0xb3c19482970eed 0xca414b87148653) (w 0x268c13c4329859e 0x16a43e986d89063 0x1f4c32b49a38af6 0xa142c085830e0e)))) (q (q (q (w 0x188a32bc1d70876 0x268c192897100ee 0x10ec32b89ad053a 0x1f8c14b875d052e) (w 0x1c4059462380a6 0x260440946578106 0x16042c182690e0e 0x5c607d81709347)) (q (w 0xb3c19485dd0c45 0x1f9a194c2cf051e 0x4042d3828504b2 0x1d4c38e81870262) (w 0x24ba311c0530e12 0x1f9e17b8137047e 0x17140f580710159 0x60c3528619049e))) (q (q (w 0x9640d587e7030e 0x1ef415c827504f2 0x99c1bb492f83ae 0x61c47a861703fa) (w 0x75c311892f0e1a 0x175408088188c47 0x9d42d38259050a 0x188c38187bd0572)) (q (w 0x29643f3462383ae 0x94c3cc86a08fcf 0x6ac22681eb102e 0x160413382770a02) (w 0x169c0eb828504b2 0x7ac1098998902f 0x99c13b85010356 0x169c0eb82590b02))))) (q (q (q (q (w 0x1f9a40cc1d7050a 0x17440b88190572 0x61c09881370202 0x17440c47e783ae) (w 0x205e09881370202 0x20643488581009d 0x18b2348c1d7050a 0x1a9434880ad01f6)) (q (w 0x18b640b81810306 0x28244ec856d1029 0x18b415c861904ea 0x75c02987e70ea6) (w 0xd14349462d8b4e 0x1d3c3cc869b13d2 0x9a43838501089a 0x169c0eb858104ce))) (q (q (w 0x6ec40846918e1a 0xa1240ac4c50fcf 0x1c340c3883b0d22 0xb3c19481d70c5a) (w 0x94c10388b08c5b 0x16940f5850f047e 0x14042e781ab089a 0x160413387a104ee)) (q (w 0x40402e828504b2 0x75c2d38131026e 0x1ffc4998818840f 0x1a1449981708b4b) (w 0x1a742d281210236 0x14c38e8207030a 0x1524127889682e3 0x1a742d2c619040f)))) (q (q (q (w 0x9d412c8377030a 0x1c0c39081710572 0x75c19486230c5a 0x61c1bb4171859e) (w 0x15dc2c787530e3a 0xb3c0eb805302e2 0xc34184870682e3 0x177447a88f68653)) (q (w 0x5c6439817086ef 0x16aa311c1730169 0xbac2d5462d9236 0x4c4081837e8d23) (w 0xbae13a890305d6 0x5c6167828f02e1 0x16a1bfc01d09ad 0xbb4458481780ce))) (q (q (w 0x96c13a483b8572 0x31c090868e9163 0x163c398878f1032 0x69c2d288198b4e) (w 0x6040c4869500f6 0x63c40c45a583ae 0x20c417b48198572 0x1e6434a807b1032)) (q (w 0x169c2c781d70ff6 0x26d4435868e9033 0x169440c84c5102a 0x14c35f858f0b4e) (w 0xb3c35c88730d86 0xb3c14781710d6e 0x169414b86cc8b4b 0x14f20b8c2cf02e2)))))) (q (q (q (q (q (w 0x7f434b81471396 0x219a167c253049e 0x3b43a545a581da 0x9e410082f68d2f) (w 0x132c0bd48198582 0x20c62c788c68997 0x26ea39cc43b0e71 0x101a39cc7390876)) (q (w 0x7ba433c707069e 0x92c17b41ef87b2 0x61c17848f78306 0xc041818414925f) (w 0x101c50f81ee935b 0xf9c41041ef864a 0xa5c37445a98b52 0x3442ee87389377))) (q (q (w 0x75c103473982e2 0x1a9428e82a5040f 0x272e39081810306 0x246c4cc822f10fd) (w 0x92c3b482f70572 0x14ca43fc5f71452 0x106c3528475031e 0x14ce2d3804300be)) (q (w 0x1cdc43f81a712b5 0x14cc37a85a70ee6 0x4d439080d301b2 0x34439c87771396) (w 0x219c4d141a782e2 0x75c14285810b06 0x69c08086f50a67 0x5c4068858f0e72)))) (q (q (q (w 0x21cc3a941a7938e 0x14720d3c053034e 0x1c1a103c18f040e 0x101c50f83d9104e) (w 0x46c0908329064a 0x1ce6068858f0a66 0x105c20c847909cd 0x271c39c82a489cf)) (q (w 0x25c057482782e2 0x25e12583c5106e 0x7f2057c31d080d 0x157229dc8570a76) (w 0x17ec48d84790dc6 0x17c17b84ad0bee 0x92c1e287af106e 0x81c350455d830e))) (q (q (w 0x1d6439781350aba 0x1a82103c18700a6 0x25c1a2830913d2 0x9a430687070a02) (w 0xa142f7858104ce 0x81c0808105025a 0xa3c0eb871d030e 0x1cbc06980d901a2)) (q (w 0x209c02986f100a6 0x231a04bc1a702e2 0x176c2d3858711ea 0x7bc3494097812e) (w 0x14cc080811b0242 0xa840b880d10dd2 0x4b604b80530e12 0x38a0d3c3e1082d))))) (q (q (q (q (w 0x38e35d85eb0c1e 0x105a0f7c18f0a39 0x38e071877f07c6 0x1ad402987390d7d) (w 0x1a62096c12d02e2 0x26405a41718496 0xe1c1d48010840f 0x163c1f383fe84cf)) (q (w 0x7d60fa866c8543 0x141a299c4410fa5 0x77e2a581df0692 0xc621a4c0110615) (w 0x12744cf43198706 0x4f41f489588707 0x100e22080f70806 0x110420186ef0801))) (q (q (w 0x141e07a840381ee 0xc9407f454b8d6a 0x157616d86ea81ff 0x1574375858f0f71) (w 0xf6432c83588abb 0x1836299844100f2 0x13042d588eb09a5 0x4b437c87b7066a)) (q (w 0x1cd41c6860d0d6a 0x5c42aa85a70f5a 0x1bdc37d86e90aae 0x8942c780530dda) (w 0xee451082f105ee 0x137418a8951095a 0x152a26ec55d0572 0x152e0c081870b1e)))) (q (w 0x1ef226ec55d09ba 0x4226ec4dd0b1e 0x112c50841df83be 0x1eb429a83b1020e) (w 0x12ac2568a210776 0x1bec37680530b66 0x15742a584dd062a 0xb8e24f82e30dea))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14563614787),(5,1805979735667294212),(7,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(16,66527433515093),(21,7674638256168252850309),(26,972894630655074437),(39,127008760733831),(41,16979255381),(45,7305658333200229924999),(64,7305671841799350550630),(73,8275485590897981956027835883208736),(75,76473081297118850762317849),(79,9224218811452934684826),(81,68726725025851),(84,436899746759057433),(86,123155436830816),(87,1098995421161300116),(96,15089819494548301324294),(102,75566866754953471438848187),(107,1035951067718557792),(112,1918569482702643314692),(113,28412966872728175315566596),(116,125908376821907),(123,14295441541),(127,117112082702469),(131,119860593524904),(133,8412404431376664789092),(134,92369245626500),(139,1040433780048076967),(150,1139537711398584407),(156,15033172032),(157,999894786331902102),(165,137453853434003),(167,454899300049461268),(173,7674638250120938897544),(180,122608164176012),(182,130303739035796),(183,7674638251220450508936),(184,92368640942129),(187,127008761233543),(197,10847153946334090280966),(208,7181320242),(209,2028451434957260099604201764700166),(210,7969876220142590550098),(211,51683154124822),(212,9334975832140115247249),(216,4612181471567244927024),(217,1315106069726666756),(226,139101106602048),(230,161631296610310),(231,98967388422196),(236,1040455773166313607),(239,8523413695430057648263),(241,15101075479),(246,247607957531442167461877792774),(247,139099899068561),(249,257522661737749244834262409248),(250,37481238784526679382802476),(254,12483674284),(259,7674566190327542120583),(267,98967322140813),(268,76473745600622576434315432),(270,262472305979671137239970709570),(277,57179973738535),(278,1035926878462746676),(280,126455179427904),(281,515041091128496350622567727240),(285,11274715160),(290,292766964148019217),(298,106115355779217),(303,59380607868999),(305,12148129964),(306,14429888659),(307,1076480171736342663),(320,130857387614421),(325,51083277775852372818173976),(333,10884056434532395089986),(334,136349576364152),(335,76170776127303093832450181),(336,1139531116745236676),(346,9298023808193998979227),(347,127008694296791),(350,139103522553952),(354,454899300049502253),(356,11141300275),(357,37480611392548597437677612),(358,12953559214),(359,626471412765960983138236891281),(360,12685058222),(362,16845684886),(363,17181917409),(364,32040223973969267557703684),(366,563003285440069692),(367,139100905971886),(369,76472417160271959931150400),(373,67294216025402851394508345812082434068),(377,1008928925903585376),(382,80273342496835),(387,108311694327940),(388,109411205955716),(389,116008275722372),(390,124804368744580),(392,3689691126249694732292),(395,1459221260487196741),(396,1459226208289464324),(397,1319609671501783044),(404,1040424432454123652),(406,1031448573979041925),(407,8412688191692588777604),(411,1468220762757849094),(412,557140121104910811824252944530),(414,15503843473),(420,8043730788922128744580),(421,119687567288493311217205314),(422,1035945575865442438),(425,4612122903329531928601),(433,1135033011521355909),(434,69218234859624297375694901),(435,11946737687),(437,981901280825409620),(438,15053020595190753755202),(439,112709740839044),(441,113809252466820),(442,120406322233476),(443,139104597369057),(446,495453140125491217),(447,3837377684772436910085),(449,14966948008),(455,1139536062198317204),(462,4612122919273994133529),(463,122609238278208),(465,1076486769678221466),(467,7637744768021169315976),(469,972895731106570390),(472,17181941967),(475,68723436593188),(480,563003284902903825),(494,50583642480708),(504,120410953269398),(512,118761551593620),(513,1098995417805430932),(514,1031443076219551892),(516,1130537661385842836),(536,14430150809),(538,123709488251033),(550,1139536614974136489),(552,29139474219027),(558,140754200338648),(567,247607957346947703477347958790),(568,9150346227178059522133),(573,3136216737647807332357),(574,32040039506532928642973762),(600,1139544861445988512),(609,2028451434957260068077355105665030),(611,15436906723),(613,999894786331902094),(614,3726688205987186515988),(625,129757741613220),(627,252569087675446006927650267140),(628,32644834507263269157642261),(637,136354408792184),(639,95119098388615),(640,1040455771220181161),(643,134154714087577),(648,140754468774062),(653,1013431976244936864),(654,1139506373974982801),(655,463924093772226582),(656,123709958054101),(662,37782953658532082238308398),(663,68726724984891),(664,563007134804353069),(665,1139527817807634585),(669,76473782530127974322553006),(670,130307430383788),(671,138554371571884),(679,131407076245678),(689,4612172464368527310884),(702,999893686014886033),(722,117110606135443),(724,139103120875733),(725,2150185501824687082370019671310342),(735,468430992873914404),(737,2150158270771006118239079124811820),(738,127005539819670),(739,14905446628856108064800),(741,382838957635182617),(744,16912449560),(753,53332622827552),(757,1751936540138848260),(758,1121527164602957921),(759,1769950938648330244),(760,1787965337157812228),(761,15503335559),(762,1751958533056086060),(763,1823994134176776196),(764,3318039),(765,1842008532686258180),(766,1076486769678221462),(769,3318025),(770,3350793),(771,999898081644773428),(772,102815075844238),(773,3285261),(776,25389877416323669033009156),(777,3350805),(778,16778911919),(779,140754468642989),(780,16980091054),(783,3318043),(784,1117004869787836536),(785,67405289009711401925705864),(786,3219749),(787,3252517),(788,9298258017367942070468),(789,3350821),(790,8194355953691415560143200380420102),(792,563009331411722260),(794,3350823),(795,1769972931565568044),(796,4612172453920750608409),(797,1783483730447679532),(798,3689691127350883926025),(799,1819512527466643500),(800,1842030525603495980),(803,14352044320389790793794),(804,14499618272979467206722),(805,14794766178158820032578),(806,16980304065),(807,563005482785480724),(809,75318694191124),(810,127008962699433),(811,6494015110253449953413),(813,3285317),(814,3318085),(815,123710025072775),(816,68725584339004),(817,8043699247229109936261),(819,14942340130748496445506),(820,54429382639636),(821,14610298737421724516418),(823,3318097),(824,80273342496875),(825,15100870780),(826,92368775725188),(827,8486475169086804394118),(828,981902929958592644),(829,1126026365579296918),(830,123709689569415),(831,1026900988382969956),(832,129757741392005),(833,954843394345042004),(834,864771401797632064),(835,10805051408),(836,1134987379439861884),(837,963850593599782998),(838,3837386691973973352455),(839,684627416702812184),(840,17614319630947836689455665590504161286),(841,810728206269186100),(843,9150544409203177455736),(847,1139534415078260870),(854,8275532636549074095612825636020290),(857,123706870472837),(861,548888),(862,139104932864213),(869,8412526029114077519893),(872,16913375373),(873,1121518367436087446),(874,5704802357),(875,47834460635158),(876,1117012568181407864),(877,15369691349),(878,544996034964398118),(879,544992186538844167),(880,125909182619858),(881,15053034108739421585474),(882,544994935452770340),(883,563016480653590596),(894,224853215207430),(908,1116991674909917249),(909,2535563671855448907461402672087084),(916,123709555335328),(920,959370085461532805),(925,62871226962398830050476096),(926,17282012711237326575327518455906025508),(928,35738288914449),(929,999912927468372113),(930,468430992672546863),(931,972861642286104708),(933,1116972980930379896),(935,1026919679208005684),(941,57180980633648),(948,35738288857105),(954,136350784225344),(963,981897982156111924),(967,626473226745166365472509296785),(969,1012666085185398941849200246788),(971,1135026966690889852),(972,76473782561597640269111313),(973,51682885672982),(974,981902380337037398),(975,123709488226454),(976,130857387319462),(977,4612122914325990383641),(978,51682885394454),(979,7674638263316085088398),(980,1135032458745421929),(981,16980582636),(983,53332488167441),(984,118761685926041),(985,84122774044758),(986,14497276039),(987,495453140528439366),(989,936832844864536709),(991,10847153946333888954374),(992,15101264065),(993,544996034964226096),(994,7932847631706153353351),(995,4058752127208035393543),(996,10201071640),(997,524312),(998,127008761372838),(999,127008023158934),(1000,1013428677844287638),(1002,47834460618772),(1003,122060287959175),(1004,125909249728676),(1005,139104597319868),(1006,84672664223886),(1007,118761551667348),(1008,1139548161054310509),(1009,139104663568468),(1010,262470492037476332793191841836),(1011,1031448573777354885),(1012,7305671843998910709895),(1013,139105000005806),(1014,972861642219094152),(1015,84122639433780),(1016,1139529467276443796),(1017,1253428),(1018,118761216065669),(1019,1067421839351357493),(1020,118761685926023),(1021,1026904286045216792),(1022,1745043),(1023,14295416979),(1024,130857387475113),(1025,73752334192276673131741332),(1026,92369245610068),(1027,1013428677844189334),(1028,1139532766213980314),(1029,382843355748802580),(1030,1035947774888738918),(1031,127006479278144),(1032,1031448573777313925),(1033,127006948868228),(1034,1040457422299537541),(1035,7305671852795540676743),(1036,292763115857379348),(1037,123709488234656),(1038,1139548160517644349),(1039,1026940575633997924),(1040,137453853434066),(1041,1139544861513105613),(1042,9335151503865355395219),(1044,1126034062429536443),(1045,140754200461525),(1046,16845750444),(1047,562985691106377760),(1048,1153060609606721710),(1049,262474421489161483201370275844),(1050,414377898519330836),(1051,53330676531217),(1052,123709689569413),(1053,626473226744607859738711400481),(1054,563017029805252677),(1055,88255274473445787856699396),(1056,103366643679372),(1057,67623992074260),(1058,4612100396326712680473),(1059,58035080926042198874169369),(1060,563009333223923732),(1061,4612172464368527114300),(1062,65289336752464527927345286),(1063,1794258),(1064,1794263),(1065,936845489248239752),(1066,382835108740366361),(1068,1747442840008957956),(1069,122056529330323),(1070,238708374114467845),(1071,4612122915425703338009),(1072,15972917343),(1073,17181941998),(1074,136348636741648),(1076,563000534983155732),(1077,1126034062429560979),(1078,486445940870750225),(1079,120409141018772),(1080,68727664844892),(1081,2072801),(1082,68727664451629),(1083,136903761657952),(1084,136904701681871),(1085,486445941139071012),(1086,118761551200325),(1088,495453140528291910),(1089,4058752127208035762198),(1090,7674638264415596716168),(1091,127008962560166),(1092,846771848440086673),(1093,16779059393),(1094,118761685827731),(1095,495453140528439334),(1096,15504023727),(1097,1153045214162165920),(1098,68727664844860),(1099,1071953480082833553),(1100,8486529193585601749044),(1101,936845490254913671),(1102,1040450275138142343),(1103,16779034735),(1104,127008962560169),(1105,1071978770998018193),(1106,8301994194459203772564),(1107,32039670540121858879045636),(1108,130307430383781),(1109,1382790498151249048522658191463833430554361860),(1110,15053020599039849799746),(1111,495453140394049613),(1112,32989308690452),(1113,16980336855),(1114,3173137230899041058820),(1115,139102651064468),(1116,14430150837),(1117,981897982156210240),(1118,382835107532316694),(1119,7674638256168252833925),(1120,936845490254913669),(1121,16980361409),(1122,130299510718544),(1124,16711483456),(1125,53332018831392),(1126,7181500496),(1127,16980582625),(1128,936857587298934929),(1129,10847153946333888954391),(1130,138553766912067),(1131,563003285440167968),(1132,16912310332),(1133,7231862348606625349765),(1134,8389484636),(1135,972895730905170070),(1136,68725651243067),(1137,122060488835222),(1138,1098981675319459988),(1139,140750441906352),(1140,127008492937429),(1142,122060220833942),(1143,563000535318634528),(1144,68725651284027),(1145,292747721150988305),(1147,35738154639377),(1148,262473817100029646078455365636),(1149,3837386691975785865248),(1150,97927603561242183510564868),(1151,486445941273698372),(1152,168797668150216573936684183442075429158916),(1153,454892702778163205),(1154,563009333223759925),(1155,130857387704535),(1156,1026913631894052916),(1157,6494042131851214160008),(1158,67623992074276),(1159,9298285049410932687040),(1160,14429864102),(1161,58830852235332),(1162,123615875086315979421130761),(1163,477416199010238508),(1164,15973769438),(1165,14905446628856040955950),(1166,53332488609824),(1167,2039915),(1168,563003286044188704),(1169,8523395679381877997718),(1170,3984965149814424215629),(1171,68726725247067),(1172,972886384317898905),(1173,6493974569610130817159),(1174,31435871794158843363450912),(1175,436884902144081945),(1176,3689691126247949647876),(1177,7084310912915574169664),(1178,98414478770258),(1179,120411020517574),(1180,454914145603756037),(1181,563017030878896181),(1182,1126003272882438316),(1183,9445746397715736682656),(1184,756688859836784772),(1185,127008090284179),(1186,16711680064),(1187,8264952076524132671509),(1188,563007134804508732),(1189,125909249466501),(1190,4612154448318535573557),(1191,563005484933062709),(1192,125355600846953),(1193,16980492481),(1194,788217906056052881),(1195,126459139006569),(1196,950343643813716100),(1197,1026943868463816800),(1198,108864805601361),(1199,1139544861311647922),(1200,126455112474729),(1201,1099008066954502308),(1202,1121526065091354820),(1203,11275526276),(1204,99517077823622),(1205,3911002512240713015340),(1206,106114147688464),(1207,16980541633),(1208,1099005318040723589),(1209,16644579448),(1210,423386199231766547),(1211,932333093527847048),(1212,59380540940324),(1213,130857387548838),(1214,9224471042172816867506),(1215,9224493560170953719986),(1216,1098997070630109317),(1217,1153043562142892182),(1218,14497259653),(1219,16711483416),(1220,981897982155882520),(1221,123709958054033),(1222,1013431976445870225),(1223,50583374045252),(1224,15503999183),(1225,8449559153044570308740),(1226,140754468831425),(1227,1040450275608395912),(1228,1139548160517644476),(1229,127008962683044),(1230,129757741752484),(1232,16980582622),(1234,1153045214162190481),(1235,999917878962176135),(1236,130307430326444),(1237,140752589668568),(1238,6308945987),(1239,33551491928950896100589612),(1240,139102651064525),(1241,53332622385169),(1242,127008962322567),(1243,1139548158973935725),(1244,1013431976446238880),(1245,16711581748),(1246,1098997070629601427),(1247,140754200338657),(1248,1031443076219043987),(1249,1099005318040944804),(1250,127005606903977),(1251,16980287681),(1252,130857387614374),(1254,123709958062288),(1255,139103590523025),(1256,7674768869354546274440),(1257,129757741613093),(1258,120411020517526),(1259,999919528296767638),(1260,127006881996966),(1261,5839020054),(1262,16980492510),(1263,16980361327),(1264,16979451999),(1265,972891881876037785),(1266,16980386003),(1267,127005539770518),(1268,779215655408902277),(1269,436884902009765905),(1270,16040902799),(1271,1135012671898681519),(1273,1126030754565472278),(1274,68726389776420),(1275,125908377297060),(1276,130857387729111),(1277,1071978771534889110),(1278,563003285574426644),(1279,125908377288852),(1280,1130537661184376980),(1281,9003042556543770403012),(1283,563003285440184340),(1285,7674633757517434462344),(1287,1153045214162182304),(1288,2515281262251981731508037960171586),(1289,981897982155816976),(1290,32946955232168386186657838),(1294,16980386014),(1295,124808865546388),(1296,53332622811168),(1297,12876304794493026664514),(1298,7896165820435117408342),(1299,2435177404754204606468),(1300,2435051291319650533380),(1301,2048686794074116257398055810179078),(1302,3910970977696532979718),(1303,1008926177124515936),(1305,495453140528029734),(1306,122060287959187),(1309,125908377288725),(1310,8449568167930473160726),(1313,1139548160517439667),(1314,468429893160902701),(1315,562985691710398512),(1316,743153319124181090),(1317,15089914069593136472110),(1318,4612122914324849532953),(1319,436884902143983641),(1320,32038674276312695781498884),(1321,999917878962077849),(1327,14899929301),(1334,123315045764145496331927584),(1335,15089828501747556081668),(1336,68726724976693),(1337,1841981044291584004),(1338,123314344747336649186754592),(1339,108307734503444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536143,get4 s2536143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6407a81990805 0xb8c2c785a70f32 0x19d218ac9510333 0x100e0c788c11136) (w 0x95c03481db00b5 0x266439882130cea 0x100c11f82f70572 0xcc4080818f0ffe)) (q (w 0x28441f08415082e 0x12ac25683b90776 0x1bb402985b31442 0x61c17485a70df6) (w 0x95e07e838e80b7 0x259c20183d10cc5 0xbdc11f867b10d6 0x1a640c786b5030e))) (q (q (w 0x16a42c785a70f32 0x259c33d44dd825a 0x131c26e82b90e62 0x11d40c78257025a) (w 0x1a6418a86b500b6 0xb8c4a885a70f32 0x288c23942578b1e 0x11ce0ee89d8862b)) (q (w 0x13762a183330f6d 0x103e1ec840f1479 0x7bc05d82351145 0x1064068805d0662) (w 0x8d604e8131026a 0x8d22a5c0f50801 0xf2c08342358796 0x11042a5455787a2)))) (q (q (q (w 0x157612b854b8646 0xb8c35a805b0d31 0x16e25683c50aba 0x27411a810102f9) (w 0x16a420789cf020e 0x1e6434c818f08ea 0x95c2c786b50b4e 0x16e02d855d05c6)) (q (w 0x1ad211ac58f0a0d 0xb8c02d81870332 0x161413d89fe80b7 0xfa41f383488333) (w 0x208c4c8894b0332 0x169c262899b025a 0x163c2ae850d0df2 0x278a02dc05b04ae))) (q (q (w 0x208a0ccc3230882 0x63411a42578afe 0x9ee14a805a846b 0xb8e2ac83850629) (w 0xe1606c80d30bf5 0xa12171c2e3095d 0x103e0e584ef126a 0xa1436e825908dd)) (q (w 0xbdc0e88555048e 0xd6a277c2b90c32 0x9bc4bc45078646 0x9be2aa855105ee) (w 0x964137828b0509 0x141c36284c10ade 0x105c20a81010662 0x1ec50883e1089e))))) (q (q (q (q (w 0x169c3cc83bb0d2a 0x16c2c780530b66 0x4b436386c90d76 0xee4510827b04da) (w 0xa2e3e584ab095a 0xa2c35b828900b5 0x1034279428b84f6 0x1bf4371440d8ad2)) (q (w 0x154625785590456 0x734120822905e9 0x8a62a888ad0c6a 0xc8c1dc88c509bd) (w 0x13d436284bf0a0e 0xcc419a8229111e 0x11dc23c86c90d76 0x13e402282288aa3))) (q (q (w 0x1ec20685510832 0x4b436387990d2a 0x1b2435d805b0b1e 0x150423b84790f96) (w 0xa2c23a85a70bb2 0x11602d828904f6 0x9d4139802301c5 0x148c4d7855a81c7)) (q (w 0xb0441d8999077e 0x38c15c82ed0576 0x14c20b87a507c2 0x4b436386bb0b1e) (w 0x1f2c02285a70d6e 0x81c34740e384f6 0xf440d4808b01f6 0x1ffc24a849d1312)))) (q (q (q (w 0x6a603d85a70cf6 0x40420d833501c5 0x1a540c0805b0352 0x4b436380450312) (w 0x195a071c7cb04f6 0x4843e1868f047e 0x19ec2a089ed0236 0x11d425285a70bb2)) (q (w 0xa2409680e30d8e 0x1140c081890d2a 0x11613d805b0f96 0xf8c071c0d91451) (w 0x26b420b8131026a 0xb3a0d4c41b066a 0x141c505873b0c32 0x271c3ff869d1266))) (q (q (w 0x4042c783310d0e 0x234c28a829a8453 0x10542b483e109e6 0xeec1e281a90452) (w 0x26b42568a210772 0x16c0e7804500b6 0x8a64e38724839f 0x4b402d81cf0461)) (q (w 0x3c1a441cf84f6 0x10541f08a108463 0xd260ea88168517 0x130436e826f0add) (w 0x1cc41a4867e84df 0x21ac353818f09de 0xd262d3858f098e 0x1ec03b87ff0029)))))) (q (q (q (q (q (w 0x9bc1a4850700da 0x1044508844f081e 0x16c02985b30662 0x163c2d387990772) (w 0x40c08281010776 0x28844d6828b008a 0x163c3cc81a90776 0x14c02284ad0956)) (q (w 0x103a137c5a70b66 0x145c27984f50822 0x40413785190a2a 0x4b42c787990352) (w 0x169c02281cf04f6 0x10c1f186108353 0x4c420b841b0032 0x2742137c9ad026a))) (q (q (w 0x127430c8787059e 0x63c225867b1416 0xee451089ad1422 0x1ec25683bb0956) (w 0x4042d387990d36 0x16cc029871304de 0xf8414d88d28517 0x141c19884150ad2)) (q (w 0x1a6c03d826f0516 0x6a438987990776 0x16c2c780530b4e 0x28844d6827b025a) (w 0x1140e784ad0772 0x21740d7837e8353 0x56c04c8080839f 0x1fac3ff82cf0e62)))) (q (q (q (w 0x404198861903de 0x63c20b84151416 0x1aa403d8a1107c2 0x16cc2d383bb078a) (w 0x26b402d858f00a6 0x12ac25683b91442 0x9ec09681a90f0a 0x6c33488d282b7)) (q (w 0x4c409b841314de 0x11dc23c82e28353 0x6a631a81a884df 0x6a406c80d30f25) (w 0x11dc456826e8353 0x1c9a0d4c40d0352 0xc14279428b9186 0x150414581a90602))) (q (q (w 0x11d402985b313ba 0x11d42d98607008a 0x27840d4428b82b6 0x16cc029804502b6) (w 0x4d407181308353 0x684209833504ba 0x145428b840d09e6 0x163c2d387990352)) (q (w 0x38e022828b02b6 0x13ca0d4c1d1112d 0x746180830513be 0x2ec30c87eb059d) (w 0xee403d818f1416 0x1e6434d826f0537 0x169c2ec854113da 0xa2c0e880e30e26))))) (q (q (q (q (w 0x16c2c780530b66 0x56c23a827b025a 0x1aa414d82e281c7 0x17642a089ed0f32) (w 0x1e1439f85a70452 0x11d423c847701c6 0x14c2d9812d02b6 0xa2413d805b0b1e)) (q (w 0xc3c40140e380b6 0x148c37284d30356 0x56e260858f0b92 0x74600d801d09b1) (w 0xf4445d839f0b51 0x271c2d38a0b0c2a 0x13fc29e422980f6 0xb3c342873b0712))) (q (q (w 0x186407d80ed1332 0x1ec114851d0fd6 0x163c2d389c70d3a 0x6140c3818100b6) (w 0xd72022c04501c6 0x1f407483231026 0x137a071c8150882 0x1b1a074c389070e)) (q (w 0x142c39142298a1a 0x95c299426f8e4a 0xd741d2834d0022 0x110403e81990542) (w 0x255c11483230b1e 0x16040f282848333 0x9ee286872484af 0x287a145c28f00b5)))) (q (q (q (w 0xc8c0dd87d901f6 0xa6e02d804512ae 0x9642c18a3b04ed 0xa14090830a859f) (w 0x163c2d3886b0b0a 0x1f640d581e5059e 0x16c144822d0536 0xa12171c04512ae)) (q (w 0xc34080834983aa 0x287c06880ed0262 0x61c14d82e30b02 0x664191828b04f6) (w 0x16c02289570816 0x6662878722808b 0x11411a82890259 0x6e4096404580b6))) (q (q (w 0x1bd202dc99b01c6 0x65c37540e3808a 0xa2e2d98672832f 0x1b8214dc0450dea) (w 0x15ac3a242e393ca 0xdfe1f3884e869b 0x169c3f5861505e5 0xe7e090828485e7)) (q (w 0x7121d2c28f0535 0x1b0a0e2c3a5008a 0x12c21d2c045046a 0xe94207c58f0326) (w 0xf8c08189f2874b 0x1edc19a8a26889f 0xabc2b744b1911e 0x19ac17383e10562))))))) (q (q (q (q (q (q (w 0x2e00585f10ca2 0xabe08283350835 0x113c51783790015 0x1cdc2e7849d092a) (w 0xf8c4ba400b8ee6 0x113e44f84b085cf 0x13043a287370016 0x73c06c86908017)) (q (w 0xabc173800b09b3 0x1dcc260874509ba 0x34c175400b8e6e 0x136425842eb84ba) (w 0xcd40e6863305d6 0x13043a2888f0f6e 0x176423a800a839b 0x1cdc0e6854110c6))) (q (q (w 0x56a005c5a70ee6 0x2c38682e101fa 0x1862005c0450b4e 0x8fc0c0878f0352) (w 0x18b417782f101a2 0x12c42fb85411236 0x1a943b9873705ce 0x1cdc227415b8ed2)) (q (w 0xaac22a81f48353 0x314162856f04ea 0xf8c081825d01a6 0x16cc0ad84750352) (w 0x56e2d387730982 0xc4c33783c71075 0x36426b862d0b56 0x13040ad81af039e)))) (q (q (q (w 0x169c26e87730e6e 0x11d444f415b8ed2 0x1400082af0962 0x62d3873702b6) (w 0x151430c89b70ab5 0x163c00082210482 0x1c32000c0450b4e 0x11400580010512)) (q (w 0xa6c0e28957081e 0x67c4c64001874a 0x402282bc800b 0x138c05682568003) (w 0x28ba005c68109be 0x185429a82f30b52 0x169c19187eb0016 0x7b2005c0450b1e))) (q (q (w 0xb8c00540ad84b6 0x1dc2000c0010536 0x2e0228001081e 0x2c02282e30ee1) (w 0x8d409640018002 0x38c144800b8002 0x1724454827e808b 0x1a7c0ef82de81c7)) (q (w 0x15fc1f3831d01c6 0x1fc4200857b0b06 0xe7a071c43b0b1e 0x3f4071415b83c2) (w 0x38e022800b0002 0xd5a032c0651255 0x3bc185867d068a 0x10ec45286e10542))))) (q (q (q (q (w 0x14dc00581c1008a 0x266c19184df00b6 0x163c00080e3098a 0x13f41d6854e8003) (w 0x15ec16a84290472 0x1082005c5d50bae 0x1bea022c4870866 0x1d9c3c2877d0caa)) (q (w 0xd04219835680b7 0xc3c3c288cd0772 0xd0446840e39226 0x23341dc83c50d56) (w 0x244c18780e30ee6 0x1e1402d87670df6 0x247c287878c81c7 0x20aa02dc0e300b6))) (q (q (w 0x162c47482810b9e 0xcdc37e866481c7 0x143427984f50092 0x145c28a81f106d2) (w 0x16e02d891f0f1a 0x3be1f2842b0841 0x6a6389893b0e4d 0x71638e80010e3d)) (q (w 0x68a0e6c24b0ac1 0xa120d1c56d04ba 0x14c385405980b2 0x437841df8e12) (w 0x1a0a0f8c05303db 0x1bca0fac00100a6 0x14c37941f183e2 0x10cc242893e846b)))) (q (q (q (w 0x8d611a86f084af 0xa063ce805306d5 0xa6e093811f060d 0x6609a80190261) (w 0xa8647788f10c75 0x23e2155c4871439 0x24e40988137007e 0xb7e2d385c8857b)) (q (w 0x6ec272802f03d5 0xb8e231836c805f 0xfe401f801d114d 0xbae098813707fa) (w 0x4d4020804309ed 0xc2c21040418dbe 0xc7c4a842ef8612 0xc4e010871e85e7))) (q (q (w 0x156219bc3bf115d 0x178416b4369935e 0x159c3fb84e285af 0xb0c13c82750356) (w 0x14c0008752873f 0x125c2488786874b 0x1c2c00081de875b 0xebc1da89fa83bf)) (q (w 0xfe21dac17d075f 0x191412643c787be 0x15842ac82270c6e 0x249a207c525057e) (w 0x16dc13a442188c6 0x4942be442b8ace 0x61c21c8988889f 0x10a42128489145e)))))) (q (q (q (q (q (w 0xdcc1848375024a 0x10a222ac30b06de 0x135e3d984b18936 0x136618583090089) (w 0x1092040c50d0101 0x13be1858309085a 0x13bc23a89210d05 0x115418583090852)) (q (w 0xdcc26c8a2f0d12 0x1366092837506de 0x1364130859112bd 0xbba26cc30d0616) (w 0x22f434142ef885a 0x1364349845505de 0xc2425881010936 0xc2426b42ef8616))) (q (q (w 0x1a3a22ac40b0616 0x19d2177c45505de 0xdcc17788bb051e 0x22ea22ac36f06ea) (w 0x26c16644d78546 0x143c314881e89b3 0x13f62c4862889df 0x18a421f81f50e95)) (q (w 0x13fe186859307fe 0xf5c0c2865306b5 0x245c1a94515802a 0x89c31b8645049a) (w 0xee42ac85610a62 0x1454052807b06b6 0x19d418483070ce2 0x14942878a71145e)))) (q (q (q (w 0x11543ce81f50d12 0x1d2c1ba836f06e6 0x145e23c87e48a2b 0x12b423182430492) (w 0xf143d783c10ac2 0x118c28b4243830a 0x12bc256822708d6 0x2572113c5590ac2)) (q (w 0x5403d8309060e 0x1a242928a710486 0x11543ce850f03ea 0xdcc1ba867105fa) (w 0x89a124c67506de 0x19c412485610a62 0x14942878a7105fa 0x11543ce81f50d12))) (q (q (w 0x89e1ba836f06e6 0x21d416381ad1219 0x15ac20782728493 0x14942b184d5094e) (w 0x4ac20b42498492 0x17042b2842b0946 0x1452139c525112a 0x61c124827304e2)) (q (w 0x14945388243044e 0x1a3c0fa850f0d12 0x10ec220874b145e 0x1e7417e8671087e) (w 0xdbc1b9837508aa 0x22ec445851483eb 0xdd41b783730586 0x2622113c0d10c9e))))) (q (q (q (q (w 0x163c34482271252 0xffc20085710b16 0xc1c27f867f03ea 0x11543ce830b0612) (w 0x19d41b7837306ea 0x1d2c040847083eb 0x19c4186881f09fa 0x1a0c33a8309060e)) (q (w 0x11540fa82810f3a 0x89e1b9836f06ea 0x1d2c238859909dd 0x1e741838671061a) (w 0xdd422a82810d06 0x135a121c37306de 0x111c517868f149a 0x89c26482430886))) (q (q (w 0x1a24341867504da 0xdd422a81f50502 0x82113c37306de 0x11543ce83090102) (w 0x19d41b7837306ea 0x23da040c1f50d06 0x5434282438586 0x1f403d82a30d1e)) (q (w 0x89c04086d906ba 0x19d40fa82810d12 0xdd422a8309060e 0x1a4a00ac36f06e6) (w 0x161200ac0150512 0x10fc1ff408184c2 0x5600a867483eb 0x26aa113c47f134d)))) (q (q (q (w 0x280c31442498bba 0xa0606985ee84e7 0x7ce260874503e5 0xac439e820114a1) (w 0x240f982f705e2 0x2942004c4c10006 0x24b20f9c2ad0006 0x1352151c4c10e8a)) (q (w 0xa8c16581f30b6a 0x114c00482ad148a 0x34c061856f0342 0x52004c4c10262) (w 0x19f400980c3801e 0x12f424081a1879e 0x110c2f084b7141e 0xab6034820683e7))) (q (q (w 0x1f9217ec59312c5 0x11ac25743078546 0x260419181c6861b 0xe401a437387fe) (w 0xdcc1918992806b 0xd601a81c70b16 0xe6105820505ed 0x5aa0e3c225122d)) (q (w 0x275a102c163056a 0x16244e1420b88fe 0x80c1008278856b 0xdce03586928407) (w 0x1a6a087c10f0849 0xcec007437580f6 0x209408b400f8cf2 0x76422687cd0d26)))))))) (q (q (q (q (q (q (q (w 0x8b42c684c512e2 0x1c3a08bc74f0dd2 0xe0410e41d9933a 0xcee078813c843b) (w 0x23b4249800f0849 0xf0609283e51362 0x137a207c7f50d25 0x1d141918593097e)) (q (w 0x109614786e8882f 0x10ae292850911fd 0x582226c3bb08f9 0x9ac0674161828e) (w 0x114e092842884d7 0x11c6092819102f1 0x1e6c012804701c1 0xadc3c340e1882a))) (q (q (w 0x2a438144d78792 0xe8e1d185d88153 0x184055801f026d 0xc8c2bf84fc803f) (w 0x762055c43f080a 0x7320ecc5230a4a 0xf54387869b0a4a 0x73628683b90dc2)) (q (w 0x26ec38a811703bd 0x1c0c2c6896e822f 0x4740918454880b 0xec62ef83b088ab) (w 0x109c034811d0029 0x1c540ef835f0fea 0xa0c2c244ef9376 0x13f63c383eb07e2)))) (q (q (q (w 0x131428185471046 0x77c2c6834113f2 0x13fe2d389bb0e2a 0x77c2d3858d09f9) (w 0x10a227ec9bb0e2a 0xc2a141c5830506 0x75405b84e50066 0xa940f381e503d2)) (q (w 0x16141f689dd13da 0xf2c2d3858d0506 0x72c27c833109fa 0x169c3cc869b05d2) (w 0x45c21c84330e1a 0xeb427f8711080a 0x1c540ef858d1046 0x4940ef40339376))) (q (q (w 0xa120f3c9bb0e2a 0xeb40f384290b06 0x1c540ef858d1046 0x1ba20f4c0331376) (w 0x32c11f8309005e 0x1614291845f0ab6 0xd3c20e800f09be 0xeb401981e90686)) (q (w 0x77c08b858d1046 0xbe4dd87150b4e 0x13cc198849b08a5 0x45c0ef857f097e) (w 0x26ec38a84ff0e22 0x118423e402f805e 0x273c1d685d88067 0x15042d387990d36))))) (q (q (q (q (w 0x77c219870d005e 0x1c54202858d022e 0x232c019402f9376 0xf2c2774033895e) (w 0x77c428800e8197 0x1e1a0f4c9bb0e2a 0xeb40f489370196 0x1e6434d81df005e)) (q (w 0x1c5420285a70b1a 0x1a6c4e781171376 0x10142d3858d0f32 0xaac386402f822e) (w 0x26ec38a81df005e 0x1260248a2c805f 0x10cc2ee83d51349 0x61c0c1869b0e1a))) (q (q (w 0x32e4dd871503be 0x13042a089070e21 0x14a4522855b097e 0xa0e38982ca83d3) (w 0x148c214857505bd 0xa0c117855b0936 0x7a415c82a90682 0x1c3c0f382f705ea)) (q (w 0x1c540ef8117005e 0xb2a141c5b31376 0x7a414187110546 0x1c4c17a82f70552) (w 0x45c01781df0e1e 0x7a62d989bb0e2a 0x72c2a98a4903d5 0x1c4426084f70f6e)))) (q (q (q (w 0xeb421483310682 0x77c017870f022e 0x8fc0f389bb0e2a 0x92c34d86e900f6) (w 0x2240a9809e805f 0x153405b80bb0c32 0xfac3c383cb075e 0xeb401785d90b06)) (q (w 0x1ec11f81e70b4e 0x77c125869b0dd2 0x214a017c9bb0e2a 0xbc1e8807b0116) (w 0x8fc125869b0dd2 0x1d44ac402f83d2 0x27c19d8014813f 0x10e43d887b507da))) (q (q (w 0xbc0c080cb0d6e 0x26ec38a81df03ce 0xbc3268702805f 0xbe4dd871503be) (w 0xc8404fc08f0721 0x32e0c382f6816f 0xfda08bc18f089d 0x141a0f3c0db114e)) (q (w 0x3b420341e9867e 0xa0e2c9832307d2 0x1fb2165c02f0e2d 0xb3442043098fde) (w 0x7d2128c25104aa 0xa6c3e741f58b16 0x364140429b864a 0xab61e882ac8503)))))) (q (q (q (q (q (w 0xcfe0c7860904a9 0x106c20a856911a5 0xcac0438390875b 0x1d34000872e810f) (w 0x5de1a281768657 0x1394270838d0a7d 0x131406682d304fa 0xfa42bd81f90b2a)) (q (w 0x20b42c240cd87da 0x16542628261019a 0x9fa066c1f903f6 0x6fc270821b01d6) (w 0x98426281dd03fa 0xa12075c0cd0b2a 0x3ae0758261018e 0x6fc270821b04fd))) (q (q (w 0x46c2e241f98b2a 0x33407581f903fa 0x5da066c261098a 0xca433a40eb898a) (w 0x13144a580cd01d6 0x3e607c803a819b 0x7e61208247122d 0x7ee37980210de1)) (q (w 0x1c2438a80210e15 0xb4e2c183fe84fb 0xca614282610549 0xe3638786e70e2d) (w 0xebe2bc85af0a01 0xff21fbc59312f9 0x51c0bd41e783ce 0x107612880bc880b)))) (q (q (q (w 0x922227c4890a41 0x163441142498902 0x89e1f5822688bf 0xdda087c3ed021d) (w 0x12741da43778b1e 0xd621f8034876b 0x15f226bc3cf09ad 0x67412844df831e)) (q (w 0x9460698450833b 0x102150c8dd0541 0x3b43ef40418a16 0x13be286878a88a3) (w 0xe04099863d0dad 0x13f63ea83db07f2 0x1e6c001839b05b1 0x1c5a16cc6d709fa))) (q (q (w 0xb621cdc6cf01ba 0xfe41c0846503c6 0x33437480dd0faa 0x258438086b50992) (w 0xa4414789510df6 0x78e01083db00a6 0x37427eca77073d 0x140606686e889ff)) (q (w 0x2584029870109fe 0x141e01086eb12a2 0x844b0850112a1 0xfd41b289048a03) (w 0x5aa1b2c2c3061e 0x85e10b8205042a 0x5b6368816d0409 0xd561aa87470279))))) (q (q (q (q (w 0x197c24080130029 0xc9c1aa84b51322 0x85c0b684e305e6 0x9b40cd84fd01a2) (w 0x141c35a84450a02 0x258438084c50dd6 0x14c0f1802112a2 0x13ba10bc2950337)) (q (w 0x8402987a9019a 0xd5616484c285e7 0x106408081050206 0xe6c45081d70662) (w 0x13bc26482f30e2e 0x84367874d0f52 0xd52179c05307b6 0x4040828103101e))) (q (q (w 0x119439386b905b2 0x1f541fc84fd0702 0xd5626486d507b6 0x1a3c20c826906cd) (w 0x22840eb81770662 0x34406e8363098a 0x85c17983db06aa 0xd5602981e30336)) (q (w 0xd5413d84ff0451 0x66c10b82f30042 0x41416c435583c6 0x1f541c084cf0346) (w 0x198446c827904ea 0x1fec16180dd108a 0x8436a83550332 0x66c10b82f300a6)))) (q (q (q (w 0x66c48481a383c6 0xcc445041e38042 0x85e0f1819b0dae 0x85c16cc2890459) (w 0x85e0d1819b0042 0x15dc13489710029 0xb64262817713ce 0x66c01082170202)) (q (w 0x6a20cdc1e30346 0x51406141a38a26 0x85401d41a98292 0x78e1c3820502d6) (w 0x1cac38e819b0e3d 0x85e19384e4842b 0xab216cc4c50f99 0xf5450942ad8116))) (q (q (w 0xdfc247851b1372 0x26f2179c43b0e52 0x43ab435581da 0xf24406436780a6) (w 0xd9c35e8788870f 0xe6e3b280530eae 0xe1c25a43f58912 0xe1e1cd81931166)) (q (w 0xe1c242847f1019 0x64c4dc43878736 0xe1e1c383f50833 0xe1e1c384330735) (w 0x1c020f6c1ed0e01 0x1d419d439b852e 0xcee1f386e080eb 0x1e521fac0d10801))))))) (q (q (q (q (q (q (w 0x692222c39b0336 0x7423385f10696 0xfe4081810500ba 0x1f541878131026e) (w 0x11241ed874d0f22 0x1de420583f30252 0x118448041a5888a 0x1e6c2558047072a)) (q (w 0x1e4420a8a21095a 0x11143bc83db0e9a 0x139c09a404781b6 0x24c1ed8a6f0f26) (w 0x354023847908ee 0x1d343c881a501b6 0x11e222877907b6 0x24e396828f0e01))) (q (q (w 0x11143bc8047030e 0x5241d140478ba2 0x12542ea41a58b5a 0xa5c02343958b5a) (w 0xe2c3cb40478e02 0x2cc0be80bb092a 0x124c22940b3874e 0x142c47f438b87d6)) (q (w 0xdb4456830c8747 0xc36536847908ee 0x235a1d3c64710b1 0x97c20a4445830e) (w 0x1f9432e88fc84bf 0x79a1bdc37b0c7e 0xe2427141e78e36 0xd0c03c884c8713)))) (q (q (q (w 0xd44fb4079884e 0x11a44c7403583ea 0x11263d0828483eb 0x10cc26b888d081d) (w 0x9a408d8284881f 0x1604142445383ae 0x119609081d702ee 0xf0c1cc81e70e11)) (q (w 0xc3c192805f045e 0x4d4051855b0ac2 0x4c4068803b05ea 0xbc38b87050e26) (w 0x150422441e78306 0x14940f381010ab6 0x84c340870f0e9e 0x7ac34d823f0422))) (q (q (w 0x1a4c0da807713d2 0x75c0ff845308ca 0xa3c381802f0e2e 0x1fcc35b89bb0e2a) (w 0x79e20d870a836b 0x1764198834108ea 0x79a108c54908e6 0x200423a841f0662)) (q (w 0xa1408083af0bb2 0x79e0da81d7138a 0x7ac34d803102dd 0x156411f824b0772) (w 0x205438785250ab6 0xdea018c9bb04fa 0x134c1dd82470482 0x1494386855b0ab2))))) (q (q (q (q (w 0xd0425f870f081e 0x150401887cd0caa 0x8440fe82a703ce 0xbc38b87050e26) (w 0x4041d7828f0e06 0x6d40eb89c5050a 0xc603b8017001a 0xcc438586d70e11)) (q (w 0x4044508655102a 0x6d40eb89c5050a 0x3241fb870882df 0x5bc19886930dae) (w 0x4041d788a1136a 0x6d40eb89c5050a 0x92c1ba81ea8193 0xc42ad81c9047e))) (q (q (w 0x324387874f0a4a 0x1c5c0eb81e70a82 0x1c541478703005e 0xc2064c1b51376) (w 0x47c32a82ef0e9e 0xa14064870b024e 0x26ec38a81b5138a 0xc6147870303ae)) (q (w 0x20a2064c2d50bb1 0x17a20b7c1fd105a 0xc437441b58b4e 0x1e621c80788063) (w 0x64c2f441c98232 0x15ec24d85d50cf6 0xfcc13e812505d2 0xc411682cb0b66)))) (q (q (q (w 0x17a20f3c9bb0e2a 0x126c211800b0866 0xb2c2d981e7024a 0xc41f9822d04fa) (w 0x79e17489bb0e2a 0xdca108c1930a35 0x1c24220830900ea 0x261213ec7fd031a)) (q (w 0x46c34982a78876 0xb2e0f387090242 0x44c0f3827d0e11 0x23b2177c6b704fb) (w 0x17f2184c1250936 0x17a434d85d7031e 0xdce38689bb078a 0xba4018802f0152))) (q (q (w 0x7642ac40a98e1a 0x175c16a854103ca 0x128437485e90baa 0xba401787170152) (w 0x79c38482ef1376 0xc4388850d0e1a 0x12b2054c9bb0e2a 0xbc0c380a906e6)) (q (w 0xc438682ef05d2 0x63c15686928153 0xf142fd869b002e 0x12b43c387fd061a) (w 0x127424a82e7055e 0x1c1438980a908ea 0x1c440178717030e 0x1c3417783090e16)))))) (q (q (q (q (q (w 0x2a60f387090062 0x2438783630549 0x184c07283e305ce 0x1c4c286830d0a3e) (w 0x6409481e70e0a 0x1c5c0c3813101a2 0xba40188711005e 0x1a4c4dd87150e1a)) (q (w 0x404090811b0013 0x1c24184870b0152 0x1762017c2ef03ce 0x150418783ff0ae2) (w 0x226426087b70dce 0x1c5c21d86e10e1e 0x1c240178475143a 0x1c54018871103ce))) (q (q (w 0x4c435b40a99376 0xd640c080d100fa 0x1ba418784b50802 0x1c3c26086e7039a) (w 0x10ec4dd87150dc2 0xcc4077870b0826 0x1c5c01887110152 0x1c240178475143a)) (q (w 0x113c38440a983ce 0x322072c02f03ce 0x13cc27b85410396 0x4042b4822d0193) (w 0xc4388841b082a 0xbca077c9bb0e2a 0x4da0ecc1810306 0xd6402e81d907ea)))) (q (q (q (w 0x1c2c07783310876 0xbc35b80e50152 0x1c52054c1e70e12 0x1c3c26089bb071a) (w 0xc3c0e680a881df 0x79c38486e101de 0x3940ef8717005e 0x26ec38a80310e22)) (q (w 0xbe13e802f091e 0xa92054c0770549 0x26ec054869300da 0x1c2401783e905d2) (w 0x1c62054c7f303ce 0x1a4c1a489bb0fe6 0xb2c01783e90b06 0x19da072c1e70e12))) (q (q (w 0x2a4072800d064a 0xbc1f280310876 0x174a054c1e70e12 0x77c2bd82e90bd2) (w 0xbc4dd871507ca 0x150405481e70e12 0x1f9c3878899111e 0x1c440e581d50d26)) (q (w 0xbc1f4857f0062 0x26ec38a81e70e12 0x48400486b68063 0x1c2c1f481010226) (w 0x79c384802f07ca 0xbc2c182850152 0x1c0a004c6e90062 0x15ba004c009084a))))) (q (q (q (q (w 0x123c108402f8822 0x2a628787628063 0x1e72072c3811079 0xe9a077c4810916) (w 0x6744854025804a 0x44408541cd859a 0x44624e881e8217 0x63c3ee817d0292)) (q (w 0x33a0ecc08b0216 0x7f433f83e70566 0x27404d8099103e 0x48433f40cf82ea) (w 0x4420f3c7fd03bf 0x79c067411186fe 0x63c044808302be 0x207a067c08b02b2))) (q (q (w 0x207a0afc483091a 0x79a108c4990926 0x26c0c7817d0106 0x8b40458110845b) (w 0x79e0f381748223 0x22408881fd028e 0x21bc40f809d0106 0x33e045818f019e)) (q (w 0x2640ab818f03cd 0x20c06780ed0cfe 0x44614386ca819f 0xb32058c0b1067d) (w 0x55e0c7815912aa 0xf6c0298a070f05 0x33c3aa815f0ede 0x44404582110ec6)))) (q (q (q (w 0x44606787550252 0x11d4088839d0e45 0x8443b180530f06 0x1d54045815f0ede) (w 0x76436240cf819e 0x9aa088c083019e 0x7f433f845901ce 0x26c04c8173103e)) (q (w 0x42c0458089013a 0x44404180cf0d8a 0x19fc2d8814a819f 0x26c04c881f03fa) (w 0x20c0458089013a 0x5140ef410b819e 0x63c085817b02fa 0x1bda067c0cf0106))) (q (q (w 0x1d8c0cd8781052e 0x1b14526876f0912 0x58c07680e70eaa 0xb4430c80090f06) (w 0x46c0bc81750136 0x42e0a280cf031e 0x26c0ba80c702c5 0x63c0858723059a)) (q (w 0x5140b38145019e 0x952063c0cf031e 0x1c3a4410b880a 0x44614d835c800f) (w 0x52e3b680470ebd 0x56607d80ed0029 0x24c20afc4831041 0x247415e4167807a))))))))) (q (q (q (q (q (q (q (q (w 0x5ee03988da82e7 0xf020ecc9610041 0x20c0e641df885a 0xecc0ba41cd80e6) (w 0xa1c00441e782f2 0x1afc0cd86c08423 0x95606e8834845b 0x9ae291830f13a5)) (q (w 0x9f63ce819b06d5 0x47c446820b001d 0x1e7c008420b8866 0x89e2198127044e) (w 0x10a214dc43b0fbd 0xd9c3b242b3801e 0xb2e1d28760857b 0x250a177c2bb0b95))) (q (q (w 0x131419642f3886e 0x2452682970de2 0x2934378432d819a 0x11ba1a4c0cd0012) (w 0x521acc27501a6 0xcb41a4886b02ee 0x17b42e682970b12 0xa5c380845d098a)) (q (w 0xcb614b82990d6a 0xd262d683ef12fd 0xad429c82970385 0xd24009831f12ca) (w 0x5413480cd10f2 0x1ad20e1c4c502ee 0x5ba15ac009149a 0xad437843499122)))) (q (q (q (w 0x10fc4b884370296 0x162419681c3088e 0x10dc4cb41c3819a 0xc9c10b802d046a) (w 0x85e26281c30b12 0x85c00a82f30469 0xa5c26281770386 0x85c14b8218842f)) (q (w 0x70e0e184c5019a 0x251210bc49511c5 0x1bd20e1c2930386 0x70c43b845d0bc2) (w 0x8660c982048387 0x520e1c2970385 0x5215ac7310b4a 0xb5a179c98506aa))) (q (q (w 0x1bdc292893b0b3e 0xb5e0e182971192 0xb5c196c28d0011 0xb5c467839a85af) (w 0xbc44b5882e85af 0xb0c13a814f04b6 0x28a401e82f286ab 0x36406988f70dda)) (q (w 0xd9e52686f10586 0x61c1868a6f0269 0x10fc1aa80d906ce 0x1c0452686f10b16) (w 0x1bac3798187012e 0x1bec37686f70d6a 0xa4c14c82970386 0xc320e1c28d0012))))) (q (q (q (q (w 0xa5c35a43558bf6 0x10dc2ce43678532 0xdae2c381c30bb6 0x1c0452680e30de1) (w 0xa3400482970dd6 0xa4c1b583670386 0x38e14b82d70dea 0x5aa0e1c11f0ce9)) (q (w 0x27f402342d785a2 0x11dc0d3436780a6 0xf9421783fe834f 0x92c4f5436b8b16) (w 0x1414133835e86e7 0x21f4425435f86ba 0x13c44e43758a4a 0xe0641c87f486f7))) (q (q (w 0x13e1a2804f06b9 0x156025805506bd 0x21ea008c0110185 0x4c00840c38a52) (w 0x1c74029871e8023 0xd7e21b86f28027 0x7ca1c6ca4d0ea1 0x179c4d541f38326)) (q (w 0xebe04581068733 0x12dc1e7847f020d 0x95e12b8433097a 0x8d21d9c23f0805) (w 0xbea1e0c9c70c9a 0x156411f83c512da 0x10b422842fb8ab6 0x126c08e885a8787)))) (q (q (q (w 0x1ebc34c411d8322 0x19d40a281e6879f 0x1f7c03a806b020e 0x1ae07a8441027a) (w 0x1a64148801f0d69 0x259c0be80950132 0x67200fc0170cea 0xad447381210162)) (q (w 0x259c0ab40958322 0xbe404d80b90056 0xeba015c191059a 0x5f419f80b9093a) (w 0xac15a81210132 0xbea015c37f0322 0x148c29a82db12a2 0x1bfc2488107132a))) (q (q (w 0x15040f885df0526 0x1bfc1d888c312a6 0xae442540b18526 0x1bdc4a881650a4a) (w 0x41c187832308b6 0x100a0abc7df0802 0x41c2ab808b033a 0x11a4378837f0ffa)) (q (w 0x55a0b2c0b10e02 0x1ad40c0844101ea 0x1a641e289b3095a 0x11d423486f102ca) (w 0xa4c37f80b10e02 0x26cc34c4157893a 0x5f433a86b50132 0x6441bf87fd00d6)))))) (q (q (q (q (q (w 0x11a4378815712ce 0x3120b2c0b10e02 0x29bc1f1825d01a6 0x1ad409f803d0bf6) (w 0x1ac0bc8675003e 0xc340c8837f0ffa 0x259c0b284a10946 0xa1c00486fb0dda)) (q (w 0x1bc40ab8a5f0de6 0x7e058870108d2 0x155c035c0830839 0x34c2fd805f0d32) (w 0xdfc09a813100ba 0x128c1868a6f0322 0x1ad400b86fb0dda 0x4fe23486f101ee))) (q (q (w 0xdfc2ab807300d5 0x4fc4d986990322 0x1bcc00f80f70d6a 0xa1c004815714be) (w 0x2c438084690de2 0xf0c4ea800e803f 0x261433a811f111a 0x1ae1f2842d0ff2)) (q (w 0xf6414887a30d69 0xd0c25882870012 0x2c408e86748163 0x70a058c06b0de2) (w 0x1f2a058c0b1024e 0xf441e740f785d2 0x6a4190808f0722 0x126c0928471076a)))) (q (q (q (w 0x37442485230322 0x2c4006821101ee 0x1ae00f806b0de2 0x1ae03583c10e01) (w 0x8d2058c497020d 0x217c3e5411d938e 0x1c0437982e90422 0x1d0a035c06b023a)) (q (w 0x136404a411d893a 0x6740c8802b0172 0x259a015c3d10116 0x27408e810b0cc6) (w 0x1a640158107093a 0x3dc0c8837f0f5e 0x7e00f806b0de2 0x1bfc0cd82570de5))) (q (q (w 0x7c37a85e50526 0x7c21d86f48057 0x1bd2015c02b0de2 0x65c015801f0f82) (w 0x7e00f86f505d2 0x2152015c5711401 0x3742b58569099a 0x22cc4e7810680d7)) (q (w 0x2e606e82ea812b 0x3de45683c514e5 0xe8a066c0cd0011 0x42e37b86f90a4a) (w 0x211a08fc0fd0011 0xa4c2348127851a 0x4fe4c387010de2 0x55e09f831d06d5))))) (q (q (q (q (w 0x47c0b2c43f0fbd 0x1a642ab84028323 0x18637685f100c2 0x1a64045818f040d) (w 0xd2c25683b9014e 0x1bec376823f00c2 0x40c01e837106f2 0x61c17b806180ba)) (q (w 0x4dc14986eb0586 0x3ec07686750262 0x1bac0c3816501a2 0x3d40b240a78526) (w 0x64437980a70d6a 0x1ad2053c1570e02 0x11a41498299024e 0x29c09f41278e02))) (q (q (w 0x4fe1b386f2814f 0x240abc2c310d1 0x1bac380846901e6 0x3ce40280d10526) (w 0x5961d58493020d 0x25a2091c12312d1 0x41c24c8427068e 0x2934004812313aa)) (q (w 0x3cc35a80a70e02 0x1b4a091c2930dd6 0x29c09283e502ca 0x1bc2091c1230de2) (w 0x596068813f06fe 0x5460bf815102f9 0x3ec07686750142 0x1bc40b28107093a)))) (q (q (q (w 0x4c408080d1027e 0xa4c375818701a2 0x102c1af81228143 0x29c07986b50142) (w 0x41c00788de8143 0x170c13a40ed93aa 0xbc417b82251032 0x1bdc284837481e7)) (q (w 0x1be421f84010646 0x11a437880a101c6 0xb0c19641238e02 0x1c0409182930dd6) (w 0x2ac4a786f68247 0x49c14986eb0de2 0x1c0409180a1014e 0x20bc00440a1865a))) (q (q (w 0x3f416b40a7851a 0x21c04c86748157 0xb94107821b0f4e 0x7bc0a28147059a) (w 0x3f6045816302d6 0x48e3c880010eb1 0xbdc49d82011219 0x12e201cc2c10072)) (q (w 0x123c1ea81950bba 0x4fe0de8008824f 0x220a3c27f0011 0x165c00441658b22) (w 0x65e2ca80088323 0x220cec2890011 0x6e400441a984c2 0x6f60df80088373))))))) (q (q (q (q (q (q (w 0xa920dfc1c10011 0xb8400441c184da 0x79e13688468387 0x220f8c2d10011) (w 0x2394004420184ca 0x84645c8008840f 0x27ba10dc9690011 0x9b44a3425784da)) (q (w 0x98e131800884c3 0x25a132c38f0011 0x9b4096409784da 0x8161368204825b) (w 0x68a040c0810011 0x3e400441a384da 0x78e13681e281f3 0xd20b6c26d02d9))) (q (q (w 0x3fc004403584da 0x866136821881ff 0x3f2004c0ab0011 0x15b442a40ab84da) (w 0x3f600e801b07f6 0x9b63ae80e30ead 0x37e06f847b04f1 0x9fe090811b0d15)) (q (w 0x6d62ec81b50bad 0x9b613680530ec9 0x98a0d0c3c90341 0xdba143c1f11112) (w 0x5e436c8099028a 0xa740d2811d02fa 0xa3624d8a528513 0x1db2148c9850d2d)))) (q (q (q (w 0xa963af8779089e 0xdba023c053008d 0xb72029c0f101ce 0x11a40ab82c306ca) (w 0x3c62b385bc81cf 0x8c61f483e70461 0xd6c026804b0509 0x13602b80588097)) (q (w 0x246202bc34506b5 0x1340254059893a 0xc60d080308097 0x61c026c7770676) (w 0xb362a586cd0e56 0x440a4812102e9 0x1abc0c08099055a 0x152c366804d030a))) (q (q (w 0x540e682b482eb 0x5d41e581e8839b 0xb340c081cd00d2 0x1b3402681850d5e) (w 0x1f62034c2830a96 0x47c50f86ff0372 0x220420a41758646 0x6e623c85430666)) (q (w 0x5d43ca839f0ee9 0xc8c50f80d10dfe 0x1d2a0e6c1ab0fb2 0x9e4068828306c6) (w 0x5d44b9872b0586 0x7a60e686ff0f2a 0x75409082cf0509 0x5d40e686ff03d2))))) (q (q (q (q (w 0xabc00c8354839b 0x160422f862083d3 0x7542d382850fd6 0x1a400c81cd0202) (w 0xa0c3a5854b0d9a 0x27fa166c6ff002e 0x544167c2850b06 0x17643f589ed03b6)) (q (w 0xa0c3a585a7053a 0x1f9c0e042d1839a 0xc8c14e80fb143e 0x7344e381750a96) (w 0x3ec11c82ce85af 0xb5c2ec82d10fd6 0x1dac0e680970b4e 0x152c36681750db6))) (q (q (w 0xb460318136859f 0xa140e081e50fb1 0xc8c4ff8a1f0b06 0x1e3453a41e58a96) (w 0xb3417385fb00d2 0x25c3c482af0e92 0x1dac1678475039a 0x1b340ba804d0db6)) (q (w 0xdcc16842d78a96 0x14d40f2881d01a2 0xb5c0d3810109f6 0x17fc034872b0b4e) (w 0x1d2416682e70bd6 0x5d404b8789055e 0x1dac1678475039a 0x152c366804d0db6)))) (q (q (q (w 0xecc417404d92e6 0x22034c7010dd6 0x4ec00a808d0382 0xca40be823700a2) (w 0xa9c4b340098ffa 0x64c247801f0012 0x3d419c40098252 0x64c00486b50226)) (q (w 0x2624787fd06fe 0x7040f8813f040d 0x20b433a857101f6 0x1ff40ee81e1121e) (w 0x2437f86f30002 0x175a028c01f0652 0x1be436e85410bd2 0x1bfc379800100a2))) (q (q (w 0x7c19481cb0012 0x2bc0e0811e80a3 0x19d2046c5710af6 0x4dc098882f00c2) (w 0x61c068811f01f6 0x16aa030c3f303da 0x1bdc08583bd004a 0x1a40f282250d32)) (q (w 0x1bec1618353105e 0x12ac23183790dda 0x12b41dc83f303da 0x43fe8061030e) (w 0xabc00f86eb0706 0x126c37984750df2 0x25e00486f50dfe 0x7c4131809102d1)))))) (q (q (q (q (q (w 0x20cc00b867503b6 0x64404083d9082a 0x1bec18e8a1f012e 0x118c17383790652) (w 0x7b40c384750956 0x1ff4030808d07e6 0x1ad41c1849b0de6 0x1bac37f80090dea)) (q (w 0x7c2040c6f9003e 0x19d404781690382 0x18404081dd03c2 0x126c1c186f30ffa) (w 0x1bd435a83290dfe 0x18600f86eb0012 0xa1a040c01f0381 0x5c42f4818f1306))) (q (q (w 0x166c17480cb023e 0x1baa046c49f0002 0x7b2046c08d003e 0x166c004408f808e) (w 0x61c23c85e28013 0x2437a801f0dd6 0x51c0de82628123 0x6a408f81f1012f)) (q (w 0x20437b81db0322 0x18402886750652 0x40453780170ffa 0x186094840b0dda) (w 0x6409a80430bf5 0x118c1b680610836 0x1bec17384ab1442 0x61c047859b0dda)))) (q (q (q (w 0x2437a801f0dd6 0x83411940438122 0x100c192808301f2 0x63c3fe80690cea) (w 0xf402f86990aae 0x7c1bf86eb030e 0x17400080090dea 0x243c2bd80fe80bf)) (q (w 0x11d4000801f0b36 0x25a034c0090086 0x1bdc04681db0572 0x259c33a80510652) (w 0x166c0c881a900d2 0x4c406884750252 0x10c3fe86eb030e 0x2437a840b003e))) (q (q (w 0xa84371852e80a3 0x8942f885fb122e 0xb0c01c882f01a6 0x1bb437d805106a6) (w 0x4c40218091011e 0x61c09a805f0032 0x2437a801f0dd6 0x64030830c8033)) (q (w 0x1bec00f86eb030e 0x1bd4047859b0dda 0x10e11d80198012 0x6343dd810d0239) (w 0x1ad400883cb013a 0x1bc0f140518d32 0x19433a405f8116 0x83c0a280ab00be))))) (q (q (q (q (w 0x5ac0b1820504ae 0x10c34c80510116 0x6435a818d01ea 0x66000801f06fe) (w 0x641258189105d 0x1bd4047801f0dd6 0x1bca004c0430012 0x7c0e080090862)) (q (w 0x84437940198b36 0x5c2004c0190012 0xa4c375882f000a 0x6600486ff087a) (w 0x640c180050d31 0x10f414986eb065a 0x6635a80090dfe 0x24021c2990dfd))) (q (q (w 0xe641cd40198032 0x2437f843d0032 0x1464d080a08033 0x2437f80190dea) (w 0xc8c01a832c8033 0xa1201ac0090dfe 0x26a40ed82d312ce 0x176c3d586171062)) (q (w 0x162c4c282f30b4e 0x2437f8035087e 0x1bd42478018806b 0xd400486ff0142) (w 0x6615d88b08013 0x62434c849b0391 0x764379801f0dd6 0xd600486f109d6)))) (q (q (q (w 0x17e21c811501d9 0x10e403c89d50161 0x1c0434c89cf0232 0x12ac2568469078a) (w 0x13ac0ec86f3006a 0x115201ac0090de2 0x3440e18207037e 0x1bc40808131117a)) (q (w 0x1bac35a81870012 0x86c10340618b1a 0x9a44af84db0382 0xfb42c6859b003e) (w 0x1cc0c7823280cb 0x19433a40698106 0xacc1ec83fa80cb 0x41c0318497003a))) (q (q (w 0xd0c06083f1026e 0x2437886ed007a 0x374079401d8c0a 0x1a2037c2b90386) (w 0x1bc16f80650a6e 0x16344e78061003a 0xee41dd8701115a 0x12b4490869908c2)) (q (w 0x61c4d988cb0956 0x76437980350d6a 0x2437886ed0df6 0x7600f86eb09d6) (w 0x125c2488535020d 0x2844d082350f56 0x76004801d0dfe 0x19d410d81bf040d)))))))) (q (q (q (q (q (q (w 0x121c2198418806b 0x206a030c01d0dea 0x1bac47b8699033e 0x1bac47b869907aa) (w 0x1a6243898a80cb 0x10cc1138a350069 0x1bac03282b90586 0xd61458701090e)) (q (w 0x18401a805f0d69 0xd600e86f5003e 0x10d435a80dd11e5 0x1bc421987d10202) (w 0x1a6202fc5750012 0xd40cb805f00d2 0x7437a801f0dd6 0x1bfc2f089be806b))) (q (q (w 0x1bd401a86f30336 0x7600486f1003a 0xd6004839d0de1 0x39c0fa80e1140d) (w 0xf6c0cd86f5006a 0x38c37f86f3008e 0x17e37580090de2 0x7f41f5814d1011)) (q (w 0x26442e78537020e 0x131422f858d05be 0x27e411c86190a22 0x7c02f806185b2) (w 0x82a032c01d0df2 0xdec1ab8675063e 0xadc21981a10702 0xf5a034c341098a)))) (q (q (q (w 0x155c1d4802d0712 0x1be19387f506ba 0x19d4027826706f5 0x27e4262888d00de) (w 0x1c02027c0690682 0x10e435a803500ca 0x1a437a86eb009e 0x7437c801f00be)) (q (w 0x7c02f83410716 0xe2a00ec01d0df2 0x79c06640358682 0x1843808469003e) (w 0xd402784390d6a 0x2437880690dea 0xd84074800e806b 0x15d4272802d06ba))) (q (q (w 0xb619383eb0afe 0xfb401687d70615 0x108a016c01d08ea 0x7423a802d024a) (w 0x13e1c98094805b 0x25843cc869908fa 0x118423387010b4e 0x1bb437d84af088a)) (q (w 0xd400486f10816 0x1ad400f86eb030e 0x10cc37a84370dfe 0x17e00e802d0872) (w 0x1a640df821b02f5 0x128446583c50172 0x34193805f072e 0x61c00486f10df6))))) (q (q (q (q (w 0x1bd435a801f0dd6 0x7401684390866 0x36c0b38674801b 0xbac10083dd01aa) (w 0x1bb437d80b908fa 0xefc20580090de2 0x1bac0c384c90942 0x10cc37a86b5003e)) (q (w 0xcc00e802d0872 0x102c00e86ed0df6 0x1bac21986f5030e 0x1bc421c86b5003e) (w 0x36006802d0012 0x13c4b081710eb5 0x1bc41cb84450e02 0x7c37580350012))) (q (q (w 0x1bd421b86ff0d6a 0x7401684390866 0x163452687008067 0x1ad4019800d032e) (w 0xb421984390dea 0x7c37580090de2 0x2428681fa801b 0xb406686f8805b)) (q (w 0x1bd400f86eb01ce 0x3437980470336 0x10c016c0090de2 0x92c0c180a68067) (w 0x1bac22180050d32 0x11d401986b50526 0x28437a86f1008e 0x2411a802d0dfe)))) (q (q (q (w 0x3600e800d0de6 0x7621c811900e9 0x240878941065d 0x1ec2016c439001a) (w 0xb41a1867507da 0x268200ec439003a 0x72016c0a10936 0x10cc4e6401d831a)) (q (w 0x14942b04033890e 0x92437c87010a12 0xf540d08171056e 0x1bdc21980330772) (w 0xce00f86eb001a 0x1d6c11782a91429 0x293c17b85610abe 0x155a01ac187095a))) (q (q (w 0x1c0401a81711166 0x2544257846908c2 0x61c00686f70dda 0xcc37a801f0dd6) (w 0x7435a80090de2 0x1bd402886ff0772 0x1bd2021c49b0066 0x245a016c033005a)) (q (w 0x172c06e88190442 0xae40e18619125e 0x2fc514404f830e 0x8fc0b8824b0806) (w 0xfc23080f7006a 0x22f40e7813702e6 0x1bb437d80dd00d6 0x24378800d0dee)))))) (q (q (q (q (w 0xe843244035830e 0x3dc30084ad0ab2 0xfc0e8846100c6 0x232c098813702e6) (w 0x3440c7826480a3 0x172434c852300a2 0x169c02781650f32 0x61c37b86ed0df6)) (q (w 0x254401a80090de2 0x10c01686ff001a 0x7c37580330dea 0x1132016c01d0d6a) (w 0x149422289210842 0x1c0201ac1871196 0xcc37a8035005a 0x1bb437d801f0dd6))) (q (q (w 0x24378800d0dee 0x7600e86b50816 0x1bc40cd81f30dfd 0x7e00e86f30012) (w 0x28437f895103f5 0x7411a801f0dea 0x42004c009001a 0x674004400d8a6a)) (q (w 0x7e0db8008803b 0x22016c5a10439 0x11a4424403383ae 0x10e1a08044806b) (w 0x18a022c2970011 0x22027c1090006 0x1343c0405183a6 0x186286802080bf)))) (q (q (q (w 0x22032c5250ea9 0x22034c0990fd2 0x7ac004406f83aa 0x1e6023832a80eb) (w 0x3ba040c0470245 0x49413f408d890e 0x24615e826c811f 0x68a04ac50909b9)) (q (w 0x63c15640978a32 0x29e42f80468143 0x243a055c58d1385 0xbfc1d340af81c6) (w 0x9617f80248163 0x6d205cc18f0569 0x12540d240c181c6 0x35606d80fc819b))) (q (q (w 0x22020c4c10081 0xa3c00440db84a6 0x38e127800881c3 0x2203dc07b0011) (w 0x1c4004407d80fa 0x19e033800880e3 0x22036c06d0011 0x6ec00440e9852a)) (w 0x1db 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(2,123709958062225),(3,16644776003),(4,168),(5,140752388284566),(6,1139541013222342862),(7,119861197504711),(8,14631420108),(9,1139528367697559616),(10,9798992004),(12,35738087759892),(14,52),(15,15369347237),(16,66527433515093),(18,32039855012066195602448405),(21,138003005079700),(22,2535605765746199420071807027814466),(23,4501446954582133850135),(24,15101280469),(25,1892519),(26,563009333559468052),(28,562985691106353184),(32,4464575992126815543303),(33,127008694264018),(34,249),(35,8322211925),(36,3911029531088892821543),(37,114362364084359),(38,136354811519096),(39,84030084731409859696730118),(40,15503581351),(41,112710210723974),(42,8523377665533124206727),(43,1040445876286324871),(44,15973769423),(45,876630),(47,136353737015396),(48,66527366406229),(50,1026937271662518356),(51,9731907719),(52,891795199323340935),(53,454917993894682649),(54,1122439),(55,1368199),(56,9731907717),(58,96768164659336),(60,68177841807427),(61,1187977),(62,1253513),(64,68177841971287),(67,8707822583874506072197),(70,123710025072726),(71,10134519894),(72,1139537163924963430),(73,16912449600),(74,56631627538511),(75,105561505751093),(79,1062963875027648645),(80,13758505095),(81,68726725025851),(83,436896998315434009),(84,1026938370905677910),(85,1139537714687279268),(86,30225580753349873957486598),(87,9298285040065083850944),(88,32039855012066195602448388),(89,623974978439528425488131358844),(91,129756332400773),(92,117110606012550),(96,1071983719941390528),(97,468429890006655012),(99,125354191757412),(100,8191029965852664152134),(101,436884902009765913),(102,15436832928),(103,125354057506916),(106,382835107062423557),(107,1035951067718557792),(109,11879686289),(111,46733271146501),(112,193),(113,11879702673),(114,68727664648261),(115,8449171789044414685237),(116,153),(117,15504023687),(118,15369281669),(120,68726724984883),(136,8523368657785120669832),(139,122060220498065),(142,113810192122001),(147,16980385937),(150,1139537709519003701),(156,15033172032),(165,138552828133500),(167,454899300049461268),(168,122055858233486),(171,563000535318700052),(172,14295408774),(173,15503605895),(175,137454054760658),(176,846779545021481100),(182,9298226471825155719221),(183,1099002567986626732),(187,15503999111),(197,10847153946334090280966),(204,1026926276277772352),(205,123703179010133),(208,15101280465),(211,53332421566486),(216,4612181471567244927024),(217,1315106069726666756),(220,468430992605634639),(226,9335016377178527531072),(227,477416199010263084),(231,31435797993665150559920133),(239,16980304085),(244,170158797820741759823713488267110470828050),(247,139099899068561),(252,477417298857508913),(254,12483674284),(257,29140346839060),(258,76169410960153049245515829),(266,9150598488138068787264),(267,14698152086),(268,76170628535340503693099061),(276,1035911485299957784),(277,57179973738535),(278,8301998720047989596184),(280,117112150016204),(289,562985691106189329),(290,292766964148019217),(292,139103322202328),(296,29139474259987),(298,414377898519330841),(303,3984965145965395329103),(304,8264825944947502260245),(309,125901396811813),(311,8486529200182671515712),(313,9298258017367942111428),(317,1035933475532513344),(318,68010121097625910757654649),(320,14499438108649850052614),(321,15369674899),(324,74961887318268003163865208),(326,118761685827737),(328,9150557955187438305400),(333,123709353992340),(334,136349576364152),(335,76170776127303093832450181),(337,3837386693622905561120),(338,1134975282261442644),(339,15101239429),(341,16980386007),(347,127008694296791),(350,1139537163924217958),(354,454899300049502253),(356,11141300275),(357,1139533865389334624),(362,16845684886),(364,127008962699430),(367,139104597409980),(369,1010196854899879905402200621122),(371,51682885181459),(375,382841706414252057),(382,1062976521022120100),(387,1182081070102621328855738443689696616910258208),(388,1761493),(389,116008275722372),(390,123315045764145495862165536),(392,3689691126249694732292),(393,7896071221203576725568),(394,307041169708493863709275947074),(395,1459221260487196741),(396,1459226208289464324),(397,1319609671501783044),(411,495453140394188877),(413,125909182669013),(414,15503843473),(420,9003051565393433477292),(422,468430990323638319),(425,4612122903329531928601),(428,247607957346947703477348016134),(436,2190757759855712394223207185858604),(441,53330676514833),(442,65289853238766847010840636),(443,139103724904661),(446,495453140125491217),(447,1794261),(448,1013429777422925957),(450,15089733919008555704326),(451,139103657795686),(454,529902414494705247877689942041),(458,2097371),(463,8449491560009778503700),(466,1139533859148005463),(470,10847153946333620658246),(474,118211392831638),(475,68723436593188),(483,50583239294995),(512,118761551593620),(514,122058341351566),(516,1130537661385842836),(518,4058752127208572772435),(523,71335072925372782429593647),(528,68726725288027),(533,68726389776452),(551,15101255893),(559,139103590695117),(611,15436906723),(613,999894786331902094),(623,122057334636689),(625,129757741613220),(628,32644834507263269157642261),(631,1135033558257049705),(637,136354408792184),(655,463924093772226582),(662,37782953658532082238308398),(669,76473782530127974322553006),(725,2150185501824687082370019671310342),(735,468430992873914404),(739,14905446628856108064800),(759,1769950938648330244),(760,1787965337157812228),(761,15503335559),(762,1751958533056086060),(763,1823994134176776196),(764,3318039),(769,3318025),(773,3285261),(778,16778911919),(780,16980091054),(783,3318043),(785,67405289009711401925705864),(786,3219749),(787,3252517),(789,3350821),(792,563009331411722260),(794,3350823),(796,4612172453920750608409),(797,1783483730447679532),(799,1819512527466643500),(800,1842030525603495980),(805,14794766178158820032578),(813,3285317),(814,3318085),(819,14942340130748496445506),(821,14610298737421724516418),(829,1126026365579296918),(834,864771401797632064),(835,10805051408),(838,3837386691973973352455),(854,8275532636549074095612825636020290),(857,123706870472837),(874,5704802357),(876,1117012568181407864),(881,15053034108739421585474),(916,123709555335328),(928,35738288914449),(948,35738288857105),(969,1012666085185398941849200246788),(972,76473782561597640269111313),(976,130857387319462),(980,1135032458745421929),(983,53332488167441),(986,14497276039),(987,495453140528439366),(991,10847153946333888954374),(994,7932847631706153353351),(995,4058752127208035393543),(996,10201071640),(1003,122060287959175),(1005,139104597319868),(1007,118761551667348),(1008,1139548161054310509),(1009,139104663568468),(1013,139105000005806),(1016,1139529467276443796),(1020,118761685926023),(1021,1026904286045216792),(1022,1745043),(1027,1013428677844189334),(1029,382843355748802580),(1032,1031448573777313925),(1036,292763115857379348),(1046,16845750444),(1047,562985691106377760),(1049,262474421489161483201370275844),(1051,53330676531217),(1055,88255274473445787856699396),(1057,67623992074260),(1058,4612100396326712680473),(1063,1794258),(1072,15972917343),(1074,136348636741648),(1077,1126034062429560979),(1078,486445940870750225),(1080,68727664844892),(1081,2072801),(1082,68727664451629),(1089,4058752127208035762198),(1090,7674638264415596716168),(1091,127008962560166),(1094,118761685827731),(1097,1153045214162165920),(1098,68727664844860),(1103,16779034735),(1109,1382790498151249048522658191463833430554361860),(1110,15053020599039849799746),(1112,32989308690452),(1113,16980336855),(1114,3173137230899041058820),(1115,139102651064468),(1118,382835107532316694),(1119,7674638256168252833925),(1125,53332018831392),(1130,138553766912067),(1136,68725651243067),(1147,35738154639377),(1149,3837386691975785865248),(1153,454892702778163205),(1154,563009333223759925),(1157,6494042131851214160008),(1160,14429864102),(1162,123615875086315979421130761),(1163,477416199010238508),(1165,14905446628856040955950),(1169,8523395679381877997718),(1170,3984965149814424215629),(1175,436884902144081945),(1181,563017030878896181),(1182,1126003272882438316),(1188,563007134804508732),(1190,4612154448318535573557),(1191,563005484933062709),(1195,126459139006569),(1197,1026943868463816800),(1211,932333093527847048),(1213,130857387548838),(1224,15503999183),(1229,127008962683044),(1230,129757741752484),(1238,6308945987),(1241,53332622385169),(1244,1013431976446238880),(1248,1031443076219043987),(1252,130857387614374),(1255,139103590523025),(1258,120411020517526),(1261,5839020054),(1270,16040902799),(1274,68726389776420),(1295,124808865546388),(1296,53332622811168),(1298,7896165820435117408342),(1300,2435051291319650533380),(1301,2048686794074116257398055810179078),(1305,495453140528029734),(1306,122060287959187),(1313,1139548160517439667),(1315,562985691710398512),(1317,15089914069593136472110),(1318,4612122914324849532953),(1319,436884902143983641),(1327,14899929301),(1335,15089828501747556081668),(1336,68726724976693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x140a004c0770011 0x1bc34240778066 0x31e06386a680df 0x364099801b04ed) (w 0x13bc07587a881df 0x541f4834881d7 0x164c4cd80ed003e 0x13bc26282d90296)) (q (w 0x3d63fe801481e7 0xc1a079c0f30f51 0x97441f40f791f6 0x22fa07cc6250bde) (w 0x3ca042c08501b6 0x152406040eb81d6 0x1f603e813c8183 0x3ce0768327053d))) (q (q (w 0x10b43f887f90521 0x435f40fd87ca 0x404840ff8d9e 0x6ca083c40b025a) (w 0x256c4a440238046 0x13c4064410b8ede 0x3b4408410d89da 0xd04088410f898a)) (q (w 0x44e15f88b08223 0x87a08cc033110d 0x47e00f808901b6 0x163429b801f09c1) (w 0x48e24d867a803f 0x2a094c3130e39 0x42005c49b024a 0xff209dc3b5042e)))) (q (q (q (w 0x37412a803504d6 0x16e41b4403588d2 0x3a09ec46308d6 0xa3403e89d500a6) (w 0x63421c87b5022a 0x180415180f8801f 0x35401f8063122e 0xbbc45e81371032)) (q (w 0x63c1be869501ba 0x150409281230302 0x1b54205805b0bb2 0x63c09140538936) (w 0x18a03ec695024a 0x4dc30180d5007e 0x61c06e88bd0b8e 0x102c02d883700fa))) (q (q (w 0x48c0c786a880fb 0x17642a0812506fa 0x169c24d807d00a6 0x1f62f4800a80a7) (w 0x52029c59b00a6 0x54c01d806f0f8a 0x6ac1fd830f02a2 0x22d405f825107be)) (q (w 0x5fc02e80d5007e 0x6044f688bd026e 0x17a42d381230bb2 0x37424d800b024a) (w 0x102c2cd80530d72 0x1dba01dc00f0daa 0x245c11082a30fd6 0x20640c786a50ed2))))) (q (q (q (q (w 0x17a42d381230302 0x984177800b024a 0xec3b887210d86 0x3c205805b0b36) (w 0x9c18d883e8017 0x9e1fc83fb08ce 0x1fac16f854d0019 0x17642c688b302aa)) (q (w 0x27b40bf85a70936 0x49409185d9001b 0x293427785a70936 0x35c13d822912ae) (w 0x4ea005c00f0016 0x121c0c981251372 0x1344188400f8866 0x9e4405846d0412))) (q (q (w 0xb0c422863101be 0x3c005403b81ba 0x126c092867a8017 0x15041be40538b4e) (w 0x63c2ec86a100df 0x14342d380530936 0x1d4c2cd807d0eae 0x45a029c00b0e3a)) (q (w 0x1aca03ec181010a 0x5403e82f7047e 0xf5421987d7146a 0x1afc24388f70d42) (w 0x2c38e805301d2 0xb0c155875e80fb 0x14c005871d00fa 0x32c40c81c68017)))) (q (q (q (w 0x61c06e82ef125e 0x843b380e90d82 0x118426080f680a7 0x9441ef83c7004e) (w 0x35401f88b504ba 0x37445e81371196 0xaec07486c1030e 0x1d943b380530582)) (q (w 0x9e36a80210ec2 0x1dc404880e70f15 0x9e01389570a1a 0x3a43bc803b0d85) (w 0x2c01340538596 0xec439814a804f 0x66c03ec0e90d82 0x1ae2013c00b004e))) (q (q (w 0x52c01ac0e9006a 0x4a4009872104de 0x2c2cd8027042a 0x21629b811e804f) (w 0x21b425686e3095d 0x227a048c189078a 0xd6400887c7093a 0x245c0c7825b019a)) (q (w 0x24bc0658247044a 0x1a843ab872f0eb2 0x27430a84ca817f 0xae40088085093a) (w 0x273c0c780bf019a 0x1d542c687990d42 0xbc0c540858b4e 0xbe12d82b1026a)))))) (q (q (q (q (q (w 0xa0448b8a290c5e 0x23dc2d5824701a6 0x104151892f0196 0x2fe0c384c1039e) (w 0x24403180d3026d 0x246c52586030bee 0x73c02082a3017e 0x2140c384c111f6)) (q (w 0x1d443ac87570e5e 0xd642a987c6810b 0x245c051825b0586 0x61c41782250072) (w 0x245c051852506a6 0x61c41782250072 0x1afc042875f06a6 0x1cbc3ac875301d2))) (q (q (w 0x9c38e87510eae 0xd3448b40858016 0x9f2048c11304ea 0x2f405d808b013a) (w 0x27b4202409d832a 0x38c41681fd0bb2 0x654066809d01b6 0x23dc35083d500f6)) (q (w 0x21cc3af848f0586 0x9c38e80e90d7e 0x1d5c28680850016 0x24079400b804e) (w 0x2e005801c804f 0x2160988915026d 0x1722005c0e10015 0x140c2b985810a76)))) (q (q (q (w 0x244204ec6190b4e 0xd0401980770b02 0x24f205fc00b0177 0x125406085830c32) (w 0x7c22f8011109e 0x39c4c8814b0b4e 0x2fc029800b098a 0x1b0401087fb003f)) (q (w 0x5ba029c0e9017e 0x152403a86a301b6 0x160c3d081ab0f32 0xa1412885770b02) (w 0x17401f8101116a 0x73c09b81310b4e 0xec0c3806b0296 0x843b087330ec6))) (q (q (w 0x8606e800b0066 0x256c52680470151 0x2fc029801f0042 0x66401a872c803f) (w 0x7c39081290026 0x1541854013817e 0x10c403838107da 0x7e21982b70682)) (q (w 0x4c0cd800b00fa 0x166c009801f042a 0xcc4e440138016 0x860708012803f) (w 0x2603680090029 0x63c04480db0179 0x86010801c806b 0x2c27580e9020d))))) (q (q (q (q (w 0xee01080bf0ea2 0xedc08985250045 0x90431586410146 0x61c065830d0072) (w 0x3a435f40238586 0x1d4401d814b0046 0x1cbc3ac871d017e 0x10e07080210ea6)) (q (w 0xdc318839f00c9 0x54041820501a2 0x17cc01a84df0236 0x67c24783d500f6) (w 0xba416188f70d42 0xec3af800b0086 0x2e01080e90d7e 0x8400580e10e39))) (q (q (w 0x38c11e400b803a 0x862a480510136 0x12ea01bc4c508bd 0x92444981a1011a) (w 0xafc470403b8bba 0x19c03880148087 0x126c52f800a80a3 0xd04019809c80a7)) (q (w 0x137c33d813b03ee 0x49424d85a7031e 0x176403786ae80ab 0x1142d3849b00aa) (w 0x1e04006812280ab 0x169c2ec87890a12 0x248a006c1250936 0x49400683410066)))) (q (q (q (w 0x3602280550936 0x17a02ac06700d1 0x1d7202fc7890a12 0x343ca84690612) (w 0xe1c3b8400d808a 0xf341e9801080cb 0x114007877680cf 0x38c485400d801a)) (q (w 0x1a6070872a801f 0x1e02006c045001a 0x3f40268795129e 0x137a035c72b001a) (w 0x1abc1dc806f806a 0x4dc02e87af095e 0x37400681250936 0x1cac0c3806b0eba))) (q (q (w 0x1763bb86cd01c2 0x172035c15f0021 0x55c3ca40718556 0x374034800d00e2) (w 0x1b3402e844f0eba 0x5840fe400d81d2 0x32007c00f0c32 0x15c4204400d808a)) (q (w 0x1c62f980b880bb 0x1f609880d303d1 0x130408084130191 0xf44043408988ea) (w 0x63c36c801502da 0xdfc3fe833d0be6 0xdcc35785f302b2 0x29343ae82c305d2))))))) (q (q (q (q (q (q (w 0x1dac09687950d9a 0x21e3c48069001a 0x36406988330f6d 0x343b5878d0262) (w 0x1343c084eb00be 0x11dc2ec8541066e 0x169c3c0805f08ea 0x61c275804d0f2a)) (q (w 0xc5204ec00d0ed6 0x61c255851f034e 0x1e343a4809d1442 0xfcc006876b030e) (w 0x58c0398622813b 0x2840458159002a 0x63c08e867b0db2 0x12b44d983b90d5e))) (q (q (w 0x1e343a483150896 0x4043ca85a707e6 0x61c275805f0372 0x61c255800d0ed6) (w 0x13ec44f85588143 0x2841bc8527077e 0x169c435809d0112 0x343b587950fc6)) (q (w 0x131c3c0805f07e6 0x24ea02fc4eb009a 0x149423a85d50b3e 0x1dac3c6874900fa) (w 0xc3203ec187001a 0x17a40d7807d14de 0x1e0402f85b313ea 0xba43c68749009a)))) (q (q (q (w 0x61c006876b093e 0x1d745268046809b 0x343b58087009a 0xc2026c0690d9a) (w 0x1343bb803186fe 0x1f6080817880bf 0x2dc2ec82131059 0x2d436c89ed0136)) (q (w 0x1acc039808312ee 0x33435781a10512 0x123c06e81310306 0x11a039c7770326) (w 0x3b414e40878c72 0xd41a784df09c6 0x148c357811910ca 0x4c40c18781010e))) (q (q (w 0x21e006876b01ba 0x1404385250c61 0x4c40c186af07aa 0x11c24780dd00e6) (w 0x163bb800d0ed6 0x24121806f0d5d 0x1f40a281490342 0x123c0c980050202)) (q (w 0x1a4366804d0eee 0x1dac02f875d008e 0xb540574005801a 0xa9c07a400d8066) (w 0x160748004809b 0x4202fc54712f5 0x11400240698796 0x540908054800b))))) (q (q (q (q (w 0x1561c68760808b 0x11ac25182e71065 0x40423a810c80df 0x1f6070872480e7) (w 0x1a82043c2bd0f15 0x12427a4089824e 0x210c43a404989e6 0x154c024409b858e)) (q (w 0x15ac0488a470482 0xd40ac82188093 0x33c028806702b6 0x9d4063825906fe) (w 0x2c00087230586 0x9d2028c0a5000a 0xbf4362406781e2 0x9e429185250356))) (q (q (w 0x1d92048c2c30c62 0x14c3b6409d80a6 0x28e029871e8143 0xa92052c0530ec1) (w 0x14c3b340898112 0x2d61d287788153 0x3ba032c0650f15 0x22b42b040b78212)) (q (w 0x4c401f81368173 0x149c4928558807f 0x1407080a2817b 0x4dc01f804e8147) (w 0x17cc026404f8262 0x7c3a887610d46 0x2260448752803f 0x1e64351802103dd)))) (q (q (q (w 0x2fe1bb87608043 0x180c48b8837009d 0x3060c3863f0bf2 0x302063c0530ec5) (w 0x1d0402740c98032 0x18fc2fc8603122e 0xc05b404f8032 0x96400a883f007a)) (q (w 0x23c16a828510d6 0xcc06384c5021e 0x23c1644003800a 0x1f82047c0171206) (w 0xbb4080855b05aa 0x18c2d581330572 0x1343b040638306 0x23c031803d03be))) (q (q (w 0x2242a0858f0006 0x60c01980a1003e 0xfcc0094003800a 0x32402780030027) (w 0x18ec30185f90c4e 0x27417480190c7e 0xa0c00a4003800a 0x843b0401f821e)) (q (w 0x14c2d3858f06ee 0xc010c0d10016 0xe002809d0142 0xa14026c5231485) (w 0x4042ad803305aa 0x32c098822f0572 0x13e1208187149e 0xb54142804d0ab5)))))) (q (q (q (q (q (w 0xbd408082b9045e 0xcc120813105ee 0x2240ef80be809b 0xba402681830026) (w 0x8400280a1009e 0x28c001809d0142 0x1cba001c05b000a 0x223436a80090222)) (q (w 0x1cfc00387330682 0x12003c0050b36 0x38438f401380a6 0x13140bb801e8043) (w 0xdc4c88010809b 0xdfc28780c7098a 0x1d943b680050016 0xe00380030026))) (q (q (w 0x1400181070125 0x9644d98a2a800f 0x40c006828508ea 0x4dc01f81310202) (w 0x1401982e900f2 0x162006c187093e 0x22aa01bc9910a8e 0x12ac25683e1020a)) (q (w 0xcc423a84150836 0x287c01580770baa 0xdc0088379063a 0x52c03c808106fe) (w 0x3406c80d10816 0x1e0c174859b0bd2 0x102c0a58005009a 0x2d2006c187093e)))) (q (q (q (w 0x52c003800d0062 0xc2058107010e 0x22dc3ab4003800a 0x192003c0d101ba) (w 0x80c03e82c10196 0xc05d878b000e 0x360d58a24800f 0x5404180fb001d)) (q (w 0x2aa007c18f0ffa 0x9e418787630356 0x1d4406e880b029e 0x1a8c03d85f3001e) (w 0x8416081ff048a 0x1c0438003025a 0x30c162400f800a 0x1cb40268783035a))) (q (q (w 0x52c01980eb01c2 0xc0038087001e 0xf440344003800a 0x11c07081c4800f) (w 0x3e00280a30816 0x31a010c0810ecd 0x30411082a30fd6 0x6440c85a7030e)) (q (w 0x13e0028001030e 0x7bc00380e31109 0x34403d837f031e 0x163c3cc86a3009e) (w 0x143400280010b4e 0x4c00580050042 0x3e0078003000a 0x19742df831909a9))))) (q (q (q (q (w 0x86260891b04e2 0x12cc046815d0535 0x9242ee803b0342 0x42c7843b0fb6) (w 0x14029800b0596 0x3e0498001801e 0x63c05980990029 0x17dc11f86b1002e)) (q (w 0x245c31f8a4f0ed2 0x1e443a6800b0ffa 0x40401f88190032 0x2840c381310206) (w 0x148c20b403b800a 0xa8c2ad8a4f0f06 0xec027c5450482 0x240c384eb09de))) (q (q (w 0xee002800b0ffa 0xf42fb80ad0c7d 0x1d343c18027002a 0x28a4017403d8f22) (w 0x24bc47b862f0c7e 0x10401082810bee 0x11c3a6803d0982 0x3443c88187000a)) (q (w 0x32a010c0d301b2 0x82017c2c1048e 0x13ac277802f009e 0x1ff401d8187000a) (w 0x4050800b001e 0x1de2001c0050006 0x400580030062 0x22540064001800a)))) (q (q (q (w 0x7e415f83b70b46 0x4c02a80cb125e 0x28c00082c3093e 0xc32001c0050152) (w 0x1c434e8185010a 0x235429280670572 0x16cc02680e10e46 0x1a1c0b6400d800a)) (q (w 0x541a889b3013e 0x2bc0bb807708ea 0xc743ef802b143e 0xdfc02f80e10022) (w 0x3406880330ffa 0x25a006c49f0b66 0x1f4006800f81c2 0x1400580010006))) (q (q (w 0x25c39f8022801b 0x2403a401385d2 0x42010c0330ffa 0x4a008c03706fe) (w 0x245c1db81ab0042 0x32c01c8225047e 0xb0c0c38353012e 0xc005800d05d2)) (q (w 0x31a001c0050002 0x6ac291899d0a4a 0x1400583b714e2 0x32c01c8225122e) (w 0xb0c0c38353012e 0x3600080a305d2 0x13d425582230361 0x19043df85450826)))))))) (q (q (q (q (q (w 0x9e413b82c70ad6 0xfc31a8a6f0036 0x14341868131026e 0xb8a009c0050226) (w 0xb9c0a0401b88d6 0x11dc1f085a108ae 0x8429680b88043 0x187c321824d0036)) (q (w 0x6e320863f0bea 0x4f41158a3304e9 0x14089850d094e 0x314514402b8a8a) (w 0x104c2b580ef0266 0x103411584f909ea 0x15143e38185094a 0x112017c0050a1a))) (q (q (w 0x5c070869d0ffa 0xb9c1d685f10662 0x18cc30e8143005e 0x2c333864b0cd6) (w 0x15143e381850372 0x267200bc0050a1a 0x38401487230356 0x182c32d807f062e)) (q (w 0x187430d85f10a46 0xb9c09785bb10e2 0x11dc0d385a10042 0x1f1c053800b002e) (w 0x61400d802b0a8a 0x4c28681b90226 0xefc2ac4017800a 0x6c2a280170a56)))) (q (q (q (w 0x14089850d0372 0xc0068013030a 0x4e000809b0002 0x4d419a85690d19) (w 0xc3453783850f26 0x34c06c80050a1a 0x128c037841a802f 0x1ab44194021834e)) (q (w 0x14343e38883070a 0x4ac0d380d301b2 0x1702014c005002e 0x151400d852d058e) (w 0x69c01080430052 0x36400b81850256 0x14340dc80010026 0x4e0028003001a))) (q (q (w 0x276c279807309ed 0x4c1808305135a 0xc00680050a1a 0x8a001c001001e) (w 0x15ba007c2e9012e 0x168c0078303060a 0xe4112891704b6 0x61c1a980970196)) (q (w 0x3400182e90586 0x8c403540038002 0x10ec14d872900ba 0xc4005400d8326) (w 0xc0028139001f 0xdd418784e88027 0x5e29280d10802 0x160c00a82730095))))) (q (q (q (q (w 0xc8c2038283143e 0x14435340158b26 0x14940d5899d0ef6 0x34431882790a46) (w 0xb0c47b82e9001a 0x812006c0050016 0xd40ac818f0116 0x1ec2f980070022)) (q (w 0x17a4352800b072a 0x16cc2cd800d0ee2 0xb0c00288f705d2 0x26c0248274800f) (w 0x25c16186310032 0x36002850d05d2 0x2412008c0270029 0x2542928895005a))) (q (q (w 0x1cdc008876f0216 0x2c00680d10062 0x25c2d9800700c2 0xc161800505d2) (w 0x292000c0010026 0x140018001001e 0x1402986c08003 0x13411640038002)) (q (w 0x4001840b000a 0x149400b8630800f 0x1c36287fb001b 0x8b421d80e10d72) (w 0x40cd80ff0816 0x22003c003000a 0x68406883611382 0x1b14191833b073e)))) (q (q (q (w 0x102c116843b001a 0xc000819b01fe 0x1c11487c9000a 0x43618001000a) (w 0x7c0368056800f 0x1314191859304e6 0x11d412f40098b66 0x159423580af004a)) (q (w 0x24ec482894d0b3e 0x1b2407086b90122 0x1fec1f985b3093e 0x1400185250842) (w 0x1c00080090d8a 0x2182004c0050016 0x2f407284a90a82 0x6bc058846b077e))) (q (q (w 0x149421584d50842 0x2e00086c90982 0x1ae41cf80d10021 0x2c36283230b66) (w 0x1afc00382290372 0xc00486c700c2 0x1e0708001000a 0xc003804701fd)) (w 0x7407480050002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h44 h56 h58 h59 h64 h78 h79 h81 h91 h92 h100 h110 h116 h120 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2536143 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1077 21),(R Z2165 u110 110),Z3352⟩,⟨(R (R Z272 u5 5) u14 14),(R u92 (R u91 Z1375 91) 92),(R u127 Z2411 127),Z3757⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u116 116) u123 123),(R Z4032 u20 20)⟩,⟨Z777,(R u37 Z1910 37),(R u121 Z2943 121),Z4145⟩⟩,⟨⟨(R u1 Z42 1),Z1129,(R Z2217 u123 123),Z3475⟩,⟨(R u79 Z344 79),(R u92 Z1437 92),Z2437,Z3907⟩,⟨(R u91 (R u79 Z555 79) 91),(R u100 Z1751 100),(R u101 (R u85 Z2746 85) 101),Z4070⟩,⟨(R u78 Z819 78),(R u37 Z1972 37),(R u57 Z3111 57),(R u78 Z819 78)⟩⟩,⟨⟨(R u1 Z91 1),(R u56 Z1191 56),(R u100 Z2264 100),Z3525⟩,⟨(R u1 Z408 1),Z1511,(R u57 Z2490 57),Z3930⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1799 100),Z2806,Z4090⟩,⟨Z929,Z2026,(R (R (R Z3184 u58 58) u64 64) u190 190),Z929⟩⟩,⟨⟨Z152,(R u121 (R u91 Z1265 91) 121),Z2330,Z3644⟩,⟨(R Z480 u14 14),(R u78 Z1545 78),(R Z2589 u116 116),Z4003⟩,⟨(R u78 Z718 78),(R (R u100 Z1870 100) u116 116),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4124⟩,⟨(R u91 Z982 91),(R u57 Z2076 57),(R u127 Z3296 127),(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1083 21),(R Z2169 u110 110),Z3375⟩,⟨(R u78 Z287 78),(R u92 (R u91 Z1422 91) 92),(R u79 Z2415 79),Z3823⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 (R u65 Z1698 65) 101),(R u56 Z2648 56),Z4039⟩,⟨Z797,(R u101 Z1934 101),(R u121 Z2974 121),Z4151⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1140 21),(R Z2222 u123 123),Z3495⟩,⟨(R Z374 u136 136),(R u21 Z1449 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911⟩,⟨Z565,Z1755,(R u56 Z2766 56),Z4074⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1987 101),(R u121 Z3137 121),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1198 56),Z2272,Z3560⟩,⟨(R u65 Z447 65),(R Z1524 u14 14),Z2541,Z3934⟩,⟨(R u79 (R u78 Z648 78) 79),Z1810,(R u127 Z2850 127),Z4097⟩,⟨(R Z934 u81 81),(R u100 Z2042 100),(R Z3209 u110 110),(R Z934 u81 81)⟩⟩,⟨⟨(R u100 Z174 100),(R u121 (R u91 Z1277 91) 121),Z2341,Z3663⟩,⟨Z489,Z1606,(R Z2593 u116 116),(R Z4017 u20 20)⟩,⟨(R (R u78 Z722 78) u110 110),(R u37 Z1880 37),(R u57 Z2926 57),Z4128⟩,⟨(R u92 Z1023 92),(R u121 Z2100 121),(R Z3316 u120 120),(R u92 Z1023 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1105 85),Z2185,Z3417⟩,⟨(R u78 Z293 78),(R u92 (R u91 Z1426 91) 92),(R u127 Z2420 127),Z3870⟩,⟨(R u79 Z543 79),Z1729,Z2700,Z4043⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1957 u110 110),(R u121 Z2979 121),Z4158⟩⟩,⟨⟨(R u65 Z67 65),(R Z1154 u151 151),Z2253,Z3501⟩,⟨Z382,(R u21 Z1462 21),Z2478,Z3916⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1765,Z2771,Z4082⟩,⟨(R Z904 u20 20),(R u101 Z1998 101),(R u121 Z3150 121),(R Z904 u20 20)⟩⟩,⟨⟨(R u65 Z126 65),Z1216,(R u37 Z2287 37),Z3610⟩,⟨Z459,(R u78 Z1532 78),Z2560,(R Z3981 u20 20)⟩,⟨(R u78 Z698 78),(R u100 Z1849 100),(R u56 Z2862 56),Z4114⟩,⟨(R u91 Z967 91),(R u100 Z2050 100),(R u127 (R Z3258 u123 123) 127),(R u91 Z967 91)⟩⟩,⟨⟨Z179,Z1305,(R Z2353 u14 14),Z3670⟩,⟨(R u78 Z496 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,(R Z4023 u20 20)⟩,⟨(R u79 Z761 79),(R u101 Z1891 101),(R u121 Z2931 121),Z4134⟩,⟨(R u21 Z1052 21),Z2112,Z3321,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3428⟩,⟨(R u79 Z331 79),(R u92 (R u91 Z1430 91) 92),(R u79 Z2426 79),(R Z3900 u20 20)⟩,⟨(R u91 Z548 91),(R Z1734 u36 36),(R u37 (R u21 Z2720 21) 37),Z4065⟩,⟨(R u78 Z814 78),(R u37 Z1961 37),Z2998,(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1168 85),(R u100 Z2258 100),Z3519⟩,⟨Z403,Z1500,(R Z2485 u110 110),Z3925⟩,⟨(R u92 Z605 92),(R Z1788 u36 36),Z2798,Z4086⟩,⟨Z924,Z2011,Z3178,Z924⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R u101 Z2313 101),Z3635⟩,⟨Z473,Z1541,(R (R Z2567 u58 58) u178 178),Z3990⟩,⟨(R u78 Z705 78),(R u100 Z1866 100),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4118⟩,⟨Z972,Z2064,(R u127 (R (R Z3263 u95 95) u123 123) 127),Z972⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2387,Z3746⟩,⟨(R u78 Z502 78),Z1647,(R (R Z2619 u59 59) u179 179),(R Z4027 u20 20)⟩,⟨(R (R u79 Z773 79) u95 95),Z1905,(R u121 Z2939 121),Z4139⟩,⟨(R u85 Z1062 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3326,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1078 21),(R Z2166 u110 110),Z3357⟩,⟨(R u78 Z284 78),(R u91 Z1381 91),(R u79 Z2412 79),Z3765⟩,⟨Z516,(R u37 (R u1 Z1677 1) 37),(R (R Z2644 u116 116) u123 123),Z4035⟩,⟨Z794,(R u37 Z1911 37),(R u121 Z2944 121),Z4146⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1130 21),(R Z2219 u123 123),Z3488⟩,⟨(R Z349 u69 69),(R u92 Z1438 92),Z2439,Z3908⟩,⟨(R u79 Z556 79),(R u100 Z1752 100),Z2753,Z4071⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1973 37),(R u57 Z3112 57),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u56 Z1192 56),(R u100 Z2266 100),Z3545⟩,⟨(R u1 Z414 1),Z1513,Z2511,Z3931⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1800 100),(R u56 Z2812 56),Z4091⟩,⟨(R Z930 u81 81),(R u56 Z2027 56),(R Z3205 u110 110),(R Z930 u81 81)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u121 Z1268 121),Z2332,Z3645⟩,⟨(R Z481 u14 14),(R u78 Z1546 78),(R Z2590 u116 116),Z4006⟩,⟨(R (R u78 Z719 78) u110 110),(R u37 Z1873 37),(R u57 Z2923 57),Z4125⟩,⟨(R Z985 u81 81),(R u57 Z2080 57),(R u127 Z3297 127),(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1085 21),Z2170,Z3376⟩,⟨(R u78 Z288 78),(R u92 (R u91 Z1423 91) 92),(R u127 Z2416 127),Z3854⟩,⟨(R u79 Z539 79),(R u101 (R u65 Z1703 65) 101),Z2649,Z4040⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1935 101),(R u121 Z2975 121),Z4152⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1142 21),Z2250,Z3496⟩,⟨(R Z375 u136 136),(R u21 Z1455 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3912⟩,⟨Z566,Z1756,(R u56 Z2767 56),Z4076⟩,⟨Z883,(R u101 Z1995 101),(R u121 Z3138 121),Z883⟩⟩,⟨⟨(R u65 Z116 65),(R u56 Z1202 56),Z2276,Z3561⟩,⟨(R u65 Z449 65),(R Z1525 u14 14),Z2547,Z3935⟩,⟨(R u78 Z651 78),Z1811,Z2851,Z4098⟩,⟨Z936,(R u100 Z2044 100),(R Z3210 u110 110),Z936⟩⟩,⟨⟨(R u100 Z176 100),(R u121 Z1280 121),Z2343,Z3665⟩,⟨(R u78 Z491 78),Z1609,Z2594,(R Z4019 u20 20)⟩,⟨(R (R u78 Z723 78) u110 110),(R u37 Z1882 37),(R u57 Z2927 57),Z4130⟩,⟨(R Z1038 u116 116),(R u121 Z2102 121),Z3317,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1106 85),Z2188,Z3420⟩,⟨(R Z296 u69 69),(R u92 (R u91 Z1427 91) 92),(R u79 Z2421 79),Z3872⟩,⟨(R u91 (R u79 Z544 79) 91),Z1731,(R u37 (R u21 Z2710 21) 37),Z4044⟩,⟨(R u79 (R u78 Z807 78) 79),Z1958,(R u121 Z2980 121),Z4159⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1158 85),(R u100 Z2254 100),Z3505⟩,⟨Z400,(R u85 Z1478 85),(R Z2482 u110 110),Z3920⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1782,Z2778,Z4083⟩,⟨(R Z906 u20 20),(R u101 Z1999 101),Z3158,(R Z906 u20 20)⟩⟩,⟨⟨(R u65 Z127 65),Z1220,(R u37 Z2290 37),Z3612⟩,⟨Z462,Z1533,(R (R Z2562 u58 58) u178 178),Z3983⟩,⟨(R u78 Z699 78),(R u100 Z1853 100),(R u56 Z2863 56),Z4115⟩,⟨Z969,Z2052,(R u127 (R (R Z3259 u95 95) u123 123) 127),Z969⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2354 u14 14),Z3689⟩,⟨(R u78 Z497 78),(R (R Z1630 u64 64) u160 160),(R (R Z2615 u59 59) u179 179),(R Z4024 u20 20)⟩,⟨(R u79 Z765 79),(R u101 Z1894 101),(R u121 Z2932 121),Z4135⟩,⟨(R u21 Z1057 21),Z2117,Z3322,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1111 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3445⟩,⟨(R u79 Z334 79),(R u92 Z1431 92),(R u127 (R u79 Z2427 79) 127),Z3901⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1735 u36 36),(R u101 (R u85 Z2736 85) 101),Z4066⟩,⟨(R u78 Z816 78),(R u37 Z1969 37),Z3052,(R u78 Z816 78)⟩⟩,⟨⟨Z87,(R u85 Z1171 85),(R u100 Z2260 100),Z3521⟩,⟨Z404,Z1501,Z2486,Z3926⟩,⟨(R u92 Z607 92),(R u100 Z1796 100),Z2799,Z4087⟩,⟨Z925,(R u56 Z2019 56),(R (R (R Z3179 u58 58) u64 64) u190 190),Z925⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R u101 Z2317 101),Z3637⟩,⟨Z474,(R u78 Z1542 78),Z2574,Z3995⟩,⟨(R u78 Z708 78),(R (R u100 Z1867 100) u116 116),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4119⟩,⟨(R u91 Z979 91),(R u57 Z2067 57),(R u127 Z3291 127),(R u91 Z979 91)⟩⟩,⟨⟨(R u100 Z186 100),Z1322,(R (R Z2406 u15 15) u63 63),Z3749⟩,⟨(R u78 Z503 78),(R Z1656 u95 95),(R (R Z2620 u59 59) u179 179),(R Z4028 u20 20)⟩,⟨(R (R u79 Z774 79) u95 95),(R u37 Z1906 37),(R u121 Z2940 121),Z4141⟩,⟨(R u85 Z1066 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3327,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1080 21),Z2167,Z3359⟩,⟨Z285,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2413,Z3773⟩,⟨Z521,(R u37 (R u1 Z1678 1) 37),(R (R Z2645 u116 116) u123 123),Z4036⟩,⟨Z795,(R u37 Z1913 37),(R (R u121 Z2945 121) u123 123),Z4148⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1131 21),(R Z2220 u123 123),Z3489⟩,⟨Z353,(R u92 Z1446 92),Z2444,Z3909⟩,⟨(R u91 (R u79 Z557 79) 91),(R u100 Z1753 100),(R u56 Z2764 56),Z4072⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1985 101),(R Z3129 u63 63),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1196,(R u100 Z2267 100),Z3546⟩,⟨(R Z429 u137 137),Z1515,(R u121 Z2516 121),Z3932⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1801 100),(R u56 Z2813 56),Z4092⟩,⟨(R Z932 u81 81),(R u56 Z2031 56),(R Z3207 u110 110),(R Z932 u81 81)⟩⟩,⟨⟨Z172,(R u121 Z1271 121),Z2335,Z3651⟩,⟨(R Z484 u14 14),Z1548,(R Z2591 u116 116),Z4011⟩,⟨(R (R u78 Z720 78) u110 110),(R u37 Z1875 37),(R u57 Z2924 57),Z4126⟩,⟨(R u92 Z1017 92),(R u121 Z2093 121),(R u127 Z3300 127),(R u92 Z1017 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1103 85),Z2181,Z3384⟩,⟨(R u78 Z290 78),(R u92 (R u91 Z1424 91) 92),(R u79 Z2417 79),Z3866⟩,⟨(R u91 Z541 91),(R u101 (R u65 Z1704 65) 101),(R u56 Z2652 56),Z4041⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1937 101),(R u121 Z2977 121),Z4156⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1143 21),(R u100 Z2251 100),Z3498⟩,⟨(R Z376 u136 136),(R u21 Z1456 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913⟩,⟨Z567,Z1758,(R u56 Z2768 56),Z4077⟩,⟨Z901,(R u101 Z1996 101),(R u127 (R u121 Z3143 121) 127),Z901⟩⟩,⟨⟨(R u65 Z117 65),(R Z1203 u20 20),(R u37 Z2278 37),Z3602⟩,⟨(R u65 Z450 65),(R u78 Z1529 78),Z2551,Z3937⟩,⟨(R u78 Z654 78),Z1817,(R u127 Z2852 127),Z4099⟩,⟨(R (R Z957 u20 20) u27 27),Z2046,(R u127 Z3239 127),(R (R Z957 u20 20) u27 27)⟩⟩,⟨⟨(R u100 Z177 100),Z1288,Z2346,Z3666⟩,⟨(R u78 Z492 78),Z1620,Z2607,(R Z4020 u20 20)⟩,⟨(R u79 Z754 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4131⟩,⟨(R u21 Z1046 21),(R u121 Z2106 121),Z3318,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3424⟩,⟨Z300,(R u92 (R u91 Z1428 91) 92),(R u127 (R u79 Z2424 79) 127),Z3895⟩,⟨(R u79 Z545 79),Z1732,(R u37 (R u21 Z2716 21) 37),Z4047⟩,⟨(R u79 Z812 79),(R u37 Z1959 37),(R u121 Z2981 121),Z4165⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1159 85),Z2256,Z3506⟩,⟨Z401,(R u85 Z1481 85),(R Z2483 u110 110),(R Z3922 u20 20)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1785,Z2796,Z4084⟩,⟨Z921,(R u101 Z2000 101),Z3167,Z921⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R u37 Z2291 37),Z3613⟩,⟨Z463,(R u78 Z1536 78),(R (R Z2563 u58 58) u178 178),Z3987⟩,⟨(R u78 Z700 78),(R u100 Z1857 100),(R u56 Z2869 56),Z4116⟩,⟨(R u91 Z970 91),(R u100 Z2055 100),(R u127 (R (R Z3260 u95 95) u123 123) 127),(R u91 Z970 91)⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3694⟩,⟨(R u78 Z498 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),(R Z4025 u20 20)⟩,⟨(R (R u79 Z771 79) u95 95),(R u101 Z1898 101),(R u121 Z2933 121),Z4136⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2135,Z3323,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1112 85),Z2198,Z3446⟩,⟨(R u79 Z335 79),(R u92 Z1432 92),(R u127 (R u79 Z2428 79) 127),Z3903⟩,⟨(R u79 Z551 79),(R u100 Z1749 100),(R u101 (R u85 Z2742 85) 101),Z4068⟩,⟨(R u78 Z817 78),(R u37 Z1970 37),(R (R Z3099 u116 116) u123 123),(R u78 Z817 78)⟩⟩,⟨⟨Z88,(R Z1180 u95 95),Z2261,Z3522⟩,⟨Z405,Z1504,(R Z2487 u110 110),Z3927⟩,⟨Z613,(R u100 Z1797 100),(R Z2802 u120 120),Z4088⟩,⟨Z926,Z2020,(R (R (R Z3180 u58 58) u64 64) u190 190),Z926⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R u101 Z2320 101),Z3639⟩,⟨Z475,(R u78 Z1543 78),Z2586,Z3999⟩,⟨(R u78 Z709 78),(R (R u100 Z1868 100) u116 116),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4121⟩,⟨(R u91 Z980 91),(R u57 Z2070 57),(R u127 Z3293 127),(R u91 Z980 91)⟩⟩,⟨⟨(R u100 Z187 100),(R u92 Z1325 92),(R (R Z2408 u15 15) u63 63),Z3752⟩,⟨(R u78 Z504 78),Z1659,Z2639,(R Z4029 u20 20)⟩,⟨(R (R u79 Z775 79) u95 95),(R u37 Z1907 37),(R u121 Z2941 121),Z4142⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1081 21),(R Z2168 u110 110),Z3372⟩,⟨Z286,(R u92 (R u91 Z1421 91) 92),(R u127 Z2414 127),Z3816⟩,⟨(R (R Z533 u15 15) u27 27),(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z4037⟩,⟨Z796,(R u101 Z1932 101),(R u121 Z2973 121),Z4149⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1133 21),(R Z2221 u123 123),Z3491⟩,⟨Z372,Z1447,Z2450,Z3910⟩,⟨(R u91 Z558 91),(R u100 Z1754 100),(R u56 Z2765 56),Z4073⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1986 101),(R u127 (R u121 Z3132 121) 127),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1197 56),(R u100 Z2269 100),Z3559⟩,⟨(R u65 Z434 65),Z1518,(R Z2537 u81 81),Z3933⟩,⟨(R u79 (R u78 Z647 78) 79),Z1809,(R u127 Z2849 127),Z4093⟩,⟨(R Z933 u81 81),(R Z2033 u36 36),(R Z3208 u110 110),(R Z933 u81 81)⟩⟩,⟨⟨Z173,(R u121 (R u91 Z1274 91) 121),Z2340,Z3661⟩,⟨(R u78 Z486 78),(R (R (R Z1579 u15 15) u27 27) u63 63),Z2592,Z4013⟩,⟨(R (R u78 Z721 78) u110 110),(R u37 Z1879 37),(R u57 Z2925 57),Z4127⟩,⟨(R u92 Z1020 92),(R u121 Z2096 121),Z3302,(R u92 Z1020 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1104 85),Z2183,Z3412⟩,⟨(R u78 Z291 78),(R u92 (R u91 Z1425 91) 92),(R u127 (R u79 Z2418 79) 127),Z3868⟩,⟨Z542,Z1712,(R u56 Z2658 56),Z4042⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1941 101),(R u121 Z2978 121),Z4157⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1144 21),Z2252,Z3500⟩,⟨(R Z378 u136 136),(R u21 Z1458 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3915⟩,⟨Z570,Z1763,Z2770,Z4081⟩,⟨Z903,(R u101 Z1997 101),(R u127 (R u121 Z3144 121) 127),Z903⟩⟩,⟨⟨(R u65 Z118 65),Z1214,(R u37 Z2284 37),Z3604⟩,⟨Z455,Z1530,Z2557,Z3938⟩,⟨(R u79 Z656 79),(R u100 Z1846 100),(R Z2855 u120 120),Z4100⟩,⟨(R (R Z960 u20 20) u27 27),(R u100 Z2048 100),(R u127 Z3245 127),(R (R Z960 u20 20) u27 27)⟩⟩,⟨⟨Z178,Z1293,(R Z2351 u14 14),Z3668⟩,⟨Z495,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,(R Z4021 u20 20)⟩,⟨(R u79 Z755 79),(R u101 Z1890 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩,⟨(R u21 Z1050 21),(R u121 Z2109 121),Z3319,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3427⟩,⟨(R (R Z326 u5 5) u15 15),(R u92 (R u91 Z1429 91) 92),(R u127 Z2425 127),Z3898⟩,⟨(R u91 Z546 91),(R Z1733 u36 36),(R u37 (R u21 Z2719 21) 37),Z4048⟩,⟨(R u79 Z813 79),(R u37 Z1960 37),(R u121 Z2982 121),(R u79 Z813 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1167 85),(R u100 Z2257 100),Z3517⟩,⟨Z402,(R Z1496 u95 95),(R Z2484 u110 110),Z3923⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1787 u36 36),Z2797,Z4085⟩,⟨Z922,Z2009,Z3168,Z922⟩⟩,⟨⟨(R u65 Z129 65),(R Z1230 u120 120),(R Z2299 u173 173),Z3632⟩,⟨Z469,(R u78 Z1540 78),(R (R Z2565 u58 58) u178 178),Z3989⟩,⟨(R u78 Z702 78),(R (R u100 Z1865 100) u116 116),(R u56 Z2875 56),Z4117⟩,⟨(R u91 Z971 91),(R Z2061 u120 120),(R u127 (R (R Z3262 u95 95) u123 123) 127),(R u91 Z971 91)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3742⟩,⟨Z500,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),(R Z4026 u20 20)⟩,⟨(R u79 Z772 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121),Z4138⟩,⟨(R u85 Z1060 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3325,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1128,Z2214,Z3447⟩,⟨(R u79 Z343 79),(R u92 Z1434 92),Z2435,Z3905⟩,⟨(R u91 Z554 91),(R u100 Z1750 100),(R u101 (R u85 Z2745 85) 101),Z4069⟩,⟨(R u78 Z818 78),(R u37 Z1971 37),Z3105,(R u78 Z818 78)⟩⟩,⟨⟨(R u1 Z90 1),Z1182,(R u100 Z2263 100),Z3524⟩,⟨Z406,Z1507,Z2488,Z3929⟩,⟨Z618,(R u100 Z1798 100),(R Z2803 u120 120),Z4089⟩,⟨Z927,(R u56 Z2025 56),(R (R (R Z3181 u58 58) u64 64) u190 190),Z927⟩⟩,⟨⟨Z146,(R Z1256 u27 27),(R Z2325 u110 110),Z3641⟩,⟨Z479,Z1544,(R Z2588 u116 116),Z4001⟩,⟨(R u78 Z714 78),(R (R u100 Z1869 100) u116 116),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4122⟩,⟨Z981,(R u57 Z2074 57),(R u127 Z3294 127),Z981⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1339,Z2409,Z3756⟩,⟨Z505,(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u116 116) u123 123),(R Z4031 u20 20)⟩,⟨(R (R u79 Z776 79) u95 95),(R u37 Z1908 37),(R u121 Z2942 121),Z4143⟩,⟨Z1076,(R Z2164 u110 110),Z3351,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
