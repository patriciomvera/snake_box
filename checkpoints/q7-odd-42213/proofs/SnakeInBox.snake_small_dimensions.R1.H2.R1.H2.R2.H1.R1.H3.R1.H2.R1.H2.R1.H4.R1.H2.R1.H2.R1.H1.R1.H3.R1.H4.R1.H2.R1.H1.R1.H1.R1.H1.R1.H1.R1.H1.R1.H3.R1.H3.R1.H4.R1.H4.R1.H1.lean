import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s2692073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 15369674949) (lf 132506789404841)) (node (node (lf 9731907717) (lf 1597475) (lf 9731907717) (lf 9731907717)) (lf 3288719399) (lf 15906611405) (lf 1974385)) (node (node (lf 12147925125) (lf 14362894422) (lf 12147925125) (lf 12147925125)) (lf 12550824083) (lf 51132995624981) (lf 9445854497302812360888)) (node (lf 8191210140627843104910) (lf 106115557187765) (lf 15101305037) (lf 3178773))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 127008023109831) (lf 909419)) (node (node (lf 113810124972175) (lf 1925283) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 16040714439) (lf 141303419347153)) (node (node (lf 1543675913) (lf 16913031292) (lf 1543675913) (lf 1543675913)) (lf 9002857885867424759956) (lf 5839142934) (lf 68727664902204)) (node (lf 15100813457) (lf 1564735) (lf 6510215200) (lf 3211559))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (lf 385059) (lf 1044949476048404616) (lf 110016382146554406048989228)) (node (node (lf 6493974569610265067656) (lf 15771959336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695639569) (lf 15101206735) (lf 679987)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 136352328261812) (lf 1794139) (lf 8188182590)) (node (lf 29139809902597) (lf 35738289045536) (lf 486444291670442020) (lf 3277117))) (node (node (node (lf 11208351879) (lf 14362591318) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 1794243) (lf 7584211047)) (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 1728595) (lf 1728691)) (node (node (lf 990895282853150860) (lf 15772467302) (lf 990895282853150860) (lf 990895282853150860)) (lf 16845889723) (lf 68725987057749) (lf 3162371)) (node (lf 125906229436549) (lf 565315) (lf 56631426072614) (lf 3195211)))) (node (node (node (node (lf 286727) (lf 3162467) (lf 286727) (lf 286727)) (lf 1035923583082487970) (lf 8412670172895966150788) (lf 136905372803301)) (node (node (lf 1207006484530044932) (lf 14228414548) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449468967) (lf 1695823) (lf 62129722499121)) (node (node (lf 954862087049461892) (lf 15302418532) (lf 954862087049461892) (lf 954862087049461892)) (lf 33538661720085) (lf 50583239802900) (lf 8389615675)) (node (lf 4362346513) (lf 139100906021045) (lf 16980353229) (lf 3244315))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (lf 128105521160357) (lf 1630405) (lf 1958123)) (node (node (lf 113811198828687) (lf 16912449571) (lf 113811198828687) (lf 113811198828687)) (lf 26941189333009) (lf 8781650092566125265038) (lf 141303419314353)) (node (node (lf 1476558856) (lf 126458065109076) (lf 1476558856) (lf 1476558856)) (lf 4228276263) (lf 14430134423) (lf 141304224768189)) (node (lf 303139) (lf 532543) (lf 9445746397716005126304) (lf 3195179))) (node (node (node (lf 2617319431) (lf 15771762704) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 876621) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 105565196386356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 2007267)) (node (node (lf 10805747853) (lf 15033262176) (lf 10805747853) (lf 10805747853)) (lf 4228358203) (lf 549489738181656602) (lf 141304224751841)) (node (lf 55528357404677) (lf 141300197744825) (lf 130307497435301) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 1294443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009357) (lf 5436448837) (lf 7584210991)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 6107619411) (lf 16712114357)) (node (node (lf 105014032031895) (lf 16107044971) (lf 105014032031895) (lf 105014032031895)) (lf 1548349) (lf 12839492374438441861204) (lf 3252619)) (node (lf 8412526040113556504708) (lf 1614019) (lf 9076870068535266394310) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 12027664488512300269574) (lf 136904835899561)) (node (node (lf 13758472325) (lf 15033720928) (lf 13758472325) (lf 13758472325)) (lf 12819243183) (lf 5302181903) (lf 62129655382064)) (node (node (lf 188423) (lf 1925187) (lf 188423) (lf 188423)) (lf 32988905898004) (lf 14832804037) (lf 16980598971)) (node (lf 1297089473536073744) (lf 139101174472885) (lf 123710025097375) (lf 3211553))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 1712325) (lf 68727060930661)) (node (node (lf 26940249612297) (lf 11274838056) (lf 26940249612297) (lf 26940249612297)) (lf 35737416605737) (lf 62127843434513) (lf 9445818464107209818288)) (node (node (lf 155035032051730) (lf 136353669906516) (lf 155035032051730) (lf 155035032051730)) (lf 4161159206) (lf 16711868629) (lf 9445872513900345131228)) (node (lf 1351843) (lf 106115691405471) (lf 15504023779) (lf 3326251))) (node (node (node (lf 2617434119) (lf 1294371) (lf 2617434119) (lf 2617434119)) (lf 1433763) (lf 745539) (lf 132507057627309)) (node (node (lf 1812111379) (lf 117659824472116) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 132506252353741) (lf 2023651)) (node (node (lf 14832279693) (lf 138553498501216) (lf 14832279693) (lf 14832279693)) (lf 4228341787) (lf 14698569883) (lf 141304224555201)) (node (lf 88255274414894044026257412) (lf 141300197695649) (lf 9003056068993060733092) (lf 3293509))) (node (node (node (lf 1140924421) (lf 16912728188) (lf 1140924421) (lf 1140924421)) (lf 15906250925) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 3556941829) (lf 12885778496) (lf 3556941829) (lf 3556941829)) (lf 1466419) (lf 14698586323) (lf 16443547861)) (node (node (lf 122608365592731) (lf 16912449643) (lf 122608365592731) (lf 122608365592731)) (lf 35738221977645) (lf 139103322218715) (lf 3350935)) (node (lf 2751782919) (lf 1613893) (lf 9076870068535266164902) (lf 3293521)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 22542538801160) (lf 13893165191) (lf 16175145129)) (node (node (lf 87420906365063) (lf 15436374118) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 14966989007) (lf 141303419363505)) (node (node (lf 5838659591) (lf 16107724912) (lf 5838659591) (lf 5838659591)) (lf 101716973625493) (lf 121510330671253) (lf 68727732019293)) (node (lf 106113677910161) (lf 12685058221) (lf 1843297) (lf 3178789))) (node (node (node (lf 11074117765) (lf 9664225296) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 1613961) (lf 68727060930605)) (node (node (lf 2951695233922430500872) (lf 123156577386536) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62126769446957) (lf 62128917192721) (lf 1007699)) (node (node (lf 14698143899) (lf 126458199326806) (lf 14698143899) (lf 14698143899)) (lf 106115288703145) (lf 16711950549) (lf 9335178535360133824700)) (node (lf 1351717) (lf 1581121) (lf 59930162274341) (lf 3260721))) (node (node (node (lf 10134560903) (lf 12886196288) (lf 10134560903) (lf 10134560903)) (lf 1925307) (lf 1925325) (lf 8855504637150434525356)) (node (node (lf 3025491222364862709779) (lf 12080472116) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751766697) (lf 15101206673) (lf 2056403)) (node (node (lf 990879889287708812) (lf 131956697071716) (lf 990879889287708812) (lf 990879889287708812)) (lf 12685107379) (lf 53332555817045) (lf 1157563659344281824)) (node (lf 125906229469349) (lf 9445602264933595480224) (lf 56631493189671) (lf 3227975))) (node (node (node (lf 92918464454791) (lf 12080930868) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 15906513101) (lf 131407143362735)) (node (node (lf 10182981059645083369476) (lf 138551351017536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 483379) (lf 14698569875) (lf 16577781975)) (node (node (lf 122608365592719) (lf 138555109113976) (lf 122608365592719) (lf 122608365592719)) (lf 11658630518499585720364) (lf 16980353243) (lf 3326217)) (node (lf 6912598055) (lf 11953940561512599404548) (lf 15638257893) (lf 3293523))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 14295801989) (lf 16712016103)) (node (node (lf 11342520453) (lf 1335363) (lf 11342520453) (lf 11342520453)) (lf 4228259887) (lf 14832738445) (lf 62129856946257)) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (lf 837768498751226002) (lf 46734814781461) (lf 2056315)) (node (lf 8191210140627843072142) (lf 12953559227) (lf 16980386013) (lf 3227925))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (lf 128104984289447) (lf 118211393151111) (lf 876643)) (node (node (lf 113811198713999) (lf 16107044899) (lf 113811198713999) (lf 113811198713999)) (lf 8781505959783715618958) (lf 16040845519) (lf 141303419347121)) (node (node (lf 2214780937) (lf 117661971955796) (lf 2214780937) (lf 2214780937)) (lf 9002839869819446395028) (lf 47834259308566) (lf 68727664771132)) (node (lf 15101075617) (lf 4362592315) (lf 53332488618016) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 125353990062096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483375) (lf 647245) (lf 110016824881924623630434348)) (node (node (lf 7674566190327676371080) (lf 131952670539816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 16174948559) (lf 67076786634802)) (node (node (lf 10403094669) (lf 138552827412566) (lf 10403094669) (lf 10403094669)) (lf 136351858458792) (lf 6241869907) (lf 999486)) (node (lf 55528894308389) (lf 35738154827808) (lf 59380406452260) (lf 3309885))) (node (node (node (lf 11208417415) (lf 15033679968) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 1925339) (lf 62129856897103)) (node (node (lf 12013756563) (lf 12885450816) (lf 12013756563) (lf 12013756563)) (lf 132503030833297) (lf 5839167571) (lf 9224480056518695862450)) (node (node (lf 122606352326811) (lf 131956831289446) (lf 122606352326811) (lf 122606352326811)) (lf 12550824091) (lf 68725987057741) (lf 3187075)) (node (lf 6641602578041397330052) (lf 581699) (lf 128108608413863) (lf 3244363)))) (node (node (node (node (lf 9518817198302440767492) (lf 3228003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583015338118) (lf 1630279) (lf 16175145189)) (node (node (lf 9731940485) (lf 14362001443) (lf 9731940485) (lf 9731940485)) (lf 4228243471) (lf 5436465223) (lf 62129789829200)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 32988906012708) (lf 46734747664404) (lf 1007707)) (node (lf 6509830161) (lf 16980091067) (lf 9298167940976811344076) (lf 3277083))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 128105521225897) (lf 1712327) (lf 1925347)) (node (node (lf 927837191354310790) (lf 16912769148) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695688745) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 2147663880) (lf 14227955796) (lf 2147663880) (lf 2147663880)) (lf 4228276247) (lf 9076798001593970114710) (lf 139105067180253)) (node (lf 319523) (lf 4362592303) (lf 1859683) (lf 3244331))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 647235) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494649641645491191824) (lf 132505178595473) (lf 2007251)) (node (node (lf 14832378005) (lf 15772418144) (lf 14832378005) (lf 14832378005)) (lf 4094124083) (lf 14967087323) (lf 141304224751809)) (node (lf 55528894275589) (lf 141300197728441) (lf 9003074085041039229124) (lf 3195205))) (node (node (node (lf 1122313) (lf 1925278) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 6241787981) (lf 7449927759)) (node (node (lf 3556941843) (lf 123158187999296) (lf 3556941843) (lf 3556941843)) (lf 132504104607889) (lf 5839151123) (lf 16980549861)) (node (node (lf 122606218076311) (lf 16108052592) (lf 122606218076311) (lf 122606218076311)) (lf 35738222026805) (lf 12839492374438441861196) (lf 3260675)) (node (lf 1368103) (lf 1630403) (lf 9076870068535266394278) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 12027736546106338197510) (lf 15638241449)) (node (node (lf 13758734477) (lf 15301640227) (lf 13758734477) (lf 13758734477)) (lf 11879702671) (lf 7449731087) (lf 141303419363565)) (node (node (lf 5838659591) (lf 1597547) (lf 5838659591) (lf 5838659591)) (lf 101716973740197) (lf 16443482325) (lf 16846119099)) (node (lf 10805829777) (lf 12953559213) (lf 122610245099679) (lf 3277089))) (node (node (node (lf 11074084997) (lf 92368640737296) (lf 11074084997) (lf 11074084997)) (lf 8560118005452542083208) (lf 15638077637) (lf 62129722662989)) (node (node (lf 44532435656713) (lf 13087604776) (lf 44532435656713) (lf 44532435656713)) (lf 26941055115281) (lf 62128917192781) (lf 9445818464106941382832)) (node (node (lf 155037179535378) (lf 138552693194836) (lf 155037179535378) (lf 155037179535378)) (lf 4161159190) (lf 1843415) (lf 9445872513900345131196)) (node (lf 1368227) (lf 106115691307167) (lf 1876069) (lf 3178801))) (node (node (node (lf 4764917767) (lf 1335454) (lf 4764917767) (lf 4764917767)) (lf 1532079) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 123709085556881) (lf 2023635)) (node (node (lf 14832607381) (lf 126459138850916) (lf 14832607381) (lf 14832607381)) (lf 8254906427) (lf 16846119067) (lf 141303956250817)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 9003074083391570215076) (lf 3342661))) (node (node (node (lf 2751537157) (lf 11274616867) (lf 2751537157) (lf 2751537157)) (lf 12684992677) (lf 7315628109) (lf 132507192058063)) (node (node (lf 5704425477) (lf 15772155968) (lf 5704425477) (lf 5704425477)) (lf 434227) (lf 14295916691) (lf 16443547829)) (node (node (lf 105014031999119) (lf 16913358972) (lf 105014031999119) (lf 105014031999119)) (lf 68723839311925) (lf 15101305051) (lf 3178761)) (node (lf 6912548903) (lf 55531042086981) (lf 9076870067985174806694) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (lf 26391030841352) (lf 15503909063) (lf 16712016041)) (node (node (lf 96216999387271) (lf 876579) (lf 96216999387271) (lf 96216999387271)) (lf 16040452263) (lf 16040730831) (lf 141303419347177)) (node (node (lf 118208171532435) (lf 16643981379) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 9003002017000365523092) (lf 68727731888189)) (node (lf 123705863954577) (lf 139100905971885) (lf 53332555735073) (lf 3227941))) (node (node (node (lf 13221601413) (lf 13087408144) (lf 13221601413) (lf 13221601413)) (lf 368675) (lf 1908945) (lf 68726792429645)) (node (node (lf 2951695242168969035784) (lf 125355600674856) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62125695672337) (lf 12396644407632502292496) (lf 1007667)) (node (node (lf 12550627475) (lf 14362173526) (lf 12550627475) (lf 12550627475)) (lf 136902151184565) (lf 2040021) (lf 9445872510601273245884)) (node (lf 29140078370853) (lf 35738356260897) (lf 59380406698052) (lf 3326257))) (node (node (node (lf 11208302727) (lf 1294403) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 1695939) (lf 9298240007368015970476)) (node (node (lf 10134659219) (lf 15772057652) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 16174948497) (lf 2056371)) (node (node (lf 990895282853200020) (lf 136354743648356) (lf 990895282853200020) (lf 990895282853200020)) (lf 16845873339) (lf 68725987057755) (lf 1157563659344150720)) (node (lf 125905424130181) (lf 9445602264933327044768) (lf 61029808136231) (lf 3293511))) (node (node (node (lf 9731907719) (lf 12885426211) (lf 9731907719) (lf 9731907719)) (lf 15906218125) (lf 14832738501) (lf 1080995317913796814)) (node (node (lf 12147925139) (lf 14227767363) (lf 12147925139) (lf 12147925139)) (lf 417811) (lf 8043744303020015894674) (lf 2039929)) (node (lf 7010483411371519295630) (lf 11658900736126696767532) (lf 139103322218709) (lf 3260685)) (node (lf 6912532487) (lf 14295867589) (lf 128108608659625) (lf 3342675))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 286725) (lf 286725)) (lf 127005338427527) (lf 15369543813) (lf 136904835915945)) (node (node (lf 11342585993) (lf 1597603) (lf 11342585993) (lf 11342585993)) (lf 7449485359) (lf 15906480269) (lf 62129856946225)) (node (node (lf 14295670933) (lf 15033983072) (lf 14295670933) (lf 14295670933)) (lf 1482805) (lf 51132995510293) (lf 1024123)) (node (lf 8191210140077751713934) (lf 139101174472891) (lf 14832804045) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (lf 101716705222821) (lf 127007486173319) (lf 1007723)) (node (node (lf 96217938911367) (lf 16107462768) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 14966972559) (lf 132507057660081)) (node (node (lf 2214764553) (lf 123159530176596) (lf 2214764553) (lf 2214764553)) (lf 9002857884217955877012) (lf 5839044630) (lf 563017030879117372)) (node (lf 123708011454609) (lf 4362592315) (lf 141302345490653) (lf 3309863))) (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 876591) (lf 630851) (lf 110016824868412175078228012)) (node (node (lf 7674638247921714299016) (lf 136350717116456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91880723694654925561987088) (lf 14027448465) (lf 2023669)) (node (node (lf 12684845197) (lf 125359358771296) (lf 12684845197) (lf 12684845197)) (lf 136352328261800) (lf 8255152219) (lf 901182)) (node (lf 55528088969221) (lf 106115691421881) (lf 130307497681061) (lf 3326269))) (node (node (node (lf 13355901063) (lf 15302115428) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 1053962173398220994) (lf 62129856897071)) (node (node (lf 14161240211) (lf 13087801408) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 6107603027) (lf 16980582645)) (node (node (lf 88521357582479) (lf 136354877866086) (lf 88521357582479) (lf 88521357582479)) (lf 16845856923) (lf 68725718556749) (lf 3195139)) (node (lf 8412490009117514285188) (lf 680003) (lf 127008828350631) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 56630687948871) (lf 132506789388457)) (node (node (lf 11611021453) (lf 14362632278) (lf 11611021453) (lf 11611021453)) (lf 7449600047) (lf 7449747535) (lf 62129789829168)) (node (node (lf 188435) (lf 15436636262) (lf 188435) (lf 188435)) (lf 32988906012692) (lf 50583239688212) (lf 1007675)) (node (lf 6510092321) (lf 106115557138605) (lf 123710025195679) (lf 3293467))) (node (node (node (lf 4630683653) (lf 10604380176) (lf 4630683653) (lf 4630683653)) (lf 6789194545579406164104) (lf 1908935) (lf 2056427)) (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 62128917192783) (lf 9445818464107210014896)) (node (node (lf 2147647496) (lf 15772319828) (lf 2147647496) (lf 2147647496)) (lf 3422871575) (lf 15101255893) (lf 141304224653533)) (node (lf 417827) (lf 516155) (lf 6913040483) (lf 3260715))) (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 1532077) (lf 745551) (lf 139104396091597)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 16174948557) (lf 2007219)) (node (node (lf 14832607393) (lf 131956428636256) (lf 14832607393) (lf 14832607393)) (lf 8254890043) (lf 16846151899) (lf 141304224686305)) (node (lf 88253503491431971867082756) (lf 141300197728433) (lf 9003074085041039229092) (lf 3227973))) (node (node (node (lf 1140924423) (lf 16107421808) (lf 1140924423) (lf 1140924423)) (lf 11879686309) (lf 7315529805) (lf 7449927727)) (node (node (lf 5704425491) (lf 125357211287616) (lf 5704425491) (lf 5704425491)) (lf 8855301943827497320616) (lf 102157552558725185994768402) (lf 16980549845)) (node (node (lf 105014032031887) (lf 16643981419) (lf 105014032031887) (lf 105014032031887)) (lf 68723839311931) (lf 12839492372788973043788) (lf 3293443)) (node (lf 3154452519) (lf 1728707) (lf 8781695141208057757862) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 14430101703) (lf 16712081641)) (node (node (lf 918828891648401540) (lf 15302156388) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 495439944778039310) (lf 132507192107217)) (node (node (lf 712727) (lf 1925315) (lf 712727) (lf 712727)) (lf 99517816152213) (lf 14832803989) (lf 1135045110511911098)) (node (lf 12953329823) (lf 139101174472877) (lf 122609976598687) (lf 3293473))) (node (node (node (lf 13221568645) (lf 98965710602256) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123400) (lf 14027366537) (lf 62129722662957)) (node (node (lf 1771031555610981269512) (lf 116559507521576) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 62125695672361) (lf 53331750395921) (lf 9445818463007429755056)) (node (node (lf 10671579283) (lf 123159664394326) (lf 10671579283) (lf 10671579283)) (lf 3355754518) (lf 2040023) (lf 9445872513900345000124)) (node (lf 1466531) (lf 105565935583406) (lf 59930162520101) (lf 3211569))) (node (node (node (lf 4765048839) (lf 11275583528) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 1695949) (lf 139104127590573)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 132505178579089) (lf 2023603)) (node (node (lf 14832607373) (lf 15301697636) (lf 14832607373) (lf 14832607373)) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 141303956119745)) (node (lf 125905692598437) (lf 9445602264933595545776) (lf 9003074085041038983332) (lf 3162439))) (node (node (node (lf 2751602697) (lf 11275624488) (lf 2751602697) (lf 2751602697)) (lf 11611185293) (lf 3984911095072614285324) (lf 132507192058031)) (node (node (lf 5704687637) (lf 131954281152576) (lf 5704687637) (lf 5704687637)) (lf 3959857203) (lf 14698602707) (lf 16443416757)) (node (node (lf 122606218043535) (lf 136355548954736) (lf 122606218043535) (lf 122606218043535)) (lf 68723839311917) (lf 139103053766869) (lf 3227913)) (node (lf 56627600613383) (lf 55531042021381) (lf 132506789404901) (lf 3162451)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (lf 26391030824968) (lf 14430036103) (lf 1925227)) (node (node (lf 113809185431687) (lf 1925155) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 14027448463) (lf 132507057856721)) (node (node (lf 118208171532423) (lf 16644595832) (lf 118208171532423) (lf 118208171532423)) (lf 6936804533563976614036) (lf 1761367) (lf 68726792364093)) (node (lf 123708011454623) (lf 16980091061) (lf 6510313552) (lf 3309861))) (node (node (node (lf 11074183301) (lf 116557896908816) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 1712265) (lf 68726792429613)) (node (node (lf 97316510998665) (lf 126455112319016) (lf 97316510998665) (lf 97316510998665)) (lf 35737416572945) (lf 12396716465226540220432) (lf 811091)) (node (node (lf 14698111123) (lf 15772336214) (lf 14698111123) (lf 14698111123)) (lf 136901614280873) (lf 2040033) (lf 8255299647)) (node (lf 24741763391493) (lf 35738289143856) (lf 59380406698020) (lf 3178813))) (node (node (node (lf 13355786375) (lf 1597598) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 132506252353681) (lf 1859795)) (node (node (lf 990895282853200012) (lf 138553766936676) (lf 990895282853200012) (lf 990895282853200012)) (lf 12819325107) (lf 68725718605909) (lf 1157563658807279808)) (node (lf 99517413499013) (lf 9445602263833815416992) (lf 60480052543558) (lf 3342663))) (node (node (node (lf 11342520455) (lf 12886237248) (lf 11342520455) (lf 11342520455)) (lf 8707709976289488437388) (lf 15906480325) (lf 1080995317913600174)) (node (node (lf 14295408787) (lf 14228676692) (lf 14295408787) (lf 14295408787)) (lf 12550840499) (lf 1744981) (lf 17249018103)) (node (lf 8191075032088930599054) (lf 11658900734477227950124) (lf 15101305045) (lf 3293453)) (node (lf 88859811084653856798556166) (lf 15369609413) (lf 136905372803303) (lf 3178845))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 783718705347707014) (lf 125908377182341) (lf 15638257833)) (node (node (lf 1155085) (lf 14227767331) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 8707854109071898083468) (lf 62129856716849)) (node (node (lf 117110136283269) (lf 15301640259) (lf 117110136283269) (lf 117110136283269)) (lf 33538661834789) (lf 50583239802948) (lf 8389615707)) (node (lf 1318945) (lf 12685107381) (lf 16980353237) (lf 3326229))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 101716168319113) (lf 127008023044231) (lf 1941739)) (node (node (lf 113810124955783) (lf 16644333688) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622121) (lf 16040714383) (lf 141303419314385)) (node (node (lf 2147663892) (lf 125358553464916) (lf 2147663892) (lf 2147663892)) (lf 9002857885867424645268) (lf 14967038163) (lf 68726725247036)) (node (lf 1335331) (lf 4362592303) (lf 17248821471) (lf 3162411))) (node (node (node (lf 1543577607) (lf 9664552976) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 745549) (lf 139104396091621)) (node (node (lf 7674638256168252850316) (lf 138549740404776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91882494649641645491191848) (lf 132506252353743) (lf 2056437)) (node (node (lf 14832328845) (lf 126458870415456) (lf 14832328845) (lf 14832328845)) (lf 1531963) (lf 6241869851) (lf 141304224751857)) (node (lf 55528894341157) (lf 106115691389105) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 13356032135) (lf 15436333158) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 1679437) (lf 7584211023)) (node (node (lf 7748434236364146507923) (lf 116561118134336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 5704933395) (lf 16712114405)) (node (node (lf 87421577519247) (lf 138553901154406) (lf 87421577519247) (lf 87421577519247)) (lf 9224227824150620029082) (lf 12839366271999406669900) (lf 3227907)) (node (lf 8412526037914533249156) (lf 811075) (lf 131407143297191) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 56630687883271) (lf 16712016101)) (node (node (lf 13758505101) (lf 15033172003) (lf 13758505101) (lf 13758505101)) (lf 11879702695) (lf 7449731143) (lf 62129789599792)) (node (node (lf 5838659603) (lf 876611) (lf 5838659603) (lf 5838659603)) (lf 29140413874196) (lf 14295916693) (lf 16980599003)) (node (lf 53330676293649) (lf 12953559221) (lf 123710025162911) (lf 3178785))) (node (node (node (lf 4630814725) (lf 9663963152) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123428) (lf 1630345) (lf 1941613)) (node (node (lf 26940249612301) (lf 105564391079976) (lf 26940249612301) (lf 26940249612301)) (lf 62126769446959) (lf 53331750412305) (lf 8892402629997261095088)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 4228177943) (lf 1761493) (lf 139104127525053)) (node (lf 811043) (lf 516143) (lf 106993846205060452603936802) (lf 3309867))) (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (lf 1925293) (lf 876623) (lf 139104396091565)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 14027432081) (lf 2056439)) (node (node (lf 12684796045) (lf 136354475212896) (lf 12684796045) (lf 12684796045)) (lf 4228341811) (lf 14967070875) (lf 141304224686273)) (node (lf 88255274378863047984037892) (lf 141300197695665) (lf 8707908163813707907236) (lf 3260741))) (node (node (node (lf 2751537159) (lf 16644292728) (lf 2751537159) (lf 2751537159)) (lf 12685025453) (lf 6241755205) (lf 7449731119)) (node (node (lf 46732801122323) (lf 126456722931776) (lf 46732801122323) (lf 46732801122323)) (lf 8855234388183685070992) (lf 14430150867) (lf 16980549813)) (node (node (lf 122606218076303) (lf 16644923512) (lf 122606218076303) (lf 122606218076303)) (lf 68723570860085) (lf 12839492374438441812044) (lf 3326211)) (node (lf 56628003282983) (lf 1859779) (lf 9076843046387410583718) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 26391030841380) (lf 15503843527) (lf 136905372803241)) (node (node (lf 1216014783430647814) (lf 15435874339) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819226791) (lf 14027448519) (lf 141303419363537)) (node (node (lf 5838659603) (lf 16107044931) (lf 5838659603) (lf 5838659603)) (lf 103916265447589) (lf 16443416725) (lf 2072701)) (node (lf 15100813471) (lf 16980123837) (lf 1008928926708973774) (lf 3326241))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034107016) (lf 1908933) (lf 68727060930637)) (node (node (lf 2951623176328392572936) (lf 117659019165736) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 35737416605713) (lf 62127843418129) (lf 1007715)) (node (node (lf 12550660251) (lf 125358687682646) (lf 12550660251) (lf 12550660251)) (lf 4161060886) (lf 1843413) (lf 9445872513899808129212)) (node (lf 1859747) (lf 105015844126878) (lf 55531981545509) (lf 3244337))) (node (node (node (lf 9597689991) (lf 12080889908) (lf 9597689991) (lf 9597689991)) (lf 1532067) (lf 1679555) (lf 139104127393965)) (node (node (lf 5570224147) (lf 126455917625396) (lf 5570224147) (lf 5570224147)) (lf 132503030849681) (lf 16175079633) (lf 2056419)) (node (node (lf 846764701211852940) (lf 15772450916) (lf 846764701211852940) (lf 846764701211852940)) (lf 12819341499) (lf 1810525) (lf 141303419248833)) (node (lf 99517145063557) (lf 9445602264933595545760) (lf 1892455) (lf 3211591))) (node (node (node (lf 9740061023700435124228) (lf 12080021539) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906218149) (lf 14832771277) (lf 132507191861423)) (node (node (lf 46732801122309) (lf 136352327729216) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 14430134419) (lf 16712130791)) (node (node (lf 122608365592727) (lf 138554572243056) (lf 122608365592727) (lf 122608365592727)) (lf 68723570810925) (lf 14832853205) (lf 3293449)) (node (lf 3154436103) (lf 11953868503918561476612) (lf 136904835916005) (lf 3227987)))) (node (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335525) (lf 15503777927) (lf 893035)) (node (node (lf 96217938927759) (lf 1335403) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 14966972615) (lf 132507057856689)) (node (node (lf 2214780949) (lf 16912449603) (lf 2214780949) (lf 2214780949)) (lf 9002857885867424759972) (lf 5839142982) (lf 68727664902236)) (node (lf 12953329809) (lf 16980091053) (lf 6510313504) (lf 3162407))) (node (node (node (lf 13221666949) (lf 117657408552976) (lf 13221666949) (lf 13221666949)) (lf 876589) (lf 1908873) (lf 110016824881924623630630956)) (node (node (lf 114908697043081) (lf 11275165736) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446953) (lf 12396716473473078771728) (lf 811059)) (node (node (lf 102815008776339) (lf 131955757547606) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184553) (lf 136354475983060) (lf 999534)) (node (lf 55528357437477) (lf 35738289143840) (lf 55531914428452) (lf 3244349))) (node (node (node (lf 10134610055) (lf 14228373588) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 1925327) (lf 1957999)) (node (node (lf 14161191059) (lf 136351522422836) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 8855446076609906966672) (lf 1859763)) (node (node (lf 990895282450497676) (lf 15435915366) (lf 990895282450497676) (lf 990895282450497676)) (lf 12819325083) (lf 53332555767885) (lf 1157561459784024256)) (node (lf 125906229502117) (lf 1597507) (lf 60480052543526) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 548899) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 13758931085) (lf 1076488969238724782)) (node (node (lf 117110136283283) (lf 14362001475) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 51132995625029) (lf 17249018041)) (node (lf 8191210140627843104918) (lf 11658900736126696718380) (lf 139103322218701) (lf 3293455)) (node (lf 96218610196615) (lf 13758931077) (lf 16175145191) (lf 3244381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce24bdc40d0a3d 0x3d4093497d8b0e 0xc74366832692ff 0x4040ee8399063b) (w 0x4040eb831c9303 0x261638287429307 0x141a4c3c4e30a41 0x1d0a4c4c71f0d72)) (q (w 0x194254498b8d72 0xa540a085910306 0x11024c6c2530522 0x11fc04a498f8c0e) (w 0x1bcc37a84089323 0x1cec36387369327 0x1cee07a830c8e6f 0x1cc005499585e6))) (q (q (w 0x1b242ea499780de 0x7b419845cf8b9e 0x1eac0e78247075e 0x1d9c3b187690f32) (w 0x49a2eac00b0ec2 0x19843a04999822a 0x267635d83329337 0xcca4cfc6c10a41)) (q (w 0x138c28449a185e6 0x4d407d81569347 0x238432388d4934b 0x191c49349a791ba) (w 0x1cc24d4c92f1266 0xecc12d49ab8d9e 0x16b42ee49ad8762 0x237c29d88ce935f)))) (q (q (q (w 0x23dc29d88e69363 0x21bc0ce88f69367 0x20ac3f049b5929e 0x26e620e8068936f) (w 0x172a4ddc6470b95 0x106c2f749bd8c26 0x2706382873e937f 0x8c18749c38926)) (q (w 0x271e35c873e938b 0x138c28549c98a3e 0x273638287409397 0x74c0ec895704b5) (w 0xea43a149cf8362 0xc824e9c70513a3 0xb6412d49d58daa 0x2766179830e93af))) (q (q (w 0xf724edc3a90781 0x191c39b49dd85ce 0x1b3436d873293bf 0x278e0f5833093c3) (w 0x279637286ed1261 0x279e37786ed119d 0x1f9a4f4c6610d1d 0x91c22987af100e)) (q (w 0x27b617f832093d7 0x124c4e449ef81fe 0x107400f44918922 0x27260e9831c8927) (w 0x1bbc4f8c3910e69 0x91c3b887b093e7 0x27d64c5851e8f63 0x1cd24fbc6bf0b7d))))) (q (q (q (q (w 0x96a4fcc39d0dde 0xb3416c89fb8e22 0x27fe330874493fb 0x7a500c26d04b5) (w 0x1cd248ec8a7123a 0x193439b4a038d96 0x146a503c589140b 0x76420083250dc2)) (q (w 0xcf43804a098dea 0x124e1f584929417 0x8ca506c2e7046d 0x1cda507c1b10366) (w 0x1c2c3a14a118c5e 0x285635d87429427 0x5ea50bc70f0aa9 0x1b042854a1981ba))) (q (q (w 0x1ebe3d782469437 0x287630382030469 0x155250fc58313f1 0x1d1209ec4f9027a) (w 0x74c11b4a218cbe 0x262c2904a2385b2 0x214c42e801e944b 0x1864173823490bb)) (q (w 0x28a61d483be944f 0xf02515c2f30619 0x24fc516c3a9057e 0x28c61b98a28945f) (w 0x1c82519c7050e45 0x28de3178a358e0a 0xf4a51cc3a90661 0x196a51dc297051e)))) (q (q (q (w 0x153c2cb4a3d88fa 0x60c0bd849f147f 0x290e20085d09483 0xc32522c7130dc5) (w 0x26dc40e4a478d82 0x27424dbc67108a6 0x292e51c8a498d76 0x1eac526c8270ecd)) (q (w 0x9dc32d4a4f8016 0x8da528c5cb0ba2 0x294e32d827104ee 0xe261c4839b04b5) (w 0x114c0058a4d0fc5 0x2956179830a949b 0x16f252bc8270fc5 0x15e42aa4a598d6e))) (q (q (w 0x297609c855494b7 0x172a52dc13914b5 0x1afc1984a5f8ca6 0x298e179833094c3) (w 0x29961c5839f04b5 0xed2533c1c30b7d 0xd7e0c1817d06be 0x28f23b7c7710edd)) (q (w 0x8dc2e882710d46 0x1a8e19e81d90b9a 0x16ea3b8c6c10661 0x147a51ec5070d7a) (w 0x3ec4f64a6989c6 0x29ae381874293db 0x4c2536c1c3042d 0x29c62848a6f81a2)))))) (q (q (q (q (q (w 0x298a539c7050e3d 0x102c28f4a758752 0x170a53cc4e314ef 0x29a44744a7b8386) (w 0xa3c110820694fb 0x2a0629d892294ff 0x102c541c1150a49 0x2a1e31c8720950b)) (q (w 0x2a02544c1931071 0x1aaa545c41b150a 0xe4c4d64a8d8856 0x2a3e0ca83dd07b6) (w 0x96c4d6838307ad 0x2a460ca8a8f05b2 0x2a4e0d9828f040d 0x276a54ac4b90b41))) (q (q (w 0x2a3446e4a97831a 0x158438f862f0c62 0x1ab446e4a8d8e0a 0x2a3254cc62f0c62) (w 0x2a3637485e70bc6 0xcf41108a9914e5 0x178c37b8a8d0e02 0x1c7a546c5610bce)) (q (w 0x2a6e2e68a998c5e 0x1c143738701043e 0x17942f186f711aa 0x282a546ca8d0ac2) (w 0x1ab447a4a0b8dd2 0x23b438f862f0c62 0x7ac3828a751536 0x178c2b085e50bce)))) (q (q (q (w 0x87c19f8a0b151a 0x178c37b87010442 0xbcc2dc830e8443 0x179e2b080f50a1a) (w 0x21944ab833f1521 0x1d9c0054a9191da 0x179c5484a9d8ed2 0x1c7c53a82010366)) (q (w 0x1b9c382856103d6 0x1bdc5058a8d0442 0x1b9c54d42218bc6 0x2a3637385ca8bcf) (w 0x2a463178631126e 0x6e40e185e7126d 0x178c20d82f3061e 0x158438289a30bca))) (q (q (w 0x2a7e36085088bcf 0xa3c1ec4aa1861e 0x3d42f34aa3852e 0x106c45b45e79516) (w 0x158407a89a30bce 0x2342110ca8b0442 0x1ba42f3c41b14d2 0x102c2f34aa58816)) (q (w 0x2a46548893e8bcf 0x106c2058a4b14f9 0x1c042f3833b03d6 0x2a2c37b8221154a) (w 0x63451642218bc6 0x2a2e03a812a8bcf 0x1c8a522c4f51489 0x1ec44124aa586e6))))) (q (q (q (q (w 0x2aa6238871e954f 0x7a555c0e90a19 0x2ab6190898305fe 0x572557c20104b5) (w 0x3d44ec4ab1826e 0x293e52782469567 0x3d455ac6bb0619 0x91a552caa506e6)) (q (w 0x1ae438f4ab78f56 0x1aec38f4ab98a12 0x2af635b85ba9577 0x96a3f1c7e308a5) (w 0xe1c12d4abf8702 0xcf45568ac18732 0x2b0e4798ac0955b 0x2b1628386b90e45))) (q (q (w 0x27e4563c6db0649 0x2b2e0c980ca9593 0xc3a566c55702c1 0xcfc3804acf81ea) (w 0xc0a568c6e50e96 0x23413e430381c6 0x32c0c980aa95a7 0x1da43b389968157)) (q (w 0x2b5e32a85cc95ab 0x1d863b187610015 0x250a3b1c1150a45 0x268a542c41b150a) (w 0x18c438f4ad981ea 0x24fc56ec70515b7 0x24dc55288e90ea6 0x1b9c374856111a2)))) (q (q (q (w 0x2b3a534c40b14d2 0x1c7a56fc1a9035a 0x1d4c38284291522 0x178c55288e91523) (w 0x88453c85610bca 0x28e44744ae18836 0x2b8c2b08a9e95c7 0x2b8e03a883e953f)) (q (w 0x178c0f58a91153d 0x88453c85610bca 0x81a2f2c41b150a 0x276a548c1b3155a) (w 0x2ab60c58a9f857a 0x28ec572c19510c1 0x31441f8aad11d2 0xc7417f801f0072))) (q (q (w 0xa3c14c81b30642 0x2b9e0c68a289477 0x28ec1b4838f11d2 0x19c1f5842b085e) (w 0x28ee1f88506885f 0x2c574c1110255 0x1eac3b48767132e 0x28cc1ba836d048e)) (q (w 0x24ec44588ff0ac2 0x10bc19d88e9031a 0x2a4413f8201116e 0x179407480ed01e6) (w 0x29e449e8ae111a2 0x106c03383eb14d2 0xf4a110ca850442 0x106c53e442f8332))))))) (q (q (q (q (q (q (w 0x179620582210e96 0x17943b3c1eb1495 0x1da60d98a7e8bcb 0x21841cb81951545) (w 0x6cc56882071506 0x8842f2876714fa 0x19c37b840b0836 0x106c54042218bc6)) (q (w 0xe9455342218442 0x1cfc3a1828d0ce2 0x17962c387368bc7 0x16823d5c2f30669) (w 0x1b0419a49978d0e 0x101c2e84a698a46 0x29e608a8a68880f 0x88253ec38f0641))) (q (q (w 0x8860f5840b14f2 0x4b253fc19f1079 0x65442f4a8581e2 0x2a9e0ca83d29523) (w 0x31a568c13502b5 0x1c143924ae1811a 0x2bae3a386b28e4b 0x5f2576c13902b5)) (q (w 0xd8c37140dd81ba 0xddc390436586ca 0xaf41e14aef8c72 0x2afe1c68abe95e3) (w 0x2bce1c1839304b5 0x16f257ac6690e7d 0x2be61878af78d7e 0x2bee35984790d59)))) (q (q (q (w 0xf6c1eb82d3157d 0x1b6c136831e95fb 0x32257fc2710e66 0x198439f4b01813e) (w 0x17dc2d885ee9607 0x2340b04b058dee 0x2c2635b871e960f 0x25cc55f4b0b8b76)) (q (w 0x20ac3e54b0d8722 0xbf40f2831e8f97 0x6e418e4b0f849a 0x1286250867c9623) (w 0x2c4e335866d13d5 0x177a58ac6bd0bc1 0x19842ee4b178cc2 0x2c6e330868c9633))) (q (q (w 0x25aa58ec6b70bb9 0xb844d64b1f8c2a 0x1c82590c3d707ba 0xa3c1ed4b238c62) (w 0x2c961c68abf135a 0xf5c1ee82df1359 0xb4c04f82a2964f 0xe3455f8b25135a)) (q (w 0x1b6c190438d964e 0x142c2ab80e90e6a 0x2c542914b258a0e 0x2ca62c18734962b) (w 0xc72595c13706cd 0x2c42596c0310066 0x4dc0ad4b1181d2 0x2cc63238732965f))))) (q (q (q (q (w 0x2cce49786611251 0x280250fc751143d 0x1742f74a018522 0xc9c17e8a00966b) (w 0x60a193c3dd0642 0xd42e84a01814a 0x1b2436f831e806b 0x1b2436f8322966f)) (q (w 0x1dbe3b7800a9673 0x32259dc6f90bdd 0x7841914b3d8132 0x16b42ef4b3f8de6) (w 0x2d0e01c81609683 0x1cca5a2c5ad0bc1 0x1ce25a3c62f0e06 0x12a25a4c62f0e06))) (q (q (w 0xb044974b4b8142 0x1840604b4d907a 0xe1412d4b4f80b6 0x16c42f44b51872a) (w 0x114c52b87cc96a7 0x1b5c2e94a5787f2 0x189c3994b558e62 0xf5c19083270db6)) (q (w 0x9d40f243278722 0xec4c84b578072 0x2d5e0d88b569323 0x1c52104c1b30411) (w 0x18a433f47158c5a 0x19ee314867a8cff 0x102227dc3ed09f5 0xfa44c9440987d2)))) (q (q (q (w 0x81e0d982069327 0x19f2105c1b30415 0x189c32c467d8c52 0x196e313865a8cb3) (w 0x79232ec6270cb9 0x6c40f141e58362 0x79e0d881e683c7 0xc0a0f4c1b103d1)) (q (w 0x18a4250430386c6 0x128630f864486c7 0x1902321c61f0c85 0x187c31f46418c3e) (w 0x7f60d581fc8c7f 0xfe2276c3e509d9 0xf8c20843f987c2 0x104e1f184128823))) (q (q (w 0xfda0e6c1a90399 0x188433843f787c2 0x16be31185ae8c8b 0x7420e7c1a9039d) (w 0x1f450e41d18352 0x287619c8a228ce3 0x290a511c87d1585 0x1bac56b4a438de2)) (q (w 0x101e37884069587 0x2bfa56bc6eb16a9 0x189c5294aff8736 0x2c3e12b8b0e94a7) (w 0x2c4a593c199164d 0x6641c64b138c42 0xa4e149898c871b 0x2c92351c6e90d45)))))) (q (q (q (q (q (w 0x6a42ea498d8dde 0x1db63b6800a8bab 0x2a3b2c7650015 0x1e9c123400b8ed6) (w 0x1e9e3d482468ed7 0x114a123c7ad048d 0x1f8422947a98fbe 0x1f7e3f284528f5b)) (q (w 0x114a3f0c7e708a5 0x1fe427644538fd2 0x1f9e3fb84ec8fcb 0x13b23f4c7fb09d9) (w 0x202c2d744ed8fea 0x1fde40785ae8feb 0x16ba3fcc80d0b5d 0x20a43cf45af9012))) (q (q (w 0x1f5641487d48f3f 0x1daa3fdc8291035 0x20a43d4476b9052 0x13b641484ec8f53) (w 0x204a2d7c8290b5d 0x20ac3b248099056 0x1e9e41587a68ecb 0x1dd23d6c82b0f59)) (q (w 0x209c3c14775904e 0x1e6e413879a8f07 0x1f323d1c8270f45 0x209c3ec47cd904e) (w 0x1f9e41387e68fb3 0x1f3a3fac8270fe9 0x20843bd47cf9042 0x1ee641087b88ef7)))) (q (q (q (w 0x91a005c8210015 0x20843ef42479042 0x1dde40387768fbf 0x1dfa3bec8070ef9) (w 0x201c3c6477f900e 0x1e5640387948f1b 0x1f6a3e8c8070fa1 0x201c3f847db900e)) (q (w 0x200e40388028fe3 0x1f823b6c8070ed9 0x201c3f247e1900e 0x1de63e387788fcb) (w 0x1f123c3c7c70f0d 0x1f1c3cb47c58f8e 0x1eee3e387ba8f2f 0x7a3e3c915003d))) (q (q (w 0xfb400f445b88b6 0xfa61f4801e87db 0x7a403c881003d 0xf7c00f480b9226) (w 0xfae1f5801e87bf 0x7a1f7c3ef003d 0x118400f445788ae 0x2036459801e88c3)) (q (w 0x7a407c909003d 0x239400f481391fa 0x2086490801e9037 0x7a413c919003d) (w 0x243400f48299202 0x2206482801e9057 0x7a459c8cd003d 0x74232401f9076))))) (q (q (q (q (w 0x20ee4428464803b 0x1192009c01308c9 0x228441d40198032 0x1f1e45087c688cb) (w 0x201a181c1b50605 0x227c4054807834e 0xf7e44183de9017 0x1fda1f7c1b707dd)) (q (w 0x6bc3fc47f7835e 0x16be0d785ae8ff3 0x20323fac1af0fe9 0x2254407480d90ea) (w 0x204e4448812901f 0x208240dc87d1035 0x229441348219156 0x20a64468828904f))) (q (q (w 0x2202415c8991055 0x21e4459483b9122 0x7e418801e9103 0xa4a442c6ef15fd) (w 0x18443514293802a 0x22860e18af88d47 0x1c9c459c62f0ba5 0x70c4fb830a919b)) (q (w 0xbdc17a8a4e91cb 0x6400e891c91fb 0xc2a480c96f0026 0xbfc191490595ee) (w 0x198446b490983b2 0xb0c1e0490d91ba 0x245603a821c9227 0x70c18549198582)))) (q (q (q (w 0x27de1f8851a9243 0x2be659186bb1241 0x17cc57fc65f0e81 0xcca592c6d70e06) (w 0xf418f4b5585e2 0x2c3e58782fd16b3 0xf5c442829104b6 0xfda193c32707ba)) (q (w 0x1ea40e28b5b8f92 0xf0a5aec5bd0b76 0x2d5c0b04b5f857e 0x2c2658485bc96c3) (w 0x2d8e27384e51499 0x19625b2c4b30b45 0x1cd418f848104ee 0x2d9e36786d50e66))) (q (q (w 0x27ea5b4ca1b0619 0x27ee39b873504e2 0x293a55acab50e45 0xc9a5b5c1ef03ea) (w 0x29fa193c3910dde 0x2db60c385a30972 0xc8401e827703c9 0x1cdc39a86db063e)) (q (w 0xc9c5b6855716df 0x8342f388e70722 0xc9e49688890dde 0x16645b6c3b90ebd) (w 0x2c3c1904b718d02 0xb4c12d4b0f85fa 0x1ac0654b7385be 0x8340dc8b57043a)))))))) (q (q (q (q (q (q (q (w 0x2dde0868a9c96eb 0xccc5b983a107a5 0x87403a8121107a 0xc7419081b905e2) (w 0x2de6496888901d2 0x32414e808d04b5 0xa761068b0f0196 0xa745bdc4ab0b41)) (q (w 0x1d441e8b7307a6 0x22245bc812d00d6 0x1bbc1c88b0f125a 0x12ac063429d841a) (w 0x204c2ab80990b46 0x26b413b81dd0e72 0x2d5c36d82ff10be 0x2224377831d0642))) (q (q (w 0x2de61c883d3125a 0x1a1c3448a590e81 0x3a409682150b42 0x2d341e983a116f2) (w 0x1a04106829d054a 0x57214ec391124e 0x1ec0604b798b12 0x2694409809916fb)) (q (w 0xf4c4d6808d1302 0x62c42f883d16e6 0x2c3c4968889053a 0xc9c5b888e70722) (w 0x29fa14ec20d0dde 0x6e410e8a7f80ea 0x4b25bfc0e9063a 0x29fe0c38b7f14fe)))) (q (q (q (w 0xa7453f819f1699 0x1a045b888e70722 0x7cc2ef429d864e 0x29fe2d68661064f) (w 0x17ca5b8c6f91252 0x27c050841b0cfa 0x7ac0f9885f1252 0xc9417886df066a)) (q (w 0x2dec5bfcb750192 0x3a4340806b0242 0x2e0e20d85f29703 0x1b7c38687410cbe) (w 0x2a741928929156e 0x7ac0f9832f03da 0x33c0dc81bf038a 0x4ac10e821b0222))) (q (q (w 0x221c49380e91702 0x1eba5c0c92b11f6 0xcbc1d68217037e 0x12cc2294b85875e) (w 0x2e262d08b87895a 0x1dbc3b68b851426 0x49c039806f021a 0x21c5664b8b825a)) (q (w 0x1d425c80bb0b46 0x2e2c0748b81107a 0x24ac47d8887124e 0x2e063858548959b) (w 0x1b0a5c6c59b170e 0x1a4434785b50e7a 0x1db406880d3171a 0xccc1d687b10f5e))))) (q (q (q (q (w 0x7c40f6832505e2 0x86c0dc81bf038a 0x3a4092811f043a 0x86c197812881a3) (w 0x2e3e07d8812971b 0x3245bf808b0132 0x2dfe03581230196 0x434509876f170d)) (q (w 0x4a45c681c500a2 0x12ac5bf821d0436 0x23ec44389270d02 0x62c41e885f1256) (w 0x151c17d80d896ff 0x1674229876d0a86 0x1ebc039806f0246 0x3661d68b8d0f62))) (q (q (w 0xd5419980d50265 0x1e2c1bf870d05f2 0x1f843ef87bd0f5e 0x19a406c8a130f52) (w 0x1a3c31a86330cce 0x2b340688b7f0d22 0x249c3778717060a 0x35649588fb110e)) (q (w 0x2e1c2a3c70b0e7d 0x1ce25bfc687159b 0x23c19286590db6 0x2e460b08b57011a) (w 0x18cc3454b938dde 0x1ec45bf859c972b 0x28541994b97875a 0x5ec0a18b7c9733)))) (q (q (q (w 0x3ec4098099023a 0x1d125becb930202 0x84c19b4b9b8d0e 0x2e6c2ce4b9d8252) (w 0x217c5be8557172e 0x24ac47d8887041a 0x1a045a682b50556 0x1ec45bf85a096fb)) (q (w 0x1c343d84b7f875a 0x284c3438b870e82 0x2df65be80d4973f 0x2df25d0c1f31681) (w 0x239c1e483cf16e2 0x16645b6829d124e 0x1d7a1e4c9230d02 0x1a042cc83c907a2))) (q (q (w 0xbf459543c9853a 0x2dcc5bec71116db 0x2dc406a4ba387b2 0xf1c06ac3b9124e) (w 0x62c42f883d1746 0x2dc614e892d1112 0x2e9649688891745 0x2e9e095832f0435)) (q (w 0x2e9442f4ba980ea 0x2eae0868a4c974b 0xf1c5d28a951079 0x2a445b8829d01aa) (w 0x16f42d58b8281ab 0x293a5b8c1eb041e 0xcc40e28b8385f2 0x1a145b84ba58432)))))) (q (q (q (q (q (w 0x2d1c3a04b718cbe 0x1be45b84b478d16 0x2dc649381f31252 0x1afc5d282150b79) (w 0xcdc1988111021a 0x221c493868516e2 0xad4155892b11f6 0x2dc45cf8b4696e3)) (q (w 0x23ec44383d90742 0xad415582a51256 0x1bbc06a8b4d033e 0x1ef41be40d58d02) (w 0x3541a24b478ed6 0x248c14e820d0792 0x2d8c28440d5873a 0xa762cd84ad0966))) (q (q (w 0x18d4319866701b1 0x1bc14e86910d1e 0xebc0688b8d00e6 0x366538854881a3) (w 0x1e2c5c384e50e16 0xa721e4c2470f62 0xa76039806f024a 0x1db439e87f90d85)) (q (w 0xca4076868d16c6 0xac13381f303e2 0xa7410e821b171a 0x166c25684b30792) (w 0x1a21e4c3ad075e 0x474213825b040a 0x203c12e806b0132 0x40407d87b1171a)))) (q (q (q (w 0x2e4c229871101d2 0x155c2af85590e72 0x198433389530b3a 0xf24348868f0c5e) (w 0x22544ab88651086 0x1bbc340820d01a2 0xeb41d7818b030e 0x187c310868c94e3)) (q (w 0x6ac0d48216969b 0x3a42ab8b92974b 0xf8441c850b0a0e 0x2e945388bad87ca) (w 0x61c340820d169a 0x3b45274baf8316 0x2e340df81c503e2 0x296a5d8c21d0436))) (q (q (w 0x296e387859309ea 0x2ece27b811b01cd 0x2ed607d813505fe 0x21325dbc143169d) (w 0x25be453896f16e6 0x1f8c09885591701 0x1bc5b18a9d0f12 0x2e2c5d880f301da)) (q (w 0x2d345d283ad075e 0x1e262d084b3095a 0x2e061e78b0f16e5 0x2e2e43281991085) (w 0x2e125dcc1991071 0x1cc037810d0eda 0x15225c2cba7024e 0x2ec45c3835106a6))))) (q (q (q (q (w 0x7c40f68b630ede 0x2e3410d80f301da 0x166c25684b3053a 0x142408f833286a3) (w 0x1d0c5c6c98b0d76 0x2d541924bbb8b36 0x29325aac0e9023e 0x1282526c1c50c66)) (q (w 0x1432250c7e1102e 0x12842af8bbd88e2 0x2d54094810d149a 0x86c0dc826703e2) (w 0x2e943778717043a 0x29340918b98949b 0x2eec348868f0cce 0x8345d68a13169a))) (q (q (w 0x29360c581870d02 0x3cc07681110edd 0x49a5dfc12d0256 0x1dba5e0c10d01da) (w 0x2f045df807300de 0x1ce25e1cb89177f 0x155c0748bc5958e 0x141c28581b90c5e)) (q (w 0xf9c48385bf0b76 0x2d345e183e507c2 0x2f1e3778ba51426 0x4345e4c2fb0665) (w 0x29365268bc69797 0x1e225e3c0e90a15 0x24dc47f80d181a2 0x15642834789949a)))) (q (q (q (w 0x2d8c3e983f9179b 0x1cc5df80d11786 0x12cc2568ba700de 0x2ee45d64bcf8b42) (w 0x2ebc5d48bcf10b6 0x2ea63778681041a 0x29325d7c5590b3d 0x3545a68ba51752)) (q (w 0x2d345d286ef0f12 0x155c508478981aa 0x2ee62d186911753 0xcca5e7c4810cb1) (w 0x2c442df4bd18d82 0xf841f389070a16 0x29c45264b1187ca 0x1a040c58187175a))) (q (q (w 0x2d8c2854a4d841a 0x1a3c31985b90cce 0x1bc092829d0d22 0xa7610b821b004a) (w 0x29360c68a4d11d1 0x2c445df8baf170d 0x29345dc820d068a 0x16645d28b4d0ebe)) (q (w 0x1e263c480d50d02 0x2e22526c7110e69 0x2840634a71975e 0x2e4c13d89909773) (w 0x41439c81610a36 0x264636d86ef0b0e 0x13bc0c38681041a 0x5845ab832497a7))))))) (q (q (q (q (q (q (w 0x2f563778587020a 0x2f4e0c3820d17a6 0x20fc2c381051725 0x61c0c58bd317af) (w 0x2f525e9c681041a 0x2c3c249919322 0x16f40e283f697ab 0x13bc4c84bd98b76)) (q (w 0x2f6e10686811323 0x2f763d487fd0ad9 0x20da5efc52f0f11 0x2b5455b4be18326) (w 0x178256ac3a7174e 0x41c1ef4be383e6 0x12e45eb4be581fe 0x20fa5f3c681041a))) (q (q (w 0x12e45f38be9833e 0x20fa5f3cbd30b42 0x218403a8bd70326 0x2f9c47483c1174e) (w 0x2f7c5e98681041a 0x164c48047898f12 0x14bc4a04bd38b2a 0x2c662d68b1897bf)) (q (w 0x4c00c801d1035 0x1e261ce878897cf 0x2fae2cd8b971735 0x199c3458b490e7d) (w 0x155c2af855908a6 0x2fac1d68b970f62 0x1c342af89ea9693 0x1d143a1859d0cce)))) (q (q (q (w 0x2fac5a48b979426 0x2eb415a82ab0dde 0x83434081870582 0xcd409182189693) (w 0x2fae0d581ad0352 0x188439f4b499692 0x2d265a48bed8c4a 0x2e0a5f7c1f10669)) (q (w 0xcdc19980f303e2 0x32a5c1cbcb173a 0x2cf25cec08b0102 0x2644dc4bf180f6) (w 0x13140654bf380f6 0x22c040801317eb 0x2fdc2c48b9297ef 0x2340604bf98202))) (q (q (w 0x1e225fec09917f7 0x2d261ce80d51692 0x1a2a27fc4ff0d85 0x224a5ffc61f0c42) (w 0x30060d481af0b7a 0x4b419585030d85 0x16f42dd82150256 0x189431189550e82)) (q (w 0x1a1c3448c011786 0x2eb4281cbaf0b42 0x2eb61608681041a 0x141c2dd83d11751) (w 0xf9c4838b1111c6 0x2eb428183e507c2 0x2d2406a8789057e 0x4445bb40d5873a))))) (q (q (q (q (w 0x4a25a4c3351623 0x2d2419582fb01f2 0xcae3c18219038a 0x1a041068bdb17ad) (w 0x1e0e06a87890582 0x2d260cf81951059 0x1e0c2978be911d1 0x3543c482bf0582)) (q (w 0x158453940d5873a 0xad41558b968f07 0x18c42dd47899736 0xf9c5cdc91f16ef) (w 0x1d023c4c78907c2 0x1584382871f0d0a 0x2fac5f6878912ba 0x24cc5b889cc8f13))) (q (q (w 0x61c1ec83a10f12 0x16643408759054a 0xf9c5cd89068f13 0x2dc43454b9b87c2) (w 0x24ac3188b7f173e 0x140c4998927110e 0xad41558b9b0f12 0x1e262b085a28a07)) (q (w 0x249c5b8c7051645 0xe3c2814b7f9266 0x1e0e31887828a07 0x140c47c88ed11ce) (w 0x1ef41bc4503857e 0xd345d4c76b173f 0xd343d88b86975b 0x1c9c38f85a30e0e)))) (q (q (q (w 0x18c42b08b089787 0x2f6e04c882097af 0x2eea281c0d50a05 0x2e5a1a8cba506a2) (w 0x197c2f986c901a2 0xd44348868f0c6a 0x7b44b386f90836 0x2e9414e8a7f03d6)) (q (w 0x2e6c4ae838f169a 0xd343d48b9e81a3 0x1c7c25684b30e0e 0x18c40df86910e4e) (w 0xa762b08b4d17ae 0x2e942ce83c91775 0xc1414e8561169a 0x3465cd80d10772))) (q (q (w 0x29c21a8cb4d1711 0x2d345d28b9b177e 0x34628180d501a2 0xf2635b870716b9) (w 0xde4538c3491309 0x17cc0f58217037e 0x16b449486f90836 0x1f143e48bd90b56)) (q (w 0x1c7c2ad8b870f52 0x12cc32f83c91646 0x18c4348868d095a 0xee40688933124e) (w 0x2d3406a8b9b060a 0x2a5c47c40d18a06 0x63414e88ec96bb 0xf041468bc29713)))))) (q (q (q (q (q (w 0x18c414e81bf0d1a 0x2fa62b08b4d17ae 0xdb41ba8bc115a9 0x2fa447683c30782) (w 0x2e6c1828b5d1712 0xd4256acb4d174a 0xa343d88bc30ab6 0xf04346836d06ea)) (q (w 0x239c318818d0786 0x34456a8933124e 0x2e6c2818ba5169a 0x18945d640d181aa) (w 0x1c7a281c7270e3e 0x14bc0684ad58c4a 0x170c03983f681a3 0x29c43d84b5d843a))) (q (q (w 0xa341e0837894e3 0x2d740df8a710486 0xd443d487c50f92 0x2c8c38f855b0b36) (w 0x1a3425684b30792 0x2d345d286310d22 0xf2617c86c286a3 0x10c421c809b0191)) (q (w 0xbfc28d825b1052 0x23419286e105fa 0x67c0b08b570116 0x248c37a8105071e) (w 0x23a428185570ac2 0xafc15582b5107e 0x83418282a50582 0x18c4445888d127a)))) (q (q (q (w 0x63414e4a71926e 0x250c538835117d2 0x2e6c068888b126e 0x2472068c0d5060a) (w 0x24c206acb9d17e2 0xd1418e429d8a5e 0x19940f785de86a3 0x46c08e891c94e3)) (q (w 0x2e262b0829c96bb 0x2e0c3da83ad0f4d 0x2e0e131861f0596 0x2e6e14182850e81) (w 0x2eb61f283e10a0d 0x2f0e14182850e89 0x2e745da8bf11035 0x23d441b885909b6))) (q (q (w 0x2bfe3818afe97d3 0x136c5ce8bf11041 0x2344d64c03976a 0x4744dc8b4f0306) (w 0x2fe4413807b0132 0xe744b588a51096 0x2d2a602ca5b176a 0x193c4d68465082a)) (q (w 0x1d3c35886270c9a 0x10ec3564c0789b6 0x1dc42844c098d62 0x7944338b5503e6) (w 0x1ac4359864f0bfe 0xe845c687410cbe 0x1d3c26d8b9d07b2 0x1bbc106886d105a))))) (q (q (q (q (w 0x209a3b8c39d030e 0x25ac4258bf917e2 0x2eec1d083d90e9e 0x2ed452d859d0956) (w 0x62c0c3820d0ee2 0x6340c38be9073a 0x197c35847718316 0x25a45df845296ab)) (q (w 0x2eee3108740971b 0x1bc09580510431 0xa943b8859e97d3 0x300c4274bf981a2) (w 0x300e0c3818b10e2 0x3445fc89770b3e 0x20243da4bf9854a 0x11b4404c2cb0c86))) (q (q (w 0x20443214c0b84c6 0x1cc10c4c0d8f52 0x303630f8c0c981f 0x20f41d08aff180d) (w 0x1d3c29783d90e66 0xe443778a5b180a 0x301e297885e95ff 0x2bfe0c5818715fe)) (q (w 0x14bc1ec88891359 0x301c602874f0c9e 0xf62602c6270722 0x301457f4c11935a) (w 0x239a57fc18b030e 0x30560c68c138a5e 0x2b824c8c991125d 0x222449689ad02f2)))) (q (q (q (w 0x1d3c29783d9107a 0x26461c88c071322 0x305457f859d0956 0x25da57fc18b030e) (w 0x303260bcaff1806 0x191439f4c1984c6 0x307635b85ad1837 0x307e165876b0f65)) (q (w 0x305a610c02d0b85 0x2fe415280d1041a 0x1fae3d487ea97f3 0xeb41984c17897a) (w 0x309613186429847 0x1dac10782f91845 0xf841f388110b7e 0x187c606864310fe))) (q (q (w 0xfdc3b787d29847 0xcd2613c3e1005a 0x4b2614c12b0426 0x2fe42cf4c2b805a) (w 0x30b631185bc97f3 0x1782617c6450e81 0xa0419b4c318d7e 0x187c56a4c338506)) (q (w 0x6ac0d4821895ab 0x30de1308726986b 0xfcc51e4c398c7a 0x11a45854c3b8c76) (w 0x2f5407c4b0b8c76 0xd245f58c1e97ab 0x30f651989851786 0x30e42cf818d0316))))))))) (q (q (q (q (q (q (q (q (w 0x2fe60688bf915aa 0x2d0261cc0530bc1 0x4b261fc2850502 0x16f2620c07301e6) (w 0xfcc5b14c438b5a 0x31165d685090a1a 0x1dba615c0731855 0x714096812b019e)) (q (w 0x14461c4c47842a 0x71401685be9873 0x1afc60585bc9893 0x4ac6148c33042a) (w 0x313623483f69897 0x3002627c46d1849 0x2cea628c2411816 0x16ea59dc5ff0836))) (q (q (w 0x7146104c538b5a 0x1d846238c0e9843 0x12f2607c8111032 0x170a62ac44d088e) (w 0x15b262bc46f08e6 0x1f7c54e880101da 0x1d3c4714c598fc6 0x13b262dc91f122e)) (q (w 0x3176280854301a6 0xd42404c2631011 0x4343b24c5f873a 0x4ac3da8c618222) (w 0x97c10a81c50596 0x2eac6144c638352 0x170c35f86231856 0x315c60c8c010b7a)))) (q (q (q (w 0x2e0c2dd4bab97d2 0xcd419586bf0a0a 0x83c10a8129066e 0x318412f82cb0f6e) (w 0x97c0e282cb0f6a 0x20743e583f68657 0x1f3c1fb47b78c8a 0x1edc226856d1002)) (q (w 0x84c0948c210a0a 0xcbc10c47b7866a 0x1d0c39f87b70246 0x16f42e186bf0d6e) (w 0xcac62b88091886 0xcae5e1818b17d6 0x1cfc40f848d0c89 0x43435b8c2b153a))) (q (q (w 0x310c2de85c317d2 0x302c6288c631896 0x14142dd47b79786 0x313c60e87cf97b2) (w 0x311c60787d3104a 0x284a5c1c46b041e 0x2e0c10c8bab065e 0x4b461a8111021a)) (q (w 0x1edc03a84af0256 0x2f0c19587b78b42 0x2fe4068830518b6 0x344182832a9707) (w 0x20242dd432b97f2 0xcac1f083e7088a 0xcae068818b1786 0x2b22404c64f1359))))) (q (q (q (q (w 0x1eda5d5c6ef0722 0xcac5fc80d11786 0x16ec1c88a108657 0xf9c48f88e30f6f) (w 0x155c5c1832b07c2 0x11cc60c432b97f2 0xe9440e8c2e9707 0x1adc31189eb0f5a)) (q (w 0x2f6662b85bd1886 0x187c61287b11031 0x2fa62ac80f89033 0x1f3c605c6b70e7d) (w 0x1f4c5f489eb091a 0x206412387b10f0a 0xd441b483bf074a 0x4ac09680e9019e))) (q (q (w 0x6e40d48215038a 0xa9c1dc820d060a 0x6342d0846b0562 0xe945094c0f97da) (w 0x178a5c1c8191706 0x2e0c2de8c430d6e 0x20642de45e397da 0x1d1439f83a50d6e)) (q (w 0x178e23585e3091a 0x2e0e0d581ad1471 0x3442d08c0f0bc6 0xac4153818d17f2) (w 0x14bc4994c198656 0x30a63868742984b 0x303c2f14c2b874a 0x308c2dd45e38b42)))) (q (q (q (w 0xf841f3844508a2 0xa9c1588c190896 0x309a195c0d10656 0xe3c18e44458a0a) (w 0x114c2af8bd48897 0x1dbc005878517d2 0x4ac096810d0222 0x2b263778ac888a3)) (q (w 0x30e25f4c41b0bd1 0x136c2204c0f8b5a 0x308e31787309833 0x13b462e80d70251) (w 0xd2439085b50d86 0x2fb43d98c1f069e 0x15840c582cb130a 0x97c3828b9b0ab6))) (q (q (w 0x2dc2578c1a81af 0x1dec3dc80890596 0x303c3c087850ff6 0x33c5ea80f9009a) (w 0x71406b812b025a 0x158c2b0825f042a 0x1cfa05bc7051736 0x30b206bc5a1091a)) (q (w 0x984390434f8c3e 0xeb44c2477b8c7a 0x1c145cd818b183e 0x7cc1978c2e8f03) (w 0xb2c03a82190256 0x1ea43d687b3103a 0x2dc1a7878101ae 0x2e6c2ad8563060a)))))) (q (q (q (q (q (w 0x2f523c0c7050ef6 0x4ac09680cf0222 0xefa10ac215038a 0x27ac38e8785874a) (w 0x35c10a834f17b2 0x15841828781031a 0x1dec5cd855b0ac6 0x14bc47d42158e0a)) (q (w 0x13bc08289f68f03 0x6bc44385bf0dea 0x16d436147b98352 0x1c8238cc7190b6b) (w 0x33c5ea47fb957a 0x2f6602083e8957b 0x296631e8a590ef5 0x15843c087b90429))) (q (q (w 0x3445fc85570656 0xcae2978926842b 0x7923dcc2150ac2 0x14043614bf98c9e) (w 0x84c0f9812d0ff2 0xbe41df8331069a 0xac415387af0746 0x14060378ae88427)) (q (w 0x2f04280876d0425 0x1c0c06b42139882 0x84c476874f13f2 0x157c2ac8bbf08a6) (w 0x224c4aa852f124e 0x84e4ae8557120e 0x1d3c39b88091745 0x23b44328843073a)))) (q (q (q (w 0x84c0c3818d0316 0x22542ab87b912ba 0x34410a895912ae 0x1ee60c6859e8427) (w 0x4c00e8019101d 0x2ba610a832a8ff3 0x62c61e8263186d 0x306c3b8895c9837)) (q (w 0x84c3dc8ae90b3e 0x344152821512aa 0x714039821c8427 0x2ba61d583c0842b) (w 0x276a60dc2110669 0x14455e4c2d8426 0x2e9410d812b025a 0xe444558b0c985f))) (q (q (w 0x110423f8408961b 0x17fc20d8161173a 0x24a40cf84db05d6 0x7cc297892f107a) (w 0x3a45ea82fb066a 0xe3c2808305024e 0x204c2448018986f 0x4e4045808f0fc6)) (q (w 0x584496892b107a 0x6541c7852f02b6 0xbac59e4c3d976a 0x24bc41e881309b6) (w 0x2ed461e81050202 0x4346038a9d032a 0x1ac5d28501186e 0x1e046178c1300ea))))) (q (q (q (q (w 0x2cf62ab8305042a 0x30de5da80991025 0x2cf62b1855b1679 0xbac39b89911809) (w 0x20f4499874f09b6 0x301c0ca852f125e 0x1d4609838f041a 0x8541828781185e)) (q (w 0x247c62d87b69323 0x26423dbc3e107ce 0x155c10980d1167a 0x1f3c5c24991985a) (w 0x1ce4246862f0e8a 0x35c38186b70b42 0x1d841ce87e30f92 0x238c47886ef153a))) (q (q (w 0x2e94280855711f2 0x96c04d88208f9f 0x25cc45582fd05fe 0x208404c8870967b) (w 0x23459e832501f6 0x2e745ba80c90196 0x213c0cf84db05d6 0x1d4035838f12ee)) (q (w 0x30160ca8140967b 0x7940af8161001e 0x193c388870f16ae 0x1d3c39b89f91756) (w 0x212c0cf8b92987b 0x2eec3f14b93987a 0xe3c1ec80d70742 0xb54418825a9777)))) (q (q (q (w 0x1c445dd8c3d85d6 0x27e4313864f0e06 0x2d241c7874f0e6e 0x168424687449777) (w 0x2eec4b48b8d170a 0x1d41068b9301d2 0x2f042808a9d167a 0x2cf61c78ba51882)) (q (w 0x3244388bb517b5 0x67c26d82eb173a 0x2cf43778977109e 0x2ada59ec06b00ea) (w 0x16ec35b862306aa 0xcb4099837f0c86 0x86c28281bf03da 0x2e9c095812d043a))) (q (q (w 0x1e2c3e08815167a 0x1f3c3db800b153a 0x14046208bc1174a 0x26442b0855f0ab2) (w 0x84c0688305185a 0x30dc064400b8aae 0x20f426d82eb173a 0x204a099c52f125e)) (q (w 0x2ed441e807b0102 0x4ce60381330a5e 0x13bc196c1050a35 0x1e2e074815a86ff) (w 0x61c06881331829 0xd423e7c00b0316 0x1aa4220481596c2 0xa3c04789fb0812))))))) (q (q (q (q (q (q (w 0x136c4dc80c30192 0x26408e807b083a 0xe7440a81011036 0x20dc47c8bb50dde) (w 0x23d443e88f310b2 0x26460c5818d030e 0x25dc42782eb1805 0xe843a14b3d8316)) (q (w 0x1c4461e838f07b2 0x27e4313864f0e06 0x2d861c7874f0e6e 0xbe417d83af149d) (w 0x85c19a8337037e 0x47404c89b903d6 0x25a4425882710da 0x1ac037812316c2))) (q (q (w 0x4040c38215174a 0x8341c78b9301f6 0x209c5f9886c9373 0x7ac0858b611096) (w 0x3ec4dc821b0252 0x8345c980e90202 0x6340c3838f0f6e 0x26443dbc18b167a)) (q (w 0x2c3e784fd0ac2 0x84c068820d0aae 0x1f3e0d88bd88017 0x2f9a4dcc00b0b3d) (w 0x11b451e4b6191e6 0x4cc6094b8588d2 0x26e40c3818d0316 0x42c5f9413381a2)))) (q (q (q (w 0x3a408081291036 0xd241994b8d976a 0x9ac3df83791727 0x139c38f8723153a) (w 0x48c28486c10d72 0x2e9e182806f024a 0x2eee10a887b11c6 0xda456285b90e4d)) (q (w 0x6e40f58b8d06a2 0x26445dd821d0436 0x20dc42c84fd041a 0x1d0a4c8c18b031a) (w 0x6345d34b8d8692 0x2ec25d3cbad042a 0x1b0408f83330692 0x16e4283850d158a))) (q (q (w 0x2b545d681ed0a06 0x2ec610e81bf0436 0x6341828ba7974e 0x4cc4c88ba50f6e) (w 0x2c10980d11372 0x1ede38687408267 0x96a4c8cbbb1761 0xd445ba826d05ae)) (q (w 0x28cc2658369161e 0x15dc2c288f916c2 0x83437a8587020a 0x26425bac8f310fa) (w 0x96a4c8c87b060a 0xe7417182d7161e 0x264447c86ef0ee2 0x8341a28b7511ce))))) (q (q (q (q (w 0x61c099800b0426 0x23cc43e80d111ea 0x26e40c5818d106e 0xc145d3885e8267) (w 0x1ec0644991831a 0x2e745da8c371026 0xc1417584db174e 0x20f25bac18d030e)) (q (w 0x62c0c68305174e 0xc145d3892e9763 0x26445d88b75031a 0xbac3b8499197d6) (w 0x217c438886d105a 0x1dc457f4b758316 0x26b45be4771841a 0xb54424883104b6))) (q (q (w 0x2e8a418c2e105d6 0x212c5c08b730762 0x1dc4418896b114a 0x26445ba8b3d0dde) (w 0x62c0c3820d0a5e 0x10842544771871e 0x165405084cb0ce6 0x26e43b881329063)) (q (w 0x2e10980d10016 0x23b2099c01d07d5 0x84e0058213152e 0x1dc6234846d1311) (w 0x26463f088170c81 0x28cc38f877104d6 0x1c145d785610b46 0x255438280d70656)))) (q (q (q (w 0x3044432432b920e 0x157c2d184b51716 0x249c5d78bbf08a6 0x35c12d82d50a5e) (w 0x1cd432787030e22 0x25544ab88950e6e 0x25643a789071126 0x9f24dcc6ef0722)) (q (w 0x167a57fc08d0c9e 0x25744dc8b3d8aae 0x1f643f1432b8656 0x2e745f8880e9373) (w 0x210c5da82eb09b6 0xcac0c3818b10ca 0x34400589590426 0xf6440486b48017))) (q (q (w 0xcae1b687848427 0x1e1615382b10f5d 0xf041ba83ab13d5 0x1f8419587850786) (w 0x1c142b1855b01ae 0xac415385e29013 0x2dd60828c5e8bc7 0x222c4ed88090bc5)) (q (w 0x167c474893b11fe 0x178e005893701a2 0x20a2404c5871285 0x24f400e80130032) (w 0xeb438e83549703 0x2dc3bd89eb0b86 0x156c2b187051786 0x20fc17580c8816f)))))) (q (q (q (q (q (w 0x2dc10a8c2f00ea 0x10e44148b81014e 0xfc420183fb0862 0xc9417886e10a36) (w 0x2d5c0978139026a 0x21840ca816102b6 0x248c37a838f020a 0x83418285570ac2)) (q (w 0x24ec47f888b127e 0x24dc38280d70772 0x2c06885e30b3e 0x4b46108450816f) (w 0x28c0cf80c8825f 0x1ac03a883f0986 0x96c06b82d5025e 0x1c0c388870f1702))) (q (q (w 0x1cd4317864d0c9e 0x24f418285570e6e 0x24ec47f888b111a 0x1d3c1c886ef126e) (w 0x178c05b89430b3e 0x28e00580d1127e 0x132c28d84370d5d 0xc9432e8b810dc2)) (q (w 0x2d5c046808f0272 0x1bd4082816102b6 0x158439f89230cbe 0x1c1438b81870aae) (w 0xeb41d78ba8816f 0x28cc38f863d130a 0x8341828705016e 0xe3c430893b1116)))) (q (q (q (w 0x23a40c5883f05d6 0x2de49b893f031a 0x2e043a084cb16a9 0x1ccc2c485790e06) (w 0xe844d6864f0e6e 0x250c377874f1746 0x20fc1c782eb016e 0x6340c588e910c2)) (q (w 0x24f444680a3030e 0x2e068800b127e 0x27aa051c19301a9 0x139428340b79856) (w 0x16242bc890081a3 0x4be388873881ab 0x136134804d0169 0x16fa05aca490665))) (q (q (w 0x6641ec42698b5a 0x84a201c2eb06ab 0x1d3c17584db0332 0x2e8424785e08427) (w 0x312228c1f30b5a 0x25e20b2c0cb02ca 0x133448045e39712 0x22c063477b8986)) (q (w 0x2d5638887329493 0x1cca5c4c6750be1 0xe2612d83890c9e 0x2f325c5c0190f9d) (w 0x16545b04ba389ca 0x59c0614ba78b26 0x2bf414f8abe82cf 0xe360cc8b27071a))))) (q (q (q (q (w 0x157c57ec4b50b45 0xb8416a825a9753 0x6d40d8831e9763 0x217c1c6883c9777) (w 0x2eea5dfc889125a 0x10740994bc1871e 0x644134133882a 0xfaa5e6c96b003a)) (q (w 0x1c1c38f4bd981fe 0x2f9e1ba83c297b7 0x2d25f5c13902ad 0xa6c10340b58752) (w 0xc925f9c5ef0bd2 0x15842cf4c03873a 0x2d665ac8320980f 0x2a608c1f3042d))) (q (q (w 0x83c3464c158a6a 0x582610c5bd1682 0x27c0634c2d811e 0x2640604c2f85ae) (w 0x30f64e988e8986f 0xe22623cc151286 0x15e417e8b810cee 0x24f456483250e56)) (q (w 0x1cae1ce864d111a 0x1cac07d8bf11051 0x136c0c98b9d03ca 0x136c35a8aeb0c9e) (w 0x83415282bd107e 0x311c43087470dd2 0xf0460a88e90016 0x3054474818d0752)))) (q (q (q (w 0x3054474818d145e 0x28be53f89388e57 0x1cac30a8603127e 0x1cae60a89370016) (w 0x62c29d8c071245 0x24f4430838d107e 0x1cac19d8c15111a 0x2c39587530016)) (q (w 0x2d645fc831e95d7 0x2fe636786d50e66 0xe445fc86150e01 0x8343a98aeb1286) (w 0x1cac19d8c150dd2 0x19846104aeb8016 0x15845404bf98b5a 0x2c38286310e3e))) (q (q (w 0x305449b8aeb127e 0x311e24d867c9843 0x2d9c3808603145d 0x30844a1874b0722) (w 0x1cac19d8aeb127e 0x2c3748c15126e 0x28be08283248e57 0x23ea575cc3f0781)) (q (w 0x1542084b67975a 0xfe43e888169843 0x7e419847d18c82 0xcd2627c3a71897) (w 0x1db45888c5183f6 0x177262ec7af156e 0x168462fc48d0916 0x264045881a98c3)))))))) (q (q (q (q (q (q (q (w 0x732631c0c90196 0x16643ad4c6584ce 0xfd4079850c98cf 0x31ae1b9872098d3) (w 0x30a636c6611381 0x18c43464c6f82a2 0x31ce323873098e3 0x1ad259ac05b1669)) (q (w 0x27c0bd4c758c92 0x31e625c869098ef 0x174263dc4b90b45 0x1f241fc4c7d9672) (w 0x195439c4c7f8ec2 0x320e278851a9903 0x321632581df0b99 0x17aa643c6f70e01))) (q (q (w 0x1732110c5e90442 0x18243804c898b62 0x17dc2d88a8c9917 0x2032647c62f191b) (w 0x3fc4064c9181f6 0x1d1c6454c93820e 0xe0c5b98a8e9917 0x17dc2d88220992b)) (q (w 0x4542904c978dee 0x1bdc2fb87009933 0x3276333873e9937 0x322a248c4910929) (w 0x26ae37386471356 0x322e0cf8b7307b9 0xf4a64acc95164d 0x1cda64fc19916e6)))) (q (q (q (w 0x40459f4ca18af6 0x32460808c90967f 0xcc2651c55b0b3d 0x1d8a652c1ab035a) (w 0x142a653c3e507c6 0x32a61f083e501ea 0x18bc32385c1120d 0x1d3c56487370372)) (q (w 0x27722e0c3e707c2 0x14cc48149dd8672 0x170448f85611957 0x142c2ab80e9071e) (w 0x245c65388ff16ce 0x232c1f083e509fa 0xea419945c19952 0x32be09c885a995b))) (q (q (w 0x2eb2658c7050d85 0xbfc3e74cb38ac2 0x49a65ac31d0642 0x32d428d4cb7831a) (w 0xf9c1f28cb0996b 0x32cc47d4cb985e6 0x32e446586f51977 0x32f665388fe9973)) (q (w 0xf8c297876311fd 0xda45144cbf87ca 0x241a661c7391983 0xf8431786470b76) (w 0x330439a4cc587ce 0x1d3426e85a89983 0x331e20b85e889bb 0xf941e4c34d0791))))) (q (q (q (q (w 0x1be45f44cc987ce 0x241a666c5b11997 0x9dc0f14ccf8b7e 0x334e1cb873699a3) (w 0x33561f383e317c5 0x335e0ec83390639 0x242a66cc5c90a35 0x101466a85d10bf2)) (q (w 0x1d8c3954cdb9162 0xf7c50f890319b6 0x1b6c36f82ff1162 0xf8c18e83250672) (w 0x287e1c886ef07ca 0x6e41f383e10b7d 0x17e45f94cdb920e 0x242c2d886f90836))) (q (q (w 0x22c465388ff19aa 0xe4450f8cdb19ae 0x1b8c1b28714943f 0x335448585b10df2) (w 0x38c65e88b1195e 0x7840ec83df01ca 0x6e46678a1f0de6 0x32aa071c3e707c2)) (q (w 0x22c43b188ff0e56 0xf8c1c7831d0672 0x32ec4814cab87ca 0xe3c1924caf8a5e) (w 0xc941788cb09977 0x247c1f383e5071e 0x287c0718cab0de6 0x2f9428588fa81c7)))) (q (q (q (w 0xf841f280e301d2 0x25f6376897c81c7 0x32a450fccbf11f5 0x23fa071c0e31196) (w 0x32ae6538be58a66 0x32be65388ff195e 0x16c45214cb1923e 0x335e20085ce999f)) (q (w 0x336e6648261168d 0x33761e083bf1786 0x21fc66fcca90752 0x238c0c68717121e) (w 0x32c46558903143e 0x1c0c36140e381c6 0xef250fc3e707ca 0x33861528cb18752))) (q (q (w 0xf02671c33b0641 0xbcc3614ce5857a 0x33a61d489fe99cf 0x17a410284a30cf9) (w 0x4742954ceb8bde 0x33be32385cc99db 0x173265ec5351979 0x1ba46714317862e)) (q (w 0x33c620085ca99c7 0x1aca679c55716cd 0x30cc66d4cf585d2 0x243c43f83c1077e) (w 0x23ec6598ca90752 0x63465388ff0a5e 0x33de0c58a9499b7 0xe5c0b0808f1072)))))) (q (q (q (q (q (w 0x2d9c285855701d2 0x165400c852f11f6 0xf94488854f02c6 0x24c00c416387c2) (w 0x60c05280a704b6 0x65409b813902c2 0x142c2ab80e9072e 0x58c65f88fb16ce)) (q (w 0x2444441885b023a 0x1d641d083e107ca 0x1e02053c5990d02 0x29e47180a70b82) (w 0xcda0b1ccb30f01 0x29c5cc454f83d6 0x329c47f80e319b6 0x23c41c40a7997a))) (q (q (w 0x16542d080190972 0x280412d47819222 0x20e64888883135a 0x20e413d82751789) (w 0x4e437781610f02 0x47c1cb8195026e 0x155c48f88cb01d2 0x32cc2e08ca90a16)) (q (w 0xf9429788fb16ce 0x42c471885b07c2 0x21fc6598cde8f03 0x29c3c0818d121e) (w 0x20e60718ca711fe 0x33141798a1f1985 0x2f0c6648261168e 0x243c43f83c1077e)))) (q (q (q (w 0x161c37687170752 0x287e211852a9403 0x16643ad8a010ebd 0x29c3c0818d0772) (w 0x38c65e8ca711fe 0x339a053c83911f6 0x280a3c0c3e707ca 0x329c39548398db2)) (q (w 0x2a8c2f7890a9403 0x171c48c8cd51512 0x9dc500814104b6 0x1b5c38885530372) (w 0x2eac39b88b10d9e 0x155c074833913f2 0x10745d6850b131a 0xe5c2e08ca91196))) (q (q (w 0xf841f289111106 0x23fc659891f002a 0x232a0a0c8fb194e 0x32fc0a0441d9952) (w 0x1bbc20e88fa8283 0x32e448f441d8dda 0x58c47f441d883a 0x27420b1c91f194e)) (q (w 0x50447185538e06 0x232c67989f88b83 0x33022e3c8fb1952 0x6342e085c70b0e) (w 0x38c0a088e3083a 0x31ca053c163014e 0x32ac48140e38dd6 0x21fc66e40a7814e))))) (q (q (q (q (w 0x27320a0c3a9121e 0xe3c0ad41638cc2 0xb9c35a441d8346 0x171e3238b548b83) (w 0x1742485c27b0cb5 0x1d444f8490f8b62 0x27c63758b30931b 0x280637c841b0be1)) (q (w 0x32b2501c375150d 0x2a2608a8a8785e6 0x2fca598c2790cb5 0x15cc2aa4b558836) (w 0x135404780ca9733 0x1ba419d87009757 0x1ad424d86ac975b 0x142c2ab878a978b))) (q (q (w 0xe5c65f88fb16ce 0xf940c3818d11c6 0x32bc48f80a707c2 0x216a3c5ccab1206) (w 0x504471485b832a 0x3a41ce815b10b6 0x32a428585571196 0xf841f288fb16ce)) (q (w 0x1e2c657891f014e 0x19dc35640a7997e 0x1e2e10182328283 0x172a42dc41f0bd1) (w 0x1b2c36e85d119a2 0x1b943a3870096cf 0x1ce2654c5fd18e7 0x9d40f14cab8aae)))) (q (q (q (w 0x32ce09f8366995f 0x266265cc1990195 0x267c19a4cbd81ea 0x4c00e8812933f) (w 0x19f265fc92d0032 0xbf418f4cc1852a 0xb344eb4cc383b2 0xfc28c840893af)) (q (w 0xeb41d789ea807f 0x331602081e28a33 0x1b5c2e68a8d04e6 0x1d1c32389df0e62) (w 0x2d2e2628b4a9993 0xd2412387c106f5 0x1d3c39b4247851a 0x299409747c1872e))) (q (q (w 0x1584562412f84b6 0x37606d80dc99a3 0x2f3266dc1151449 0xc325e6c96b0026) (w 0xe5c39948fd91fa 0xf6459589d699bb 0x337e36f86d7032a 0xddc18582670e4d)) (q (w 0x33ce17f88068e4f 0xcd267cc3a91449 0x31267dc88b022a 0x225a062c0c90292) (w 0x17e44518149962e 0x33f60d781ab0c16 0x4b267fc2c11749 0x62c2d04d0180d6))))))) (q (q (q (q (q (q (w 0x341631785bc9a07 0x1482683c7d9103d 0x67c1e949c7938e 0x342e03a812c9a13) (w 0xcd2191c6e10645 0x1cca686c1ad0356 0x222a687c57f0cb2 0x344668681150a66)) (q (w 0x6b40d5853519f5 0x344e0ef8ac299f7 0x1d41528355105d 0x6a40d58219174a) (w 0x21ec1c8833910e6 0x214465283a10752 0x345e5c1887a9a2b 0xf5468cc3a11949))) (q (q (w 0x22740d38cc313ae 0x346e1c88d150dde 0x18bc1ea89fd0e65 0x224c65285bd0742) (w 0x6a444e81a71a36 0xe4468a86ef035e 0xe8415283d493fb 0x27f44398ca5174a)) (q (w 0x27f668b8d150722 0x60c15084a70cf9 0x2e0c43d874f07a2 0x33f42f742a193fa) (w 0x19f44398c150536 0x2e0c43d874f0672 0x14744fe8d11111e 0x30544394d158df2)))) (q (q (q (w 0x16c45c1887b0672 0x1474688888f1a2a 0xa8615085950836 0xa8260ac1151a19) (w 0xa8660a888b1a32 0x33325f4c5b117d1 0x2144686810b0542 0x223c3958cfd1116)) (q (w 0xce44398c151a22 0x6ac0d68a3910f6 0x21ec3a788a30292 0x6bc0d681ab1472) (w 0x2df44eb414993fa 0x22740d3819507a6 0xa9421742a18722 0x21cc67f8ba5105e))) (q (q (w 0x32941d088510542 0x21ec3a788a30722 0x5264fe81491706 0xa860d781ab162d) (w 0x268a4fec115130d 0x2cb46794b178ac2 0x80c1008abf063e 0x22740d3822f046e)) (q (w 0x2df65c1887b0672 0x21425c4c2011711 0x32941d083d3032a 0x2e2455f8b8310f6) (w 0x1be444e81a705ce 0x2e0c43d83390836 0x18c46004ca58c0e 0x33360a488a91126))))) (q (q (q (q (w 0x2df41fe82d90cb5 0x16c40ec85cd0ba2 0x32944518ccd0de6 0x2e0c43d81490c0e) (w 0x66462380c896fb 0x33fc42882a5105e 0xa6c59a8061174a 0x17e42f785e917e6)) (q (w 0x21ec4518ccd0b62 0x21cc20d86f91706 0x197c4e0406196fa 0x52445485e9105f) (w 0x1842ff841b0df2 0x2c299888e80c3 0x2df443980610b62 0x222a005ccfb0a3a))) (q (q (w 0x330a005c00b182a 0x18619c86f30702 0x223e00582a1112d 0x4b440381871431) (w 0x286603580e90062 0x242459c8035100d 0x8bc11b805b0de6 0x275c44788a30c1a)) (q (w 0xce444e81a700c2 0xd60ec8b8310f6 0x201c06d8a1910a1 0xa5c14c80350062) (w 0x8dc117805b0416 0x275c44788a30c1a 0x69c19c81d900c2 0x2c5c1887b113a)))) (q (q (q (w 0x1eec15082ca806b 0x1d424784110fba 0x2e9461a85df0bc2 0x8ec0d780090356) (w 0x21cc5c18c150482 0xd60058897006a 0x1f2c3d684e507ed 0x18ec24784110fae)) (q (w 0x30042df85df0bc2 0x6b40d587050d86 0x6bc0d48009000a 0x524454889b10fe) (w 0x225c01a8893182a 0x62c2cf40058016 0x2e08f85248013 0xd637884010a35))) (q (q (w 0x526101841f0bdd 0x19620d3c3691421 0x2d920d4c48504f6 0x161c39a41ab8abe) (w 0x6be36c851a835b 0x2c0211dc3690bc9 0x11ac2b64241859e 0x122c35c851e8533)) (q (w 0x9c432c42a181ae 0x17962b08ab48597 0x1ab435a849b0cfd 0x193426886b48f97) (w 0x201e1cb8a0689a3 0xc0c09c87150dc5 0x2b7c443430386ca 0x21dc60a888b0a5e)))))) (q (q (q (q (w 0x1f543e44005800a 0x1fd61f387f48e2b 0x16ba3fbc3e70fed 0x121448543e787ce) (w 0xfe23d803e8b5f 0xdfa403c74f100d 0x1bdc110437f8dea 0x171e37585c68443)) (q (w 0x2632428c7471355 0x1bcc66148738dde 0x21ee3008b8890ef 0xa4a43fc5651875) (w 0x187c250429388ba 0x221e3778b6e8943 0x3322445c6f51969 0x624672488f8dce))) (q (q (w 0x225e3678b249127 0x29621c4c6ef0711 0x64c631489b84be 0x228e0db8cde913b) (w 0x17b62f686d10be1 0x223a2f8c46b1709 0x11ac585488f8c12 0x1dc62b287709153)) (q (w 0x2132451c62b1145 0x2472484c8c5010a 0x2762485c8c500fa 0x157c229498d8386) (w 0x16b453349ab8ab2 0x2b2436c8cd89423 0xe742c387350e6e 0x745c54a19820a)))) (q (w 0x10c4359867714b3 0x79432c8229044a 0xc8412d804108fa 0x1c3c0d882770a36) (w 0x18b436c86db0e22 0xe744fc8ac90e6e 0x1063768587020a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,35),(4,6510313489),(5,47833453699093),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(26,1031445275242807444),(31,125359158239381),(32,1153060608130326709),(38,151043193563002863555249766407),(48,1031430430090764457),(81,74961075454362627395952760),(83,67),(85,4219251282054889207936191764168838),(90,532502),(91,2150158270771006118245675859017762),(98,7674638250120938897544),(104,50583642480708),(106,1139547059999326328),(107,67076719501344),(108,85233771702766541149454394),(110,8191075032088595030158),(113,9445872513900143747292),(151,626471413061316077540284399778),(153,70730204196258027511496836),(158,1126021967399051411),(160,77380144848956864486310063),(164,9076843046387410346119),(177,68727060881470),(178,62870636590030026458628232),(179,515031419242265535929763594376),(211,1153060607592603709),(212,131957302001805),(213,508960089911697440),(214,9445872513900344942780),(215,9261364524271848161428),(230,10773132750418941878276),(231,10773348923201055662084),(232,10773348927599370608644),(241,810742502202318980),(242,1026915284316102788),(243,1026919682362613892),(244,1026919682631049348),(254,10847144907794660253702),(259,95668787273862),(260,126455515512999),(261,126455515504774),(265,5132046387553528776555256953954449),(266,55528558764037),(272,9187550532977523703905),(285,1153060608667197501),(288,62870599741582824055120008),(291,307042681345266622775867834402),(308,56631627382820),(329,557135889458790364289495687303),(332,12839492372788973043793),(334,136353871233108),(336,436896998047211552),(357,1080994217999302833),(385,623996137740766995190251774107),(395,604186074354943536045479108789),(398,846777897163456660),(401,9002961468658854166676),(403,60480052543529),(405,68723839295520),(406,9003002017000365523125),(423,7181475876),(424,74960485212607560323203220),(426,77378373754336014173986961),(431,67102467322050530428240014),(433,131957435981998),(434,9076897086833086128283),(447,990910129817288885),(452,5192923331761462141452026243301538),(454,633896029395834130855070261393),(484,53881573187643),(495,80273342496835),(499,213861857525859),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(507,1459212463857246212),(508,1459221259950268420),(513,77380144655278989489987729),(515,8560320698775009263749),(516,1026937276964839556),(520,1468220762757849094),(521,1468229558850871302),(526,8302025731202339782804),(535,58337681405931764137058449),(546,28110329521906399559434246),(549,869295895300309140),(552,56631627472937),(553,15053020595190753755202),(555,923326993851793540),(557,932334193106534532),(560,986377388634980484),(562,119860593524899),(584,495443793135919174),(585,968383332164452484),(592,307042076661112988414421516332),(616,77380587593332632860598448),(622,76473450434700800018350225),(630,14351972260597132320786),(637,981902380739747986),(639,4501446957881608413234),(640,2751725575),(641,309517654212963832241597022242),(652,262470492037476332793527369762),(675,901211),(679,11207688214),(681,2056257),(727,138554573168781),(730,4501496501875354517541),(736,77380144848956864553558185),(739,9445872508951535780027),(743,1062977070777794724),(746,17614299348536116937945032780293390340),(753,9298276024062755741789),(754,4612122914324513988628),(755,62128917061673),(758,1071984270166769830),(760,55531042119757),(799,13429788193594314358828),(800,13429734148748914294828),(801,13429788193594314162220),(802,13503521126143398363182),(812,1080994217999302828),(813,1135039063399170220),(814,1135037413527748780),(824,1040432680804884615),(829,131957436235982),(830,131957436039342),(831,131407076245678),(849,5213203265182545509298726564601992),(906,2679109),(908,37782953708079925550268453),(914,68726725247036),(915,563000534513369133),(917,1026920227353051177),(923,1153060608667254972),(925,46733271146546),(944,14351864145614343290884),(945,5839142982),(946,14499438098204019703812),(947,1368129),(948,101716705206406),(949,14352044302795457003554),(950,14942159955973048942596),(951,15089733908562725355524),(952,68725181653069),(954,3252489),(955,3318025),(956,3350793),(957,1117025213370474616),(958,3318029),(959,3318031),(960,8187830325),(961,563012082607071317),(962,122105418783587037975224354),(963,3350805),(964,563003285440167968),(965,70126220762165797121491079),(966,3318043),(970,3318049),(971,3350817),(973,3252517),(975,3186983),(977,3252519),(979,14499618255385133416482),(980,14352044320389790793794),(981,3557081110),(982,14499618272979467206722),(983,14905446625006743552034),(984,15089914065743839068194),(987,7382483003),(988,6510313537),(989,3350833),(992,1139543212715376833),(994,3350845),(995,129202415255684),(997,77380144848956866029813934),(998,3252549),(999,108312969494662),(1000,33853944789819434383802372),(1002,3187015),(1004,3252551),(1005,3318087),(1007,14794766178158820032578),(1008,14942340130748496445506),(1009,14610298737421724516418),(1010,14942268070955837972498),(1011,14647120165776485146642),(1012,15052948535398095282194),(1013,12433582936723997425730),(1016,3318097),(1018,218259904036963),(1019,224307217989731),(1020,8634103167071704154212),(1021,563009333827764284),(1025,3318109),(1027,139104395829441),(1028,995413179688255574),(1029,80273342496875),(1030,756685010740740136),(1031,1026900988382969956),(1033,954843394345042004),(1034,5030602148861532873849428419805332),(1036,2515296122367639808584604935618594),(1037,864771401797632064),(1040,1134987379439861884),(1043,1080944183911415920),(1044,963850593599782998),(1045,1035908187637710950),(1047,1958013),(1048,8892371093253319286929),(1052,1153060607593439420),(1053,1008886589873487968),(1064,9335174030110769250488),(1069,9076870068535266394247),(1070,86871217586308),(1081,9335178524913699397813),(1083,8449455565305607004329),(1085,9076883578782177681577),(1087,68726255427661),(1088,810728206269186100),(1090,9445872477612233072813),(1091,633901773084911518939671339176),(1093,544758000333941088814342766726),(1095,76473745654667421699965096),(1097,35738288988177),(1099,1130530513351917630),(1101,68726255132717),(1102,515041091276029763119016378432),(1104,486444288650321940),(1105,77379628146444925622624415),(1108,68726255394893),(1113,9003042556542897651821),(1126,604183958513249628683049336892),(1138,454900949786730537),(1150,17613609731752801004877582749682155524),(1152,1117012568181407864),(1154,486444289120182308),(1156,1116968032187777040),(1157,9150242661430939549736),(1158,1080990366486618164),(1159,9003056070092773687460),(1161,508942496181780497),(1162,26391030824977),(1164,62125158727697),(1166,1116972980930379896),(1168,454896551270432809),(1207,9150454357554480742416),(1213,56630687973455),(1214,1139548160517644476),(1215,46732801212438),(1216,101167217877125),(1217,846777897163497605),(1218,1024062),(1219,5839167510),(1220,563009333223923780),(1221,679998),(1222,55528894308372),(1223,8523332619641111781512),(1224,2271899778577775274351287710793772),(1225,1103494072113733764),(1226,5704745013),(1227,508967787298168864),(1228,5838733332),(1229,67077793439806),(1230,8254898198),(1231,5838782486),(1232,4161183766),(1233,50583374045204),(1234,6936791011218947203212),(1235,8744567407048492089396),(1236,8744711522236567945300),(1237,123314344747336099095494722),(1238,8633945526239057166495),(1239,60480052568134),(1240,98964100251700),(1241,105561170018368),(1242,1116981226327769152),(1243,2271904730338006202848682145497134),(1244,12064648055249806393410),(1245,76473561187228334476247236),(1246,9003074083391570215081),(1247,9076843046387410722982),(1248,1024110),(1249,8389255183),(1250,238718270457323525),(1251,7382687766),(1252,6936804533563641110676),(1253,47834460618772),(1254,8389509182),(1255,6863004042621361627236),(1256,999489),(1257,1024065),(1258,9113790554088039424148),(1259,8633945523490613698722),(1260,3557064724),(1261,4362469408),(1262,77380144655277889508679840),(1263,9445872508951536042172),(1264,1153060608666992819),(1265,11207688242),(1266,139104663568468),(1267,139104663273524),(1268,62129319837744),(1269,2150158270771006118241827568320546),(1270,1098981675520925843),(1271,9002970478057333629075),(1272,9445872513900143747260),(1273,9445872513898734166197),(1274,5839044670),(1275,9003002017000365129797),(1276,1153060609606779061),(1277,5192923329947815094563755007525026),(1278,712789),(1279,7584145470),(1280,1071984270166909094),(1281,563017031214440493),(1282,9445872508950931939516),(1283,1153060609002676412),(1284,69219120699700039325655188),(1285,9445854497302006636713),(1286,72846340790327503502999688),(1287,1044936279962443912),(1288,463926291520200745),(1289,745534),(1290,507955),(1291,9335052421375286984858),(1292,9445872510600803426485),(1293,46733808001044),(1294,8560158544446727987336),(1295,74357129229057803783684231),(1296,1957950),(1297,864795044452089920),(1298,5838979094),(1299,8892199939422498898056),(1300,4362567712),(1301,4026966036),(1302,62126769381408),(1303,9002970478057132277924),(1304,68723839246368),(1305,8389361724),(1306,8389492796),(1307,15905824828),(1308,4362485798),(1309,108308070047826),(1310,486444291267928132),(1311,1008928926440472731),(1312,554661822473859659052858130574),(1313,1044961022799683748),(1314,74357940935341591244529842),(1315,45633759518740),(1316,7674638256168252850309),(1317,532518),(1318,9445872510600199241915),(1319,2150098843603384418178676142686212),(1320,5111771407403575510474127448834244),(1321,623994324093810174514053849224),(1322,4026966052),(1323,262473514794756239832709087236),(1324,8634058124478226407589),(1325,139102919516319),(1326,9224371956933029675167),(1327,76473561146694288360972484),(1328,6644285478),(1329,4161183782),(1330,1139539361270186146),(1332,47833453740054),(1333,2056254),(1334,454892702644117542),(1335,155035032051733),(1336,508963389318750249),(1337,8389492828),(1338,4362510374),(1339,13355376722),(1340,5839044646),(1341,486444289657053225),(1342,9002880403865561612436),(1343,62129320009769),(1344,136903559659604),(1345,712774),(1346,29139205685253),(1347,4362510358),(1348,5839003701),(1349,22542136033297),(1350,9187541525778134745284),(1351,77379886400858658216099999),(1352,116561185874004),(1353,97318054715526),(1354,62128916791313),(1355,6510092336),(1356,130300517498972),(1357,604184865318429912086009036892),(1358,14647012050793696116740),(1359,35736879628305),(1360,414377898519330836),(1361,9445602263833211363488),(1362,563000536660975669),(1363,7121298999747529801887),(1364,563017029805252677),(1365,81919790981188),(1366,53330676359185),(1367,70730683680981960566825122),(1368,8117414171977224282252),(1369,5704687652),(1370,563000534983155732),(1371,14610298719827390726178),(1372,563009333223923732),(1373,68726725247027),(1374,207993875794582046263352541188),(1375,8633945525140149616802),(1376,1053946228801650850),(1377,9335097462319832473764),(1378,563000536661000252),(1379,9261364506677514371220),(1380,77380587498732848476881044),(1381,7674638255618497020040),(1382,123314603060307073815945282),(1383,46732801359908),(1384,8117414157133750108307),(1385,8707709976289488437393),(1386,8389484636),(1387,77380587570812985120686244),(1388,50583374045237),(1389,563017031214735452),(1390,68727060865116),(1392,7674638263316085088398),(1393,963849490866184201),(1394,117660697501782),(1395,6510092348),(1396,35737349513248),(1397,3800484178484821090336),(1398,8117553784115428581524),(1399,563017031214342189),(1400,292766963879641105),(1401,1053948428361777314),(1402,8188207151),(1403,59380406312996),(1404,4612194980714644938793),(1405,9445818464106941358256),(1406,436899746557460497),(1407,76473450268042321884119185),(1408,62870636662092569238446216),(1409,8188207207),(1410,1121523316177813670),(1411,8117414164280642797713),(1412,563009333827960868),(1414,869298644079460476),(1415,73752887558569537844977832),(1416,1787965338231693316),(1417,274853821881965740856030101538),(1418,463918595072901142),(1419,563003285574426644),(1420,62129320009798),(1421,62129655570480),(1422,67627347927110),(1423,136904970150000),(1424,5192893616363044919269152202686623),(1425,563017031214735420),(1427,633896029395852146902847185041),(1428,9445872513900345041084),(1429,9224227824150620029087),(1430,846777897163235461),(1431,8117414171977224282260),(1432,1135039063399170237),(1433,1080990368634101844),(1434,9076843046387410083975),(1435,1022420481855627428),(1436,1022418282630906004),(1437,1085494518957662374),(1438,14831853600),(1439,1031425481885761669),(1440,60480052568102),(1441,8117414159882596286597),(1442,56631627399206),(1443,307041168527758110209454997538),(1444,12953329680),(1445,8781650092015765151889),(1446,7584178224),(1447,6494006103054195196039),(1448,9335106449725394895010),(1449,9076870068535266418886),(1450,74357498236005668642685062),(1451,125355601207437),(1452,9002857885867424759941),(1453,1747442840008957956),(1454,9150553421901131186296),(1455,508942496047636512),(1456,981897982156210240),(1457,2150145892881844370974053398265860),(1459,70126147096801536703266948),(1460,382843355748802580),(1461,17614360195764927671581866039235985412),(1462,9224227824150620053663),(1464,68727060865084),(1465,8633945523490613641361),(1466,76473708635058141132030116),(1467,563012082607079492),(1468,9334975842585475760268),(1469,14026547232),(1471,9298185950420471021628),(1472,981902380337037398),(1475,123314603042287727034376258),(1478,8187781179),(1479,7822234720708013883476),(1480,344406301646204036991230573809203959464081),(1481,33539064479766),(1482,508967237811044429),(1483,18777495616065984028638120792371331106),(1484,9224385468831423414426),(1485,8187682863),(1486,936845490254913669),(1487,14314961665113761153068),(1488,60480052568105),(1489,53332421550148),(1491,8228216242957416915008),(1492,436895898266763281),(1493,8892253978219376681096),(1494,9445854497302006735029),(1495,53332421550112),(1496,8892384591956164354210),(1497,7932901679850289528979),(1498,118209647992979),(1499,53198897996225465208152199),(1500,62871780364728738858016908),(1501,1098981675520925859),(1502,490942942623146004),(1503,77379074744119415330734096),(1504,1098984424299995299),(1505,401455),(1506,9445818463007429746864),(1507,81919321194564),(1508,4160929811),(1509,507923),(1510,1080983771162443888),(1511,1080994217999442092),(1512,5570543638),(1513,9150589481488032718968),(1514,207993875794582045163639586820),(1515,4612194980717128228900),(1516,64382642513860942950875268),(1517,68726725247067),(1518,307041169708493863709275947074),(1519,136353737015382),(1520,864779649812004880),(1521,56631426072617),(1522,15100198979),(1523,562985690770808864),(1524,9076870068535266418903),(1525,8080520668986331005068),(1526,107),(1527,27490542338055),(1528,7674638256169192398983),(1529,74357498236005667501834374),(1530,7637744768020833730696),(1531,70730204146703035830247557),(1532,508966138433806377),(1533,6494033124651959435400),(1534,53199119357156548477517959),(1535,7584178256),(1537,9335151479123860553876),(1538,8043649713130834190482),(1539,68725986992160),(1540,1153054011731837104),(1541,901219),(1542,307042983687519092713074475052),(1543,56631627014151),(1544,56628070391844),(1545,118210385576000),(1547,277330608654923736974124138512),(1548,8892375587506359509128),(1549,225202523840102409),(1550,13503521120645638897710),(1551,2271892338242268744948661323317264),(1552,1468220762757849127),(1553,9445872513900345000045),(1554,138552894521428),(1555,25390246427773483916345350),(1556,507963),(1557,532539),(1558,8117490733720645304465),(1559,72845455265533977341075596),(1560,56629546868774),(1561,3288719382),(1563,53198639737299335484866695),(1564,56631425687559),(1566,117660630098006),(1567,56631627227183),(1568,46731995906053),(1569,59380540940324),(1570,2150185509683442860682403876225028),(1571,131957436063918),(1572,454917441185816581),(1573,56629009989679),(1574,1459212464192790532),(1575,56629211316271),(1576,56628204453895),(1577,59380540940356),(1578,1513271053555212304),(1579,55531578957860),(1580,168797668150216573936684183447023231483908),(1581,1157493281471881280),(1582,17614360195764927892965315670666526724),(1583,56631426162767),(1584,463924644199129120),(1586,10773389459995748507652),(1587,1157563659343888481),(1588,55531511914501),(1589,563017030878896181),(1590,8389533799),(1591,66800826099900788803485832),(1592,563012083211083824),(1593,9335174032860353724600),(1594,77380144830940816776732848),(1595,57430433512784046031290513),(1596,508966138030718993),(1597,508960090381090833),(1598,604184865318294815096062640276),(1599,247610979993596671374374518788),(1600,76473782561666368001245357),(1601,9003002020299101733012),(1602,73753367372096930460377261),(1603,9445854496202495418552),(1604,9003074085041173471396),(1605,633896029395852148003835232401),(1606,1121526065091354820),(1607,1121523316177797229),(1608,815243901531111464),(1609,7859128219301800099880),(1610,77379886400858657276551313),(1611,1121527164602982497),(1612,712786),(1613,9445854496202428293304),(1614,8188207183),(1615,4746561749540568281227065086435473),(1616,9445872506202488479932),(1617,68725987041312),(1619,712771),(1620,9335174032860353716408),(1621,9335178535360133562461),(1622,4362485782),(1623,810740302977540228),(1624,4362567728),(1625,75564874335441879278280851),(1627,53330676203540),(1628,62871263855894124295192712),(1629,9002880402216092729492),(1630,47834460495904),(1631,981901280825409620),(1632,131957436039345),(1634,887308094182588581),(1635,9076870068535266394319),(1637,1071984270166999255),(1639,1044962122512638116),(1640,563003285440069692),(1641,1153060608667254977),(1642,6912761897),(1643,1062977070777933988),(1645,712766),(1646,9445872513900345131201),(1648,11878801468),(1649,9187347846801680384148),(1651,67076786634805),(1652,7584145473),(1653,609139043437913678975786860679),(1654,74357129229057803179778183),(1655,76473561187228334476247204),(1656,9003074085041039229141),(1658,77380144857964063808102545),(1659,7584096273),(1660,5839003670),(1664,9194176532),(1665,6510215185),(1666,130298906689572),(1667,3006791),(1668,7121298999747529801873),(1669,22542136016913),(1671,42540427933790804778689814218281549996),(1673,9335097462319832539309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692073,get4 s2692073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293a114c1a902c1 0xa0c1a480cf1872 0xcd410b830f0616 0x140f982f314c6) (w 0x85c130830a949f 0x293e0f982f3149e 0x86405382f3138a 0x27160e185ad03e6)) (q (w 0xc3a533cba10c42 0x1bc10c4adf8396 0x1463f41f583ea 0x193c17186b49617) (w 0x2d964fe88e8964b 0x1bec4d98b6f8a6a 0x1c3c2bc89f896fb 0x2e1630b8c729707))) (q (q (w 0x1aaa5c4c53511d1 0x43c2914b8b8862 0xd2c1984ba589d6 0x29842ef4c018692) (w 0x3056142828314c3 0x1fe261ac1150251 0xe6c39b47f992ae 0x33c613439b8c9e)) (q (w 0x30ee002812d0256 0x2f62631c10f0a41 0x97c0e84bd9820e 0x31ce08a899e83a3) (w 0x7a63fc65f0545 0x212400c8013003a 0x32d62c18738994b 0x1a3a661c5430b39)))) (q (q (q (w 0x3272664c2810512 0x3d44504ccd8d72 0x1a3c13184a099b3 0x18d44f544a18d16) (w 0x142df85bd08e2 0x33964ce874099bf 0x1cea679c7dd0825 0x1b7428d4cfb85ea)) (q (w 0x11ac2cf4cfd8d92 0x145894cff8b42 0x2e5e0028b969627 0x1d825b5c00516d5) (w 0x143b24761800a 0x2d8e0028b628ecb 0x2a723b7c0050edd 0x143b64a9d800a))) (q (q (w 0x1ebe00287ae8edb 0x2ada3d8c0050f61 0x143b54ab7800a 0x1e9e00287a68ed7) (w 0x140a622c0051889 0x1405b4503800a 0x27ae00289ea816f 0x307a3c2c0050f09)) (q (w 0x145a34c1f800a 0x11160028444968f 0x2f5262cc00518b1 0x1455e4bd5800a) (w 0x309e0028c26957b 0x2c4240cc0051031 0x1462e4b11800a 0x91e002824698bb))))) (q (q (q (q (w 0x23f228cc0050a31 0x19ac4b14005800a 0x1e940fe48fd8cce 0x1f7c4004d0d8eda) (w 0x333c49c42998532 0x17e45f44ccf926e 0x34463b687ae97d3 0xade60b82b713d5)) (q (w 0x345649b81c3116d 0x1aba33fc67f0d5d 0x1dca68bc27704da 0x20ea68cc0770ec2) (w 0x252c00e80130032 0x34763b784529a37 0xefc1e183a30f09 0x34860cf83d89a3f))) (q (q (w 0x348e19a86bf0bbd 0x7e4692c3af14c5 0x34a60e1830e9a4f 0x159a557c1b3155d) (w 0xf62695c7a90ffa 0x298a696c27904e2 0x14644f589cd0512 0xddc1b785650aba)) (q (w 0x34c614286449a5f 0xd9e36b86df06cd 0xbcc699c1150665 0x34de29e894a9a6b) (w 0x1aaa69cc1c31541 0x34ee313862909ae 0x189c31686eb0e65 0x158439b89729a7b)))) (q (q (q (w 0x33c269fc6270aae 0x18ac31386f10bf2 0x35061d0898499e3 0x17ca6a1c0e913b1) (w 0x104a6a2c5eb085a 0x1cca6a3c7e30fb2 0x3526313862d0dde 0x298a6a5c6e50e65)) (q (w 0x62c63d4d4d83e6 0x155c69c87f898f7 0x117c22c87371a7a 0x352a69ec62708c6) (w 0x86a6a5c6270c5a 0x62c2d14d4f83e6 0x18a45c585ca9aa3 0x2e2e305862b0c4e))) (q (q (w 0x1aa42e681b91821 0x18ac31382a51716 0x182c2e54b8b9182 0x355607a81289aa7) (w 0x12ac68d85611aa1 0x18a430586ab1a76 0x189c231845f08b2 0x173c1f8850c9a77)) (q (w 0x7cc10b81b90612 0x1aa468d85611466 0x24b44b98d3b0eae 0x1bcc37886eb11b6) (w 0xa941758ca51716 0x189c231845f08b2 0x31b44b546a99182 0x1aa437589731717)))))) (q (q (q (q (q (w 0x10dc2e946a992ae 0x189c10b81b90b9a 0x230269dc8c10c56 0x1fac25d4d5783e6) (w 0x1aa46ab8d3a8fd7 0x25ca354c957054a 0x14cc5c04d3b98da 0x189c20085d29aaf)) (q (w 0x27aa6acc6f10c56 0x7cc6394d5b8c72 0x70c10a8a4e9abb 0x1874152872b11b6) (w 0x23042d685b31222 0x14cc4a546a98d52 0x117c2318b810d52 0x3d469e46a988b2))) (q (q (w 0x32846a4892d11b6 0x70c6084a4f8c4e 0x34f603a821a9943 0x1aa63548d5d1181) (w 0x25cc313862d19b9 0x18d425889ea99bb 0x1c3438582870c66 0x1cfc3a28b1b0d1e)) (q (w 0x116437587f91682 0x244430e846308be 0x155c63d4d5f8cc2 0xf343a887391a36) (w 0x18b41528d5f19ba 0x117c1728ca50c4e 0x25ac4b9845908c6 0x2e2a1e6c6a905ce)))) (q (q (q (w 0xf361e686a905ce 0x24f2354c40b0bd9 0x17a40f586f918e6 0x2a0c49e4cdd8bda) (w 0x18a4315840b1996 0x18ac66e83cd12c2 0x337631483cd12c2 0x357e08a81eb133d)) (q (w 0x261c6b0c5371259 0x17fc1774d63822a 0x358c6ab42ef8c0e 0x355e22c845f08c6) (w 0x29b4639872b11b5 0x88c46085f90ff2 0x117c22c82a503d6 0x88e1e6896108c6))) (q (q (w 0x854536c76f19e5 0x25ac3fc84eb199a 0x267c29080551182 0x2a0c30385ff0bf2) (w 0x17cc37c893d022a 0xa946ab8d1b0446 0xf344b089110c56 0x117c2318cdd0c52)) (q (w 0x88e66e842d08b2 0x18742ae85610fd5 0x268c39543cd9222 0x1d4439c8d1b0aae) (w 0x118c22f84590c5a 0x102c53c442d8c4e 0x24f42f585e903d6 0x1166314862b1996))))) (q (q (q (q (w 0x352222fccf11259 0x118e4b98255161a 0x1fae2e68cc50b95 0x268e3158627049e) (w 0x1b0a586c4eb0d85 0x181c1764cdd8fea 0x88c12a824f0bfe 0x18b4376873099e7)) (q (w 0x273c2e64d498c4e 0x189c12c825512ae 0x6341e042558c56 0x273e50a833084b3) (w 0x2f443b14d5783d6 0x24f41d489f497a3 0x18a467985ec9ac7 0x1d9e11188f30ece))) (q (q (w 0x1d9c205841b1ac5 0x27aa3b3c22311e6 0x11b41358c5f189e 0x1edc35d86b70e16) (w 0x19844cd8b1b0d1e 0x258415289110c3a 0x88c47983a90ece 0xba40c4884899e7)) (q (w 0x32c41e08cf312d6 0x88c47982a50752 0x2da607a8b6899e7 0x14326b1c3f1125a) (w 0x1bcc12a4d6581ea 0xac0e6425592ae 0x99413585bc9acf 0xdac1b887b09ad3)))) (q (q (q (w 0x2a962b08aa49ad7 0x28e2355c4db0d55 0x2c52618c1f31862 0x2ada58ac40f0232) (w 0x157438f4d6d8f36 0x7cc4e74d6f8e0e 0x258467988c11ae3 0x88c47983a90ece)) (q (w 0x23040f98a4a8447 0x292e3d888248ecf 0x352a679c66513d5 0x310a6a5c973072e) (w 0x31b44b04d738386 0x1ab44b5862b0442 0x352c31386290446 0x2cf43984d4b9a6e))) (q (q (w 0x634313862d0dca 0x258469d8d4b11e6 0x1ab44b5862b0442 0x34dc31386290446) (w 0x1d2c4e089729a77 0x252c11089610cc2 0x25ac31586290eaa 0x1d123aacd3b0ea6)) (q (w 0x33a44b04d4b8752 0x25ac31586290442 0x252c3aa88f30e8e 0x29d2110cd3b0e92) (w 0x12ac2d1474983e6 0x15843ae86af1aeb 0x189c3148599031a 0x1d544798d3b0446))))))) (q (q (q (q (q (q (w 0x14ec496822112e6 0x156c58942219a6e 0x34de0dc83108eab 0x230258fcb1f0441) (w 0xd244f5461b8c36 0x29fc30d82209a77 0x255c3018961163e 0x27aa110c2210c1e)) (q (w 0x317230dc6350c66 0x302258fc0f101d6 0x302611186270c52 0x2c4455b4d7792d6) (w 0x35ee01e81e29af3 0x12ac26d8d031091 0x1f8c2ad859c9afb 0x1aba6bfc9110c3a))) (q (q (w 0x189c31482231afa 0x360608681269afb 0x23cc3ab8d7d1295 0x1dbc3f44d7d92d6) (w 0x16fc63285ba8fd3 0x33404c87c698cb 0x360e17a830a8f8f 0x1cfa6c2c2f90661)) (q (w 0x3c41fb4d878cd6 0x307a6c4cacf061e 0x2a1410a818b1736 0xbd417b8a9d00e6) (w 0x244430e87cd1b12 0x156c00447cd8386 0x1fbc6bf87e3097a 0x7d431d863d0f9a)))) (q (q (q (w 0x18740e18a111886 0x1f363828d871222 0x1f3446d8d5d0e55 0x17fc4ab88c112c2) (w 0x25cc6be860b0c32 0x35dc3ab874f1296 0x319a3e6c96b11e6 0x7323f7c7170772)) (q (w 0x1dac4084c678f3a 0x6fc158821c9aef 0x1abc26b875a9afb 0x88c31386290c32) (w 0x35fe11087170772 0x1bc06487c70edd 0x88c488806b00e6 0x1fbe11087ee8f8f))) (q (q (w 0x1db45b587850435 0x33c62489110c3a 0x4ac0968d7d181e 0x3b409440cf8b5a) (w 0x7141fa85be96d7 0x17fc3b389609893 0x1fbc4a584d70d5e 0x88c31386291afe)) (q (w 0x25ac60487cd12d6 0x64c5ce87c68ecf 0x1d442484bd0fe6 0x168467f886b019e) (w 0x255c2d68c611856 0x1abc2ff89610c16 0x25ac31386290446 0x252c3e688c1031a))))) (q (q (q (q (w 0x25ac3b389730e9a 0x252c3e6818d16f6 0x25ac3b389730e9a 0x2a72067c96b1812) (w 0x1aba25ecc591b02 0x189c314861916f6 0xe744be47ef8446 0x2c440934c0991b6)) (q (w 0x252c0c687ee9aff 0x1fbe4b589730e9a 0x33c3f786190d59 0x18a44b587cd0ece) (w 0x358a067c2230c4e 0x236c0f185d31ab2 0x1bac65a8369073a 0x18ac313862d049e))) (q (q (w 0x1e9c1d287b6849f 0x122c0f784bb0fda 0x255c58c8b410c6a 0x2c6c347846d049e) (w 0x230415f861d0cc2 0x61c1118b9d019e 0x624424894b09b2 0x1d9e38589d0849f)) (q (w 0x18cc334866713d6 0x1874348868f0c6a 0x33c61582bf1222 0x1cfc14487b08f9b) (w 0x1f1c3858d7d0436 0x12ec3f687f30f5a 0x2e7443589110c3a 0x252c26c81870446)))) (q (q (q (w 0x1fbe61581891092 0x1fce2458ccd0a3d 0x11a44968a7b1811 0x1fcc3f786330be2) (w 0x17e44ab84698f9a 0x33c15f86270c5a 0x252c299893d12c2 0x189c31684688f9b)) (q (w 0x14cc49e80cf057e 0xe7465a44699296 0x18b437589a30fdf 0x11a44ab47f38c4e) (w 0x230412787cd0fe6 0x1bbc3f7424f9296 0x276a234c6270c5a 0x33c46082bf049e))) (q (q (w 0x2c8c1dd8984849f 0x157422f47cd8e0a 0x1c8c390847308a6 0xeac1dd86670f62) (w 0x187461589850e7e 0x255c3828a031222 0x2fa21ddc0cf0f9a 0x2e2c4b0445f8df2)) (q (w 0x276c06786810776 0x230415f824f12e6 0xe5c527424f819e 0x7c43b743bb8ea2) (w 0x18742ae85188f9b 0x199c38287231222 0x139406c47ef819e 0x1c743d789eb0f1a)))))) (q (q (q (q (q (w 0x1d41e640d98692 0x15744f58265043a 0xf3623589110c3a 0x272c235c1250439) (w 0x173449e83f10372 0x18a42fc8ccb0b96 0x34ea3f9c62b0c4e 0x1c7c390855d0aca)) (q (w 0x261439f86670d0a 0x25cc38289110c3a 0xaac4a588f30776 0x26124b5c0cf056a) (w 0x25cc382873f0fde 0x187431c80d90776 0x199c33489851222 0xeec4b987050e7e))) (q (q (w 0xd241e640d9819e 0x33c38f87210d22 0xf3431b80d8879b 0x261439f86690cce) (w 0x33c1dd89730e0a 0x255a06cc94b11e6 0x2584067863119e2 0x93c06c8d608777)) (q (w 0x358206cc8c11296 0x230412780d912d6 0x11a446d40d99296 0x168c3d88b86849f) (w 0x9ac69f83a50756 0x1d7c1e08baf06d2 0x18741dc818d0786 0x33c2cc86811222)))) (q (q (q (w 0x33ec46d43cd8442 0x156439c89eb0dde 0x19a4341859d0aae 0x2444313861d0c5a) (w 0x1fbe06786330c6a 0x141c28485b908d5 0x1a3c39f859b0d72 0x11ac33387ee88d7)) (q (w 0xf344798397019e 0x14240798a568fdf 0x1cfc35c870b0a0e 0x167425984ad0d06) (w 0x25ae06789110c3a 0x255c37587390aae 0x18b41cb87ef1347 0x1fbe1e688f30c4e))) (q (q (w 0x27ac3e382870435 0x67c3868b9d10d6 0x2e1c424873f0e8a 0x2a5425584ad0d06) (w 0x88c488861d0b42 0x18d45d783cd11e6 0x1ce24e5c0cf0c66 0x167c2ab8a4f872e)) (q (w 0x1bac313862d1717 0x25cc3f789cb12ae 0x2e5a3f7c3cd11e6 0x11ac3348683048e) (w 0xf3406789110c3a 0x34e2123c7ef04d6 0x91c4e543cd81ea 0x18b43f783691346))))) (q (q (q (q (w 0xd0a123c9730c4e 0x155c1e987390dde 0x18b45cb859d0742 0x88c48886270c3a) (w 0xe5c0c38221019e 0x3642d088f301b2 0x2adc0f88a9c88d7 0x268e23985a28fdf)) (q (w 0xaac15a868908d5 0x230406c8247057e 0x25f2123c973019e 0x18b40c688f3072e) (w 0xe5c3af446b8c4e 0x167c2ab8d490e72 0x33c34086270c5a 0x11ac37682210b32))) (q (q (w 0x24b24e5c9730d13 0x272c4964b978a5e 0x261a123c0d9048e 0x1cac377842d023e) (w 0x16cc66c88db08c6 0x25cc0c688f3072e 0x255c37587f2885b 0x4aa3f9c973085a)) (q (w 0x64c5ce87c71622 0x31045c387e310d6 0x244430e87f3175e 0x199c58d89610446) (w 0x212425984ab0d1a 0x1f1e06786910972 0x1cfc385870d13d5 0x187425984ad0d0e)))) (q (q (q (w 0x1bac39c47f39222 0x10b42ab8957072e 0x18b43f985a10b3a 0xad415589730c4e) (w 0x33c3e382bf11e6 0x1f1e1d687b6885b 0x25cc21686891259 0x91e46080d9048e)) (q (w 0x33c318856112d5 0x33c58183ba885b 0xeee216892d0e0a 0x24641ec819f1091) (w 0x27ac1ba826511e6 0x261457a83a10692 0x1d6411189110c3a 0x327434085990e2e))) (q (q (w 0x1c841b485630ab6 0x1c1406783bb0e3e 0x230406c82470442 0x88615f83bc81b3) (w 0x167c2d0855b170d 0x43c089876e848f 0x1c241b787208777 0x12ee3f684ba885b)) (q (w 0x3522127c371049d 0x6741ec46898af6 0x1fce4ca886b06d2 0x118c34488db125a) (w 0xe841d488f30ea2 0x2ada424c9730446 0x2b7c3a28b110cd2 0xbcc4ab80f50666)))))))) (q (q (q (q (q (q (q (w 0x236c375892d06d6 0x93c2348cb512fa 0x187431683bd06d2 0x93e06789110c4e) (w 0xc342ab83690e6d 0x3d44c58a150a12 0x118c34488db125a 0x212412788f30ea2)) (q (w 0x93e4b9894b0c4e 0x273c4ce805103f9 0x30ac33087a70f42 0x83430e87430e8a) (w 0x33c15782b901b2 0xe843f944698752 0x1d44344892d0446 0x11bc13089ea8fe7))) (q (q (w 0x1c2c386830d0cce 0x28543a2850b0a12 0x2f0c3f9898b0e86 0x1a2446d892d01ea) (w 0x11a4479875108c6 0x33c488861d049e 0x17b2127c9731296 0x18a458189610c0e)) (q (w 0x1ae40f580d9019e 0x267c29285210816 0x26141274463822a 0x157431c851888d3) (w 0x187451987210aca 0x114a314c7051222 0x1c7c3d884e50c6e 0x3d469783770a12)))) (q (q (q (w 0xda41e9833911b6 0x88c488861d0c52 0x1c1406783a101b2 0x6745cb83ad075e) (w 0x21ac33383a911e6 0x24f44a587050e7e 0x93e12780cf08c6 0xef222cc60708b1)) (q (w 0x11a2314c3750572 0x8c62c424f849e 0x49c09584e9095a 0x1542cf85a119fe) (w 0x267c23585250a42 0x244430e8987125a 0x4544b9824f019e 0x116637c845888d3))) (q (q (w 0x1dd455b468981b2 0x2654094826500ee 0x236c07a8adf13b2 0x62c1cb83d30672) (w 0x834111861d030e 0x3cc62c422381b2 0x167c67f812718c2 0x236a30ec9110c3a)) (q (w 0x173412a81b91566 0x88c4ab86eb0c26 0x187406c862b0c4e 0x177c2ee832f00aa) (w 0x2c0c35d86b70e16 0xe841d783ad0cc2 0x25841d488f3019e 0x93c234893d0d12))))) (q (q (q (q (w 0x11ac5c5422392e6 0x23cc111892d0dda 0x93c313862d0752 0x11a449e422392e6) (w 0x95622c8960849f 0x93c06780d913fe 0x31b412a42238446 0x24f4067822301b2)) (q (w 0x20042b540cf88c6 0x12453440d98fbe 0x1e82111c1150096 0x1eba127c1fd0f4e) (w 0xf4a12ac3ab074a 0x2540b04459871e 0x1d442c18cd288c7 0x11ae35b85de88d3))) (q (q (w 0xdea30ec6611606 0x2bf2313c76b0f7a 0x7ec58a462b8ac6 0xa1c14685de8c5b) (w 0x298c107830a8d13 0x61c22c4775877a 0x1ef41d7876a88b3 0x9ac34847f386f6)) (q (w 0x212637585cc9003 0x1eba435c0f71539 0x4a2460c7e1037e 0x86a46dc06f0226) (w 0x23ce209804b00aa 0x148a488c1891225 0x24b61dd876f081e 0x24f63a6839d1651)))) (q (q (q (w 0x27022a2c5450d85 0x255e28f894b891e 0x29b23bcc77900ed 0x1bc0944961814e) (w 0x148c02a821892d7 0x2272291c11300de 0x1cfa4b9c81b00f6 0x1c824e5c7390e06)) (q (w 0xf845854a698e12 0x2bf6345896894db 0x2c560ca81a310c5 0x8625c5c3a90e81) (w 0x7460f98d4f03a2 0x2c2a5cbc2610d21 0x4dc0bd4b0b88de 0x30262ed833697d3))) (q (q (w 0x1c741884cb599ca 0x189463588f099e3 0x71c1884d3b8c3e 0x182c35a4d3f86e2) (w 0x28842f64d498c8e 0x35661b68a689443 0x35861c8875107b9 0x8726b1c2bf1699)) (q (w 0x1b0a6bec0230056 0x1a2a6c0c6250c46 0x2ada6c4c48b091e 0x29cc4b842a98552) (w 0x7044ec4d8b8c3e 0x363e33487449b1b 0x17526c8c3ad1851 0x174a2eac2f30376)))))) (q (q (q (q (q (w 0x70c2ea4d938caa 0x365604c80688bab 0x2ada5c6c70d1719 0x1f8a6cbc2b50556) (w 0xaa26ccc5650aba 0x182c2e742a98566 0xdbc6c14d9b8c8e 0x1424585850a9b07)) (q (w 0x363607b8d8c9617 0x2b5a04bc28b012d 0x191c4ef83691a6e 0x1d343a788ea8517) (w 0x34de32387c095af 0x295a01cc039195d 0x32be0168a57814e 0x172a6cec6d70b95))) (q (q (w 0x45c5e44d9f8bea 0x2f2632a81e2822f 0x1bac6cfc5b11b3d 0x235446b89a711ba) (w 0x96e067825a934f 0x2a3a4d6c0cf1359 0x33c3514a8f819e 0x29960678a648d47)) (q (w 0x2942560c0cf1581 0x33c55f4a51819e 0x2bce0678af2957f 0x2c9a590c0cf1641) (w 0x33c5a84b27819e 0x4e067801296a3 0x2dca4fdc0cf13f5 0x33c00c4b73819e)))) (q (q (q (w 0x76067801c8033 0xe22109c0cf0425 0x33c5fb4389819e 0xe36067838c97ef) (w 0x4ca5d8c0cf1761 0x33c64f4133819e 0x32560678c94993f 0x275a645c0cf1915)) (q (w 0x33c09749d7819e 0x29660678a58825f 0x104a067c0cf155d 0xe3c5904aaf8fb6) (w 0xa941e94da18eae 0x369600988809b47 0x2e7a6d3c2bf0d21 0x744104b9f8ed6))) (q (q (w 0x7400c882a9b53 0x65447a4dab8026 0x2f860ca8be09b5b 0x76430686f318f9) (w 0x369600c8da498fb 0xfc44664daf803a 0x75432585ce919b 0x275c1e94db18c1a)) (q (w 0x744064db3935a 0x1c446874db58026 0x22144eb89fb00c2 0xe446b089dd059a) (w 0x1b144ea49dd8dde 0x10e045804293ab 0x243a687c6bb0615 0x646d4490f8bf6))))) (q (q (q (q (w 0xdc43d74d618026 0x343c3914da986d6 0x183432385ce9b6f 0x23404786589b73) (w 0x3226ddc1610e72 0x278c1184dbd898a 0x36fe1b683be93c7 0x243a6e0c6310b85)) (q (w 0x3026e1c6f303b2 0x1b40954dc5813e 0xb4416e825a9b8f 0x372e09b825a9b93) (w 0x29940b0815b011a 0x373e3668b2a9b9b 0x11026e8c57916c1 0x1c1c2a44dd388f2))) (q (q (w 0x375603e84408e0f 0x36d26ebc1351101 0xabc1e04db58032 0x2cbc12d4dd9874e) (w 0xa1c0fe4ddb94ca 0xeec24584529bbb 0x3cc2d08baf19fe 0x3412245c3e3023e)) (q (w 0x17c0bf4d058372 0x4dc6d94ddf8302 0x36cc4d68dde9b67 0x37866d9815a9bbf) (w 0xf4c24182e50129 0x36cc4d68de102ae 0x27763a889dc8907 0x18430989d7046d)))) (q (q (q (w 0x1c4412d406183b2 0x378e16c89ac9bc3 0x27763778bbb13b9 0x2abe0fe8aaf0f49) (w 0x379607680f30edd 0x1d026f3c6130b9d 0x131c2d44de98cd2 0x2e6c1de44c78e9a)) (q (w 0x37ae334868c877b 0x183432386eb1b39 0x184c2204d9d81c6 0x37be13281ce9bdb) (w 0xf626d1c3a11b45 0xb345794df19762 0x37d61798d809be7 0x11021b1c3630bd5))) (q (q (w 0x122c28f4df787e2 0x2e7a245c4e3130e 0x37ee1468df984d6 0x321a6fecbc110f9) (w 0x7545614c878c0a 0x260c4e484829bff 0x19d42f549c9871e 0xb440ff82349c03)) (q (w 0x38162c889009c07 0x2132263c591098d 0x3244264e078316 0x2ff603c8bfc9c13) (w 0x173258ec6611639 0x96a705c6470c1a 0x2b0c12d4e0d8caa 0x1e2e303878a9c1f))))))) (q (q (q (q (q (q (w 0xe7443b8b371c1d 0x283c1198237051e 0xa542f6487783b2 0x383e5cd8dea941f) (w 0x1a32708cde508a5 0x1f43c54e1384be 0x10642618dd48f17 0xbf40e9825a9bab)) (q (w 0x17b270ac321063a 0x80c338841f0d32 0x2ff616d8bfc8d33 0x2cc270bc5610a11) (w 0x1a8a70cc5cd07fa 0x7e42ef46a38872 0x18dc6ad46658cca 0x15cc2c0801c9ab7))) (q (q (w 0x38761cb88c89c37 0x1a3270fc2890e81 0x2592710c691091a 0x6346034e238bda) (w 0x19241fe85ce9c4b 0x15cc70d8da49c4f 0xef61d583bc8ae7 0xf4a6d2c65f0bd9)) (q (w 0xa943474e2995e6 0x38b633389ea9c57 0x38be2b2855d13d5 0x142a718c5b70a15) (w 0x35dc3204e33805e 0x323e1f88c8e9c6b 0x38de035840b0881 0x38e60d881b3045d)))) (q (q (q (w 0x38ee1d0818707ad 0x103e207840d1a39 0x2d0268ec40b1b49 0x38cc5854e3d865e) (w 0x63c4894b0b861e 0x38ce05080c89227 0x73a6d2cda512c9 0x9943f94d6d9ada)) (q (w 0x31e61618c788fe7 0x50271fc6670e89 0xe2e1c58a651b92 0xe2c2e38dc91789) (w 0x2a12720c60d0c8e 0x9943134e4380e2 0x572723c3491c8b 0x16246e84e49826a))) (q (q (w 0x6c470588a49ba3 0x39364d683d69c97 0x6545478de307ad 0x393e2af85089bc7) (w 0x27ea2eac1c10ba9 0x26b40bf4e518522 0x128c253835e9ca7 0x70c2de4e558cf2)) (q (w 0x39660c58a8a9caf 0xf62685c18b1a15 0x4543d54e5b935a 0x397e58188ee9cbb) (w 0x69e18881a71141 0x3932730c4c50881 0x19cc2f64e4d833a 0x399620484409cc7))))) (q (q (q (q (w 0x17541874e6780b6 0x39ae595825a9cd3 0x1aca736c27303c5 0x2cac5d84e6f8ce6) (w 0x29412d4e7187b2 0x39d608c85209ce7 0x1742535ca6b0e71 0x2f2637585cb1792)) (q (w 0x39de20281e10ba1 0x296273cc0630bdd 0x1c3c5d883fd178a 0x33ba5e2c5cd0b96) (w 0x1b5c5e24cef8dd6 0x191c37589f10b8e 0x10140ed890e978b 0x39f60ca886e9cf7))) (q (q (w 0xd0a1b1c3630bdd 0x3a061068e7f860a 0x2db2741c3a11a69 0x1bac4ad4b6d8762) (w 0x39760f98e5c9d0b 0x35225e2c60b1789 0x26b46f84d4989ae 0x2acc6f789949d0f)) (q (w 0x171e2e38bb09bdf 0x612731c4171cc5 0xff452f41858216 0x39be2618e6e94bf) (w 0x96a744c64d0d69 0xb5c5804e8b8c9e 0x3a360e18a549603 0x1ee2663c673198d)))) (q (q (q (w 0x39744a94e8f8aae 0x3a4e2ac8c0c9d23 0x1734218826d0d69 0x10c63048a8d0fd6) (w 0x3a563f5826d0b99 0x3a5e38785790e71 0x322268ec1eb1a39 0x13140614c898bea)) (q (w 0x3a6e25785a09d33 0x3a7603a81890259 0x38b274fc76d1b51 0x1c447064e2d8cd2) (w 0x1cc436b87ea9c1b 0x3a8e2ea830a9d43 0x1cda752c06f0255 0x383653287351c1a))) (q (q (w 0x121a331c66319e5 0xff42c484cf011e 0x6ec1854cf38ca6 0x3942a884fa9d4f) (w 0x13ee3058e2681cb 0x11122a8c5ff1cc5 0x1bcc50c444588de 0x13463a684d09433)) (q (w 0x382a49ec6ef1279 0x6dc7254e0b8dd6 0x392e3798e769c4f 0x331a6a4c74d1a91) (w 0xf945b14cc78bfe 0x2066131881896c7 0x1824d3c717134d 0xce44ee40618672)))))) (q (q (q (q (q (w 0x38565dd8e1493bb 0x351a706c6eb1c19 0xce44e44d4787c6 0x356e30f8d5a9393) (w 0x103a30dc61f0c35 0x188433143e387c6 0x198e0fc8c14881f 0x377a60ac1951b65)) (q (w 0x6542414db3802e 0x10c637384308907 0x27b266fc34f19bd 0x19626efc6ef073a) (w 0x11f421c84371c06 0x7945dd82fd04b6 0x1724445800d04ee 0x1b6c39c86e10a36))) (q (q (w 0xc7437785870642 0x10223ec39d020a 0x1bac71340419432 0x222e1c889dc8b93) (w 0x27224eec19317f9 0x6546d949c9832a 0x2eee37b8ca89433 0x2ff6323831713e1)) (q (w 0x3a2a52cc3fd14b1 0x32a639a87370e22 0x19dc3594db394ca 0x10642204e278986) (w 0x1ccc16583dc9cc7 0x38162c68e048597 0x26ea73bc6d70e71 0x19844b049bb8c16)))) (q (q (q (w 0x9ac3464e8b8cce 0x283e1028a0e9d53 0x351a683cd070c89 0x7041874eab83e2) (w 0x15445498e6e9d5b 0x340098a938bfe 0x2e461ce8b909d5f 0x2ada74cc0a11d31)) (q (w 0x11ac4cd4eb185f2 0x3ad631289d09d67 0x1bbc1ce8a4d04b5 0x1b5c3648734949b) (w 0x3ae62478d469d6f 0xc3a0d3c1c3034d 0x72c0024ebb85ee 0x2492002cd3f0622))) (q (q (w 0x1c3c3984ebd8a7a 0x1d1c32384309d7f 0x1ec6ca44318b62 0x3b0e2c38cd29d83) (w 0x3b161ec82d313f5 0x2e1a763c537129d 0x147c1f284e90ede 0x2fb42d084ad12c2)) (q (w 0x5c2c388129d93 0xf62765c01b0022 0xe5c6d98ecd85aa 0x3b4615085a09d9f) (w 0x2582769cb73018d 0x3a2c4e34ed5891e 0x3b5e29084eb0a4a 0x3b6631786831395))))) (q (q (q (q (w 0x1ef476dc28d0ed5 0x2e341bd8a151396 0xc44187862f0c6a 0x3b7638b81c31142) (w 0x3b7e045810302c1 0x3b862d885f91485 0x2840c184990191 0xf5c72883dc9dc7)) (q (w 0x3b96148825a9ca3 0x321e19f874b190d 0x101a773c2b904a9 0x96a774c5b103b6) (w 0x12c4b0427384e6 0xefc77383c29dd7 0x3bb601385be9dcf 0x27d2777c2f50619))) (q (q (w 0x454672865f0d52 0x3432354c1150a9e 0x36043d34ef189d6 0x7f468687a109d6) (w 0x9411182650692 0xcd461a8a2b050e 0x29c17989d91a6a 0x34744e34d81822a)) (q (w 0x45468eca83133e 0x360277ac6071de7 0x45417989d91836 0x3bde29b88d29837) (w 0x3bcc2ff8ed711b9 0x30d460d81150446 0x306c45680730bae 0x88e2eb8ef5186a)))) (q (q (q (w 0x3bc2568c0fd15a1 0x336c4cf8521075e 0xf0a60dc115014e 0x3b5e1b8831104be) (w 0x602778c5371261 0x126c24c82a31b96 0x14842758e689df3 0xcd40f880a7075a)) (q (w 0x3bca734cbed05e6 0x39a466d4efb8c06 0x3bf60428e329cd3 0xcd477fc0550a49) (w 0x70c4824f018232 0x6860d084dc920b 0x3baa26ec18d077d 0x48429289c7091e))) (q (q (w 0x3942775c0eb01e2 0x47c7644f038346 0x3b2607580f10226 0x14944e3806f1da9) (w 0x44c752406f8256 0x343402a8a829d4b 0x45469a8335075e 0x24c2782c2f3014e)) (q (w 0x4940374f079d8e 0x175454e8d97043a 0xeb447888f503e2 0x3c1469a8a87066a) (w 0x3c417980a7022a 0x3bca037c5d701d6 0x123c47941258c02 0x1ebc1308525138e))))))))) (q (q (q (q (q (q (q (q (w 0x1d943b6830b0fae 0x49445781f10baa 0xcd41d783ad11e2 0x4542eb8d35150e) (w 0x33e2092c2f3014e 0x49403748f3822a 0x1aa2037c0f101d6 0x3c1630381258752)) (q (w 0x45c6be81f117a9 0x3c1445682bf066e 0x29c08a89fd11ba 0x17fc3544f058752) (w 0x1bc46483a91e0a 0x3c0476a406f8446 0xbcc08a8a83138e 0x3c0a782c0eb01e2))) (q (q (w 0x3732781c3970ea2 0x3c12784c3d305a6 0x306a782c2230bae 0x306e08a899f1dfe) (w 0x3bfe43c857b1e05 0x6641cb85871e11 0x396466d88350742 0x27f4467811501d2)) (q (w 0x234a784c85710f2 0xd0c4568f091dfe 0x3c1446789e71dea 0x1be11189fd00de) (w 0x1ba4f3c5831e05 0xecc762406f9df6 0x3c0e1fd851a9dff 0x318a782c4e90a41)))) (q (q (q (w 0x64c6e64c6389d6 0xebc0f68a629b9b 0x3c2e5208d949e13 0x1752061c0990185) (w 0x2fba786c9d918c6 0xbcc7868bef8232 0x27de07489f69e1b 0x3c3e37681a711ca)) (q (w 0x1cdc388864f1d0d 0x1bac6444e878e6a 0xbcc0f983349913 0x161c0ca8e869e23) (w 0x27dc53d4e878dda 0x5ec51f818293ef 0x3a1a51fc09f1dc6 0x45472c4f13872e))) (q (q (w 0x1bb41cb81ac9e2b 0x146c074828a835b 0x35ec28d428b8dda 0x2d446544d7b8ba6) (w 0xe5c74388629953 0x50412d4e879122 0x1b5c3888dff1b92 0x207a0a0c60d0c8e)) (q (w 0x7cc53c4dff8f46 0x3c5e02088dc94f3 0x34d41a18e3b0255 0x30140af4e3b822a) (w 0x223c36b831682bf 0x191c071885113be 0x11941f643178c12 0xe6e1cd8a4c90a3))))) (q (q (q (q (w 0x1db2602c2d516a1 0xbdc01687850a46 0x239418886c105ea 0xbd60e1834f1242) (w 0x23b444a8f1310c9 0x3c6602088ac869f 0x3c4a78dc04110ad 0xa9c1e04f1d90f2)) (q (w 0x21d478988549e3f 0x3c8e038876e9e43 0x23ba790cf21115d 0xda40378eeb1c76) (w 0xbcc4e2898d1242 0x38ee1828bed0df6 0x3c72775c0411191 0x3c8471d8f1b0082))) (q (q (w 0x38ee7908e3b1dd6 0xd3a443c391110d 0x341c209434f9c76 0x147c2ed8289091e) (w 0x262c3a28a150662 0x1a0467c83a90232 0x39ba198c34f0233 0xeac78f434f8bfe)) (q (w 0x318c1d68ea2942b 0xa2a67cc2f317de 0xa2e07186d90802 0xe441ca860b1d41) (w 0x341e4ef86470dda 0xa2c683839d1191 0x30a42ea428b93be 0x318c67c830b17de)))) (q (q (q (w 0xa2a614cbed05e6 0xe443f5428b8b0e 0x38c4ef86d7072a 0xa2c19847eb8c8e) (w 0x33e615280c88517 0xa2c2c3855301c5 0xb5c12d428b8662 0x341e1cb88ae8663)) (q (w 0x241471dc39711d9 0x18bc6838e1d06d2 0x2c0c03788bc9cdf 0x3c3c71d4ea19186) (w 0x1bc4864e3b86d2 0x1cfc7508e3b1d47 0x39bc39886d90e06 0x161c145839d0dda))) (q (q (w 0x39be020806e9c77 0x1cd43818b03117a 0x3a862c388c30dda 0x69e37689f7034d) (w 0x2564581806f12a5 0x3a8a4fbc7350e06 0x1cdc31789f7034e 0x1cd4381873f0db2)) (q (w 0x38ec75080410dda 0x23724fbc5870516 0xafc48b895905ea 0x1a1c2a387e085eb) (w 0xbd2343c3c31dce 0xa8434388c30082 0x329c1e185a119fe 0x27dc1b4818d17da)))))) (q (q (q (q (q (w 0x154c39a42f58516 0x634376859f0aae 0xbd64fb82f50aa7 0x30a2343c39d1c39) (w 0x341c1cb836911c6 0x88c45e48e38d0e 0x1c0c01a8b0301d2 0x167c2ab87350db2)) (q (w 0x230c78c86ed060a 0x1bc72e89628447 0x88c78b830513ef 0x88e14582f511c6) (w 0x2264762819910cd 0xe8473786ed108a 0x1cd43818b030e86 0x88c2cf8a950aae))) (q (q (w 0x3832111c8e30dda 0x21b442585871dfe 0x61c37688a50316 0x62c76288449a0f) (w 0x2c0c3a188990742 0x161c0c387350e06 0x187270ec6ed00de 0x10470e4e3b83e6)) (q (w 0x238c17a828b1a0e 0x1c0c72f42238446 0x161c020873500de 0x238c11188f50dda) (w 0x27dc46e42238516 0x238e0f98d2285eb 0x230c0208c2911b9 0x27de1b4828b122e)))) (q (q (q (w 0xe9c1d182b918b9 0x22f41e180f101d6 0x1bc09382f31a6a 0x45445f88b1115a) (w 0xda4111804116be 0x154c111818d13ee 0x10046bd42238446 0x18bc39886d70db2)) (q (w 0x308a2a9c6ed1636 0x1bb478789050db2 0x1bc2a989468e63 0xe7c4698731128a) (w 0x23ac15f83690082 0x22e4145894d072e 0x1bc4a347318446 0x1cc62c38730920b))) (q (q (w 0xe84420835510c5 0x154c3a082a50582 0x1c0c03789470cc2 0x1bb439b87350caa) (w 0xa2c111894d1172 0x198447143558e62 0x69c1aa89448aa7 0x6b431788d30db2)) (q (w 0x23ac2c38ec30082 0x24120d3c2231172 0x69c15f862f1636 0x88c18288b9129a) (w 0x10439b88d30516 0x69e39882230b0e 0x1984111c115138d 0x2d5c563897c8517))))) (q (q (q (q (w 0x4141e881610452 0x22f4037835588fa 0x230c2c383970516 0x69c37688af0e9e) (w 0x390c62a43d18b32 0x6346d487f10eda 0x14840878a130756 0x844b0473189d2)) (q (w 0x99413581e51886 0x2d1c082835104ba 0x1bec1b48731115a 0x30ac1dc88bf1162) (w 0xeac0c685a10542 0x43c28f80531426 0x1cc645d84e90a42 0x48445e8c3b18a5))) (q (q (w 0x27f4182800500de 0x160c688bf1162 0x310c61d802712c1 0x4141a881b90b86) (w 0x206400288ad073a 0xee437d87310786 0x284c1d58c2b0d02 0x1484087851f00a6)) (q (w 0x1684150829909d2 0x1ee445f818d19fe 0x1c5c4fe88b107a2 0x2fc440640059176) (w 0x2fda14cc193173a 0x143af4731899e 0x69c37d83d10772 0x315c5ee40058b32)))) (q (q (q (w 0x20662748c9887a3 0x1684150c2a117ba 0x27f4471ccff0b3e 0x1a0438b8c5b11e2) (w 0x24162cc81a70e9e 0x1a1c46481051029 0x299c47749618b0e 0x61c4b0830500de)) (q (w 0x1bec3a788ed120a 0x24160028599034e 0x8a62c3822912f9 0x2a124b0c0730775) (w 0x10344d749f780e6 0x2b1e0828b9094cf 0x167c2ce818b182d 0x2b1a5c8cca717ba))) (q (q (w 0x299a563c5870dda 0x2b1c037896311fa 0x3b440c3818b1096 0x28442388c4291fb) (w 0x1bc46e89630386 0x61c0c5884b158e 0x299e482800519fe 0x23f453388191721)) (q (w 0x24145f689fd0e2e 0x161c376835491fb 0x3c46264355872e 0x2fe446b8edd14f6) (w 0x1bc2c383971db2 0xd545f686ed13fa 0x2f743d4859d0f92 0x2fb465389fd0e2e))))))) (q (q (q (q (q (q (w 0x69c002890511fa 0x1dac3fe4a678b32 0x15b415582b50e1a 0x199c2ce868f0e7e) (w 0x27f438b8a67095a 0x15b647e8bed000a 0x161c1cb8ec91db9 0x2fb4376806f121a)) (q (w 0x2c0c27485210a8e 0x241447e83550e16 0x299e2cc81a7000a 0x1484029810f1d15) (w 0x7142dd86bd0a3e 0x167434583d108de 0x15b422184b30c66 0x1c5c5f688fd14ce))) (q (q (w 0x1d7c653800513fa 0x24142cc81a70df6 0x1bc74888d487a3 0x24141e888ed06aa) (w 0x162cc81a7000a 0x358c4b443d18232 0x1bec1e8875e8887 0x141dc8599034e)) (q (w 0xf4615e8914800b 0x161c082839d1029 0x1cfc14686448adb 0x205635c898b0c8b) (w 0x147c29080531a8d 0x16845f682a080a7 0x27f438b8ca70b3e 0x1d3c46142a199fe)))) (q (q (q (w 0x13146da48fd915e 0x42c7714905899e 0xecc16985210032 0x146c6e684e109e2) (w 0xbd248ac5870dda 0x209c03d8915020a 0x212c76f8ad119e6 0x62c2c3839710da)) (q (w 0x1d3c0c388fd114a 0xbd62008599034e 0x7ac1d0810b1e15 0x198430e89ff138e) (w 0x2454082806f117a 0x3b7c406807b0132 0x21544198ad119e6 0x147443a818b072e))) (q (q (w 0x299e20081870b32 0x3a4563c1151cd1 0x2b44415807b122a 0x219c46b8cf31dbe) (w 0x10040378899108a 0x24560c383970316 0x41428d84e11931 0x1bb45338e3b122a)) (q (w 0xa8400282f50802 0x397447740058b0e 0xd1423e806f1192 0x1637d8005115e) (w 0x69c37d81190ebd 0x1600283b90b32 0x46637183150069 0x1702150c6610a8d))))) (q (q (q (q (w 0x188457e42f58e9e 0x3ac3b743158c3e 0x131471945c181e2 0x299e3a78f12922b) (w 0x176c40a8dff03f9 0x1410689c7091e 0x45429280550a42 0x1e963ed87a495fb)) (q (w 0x2bf46668b03155d 0x148414380550d72 0x83466d899f0a4a 0x1102002c115000a) (w 0x21da3edc6130802 0x72c7764aaf8c26 0x2a41514afd950a 0xce423e4b918cee))) (q (q (w 0x30a63098a429847 0x313601280270b85 0x316e77081d900dd 0x22e2683c1150aa5) (w 0x14dc4a34d238a6e 0x23ac56b8e869ac7 0x12dc3454ad7800a 0x2b5e29b8ad69bff)) (q (w 0x2b5c002828b1299 0x97c58d4ad78a6e 0xea465a89f49c3b 0x271a56bcad7022a) (w 0x2b5c6b14cb58cc2 0xd540374ad7800a 0x23ac56b81a70e9e 0xb942174355800a)))) (q (q (q (w 0xd54611806e885f 0xd560028ad711d6 0x2102611c06f15ad 0x2dd40c981b907a2) (w 0x22e403788630ada 0xee40028ad70df6 0x180435443d186aa 0x308c02083a90ebe)) (q (w 0xd541dc8ad70df6 0x181c0a4435587a2 0xe6a0a4c6dd0da6 0xd5212bc25704a6) (w 0x107c73043558a6e 0x13c41f68b351a36 0xd21e8c6d309e6 0x246442083d1020a))) (q (q (w 0x69c45c894d0e5a 0x316c0dc81b1000a 0x10042e5864714be 0x7842d885f90dda) (w 0xd5456b8ee11846 0x1d3c47b40058a6e 0x1dac3d941a78e8e 0xf4637f847c86ab)) (q (w 0x362c2b0852f1255 0x395c4aa456d92e2 0x106c30385ee8d53 0x188c31085de8e5b) (w 0x2d4e3398b5295af 0x1fba523ca470a11 0x18bc63547ef83da 0x308e588833496eb)))))) (q (q (q (q (q (w 0xbcc07580f10fde 0x373e3638dce98b7 0x1b5636786d51655 0x19621c0c3811761) (w 0x144744e338dd6 0xa7c1da4e4391ce 0x395e1ca8736876b 0x27f44684e5f8c9e)) (q (w 0x27f44f24e61919e 0x27f440949e59282 0x2234737c0051cd3 0x3a1e00d8011002e) (w 0x252748c59110c1 0xde0ae815b006e 0x3a865c089fd197d 0x8e0958023024d))) (q (q (w 0x32a0e4c1c90b79 0x25a2751c4db05c6 0x11c6224ec9969a 0x3b666348127025a) (w 0x26b276ec75f0e6d 0xe146594395872a 0xddc75343858e22 0x78459c84069967)) (q (w 0x3b8e13282169d4f 0x33fc773c55b08a5 0x1ec438280d70f72 0x12c2f04eeb831a) (w 0x303e607812b0092 0xabe15682af182d 0x3442619cc330781 0x8c09582f90092)))) (q (q (q (w 0x2f2c6198333066e 0x15841bf88129ddb 0x12cc5ca437f8aae 0x3bfe2fb85d0972b) (w 0x6e435d8b750b9d 0x2dd61b98311061a 0x3c2e4fe80051249 0x3852506c6171419)) (q (w 0x22da70ac339157e 0x3c4e4688f0f8e56 0x106c0d981b70bdd 0x398278bc88d0df2) (w 0x38e278cc8d1000a 0x1f6455b4e3985ce 0x2c6c6c4825f0822 0x98c10b4f1b9886))) (q (q (w 0x322278ec1bf1886 0x11cc6954c898c8e 0x3c7e1d48ce49a57 0x6c41fe86530ba5) (w 0x174a790c6eb036e 0x6dc0d886eb0c8e 0x21ae077886a9e4b 0x6dc0d8860b1485)) (q (w 0xd561aa82c49e4f 0xdbc348868b050a 0x28bc43c4f298c62 0x158c4f5842d145f) (w 0x6d4390871f06d2 0x3cae44f88830362 0x39bc796c52f1051 0x5c00d8011123a))))) (q (q (q (q (w 0x20a452d88529e5f 0x5c00d80111cde 0x62c53f82c490a7 0x31843da868f031a) (w 0x18d430d87a7095a 0x1c2c44f88831e36 0x1544ff86890e1a 0x198439f86b70bba)) (q (w 0x37947274f318c3a 0x10443ec87dd0fc6 0x225479084650912 0x1c2c2ee80551e62) (w 0x1cfc30e86b70d72 0x5c737889f1106 0x214c33080110036 0x3d4601887888cb))) (q (q (w 0x214e0d881b501d2 0x17724dcc9b90821 0x21e2601c5df1842 0x214e07a88530dde) (w 0x214c395898d1101 0x17e44078607101a 0x119444c8e6f1e2e 0x222400b80110036)) (q (w 0x6c008891d1e5e 0x1bd465d4465802e 0x6c39589fd1026 0x6c400b8011036a) (w 0x21d419c844a9843 0x112e07481b11842 0x158c3d887d307ed 0xb43928a690ac2)))) (q (q (q (w 0xf0c3fd82830572 0x112c40d818d09ba 0x6c00885b3113e 0x11944558631002e) (w 0x1dac0c68dd88897 0x1c2419c87991036 0x99438f8875039a 0x27f40798bd70e56)) (q (w 0xc9437a88890ac2 0x21e42258369063a 0x3a444f81b1036a 0x5c00d80110b66) (w 0x112e23288ab0c62 0x1f4c44683bb0a41 0x158c35e83f70a5e 0x220c58485c30b7a))) (q (q (w 0x5c00d80111026 0x14bc73a888c8777 0x2c8c39286b9088a 0x204c1dd83090ff6) (w 0x112c07a80f101d6 0x4423288ab0c62 0x2f6a1ddc0170036 0x24b422984458ab6)) (q (w 0x120401a84e112f6 0x174c317865b08ce 0x1bc4200888d1056 0x3ac409852f1dc2) (w 0x6c12580f501e2 0x6dc0d880170022 0x3a4455889f1106 0x100451b85d28897)))))))) (q (q (q (q (q (q (q (w 0xc941b488ab036e 0x24b60d881b50de6 0x22242b088cd1589 0x1bcc1928369125a) (w 0xeec44a844b10f2 0x6c40da868101d2 0xeee23288ab036e 0x1ae41f888b30e3d)) (q (w 0x112e2b085090a1a 0x24b2459c1b70362 0x1bcc4598813020a 0x6c00884651156) (w 0xc32459c3bb002e 0x3caa38dc6bb0e36 0x1a2c34684ad0556 0x156c38d8aef081e))) (q (q (w 0x196c233842d14e6 0x20ac40685d30c5e 0x3b843788c290802 0x6dc0d8824b0d02) (w 0xeec23288ab1106 0x6c00888b31102 0x12b42ce424b802e 0x1434272802f14ae)) (q (w 0x18dc44f8aa10a12 0x92c44485611572 0xeec44a88b31102 0x22ac00b801b0022) (w 0x158455c424b88ca 0x204c0828c20881f 0x6c008872b13fa 0xa3477548b3802e)))) (q (q (q (w 0xf04638836d06ea 0x206c0c682bf16be 0x203445088791166 0x18c42d9889f1106) (w 0x119445583bb0496 0x22ce00b801b0022 0x313463c810d1a31 0x634093812d008e)) (q (w 0xeec12586311106 0x22cc10684651156 0x24b633287ae919b 0x28ac2d681c706de) (w 0x181c440882b13b2 0x1ddc11682310672 0x6c400f807705ca 0x1194455889f0366))) (q (q (w 0x6c008824b0776 0x21f4459820d002e 0x49a4bdc06b119a 0x434003897b0316) (w 0xeec08681290776 0x2d14303889894af 0xb94024804b0462 0x62c035801f1a32)) (q (w 0x4400d81270252 0x220c0d981b1002e 0x2a544bd404b841a 0x295c02580470246) (w 0x92c45988cd10fa 0x71c49641238776 0x20ac21689d90b5a 0x1db419c86071102))))) (q (q (q (q (w 0xb94088822d0462 0x4b40c5801f010a 0x6cc0d8804b0246 0x92c318889f1106) (w 0x4423288ab0776 0x21f445980170036 0x2b7a025ca57119a 0x8b419c888105e6)) (q (w 0x62c00f808505ca 0x21f40258c4d025a 0x92c31888b3119a 0x6c23288ab0776) (w 0x6cc0d880170022 0x48e29a88288097 0x92e0e58af715bd 0xeee4fe853b1025))) (q (q (w 0x223400b801b0022 0x28ba025c04b0a6a 0x6c40da836906e6 0x12c299889088cb) (w 0x1cb637c872c9107 0x22664fe85371025 0x4400d8883111a 0x12e0258891002e)) (q (w 0x159c3b684e91ce9 0x200c07880f501d6 0x224664e8d2e9107 0x1184299818d1a35) (w 0x227e025845708b6 0x163c3a289971a35 0x1be44ff882a9167 0x42c42e88b30a56)))) (q (q (q (w 0xea41e082b91dda 0xfac23083df1016 0x12c1f6845708b6 0x3cc3b642b9913e) (w 0x14cc68d489f81da 0x62c3da82c49167 0x12b463087a70d1e 0x26f4407861b0c6a)) (q (w 0xf7c40583ef0c5e 0x2336406804b07d2 0x1a2c6c484b31371 0x14cc2ee8d1b119a) (w 0x2c0c0fd86b70e16 0xf7c405861d1c76 0xeb436282b90a3a 0x1be44158661075e))) (q (q (w 0x12c22b845b08c2 0x17a414d867c83f7 0x316c6cb492d8bde 0x70c4c68217056a) (w 0x14cc68d872b1102 0x202c100880d075a 0x147422b846107be 0x7ec49685f9101e)) (q (w 0xfbc02583eb08b6 0x81a4bdc1eb0d02 0x116c0fd892d0c0e 0x1a041f7804b07d6) (w 0x181c496497b92f6 0x12c1f5845b03f6 0xf4a4cbc68107de 0x248448c836917c2)))))) (q (q (q (q (q (w 0x265c40683430386 0x115c23082b916c2 0x25ec2f98cc10742 0x24b42fc880f060a) (w 0x12c1f5845b03f6 0x2174179868107de 0x7ec1f5892d0c06 0x1a04025845b07de)) (q (w 0x1cac303880c92f7 0x17e44bd88810a3a 0x1a041f783eb125a 0x22cc025845b03f6) (w 0x12c22b846108b6 0x21741c78de29167 0x116c15c8b610672 0x25ee025846108ae))) (q (q (w 0x25ec4cbce3b1019 0x20aa4bdc8b31056 0x1c0c4dec8b31606 0x7ec1f683ef0dc6) (w 0xce44cb41fb8096 0x33dc1c8801f193e 0x7ec17e85350eb2 0x2d84340897b10ba)) (q (w 0x22cc41583a10572 0x115c22d85331a36 0x203a0fdc04b08c2 0x1bcc40988210f06) (w 0x346c0fd86f50dde 0x115c22d84610a66 0x31b441541fb8096 0x1f6460146e39166)))) (q (q (q (w 0x142c2dc8f1a8f07 0x1aec35c8353061e 0x3d43448055137a 0x204c2d68b411632) (w 0x208437586ed101e 0x198428e880b0dc6 0x7ec44088b31056 0x1b8e3c187e283f7)) (q (w 0x3c6c2558ded0ff1 0x203404288cd0d16 0x33dc1978553003e 0xd4c38585dd00aa) (w 0x187458182870d6e 0x118440585331a36 0x115c22d83eb07d2 0x198415c851d0096))) (q (q (w 0x7ee0fd88b31056 0x197c37c8d570be5 0xfbc4ff87451056 0xae602581fb07d6) (w 0x116c15c88991701 0xd4e025846108ae 0x116c15c853b1d41 0x154e025846108ae)) (q (w 0x177625c82c10d21 0x20aa44cc6311141 0x2a742fc8ab714e2 0x3c4075852314a2) (w 0xc3c35b86b90ff2 0x2aec38f8b090e4e 0xfbc34085570a26 0x204c1f483df1016))))) (q (q (q (q (w 0x39bc410842d13fa 0x115c22d82b91702 0x154c48e804b08c2 0x1af42918c268a27) (w 0x2c242de846f01d6 0xd44078dc11132 0x39bc41083ed0a26 0xae45c089fd1026)) (q (w 0x116c2308553123a 0x2172289c04b08ae 0x31ec00f85239596 0x10fc32d85af04e2) (w 0x290c2e985570876 0x70c3fc86f1006a 0xfa41f786810372 0xd4c68d8e6f07da))) (q (q (w 0xae45c089fd1026 0x12c230845708b6 0x148a459c553123a 0x9d4136843b087e) (w 0x1bc42e98a5103c6 0x7c31786310ff2 0x1a0445989190a26 0x83418283e907de)) (q (w 0x27f44098e6f1042 0x154c48e82b91702 0x12c22b845b08c2 0x2ae05580c48a27) (w 0x174c124808d04da 0x92405545239af6 0x148c32d85af04e2 0x1fe4528843b087e)))) (q (q (q (w 0x14546858899003e 0x204c28980e90a2e 0x247473789fd1042 0x8341a98d1b0aa6) (w 0xfb41f483ef0d02 0x116c23082b91702 0x2ae182804b08ae 0x294429d8e6f1239)) (q (w 0xd4e1f786f10c26 0x137c0c58d010881 0x3bac16244df803e 0x226c14287a70f6a) (w 0x1104255868b0d22 0x1a0426f80ad010a 0xfac1f483df1016 0x18c42168d1b101a))) (q (q (w 0xae45c08e6f1042 0x12c230845708b6 0x303c0878d18850b 0x137e2d6812d024e) (w 0x144e4d6875907b1 0xb9457980cb011a 0x63442e8b610482 0x1a0405684df030e)) (q (w 0x20ac1258d1b07be 0x2ac40682850c0e 0x2e0473788210c62 0x118422b845b0572) (w 0x137a120c91d0096 0x2bf461d8d1901d6 0x20ac2d68c53181e 0xfa425584b3131e))))))) (q (q (q (q (q (w 0x33dc00f808507d6 0x2e0473788210c62 0x116c23083df0572 0x2ac406804b08ae) (w 0x71c687424b8b42 0xc2a142caef06ee 0x16f42cd86bf1e52 0x137e14286311612)) (q (w 0x1ae438d811f0a41 0x145e3188b230e4a 0x3ca418484ab0481 0x63414284df0a2e) (w 0x33dc00f80850496 0x247468d8e6f1042 0x2e04405853b0a6e 0x115c22d84610572))) (q (q (w 0x13f4055880d0096 0xfa43408353101e 0x116c23082b91702 0x2ac406804b08ae) (w 0x2ac7348b808157 0x116c22b84610572 0x155c19640ab8096 0x3b6c3cc42418dea)) (q (w 0x12ac0e683330d16 0x2ddc220802f022a 0x2aec1a682650d6e 0x18c4584872515b6) (w 0xfac3408a51101e 0x7c04286f5041a 0x346c1f6824118f6 0x202c4fe88130a6e)))) (q (q (q (w 0xfbc1f480ab1102 0xae45c08e6f1042 0x116c2308553123a 0x1daa125c04b08ae) (w 0x35a40e687990cca 0x16b43928709005e 0x18c45848adb18a6 0x184c303880f1056)) (q (w 0x8341f682410496 0x39bc4fe88131042 0x2e041f48553123a 0x118422b845b0572) (w 0x2ac440880b0096 0x17e46ae882a839b 0x1c5c1f7868114a2 0xae45c081cd101a))) (q (q (w 0x11841f4845b08ae 0x2b7440741cd8096 0x90440941cd839a 0xfb41f481cd13fa) (w 0x116c23082b91702 0x2ac440804b08ae 0x3a8429d8900839b 0x2e040e688211cde)) (q (w 0x115c22d84610572 0x1bd473441cd8096 0x116c15c8b81039a 0x2204025846108ae) (w 0x1bd464140ab8156 0x90633389c0839b 0x2baa125cd8f0f5d 0x30a142c5ad0d12))))) (q (q (q (w 0x63c57842b980f6 0xd4e2d68c60865b 0x1bbc36d87290641 0x10862108b5289bf) (w 0x92413682770f95 0x148e0cf8bf48a2f 0x85a2a9c13706cd 0x37cc6f14689857e)) (q (w 0x39e45f9471b951e 0x22664d683d28e53 0x226e13582630785 0x38606d80e102ad) (w 0x3c4459c36f0fdd 0x276452a8cb301d6 0x1102466c2f3066a 0x3bfa4bdc41f00f6))) (w 0x8ba4c7c6e70b62 0x4cbc33905ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(4,6510313489),(5,47833453699093),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,2147663877),(26,1031445275242807444),(27,66498447197157976790220944),(28,98967322140813),(31,125359158239381),(32,140754468642997),(33,7231862348606625349765),(37,1335409),(38,151043193563002863555249766407),(41,32040297760950510600962124),(48,8449478080004202184840),(55,139103724535895),(75,1216014784571498502),(81,74961075454362627395952760),(83,67),(85,80273342496881),(90,532502),(91,262470492037476332793661603884),(97,62870046294216368882516103),(98,7674638250120938897544),(103,1040433780048076967),(104,50583642480708),(106,1139547059999326328),(107,67076719501344),(108,307041169819187842248950251586),(110,8191075032088595030158),(112,846764701010518156),(113,9445872513900143747292),(114,117661972979867),(139,5838979091),(140,41543364945225077852526003675423219877),(145,1121476580557750358),(146,127558851682369),(151,76473561164703735578198178),(153,8043748802220791185540),(158,1126021967399051411),(160,633901773933556344464017268898),(164,127007754363015),(175,4462669912998103529003875082322060),(177,68727060881470),(178,62870636590030026458628232),(179,515031419242265535929763594376),(194,8191210140077751648279),(208,9335137992517187502225),(211,1157564208629350464),(212,131957302001805),(213,508960089911697440),(214,1153060609606721729),(215,9261364524271848161428),(228,486444291670253573),(230,8117553797861740028052),(231,10773348923201055662084),(232,88255385311535666712084484),(241,810742502202318980),(242,1026915284316102788),(243,1026919682362613892),(244,1026919682631049348),(250,56627600588807),(253,7932757550916841644095),(254,10847144907794660253702),(259,95668787273862),(260,126455515512999),(261,126455515504774),(265,626470506219192748801013309585),(266,55528558764037),(272,508942496182009897),(273,901207),(276,626473226597592426628607377556),(285,1153060608667197501),(288,8389533775),(291,123315045795675641727172640),(293,14905478176593488068652),(295,262474118076930293647676858374),(298,1819512527936544812),(299,9445872508950931792053),(300,53330676531248),(301,102266259734690),(308,56631627382820),(313,851282595832701090),(322,463926291318824992),(325,7584145495),(329,557135889458790364289495687303),(332,62870636630566821218623528),(334,136353871233108),(336,7584145499),(340,14610298719827592028177),(343,2150158271677774314969489882882095),(347,152464114477142015958780054190553332850734),(348,7674566198024459092103),(357,348491185633614272747026863485177120096416),(375,8597223167181031047312),(378,76473450484245892672528553),(385,623996137740766995190251774107),(394,16107003984),(395,633901773859782885566607753384),(398,846777897163456660),(401,9002961468658854166676),(403,60480052543529),(405,68723839295520),(406,436884902009708561),(408,8892168410377017901201),(423,1153054011261837488),(424,74960485212607560323203220),(425,463926293466570784),(426,262462633281657466569179332624),(431,67102467322050530428240014),(433,74357793388417197140197542),(434,9076897086833086128283),(435,1022421581635739802),(447,4361203391989789400602839052197981),(448,8892199942172083364002),(450,76471679389624492671361171),(452,633901773896662832675353378978),(453,5192923329041194570882719658877090),(454,77378373727310567179542673),(458,9334921801041160978591),(461,77380587593326032837787810),(474,131404525985978),(477,1121476580557750359),(478,67074571862063),(484,53881573187643),(486,454914145603985449),(488,1157564209166983349),(495,80273342496835),(497,262474421489161483201370275844),(499,213861857525859),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(507,1459212463857246212),(508,1459221259950268420),(513,77380144655278989489987729),(515,8560320698775009263749),(516,1026937276964839556),(519,563009333559468052),(520,1468220762757849094),(521,1468229558850871302),(526,8302025731202339782804),(528,74357830281905344760963279),(534,68726724976693),(535,58337681405931763667296401),(536,76473745654668521815572648),(545,131948576514089),(546,68726725288027),(549,604183958513105492052617633812),(552,56631627472937),(553,15053020595190753755202),(555,923326993851793540),(556,7121298997548305219617),(557,932334193106534532),(559,130857387729111),(560,986377388634980484),(561,544755279439118145865087320196),(562,9002970464309477908541),(564,139104060448961),(565,67627347927078),(574,139102516609205),(577,3914970574576477838236887830134916),(581,477434892654387221),(584,495443793135919174),(585,968383332164452484),(592,2515298598550835422096582739853378),(605,14462679743887972073488),(606,540389003854550648213962006995134970904580),(611,76473450434699699634307231),(616,9335137996365679403184),(622,53330676531260),(623,9482766002593493065876),(630,14351972260597132320786),(637,132506520756388),(639,4501446957881608413234),(640,2751725575),(641,37782916774043436552929324),(649,343045836792508263914749939326261925249183),(651,9445818460808271995045),(652,32039854985043497655459884),(657,7637821338010592051336),(674,441403896880578610),(675,901211),(679,11207688214),(680,132506654990502),(681,1022421581635739807),(694,138552894382177),(697,8302030241950336450612),(727,138554573168781),(730,4501496501875354517541),(736,1842008535035191302),(739,633901773564567400001813487778),(740,1139536611148849264),(743,1062977070777794724),(746,262463237744585285533027155974),(750,508966138030661649),(753,9298276024062755741789),(754,4612122914324513988628),(755,62128917061673),(758,1071984270166769830),(760,55531042119757),(781,279807395833728110513388732462),(782,7584145446),(787,37480611406061045989883948),(788,563012080190865453),(789,563003284902903825),(790,6912925703),(799,13429788193594314358828),(800,13429734148748914294828),(801,13429788193594314162220),(802,13503566162689427882047),(812,1080994217999302828),(813,1135039063399170220),(814,1135037413527748780),(817,6912614447),(818,62129319985199),(824,1040432680804884615),(829,131957436235982),(830,131957436039342),(831,596758434119235748101247860910),(835,139100905013300),(836,508942494772543524),(844,77682376285845571971129479),(849,636377351706831180216216756393),(852,8412201745201760739369),(853,9445818464107210014865),(874,1112493574183149727),(881,2231327530823468069538875275051074),(899,563000537063768090),(906,2679109),(908,37782953708079925550268453),(909,9445602261633785413791),(914,68726725247036),(915,563000534513369133),(916,74357498236005667501834391),(917,1026920227353051177),(918,1040455773166313638),(920,8043721765227246788741),(923,1153060608667254972),(925,46733271146546),(932,56629211340841),(938,2535576054278599099717986134999084),(944,1751936540138848260),(945,5839142982),(946,1769950938648330244),(947,745537),(948,101716705206406),(949,1751958533056086060),(950,1823994134176776196),(951,1842008532686258180),(952,68725181653069),(954,2398355985748044693545),(955,3318025),(956,15089616805076205092868),(957,1117025213370474616),(958,3318029),(959,3318031),(960,8187830325),(961,14647210247115820941390),(962,14905446628855839596585),(963,3350805),(964,563003285440167968),(965,1040432680335081607),(966,3318043),(970,3318049),(971,3350817),(973,3252517),(975,3186983),(977,3252519),(978,2679079),(979,1769972931565568044),(980,14352044320389790793794),(981,3557081110),(982,14499618272979467206722),(983,1819512527466643500),(984,1842030525603495980),(987,7382483003),(988,6510313537),(989,3350833),(992,1139543212715376833),(994,3350845),(995,901179),(997,77380144848956866029813934),(998,15089733912412425437188),(999,108312969494662),(1000,33853944789819434383802372),(1002,3187015),(1004,3252551),(1005,8449568166842102784136),(1007,14794766178158820032578),(1008,14942340130748496445506),(1009,14610298737421724516418),(1010,14942268070955837972498),(1011,14647120165776485146642),(1012,222855202075917003446466691076),(1013,5192923329948073403046525343899816),(1015,262463237744544753136515039236),(1016,3318097),(1017,37480611406062145702936613),(1018,218259904036963),(1019,224307217989731),(1020,1026940575633997924),(1021,563009333827764284),(1024,508950742452011053),(1025,3318109),(1027,139104395829441),(1028,995413179688255574),(1029,80273342496875),(1030,756685010740740136),(1031,1026900988382969956),(1033,954843394345042004),(1034,1648379043114541134),(1036,745559),(1037,864771401797632064),(1040,1134987379439861884),(1043,1080944183911415920),(1044,963850593599782998),(1045,1035908187637710950),(1047,1958013),(1048,8892371093253319286929),(1052,1153060607593439420),(1053,1008886589873487968),(1060,9335115478367811158180),(1064,65894242622850078675615876),(1065,139099160354837),(1069,9076870068535266394247),(1070,86871217586308),(1077,14647097636781151133702),(1081,9335178524913699397813),(1083,76473118411300978417803400),(1085,9076883578782177681577),(1087,68726255427661),(1088,810728206269186100),(1089,1002760449472315026431912878101),(1090,9445872477612233072813),(1091,633901773084911521688450408616),(1093,9335065917328211648672),(1095,76473745654667421699965096),(1096,2535603291982109968518881426776117),(1097,35738288988177),(1099,1130530513351917630),(1100,477901681466873220910678278303),(1101,59927746158624),(1102,515041091276029763119016378432),(1103,1824004582758588422),(1104,486444288650321940),(1105,77379628146444925622624415),(1108,68726255394893),(1113,20771337532983820851159295846537904132),(1120,17614319690372888063741565640026431525),(1126,37782842869967503350857750),(1133,47831507435527),(1137,37480611554694129089265696),(1138,454900949786730537),(1145,712769),(1150,9482765956958927716392),(1152,1117012568181407864),(1154,981899629007347752),(1156,1116968032187777040),(1157,9150242661430939549736),(1158,1080990366486618164),(1159,9003051565391419875492),(1160,62126769553425),(1161,508960088569397265),(1162,7637744768021773295752),(1164,62125158727697),(1166,1116972980930379896),(1168,454896551270432809),(1174,74357793388417197140459718),(1182,1139548160853287093),(1189,8389255239),(1195,68725315878991),(1200,15089828501748629823497),(1205,22541464928263),(1207,9150454357554480742416),(1209,515041091276029763119016345664),(1213,8560329696077518348423),(1214,1139548160517644476),(1215,46732801212438),(1216,101167217877125),(1217,846777897163497605),(1218,1024062),(1219,5839167510),(1220,563009333223923780),(1221,679998),(1222,55528894308372),(1223,1121523316177797284),(1224,2271899778577775274351287710793772),(1225,1103494072113733764),(1226,5704745013),(1227,72846340790325854235574436),(1228,5838733332),(1229,67077793439806),(1230,8254898198),(1231,5838782486),(1232,4161183766),(1233,490945691066671136),(1234,6936791011218947203212),(1235,76471790025011701868167220),(1236,8744711522236567945300),(1237,123314344747336099095494722),(1238,869299742987010207),(1239,60480052568134),(1240,98964100251700),(1241,105561170018368),(1242,1116981226327769152),(1243,2271904730338006202848682145497134),(1244,262470492332633250670230126598),(1245,9335151512112632447172),(1247,9076843046387410722982),(1248,1024110),(1249,8389255183),(1250,477438192128532521),(1251,7382687766),(1252,7121258456904046469268),(1253,9335151509363249086574),(1254,8389509182),(1255,507942),(1256,999489),(1257,1024065),(1258,1112492474403037332),(1259,869296994543542434),(1260,3557064724),(1261,4362469408),(1262,779215654939140231),(1263,9445872508951536042172),(1264,1153060608666992819),(1265,70124191552760944001531954),(1266,1139547061610004600),(1267,9335151503314123161762),(1268,62129319837744),(1269,262470492037476332793191841836),(1270,1098981675520925843),(1271,9002970478057333629075),(1272,9445872513900143747260),(1273,9445872513898734166197),(1274,5839044670),(1275,29139809861637),(1276,1153060609606779061),(1277,633901773675207329297907171490),(1278,712789),(1279,7584145470),(1280,1071984270166909094),(1281,563017031214440493),(1282,9445872508950931939516),(1283,1153060609002676412),(1284,69219120699700039325655188),(1285,9445854497302006636713),(1286,75264524470950088624341128),(1287,8560329690578685386887),(1288,463926291520200745),(1289,745534),(1290,35737282355232),(1291,9335052421375286984858),(1292,549703715050309776528460996743),(1293,46733808001044),(1294,8560158544446727987336),(1295,74357129229057803783684231),(1296,1044962120431878206),(1297,864795044452089920),(1298,5838979094),(1299,8892199939422498898056),(1300,4362567712),(1301,4026966036),(1302,62126769381408),(1304,68723839246368),(1305,8389361724),(1306,8389492796),(1307,15905824828),(1308,4362485798),(1309,108308070047826),(1310,486444291267928132),(1311,37222724788103240020365959704943403144),(1312,554661822473859659052858130574),(1313,1044961022799683748),(1314,74357940935341591244529842),(1315,414377898989232148),(1316,7674638256168252850309),(1317,1652879341253935148),(1318,77380587498728999716487330),(1319,9335178535360133824705),(1320,623995533130310267332200071364),(1321,623994324093810174514053849224),(1322,4026966052),(1324,1031444175261311141),(1325,139102919516319),(1326,9224371956933029675167),(1327,9335151507164830122189),(1328,60480052248614),(1329,4161183782),(1330,139100905914530),(1331,9335137985918171103391),(1332,68726724984891),(1333,9335151509363249086526),(1334,3689691126247949647876),(1335,155035032051733),(1337,8389492828),(1338,4362510374),(1339,13355376722),(1340,56630687875113),(1341,486444289657053225),(1342,9002880403865561612436),(1343,62129320009769),(1344,136903559659604),(1345,712774),(1346,29139205685253),(1347,4362510358),(1348,5839003701),(1349,22542136033297),(1350,9187541525778134745284),(1351,9445602261634255175839),(1352,116561185874004),(1353,9445818460256972636294),(1354,62128916791313),(1355,6510092336),(1356,130300517498972),(1357,604184865318429912086009036892),(1358,1787965337157812228),(1359,35736879628305),(1360,414377898519330836),(1361,9445602263833211363488),(1362,563003285440045109),(1363,7121298999747529801887),(1364,563017029805252677),(1365,81919790981188),(1366,53330676359185),(1367,9335083926778918805640),(1368,8117414171977224282252),(1369,5704687652),(1370,563000534983155732),(1371,1783483730447679532),(1372,563009333223923732),(1374,25389877416324768745963524),(1375,869298644079460514),(1376,103915996954786),(1377,9335097462319832473764),(1378,563000536661000252),(1379,47832312913940),(1380,77380587498732848476881044),(1381,7674638255618497020040),(1382,123314603060307073815945282),(1383,46732801359908),(1384,8117526762517664358547),(1385,8707709976289488437393),(1386,8389484636),(1387,7181492262),(1388,50583374045237),(1389,563017031214735452),(1390,68727060865116),(1391,454892702778163205),(1392,7674638263316085088398),(1393,963849490866184201),(1394,117660697501782),(1395,6510092348),(1396,35737349513248),(1398,8117553784115428581524),(1399,563017031214342189),(1401,106115557081250),(1402,8188207151),(1404,4612194980714644938793),(1405,9445818464106941358256),(1407,76473450268042321884119185),(1408,72845455265533977341075592),(1409,8188207207),(1410,1121523316177813670),(1411,8117414164280642797713),(1412,563009333827960868),(1413,2028451434957260068077355105665030),(1414,549493036447842323),(1415,73752887558569537844977832),(1416,218257487486980),(1417,33551491928950896100589612),(1418,12953329760),(1419,563003285574426644),(1420,62129320009798),(1421,62129655570480),(1422,67627549253702),(1423,2150190453584585937947240675246101),(1424,633898145016036472503902929055),(1425,563017031214735420),(1426,77380587593332631719485585),(1427,77378373745326614956466321),(1428,9445872513900345041084),(1429,9224227824150620029087),(1430,846777897163235461),(1431,8117414171977224282260),(1432,1135039063399170237),(1433,1080990368634101844),(1434,9076843046387410083975),(1435,1022420481855627428),(1436,1022418282630906004),(1437,1085494518957662374),(1438,14831853600),(1439,1031425481885761669),(1440,60480052568102),(1441,8117414159882596286597),(1442,56631627399206),(1443,37480611392548597437677612),(1444,12953329680),(1445,8781650092015765151889),(1446,7584178224),(1447,6494006103054195196039),(1448,1139516821281816738),(1449,74357830281905344760897734),(1450,74357498236005668642685062),(1451,125355601207437),(1452,9002857885867424759941),(1453,1747442840008957956),(1454,9150553421901131186296),(1455,508942496047636512),(1457,32039670540121858879045636),(1458,117660629770304),(1459,70126147096801536703266948),(1460,46733808074805),(1461,46730720731144),(1462,9224241334949502165151),(1463,136902083256384),(1464,68727060865084),(1465,869296994543485073),(1466,70126147029208501911461908),(1467,563012082607079492),(1468,9334975842585475760268),(1469,14026547232),(1470,16711680064),(1471,9298185950420471021628),(1472,981902380337037398),(1473,140754468692149),(1474,9335174032860353331369),(1475,123314603042287727034376258),(1476,136902083264576),(1477,8188182593),(1478,499771),(1479,7822234720708013883476),(1480,72845418439608621499465887),(1481,33539064479766),(1482,508967237811183693),(1483,508966136889974829),(1484,9224385468831423414426),(1485,8187682863),(1486,936845490254913669),(1487,32038895677780574549164076),(1488,60480052568105),(1489,53332421550148),(1490,5839044627),(1491,8228216242957416915008),(1492,436895898266763281),(1493,8892253978219376681096),(1494,9445854497302006735029),(1495,53332421550112),(1496,1085473625552068770),(1497,7932901679850289528979),(1498,118209647992979),(1499,53198897996225465208152199),(1500,62871780364728738858016908),(1501,1139547611097522360),(1502,490942942623146004),(1503,77379074744119415330734096),(1504,1098984424299995299),(1505,401455),(1506,77380587593330981445533858),(1507,81919321194564),(1508,626467786025566774630070681732),(1509,507923),(1510,1080983771162443888),(1511,1080994217999442092),(1512,47833453936662),(1513,9150589481488032718968),(1514,25389877416323669033009156),(1516,7859209291242790887558),(1518,307041169708493863709275947074),(1519,136353737015382),(1520,88521356869648),(1521,56631426072617),(1522,15100198979),(1523,562985690770808864),(1524,7010605009111549657230),(1525,8080520668986331005068),(1526,107),(1527,47832111587335),(1528,7674638256169192398983),(1529,74357498236005667501834374),(1531,8043699247229109936261),(1532,508966138433806377),(1533,6494033124651959435400),(1534,42540427933790804815601318963568910517),(1535,7584178256),(1536,4094124070),(1537,12027772588649064611918),(1538,9335137974922786513058),(1539,68725986992160),(1540,499956188252192790),(1541,901219),(1542,307042983687519092713074475052),(1543,463926293533294599),(1544,56628070391844),(1545,118210385576000),(1546,477901681466855204862901346459),(1547,277330608654923736974124138512),(1548,8892375587506359509128),(1549,56080931815428),(1550,13503521120645638897710),(1551,277330607695589446404865884176),(1553,1787965339305558020),(1554,138552894521428),(1555,3099395315889445421062),(1556,1031448573777354916),(1557,532539),(1558,8117490733720645304465),(1559,72845455265533977341075596),(1560,56629546983465),(1561,292768063793922070),(1562,5838635016),(1563,53198639737299335484866695),(1564,56631425687559),(1565,3099395315890183536646),(1566,117660630098006),(1567,56631627227183),(1568,46731995906053),(1569,59380540940324),(1570,262473817100029646078455365636),(1571,131957436063918),(1572,454917444138770437),(1573,56629009989679),(1574,59380405968901),(1575,56629211316271),(1576,56628204453895),(1577,59380540940356),(1578,1513271053555212304),(1579,55531578957860),(1580,20605184100368234123130393486312914948),(1581,982956430162043181591093911573),(1582,2150190453584585924434242635448324),(1583,56631426162767),(1584,463924644199129120),(1585,712723),(1586,88255311515560969450618884),(1587,14905203422929881440260),(1588,55531511914501),(1589,563017030878896181),(1590,8389533799),(1591,66800826099900788803485832),(1592,563012083211083824),(1593,712742),(1594,77380144830940816776732848),(1595,57430433512784046031290513),(1597,62128917282833),(1598,72846230123373860933148820),(1599,7010555477762455486575),(1600,76473782561666368001245357),(1602,73753367372096930460377261),(1603,9335174031760170688681),(1604,1139543212379906212),(1605,77378373745327715944513681),(1606,1121526065091354820),(1607,1121523316177084485),(1608,815243901531111464),(1609,7859128219301800099880),(1610,9445602261633315627153),(1611,1121527164602982497),(1612,712786),(1613,9445854496202428293304),(1614,8188207183),(1615,477902286077402023408285507729),(1616,463926290513526825),(1617,68725987041312),(1618,981897982155816976),(1619,712771),(1620,633901773675301922483341738146),(1621,9335178535360133562461),(1622,4362485782),(1623,32040223973969267557703701),(1624,4362567728),(1625,562979093835259945),(1626,62129319895062),(1627,53330676203540),(1628,62871263855894124295192712),(1630,47834460495904),(1631,981901280825409620),(1632,131957436039345),(1633,53332421533776),(1634,887308094182588581),(1635,1108018014988288207),(1636,62127776063527),(1637,1071984270166999255),(1638,7583981647),(1639,70125593703468927250366550),(1640,563003285440069692),(1641,1153060608667254977),(1642,6912761897),(1643,1062977070777933988),(1644,486444290797903913),(1645,712766),(1646,14647264289761727758386),(1647,2292162378722577750530310229311524),(1648,11878801468),(1649,9187347846801680384148),(1650,7382482966),(1651,67076786634805),(1652,7584145473),(1653,609139043437913678975786860679),(1654,74357129229057803179778183),(1655,9335137996365948010660),(1656,4612176961917619044372),(1657,139103590523025),(1658,77380144857964063808102545),(1659,7584096273),(1660,7674566190327676338225),(1661,46733271195701),(1662,1022438075987951764),(1663,6510190624),(1665,6510215185),(1666,130303201681506),(1667,62129319895081),(1668,7121298999747529801873),(1669,53329065574417),(1670,252559716987521837668862312452),(1671,67623992074276),(1672,262463237744553761983627837444),(1673,9335097462319832539309),(1674,8412679160296561352741),(1675,8892402627796626940069),(1677,1008926177124515936),(1678,127558851682326),(1679,14905446628855973748768),(1680,9445602264933595480209),(1681,117109263433768),(1682,3557154854),(1683,6912647215),(1684,454892702778335252),(1685,269902968640626434002379194434),(1686,9445800424966601416864),(1687,309517049787042102961597030453),(1688,13503521126143398363185),(1689,5838979122),(1690,5838979125),(1691,1139543212245614785),(1692,3726656680787848798228),(1693,105561505751093),(1694,26391030841361),(1695,454899300049461268),(1696,1564797),(1697,9999654948),(1698,1108016365720846502),(1699,32040297760945562395926534),(1700,1139543212245655728),(1701,901185),(1702,56629010014249),(1703,56628070391816),(1704,53332488618001),(1705,9003096605238199337156),(1706,46732801130504),(1708,68726725025851),(1709,309519165997544756919495245870),(1710,6912925737),(1711,1368151),(1712,1135026966690889852),(1713,126458132217952),(1714,50583239688245),(1715,10773132750418941878293),(1716,55531914371117),(1717,15089914069593136472110),(1718,262473513614020486333089488900),(1719,68726725238869),(1720,6912720937),(1721,486445391383273513),(1722,114905475416096),(1723,1643872141999194156),(1724,32038969451239472898433028),(1726,26391030702085),(1727,1787965338097451012),(1728,459414994304696340),(1729,68723436593188),(1730,4161232934),(1731,8188125263),(1732,62129655373895),(1733,16912310364),(1734,46732801286149),(1735,7583809583),(1736,59),(1737,76473561133181838197891236),(1738,59847953106111429574983815),(1740,119688268305299409180672066),(1741,1139543212245418148),(1742,77380587593330983257538729),(1743,9003096605238333579460),(1744,596755108134178589692453453983),(1745,7121289990347640266801),(1746,74961960997161203802169446),(1747,508966136890007593),(1748,14905446628856040955950),(1749,1035947774888738918),(1750,1080952431926181952),(1751,981897982156111924),(1752,1085493417432424617),(1753,77380587606848379209236642),(1754,981897982156013608),(1755,563000534983155748),(1756,9335137994714465509540),(1757,42041906573286160531337529889851080849),(1758,7637744768020833747080),(1759,562985691710447648),(1760,563012082606833700),(1761,1040457421158785193),(1762,53199193144132843315757192),(1763,17593662578695),(1764,1085469776657326242),(1765,783720904035393691),(1766,76472675441733133778714769),(1767,1103486374928408735),(1768,1139532215585603648),(1769,8744801638765108428936),(1770,8892375592454162030727),(1771,6641544024097335312436),(1773,626464157218722869561577955476),(1774,10847144917140509089798),(1775,139100570427539),(1776,1139548706112372898),(1777,77378373745326615426252959),(1778,1842018981268070406),(1779,1062975419295539364),(1780,67077793103919),(1781,62129655119919),(1783,10773348945741916471300),(1784,633898145016045481903791554720),(1786,7181320245),(1787,1044949476047913029),(1788,32947139582506186584784942),(1789,274855635860936928313903366196),(1790,1098979476296196160),(1791,508967238280781841),(1792,74357830281905344559308966),(1793,72846340749790159054110855),(1794,9150598493085333971064),(1795,1116971880478941217),(1796,614081130122143145027645145104),(1797,9335137994716478775460),(1798,9445872502353861918882),(1799,67077793480751),(1800,262470492295739762522475110406),(1801,508967238280519717),(1802,73751596254952032952402068),(1803,563003285440184340),(1804,5111771407403501709985382514794660),(1805,123709890871443),(1806,508966138433347621),(1807,67074370428967),(1808,62129655373872),(1809,74962182511230070920511590),(1810,68725986992193),(1811,9445818460806728515759),(1812,58337681387912967446872224),(1813,97314363261008),(1814,279808000481105357465559973932),(1815,2535563671855448907461402672087084),(1816,3726688205987186515988),(1817,9335156015163040694444),(1818,277331515939669825596911108140),(1819,1044949475913162761),(1820,8892375584756775329955),(1821,7584145449),(1822,495452590638096407),(1823,7583948862),(1824,77380587593330982384902306),(1825,9335016377178527531072),(1826,37480611406061045989883941),(1827,37480611406062145702838309),(1828,8117414157133750100108),(1829,1044961022799421573),(1830,633893309312758013987875209375),(1832,5192923329947298464132501670740128),(1833,549703714459914880380212297878),(1834,72241841050086833722220694),(1835,9445872506202152771757),(1836,53329065590801),(1837,633883637721679606424112726175),(1838,56630687735849),(1839,9445872508950931841197),(1840,117661972725812),(1841,8560226112736332939399),(1842,574473094822490829554969542788),(1843,4706083592785844875714312574918788),(1844,954843394345042007),(1845,619027450555899340452879679647),(1846,851279296895164548),(1848,42540367064263657467487033707833065631),(1849,6862963503626974257287),(1851,9335151509363719110844),(1853,1099005318040723589),(1854,136352395174008),(1855,136351858360373),(1856,136351857418281),(1857,12818505781),(1858,1139547061609234532),(1859,139102583545977),(1860,77380587593332631719747760),(1861,4169464099250867585028),(1862,55529364168745),(1863,14831853633),(1864,1013432526067851350),(1865,20605305834442053463912292776342470700),(1866,604186074354943536044875063464),(1867,1139544861982810300),(1868,7637672709877039988872),(1869,53331615809553),(1870,35736879530001),(1871,2150098845719558045365482201071620),(1872,981902380739707084),(1873,8892109854234201129096),(1874,47831507533831),(1875,70126147105802138955186309),(1876,508967235126427693),(1877,262474119257666047147430453287),(1878,238718270792957957),(1879,77380144826431169566670981),(1880,1783483729977917484),(1881,508967237945114662),(1882,876609),(1883,1153060608063275196),(1884,33551602663466231138934790),(1885,29139474219027),(1886,136903425523796),(1887,9445872510601273245915),(1888,7305658338148367868039),(1889,1153060608667197633),(1890,42540427918928269018182463084981125265),(1891,136353737015392),(1892,16107003952),(1893,139103053307988),(1894,77380144655278989490118816),(1895,5192923329948073348983536592634016),(1896,53332153065504),(1897,515041393876433066745964642444),(1898,4095636590559383044100),(1899,292763115857379348),(1900,32040260876468462656159764),(1902,626472622134718654160500687036),(1903,8117526762517664243845),(1904,127008962683044),(1905,274745968568901670),(1906,860289795288826018),(1907,1010196854899879905402200621122),(1908,8560329707623531487365),(1910,32038969482773466383122454),(1911,32989308690452),(1912,136354542321748),(1913,15571148887),(1914,15503532119),(1915,117110068740148),(1916,34730280319139297086324912641604313230),(1917,16711999575),(1918,62871780364733686727565457),(1920,5838880775),(1921,9003002017000365596820),(1922,6107619350),(1923,136347495694420),(1924,3557154857),(1925,1139533859148005463),(1926,32039744250525963392458772),(1927,8412679167448890220630),(1928,56628405936150),(1929,8412679160297299820596),(1930,53332152754193),(1931,127558852304982),(1932,1139528365549494324),(1934,463926289976598566),(1935,7382507542),(1937,15089733899766565249030),(1938,1139543212245418147),(1939,132506520821923),(1942,959346993972412502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290451f828f1b29 0xe4459849bd8132 0x28fe3728e84945f 0x1ad2153c2a704b1) (w 0x4a52bc6490c1a 0x38ba099c133082a 0xa7c12d4a718cce 0x1f5c15087ac9577)) (q (w 0x6ac63086e295d7 0x1e0e3c18ab68dc7 0x26c427e85351cc1 0x36ba578c6fb1363) (w 0x2bde3598afb0996 0x36bc04784d5185d 0x2bde57b81930cee 0x196226ac4d51d11))) (q (q (w 0x9e455d4afb88aa 0x2aee1ab86b50d66 0x159e6ad85670e3d 0x18d458d825f1885) (w 0xd96072836495fb 0x34f25b0c2f90fdd 0xebc5cf4bd78582 0x2bac6014bdb875a)) (q (w 0x27c09c818097eb 0x6642018af315ee 0x20d257bc87905d6 0x2bca57bcaf70316) (w 0x654610cb2105aa 0x26c446f4c79951e 0x320e3738c9a9363 0x17a42f580670ed1)))) (q (q (q (w 0x39607283028bd7 0x171a181c4cd18e9 0x10822e3c2d516a2 0x19246cf44218df2) (w 0x31d60c5812c8ed3 0x146a64dc18b0255 0x165442b4cbb81fa 0x155c01e851a9a03)) (q (w 0x18bc3258a7303c6 0x269c6cf85d111c2 0x16c42eb86f10b66 0x30a228dc5f50d02) (w 0x160c46949a783b6 0x136c6a888349a33 0x12ac2ce4d3d8956 0x13042b94d518aae))) (q (q (w 0x15ce23b8d5111a6 0x367a5edc3a917b5 0x19bc6bb4d518c96 0x186a6abcc0d0c86) (w 0x99c6ab8e3f0cd2 0x31426abc5bb0b7e 0x2d445e24c399872 0x1a4c39a4b518e9e)) (q (w 0x1b7466586d90e72 0x35ee35c8b8a9aef 0x365e2c985951b5d 0x3c626ecc18f0781) (w 0x37b657888df0a66 0x3c622e3c74f0b8d 0x37ce57888df0a5e 0x2a5c727c53311a5))))) (q (q (q (q (w 0x171c46482a51e32 0x39be57888df10f2 0x39bc6a4818d11a5 0x39e652d8dae9ceb) (w 0x12bc41a8cf310ae 0x16845e182b70912 0x23644658c2b19fe 0x2ebc4ed86811e32)) (q (w 0x39bc6a488d31cea 0x2bc446f8df3119e 0x36bc2b98ebe9ceb 0x2d4418186b51c4e) (w 0x39bc73a88c90e9e 0x1bac43c86470c16 0x39be343873896a3 0x128273ac5730e1e))) (q (q (w 0x168c2af8559121a 0x117c41a88d30316 0x122424d84c50982 0x23742d988cb1b5e) (w 0x14bc46784ab16a2 0x1c5c57888df1e32 0x297c36b8e6e9d0b 0x15cc3758e751d0a)) (q (w 0x197c22f890c9cdf 0x3c6452d88569ceb 0x3a14744caf111be 0x1282737ce6f08f2) (w 0x12e40c581ab175e 0x39d446e85b31196 0x2bc446f8f1916a2 0x4743e74e858e2e)))) (q (q (q (w 0x14ac2e585cd0236 0x1ce436786d70db2 0x1ac0954ebf8dd6 0xa940c180c90216) (w 0x18bc32a868d135a 0x66405083971d7e 0x237c78c88791b2e 0x20d473a885715e2)) (q (w 0x2d4446e84891d0a 0x233c4648ded11a6 0x2bc446f8f190a5e 0x4740fd4edb9cde) (w 0x60c3a28a490236 0x195434689ad054a 0x365c0508ebf0c5e 0x3b6c0c3839710ae))) (q (q (w 0x122473a8e85106a 0x39bc43c8daf0266 0x37b44698b5111ba 0x237c78c852f119e) (w 0x293a0fdc8c915e2 0x1bac3298a5f0dae 0x292474481fa9493 0x1b7c07341fb9192)) (q (w 0x2f2408d813501ba 0x21403d80ab16ce 0x1422524c4390102 0x1ae43858507195e) (w 0x167439f84b3095a 0x155c2d988d91cea 0x14bc4678b5111ba 0x7ec57888df1e32)))))) (q (q (q (q (q (w 0xc9a0fdc1fb1a32 0x32c01c85d30b56 0x215c45688d70332 0xa94160862f106a) (w 0xc9e456868f0d16 0x12b45758c0b1805 0x10dc21f83270966 0x37b44698e750876)) (q (w 0x7ec2fc861311ae 0x147446c88cb1192 0x1bac57888df1e32 0x1b8a0fdcb5111ba) (w 0x141a193cbaf1816 0x64c2ab8a491bee 0x3a146bd88351c1a 0x12242ca849b094e))) (q (q (w 0x17e42f7892d0536 0x1be420d845f0b62 0x1d7c42b832711ae 0x147443c88d91196) (w 0x23740fd818d0772 0x234c29788cf16a2 0x2bc446f8f190a66 0x237c5a88f191cea)) (q (w 0xa6c2f741fb95e2 0x1be420d85b10bf2 0x2302193c67b0cfa 0x233c2dd88ad07e6) (w 0x14bc66f861b0c0e 0x7ac35b870b0bda 0x232c4e78c2b13a2 0x19a432f88d511b2)))) (q (q (q (w 0x352c486841b0cce 0x7ec34083a91e32 0x2e7221bcaf111be 0x36ec09b810916e6) (w 0x23c2c484cf02ba 0x26b45b98ae08cf7 0x2840be8183026e 0x215c33d8daf098a)) (q (w 0x149c0c588350d0e 0x232434081fb10f2 0x13dc36586d9086e 0x237c78c84ef09ea) (w 0x3c64294818715e2 0x167c293caf111be 0x14646c8824a8a53 0x1964244825d0fc2))) (q (q (w 0x1a0446c88cb1b5e 0x15640fd81ab09ea 0x1ce478c84ef119e 0x14a42ab83970db2) (w 0x10dc46486cb0a4e 0x215a125caf111be 0x2a5441a8b490cf6 0x13dc36c868110f2)) (q (w 0x3c6427781fb072e 0x1b2c57888df0a4e 0x92e12584371192 0x234c3a886871651) (w 0x232436c86cb0496 0x2ebc371424b886e 0x1ed471d82c489df 0x1a3c664870d0f4e))))) (q (q (q (q (w 0x13bc2568d870316 0x2bf42ef8b9517ea 0x147446c88cb121a 0x14bc46784370d02) (w 0x234c46b85ad1e32 0x237c0fd88d51bda 0x4dc76944f795e2 0x1624047815d02de)) (q (w 0x20d40cc84cf0d0e 0x3c6443c8d9719ee 0x37b446984371192 0x36ba0b7caf111be) (w 0x373c0c0867b0142 0x2dcc4d68711026e 0x1a040fd887905be 0x14ac08d852f1192))) (q (q (w 0x92c27b86f902de 0x20d421b8687030e 0x37b44698a5b0316 0x215c57888df1e32) (w 0x149c3988b9c8a4f 0x61c0c5883514b6 0x46c0558ded11a6 0x1be40b7852b023a)) (q (w 0x3c6442b824b09ee 0x59a293caf111be 0x22c0b081570ae6 0x59c54a883482cf) (w 0x1ac0748687032a 0x2ac293812b024e 0x14ac085811d0236 0x10dc464885702de)))) (q (q (q (w 0x1be46f688d30496 0x2bc446f8f1909ee 0x237c78c84f70836 0x244243416795e2) (w 0x35a41e1416f87fe 0x156461580b7056e 0x1784144859f0b42 0x234c0c789af18c2)) (q (w 0x102c46c88cb0a66 0x235420d88d70b5a 0x233c233883503f6 0x237440388c90a5e) (w 0x21e452d813302ce 0x215c57888df1e32 0x18640f988ac8497 0x136c3a782eb0d66))) (q (q (w 0x197c2d685e10496 0x23544d7816711ba 0x106c46b840b03f6 0x10de57888df1e32) (w 0x13de26d861919e9 0x235c2058c311159 0x2bc446f8f190836 0x8c221bc4371192)) (q (w 0xba404286af1a0a 0x197c0f584370c32 0x16b420589af0bc2 0x237c78c841b11ae) (w 0x136c0fd88d515e2 0x92e0b388dd0496 0x2bc446f8e4f1e31 0xae46eb815c886f))))))) (q (q (q (q (q (q (w 0x2ab441a808f0326 0x2994724452786d2 0x64c15c8c2f1102 0x149c1968835011e) (w 0x133443c858902de 0x10dc0b388dd0c9a 0x35a2196c8ad10ae 0x8e61be8239183a)) (q (w 0x8e41e182ad056d 0x1eb460b87bd103a 0x8e62d08c2b0f52 0x2140478acb10ad) (w 0x8e4257883505d2 0x232c0c68baf0b42 0x2374266846711b2 0x3c6429788cf065a))) (q (q (w 0x2bc446f81fb11aa 0xab621b81670e2e 0xab61568e891b5d 0x23240b3880711b9) (w 0x237c78c8e79055a 0x3482156c85715e2 0x26b4735432d85d6 0x32a432786c70d9a)) (q (w 0x149e532874f0f82 0x149c46487670471 0x235443c88d91196 0xab4244816711ba) (w 0x7ec2cf855719fe 0x2a40c584370e2e 0x92c5a584a9106a 0x59c46e82ad0986)))) (q (q (q (w 0x2bdc67f40a9886e 0x1d3c3eb86190f5a 0x2e844648c03115a 0xe841d486b70e16) (w 0x19cc3a2873f11ae 0x236446580a90cbe 0x12240fd88d50a3a 0x3c640b388dd055a)) (q (w 0x215c21b8af111be 0x2bc446f8f191a02 0x17d421040a9855a 0x7ee322874282cf) (w 0xd2438f8dfb1381 0x8e638289851466 0x92e0798b630a0d 0x1f6a156c18d0471))) (q (q (w 0x32ea210c07d0832 0x10de378840109e6 0x170a09fc13f1765 0xab42cf450784ca) (w 0x14a62bb8a5c855b 0xf022b9cb110fc5 0x177e57385c384c2 0x634322c3a91dda)) (q (w 0x2dcc5798ab08cb3 0x303c688467385a6 0x3b9233dc5ad187e 0x2762371c35704de) (w 0x1cc654280f1004a 0x2fa215cc4cf0571 0x1f060c98b730762 0x7ec5c6828d1495))))) (q (q (q (q (w 0x22063828547130a 0x18fa460c02707ed 0x15a231fc76b1022 0x23ea2b4c56f088e) (w 0x22922b7c91f000a 0x26be0d8804b1912 0x22aa4e8c9fd1249 0x3c9c45249af935e)) (q (w 0x1bcc6424a498096 0x174420383e89497 0x209e055882694bb 0x29763798a5d03c2) (w 0x24fa542c04b1149 0x4044134aad93fa 0x27f445b4ab181f6 0x364a57bc8b51597))) (q (q (w 0x2502594c6f303be 0x1c1a5a8c93113fa 0x3542383c4e50aba 0x37e25b1c6f10802) (w 0x1c7c3918ba18692 0x31cc29082870d72 0x37725d9c11519b6 0x399a3d2c4130f4a)) (q (w 0x2f147578551082e 0x395a2a8ca930bfe 0x1aec51c46578cae 0xc8417f80aa9527) (w 0x2fa618e86f303c2 0x11941b986f510f1 0x191c305884888cb 0x12c45281b70362)))) (q (q (q (w 0x212608f83be836f 0x22961998ddd0669 0x2702125c24b0a19 0x602605c985051a) (w 0x12c2e44c1d826e 0x17267928a848097 0x321a4f2c6e513c9 0x17ec7744c318dca)) (q (w 0x321671c8a84987f 0x4fa4f7c6f513dd 0x1bac52f413f8602 0x6862c181a094bf) (w 0x2832643c1071d4d 0xec41c24a0d867e 0x2d4e2fa8b52870b 0x14a2181c60b0605))) (q (q (w 0x12c720452989e2 0x2f163a78bc4995f 0x32a2025c04b0281 0x1b9c18b41418e9e) (w 0x2aee3718aba862f 0x2e8231fc61f0c7d 0x1543d24ba18c3e 0x1fae3a787ea8f4b)) (q (w 0x2ff2339c19f0ce5 0x3ac75d4bfd8dd6 0x32ee3a78ece9953 0xaba619c3a71865) (w 0x127477c42af848a 0x4663798118893b 0x1da2157c2af056d 0xba477e42b787fa)))))) (q (q (q (q (q (w 0x332600988268ed3 0x28d267ac139026a 0x6f410b826304c2 0x28d41338a54837b) (w 0x1c142b34d0186ee 0x1c8a2b3c7a90ffa 0x1d4c5d647fd8ac2 0x4ac0888de49a0b)) (q (w 0x19442434d19825a 0x2d9447346518126 0x17e420285d096cb 0xd2e1a58b929a43) (w 0x1be42d885f9137d 0xae604782b8937f 0x2bcc5c9c08d02b9 0x4a26a8c3b3135a))) (q (q (w 0x24a26bdc07301e6 0x25926c9c9fd000a 0x27f44948d930a72 0x27026cbc5331272) (w 0xce42174daf891a 0x55c3718180885f 0x22d26ddc0dd026a 0x276a6ebc8c7000a)) (q (w 0x250a161c1890586 0x4e45cc4ddd8a5a 0x27f429b89329733 0x37de0c5884e9bdb) (w 0x2a0c6fcc5db138d 0x38e66398dfb822a 0xce411a8a1d019d 0x28760468ea2819f)))) (q (q (q (w 0x55a520c0651481 0x4ee05e8b730276 0x22ac5ec85770399 0x1ca42954bd98802) (w 0x13d627a86f90b26 0x35841fe84cd0881 0x2fcc02d887109ea 0x16c44df81670df2)) (q (w 0x3906779894289eb 0x15dc01a44f589ea 0x2f640f1803d1c93 0x2d8c15b8d6109e2) (w 0x27f449986f11dc2 0x106c20b841f1286 0x374c2e544f589ea 0x1b2c1914bd987fa))) (q (q (w 0x29c3988e9e8647 0x35866c88b468d97 0x374e5a3834d0e85 0x196408886cb04c2) (w 0x2f2c4ed8bc3014e 0x26140c68ae70752 0x274c6e94e578752 0x196408886cb04c2)) (q (w 0x2f2c4ed8bc3014e 0x218232ccae70752 0x258409646cb832e 0x121432e4961824e) (w 0x35a451a427b84f6 0x156c11c44858c7a 0x2b9e67b88348473 0x17e42d886f11d29))))) (q (q (q (q (w 0x31c434688d50c5e 0x3e446d4dd3854a 0x1a445c3876f0f0e 0x23643188445042a) (w 0x35f43b740f99196 0x166c5c38ea512c2 0x356c1568c630d22 0x374c33486670472)) (q (w 0x2b9c17288ad1cc2 0xee446588d9068e 0x26c478c88e111a2 0x35f45ea4215854a) (w 0x27f46858113021e 0x2dcc45688351cb2 0x232c43c821513ae 0x280a087c2a511a2))) (q (q (w 0x2a447042158e0a 0x21e63d48b5a8f0f 0x156c4d8cef7119d 0x37ac45489eb1c5e) (w 0x356464e8add1b4e 0x232c46c8705042a 0x85615f87870c62 0x13f473085611c9d)) (q (w 0x31c424686909153 0x2e7c3de82ab0f52 0x1c940df870906f2 0x35bc4548b0915b6) (w 0x18c446588d910fe 0x336a384c787042a 0x234446c8b9f0692 0x362428f48a98a5e)))) (q (q (q (w 0x29a459189eb0d72 0xad428185631152 0x111446588d90556 0x14bc46887870c62) (w 0x85610a8709119e 0x234410a8c6301f1 0x1e1c38488cf0a5e 0x3e438489b081f3)) (q (w 0x8562ab8a7281f3 0x162a198c2e30661 0x28d2281c45508ba 0x2e84391458b9136) (w 0x3202384c70514e6 0x20465c47878dd6 0x43c0f1883510ae 0x234c13b84791232))) (q (q (w 0x172c52881b90072 0x22b42008ee10a6e 0x1bc446e85b11e32 0x43e57888df1cc2) (w 0x270223cc6cd0e71 0x11b438f4857921a 0x398244dc5630b3a 0x1d3c6f848a98a3a)) (q (w 0xbac26d8bf091bf 0x158446c82ac921b 0x234c05488e1119e 0x9c017821c9363) (w 0x35744a589b6843b 0x275e4e08c0b1506 0x275a534c1f31e39 0x226c46588d901f2)))))))) (q (q (q (q (q (q (q (w 0x3e6382852f11a2 0x361c270851b11ad 0x14bc468870512ae 0x18b40de876e8a37) (w 0x14644db845303e6 0x302c46588dd0a36 0x226c4c28c631382 0x3e446a84010e0a)) (q (w 0x14bc46889d30472 0x43a0dec8ad11b2 0x6f434088570bf2 0x8e446480f911aa) (w 0x2364456852f13a6 0x37cc47089b111a6 0x3bcc46840f99362 0x3e430c810f8a5e))) (q (q (w 0x8e66fd899e837b 0x23440de8e3911ad 0x181c08741bd8a5e 0x2a447081bd10ae) (w 0x6f6454810f81f2 0x15841d483af0e11 0xb9c69e86ae8a37 0x18b607c88d31192)) (q (w 0x1a0456e8e7511a9 0x20d2384c0a911c2 0x1ab427b82a51bb2 0x186431683b90eb6) (w 0x29cc317870911ba 0x234428d89cd0cbe 0x43c4678561037a 0x2bc407c80a911c2)))) (q (q (q (w 0x2e5c51a40a991a6 0x26fa07ccd5b0a32 0x14dc054410f83d6 0x27f429988d0837b) (w 0x2a605481bd119e 0xd520dec05b0415 0xd56345868f04c6 0x146e1c8874b07ad)) (q (w 0x1d4c1eb838107b5 0x171c5878bb08703 0x18b617383910dde 0x353a2e3c5c71a91) (w 0x1ab615282eb15c6 0x6b22e3c88d0b8d 0x248a0d6c6ed035e 0x29ec1f881ad159e))) (q (q (w 0x3a42c184690c5e 0x171c49b8d151a52 0x21822e3c2f3116e 0x223439b864f135a) (w 0x171c1cb82e707b2 0x26840888c448e13 0x3d449d8aa10396 0x12c4f848358912)) (q (w 0x15fc7508835126e 0x248c38485570ae2 0xe5c17383d90742 0xecc43047098b8e) (w 0x1bb42bd8141106b 0x171c17383d90e12 0xe6a2bdc88d072e 0xf642c1888d106a))))) (q (q (q (q (w 0x1544750439b8722 0x95c49c85710afe 0x135c1cd8bb10d5a 0x222c45b8391111a) (w 0x11bc55442578a6e 0x1471c89668737 0x154629b895089af 0x22ac37a81051c29)) (q (w 0x11640114571800a 0x318c1d080551a1a 0x247c512852518e6 0x4542eb8339041a) (w 0x142b8827f059a 0x1bd453e427f89ae 0x26b44384459820a 0x254418e872b03be))) (q (q (w 0x14741c7852d020a 0x34cc4a144d79156 0x116417883a109ae 0x43462e4459918e) (w 0x25dc48c884e89af 0x22ac1e98bb116e6 0x67c545884e8a5b 0xbf40dc852d030e)) (q (w 0xe3c0828321063a 0x11642978943022a 0x21e222cc8c70dea 0x351c5d2452d805a) (w 0x17d42f64007800e 0x7ac0f9865f12ce 0x2a0c63989c70816 0x17d45254571822a)))) (q (q (q (w 0x27f449345c78b62 0x371241ac0050e13 0x39a42bcaf30ce6 0x96c40784f106b2) (w 0x28404f80990ff2 0x96a1acc89502f6 0x27c3fc852906b6 0x23444a80a102ea)) (q (w 0x357c1514175811e 0x2bcc1c1835b96e6 0x14a644a88f311da 0x14a2454c18d0785) (w 0x14a641a895d105e 0x5d4294853b12b5 0x234045814f06b2 0x5d604781450326))) (q (q (w 0x14a62c685910ff1 0x22b608e811b101d 0x64c1ac8175126e 0x53c045808f011a) (w 0x164c3fc4175828a 0x274c4ae43598b2a 0x137429b89449193 0xe844d688ed06d2)) (q (w 0x5d6046889502ea 0x1a405fc0bf0951 0x60c2118297053e 0x203c09c811d0032) (w 0x22c0c98ad102b6 0x23c1ac809f02ea 0x51c456817c8847 0x23c0c983590846)))))) (q (q (q (q (q (w 0x23220a3c09f0116 0xa9463f44238b0e 0x322456ca971a96 0x2512149c4c90526) (w 0x1640318293115a 0x2b44407801902d2 0x5d40c9809f0846 0x5a609c808f0116)) (q (w 0x32202ec05d017d 0xa4402e8069092e 0x5a40c18297053e 0x56c40781390032) (w 0x23c0c9842315a2 0x2fe04f81750116 0xa8a0b4c57715d9 0x5ac4de80bd00b6))) (q (q (w 0x56a0b5c09f02e2 0x51c0b581718846 0x5a43fc84a30a52 0x2fc047819302ea) (w 0x203c2118ad0817f 0x5d40458193017e 0x96c09b8170817f 0x5d40468895017e)) (q (w 0x17cc4a940bf8326 0x51e45d82071aba 0x2140a3416b85ca 0x94c49b816b0192) (w 0x357445d414786ce 0x3242f982e512a6 0x5ec0a3805900c6 0x64c09b86d506ce)))) (q (q (q (w 0xd6c12d4147926e 0x126424f8937028e 0x1fe405083590946 0x23c0c9817502d2) (w 0x23405f88ed135a 0x12740644147912a 0x5ae407805900c6 0x6040c18b73026a)) (q (w 0x23b44d68147183a 0x5a43fc80a1017e 0x23c0468193112a 0x257205fc1750116) (w 0x1a5c0d4897d105e 0x51e24c87f90a9a 0x4bc45d833f0eb1 0x5c644a81a91aba))) (q (q (w 0x1d4c35382310685 0xd9c2f9895302e2 0xa8c12d8dcf0daa 0x3141ec83d3028e) (w 0x7a40a88175112a 0x18c0328059011a 0x2a42948a8711da 0x24dc0bd810b020a)) (q (w 0x203c04c818106b2 0x50c0c9808b01fa 0x22ea02cc08f017e 0x2dcc17283471e1a) (w 0x24dc54388ed00b2 0x6040bd83590216 0x64c483889512aa 0x2a40a180e9011e))))) (q (q (q (q (w 0x3f44078099020a 0x268202cc08b017e 0x50c0c9817d0216 0x203c04c81050152) (w 0xe8404580bf01fa 0x2a2449b406380b2 0x26b4476806306b2 0x2fc08280a900b2)) (q (w 0x166047808d112a 0x64c0a28c7715e5 0x1964fe893680c7 0x249c04780bf86b2) (w 0x5ac3fc414580b2 0x60c09c813516e6 0x23c0c98181183a 0x2344d681450116))) (q (q (w 0xc045954147912a 0x96c579880f0e26 0x28404f80990ff2 0x23444a89ad028e) (w 0x2caa0a3c08b011e 0x1c4c09e830102aa 0x2643fc825b101e 0x23444a80a1013e)) (q (w 0x4f60a2808b011e 0x203c08e8987126d 0x6040c181350216 0x249c0458193027a) (w 0x19209ec14500b2 0x125c034816b823a 0xa5c148805d0192 0x17644a825b076a)))) (q (q (q (w 0x174129816b06bd 0x24dc02c870880bb 0x1fe409c817d023a 0x249c047819300ba) (w 0x4f40a3814500b2 0x46c032405d811a 0x174407813502fa 0x22c02c89270326)) (q (w 0x5442aa4059828a 0x13e41b0835d01ce 0x5b43fc825b101e 0x5cc050809f0132) (w 0x22c0a2813d00b2 0x16644a808d011e 0x15e44a28aa512b9 0xd5c1b0815d1732))) (q (q (w 0x22544d6825b11da 0x5e404f80590326 0x6e454c827c80bb 0x23b416f87051566) (w 0x54c4ae8945154a 0x1642ab85791c36 0x3f449380fb0152 0x285c4c2895c80cb)) (q (w 0x4d43fc805d00ca 0x37c0bc80a10742 0x3ec05480fd124e 0x9e421c848680bb) (w 0x1b8c1ab80cb04b6 0x19670d84d302ba 0x32c13e808503cd 0x2bcc5b984770902))))))) (q (q (q (q (q (q (w 0x23b44d683b11aa2 0x1640c98895154a 0x29945bc40698152 0x1944a2806912ba) (w 0x3f407d892700ba 0x4d402c8193112a 0x257202ec09f0142 0xda453285571466)) (q (w 0x27c02e815702b2 0x4d402c8193112a 0x11dc24c87f880bb 0x564371854b018e) (w 0x5f2032c89502ae 0x2fe4938193017e 0x31c4ae829100d1 0x160423b8589128a))) (q (q (w 0x249c0c98059017e 0x2fe0c6812c80d3 0x2fc4a284d30a51 0x23b406080c700d6) (w 0x1a40ae8d510dc6 0x19407480fd01f6 0x64c44a805d02fa 0x386a02ec13500b2)) (q (w 0xecc57940658992 0x1a426e88ec80d3 0xda40638065128a 0x36c0708dbb02b2) (w 0xe8402e817302ee 0x4d402c8193112a 0xea41b484dc80bb 0x2842c8818080cb)))) (q (q (q (w 0x56403289451c36 0x4d402c819301b6 0x299446440bf80ba 0x225405f817b013e) (w 0x2fe02e81350326 0x5642a584770ff1 0x5ec06380db0932 0x2bcc04f82d30302)) (q (w 0x64c44a80bf11da 0x2fe02e813500b2 0x264406fcdaf0b39 0x1bfc3ac8ab90d02) (w 0x2ad41bb850909ca 0x241c4aa83d307b2 0x2a9447687f908ce 0x1462073c95d128a))) (q (q (w 0x139409ec98b199a 0x2ad41bb890712aa 0x39c17589590a12 0x25144ae8aa511da) (w 0x249c70d84670b12 0x3a407e80a10ff2 0x5ec2ab854b0152 0x5744d2815702fe)) (q (w 0x4d402e80bf01c2 0xae202cc0590326 0x26b460e405d8326 0x2c0a05fcb7305be) (w 0xbec5b040e1963a 0x14e4ab805281cf 0x2a20a2cc21151d 0x27f44994147871e))))) (q (q (q (q (w 0x5ae4c281539286 0x5c61c8862d07b9 0x5c41c083a102d5 0x14d429d833b0ea6) (w 0x5d6374833b1782 0x24ba0bbc5351559 0x5de0bb817d8a76 0x307a0bac0a902ea)) (q (w 0x31a4622427980ea 0x14d449f42918ac2 0x283414b82728527 0xd5c55d843d144e) (w 0xb9c64283db07ba 0x9ce30a8753067e 0x2ada14bc0f50bc9 0x24e40f98d271846))) (q (q (w 0x1b9c3828a9b0b62 0xdbc0dc8d150382 0x18545158ab31966 0x22dc49d856101ea) (w 0x29c4fe82f304e6 0x2f1468a8ab285f7 0x54c1cb89fd111a 0x24a217dc27305f6)) (q (w 0x4544cf8ef303e6 0x185417d88b51246 0x5d40bb853b04e6 0x3c24600827885f7) (w 0x3a3410c861f04c6 0x7cc0e18d731942 0x1b343638e7084f3 0xbee29a82fa86af)))) (q (q (q (w 0x26b41d9864b0f95 0x3343b24359878e 0x24345ce87911076 0x21040c882eb09b6) (w 0x32f446d812900ea 0x45407a88631af6 0x14d429d8935124a 0x9cc053853d1172)) (q (w 0x5d40bb82fb0772 0x2b944fe8a90819b 0x33606685350a76 0x17544ec81210431) (w 0x3c441d6810d0222 0x230c090c1f314c6 0x5d64b1891712d2 0x13942b28b131381))) (q (q (w 0x40178b0b0a1a 0x2adc3cd8def0006 0x3d4559899506de 0x5de1798d271a02) (w 0x38e4139c52f127d 0x317427386c285f7 0x5dc56f836f0b5a 0xbec49780f5132a)) (q (w 0x25dc68087051a4e 0x258c179891712d2 0x2e343134177841a 0x25a41dc8d2705f7) (w 0x265455982650e2e 0xd761d78c4a86b7 0x24bc2978005127d 0xd7a1b0cab306bf)))))) (q (q (q (q (q (w 0x9cc599435f932a 0xd243e3835b1a6a 0x1c5c4b483b91c8a 0xd84179896306ba) (w 0x1cc4588435b86be 0xd6e1ad89748703 0x141c8c9fd125d 0x5d41ad81768763)) (q (w 0x379c4ac4175819a 0x18bc28683f10b72 0x15844ec8ab90372 0x70c466417792ee) (w 0x14dc1c8893e86b7 0xa1c72243b58a66 0xf7619a83330696 0x2c443df8d9106f5))) (q (q (w 0xbcc285802f07ba 0x262a211c2650612 0x24bc2118d910fe6 0xd841af893f0a5e) (w 0x245c4b4871700de 0x1754461435f860a 0xa5c0bb8ab306de 0x24fc297892f01ea)) (q (w 0x25a408a810d0222 0x24fa0bbc977122e 0x181c4518ef30e5a 0x36b418283d70686) (w 0xe8419a81eb10da 0xee41af81770666 0x1f921b0c97505e6 0x156c3b687191e02)))) (q (q (q (w 0x3ac0788c5b039e 0x28ac52a8723146a 0x1e6c1b08369132a 0xa1c1d687af156e) (w 0x34040bb83350666 0xd7c4bb87590e0a 0xee40ba83b5129a 0x3344ba891712d2)) (q (w 0x11c43e8417585e6 0xbc2dc87d082ef 0xa1e4ec8ab90a1a 0x27aa1afc1f71a49) (w 0x36f21b0c35d1b0e 0x2dcc5e6809900f6 0x2b4409b808f104e 0x5a40ad81611dbe))) (q (q (w 0x6645428557071e 0x25a41dc8bb28847 0x212c0548423127e 0x25dc556892f02ea) (w 0x3344ba893f0762 0x3c544e488c28763 0x5d40548a850762 0x21b41da894d127e)) (q (w 0x24bc0ba80a9020a 0xae442543b1955a 0x108e24484af0032 0x108c60b8f231355) (w 0x1564022891712d2 0x25dc52d85a10abe 0x4b4086859f0ac2 0x27744d64487824e))))) (q (q (q (q (w 0x121c0c5884b085e 0x2a144e480e91562 0x24bc1dc8dad071e 0x2a41da894d0a5e) (w 0x5ea217c3b102ea 0x3040a881431aa2 0x212c03d80990f82 0x3a45588d0b023a)) (q (w 0x164c0c14143950a 0x23426289ad0032 0xae43e080c10192 0x54608e807b0132) (w 0x10140f080810085 0x2ed45428151104e 0x34840e88962890f 0x16cc0f083250dbe))) (q (q (w 0x92a0e8c0a90de6 0x12d42118a6d1356 0x1f8a211c91712d2 0x12d425784230a82) (w 0x1e740e888270b42 0x3464076889f1622 0x342c72c8c410a02 0x121c425818b00ea)) (q (w 0x230c39585b30286 0xe3c6d68bb5085e 0x25a41dc852f125e 0x25340ba80a9122e) (w 0x21b41d8851d076a 0x204045885681db 0x5fc252817a8287 0x74617b8b0c82eb)))) (q (q (q (w 0x223217bc0f51541 0x3c5a1d8c88913fa 0x27f449443b58bfe 0xda451b44239272) (w 0xe261c480a8885f 0xc4224bc66f1381 0x12661bb8a3504ce 0xb545d88af3165d)) (q (w 0x9fc22c449d832a 0xd213fc94302a6 0x27f442f44598aae 0x364c49c44a590c2) (w 0x1376785893489a7 0x2302273c835126d 0x13e6621826908e2 0x1d52294c471184d))) (q (q (w 0x10a45f945418ac6 0x9dc00a8a8d0a9b 0x1bdc01e81e30212 0x19f22aac5f70b62) (w 0x129c57045818ea6 0x17961248c470cfa 0x370a316c74b1759 0x33ea33ec5b10d46)) (q (w 0x36a468f46a386d6 0x14d40a946a7942a 0x25dc552892e8d9b 0x1bfe29e89348dc7) (w 0x2aa384c9fd1269 0x27aa38ccedf15a2 0xdd43d8475595ea 0x1efe07688f48f23))))))))) (q (q (q (q (q (q (q (q (w 0x2a23e8c76f048d 0x162465f472b8e56 0x4045c747f38af2 0x1dc63b889ea8ff3) (w 0x20d637b85fd1a09 0x165e25185a50b2d 0xbfe17f80ff0649 0x169610082cd045d)) (q (w 0x2492425c3711c59 0x323c39248578e12 0xbcc3ba4725958a 0x29c1bb88b28eeb) (w 0x1d2c5d6806e912b 0xcec44348a38dee 0x57c0b048878e96 0x3bc07b889482bf))) (q (q (w 0x21460098850912b 0x22b600e80191991 0x282a459c7051715 0x17dc05486f70cfa) (w 0x14046208d108cfb 0x29c1958a151796 0x14d438448c18752 0x2a2464cebd0a7a)) (q (w 0x14ec46448cb9582 0x3fc10188269193 0x2a1470a8363020e 0x2a142d28abf166e) (w 0x311c22a8e64820f 0x1b7c59a80ce86c7 0x338c4138253059a 0xe3c08289ed1c2a)))) (q (q (q (w 0x181408381d7150a 0x1bdc374833b106a 0x41e00c8850819f 0x17f429a8ef31245) (w 0x3c3a0bec53b02fa 0x169646480a90a6a 0x171c5fe86751bc1 0x16942d88c97135e)) (q (w 0x17f45dd8747067a 0x2a438b89fd0526 0x22ca41ac17d1192 0x20d43668c970cbe) (w 0x20d6464817d09fa 0x260c4f686991051 0xcf45058a2906d2 0x1bdc14988351e1e))) (q (q (w 0x23240c680a90dd2 0x5f2149c5350c06 0x3bca0bec29313fa 0x14d447488f50bfa) (w 0x16020bec0cd02fa 0x107c2f682cd06c6 0x2ac101867100fa 0xe3c4f680cf1306)) (q (w 0xcf40be86810dd2 0x181437b80a91416 0x282c46485990eba 0x19f430286f70152) (w 0x33e0be86810e2e 0x35fa149c5351275 0x29c2808c411bca 0x160629a88b686c7))))) (q (q (q (q (w 0x1ebc1bc83a7054d 0x1142a642a78f86 0xe9e2148b0486f3 0xa9c1a3825b0536) (w 0x77c2868379113e 0x18e464685cd07e2 0x1ba405386f70c5e 0x16c43408a850152)) (q (w 0x16041498c970bee 0x3bec06785a50e4a 0x33e53988c902fa 0xa4e29d85351245) (w 0x3bec1498561019d 0x17dc2d240cf9192 0x1ee447442a78c0a 0x1bdc05482a70c5a))) (q (q (w 0x33c27e86cd13fa 0x24ca153c8c90a6a 0x180c45143798a76 0xa4c1bc87b91366) (w 0x33c46486fb054e 0x1d2c6418886854f 0x155c054833b1862 0x2d44d94379854e)) (q (w 0x352a2a6c11513fa 0x14d464b88e90cbe 0x232437d854d0b4a 0x10e46e1437986f2) (w 0x2bec39c443990ee 0x17bc2f686d71982 0x1e2c338841f03a6 0x377c4c188270406)))) (q (q (q (w 0x1a0437486f7073a 0x10e4153855702fa 0xde40548605067a 0xa9e29d86cc82fb) (w 0x1bfa067c0cf02fa 0x5f6067830500de 0x10a44c781b91565 0xde614986f7125a)) (q (w 0x1bc0be8c970946 0xc1429a86030b62 0x1d1c0714439819e 0x2e04387854b0872) (w 0x5f464b806f0946 0x14d430185b114be 0xe9a21cc0cf060a 0x191c6448c8d043e))) (q (q (w 0x33c1828bbb0862 0x16c40378378874f 0x33c18283a70c06 0x21841d0818486f3) (w 0xd941798a63066a 0x2b3c0dc8ac304b6 0x129c33c8b0503d6 0x325c21c8379082e)) (q (w 0x1b9417986f70b62 0x1bc44682930a76 0xc1429a860302fa 0xa044ed4185819e) (w 0x28e45e581111a1a 0x23a40c683a9150e 0x34a456f8d151862 0xbcc05385d7159e)))))) (q (q (q (q (q (w 0xc14037893701ea 0x14d40be8185019e 0x33c182806f0526 0x15e42c488ac82fb) (w 0xa065528922830b 0x385a1b2c0cd1365 0x14f449a892301ea 0x5f415385350a76)) (q (w 0xe9e64c8379819e 0x2a944748adb0199 0x33c49a89230ac2 0xa9c29a853b0a7a) (w 0x3bcc1d386b902fa 0x20bc64b43a78c06 0x330220bc925124e 0x42406d83d302ea))) (q (q (w 0x218424189ad182a 0x2a6c572836903aa 0x33419f8681052e 0x16c473d86b911d2) (w 0x325c2b08aa50dce 0x248c49b88b706f2 0xc1477d8f17126a 0x14ec29e8603019e)) (q (w 0xe9c0be82a70a6a 0x1554072815681b7 0x2b9454d88610072 0x180c18286f70e0a) (w 0x1b9c2b080db041a 0xda41d389370b62 0x24d455288e9052e 0x33c0be82a70a7a)))) (q (q (q (w 0x27f429a853b1246 0xa9c29d853d082e 0x51201cc3a702fa 0x2faa067c1950ea6) (w 0x316c55b40db832a 0xbcc0538cb31456 0x51619e80a881cb 0x206a0bac30709fd)) (q (w 0xc3a0bec11b023a 0x2fd2183c30d07ba 0x16b46c38add0ac6 0x1a2219ec6610e0a) (w 0x38cc39a437983e6 0xcec05443a78e6e 0x105e63688bc8677 0x22d2218c55719a5))) (q (q (w 0x10e62c0853b13fa 0x2a2241c38f16d9 0x13fe1b4838f132a 0xa622a5cb590151) (w 0x1b1c0d7454d8956 0x27f429b88b4835f 0x160629988b70aab 0x19dc06e813f04b5)) (q (w 0x2845a5829915c2 0x21d40c5883305d6 0x105426185811172 0x22c471c89b681bb) (w 0x2704382889b117e 0x23144fe8dd71816 0x167a09fc8190872 0x22dc2ca819501ba))))) (q (q (q (q (w 0x21543408489027e 0x31e206ec5811172 0x158446388fd0686 0xee443a852f116a) (w 0x122409f88b70872 0x215434085811172 0xb545c8434381ba 0x23f42938aa30766)) (q (w 0x15841c788c7032a 0x155c1a1852f116a 0x215409f88b701ba 0x22e434083b910ea) (w 0x280206ec4890b02 0x296c6da43438bfe 0x23f4218864d071f 0x142220ac6810772))) (q (q (w 0x267420a859f023e 0x26143a1898b118e 0x160445c885501ba 0xf6c60283d6882b) (w 0xe3e403838e87b7 0x13943838a6f1c2d 0x9ac3d789eb0f1a 0x29cc3fe889b171a)) (q (w 0x1cf41c788c70ac2 0x37445f88b1082a 0x19ac2c088b910aa 0x2f6c4c244158cda) (w 0x10c407a82868863 0x1c143fe8681117e 0x1584539863d10fe 0xe3c46385811172)))) (q (q (q (w 0x117c45d80dd10aa 0x105632f8415117a 0x10541c789c1118d 0xe3e565885501ba) (w 0x302c44d8b8d13d5 0x1c8c13588bf1162 0x261220ac7050e3e 0x105445c44318a32)) (q (w 0x62c62a44158b02 0x2e3414687a70fda 0x284c4e0859f0b3a 0x1c8c1358681117e) (w 0x1c142c088b90e3e 0x169406f84148b4b 0xa6206fc5811172 0x13340c5883305d6))) (q (q (w 0x105642a85811172 0x20340c5890d1065 0x10546da81690206 0x3742c088b915a2) (w 0x21540ca838f116a 0x136c0c5883281bb 0x1c8416a862f0d5e 0x17fc06e836915e6)) (q (w 0x35c4e088bd0cbe 0x155c38288751b0e 0x3762c088b901be 0x374297813f116d) (w 0x22d42c088b90d02 0x14bc45b40dd871e 0x22d409fcdd701bf 0x10e4462838f01ba))))))) (q (q (q (q (q (q (w 0x3c1402a8eb881bb 0x2a0c4e08c6d1136 0x22fc45b811518e6 0x14bc38280dd1186) (w 0x14cc45c44159a46 0x231420a813e8b03 0x2b3a09fc4fd0872 0x3d435f86bd1c62)) (q (w 0x18d470985bc882b 0x17de09f88b48b4b 0x1a0c2ce85590a31 0x22c43a1873f0cce) (w 0x17f631a8633117e 0x1c34385873d1aad 0x4d4048880c8c07 0x1db4022885519ea))) (q (q (w 0x2f0c4f587af0912 0x5840ad86030d1e 0x16e40e580e901de 0x22fc458830b061a) (w 0x1aec31a86330d02 0x17f41cb870d0e16 0x61c2ce8557118e 0x2f0c34740918b42)) (q (w 0x24431380ef8cd2 0x1c3431a83b9117e 0xdec39d40918bfa 0x1c340488b870f8a) (w 0x22c42fe86bb0e16 0x24631a83b9117e 0x231c04884691171 0x24631885f70c5e)))) (q (q (q (w 0x22f406e80e11185 0x106c57b44698816 0x952234c469027e 0x27f46eb458b8b16) (w 0x2e1c25c87788bef 0x12042798f028bfb 0x25ec2e5880d1926 0x16c42008e4b14a2)) (q (w 0x3702301c6f50bf2 0x31340968c3b0056 0x11143f18007153a 0x343c63540078c62) (w 0x6e4054862f06e6 0x1bc477086030b96 0x22ec2fc85b10802 0x20cc4fe88b5000e))) (q (q (w 0x63425984b9095a 0x1a0438b88bf1162 0x22ba003c5d70956 0x2a2222c13f031a) (w 0x23cc4574105820a 0x25c4002892a8c07 0x18b63a78e5e8c0b 0x24a231ec5ff1de5)) (q (w 0x337a338c9fd1c72 0xbe433ece8b038a 0xebc33e46898d7e 0x364402a86bd199a) (w 0x336c4cf8c63138e 0x1a6678285250a42 0x27f408a88fb124e 0x1b9e2fc8ef28d9b))))) (q (q (q (q (w 0x19c44fe88b50d9a 0x1b3431e892e8d9b 0x19c64fe86711dea 0x5b46a846cd800a) (w 0xb7e4d682df15c2 0x2a21ccc3990151 0x74c05441dd83ba 0xc7e18f80a883a7)) (q (w 0x2a2374c9810151 0xc9405443218642 0xc7618e80a8864b 0x2a237bc9a50151) (w 0xc1408446ff9306 0x1c1e4c980a88213 0x2a2080c1010151 0x3fc05440fb81f6))) (q (q (w 0xc6618c80a881ff 0x2a2377c6ef0151 0x1bcc05446f58dea 0xce619c80a88de7) (w 0x2a20ebc1d70151 0xbf405443138626 0xe1e1c380a885fb 0x2a20ecc1d90151)) (q (w 0x78405441df83be 0xd06182834083c3 0x79a0f1c30503c5 0xc140f441e7860a) (w 0xc6e18d80a883d3 0x2a21cec39d0151 0x27e4054470d9412 0x1d4e50580a88e4b)))) (q (q (q (w 0x2a23aeca230151 0x22140544779965a 0x1f0e59b80a88f17 0x2a23f6cb390151) (w 0xd440544835976a 0x214656480a886a3 0x2a243bcbbf0151 0x3244054438d871a)) (q (w 0x107620e80a8910b 0x2a2443c9f30151 0x2cfc054487390e6 0x223e182888e9147) (w 0x2a2459c30516cd 0x10405448c99706 0x23361828cc48083 0x2a2467c93d0151))) (q (q (w 0x370c054406180c2 0x234e63e80a891a3 0x2a2445c88b0151 0x275405448d59bfa) (w 0x23664e480a891af 0x2a246dc9ed0151 0xc145e4447d88fa 0x238668980a891bb)) (q (w 0x2a247ecddf0151 0xc1403749079c96 0x245e52680a880df 0x2a249ecaaf0151) (w 0x321c05441198232 0x258e6d080a892b3 0x2a21bfc37f0151 0x28bc05443d187a2)))))) (q (q (q (q (q (w 0xc161828e6c92d3 0x2a226fc4df0151 0x27bc0544981932e 0x7360e680a89307) (w 0x2a24c7ca5d0151 0x2ac405449919496 0x265e5f480a89327 0x2a24cecb290151)) (q (w 0x5c405443238646 0x9fe13f80a882e3 0x2a2243c4870151 0xbfc054451b8a36) (w 0x1fe63fc80a885ff 0x2a212bc2570151 0x120c05445c78b8e 0xfd450d8ade8153))) (q (q (w 0x142c3608ace87eb 0x13cc0a483ec8907 0x24c401c89288293 0xb4c579813a934b) (w 0x25aa09dc2eb150a 0x16c4690496b8222 0x16c42fc88dd135f 0x349c62e48dd921e)) (q (w 0x3a442d4490f9272 0x1b142f549b18982 0x8ac58d89fb1272 0xf6415282cd1982) (w 0x194c4d68e4d1a2a 0x3adc49f888d0cae 0x8ae3a887370c5e 0x10f468a83a113c5)))) (q (q (q (w 0x1bac69682710876 0x163439a83a70b52 0x1cdc1158ea10e1e 0x2acc1b481b910c2) (w 0x160c4d882f3132a 0x8ae3a8857b1246 0x24e212bc75104ad 0x127c2518e3b0be6)) (q (w 0x245c2608aa30b52 0x223432986551d42 0x3adc39b888b116e 0x221c38786cf072e) (w 0x197c6a243a78ea2 0x3adc48b8aa30e7e 0x221c38186cf072e 0x13042d4443b8ea2))) (q (q (w 0x34b41db8ea10b22 0x24e421d82490cae 0x24fc1d384e714fe 0x1cdc387871104ae) (w 0x222c1cb8887116e 0x160c3a8888d0456 0x35041ec422b8346 0x93a124c75705ce)) (q (w 0x298c6f481630222 0x229212bc7051342 0x1b405880b313d2 0x2c609381290322) (w 0xbc059c8910a19 0x1e3c3d180b11622 0x95c1d7876b156e 0x16643828249127e))))) (q (q (q (q (w 0x68c47f893b0772 0xda417980f5041a 0x54c4ca837706de 0x2c64918ab30456) (w 0x28620b5c22b02d5 0xf4c4c982d90b4e 0xe8427f88d91bc6 0x5ac430833912c6)) (q (w 0x248c44680b10346 0xd8c48c81908163 0x114c3c9872104ca 0x14646cc87df1ab6) (w 0x258c49f82410493 0x223449d83b90b32 0x2c445b81a311fe 0xebc2b2855d0e0a))) (q (q (w 0x8ac0a98861075a 0x1c1412442579246 0xeb41d785650aba 0x1c1447f893b193a) (w 0x1b5c17785ea8493 0x24e405486d50cbe 0x1ab45d882e11382 0x1d5c19683d905aa)) (q (w 0x51c12b8249127e 0x68c44683b90b32 0x8ac0a980b1116e 0x92643083a11246) (w 0x1bec3ab8e7f18f1 0x24fa12bc0b1111a 0x34047178257193a 0xebc1d688610492)))) (q (q (q (w 0x54c38288ff1276 0x54c4c289230456 0x39fc1eb42498456 0x5ac1d08bdb0eae) (w 0x68c49d86fb127e 0x29cc13583690162 0x54c38282490e46 0x24ec5ed416b8456)) (q (w 0x9243918a7304d6 0x68e11581530e0a 0x225443580470669 0x9c1fc425785e6) (w 0x1c1439182570a1a 0xc241fc850c804f 0x225410c42578382 0x2c4409442ef93b2))) (q (q (w 0x9c12b82ee8613 0x1dac55b87c90346 0x23fc49d83af075a 0x22dc382872304d6) (w 0x5ac31b8add0162 0x54c491824914e6 0x8ac0a989850456 0x22b2058c537004f)) (q (w 0x35e20b5c5770b0a 0x68e17983351e12 0x27c432386d71519 0x246441f422b8c12) (w 0x4440ca85d51d8a 0xe841d68861021a 0x223449d8a63066a 0x24fc1cb82f311fe)))))))) (q (q (q (q (q (q (w 0x95e07a82928493 0x223c12442ef8676 0x24dc37d89e50e96 0xcec17982ef1a52) (w 0x24e419f88b703e6 0x161c49142498072 0x926124833b1566 0x924177c3ad0ba9)) (q (w 0x298c19a810d0222 0xcec17988ff1276 0x24e419f88b703e6 0x3c462e42498072) (w 0x3c2417783ad061e 0x4340f982f314c6 0x23fc49d83350222 0x32cc01c893903e6))) (q (q (w 0x9244a1833f116e 0x3ab2124c33b05e6 0xeb40d142ef81e2 0x68e0e081bb14c6) (w 0x22da1d3c0f51501 0x325438d883f1a16 0x1bf429e893510c2 0xe9e1d38249111a)) (q (w 0xede446871b10c1 0xfe64d289fd1271 0x10ee17e83870649 0x3822260c7ed0ba1) (w 0x1e4227fc4ab0972 0x946b6457b86da 0xbcc19a830f03f2 0xcd63308f1e83f3)))) (q (q (q (w 0x14944e385db1251 0x22d430c899f1de6 0x24a22c6c923022a 0x4544cf81f30c7a) (w 0x34722c6c58d1246 0x357449445a78bfe 0x121435e85208b53 0x2dfc1ad834b173e)) (q (w 0x1c5c2fc88f3124e 0x22d47798669022a 0x24ac47d89c11dea 0x248c3828b031252) (w 0x17542c6892e8bab 0x17561cb8bc48b1b 0xa1a2f5c32708bd 0x1c142b0850d0736))) (q (q (w 0x2ae45de82868caf 0x21344b78bfa850f 0x19246a946ad849a 0xdcc40446fd87fa) (w 0x190623986408e37 0x1e3e30981d90b9d 0x1d3c1ed83951641 0xf6e3308b8a872b)) (q (w 0xa26144828d14c5 0x360c21681c30c81 0x3ac294423d847a 0x2b3c2de89d904d2) (w 0x340a294c2f30b5a 0x13dc359883f0956 0x1c6c47444f78c32 0xfb426184208c83))))) (q (q (q (q (w 0x292427981071166 0x3922210c60b0802 0x4140e6471b820a 0x1e46200818b194a) (w 0x62c41f8e5d1089 0x111429785570f22 0x136c26684c30b3a 0x111625585a10956)) (q (w 0xd401e81e30209 0x78a3c9c5a30aae 0x155c01a8791007a 0x17a4369879314e6) (w 0x18bc323869509ea 0x16c47708d9f16c6 0x182c20086f1088a 0x130c26684db0956))) (q (q (w 0x350c01a442b8856 0x6e45398557088b 0x5247208ee109eb 0x367c61f862f0c8e) (w 0x10043788a4911a2 0x526215852f0c16 0x18bc21584f503b1 0x211424c854089eb)) (q (w 0x168467e818b01d2 0x360c2ce89c10aae 0x182c37884f50b96 0x52420084db0956) (w 0x10ac0ec81b9014e 0x36dc07484588293 0x10041b98b7508b3 0x116622c831089eb)))) (q (q (q (w 0x8542a0c1050069 0x7ac63984f68bd3 0x1a9434a86a10462 0x10f430581490b9e) (w 0x52629784010856 0x37dc002818b107d 0x136c0a48b7b0857 0x13c408341498a5e)) (q (w 0x6e44ec44f789e6 0x1a860748e488d2b 0x30d4132836f03f1 0x4546c08a2b13b2) (w 0x346c4a485b30d42 0x24d426e8951041a 0x133426184f70292 0x8c20fcc5370a5e))) (q (q (w 0x7643c786a51abe 0x10f4305840103f2 0x13dc0a4852f126a 0x7e629b84cd0986) (w 0x22e403a86a11869 0x24d426d88411a36 0x130c27b81490a5e 0xd20a4c537099a)) (q (w 0x52221ec57701fa 0x1a54118414983f2 0x20ec03e844100ce 0x15dc21e80350206) (w 0x2dd447582e70292 0x13744a8860b0d42 0x1c6c29b84010a5e 0x96c3ad8e2680cf)))))) (q (q (q (q (w 0x234c21d83391b92 0x14ec3788a49020a 0x36c429b852f09ba 0x7e630581d90802) (w 0x346a21ec07d1cc5 0x14dc0ec84fb03f2 0x3f422d41f980ce 0x52421e8a490206)) (q (w 0xd234ac4010c16 0x18bc34a8215842a 0x100427d85cf1a36 0x14bc26e89510c16) (w 0x218a34ac53700ce 0x273412d83a11656 0x1b5c36f865f0cee 0x29cc31785cb0d5e))) (q (q (w 0xb9c07e80350aae 0x116427a836911d6 0x14bc26e89510de2 0x6e429b81f91b62) (w 0x182c0a4843d08b6 0x1a540ed8a490802 0x11661b98458887b 0xb9c357865f0445)) (q (w 0x346c324845911d6 0x7e434a81b9087a 0x24d40a4860b00ce 0x14dc29784dd12a2) (w 0x269c21081d880cf 0x1b742788a430dfa 0x19e30586f100ce 0x331c0fcce5d128d)))) (q (q (q (w 0x13cc27886fd020e 0x24d437886d30dba 0x14dc03388b90a5e 0x78c01e8214820f) (w 0x41c033862f0c96 0x14dc29784dd12a2 0x41c6cf81f8820f 0x19c45c84010de2)) (q (w 0x41e29b852f126a 0x3b844a38e5d1269 0x14dc29780671172 0x77c2e74107820e) (w 0x18bc2f441f98c96 0x1bc436886d30b96 0x2544083860b0802 0x85629b852f09ba))) (q (q (w 0x88e45c8d5d128d 0x96c41d82051c01 0x46401a871301fe 0x346c27b8a730aae) (w 0x367c66389070c5e 0x88c2d88ee1056e 0x19c08381f9042a 0x292449a84dd12a2)) (q (w 0x14bc30584010de2 0x176c4db40678a6e 0x2a0c5f689c71296 0xebc2b1855b18e6) (w 0x454053898514e6 0x20f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139102516093015),(3,38384866132622024865538042004595081222),(4,6510313489),(5,47833453699093),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,2147663877),(19,8301998720050741059670),(26,1031445275242807444),(27,66498447197157976790220944),(28,2040039),(31,125359158239381),(32,140754468642868),(33,7231862348606625349765),(37,77380587638373577205080233),(38,151043193563002863555249766407),(41,37782843032117433988694092),(44,8412431450776143954020),(46,112710613344391),(48,8449478073406662443060),(49,477902286114187411419946950797),(50,12684369985),(51,1085493418572849248),(52,869299744127860895),(55,139103723774005),(72,477895634218035709086055964712),(75,1216014784571498502),(81,74961075454362627395952760),(83,67),(84,1126006022265364532),(85,80273342496881),(88,1013427576855535702),(89,20771662167917444566882210275131826196),(90,532502),(91,262470492037476332793661603884),(95,549703714644382321117307740302),(97,62870046294216368882516103),(98,7674638250120938897544),(102,16711688304),(103,9187564022332774432927),(104,50583642480708),(106,1139547059999326328),(107,67076719501344),(108,307041169819187842248950251586),(109,8080543202377630646412),(110,132504104534056),(111,117109263351848),(112,7584145478),(113,9445872513900143747292),(114,37782842842948655171092521),(115,32038969419713175794016260),(118,16107708528),(119,7583957039),(124,170159960956067965043934930056443020656686),(125,10000425012),(127,117107988783156),(128,10000310324),(130,14295408692),(131,563011533321019479),(132,954845044417790005),(135,127008962699303),(139,5838979091),(144,477438189779722281),(145,1121476580557750358),(146,127558851682369),(151,76473561164703735578198178),(153,981902929958592674),(157,58337201664465264966770825),(158,34156065519226501907103788),(159,117110941745192),(160,76473561187221734990135458),(161,544751954929962657786740482181),(162,136901614182452),(163,12953559092),(164,1085493418573570169),(168,64986883977169881263120519),(169,138552828133500),(175,544759510864026309691983413388),(177,68727060881470),(178,62870636590030026458628232),(179,1085494519158989007),(180,8080633274370245255316),(181,131956228137166),(183,1062970472298815621),(184,633901773564405265465680855092),(186,302086991699690587105714937893),(187,4132561619850535206916),(190,7932964730244871258176),(194,139104328851662),(208,1139543211977195665),(209,3911007010341641306149),(211,1157564208629350464),(212,131957302001805),(213,508960089911697440),(214,77380587498746593379098772),(215,1130524467044843668),(219,16980418723),(222,126455515504777),(228,486444291670253573),(230,8117553797861739757620),(231,10773348923201055662084),(232,549493036447866899),(233,95119098552372),(235,92919806599220),(236,125905424130100),(238,95118829854772),(239,125905692565556),(240,125905155432500),(241,774711505958502453),(242,1026915284316102788),(243,1026913085091250229),(244,1026915284114505781),(250,56627600588807),(253,1648384541343924302),(254,10847144907794660253702),(259,95668787273862),(260,126455515512999),(261,126455515504774),(265,626470506219192748801013309585),(270,37936372719621),(272,508942496182009897),(276,626473226597592426628607377556),(277,77380587629366377950249148),(284,6912925718),(285,1153060608667197501),(286,110016861775403971802210345),(288,8389533775),(291,123315045795675641727172640),(292,1121513967912951894),(293,32039928803546090068017158),(295,262474118076930293647676858374),(298,1819512527936544812),(299,136894969454613),(300,53330676531248),(301,102266259734690),(308,56631627382820),(313,131955690438742),(316,4132534598802191327273),(317,138554371768461),(319,76170222711481077169332276),(320,64685353331873199203819573),(322,463926291318824992),(323,37783064348007571168526356),(324,7449518127),(325,7584145495),(328,309517050082244055185573969926),(329,16710811732),(331,563003285440004149),(332,62870636630566821218623528),(334,136353871233108),(336,7584145499),(339,16913473660),(340,14610298719827592028177),(342,563008234047897652),(343,18611342099260499994968268333807779889),(347,1099010815733571789),(348,923325895212671111),(353,7583834129),(357,348491185633614272747026863485177120096416),(367,544756488549490770724594638993),(375,29140413915141),(378,76473450484245892672528553),(379,50583239565348),(381,4575269947028936179756),(382,12550823988),(383,9002970478055991173172),(385,1153054011127603376),(386,851272699623800885),(387,37480611406056647406305300),(388,1787965337292046340),(393,101716839407668),(394,16107003984),(395,77380587629366377950445736),(396,101715899752500),(397,103914923008052),(398,846777896022474804),(399,9002857885867223318580),(400,9002857885867223187508),(401,950360687451996212),(402,9002857882567748780084),(403,1080995317578129614),(405,68723839295520),(406,9445818439365111021713),(408,1085469776657268881),(410,62129319714838),(412,106115288604724),(413,136902151184436),(414,309519165886922851918858076226),(416,136352328261685),(417,1085498367583903910),(421,4094124054),(423,1153054011261837488),(424,74960485212600413229056052),(425,463926293466570784),(426,2292184664060767528668248936874000),(427,5192903521998979395646350729412767),(428,42540184500305487898016371450104266911),(429,37782843027600637939752982),(430,6912622639),(431,3557154823),(432,2474716446066992903659671695802412),(433,1842190506357235744),(434,1121462285429801024),(435,1022421581635739802),(444,508963387104108580),(447,4361203381411245748106015319760948),(448,1787965339506835479),(450,9334921798841399500947),(451,12685107252),(452,633901773896662832674883518516),(453,5192923329041194570882719658877090),(454,77378373727300121617637428),(455,1085473624343355432),(456,131955623329879),(458,76473450290564717329252511),(460,12684992564),(461,68727664648261),(462,16980090932),(467,9187591055476014104629),(472,14363033763),(474,132506654629974),(475,9445696842174769209430),(477,1121476580557750359),(478,67074571862063),(484,53881573187643),(486,454914145603985449),(488,1157564209166983220),(493,67077793439809),(494,37480611406061045452939286),(495,80273342496835),(497,262474421489161483201370275844),(499,213861857525859),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(506,454910295165534213),(507,1459212463857246212),(508,1035945576267448422),(513,77380144655278989489987729),(515,8560320698775009263749),(516,1026937276964839556),(519,563009333559468052),(520,1468220762757849094),(521,1468229558850871302),(522,55531981676597),(523,1035920281661481000),(526,8302025731200527794228),(528,596756317982466028891792244789),(529,126458200227942),(533,64685390310944585299009569),(534,68726724976693),(535,15906349181),(536,37782842978067640652152876),(539,125908847075475),(540,16711483432),(541,1098981124422664244),(545,131948576514089),(546,8449599694789077803044),(549,604183958513105492052617633812),(552,56631627472937),(553,15053020595190753755202),(555,923326993851793540),(557,932334193106534532),(559,130857387729111),(560,986377388634980484),(561,544755279439118145865087320196),(562,959356339216719933),(564,109414360350760),(565,67627347927078),(572,9335178530961013309619),(574,139102516609076),(577,382843355278901268),(578,68726255534125),(579,4868345346401277574075375621906484),(581,477434892654387221),(584,495443793135919174),(585,968383332164452484),(587,8389255215),(588,68723033874452),(590,72845898068465885713260692),(592,2515298598550835422096582739853378),(594,14363033758),(605,14462679743887972073488),(606,540389003854550648213962006995134970904580),(608,604184865318294815094921658420),(611,76473450434699699634307231),(616,9335137996365679403184),(617,1139537163924217958),(618,77380587593332631518183569),(619,2150190453584585924434242635489284),(622,1139533865389334624),(623,9482766002593492795444),(627,1139536064412590180),(630,14351972260597132320786),(631,18777576767992760172867338799596191776),(635,117112150016204),(636,11953954086056383250441),(637,132506520756388),(639,5030473384961714991453310915715153),(640,2751725575),(641,1135030266232471759),(643,486444289657118765),(649,343045836792508263914749939326261925249183),(651,9445818460808271995045),(652,32039854985043497655459884),(653,76473745438473196693356596),(657,7637821338010592051336),(659,76473450412166855875903647),(660,463926290513428486),(662,262470492258846274375257702421),(672,1031445275242807348),(674,441403896880578610),(675,901211),(677,9002857885867223064628),(678,53198934885205064928600104),(679,11207688214),(680,138552760303712),(681,1022421581635739807),(682,123706333126696),(691,170159960956082823346942273597896275738670),(692,1567320846489067604),(694,138552894382177),(695,558512880086581315),(696,9298244506562213896233),(697,32039854985043497655132164),(701,15089999660526313381934),(704,118208775061544),(709,122106119944513272890753056),(710,117661972275284),(715,9482702936808030421206),(722,508967237811191853),(723,132506654007318),(724,1035944468366917673),(727,138554573168781),(730,4501496501875354517541),(736,1842008535035191302),(737,292768064733552672),(739,1085494519158644788),(740,139103590449315),(743,1062977070777794724),(746,1139543212245393570),(750,508966138030661649),(751,436884902143959072),(753,9298276024062755741789),(754,8855513612460160712849),(755,62128917061673),(757,1080990919531618510),(758,1071984270166769830),(760,55531042119757),(763,756672915240050728),(766,18777495616067495222806115129147572228),(769,105564391268392),(770,558512881428783188),(781,279807395833728110513388732462),(782,7584145446),(787,37480611406061045989883948),(788,563012080190865453),(789,563003284902903825),(790,1139543211641413805),(798,16175128663),(799,37480832969673354212917292),(800,66801047699544089108652085),(801,13429788193594314162220),(802,3911146629078525935638),(808,8892321549808993599661),(811,37783064370525569305378836),(812,58280626364448),(813,1135039063399170220),(814,1135037413527748780),(817,6912614447),(818,62129319985199),(824,1736791),(825,66498041319243261653688460),(829,17614360282423148789742580150055354372),(830,10323093142498381414015388257716680938910694653958),(831,596758434119235748101247860910),(835,139100905013300),(836,1260143205871222160963544363496460673119043590),(844,4169419072053908414486),(849,46733606740021),(851,14905446628855503986720),(852,8412201745201760739369),(853,9445818464107210014865),(854,614076596539639125725982687248),(869,123709420740694),(870,16979533911),(874,1112493574183149727),(881,76171182027701718755057717),(883,15504023639),(884,101166680678452),(887,16980549684),(889,16443547700),(890,16443416628),(891,6936696435076211245108),(894,1099010815599329485),(895,846777896357896244),(899,1103494072113332276),(900,123159664394325),(902,69219120699700038520176692),(906,2679109),(908,544757999522158235035244740721),(914,1153060609606778932),(915,563000534513369133),(916,74357498236005667501834391),(917,1026874047126208553),(918,1040455773166313638),(920,3557031941),(923,1153060608667254972),(925,46733271146546),(932,56629211340841),(937,9445854497302006538292),(938,2474733778134237272707189514387500),(942,864795043981426740),(944,1751936540138848260),(945,5839142982),(946,1769950938648330244),(947,745537),(948,72845455409654113286480017),(949,1751958533056086060),(950,1823994134176776196),(951,1842008532686258180),(952,20771337592412197324946041076980236332),(954,292768064666509353),(955,3318025),(956,846777894210412596),(957,1117025213370474616),(958,3318029),(959,3318031),(960,8187830325),(961,2231327530823468051520077376634924),(962,14905446628855839596585),(963,9335178527112722612397),(964,563003285440167968),(965,9445872477611964604468),(966,3318043),(967,1062975419295539252),(970,3318049),(971,3350817),(973,3252517),(975,3186983),(977,3252519),(978,3763487110844574400551),(979,1769972931565568044),(980,14352044320389790793794),(981,3557081110),(982,14499618272979467206722),(983,1819512527466643500),(984,1842030525603495980),(987,7382483003),(988,6510313537),(989,3350833),(991,16107044928),(992,58337201673478511736791182),(993,1022420481855488052),(994,3350845),(995,901179),(997,77380144848956866029813934),(998,15089733912412425437188),(999,108312969494662),(1000,2535581006945450484328675196059652),(1002,3187015),(1004,3252551),(1005,8449568166842102784136),(1008,14942340130748496445506),(1009,14610298737421724516418),(1010,14942268070955837972498),(1011,14647120165776485146642),(1012,222855202075917003446466691076),(1013,626471413245774516029014679720),(1014,1022418281489924148),(1015,262463237744544753136515039236),(1016,3318097),(1017,1139532215988371540),(1018,218259904036963),(1019,224307217989731),(1020,954845043612090420),(1021,563009333827764284),(1022,563017030140862524),(1024,508950742452011053),(1025,3318109),(1027,139104395829441),(1029,80273342496875),(1030,756685010740740136),(1031,1026900988382969956),(1033,954843394345042004),(1034,1648379043114541134),(1036,745559),(1037,864771401797632064),(1040,1134987379439861884),(1043,131951194325124),(1044,963850593599782998),(1045,1035908187637710950),(1047,1958013),(1048,8892371093253319286929),(1050,118208171499572),(1052,1153060607593439420),(1053,1008886589873487968),(1060,292768064666263573),(1061,18777597050398434003827652823878156341),(1064,77380587498732847335899188),(1065,139099160354837),(1067,123159665344608),(1069,9076870068535266394247),(1070,86871217586308),(1081,9335178524913699397684),(1083,77379074744119408820912144),(1084,262470492258846274375257702404),(1085,9076883578782177681577),(1087,68726255427661),(1088,309518863655463439163103617068),(1089,1002760449472315026431912878101),(1090,756686660007526440),(1095,76473745654667421699866677),(1097,35738288988177),(1099,1130530513351917630),(1100,477901681466873220910678278303),(1101,68727664812109),(1102,515041091276029763119016378432),(1103,1824004582758588422),(1104,486444288650321940),(1105,1031425481684066356),(1106,10847144909993683369990),(1108,53330676514864),(1110,131956026753228),(1120,37782842955542493542031392),(1124,140754468692020),(1125,103915527094324),(1126,887303695867617333),(1127,1139548160853286964),(1130,1098979475087425588),(1131,1112492474402766900),(1133,1098981675520647220),(1134,76473561142190686720000053),(1135,626470504780333200254396809376),(1136,9335097462319832473652),(1137,37480611554694129089265696),(1138,454900949786730537),(1145,712769),(1150,139100570148916),(1152,1117012568181407864),(1154,981899629007347752),(1155,1044961022799028276),(1156,1116968032187777040),(1157,9150242661430939549736),(1158,8892199926227688104071),(1159,313095336566298996509155050693983224348676),(1160,62126769553425),(1161,508960088569397265),(1162,7637744768021773295752),(1164,62125158727697),(1166,1116972980930379896),(1168,454896551270432809),(1174,74357793388417197140459718),(1182,9335083926778113228852),(1189,8389255239),(1195,68725315878991),(1196,8560320691626237272116),(1200,15089828501748629897236),(1204,8855504620655411175476),(1205,2751627271),(1207,9150454357554480742416),(1209,515041091276029763119016345664),(1213,8560329696077518348423),(1214,1139548160517644476),(1215,46732801212438),(1216,72846340790319256964464692),(1217,959370087072161844),(1218,1024062),(1219,5839167510),(1220,563009333223923780),(1221,679998),(1222,55528894308372),(1223,4868352778273971378809521342300212),(1224,8892375604550803234868),(1225,131951395651636),(1226,5704745013),(1227,69217939977452939333476404),(1228,5838733332),(1229,67077793439806),(1230,9335083949869669654580),(1231,5838782486),(1232,4161183766),(1233,490945691066671136),(1234,116556286443604),(1236,8744711522236567945300),(1237,123314344747336099095494722),(1238,869299742987010207),(1239,1099005318040682629),(1241,105561170018368),(1242,1116981226327769152),(1243,2271904730338006202848682145497134),(1244,262470492332633250670230126598),(1245,9335151512112632447172),(1247,127008962699430),(1248,1024110),(1249,8389255183),(1250,477438192128532521),(1251,7382687766),(1253,9335151509363249086574),(1254,8389509182),(1255,507942),(1256,123159530176599),(1257,1024065),(1260,3557064724),(1261,4362469408),(1263,9445872508951536042172),(1264,1153060608666992819),(1267,9335151503314123161762),(1269,262470492037476332793191841836),(1274,5839044670),(1275,29139809861637),(1278,712789),(1279,7584145470),(1281,563017031214440493),(1282,9445872508950931939516),(1283,1153060609002676412),(1287,8560329690578685386887),(1288,463926291520200745),(1289,745534),(1290,35737282355232),(1294,1085462628690698376),(1295,74357129229057803783684231),(1296,1044962120431878206),(1299,8892199939422498898056),(1300,4362567712),(1301,4026966036),(1302,62126769381408),(1304,68723839246368),(1305,8389361724),(1306,8389492796),(1308,4362485798),(1309,108308070047826),(1310,486444291267928132),(1311,139104663568484),(1312,554661822473859659052858065031),(1313,1044961022799683748),(1314,74357940935341591244529842),(1315,414377898989232148),(1316,15369674915),(1319,9335178535360133824705),(1320,623995533130310267332200071364),(1321,623994324093810174514053849224),(1322,4026966052),(1323,77380144817418472820965545),(1324,1031444175261311141),(1325,139102919516319),(1327,1139538264443338957),(1328,60480052248614),(1329,4161183782),(1330,139100905914530),(1331,9335137985918171103391),(1332,56631627194409),(1333,9335151509363249086526),(1336,20771479621279251839931340023090495532),(1337,8389492828),(1338,4362510374),(1339,13355376722),(1340,56630687875113),(1341,486444289657053225),(1343,62129320009769),(1345,712774),(1346,1966243),(1347,4362510358),(1348,5839003701),(1350,9187541525778134745284),(1351,9445602261634255175839),(1353,8254922790),(1354,62128916791313),(1356,130300517498972),(1357,604184865318429912086009036892),(1358,1787965337157812228),(1359,35736879628305),(1362,563003285440045109),(1363,7121298999747529801887),(1365,81919790981188),(1369,5704687652),(1371,1783483730447679532),(1372,563009333223923732),(1374,25389877416324768745963524),(1377,9335097462319832473764),(1379,47832312913940),(1382,123314603060307073815945282),(1383,46732801359908),(1384,8117526762517664358547),(1385,8707709976289488437393),(1386,8389484636),(1387,7181492262),(1388,50583374045237),(1389,563017031214735452),(1390,68727060865116),(1391,454892702778163205),(1392,7674638263316085088398),(1394,117660697501782),(1396,35737349513248),(1397,98833855195094783976112194),(1399,563017031214342189),(1401,106115557081250),(1403,117661972627496),(1404,4612194980714644938793),(1406,62129320009773),(1407,76473450268042321884119185),(1408,72845455265533977341075592),(1409,8188207207),(1411,8117414164280642797713),(1416,218257487486980),(1417,33551491928950896100589612),(1418,12953329760),(1419,563003285574426644),(1420,62129320009798),(1421,62129655570480),(1423,2150190453584585937947240675246101),(1426,77380587593332631719485585),(1427,77378373745326614956466321),(1432,1135039063399170237),(1437,1085494518957662374),(1438,14831853600),(1440,60480052568102),(1441,8117414159882596286597),(1442,56631627399206),(1443,37480611392548597437677612),(1444,12953329680),(1445,8781650092015765151889),(1446,7584178224),(1447,6494006103054195196039),(1448,136353804877944),(1449,9076883578784258318534),(1450,74357498236005668642685062),(1451,125355601207437),(1454,9150553421901131186296),(1455,508942496047636512),(1457,1085494519158972589),(1458,117661972824128),(1460,46733808074805),(1461,46730720731144),(1463,136902083256384),(1464,68727060865084),(1465,869296994543485073),(1467,563012082607079492),(1470,16711680064),(1472,981902380337037398),(1474,9335174032860353331369),(1475,123314603042287727034376258),(1476,136902083264576),(1477,8188182593),(1478,499771),(1481,8117414164280642846865),(1482,508967237811183693),(1485,8187682863),(1486,936845490254913669),(1487,32038895677780574549164076),(1489,53332421550148),(1491,8228216242957416915008),(1492,436895898266763281),(1493,8892253978219376681096),(1495,53332421550112),(1496,1085473625552068770),(1499,53198897996225465208152199),(1500,62871780364728738858016908),(1505,401455),(1506,9335137994714264338594),(1507,81919321194564),(1509,507923),(1511,1080994217999442092),(1512,47833453936662),(1513,9150589481488032718968),(1515,62125158744081),(1516,73753035317191154129748104),(1517,477416199211614252),(1518,307041169708493863709275947074),(1519,136353737015382),(1520,88521356869648),(1521,56631426072617),(1522,15100198979),(1523,562985690770808864),(1526,107),(1527,47832111587335),(1529,74357498236005667501834374),(1531,8043699247229109936261),(1532,508966138433806377),(1535,7584178256),(1536,4094124070),(1537,12027772588649064611918),(1539,68725986992160),(1540,499956188252192790),(1541,1024047),(1542,307042983687519092713074475052),(1543,463926293533294599),(1544,56628070391844),(1545,118210385576000),(1547,277330608654923736974124138512),(1548,8892375587506359509128),(1549,56080931815428),(1550,8191210155471317229710),(1553,1787965339305558020),(1554,138552894521428),(1556,1031448573777354916),(1557,532539),(1558,8117490733720645304465),(1559,72845455265533977341075596),(1561,35737282281494),(1562,5838635016),(1563,53198639737299335484866695),(1564,56631425908743),(1566,117660630098006),(1568,46731995906053),(1569,59380540940324),(1572,454917444138770437),(1574,59380405968901),(1575,56629211316271),(1576,56628204453895),(1577,59380540940356),(1579,55531578957860),(1580,20605184100368234123130393486312914948),(1581,982956430162043181591093911573),(1582,2150190453584585924434242635448324),(1583,56631426162767),(1584,463924644199129120),(1585,712723),(1586,88255311515560969450618884),(1587,14905203422929881440260),(1588,55531511914501),(1589,563017030878896181),(1590,8389533799),(1591,66800826099900788803485832),(1593,712742),(1594,53327656263688),(1595,57430433512784046031290513),(1596,9445818439364708155551),(1597,62128917282833),(1602,1044941228771451043),(1604,1139543212379906212),(1605,77378373745327715944513681),(1610,9445602261633315627153),(1613,53327790481416),(1614,8188207183),(1615,477902286077402023408285507729),(1617,68725987041312),(1619,712771),(1620,3557064723),(1621,9335178535360133562461),(1622,4362485782),(1623,9445872508951535935657),(1624,4362567728),(1625,562979093835259945),(1626,62129319895062),(1627,53330676203540),(1629,626471413245720453040263413920),(1633,53332421533776),(1635,1108018014988288207),(1637,1071984270166999255),(1639,70125593703468927250366550),(1640,563003285440069692),(1642,6912761897),(1643,1062977070777933988),(1644,486444290797903913),(1646,14647264289761727758386),(1648,11878801468),(1650,7382482966),(1651,67076786634805),(1652,7584145473),(1653,609139043437913678975786860679),(1654,74357129229057803179778183),(1655,9335137996365948010660),(1656,4612176961917619044372),(1657,139103590523025),(1658,8855365009064680710278),(1659,7584096273),(1660,7674566190327676338225),(1662,1022438075987951764),(1663,6510190624),(1664,8389042221),(1667,62129319895081),(1668,7121298999747529801873),(1669,53329065574417),(1670,252559716987521837668862312452),(1674,8412679160296561352741),(1675,8892402627796626940069),(1676,1842018981268160520),(1677,1008926177124515936),(1683,6912647215),(1684,454892702778335252),(1685,269902968640626434002379194434),(1687,309517049787042102961597030453),(1688,13503521126143398363185),(1690,5838979125),(1691,1139543212245614785),(1692,3726656680787848798228),(1693,105561505751093),(1695,454899300049461268),(1696,1564797),(1701,901185),(1702,56629010014249),(1703,56628070391816),(1706,46732801130504),(1709,309519165997544756919495245870),(1710,6912925737),(1712,4575269945379064758316),(1713,126458132217952),(1714,50583239688245),(1715,10773132750418941878293),(1716,55531914371117),(1717,15089914069593136472110),(1719,68726725238869),(1720,6912720937),(1722,114905475416096),(1723,5132053817309384844316888987754684),(1724,32038969451239472898433028),(1726,26391030702085),(1728,459414994304696340),(1729,68723436593188),(1730,4161232934),(1731,8188125263),(1732,62129655373895),(1733,16912310364),(1734,46732801286149),(1735,7583809583),(1736,59),(1738,59847953106111429574983815),(1739,139103657795686),(1741,1139543212245418148),(1742,77380587593330983257538729),(1743,9003096605238333579460),(1745,7121289990347640266801),(1746,74961960997161203802169446),(1748,14905446628856040955950),(1749,1035947774888738918),(1751,8389271631),(1752,1085493417432424617),(1753,77380587606848379209236642),(1754,981897982156013608),(1755,563000534983155748),(1756,9335137994714465509540),(1759,562985691710447648),(1762,53199193144132843315757192),(1763,17593662578695),(1764,1085469776657326242),(1765,783720904035393691),(1766,76472675441733133778714769),(1768,1139532215585603648),(1770,8892375592454162030727),(1773,626464157218722869561577955476),(1774,1135030815450693718),(1780,67077793103919),(1782,138553565610071),(1783,10773348945741916471300),(1786,7181320245),(1787,1134986279256858657),(1788,463918595140018198),(1791,508967238280781841),(1792,74357830281905344559308966),(1793,72846340749790159054110855),(1794,9150598493085333971064),(1795,1116971880478941217),(1797,9335137994716478775460),(1798,9445872502353861918882),(1799,67077793480751),(1800,262470492295739762522475110406),(1804,5111771407403501709985382514794660),(1806,508966138433347621),(1807,67074370428967),(1808,62129655373872),(1809,74962182511230070920511590),(1810,68725986992193),(1811,9445818460806728515759),(1812,58337681387912967446872224),(1813,97314363261008),(1815,2535563671855448907461402672087084),(1818,277331515939669825596911108140),(1819,1044949475913162761),(1821,7584145449),(1822,495452590638096407),(1823,7583948862),(1825,9335016377178527531072),(1826,37480611406061045989883941),(1827,37480611406062145702838309),(1832,5192923329947298464132501670740128),(1833,549703714459914880380212297878),(1834,72241841050086833722220694),(1835,7114334273),(1836,53329065590801),(1837,633883637721679606424112726175),(1838,56630687735849),(1844,954843394345042007),(1849,6862963503626974257287),(1851,9335151509363719110844),(1854,136352395174008),(1855,136351858360373),(1856,136351857418281),(1857,12818505781),(1859,139102583545977),(1861,4169464099250867585028),(1862,55529364168745),(1863,14831853633),(1865,20605305834442053463912292776342470700),(1867,1139544861982810300),(1868,7637672709877039988872),(1869,53331615809553),(1870,35736879530001),(1871,2150098845719558045365482201071620),(1872,981902380739707084),(1874,47831507533831),(1876,508967235126427693),(1877,262474119257666047147430453287),(1880,1783483729977917484),(1881,508967237945114662),(1882,876609),(1883,1153060608063275196),(1884,33551602663466231138934790),(1888,7305658338148367868039),(1889,1153060608667197633),(1891,136353737015392),(1892,16107003952),(1893,139103053307988),(1894,77380144655278989490118816),(1896,53332153065504),(1898,4095636590559383044100),(1899,292763115857379348),(1900,32040260876468462656159764),(1902,626472622134718654160500687036),(1904,127008962683044),(1905,274745968568901670),(1907,1010196854899879905402200621122),(1910,32038969482773466383122454),(1911,32989308690452),(1912,136354542321748),(1913,15571148887),(1922,6107619350),(1923,136347495694420),(1924,3557154857),(1925,1139533859148005463),(1928,56628405936150),(1929,8412679160297299820596),(1934,463926289976598566),(1935,7382507542),(1942,959346993972412502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a040838571118d 0x3b8a08cc6470c5e 0x29c0f98b1304c2 0x46608c806683f3) (w 0xd407489d90209 0x26dc0dc848909ee 0x182c34085b3199e 0x856297893b014e)) (q (w 0x27044c283af03f2 0x158c2ad8a351b22 0x250c45b8a730aae 0x18bc033852f0232) (w 0xd8208cc6470c92 0x29c1798d01085a 0x29cc2ad85630e0a 0x88e082870c83f3))) (q (q (w 0x10c44e084970429 0xda41118d0103f2 0x155c2b1855b146a 0x14bc49d894314e6) (w 0x19243178067014e 0x41a08cc1190c8e 0x19c08c862f0d02 0x271c2ed8966820f)) (q (w 0x4547798c731506 0x182c3238119020e 0x2a0c6fc8c1a820f 0x190208cc11518e6) (w 0x4620fcc94305ea 0x8340fc821581e2 0x3c408c890e83f3 0x1b0c06982f3014e)))) (q (q (q (w 0x1c146808d8315aa 0xd4185855703f2 0x1e3c17989d901d2 0x367c0a4852f041a) (w 0x1bc42e585ab0dba 0x100408385cf0372 0x38dc2f040d38c16 0x22dc49c81f30432)) (q (w 0x271c0f88eb883f3 0x267c44d8a831e0a 0x35744af89670e0a 0x4fc3014223822a) (w 0x34c0fc80050446 0x367c2e785ab0372 0x100437881070b96 0x19c0a4852f0c16))) (q (q (w 0x34e278842080cf 0x182083cc75003d 0x3574462414980fa 0x2504524814903f3) (w 0x14ec77089650a5e 0x274c4d9414980ce 0x19c27e81490447 0x19c27e82228293)) (q (w 0xbd60a382fe8447 0x24744ac833903f1 0x1bc40a4822305ea 0x19c4a08ee112ca) (w 0x526305853b0a5e 0x155c01a84e10a41 0x250408281150b3e 0x19c29b894f0a5e))))) (q (q (q (q (w 0x7cc71142238a76 0x165c24f8c7303d6 0x161448080a10302 0x5a40518ad1026a) (w 0x213443782eb065a 0x51c11181870316 0x35044e988f7020a 0x182c0a481d9118a)) (q (w 0x14dc4a7852f1282 0x21320c0c53b00ce 0x23140c084db1cb2 0x250408a814903b2) (w 0x14dc29d894f0a5e 0xc6c39c414980ce 0x1b742c386f1006a 0x191c6cd85cb0dae))) (q (q (w 0x1004378814912f2 0x52629d80670c16 0x2bcc16a86770d5d 0x88e3dc89b28303) (w 0x16143bd89010302 0x182c52485c50aee 0x155c29b894f09fa 0x21ba0c0c53b00ce)) (q (w 0x167c0c5884d1772 0x1dec4808af305aa 0x155c2bb814d02aa 0x60437e8223029b) (w 0x253c27e86f11492 0x14ec03385570a6e 0x88c0a6894e8303 0x13f4524818109f6)))) (q (q (q (w 0x19c2ab8537129e 0x39fc1e9414d8a76 0x24043b482eb135a 0x62c2bb884d10de) (w 0x16742cf84ab030e 0x173c32587b911ee 0x182c2008a4909f6 0x19c2ab8537129e)) (q (w 0x5360a681490a76 0x1da41758bf703c5 0x61c0c5884d10de 0x6062cf89010ef6) (w 0x61c0c580c71099 0x345c13a859f094e 0x1dec480818104da 0x182c2ab85770b0a))) (q (q (w 0x19c0a48537129e 0x36da0c0c14d0a76 0x6e40c089b306e6 0x155c2c38979029a) (w 0x52429d806709fa 0x33f437e84f6829b 0x53420086f1006a 0x13f447989b28303)) (q (w 0x14bc29d80671282 0x1fac3a78d9c8447 0xc0c069844484eb 0x76c0a4814d0372) (w 0x38a2069c22305ce 0x25216ac2e71c06 0x4dc0ae83670dfa 0x1a5c520844085eb)))))) (q (q (q (q (q (w 0xbd412d80a50546 0x243416a821f0796 0x26141d0886f032a 0x34c21b891d1216) (w 0x8346d881db05ce 0x25e429785371492 0x182c0a6822304ea 0x14ec03386f10802)) (q (w 0x87e1d08d4c81a7 0xc1473f8e7d07a5 0x2d8c4b2821f04da 0x88c06988c503c6) (w 0x34e29d80670292 0x13842618a770881 0xf401980350302 0x2504305840101a6))) (q (q (w 0x534297853b00ce 0xbac21b80a28067 0x62c426886f09b6 0x14dc29d8067129e) (w 0x35744a0403d829a 0x2502069c8c512ca 0x14ec033852f1332 0xcc5218cfd01d2)) (q (w 0xce0a684010c16 0xcc0c6803d11ed 0x14ec29b8067129e 0x23dc0c68ec68067) (w 0x5266ae8964807b 0x11043ed85f9118a 0x14bc4a08401029b 0x357477089648303)))) (q (q (q (w 0x14bc4a088c503c6 0x1bc65a8964843f 0x3040a783d90eb2 0x414085821f05ca) (w 0x4e401a89ad02f6 0x1ec45684f70d5a 0x292400680990572 0xf40c3803312ea)) (q (w 0x21bc0c5884d0b32 0x3629789411d8e 0x50e41381430e31 0x3426284190299) (w 0x1004524814300f6 0xf40c3803312ea 0x3b1c437818b109a 0x602006c52f1282))) (q (q (w 0x4dc24f8157017a 0x28c5b980bf0706 0x5ac28a84c50142 0x61c0198a49001a) (w 0x21bc0c5884d007a 0x127c0c0400d9d8e 0x61c52480c9017e 0x5ac05084c5007a)) (q (w 0x2134019800d086e 0x2f6763886f0316 0x31c57081550a25 0x131405080bd0276) (w 0x3f421b816b0b0e 0x62c426886f001a 0x61c01e8ec70b32 0x522006c0331492))))) (q (q (q (q (w 0x10fc4a08a510b62 0x10dc29785850b0e 0x20403d8909104e 0xcc20086f1015a) (w 0xcc54a8974807b 0x14dc4a7884d001a 0x12044b4403d807a 0x13cc4c180ff006a)) (q (w 0x11f452840ad8066 0x2b448e841f17b2 0x16c42fc89070b96 0xcc01e84010de2) (w 0x292403088c50292 0x2312030cbdf007a 0xc840ec836916be 0x1bc4370850f0646))) (q (q (w 0x23dc0198975001a 0x23da056c54100c2 0xcc4ba80610bce 0x294a030c537129e) (w 0x184c3c7893d0902 0x10040568061118a 0xc92030c03d0066 0x120459880ad8a2a)) (q (w 0x2b639780ac817b 0x1e3c61486df017a 0xcc20086f103b2 0x2cc40828324817b) (w 0x120401986f1015a 0x77c2c3865a815b 0x2b62408033015a 0x3fe36f83131485)))) (q (q (q (w 0x110209dc40b14f1 0x253c2ab813b1aea 0x16c44b2852f1282 0x1bc407f80ad0b96) (w 0x18401e800d0802 0x18605e88c50a6e 0x17e44b280bd03f1 0x34a030cbdf00c2)) (q (w 0x126c27b40ad8a5e 0x107c42d844117b2 0x1bc452485f9131e 0x13cc36980330802) (w 0x2b40ec8c28817b 0x41401a8cfd017a 0x186030803d0802 0x2b64b08ea50b81))) (q (q (w 0x155c763800d0b3d 0xd4270851e817b 0x107c21b88270206 0x17e45288bd90816) (w 0xf420086f10b62 0x2f429789410066 0x246c0568246807b 0x25d44bc800d12da)) (q (w 0x3b1c29789410066 0x2662056c061118a 0x3a42978941001a 0x30a405e840119fa) (w 0x1f42056c0ad0372 0x314408a8ca90046 0x25d405682f3022a 0x344b6891b0066))))))) (q (q (q (q (q (q (w 0x2594763806112f2 0x362978941007a 0x25d201ec4c51159 0x1bc4b280330516) (w 0x14bc4a0800d00c2 0x2e2c60489f4815b 0x17dc38281150752 0x34e2c583be817b)) (q (w 0x26da07fc819136d 0x30ac2ad89eb1406 0x4fc45787b9017a 0x270445888bf1296) (w 0x14dc45c889b1816 0x26da081c5f70e0a 0x3b442d088bd000e 0x22c445f818d017a))) (q (q (w 0x1c1444d8c0b1382 0x4fc45740078bee 0x14942748113000e 0x14dc45c81030a3e) (w 0xe640ee8324800f 0x40e0ef8324817b 0x37a09dc5851859 0x10e44624007800e)) (q (w 0xda44ca4007800e 0x1d44439873501bf 0x104209fc007116a 0x1a2c6c484b315d6) (w 0x18bc52741438cc2 0x15409f88b90286 0x187458180e10e06 0x3bba070c8b1117e)))) (q (q (q (w 0x33a4457413f86d6 0x27f446386eb01c2 0x38600388b518da 0x2bda0a1c747062d) (w 0x274c4634149800e 0xda439d839c829b 0x53e39f89cb0d76 0x53c58983a90bbd)) (q (w 0x22c40c68baf19fe 0x53461586470dd6 0x1c45a80e11186 0x22ba0a6c1490b02) (w 0x384461814d071e 0x363a070c007116a 0x4040b0414d8756 0x389445a41558116))) (q (q (w 0x97c52a416b800e 0x33dc5f081828303 0x14cc1d088b910aa 0x2fcc3948ceb139e) (w 0x106c19384a703d6 0x2bdc37c845f137e 0x230c1dc85f90b62 0x77600388b5071e)) (q (w 0x1d7a0fcc82f08bd 0xa6c43a8e0d0072 0x7740a489bf08be 0x36d210fc0e1117a) (w 0x87c0b386931d2e 0xa6c43a8e0d14ca 0x1bac0a489bf08be 0x22f42d885f914be))))) (q (q (q (q (w 0x22bc0b588c701c2 0x7740a485331172 0xbda070c0e1117a 0x120a0a4c0f519e2) (w 0x172c2e683f10372 0x170c1df416b81ea 0x87e3e785cc83bb 0xd2c19b81f7173d)) (q (w 0x1444d041f78222 0x2cf4070405194c6 0x2aac1924223831a 0x5444428486848f) (w 0x31ec419819910ea 0x155c42a838f1186 0x22d411188af01c2 0x1f54601426d800e))) (q (q (w 0x22f43cc86611b0e 0x1af41f888dd039e 0x6e4132802f0d72 0xbdc284850d148e) (w 0x155c2d9826d01ea 0x22d41c788c301c2 0x88c45788b7000e 0x117c20b426d8dd6)) (q (w 0x9b44638503064e 0x230c2cc80e1116e 0x22d411188af071e 0x1c45a89fd000e) (w 0x3842aa88b881c3 0x88c29988b68447 0x962070c0e11172 0x22ba111c255055e)))) (q (q (q (w 0x22ba136c0dd1d1e 0xdf213ac0dd0f72 0x1f14454812b009a 0x31644d582af00da) (w 0x5840c98833095e 0x3a4079835116ae 0x63407088b1117e 0x231c1ce855f115e)) (q (w 0x13600388b50ac2 0x157c45888bf0ae5 0x53a157c007116a 0x12242468db50c9a) (w 0xaba15cc007116a 0x4b415c8c1700e2 0x22fc377804d024e 0x6345d786811162))) (q (q (w 0x30ac2b088c70abe 0x1364578007116a 0x952111c7e10445 0x12bc3a280770eee) (w 0xfd40238223091a 0x3d44bf812d1a7e 0x22c445f8c2b009a 0x2ebc34080e11176)) (q (w 0x22d42af88af031a 0x6342ef404d800e 0x296c02685a08447 0x63413a8561118e) (w 0x1c45a80dd115e 0x160442a826d0a6a 0x3760748324809b 0x31342ac85fd0b41)))))) (q (q (q (q (q (w 0x49c096859f008e 0x9b645f8e56808f 0x16b413ac66109dd 0xae62568518855f) (w 0x22c445f85a10e8a 0x22ec2d281ab175e 0x230c00388b501c2 0x141402342d5809a)) (q (w 0x167c2d086830b76 0x22ec45888bf05aa 0x22d402688c301c2 0x3cc61142d5800e) (w 0x1afc2d08683008e 0x2ebc35b80d70fc6 0x197c2f981eb0356 0xb542d584690df2))) (q (q (w 0x9b445782af117a 0x22ec28e804d1186 0x22c400388b501c2 0xa644194047917e) (w 0x1a2c15282bb0956 0x14641d7861b0d1a 0x1d0442a87c7106a 0x1adc20a80d7008e)) (q (w 0x22fc5d781ab05aa 0x230c07088bb1162 0x11e00388b5009a 0xa9404888350531) (w 0x296c482868f0d16 0x13446189c1118e 0x20cc42a80e11176 0x22bc39f86b70316)))) (q (q (q (w 0x169415c8047031a 0x1cfc3a286b70e16 0x22ec45888bf172a 0x9b602688c301c2) (w 0x2dcc14cc7110151 0xabe43a88350a9a 0x291c15ccb8d1c89 0x231c15780f505ee)) (q (w 0x22fc2cd868314e6 0x22d442a818b1066 0x11c0c688af000e 0x134461826d0cd2) (w 0x1a440e382c4855f 0x22ec20a80910b7a 0x22bc00388b501c2 0x20d40aa880c8123))) (q (q (w 0x231c3dd83970122 0x16742ab85611356 0x54445888bf055e 0x21d442a818b1066) (w 0x22bc00388b5030e 0x19a43338047031a 0x160402688c304da 0x13607b83f4808f)) (q (w 0x319a048c26b0a0d 0x1432070c0f3113e 0x11c57b40f38e3a 0x15fc5024007800e) (w 0x14cc3388026808f 0x3dc29e8b5081ef 0x2aca07bc5370a66 0x2c44a041518346))))) (q (q (q (q (w 0x6d40d8832484db 0xaee0288d0c855f 0xb563998bcf0e69 0xbd61d78e1f14c5) (w 0xbfe4fb876d0d4d 0xc0e2e984330b99 0xc166d7866b0921 0x332a185c6611d65)) (q (w 0x4443b043138cbe 0x1244524317821a 0x1e7c18b87ab1aaa 0xc6e1798def0f32) (w 0xc8e41e89fd107d 0x248c39580f51a15 0x24fc59e8142864f 0xe41fc81b906f2))) (q (q (w 0xd4610686fb031a 0x1d1c2e686d70e65 0xe741b0c6470c12 0x24fa1b3c6ef1e26) (w 0xea401c89390616 0xb5c7138b808617 0x223439a8db30e1e 0x122476c4379940e)) (q (w 0xde42ab85791702 0x281c49d8e9d107e 0x1d1c30a829304ae 0x24d40c683690dca) (w 0x145c46642578a7a 0x1b9401c83610456 0x95c49b422b8e8e 0x83430a83690456)))) (q (q (q (w 0x34540fa82fe8457 0x3ac4918587111e 0x24e447f893b01ea 0x14f449a818d0072) (w 0x8ac18841f5841a 0x291c491425783ea 0x50c2e785570a22 0x95c0dc8d150c8e)) (q (w 0x1854106822b03ea 0x14f41b389348287 0xd420fac143041a 0x14f449a872b0066) (w 0x96a0a1c1f50286 0x193c6e48b811c4e 0x1cdc38787110c9a 0x1d1c372888d0e6a))) (q (q (w 0x7d60a180070c2e 0x155c29e87b91269 0x2e02115c36903ea 0x296454642578dfa) (w 0x1b5c387804b1c16 0x12e32386170e8e 0x295c36882251709 0x11ec23b8db9151a)) (q (w 0x89632386170e8e 0x89465785791701 0x1c3a3804b01c6 0x26543a9404b8286) (w 0x22341c587330d9e 0x1c30b87470dca 0x8ac29d89230286 0xfc6ea8828844b)))))))) (q (q (q (q (q (q (q (w 0x1d4c46b86ff11fa 0x8943978995028a 0x1d1c2c485791702 0x248c0a180070c2e) (w 0xfe025822b0a76 0xfc0fa89950739 0xfe29d89230456 0x1a0401f80cd11d1)) (q (w 0x146c1d089fe807f 0x1c041d388d70296 0x24e401f893f0c1e 0x1b941cb874b0072) (w 0x1c44165404b8492 0xc9c41f819f1916 0xfc2c385890096 0x24d41cb874b000e))) (q (q (w 0x92444686e513ce 0x12c5728e508097 0x1d2c372888d072e 0x7cc185404b8492) (w 0x24e4003804b11d2 0x24e2025c03f0072 0x12a0a1c03919d2 0x12e124874b076e)) (q (w 0x24fc025814311d1 0x131c430403f807e 0x38c36b870f04ae 0x1b2c3a686eb0b06) (w 0x15ec5cd8ae88097 0x328c3f0845301a6 0x34e382818f0c56 0xc72071c237000d)))) (q (q (q (w 0x7640034143828e 0x63e1da88268297 0x24920b8c74f02e1 0x8cc003406780ce) (w 0x7d6513800683b3 0x1eda112c1010649 0x1afc6b4422b8692 0x8ce7228627061e)) (q (w 0x8de2ca85931a35 0xf0c1d282b10f61 0x95e50a8d6b077e 0x218a165c0391271) (w 0x27f441442ff831a 0xc460c688408617 0xc9e31d839b18a5 0xb8e76e82e304f9))) (q (q (w 0x3ee09a80fb02b5 0x1fca023c74d008d 0x1bac4dd43518b0e 0x20ec4e2872a86c3) (w 0x203c28e880b0a66 0x20ea1b3c0071056 0x1be45aa43798a66 0x209c1f783670bfe)) (q (w 0x182c10f836086cf 0x209c1b386eb0c8e 0x14dc1d8421f87de 0x1caa1b3c53307d2) (w 0x384148437d9422 0x6346308c0f181a 0x16b40d9898110fa 0x3032070c00704ce))))) (q (q (q (q (w 0x5842b0818718c2 0x42407a83690a1a 0x1c30c80e116d2 0x9a4629826706fa) (w 0xed441585ad1746 0xf7c40580ab104e 0x203c1f487cf07e2 0x102423f847b08ce)) (q (w 0x39a440983671076 0x63411d83c281c3 0x209c15282e710fa 0x8ee1f483671076) (w 0x209c11d86190f95 0x314c31780e104a2 0x203c1f883e91056 0x2044615876a8477))) (q (q (w 0x11b44d143838c86 0x21f40c682850706 0x2ac413823b0e9e 0x314c13482671016) (w 0xfa445583f11056 0x1c1b3883b101e 0x203c1f8882b06fa 0x209c1da83671076)) (q (w 0x63c1f4423b87d2 0x1ed465187ac831f 0xa1423283c30592 0xac3b742c9831a) (w 0x4ac0968453021a 0x19fc0c584891946 0x21421a8c39003e 0xb9c11882f300d6)))) (q (q (q (w 0x1f3c1ef880b1302 0x20ec41582510366 0xfa4413861906ce 0x318406982c884a3) (w 0x18ec128887d031a 0x314c13380070c5e 0x20ac2d6826906fa 0x202c055823b031e)) (q (w 0x20ec1f483f107be 0x34e070880f06ce 0x1af402989571101 0x29ec2df826b0c76) (w 0x14e0e18a1111ca 0x1c1c08281470649 0x2474002882100a6 0xfc440580ab019a))) (q (q (w 0x203c1f481b50f9e 0x14e07083fb01a6 0x1c1406b8ca3016d 0xefc13182830c76) (w 0x2de23288a90ff6 0x14c0c7c8f310f9 0x7a029c0d307d2 0x1ac04281151936)) (q (w 0x209c17386190462 0x1c1f481b30f9e 0xd9c41d80d300a6 0x21f40c680b680a7) (w 0x202c002882100a6 0x203c1f483f107be 0x34c1b3883b01c2 0x2ac066818e80a7)))))) (q (q (q (q (q (w 0xfa402988a701a6 0x2de19f8c8480a7 0x3344286836901b9 0x6d42b08d650ac2) (w 0x14c0db88aa81a7 0x359437940dd87d2 0x204c06e856101a6 0xd9c41d87cf07e2)) (q (w 0xfa452483e900a6 0x14ec453405380a6 0x3a4a069c21f1d0e 0xd4c4508ed708e2) (w 0x634395837d0b3e 0xed441585331076 0x204c4fe88531052 0x2ac413800701a6))) (q (q (w 0x14c2e4880f07be 0x35e2069c87d1042 0x7c6b4834900e2 0xa9417483c304b2) (w 0x49c096806b0462 0x6341ef880b104e 0x214c297888881bb 0x63414280dc81c3)) (q (w 0x20ac07083790b5a 0x6c441383b50c32 0x14c2e4880f0366 0x34c43e88210a3a) (w 0x34c479882881a7 0x185c05b40d390fa 0x3760428106816f 0x6c4118806b01c2)))) (q (q (q (w 0x247474382e70366 0x3dc41d8827016e 0x208406988270c32 0x18bc07488a0816f) (w 0x3b2c0208ec3035a 0x1d3c02985c9101e 0x2dc0038889104e 0x1caa05bc0d31042)) (q (w 0x372070c853131a 0xb9c30c823100d6 0x27f442980e1000e 0x6cc0d88827016e) (w 0x20ec02985c9101e 0x2de41080d301ee 0x209c05b8a6710b9 0x23cc40d40d39042))) (q (q (w 0x7a069cf2d01a6 0x62c30c885d0426 0xbdc0e1859f000e 0xfbc0298361101e) (w 0x2dc06988271026 0x63440d40dd9042 0x291c1b4859f01ba 0x376069881301ea)) (q (w 0x3a84070c5331076 0x116c22b846101a6 0x206a083c557016e 0x17bc0a081eb14ea) (w 0xfac1f786f910f6 0x3a84413821f0c32 0x115c410846101a6 0x3c7a0c7c0b708b6))))) (q (q (q (q (w 0x8cc62e8b13021a 0x3742af85591b22 0xc340e3835d01bb 0x63c4158adf13b2) (w 0x202c17985331076 0x14c1b0880f07be 0x209c40980f507de 0x115c23080d31d42)) (q (w 0x63e41080b708b6 0x63a0d6c619000d 0x28e440d4107820e 0x1cb40f5885d0a4e) (w 0xfac1f78dab10f6 0xbcc08386c5104e 0x20840698ea1043e 0x2dc230845708b6))) (q (q (w 0xf7c40580dc820f 0x27640e3830d15be 0x203c179835d01ea 0x204c1f7805306c2) (w 0xde441080d3104e 0x11840698ea1020e 0x37605b845b08ae 0x3a8406e855701c1)) (q (w 0x116c22b846101a6 0x27f42b740dd816e 0x41e1da8a8481c3 0x2da0c7c9fd0c09) (w 0xc041c240b78036 0x84e08287f8836b 0x8da10fc4d307f1 0x62418842338b1e)))) (q (q (q (w 0x6de0db8bc4846f 0x16211dc1991219 0xf440204059801e 0x9661cf8afe84a3) (w 0x1302131c61f1c69 0x14c1bf42838de6 0xb2631089b6850b 0x14b217bc3e110f1)) (q (w 0x64c38c430187c2 0x2fe0ca80be8623 0xef2031c06900c5 0x6541ab40698e0a) (w 0xc1620683048693 0x4f21a9c5ad181d 0xb64003413d87ca 0xb6e16d800685b3))) (q (q (w 0x1a16ec2dd000d 0xb3400341d383a6 0xb961728006859b 0x1a173c2e7000d) (w 0x183400343578c22 0xdf62fd800686cf 0x1a1bfc613000d 0x181c00343838c02)) (q (w 0xcfe19f8006870b 0x1a19cc339000d 0xb4400342e985d2 0xb3e167800685a3) (w 0x1a042c085000d 0x1e4003407f80fe 0x1f603e800680f3 0x1a0ebc1d7000d))))))) (q (q (q (q (q (q (w 0x80400341ff83fe 0x80e10180068403 0x1a0eac1d5000d 0x20c00341db83b6) (w 0x89e11380068107 0x1a0a2c145000d 0x8b4003422f845e 0x8d611a8006845b)) (q (w 0x822003c231000d 0x8341034209841a 0x79610681e4840f 0x79a0f1c20d03c5) (w 0x8341a241e7841a 0x83610682ec8463 0x88c5e18c2b168d 0x6341d489db077e))) (q (q (w 0x2a3a111c80b01ba 0x206c3a7833905ce 0x2dc413885d0446 0x34c40989fd0e56) (w 0x3bb2111c0dd1042 0x1b3c46742ed84c2 0xfb41f5810b0a56 0x374413885d0b1e)) (q (w 0x118475082231076 0x2dc22b80d308b6 0xbb41df40dd9042 0x68400f42ed8782) (w 0x163c06e82ed0312 0x3dc40d83a910ba 0xf7c40582231076 0x116c2308ea1104e)))) (q (q (q (w 0x34c41080b708ae 0x209c02983ef06c2 0x9ac13140b79042 0x15843fe889b0e3e) (w 0x364414685331a36 0x115c05589c1130a 0x2dc382845b08c2 0x209c01988130b66)) (q (w 0x1bcc0a585d08157 0x3764d6834881a7 0x17442e5827703c5 0x2ebc70882908343) (w 0x12bc25a812b0222 0x214297801f1026 0x168c255844100d6 0x2ac40783df1016))) (q (q (w 0x11842998d1b016e 0x209c0d6845708b6 0x3062111c05307d6 0x204a146c1ad010a) (w 0x88c2b082918a5e 0x346c146801f0316 0x2dc41380530a66 0x116c230845707d6)) (q (w 0xd9c37885d08447 0x202c1ef8120851b 0x70c0a488a085db 0x2aa1a2c0f5016e) (w 0x20ac1a2880f020e 0xde2083c51d05da 0x3d43178ab90ac2 0x2ac0d885cf016e))))) (q (q (q (q (w 0x209c083836700a6 0x16e40798b68820f 0x28d2079c0f50292 0x16ec3828a7302ea) (w 0x2dc20a80f30b7a 0xa44079c107101e 0x78c34f85d2820f 0x52617382e10342)) (q (w 0x5d61ec842f0d61 0x2762176c6f10ba5 0x302c6808ab718b6 0x2dc6c183df1016) (w 0xd1410a89d8868b 0x4621a2c1071052 0x209c146880f0396 0x41c41483ef00a6))) (q (q (w 0x1a6c0ba41198372 0x68417681490d3a 0x4640e1880f0de2 0x21740ca83450372) (w 0x27044c2865f0742 0x2dc1f78053104e 0x46605b89d31036 0x46440981070615)) (q (w 0x48c1dd891c820f 0x18bc2074119923a 0x6c415785d301d2 0x8c437980ab028e) (w 0x41c1f780530e56 0x14cc41d851d0df6 0x14e1488119016e 0x14c19c87b91035)))) (q (q (q (w 0x14cc41d8107050a 0x2400f4053816e 0x6c40d981d9010a 0x209c3958223035a) (w 0x20ec08382850a3a 0x2602980b70a66 0x1bcc05587b911a9 0x20ec14280530012)) (q (w 0x2605b81070a66 0x3bcc414401f8616 0x14e41383830012 0x30d2055c2f718c9) (w 0x20a40838d67004a 0xc0461a41238012 0x2ac091826909f2 0x1f843d4879d0f92))) (q (q (w 0x7c083880b07be 0x1c1419385ad090a 0x2dc029882b060a 0x20a440c80091052) (w 0x123c07f40538012 0x302c4e08a831136 0x18f441340ab8e0a 0x357441580091052)) (q (w 0x203c004882900a6 0x7c01988128013 0x210a004c8270012 0x24ca029c86500b2) (w 0xce413f40598b1a 0x250c6f68950816f 0x4a4012830e81ff 0x40405e410781e2)))))) (q (q (q (q (q (w 0x14aa05ec6db0d8e 0x1b445e981238852 0x5262e785cd07fa 0x5245e986c50245) (w 0x173c1fe840516ba 0x25b401c895e8247 0x5d619c83d48293 0x68616e82d104b5)) (q (w 0x31a0d8c1a713bd 0x50a02bc0cb00ae 0x17643d540c7820a 0x50e35e81150ec6) (w 0x73a0d9c9fd00b1 0x1d2413c41c38056 0x88e297892483b3 0x80c2f6426981ea))) (q (q (w 0x76c2034279883e 0x38a0edc37d0b62 0x39cc08c427f85ba 0x5fc0c18135026e) (w 0xbc01689d882ff 0xa161b78eee805b 0xac43c282551b09 0xa36239826284ab)) (q (w 0xa460468079186d 0x16c12d81d301c5 0x80470042af83fe 0x3dc47342d18706) (w 0xabe157822e85bb 0x7400c80130011 0x1c0f587aa8027 0x23416d827c8033)))) (q (q (q (w 0x7542e6401d83aa 0x38a0eac6eb0caa 0x2002138c27104ee 0x3b5c26b427784c2) (w 0xbb62a1854484fb 0x22b217bcd9712cd 0x15c064808f013a 0x276050801280af)) (q (w 0x8ba180c2130639 0x1c9c143430583d6 0xe04093428785e6 0x7632a801c8617) (w 0x1a4213fc1d304fd 0xc9e6b78e210ee2 0x17341f886df048d 0x18bc123c6f30b9e))) (q (q (w 0x4400b801e868b 0x15c079401f8036 0xf2079c2e5173a 0x342201ec0f3099e) (w 0x27f401340f385ca 0xd161b483448693 0x103a00fc01f1111 0xfc44c4436181ea)) (q (w 0x1bcc2e685d10c5e 0xc7a1bcc5b10296 0xb6c065438185fa 0xde2065c193011a) (w 0x4746ca437986fa 0x1e6213820300f2 0xe2e2d885f914bd 0xe3e413849319d9))))) (q (q (q (q (w 0xe960808b430649 0x40a00fc01f071d 0x265a081c6f30732 0xbf4522438f9326) (w 0x77c32a8ad28733 0x51c1c743a7873a 0x1cc6be8c348763 0x1c8c135871e876b)) (q (w 0x227c0868cb684d7 0x2ada1dbc0a70eda 0xac45f343098612 0x78e0b781e28563) (w 0xbcc627827d196d 0x47450f427d831a 0x28ac1b5827c8777 0x1a13ec18d0e62))) (q (q (w 0x221dec14b06ce 0x4600d8011002e 0x28aa00bcb110f55 0x32200dc9d91c8a) (w 0x2760c98bab013a 0xcb63a783970659 0x4a1e5c2e90139 0x2eac04e83d18996)) (q (w 0xa243a243d585d2 0x9644d64289875e 0xe5419683d5044e 0x89e00882e514b6) (w 0x189a12cce7719dd 0x95c4d5422b8456 0x1dd40288e9e84af 0x98a196cf090752)))) (q (q (q (w 0xc3a131ccb31242 0x1d121efc30d1c8e 0x156409f83bf1096 0xea40c680f50abe) (w 0xf960538eb507c3 0x25d21f0c96d07c1 0xf521f2c3e50a6a 0x193453543d58326)) (q (w 0xfae56f8a3e87d3 0x1db4244890107d2 0x246c4b68da913d6 0xdc41b483a905e6) (w 0x256c1c58bd287d3 0x35dc56f86f90a56 0x1dbc62789650836 0x246c4b685571356))) (q (q (w 0x19bc3a243ed85e6 0xfac3b743ef8752 0xfa41f789ab07da 0x4441b48a5b035a) (w 0x4fc437810b021a 0x3d40c6897f0e76 0xf9429a891b12da 0xbcc2ab85590abe)) (q (w 0xfa636d847887cb 0x21321a1c65f0685 0xf2e3bd89090796 0xa4a1f5c3e50539) (w 0xa4e1f583e50a3a 0x178a1f2c18d1461 0x78a149c5350526 0x1d244d241e38ca2))))))))) (q (q (q (q (q (q (q (q (w 0xa4c2b0829d0a62 0x4bc0f382e2853b 0x191c0b541e794ca 0xf820b5c5b10bea) (w 0x25d429789311236 0x5bc61781e685c7 0x20c4480864d011e 0x16cc74e884d0326)) (q (w 0x4452d877b0772 0xadc5a9801283cf 0x1be452d81e712b6 0x3d42cc886f0836) (w 0x57409a811883cf 0x1934047805d02de 0x136c52d81931202 0x3a74532884d10de))) (q (q (w 0x1b246658cc70cea 0x17fc37c80f503ce 0x3a5c00941198022 0x25920b7c647056e) (w 0x14bc49882e30232 0x155c149829d12f2 0x76634081d88233 0x78e1fe81e309f5)) (q (w 0x78c480848904ad 0x155c0ec895b0c8e 0x21bc52d877b031a 0x24c408c896d1236) (w 0xa4c14e89790a5e 0x82208cc53505c6 0xe7c00e41d9851e 0x464299894e803b)))) (q (q (q (w 0x158447c41198a6a 0x79e47381e391d6 0x18b40ca89ad1975 0xb3c6e242098022) (w 0x25dc2b0892e84af 0x259c2b089288527 0x6541d983d8853b 0x26b45e9817e85c7)) (q (w 0x27c0da825a873f 0xb9405184ff0196 0x12ac25c884d1212 0xe7a04fc011032a) (w 0x4d40ae808f011a 0x242401e800f0236 0x27c2d0818b109a 0x155c437819514b6))) (q (q (w 0x25d408c88f7072e 0x14bc4988011129e 0x22c084400f8a6a 0x94c0da86731b9a) (w 0x6541cb8c9f07a6 0xc4356408f8022 0x57409a816d0212 0xecc4d68dcd011a)) (q (w 0x65467b884d011e 0xe5c2ab8e8110de 0x25d4007801111ee 0x14d44a7852f0232) (w 0xe5c06e8208801f 0x21bc018c0110c5a 0x23dc2ab800f034e 0x253c2f181190a6a))))) (q (q (q (q (w 0x18c0ac400f8a6a 0x65407e813515a2 0x67c5c940638022 0x14cc00740dd8726) (w 0x3f63348a70801f 0x148a084c6650f05 0x60c5ae808b00fe 0x1fe17281950142)) (q (w 0x37412d89ad18ed 0xf408d8135036a 0x168c0c5884d1212 0x21bc0ca8a5b013e) (w 0x253c0088975001e 0x1ab201ec52f1262 0x28403f89ad010a 0x16542d1818b109a))) (q (q (w 0x3c4378195013e 0xf406a894f12ea 0xe840b1403d8022 0x62c42682e507b2) (w 0x24c414b83690b3e 0x25d400789650a5e 0x396a03fc86f032a 0x213448482e50196)) (q (w 0x6543c484ab0972 0x4414b836910de 0x5e40b9852a813f 0x242466580c10dba) (w 0x179404683850836 0x213417283d9135a 0xa5c1b4809f0316 0x1fc37c852f1262)))) (q (q (q (w 0x25e43ac886f032a 0x444a78975007a 0x16142bb8012807b 0x446e5803680ff) (w 0x3c2cf894e806f 0x32c08d8e52813f 0x136c05185930272 0x62c42683cb1212)) (q (w 0xf4173894f013e 0x2ada01ec011032a 0x2c4404fc36f06ee 0xf601e886e8183) (w 0x23dc0c6800f0b3d 0x226201ec94f007a 0x28426280bf15c2 0x67c4808bd31d02))) (q (q (w 0x2fe0088a5b072e 0x133c16f8e81011d 0x21340cf80bf0b12 0x3d4685886f0022) (w 0x23dc297894f1262 0x3a0464a408f807a 0x23c3ac886f0022 0x24c407a8d0b109a)) (q (w 0xf447b852f129e 0x23414f820c811f 0x12a474c81830192 0x2f4c09980a1098a) (w 0x2fe00881931202 0x32e6798d3912b5 0x32c4378a5b017d 0x25fc096810b00d6)))))) (q (q (q (q (q (w 0x213455289790772 0x253c0c680f51a16 0x14bc498803d001e 0x3a041ca408f811e) (w 0x5da05fc011032a 0x143438f86c105de 0x1a0400780f50a12 0x23dc05f89790e0a)) (q (w 0x25e414b8377079a 0x23c01e800f017e 0x23dc2978931129e 0x6e409140bf90de) (w 0x142436084e1159e 0x182c32380f5001e 0x25e407a8d3912b6 0x2fc437800f154a))) (q (q (w 0x253c047852f1262 0x96a007c533007a 0x444d6403d8022 0x2fe0088a8e811f) (w 0x2bca065c0111195 0x4459340d58022 0x4660088b7281bb 0x2ec208dc0110711)) (q (w 0x4409941358022 0x5660088c9e8267 0x36ca097c011025d 0x446ed415d8022) (w 0x506008814082db 0x299a0b9c0111b99 0x443e041778022 0x60e00888de82f3)))) (q (q (q (w 0x5c20cfc0110661 0x441ac41718022 0x8260088c78836b 0x33a129c0110939) (w 0x441c640cf8022 0xa7e008839484b7 0x124a16fc0110ba9 0x440bf43318022)) (q (w 0x68600881a082ff 0xf5a008c011055d 0x2fc0ca82d9011e 0x2f2c3518c5c855f) (w 0x198c10d435985e6 0x7cc0a8438983de 0xe360178dee82a3 0xc3a007c535001d))) (q (q (w 0x7cc05382f30346 0x8bc0de80e28727 0x24a45528966837b 0xf641b48b70872b) (w 0x1d521cfc9850742 0xf36382855b0ac6 0x2f74239846f0b75 0x25044fe896d1236)) (q (w 0x2c621ebc5ad001e 0xa841eb43e1881a 0x256c007894107c2 0x25940078b51015a) (w 0x3c4a0897900de 0x2134172839e8543 0x256c4378cf7032a 0x27f43ac8931015a))))) (q (q (q (q (w 0x1c5c00789410b32 0x1c1467340ad92ea 0x246c3f187f509c6 0x3449885b312da) (w 0x90400789410e2e 0x1c5c00689310aca 0x146469a439f92ea 0x1594382872106ee)) (q (w 0x25044b6891b1e0e 0x25d44ad8631001e 0x2b4636839f0482 0xe7e4ba82a111ee) (w 0x253c1cf855d1de1 0x25d415088f7015a 0xe7e4fe8930815b 0x1c5c0078941001a))) (q (q (w 0xddc1e68ec687af 0x246c4b68af906de 0xddc66c893086ef 0xf5c4ad82410c62) (w 0x2b64ba82a1015a 0xa860078a891281 0xa2c4a040ad815a 0x25e40378965001e)) (q (w 0xa2e4ba800f1282 0x1c5c0068adb12b5 0x2b64498400d8e0a 0x2b40078941001a) (w 0x3172006c28b12ea 0x3a0410440ad83a2 0xf2c0c5899883a3 0x3c4a0800d08ba)))) (q (q (q (w 0x136c03180a28517 0x1fc4cc818b109a 0x250400682e70516 0x9ec33f4063801e) (w 0x242426d81651602 0x2664031818b109a 0x3c4a082150516 0x65401982e7035a)) (q (w 0x3c4447b800d02ee 0x250408a89fd1262 0xf62031c965001e 0x24c4173875701be) (w 0x2504741800d0a6e 0x26d43ab81d1001e 0x23dc0068063129e 0x1fe0c58dc680c7))) (q (q (w 0x136c0b48b0101a9 0x250431e800c81bf 0x364378063001e 0x1c145198d2b0e41) (w 0x59616489c080c7 0x1fba006c2a10019 0x7464cf8c631b22 0x2fc15782cd01a9)) (q (w 0x35616c803c817f 0xa2e2cc8759017d 0x252150c3c5160d 0x23a1bbc6530caa) (w 0x23c76642a18542 0x5fa0a0c62d0282 0x6bc114417f811e 0xee0b081db0076))))))) (q (q (q (q (q (q (w 0x5e20b9c58702e5 0x14f400641db8132 0xfe01f89428453 0x217a1e2c53b0019) (w 0x239c3a5833f017e 0xfc4fe83c51266 0x87a1e5c00f001a 0xf1449980391aba)) (q (w 0x3401f89fd0796 0x131400943cb801e 0xfc47983ca87af 0xf8a1e5c00d001e) (w 0x45454181071e0a 0x221f0cc6305e6 0xf2041c08300fa 0xa0449a43e3983a))) (q (q (w 0xe561ca89468503 0x27c567879b0719 0xe449c893b1a4e 0xa5c179800f001a) (w 0x24ec47f850d067a 0x158407a80391272 0x3c1e583c51246 0x248c07a8393001a)) (q (w 0x3c49a893b1272 0xa5e1e2800d0072 0xe840c580f31079 0x28ac4c2812706d2) (w 0x854473833f022a 0x49e172882c81e7 0xf1400689fd01e5 0x16a2079c2970796)))) (q (q (q (w 0x3407989fd0072 0xa5c4e88297078a 0x31b41ca40f3878a 0xf1438b800d0072) (w 0x1efc079c3cb01e6 0xf2c38b894d0dc6 0x3ce11480f3078a 0x23a412480cf10c1)) (q (w 0x33e00680f3001e 0x33c00683e5007d 0x14e449a4229801e 0x3c491800d0452) (w 0x33c29e82808453 0x13f4007800d007e 0x1a041b2400f8452 0x82a006c00d01e6))) (q (q (w 0x3a067c0071602 0x3c544800d13fa 0x3e0bb8866801b 0x3002079c2151b01) (w 0xdec3d0824303fa 0xc5c08687bd0eca 0x82e13280a707ba 0x29c55b824f002d)) (q (w 0x156c64e87e0802f 0xdbc56e87af0ac6 0x14412742298e0a 0x926424830c8487) (w 0x3ac62e82671c39 0xbcc52a830d0056 0x984754402b814e 0x1b0c66184ec84cf))))) (q (q (q (q (w 0xa060e7879907ce 0xa5e16287bb0fb9 0xeea072cd9101c9 0x134c4b343178b2a) (w 0x2e2c07b88f0867f 0x23a21b2c6250c42 0x434196437b81ee 0xa14184432d950e)) (q (w 0x35616680d48613 0x1a2c34684ab19f1 0x11cc4418816871b 0x2c9211ec42d047a) (w 0x504047857507a2 0x1d3c37681990806 0xb9c3a784d5072e 0x3adc16841418706))) (q (q (w 0x1be42c3839702ba 0x1bb43a7814110c2 0x576375816a8283 0x1aa20b5c2f7128d) (w 0xa02168c61f0c46 0x28cc07880eb0b36 0xbcc3828a2b14aa 0x113440a42819a02)) (q (w 0x207c0fd42f78fce 0x8263ab820883f7 0xf221c9c6211381 0xe565e58a130fd2) (w 0x30040dc81a10609 0x6c18689d9068e 0xbcc58f41a185e6 0x14474f8248860b)))) (q (q (q (w 0xbcc1ae83a9195a 0x4a1e2c0eb01e2 0x313c26b43c9898e 0x3c2c4a843cb85e6) (w 0xbcc08a830687a3 0xf9e72188f8860f 0x4860f98ad70241 0x996515826513b1)) (q (w 0x6061b881811961 0x70e52a81c31455 0x20fc422845f1085 0x1e6c31381c287d7) (w 0x1d120e1cd91156e 0x70c1f6c669075e 0xf7c028820a8387 0xbcc4ec8a2b15be))) (q (q (w 0xaee15d8a6287df 0xfd630d8b870d21 0xfe666185b50d21 0x166c2dd86bd0a91) (w 0x111c1fb83f90d06 0x1cf467b82c507ea 0x1ed43d887d30cce 0x2b341aa42c58f4e)) (q (w 0x12409582c500fe 0x2c4452a81310f56 0x2adc00b86270f1a 0xaec1d687b10f5e) (w 0xfbc07a80f101d6 0x11d2162c1c305e6 0x1a4436180af0b6e 0x27ac30d87e5096e)))))) (q (q (q (q (q (w 0x1a1405c40af8f5e 0x1af42dd83f58d06 0x111c2a4808907ee 0x1f4c333873d015e) (w 0x2263d7877d0f62 0x151c4f5861b1bfd 0x2bc2588494815f 0x4ac0c8808900aa)) (q (w 0x4c43d5804f0092 0x1e545888a550ad2 0x5c31388050f1a 0xeb43d887af156e) (w 0x3d407880eb0576 0x24d2027c2f307de 0xb74492408986f6 0x70c162804e815f))) (q (q (w 0x90c53a404f87da 0x70e09f81318752 0x3c407583a90575 0x13e027814d0386) (w 0x155c4a98c690415 0xf7401881b70222 0x24a44ca8ab306d2 0x1d3c1798867001e)) (q (w 0x3e3df896711de 0x210a0a6cd910035 0x23b44328937044e 0x1cc40e581870316) (w 0x32240a6835f0416 0xbcc4ec8a2b0372 0x23a40a0842a8387 0x1eac024812b0a5e)))) (q (q (q (w 0xeb455b80171622 0x3ac078800d0576 0x13c3df800f0386 0xd4401841418512) (w 0xb9c3a7834f10be 0x3c3df814111ce 0x30944a1400f809e 0xa240a6400f801e)) (q (w 0x2141ea403181ea 0x3e018800e8283 0x2512018c533128d 0x82c02688ed01ee) (w 0x2acc0ae83dd0222 0xbcc29780af132a 0x14cc4a840318062 0x1efc00780890062))) (q (q (w 0x14cc4a6400f809e 0x14cc4204031927e 0x6e411782e9107e 0xf040c4811f13b2) (w 0x7ac1b581311786 0x29d454383410492 0x3437d82f30752 0x5ac01883830772)) (q (w 0x2fb4007804f1cae 0x14342af813c801f 0xc6c0168ba30a16 0xd3c009403181ea) (w 0x1d3c4038a5b009b 0x13e473885f05ce 0xea453a81eb1441 0x8dc52d814081ef))))) (q (q (q (q (w 0x29c007413190c6 0x14bc494400f81e6 0x576132813d81ea 0x80425384a307c5) (w 0x16c44df845f125a 0x5ae20d83850df2 0x16f413385ab0625 0x249c31a81c714aa)) (q (w 0x1efc047819502d6 0x14bc473804f10be 0x97413280f501ee 0x3c0ae841b070a) (w 0x99407a8c24809f 0x4a027c00f009e 0x9e40f486790716 0x8040418009000e))) (q (q (w 0x5a401d8ad1059a 0x6540bb839702da 0x9740c0886111d2 0x3d44918587070a) (w 0x1bc007826501d2 0x3e006804f067e 0x13c00780f31285 0x3c2417d830c801f)) (q (w 0x4f44ec81c1065a 0xee05382f312be 0x29c17982ef0659 0x54270801e809f) (w 0x68c1038df510d2 0x24b40f5829b0946 0x117c64489af0bf2 0x29c2d886eb137e)))) (q (q (q (w 0x4f60dc841b0df2 0xc3409e895505f5 0xbcc784898d13b2 0x8ac52a416b8a5e) (w 0x3c2422f813d0cbe 0x14bc0b580f51256 0x249c17d8920827b 0x5ac07a892b027a)) (q (w 0xec2978f0905e6 0x17e4168413d801e 0x4f420d80f7009e 0x17ca01dc00f0076) (w 0x197c0f581590aa6 0x24641338217107a 0x654047829f0f7e 0x106c29788e710be))) (q (q (w 0x13c52a836904c2 0x1bec740826501ea 0x6ec11f825d001a 0xec007815d0df2) (w 0x3de26783d68077 0x4f6375816702dd 0x26340d1810f12b9 0x14bc49980f51566)) (q (w 0xec4b38971123e 0x6e4770403b801e 0x43e4c689d9126e 0x62c16084b90175) (w 0xecc0ac40bb80ea 0x4dc05d883f02e6 0x5840ad87bf010e 0xe5c2c3819502ee)))))))) (q (q (q (q (q (q (w 0x1bec740810f01d2 0x43e03788e9001a 0x17e40ac8ac3011d 0x24dc41f83470b62) (w 0x342c1b48e450372 0x3d44ca8ab3131a 0x224430810f1246 0x13c7848e8111d2)) (q (w 0x1bc49d800f0df6 0x13e006803b067e 0x2a0c1778ed5138d 0x318c1798bef022a) (w 0x13c01d8943001e 0xac133822a801f 0xbcc1ae86610f8e 0x300c25c82968057))) (q (q (w 0x188431183151d92 0xac227823f048a 0xf7c1ca403b8d02 0x29c1798a2b0036) (w 0x6c6c883048037 0x30e429481c70396 0xbcc1ae80a70b5a 0x23b40bb88648037)) (q (w 0x300a027c4fd0036 0x314c0e583f70e2a 0x188431189551886 0x13c30f844f0892) (w 0x13f401d87bf0066 0x2fb4015403b801e 0x1f2c327808e809f 0x21940ca82e307b2)))) (q (q (q (w 0x1d3c1738397036e 0x3d40d0406f835a 0x3437d834111ce 0x6c07a814c821f) (w 0x6b42eb810f00de 0xd7401d804f0f7e 0x25fa037c00f05e6 0x6dc0c389551c7a)) (q (w 0xb9c1d0836907b2 0x23c43a089950e9e 0x1bc31286211256 0xec007804f0f7e) (w 0x1be52d809c8077 0xae019802b0f7d 0xee00686cd0075 0x3c01d8cd50241))) (q (q (w 0xefc1b583ca8077 0x3ad41d48a870302 0xec0c68731014e 0xdac182403b801e) (w 0xbcc62780a706e2 0x97c1d18304813b 0x2741e183bf14aa 0x313c053818d04fa)) (q (w 0xd7415c409d85e6 0x2bc17989951566 0xd944a440af8a5e 0xb72057c0af021f) (w 0x137404489fd000a 0x2be00680af0113 0x19b40f783af14c1 0x11d43b384528243))))) (q (q (q (q (w 0x1cc20a6c66b097e 0x198431f814d0312 0x2b7c01485691a96 0x1db43f88803005a) (w 0x14409f8da91ad6 0x2764515835d1796 0xbcc1d48181078a 0x3c01d80af1d6a)) (q (w 0x19b41d58744827f 0xbc4c5850a829b 0xea40c08ab306b2 0x4fc07a814d1d6a) (w 0xbe007803b015e 0xba01dc1311299 0x25c4015402f814e 0xac00d895c8057))) (q (q (w 0x24cc28e800f12e2 0x25c404e401b805e 0x6e017800f0036 0x8540178971060d) (w 0x274017801b1286 0xae007802f12e2 0xaa057cb9d0011 0xbc00d89431cba)) (q (w 0x13c007401b801e 0x2146fb812c8057 0x298c0f5800700d6 0x2acc1ae83df0372) (w 0x6c00780f505e6 0x6b447c82e712e2 0x274017802b12ee 0xae007802f12e2)))) (q (q (q (w 0xac48f897102a1 0x3e017800f0036 0xbc00785511265 0x13f429981528037) (w 0xbc007801b12a2 0xbac11d80ae801f 0x1ec02b401b8332 0x464015cb9d0012)) (q (w 0x1a0c539402f81ee 0x1f9c2ad8cc31382 0x73c3fa80030d86 0x126404f82290f36) (w 0xbd451589d905e6 0x14bc49d404f8e0a 0x2c4402487aa80af 0x27c14280170612))) (q (q (w 0xbdc66e40af9456 0x2074057800315be 0xa1404f87a7009e 0xbd451582f30932) (w 0x13f402b804f8e0a 0xc2098c00f014e 0x28ac24c804f0452 0x24aa018c70505ea)) (q (w 0x195a09fc61f06c2 0x1264053804f0062 0xc60078131027e 0xf641b48b710501) (w 0x1c5c37d86810eb2 0xb94027c00d0b32 0xe8403f88e9107e 0x124095818700a2)))))) (q (q (q (q (w 0x4c629781110f56 0x20fc04280df0281 0x218206fc52f11d2 0x16ac06f88671676) (w 0x4c43df82f70d86 0x7ac024812b030e 0x44403f881d0f56 0x15c00b87a7156e)) (q (w 0x364468082f301d6 0x3d4078870505ea 0x15e007803101d2 0x13c2d582f70d85) (w 0x12417285ef0256 0xe843d5883d03d6 0x144088807f103a 0xe1437c841b032a))) (q (q (w 0x248c00b87a7156e 0x4fc49488e710be 0x34046c882f500ae 0x3d4007870505e6) (w 0x5e01880eb01e2 0x2e4a5800b1da1 0x3c1f280f3002d 0x30e403b8308802f)) (q (w 0xc2a018c5ad15be 0x29c0184049814e 0xc668082f306ba 0x219400dc4db0035) (w 0x13e47680531086 0x21411d84db019d 0x239c42f883d05ce 0x6b4018804f0066)))) (q (w 0x61c0c587bf0cae 0x1dcc0248c6d0372 0xc143b58ab713b2 0xbcc1ae80a70bae) (w 0x18cd911a02 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,139102516093015),(3,8560081975006121230376),(4,9798992004),(5,563003285574377493),(6,983093),(7,1015861),(8,574460400068223070638363279400),(9,14631420108),(11,56081603010600),(12,70124191530227547131674646),(13,1085473623739875473),(14,1139536611417137192),(15,4990067040820483950265170094342276),(17,2147663877),(19,8301998720050741059670),(21,72543592894139378101797009),(22,4630945797),(23,72543592826590881249378449),(24,37782843036624880363020328),(25,16175112405),(26,1031445275242807444),(27,544755279439127159662217257104),(28,2040039),(29,626465367656905245967033630753),(30,12483674284),(31,136903559970902),(32,140754468642868),(33,7231862348606625349765),(35,1139543211977056444),(37,9335137994716412035158),(38,9445818460257711128752),(39,1085492861233266704),(44,138552828133460),(46,112710613344391),(48,1117018615964434484),(49,309517049897745088701331423292),(50,12684369985),(51,8892362090996094992468),(52,68723839303727),(55,626470505592070997692027904136),(60,8523364123394603802664),(62,9195020328),(65,9799016488),(66,9731907624),(68,1139528361589866560),(71,106115691282591),(72,55529901105197),(75,1216014784571498502),(78,477438191860195381),(79,14610384314609596538926),(81,74961075454362627395952760),(83,67),(84,1126006022265364532),(85,37783064411067314753691714),(86,1360489753949740826835653264544003888588881924),(87,20771337622117014836990202774332538884),(88,1013427576855535702),(89,20771662167917444566882210275131826196),(90,532502),(91,76170222711448091618607144),(93,508960086958415884),(94,138000320208948),(95,1153027619828260904),(96,309517048790809822844986515460),(97,62870046294216368882516103),(98,7674638250120938897544),(99,959372835851370548),(101,12685000756),(102,16711688304),(104,50583642480708),(105,8560320698773867495464),(106,106115355779112),(107,67076719501344),(108,307041169819187842248950251586),(109,8080543202377630646412),(110,9445602263833815277713),(112,68177841807427),(113,8560118009300698333224),(114,4612163432976795156521),(115,32038969419713175794016260),(118,16107708528),(119,7583957039),(121,56080931921960),(123,14631444625),(124,170159960956067965043934930056443020656686),(125,8117414157133750100020),(126,2535581008456939921866618655162412),(127,138552827412576),(128,10000310324),(129,1031422182813761588),(130,14295408692),(131,29140413759493),(132,2292184664061616232033422217265196),(135,876640),(139,5838979091),(140,106115355779217),(141,77380587633869974691758132),(144,6912598057),(145,5030621959530304079452301425893496),(146,127558851682369),(147,869292045465092112),(151,9335151509363248971948),(153,119861197504711),(154,132504104681649),(157,7859236316688711581841),(158,9335137995816192106684),(159,954831847660724277),(160,1085487367635214376),(161,56631493320757),(162,136901613223976),(163,12953559092),(164,8053940326),(165,125905154768936),(167,9335151509363248447573),(169,138552828133500),(170,8117414157132810461236),(175,544759510864026309691983413388),(177,68727060881470),(178,309518863507835436230939000878),(179,1085494519158989007),(180,8080633274370245255316),(184,9335137974922450829364),(186,77378373754336014173110312),(188,7121240437007173427342),(190,7932964730244871258176),(191,549703714459905872630597582968),(193,76473450290568017609179296),(194,139104328851662),(199,68177841971287),(207,132503634845841),(209,3911007010341641306149),(211,1157564208629350464),(212,131957302001805),(213,508960089911697440),(214,16175145000),(215,1130524467044843668),(216,76473450452714096868393024),(217,138552828133463),(218,5192893615759947253175826593030303),(222,70126183868681498664402984),(228,486444291670253573),(230,8117553797861739757620),(232,32039744250518266005602308),(233,95118829191208),(234,9335097462319832473640),(235,90718635196456),(236,126455716831273),(237,7121240437007173427335),(238,35738289020960),(239,125905692565556),(240,125905155432500),(241,9298167925025503092800),(242,1026915284114505769),(243,9298167936027263213632),(250,8892199939422297325608),(251,32038895682285823443959815),(252,127008962699389),(253,1783492530165039182),(254,10847144907794660253702),(255,96218475716648),(257,127004801294376),(259,95668719894569),(260,1085491218207932575),(262,8855301943827497320489),(265,81922609545268),(270,37936372719621),(271,1139537163924963430),(272,508942496182009897),(273,123159731503188),(274,9002857882567748657204),(278,6789194543930004275240),(279,8560118009300832780328),(280,136352328261673),(281,1004420928095117408),(282,8560118009300832550952),(283,123154966519841),(284,6912925718),(286,20771459301727517779339259157986746389),(288,8389533775),(291,584377824689692690899568074804),(293,32039928803546090068017158),(295,262474118076930293647676858374),(296,139104932765748),(297,8892321541560777040020),(298,14905446628855235551270),(299,52896408282395678191190056),(300,5132053817309532422778026429218980),(301,9445602261633114185780),(305,20771459333908819869865572055300554793),(308,1008924520473862165),(309,68727664771117),(310,1117016417008885846),(312,8744801627218558124072),(313,131955690438742),(314,2292174759634423112335914890182688),(315,62127776178221),(316,1071984270166253608),(317,138554371768461),(319,72846340749789057327202344),(321,70126147029240944149037108),(322,68723436593172),(323,4612190472168892964884),(325,623996742055954216832398532648),(326,33853944789828779494457388),(328,53199119357156548477509672),(329,9298239993615932465245),(332,1139516821147476020),(334,9298194957618987671645),(336,544751955003853216873008234641),(339,16913473660),(340,14610298719827592028177),(342,563008234047897652),(343,9445602263833815277608),(344,562985690569449504),(347,1099010815733571789),(353,7583834129),(356,277332120254960645426268094510),(357,136903559790678),(358,106114751782952),(359,97318524297256),(360,125351506649129),(362,633901773896676373164203671724),(364,106114751766568),(365,97318390079528),(367,139104396026049),(371,132504104607784),(372,132503030603816),(374,53882311630898),(375,29140413915141),(378,8187715631),(379,983035012037616763796959420434),(382,12550823988),(383,123155906043937),(384,6936804524215174332468),(385,9003074083391570321572),(388,2535563663694018889314653077307396),(392,66498779238544155729772657),(395,9076766473647597805703),(396,101715899752500),(398,846777896022474804),(399,9002857885867223318580),(400,9002857885867223187508),(401,117661972430864),(402,9002857882567748780084),(403,20771479613851611308985580402705285164),(405,68723839295520),(408,118210855846020),(410,62129319714838),(412,106115287646248),(413,136902151184436),(414,309519165886922851918858076226),(415,1035945570361876582),(417,1085494518219063407),(418,574473395282612384192801513524),(420,8301998720050741059669),(421,4094124054),(425,56631627087879),(426,2292184664060767528668248936874000),(427,136904835899432),(429,37782843027600637939752982),(430,6912622639),(433,1842190506357235744),(435,132506789388328),(443,9335119980312466137220),(444,69823915254531130474790952),(445,123709420126272),(446,128108608659496),(447,15638241320),(448,9002857887516893413428),(450,15638257704),(451,12685107252),(452,56628003282952),(453,139103724937421),(454,48362382979952464219717740),(455,72543998632441403465932852),(456,131955623329879),(457,1024107),(460,74357940935341591244529716),(461,68727664648261),(462,16980090932),(463,136353669906519),(466,73752592410659409078820916),(467,9335083922380335226932),(472,72543998654959401602785332),(474,47831977369605),(475,14942299595602198052868),(477,74357129229057803783757959),(478,72846230033291969760231464),(484,626470505961059945454511587487),(486,2535581006945450605951157124153388),(488,1008874494372872279),(493,67077793439809),(496,477438191189196853),(499,7896071222853985009728),(500,1139540462862303411),(501,8781298753513892528144),(506,34156250072199343877750792),(513,77380144655278989489987729),(516,1026937276964839556),(520,1468220762757849094),(521,1468229558850871302),(526,8302025731200527794228),(529,126458200227942),(539,125908847075475),(541,1098981124422664244),(545,131948576514089),(549,604183958513105492052617633812),(552,56631627472937),(553,15053020595190753755202),(559,130857387729111),(561,544755279439118145865087320196),(565,67627347927078),(574,139102516609076),(578,68726255534125),(581,477434892654387221),(588,68723033874452),(592,2515298598550835422096582739853378),(594,14363033758),(605,14462679743887972073488),(606,540389003854550648213962006995134970904580),(616,9335137996365679403184),(623,9482766002593492795444),(627,1139536064412590180),(637,132506520756388),(640,2751725575),(677,9002857885867223064628),(679,11207688214),(691,170159960956082823346942273597896275738670),(694,138552894382177),(710,117661972275284),(723,132506654007318),(727,138554573168781),(739,1085494519158644788),(750,508966138030661649),(754,8855513612460160712849),(755,62128917061673),(757,1080990919531618510),(760,55531042119757),(781,279807395833728110513388732462),(788,563012080190865453),(802,3911146629078525935638),(812,58280626364448),(813,1135039063399170220),(814,1135037413527748780),(818,62129319985199),(824,1736791),(829,17614360282423148789742580150055354372),(830,10323093142498381414015388257716680938910694653958),(835,139100905013300),(836,1260143205871222160963544363496460673119043590),(844,4169419072053908414486),(851,14905446628855503986720),(853,9445818464107210014865),(870,16979533911),(874,1112493574183149727),(883,15504023639),(884,101166680678452),(887,16980549684),(889,16443547700),(890,16443416628),(891,6936696435076211245108),(894,1099010815599329485),(900,123159664394325),(914,1153060609606778932),(917,1026874047126208553),(920,3557031941),(923,1153060608667254972),(942,864795043981426740),(949,1751958533056086060),(951,1842008532686258180),(956,846777894210412596),(957,1117025213370474616),(959,3318031),(960,8187830325),(962,14905446628855839596585),(963,9335178527112722612397),(965,9445872477611964604468),(970,3318049),(971,3350817),(977,3252519),(978,3763487110844574400551),(982,14499618272979467206722),(983,1819512527466643500),(984,1842030525603495980),(988,6510313537),(991,16107044928),(993,1022420481855488052),(995,901179),(998,15089733912412425437188),(1004,3252551),(1009,14610298737421724516418),(1011,14647120165776485146642),(1014,1022418281489924148),(1019,224307217989731),(1022,563017030140862524),(1025,3318109),(1027,139104395829441),(1050,118208171499572),(1052,1153060607593439420),(1064,77380587498732847335899188),(1067,123159665344608),(1083,77379074744119408820912144),(1087,68726255427661),(1089,1002760449472315026431912878101),(1097,35738288988177),(1099,1130530513351917630),(1101,68727664812109),(1102,515041091276029763119016378432),(1105,1031425481684066356),(1120,37782842955542493542031392),(1124,140754468692020),(1133,1098981675520647220),(1136,9335097462319832473652),(1137,37480611554694129089265696),(1145,712769),(1150,139100570148916),(1155,1044961022799028276),(1160,62126769553425),(1161,508960088569397265),(1162,7637744768021773295752),(1164,62125158727697),(1195,68725315878991),(1205,2751627271),(1207,9150454357554480742416),(1209,515041091276029763119016345664),(1213,8560329696077518348423),(1214,1139548160517644476),(1217,959370087072161844),(1218,1024062),(1219,5839167510),(1224,8892375604550803234868),(1225,131951395651636),(1229,67077793439806),(1230,9335083949869669654580),(1234,116556286443604),(1236,8744711522236567945300),(1237,123314344747336099095494722),(1242,1116981226327769152),(1244,262470492332633250670230126598),(1247,127008962699430),(1248,1024110),(1249,8389255183),(1251,7382687766),(1254,8389509182),(1256,123159530176599),(1257,1024065),(1260,3557064724),(1261,4362469408),(1263,9445872508951536042172),(1264,1153060608666992819),(1274,5839044670),(1278,712789),(1279,7584145470),(1287,8560329690578685386887),(1289,745534),(1294,1085462628690698376),(1300,4362567712),(1301,4026966036),(1302,62126769381408),(1305,8389361724),(1306,8389492796),(1308,4362485798),(1309,108308070047826),(1310,486444291267928132),(1313,1044961022799683748),(1320,623995533130310267332200071364),(1325,139102919516319),(1329,4161183782),(1332,56631627194409),(1337,8389492828),(1343,62129320009769),(1345,712774),(1353,8254922790),(1356,130300517498972),(1357,604184865318429912086009036892),(1358,1787965337157812228),(1359,35736879628305),(1363,7121298999747529801887),(1369,5704687652),(1371,1783483730447679532),(1374,25389877416324768745963524),(1379,47832312913940),(1386,8389484636),(1390,68727060865116),(1391,454892702778163205),(1399,563017031214342189),(1406,62129320009773),(1408,72845455265533977341075592),(1416,218257487486980),(1418,12953329760),(1419,563003285574426644),(1421,62129655570480),(1438,14831853600),(1440,60480052568102),(1442,56631627399206),(1443,37480611392548597437677612),(1444,12953329680),(1445,8781650092015765151889),(1446,7584178224),(1447,6494006103054195196039),(1448,136353804877944),(1454,9150553421901131186296),(1458,117661972824128),(1461,46730720731144),(1463,136902083256384),(1464,68727060865084),(1467,563012082607079492),(1470,16711680064),(1476,136902083264576),(1477,8188182593),(1487,32038895677780574549164076),(1491,8228216242957416915008),(1492,436895898266763281),(1493,8892253978219376681096),(1495,53332421550112),(1499,53198897996225465208152199),(1505,401455),(1507,81919321194564),(1509,507923),(1512,47833453936662),(1513,9150589481488032718968),(1515,62125158744081),(1517,477416199211614252),(1520,88521356869648),(1521,56631426072617),(1522,15100198979),(1532,508966138433806377),(1535,7584178256),(1536,4094124070),(1539,68725986992160),(1541,1024047),(1544,56628070391844),(1545,118210385576000),(1550,8191210155471317229710),(1561,35737282281494),(1566,117660630098006),(1568,46731995906053),(1572,454917444138770437),(1579,55531578957860),(1580,20605184100368234123130393486312914948),(1581,982956430162043181591093911573),(1583,56631426162767),(1585,712723),(1588,55531511914501),(1589,563017030878896181),(1590,8389533799),(1591,66800826099900788803485832),(1593,712742),(1597,62128917282833),(1614,8188207183),(1619,712771),(1621,9335178535360133562461),(1622,4362485782),(1626,62129319895062),(1639,70125593703468927250366550),(1643,1062977070777933988),(1648,11878801468),(1650,7382482966),(1652,7584145473),(1655,9335137996365948010660),(1657,139103590523025),(1658,8855365009064680710278),(1659,7584096273),(1662,1022438075987951764),(1664,8389042221),(1667,62129319895081),(1669,53329065574417),(1670,252559716987521837668862312452),(1676,1842018981268160520),(1677,1008926177124515936),(1683,6912647215),(1684,454892702778335252),(1687,309517049787042102961597030453),(1688,13503521126143398363185),(1690,5838979125),(1691,1139543212245614785),(1693,105561505751093),(1701,901185),(1703,56628070391816),(1709,309519165997544756919495245870),(1710,6912925737),(1712,4575269945379064758316),(1713,126458132217952),(1716,55531914371117),(1720,6912720937),(1726,26391030702085),(1733,16912310364),(1734,46732801286149),(1736,59),(1738,59847953106111429574983815),(1745,7121289990347640266801),(1746,74961960997161203802169446),(1751,8389271631),(1759,562985691710447648),(1768,1139532215585603648),(1774,1135030815450693718),(1780,67077793103919),(1787,1134986279256858657),(1794,9150598493085333971064),(1795,1116971880478941217),(1799,67077793480751),(1804,5111771407403501709985382514794660),(1813,97314363261008),(1815,2535563671855448907461402672087084),(1821,7584145449),(1823,7583948862),(1834,72241841050086833722220694),(1836,53329065590801),(1861,4169464099250867585028),(1862,55529364168745),(1867,1139544861982810300),(1868,7637672709877039988872),(1869,53331615809553),(1874,47831507533831),(1877,262474119257666047147430453287),(1880,1783483729977917484),(1882,876609),(1888,7305658338148367868039),(1902,626472622134718654160500687036),(1904,127008962683044),(1907,1010196854899879905402200621122),(1913,15571148887),(1922,6107619350),(1924,3557154857),(1934,463926289976598566),(1935,7382507542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc449d852f027d 0x1261bf8cd68063 0xc60078031002d 0xc41dc8d3b0139) (w 0xf82018c017001e 0x14638283931136 0xc2029c5631dcd 0x5e007801700a2)) (q (w 0x1c14018c2f5015d 0x1cc401840578932 0x3c05384990e0a 0x25c1fa8a728063) (w 0x1f9c22685431382 0x7f4361819114c6 0x1fdc3bf87950f46 0xc00080250052))) (q (q (w 0x2b7c3d887af156e 0xbcc4ec82f500ae 0x2cc14284990e0a 0x29c5158057005a) (w 0xc400b800f0e0a 0x24d413688e88003 0x36bc4e180b8805b 0xb1c17b82871a5e)) (q (w 0x1e543d986c30322 0x9401488250fee 0x1ebc55b876b0006 0xbd402b8adf0f62) (w 0x29c1798a2b13b2 0x414284990e0a 0x600b800f0062 0x14cc001c2231269)))) (q (q (q (w 0x3400b86fb005a 0x62000c00101ea 0x2b7c1848b1100d6 0x19c0d682e7128a) (w 0xa1455b82f311d6 0xd7400689d90372 0x29c24c853305e6 0x38bc33589c08033)) (q (w 0x1264179835d050e 0xb40538019050a 0x31b43df800d0df6 0xb429982688033) (w 0x3437d80010032 0x3bca000c017001e 0x3cc000400d870a 0xeb408380ac8033))) (q (q (w 0x4540a18d271a02 0x1c1417980a71a6a 0x600780010032 0x200cc5331275) (w 0x104a000c017021e 0x13a4782851f0226 0x274c0004017889a 0x26fc4944001801e)) (q (w 0x249c0d181eb03e6 0xbcc4958d29061e 0xdbc62d809e804b 0xbd4012802981ca) (w 0x2f9449589231a02 0x9c47440258e0a 0xc2410881a2804f 0xbd45598019005b))))) (q (q (q (q (w 0x3d405384991b1a 0x429b8705004a 0x3047464019801e 0x9617982ef06b6) (w 0x13c4a280291a15 0x3c243828781004a 0x9601982d11a02 0x1c143c0802d13b1)) (q (w 0xbcc1778d011e12 0x3c2438287810052 0x15b449d40299a02 0x438b80291292) (w 0x18a00cc00f0032 0x47c3608f0512ae 0x1632014c6a704c6 0xb629b851d13fa))) (q (q (w 0x8f423988830051 0xdcc5198c6b00d2 0xb400c40298e0a 0x1f6400b402d801e) (w 0x2c44d81fb0592 0x1c1460589c100a2 0xa401289248017 0x2b1c07a800b129a)) (q (w 0x4540e8400b8726 0x2bbc1c98ac701e2 0xb43828ca70016 0x6000800f0032) (w 0xaa005ca9d0551 0xda4670400f81ee 0x4a00bc04709a2 0x10200cc1690276)))) (q (q (q (w 0x9600085990ebe 0xa6000839d12f9 0x250a012c6fb0049 0x41cc402b8a5e) (w 0x454322402d807a 0x25c448f8031831a 0x37744a840478056 0xdf40924047808e)) (q (w 0xcc4bb8335067e 0x13e02381150a3a 0x2f2c19b80551d15 0x4541d48f1f13ea) (w 0x25dc028c2bf076a 0x11e023804f0066 0xcfa027c339018d 0x147405b8d5d0dce))) (q (q (w 0x4015804711f2 0x11e166803c8057 0x3c37083a506ed 0xf3c01a81610052) (w 0x10dc0ca81cd035e 0x161c23e81050082 0x41cb84010de6 0x14bc0198861004a)) (q (w 0x24d2012c02b000a 0x1429780250a6e 0x69c02040258056 0x182014c0010772) (w 0xfa012c001004a 0x14ec012402b91e6 0xd621d803c804b 0x62020c7c30b99)))))) (q (q (q (q (q (w 0x9ca02bc001028e 0x31b401240618066 0x14bc1bf8cce80c7 0x1840a585b300c6) (w 0x402740638002 0x29c11c80aa809f 0xcc4a64067822a 0x18c012839300ce)) (q (w 0x2a0c3d28c7280c7 0x4541208cb5130a 0x33f42c2865a80d3 0x9438b81050206) (w 0x12452180010dbe 0x1a040a5840106fe 0x12629b80630002 0x24d2030ca2d00c1))) (q (q (w 0x1840c685370a5e 0x13ac29040618092 0x18e08a80a7153a 0x18c55b80330885) (w 0xcac0118ea50562 0x8e01281151866 0xcc02885371299 0x1240308023031a)) (q (w 0xce01987be8047 0xcc2978c6d1271 0xc6400c4061804a 0x28d412d819906d2) (w 0x11543178861107e 0x6e452885cb1232 0x14dc77085f90eb2 0x1c5c37988e90802)))) (q (q (q (w 0x16c401280330d02 0x4024802300c2 0x19e401e40198a5e 0x4dc212808d0952) (w 0x5842c884c90142 0x15f402b841d0622 0x40d28105028e 0x1861c9806680af)) (q (w 0xe4c639889b1d55 0x358a031c7051506 0xcc12080630dce 0x946ae81151e0a) (w 0x6600c80230092 0x8e519828d1469 0x91a00cc53b0031 0x9600086f31956))) (q (q (w 0x191c67786d7073a 0x29ca024c0010067 0x7cc2354077868a 0x1ff203fc66107b6) (w 0x1b7c081407780ee 0x10204bc0011322 0x38c379826f04e2 0x1ce2020c0010296)) (q (w 0x33bc36b8065167a 0x16cc4e989331352 0x1a040c680190de6 0x19600083670296) (w 0x1ac2d18d191355 0x7ac35983bd0956 0x1f1c60080d70cbe 0x274c3ad8b47069a))))) (q (q (q (q (w 0x1241528bc304c2 0xea44ed8eb5077e 0x52c0c683b90b32 0x126000806506ce) (w 0x41b3814b0065 0x12605380488067 0x29c4fe892b0061 0x1ae03d80c480cb)) (q (w 0x20f405284db033e 0x84c0ef8893025e 0xfa438884df063e 0x1bcc1ce87370e72) (w 0x24cc1d480010032 0x1a042d989d31352 0x8c459e801910be 0x2760c680490772))) (q (q (w 0xadc33a802d0025 0x35c698402d88be 0x9541a687c703e6 0x3ad44ed83bf0f0a) (w 0xedc411818d0752 0x63404e85011882 0x7a024c0490d02 0x194c08080130b2a)) (q (w 0x3b7441c88510d9e 0x20d452d839d0e4a 0x1d7c04ec0010032 0x274c49985990772) (w 0x40a5801910be 0x31bc14a8034813f 0x3dc5a580a1122a 0x162400e81930266)))) (q (q (q (w 0x52c3798a5b030a 0x27a00ec001010a 0x24bc516818d167a 0xd60c680191246) (w 0x413085611ac1 0x276c1df8bc30b3e 0x27e0c683a91d6a 0x640328049006a)) (q (w 0x40a38300806b 0xb9c11780e300b6 0x40a583670672 0x8404b84628093) (w 0x39646858b1101d2 0x182c27d801b107a 0x40ca81470032 0x24a42d58be28043))) (q (q (w 0x58404a82b70dfa 0x77c0f08d0b01d2 0x104400d8021107a 0x14043d687e30fae) (w 0x12449586f301ae 0x20d40ca81470e0a 0x400c885f1246 0x62c00d883c8043)) (q (w 0x158c2ad88350042 0x248c473885f1266 0x34dc00085570032 0x8600c88e70aae) (w 0x62c41e88350035 0x400c885f0b3e 0x24cc02c80670042 0x6449588e705be))))))) (q (q (q (q (q (q (w 0x264404740218d02 0x51c0ca83d30f86 0x23e4438833905ce 0xcc00083670296) (w 0xd401085610093 0x1c1403b4065814e 0xd9c03280490002 0x29c01a80210296)) (q (w 0x3a6c62c40498002 0x213a032c5011a16 0x156462080650036 0x158443889710abe) (w 0x1de00d8df680cf 0x54c438883500ce 0x158400c859903ce 0x2edc0bd40678002))) (q (q (w 0x1d0c32f83a10546 0x20dc5f0819f029e 0x240978d0b014a 0x20d40ef80e902fa) (w 0x8c418f83210a96 0x1c443a788e910b2 0x1ce41f489df0e06 0x155c03386470d0e)) (q (w 0xd401089fd0de6 0x19e0008049014e 0x62c32f86ab106d 0x18bc2cf89cd0c16) (w 0x1ff41358a7317b6 0x166447c875b0e0a 0x25e00080211b16 0x21c441a80770b3d)))) (q (q (q (w 0xd4033809702a6 0x1de00080a70032 0x25e1358bdb0e85 0x362c03b87050ffa) (w 0x19c05380350042 0xa944b940778002 0x23bc0dc81e11822 0x182c09e84db048e)) (q (w 0x20dc00088350c8e 0x2164343859f0316 0xd401089fd11d2 0x1dc0338049014e) (w 0x8603b82df0002 0xc743e180e90895 0x4379814b0672 0x236c3bc80088093))) (q (q (w 0x38c02d8001028e 0xd9c19c82e7045e 0x16e00086f30296 0x419c828b10bd) (w 0xf41668aa680cf 0x52c18f82fd011e 0x1de00083390de6 0x1f0c03b837f03a9)) (q (w 0x52c19c8067072e 0x1de000801910be 0x342c72c8d7d1579 0x4b2050c0010582) (w 0x2f2c074876f00e6 0x5e41ec83a10542 0x554004811d0132 0x1404050883d10ee))))) (q (q (q (q (w 0x217c41a8195028e 0x3bc07c40738002 0x1cc2cd89851b22 0x155c2b1855b00a6) (w 0xab43828c9d1256 0x166449980590eb2 0x6449780771256 0x5e400740538002)) (q (w 0x654039ca5b023a 0x238c49140a58132 0x20f40aa8009014a 0x24bc49585010142) (w 0x217c0ca80fb0e2e 0x1ca050c001072e 0x3ec0aa80090132 0x1ce0008397032a))) (q (q (w 0x20f403986cd1245 0x1dc42f80a10316 0x155c00c88e700a6 0x1ce0538021006a) (w 0x3a03bc0010531 0x4640008a5b106a 0x248c050c19900ee 0x1cc63d883d0ce2)) (q (w 0x24bc473885f00a6 0x8401a8019014e 0x2a7410e837880a7 0x1f8c47786850496) (w 0x284c0b189cd03ee 0x18dc64e8bdb1796 0x28cc53987050c72 0x23c40f188f911ea)))) (q (q (q (w 0x21c2039c0010b32 0xce40a380bf0092 0x1cc2cc87590002 0x29c01a802100a6) (w 0x19662080648093 0x157c2ac884f1bee 0x17ca052c56112e2 0x23c2f2808d169e)) (q (w 0x474213817907b2 0x2940aa80090132 0x38ec14e85b10df2 0x54c4388835032a) (w 0x642ab85610526 0x21c2052c001028e 0x2ae0008d8b055a 0x179471d845f12cd))) (q (q (w 0x6540a383d9011e 0x31ec427801902a6 0x2b600080a512ee 0x17ac25183bb040d) (w 0x38ec4b3845f137e 0x1b6400c815312ee 0x4641e386d50152 0x213c06e80ad05a6)) (q (w 0x2ac0a3897718f6 0x16643ac8073014a 0xd401080530092 0x28ca055c001014e) (w 0x362c0558705012e 0x1cc2cc8759014a 0x29c01a802100a6 0x2162024c0010092)))))) (q (q (q (q (q (w 0x645b2875f013a 0x52c1bf801080e7 0xf416689930002 0x1b6c17e8787012f) (w 0x1cc19c831d063e 0x166437985570d0e 0x72052c0010296 0x1cc41b8dd10b2a)) (q (w 0x2d9447a885918f6 0x40a580190b32 0xfc44ce80968157 0x1f0c07482fd0a1a) (w 0xe5c19c831d063e 0x52c37980a50156 0x2e9c00f40978002 0x194c0f088350d9e))) (q (q (w 0x3b7403987351072 0x1bcc5b2875f10b2 0x1ce00086870032 0x157c2ac818b00c9) (w 0x26ac1b187e280cb 0x157c2ac85eb0912 0x122425040a590d2 0x16cc22f85eb0cbe)) (q (w 0x129443380a50b36 0x1c5c2af8e3b0032 0x238401b40a58ab2 0x17ac1c585f90cf2) (w 0x16cc42283eb0b62 0x3ec03b802f0002 0xde0008a5b032a 0x814151865f0719)))) (q (q (q (w 0x3a5c01e808f0c5e 0x3c1d3809900f6 0x87c0aa81190012 0x1bcc0328037107e) (w 0x1dc38b8e3b13fa 0x64052819501f6 0xda032c0010aae 0x19430f893b0bba)) (q (w 0x27f43df8e3b014a 0x16642ab80730d0e 0x5400740658002 0x11743478207054a) (w 0x17ac4df865f0cf2 0x12cc71d886708be 0x1efc63d882d094a 0x64024809700ca))) (q (q (w 0x29c01a802100a6 0x25ec1f8824a802b 0x19e42448207008a 0x17ac4df85f90936) (w 0x129471d886708be 0x25c0328c7b105a 0x8402980190092 0x61c00a80a7006a)) (q (w 0x25c03287bf0b3e 0x29c01a80210092 0x47472a401580a6 0x23bc1c781331696) (w 0x4c2ca8231106e 0x238401e40458002 0xfac2d885f90cf2 0x42d9802f108a))))) (q (q (q (q (w 0x1cc2c48044814b 0x1160008a5b073a 0x1dc01b80a50309 0x27f42cc8e3b008a) (w 0x167c0c38c7b073a 0x8404b80650f7e 0x20d402980a7006a 0x400a804914b6)) (q (w 0x5600c85990a7e 0x296c5a482a5001d 0x2d344348847106a 0x31ec00a893b11e2) (w 0x25c03289fd0f7e 0xd401080530092 0x11a00ac001014e 0x1f417e80e30082))) (q (q (w 0x1bcc0a383b1063e 0x419c837f0296 0x191c1ce82588043 0x1bcc2ab856112f2) (w 0xd9c0a580191262 0x2a6412340358002 0xde51483690002 0x4382814b031a)) (q (w 0x1163e18a9a8083 0x10447b81470672 0x6449886f30e0a 0x25d401a83670296) (w 0x48c43740358002 0x25043238cef0dba 0xd9c01a89fd12f2 0x25d400c89310296)))) (q (q (q (w 0x1dec03540358002 0x4bc42682d70136 0x228c0ef80091126 0xfa41d484df063e) (w 0x23f474b87370e72 0x15844bc8647073a 0x6449886f30aae 0xdd446040498002)) (q (w 0x112029c18d1452 0x1ee2022c0010de6 0x25d41dc82310092 0x25e201ac015006a) (w 0x24c42ab85610362 0x6c70340498032 0x20d443789750b3e 0x12443789fd1282))) (q (q (w 0x24c44ba88f7028e 0x5401a80010032 0x25e404e886e806b 0x16643af85570ac2) (w 0x6449889fd1282 0x33cc5e9801c8093 0x196000814b013a 0x1b7c36e8225003d)) (q (w 0x20d400c86f30da2 0x1c1401b401f8002 0x21bc426806512f2 0xdfc0a580491226) (w 0x25042cc86810ebe 0x6449883a913fa 0xde00088f7031a 0xdc024c6810041)))))))) (q (q (q (q (q (q (q (w 0xd201bc035002a 0x342c42640658bce 0x1ae340886f0142 0x155c0af80870175) (w 0x1dc050884d18f6 0x3a44378a5b106a 0xe7403288f700d6 0x24c44fe89791282)) (q (w 0xdc01a86810032 0xf62035c001002a 0x23c0048b5d03b6 0x20d40a381df03c2) (w 0xba039c0010326 0x1b5c00f80a90b26 0x40c98835028e 0xcc45ae8ec0803f))) (q (q (w 0x76421d81011326 0x1d041d083d90232 0x2a6c2fc89650cc2 0x20d40c98073003e) (w 0x342c4378941109a 0x24c42b086f3162e 0x1c5c3ac87050032 0x51c2cc80350d02)) (q (w 0xdc035806511ee 0x24c2043c001002a 0xc0a04bc019180e 0xbc05180db0b5e) (w 0x1cc00f843b12de 0x65404b818b109a 0x3a44a0886f106a 0x23dc0a3808713fa)))) (q (q (q (w 0x1ac38b875900ca 0x6449885990de6 0x5401b80350d02 0x14d401540158002) (w 0x7e066801911ce 0xae4fe8535007d 0xe0200fc015003e 0x239a01ac001070e)) (q (w 0x10201bc01913a6 0x33401b86090ac2 0x158456a80528083 0x33401b804100a7) (w 0xde066803716de 0x52020c3690089 0x28a200fc01f006e 0x24ba01bc7050082))) (q (q (w 0xa0a020c0190056 0x3a418e87ed1c32 0x14d449f84e30a12 0x24bc379814b028a) (w 0x14c000860f0032 0x1efc02087170ac2 0x112020c019125e 0x14e000814b06ae)) (q (w 0x7e00a801f0081 0x14d400c88f31245 0x158401b4041802a 0x1040c689fd007e) (w 0x14d4307814b028a 0xfa01bc001002a 0x204004404193fa 0x28b401b406580f6))))) (q (q (q (q (w 0x248a01bc01f031a 0x644d285351aba 0x6447380490df6 0x14d4636804080d7) (w 0x14c0a388ee80e7 0x1042b0870500e6 0xdc03580390a6a 0x400a8145003e)) (q (w 0x1ce000814680a7 0x85a015c02b00d5 0x1141e981b9054a 0x2e2419d81471692) (w 0x1c1463d87410742 0x3574330802b0ac2 0x4307806b03e6 0x24e42458b168057))) (q (q (w 0xac0a485350082 0x14c03586fb0072 0x5601b801f002a 0x1ba200fc001063d) (w 0x4190402b8002 0x1160008324806f 0x1bda029c0010639 0x4082406b8002)) (q (w 0x21e00086ee8103 0x1bca04bc0010de9 0x417e409b8002 0x296000839c8147) (w 0x32a055c0010eb9 0x43c540ad8002 0x2ce0008834815f 0x2d1a05cc0010235)))) (q (q (q (w 0x439540bb8002 0x316000854a8183 0x2e7a063c0011191 0x447040cb8002) (w 0x35e00088fc819f 0x94206dc001120d 0x45ed40dd8002 0x38e000898281bf)) (q (w 0x5c2072c0010559 0x42e340eb8002 0x3c6000847c81df 0x264a054c0010151) (w 0x40aa40f38002 0x34e00080d281eb 0xce207bc0010295 0x40eb40f98002))) (q (q (w 0x3ee00080fa8203 0x2da081c00103a5 0x40ba40b78002 0x41e000827e820b) (w 0x2f2008c0010021 0x41c740bd8002 0x43e33a803c8003 0x2492088c533127d)) (q (w 0xea46b880190066 0xb7c4754033802a 0x2542019c0150066 0x2534019811393a6) (w 0x37c0114119802a 0xe241598985075a 0x6c42080751a9e 0x218c4a485b30166)))))) (q (q (q (q (q (w 0x254408c88eb00b6 0x1c2400a894d0066 0x8e00c8015124a 0x3bc2d8809b0059) (w 0x8c4a386f902ce 0x24943848015129a 0x253a011c0150032 0x14cc011402d8a6a)) (q (w 0x64338804a8067 0x12c4e981528097 0x16e01980230032 0x9a08cc53d1261) (w 0x12e00c804b0366 0x2208dc01916c9 0x1ac0bf8c1d00be 0x36c37e80951c0a))) (q (q (w 0x4d417080a90dae 0x26c03983d90806 0x6d402fc60b0eae 0x33443789b50412) (w 0x46c3ab804b0c16 0x16c01980150bae 0x23c02f406b8046 0x2594077886f136a)) (q (w 0x12c00c8b65019a 0x16c019801500d6 0x15740b240238046 0x641c8404b8aca) (w 0x8e0118033127e 0x72019c073006d 0x5404e8cf30466 0x210407b80230d02)))) (q (q (q (w 0x1bec3af88630586 0x5401183b90d02 0x23aa00ec015005a 0x54011801d0092) (w 0x47472a845e803b 0x33cc00089471a36 0xbfc03f80a5018e 0x24441e08841030e)) (q (w 0x1a0437d875f0462 0xafc1d483b9002a 0x54016801d0046 0x2102016c01512a2) (w 0x2f5c43180378142 0x26fc4a3405b8d02 0x8a02fc1eb03e6 0x17c01688eb00b6))) (q (q (w 0x7600a8951003a 0x1a044e9802111d5 0x86011801d002a 0x7471d81f9128d) (w 0x215c00a80230042 0x14cc00ac0150032 0x7b45498de8803b 0xaac3d740218752)) (q (w 0x4345b5402d856a 0x248c366805880bf 0x42c78f406b8032 0x107c13c8d950cbe) (w 0x3cc3178b1b1272 0x28c3888045004a 0xb3c16d803d014a 0x1a0404d8007054a))))) (q (q (q (q (w 0xc8c042837f01ee 0x644fe80270586 0xfc45e38044800f 0x24e42d880d3014a) (w 0xbc435d86c11336 0x218400381eb1472 0xea41bf89d302a6 0x26c03589fd004e)) (q (w 0x7400a80230032 0x6408c400781ee 0x1160208b50804b 0xea45c581631b49) (w 0xea45e8840b0e0a 0x45402488f706fe 0x153c4a08019008a 0x45402488f70752))) (q (q (w 0x1c012801d1282 0x5429e8023002a 0x9600e806a800f 0x107c0648a0f0419) (w 0x1364000807b0132 0x8c4488832310c2 0x1bec3408153019e 0x61c11083690692)) (q (w 0x16c415f83a90782 0x1c03f89390bf2 0x27f40118019004e 0x600e8015004a) (w 0x356c2e584e51475 0xdb407e871f0c5e 0x1c144e682410c52 0x24e42d885f90002)))) (q (q (q (w 0xea403f80210442 0x944fe893b004e 0x8c05380190136 0x6003801d002a) (w 0x250200cc2cb1281 0x3bcc4a040259a0e 0x17e40008965003a 0x1c000802512ca)) (q (w 0x5429e8023003a 0x1e05681568003 0x136c059806500dd 0x14bc4958658802b) (w 0x24ec32c401d831a 0x23a200ec18d003a 0xe001801d1826 0xf200ec0c503c9))) (q (q (w 0xb6c16782d50e22 0x225a011c001010e 0x2bc16a820d051e 0x294043800f0836) (w 0x38bc63440258002 0x19ac6c880bb0cf6 0xefc75a8bcb1a96 0x276c5e183a903ba)) (q (w 0x1f1c0f58342804f 0x251c4c280bb1802 0xefc0ee8bc3004e 0xea44a28eb513b6) (w 0x1ad2013c001129a 0x2eac3ad8a1d0cba 0x2cc174806509b6 0x9c0c382370076))))))) (q (q (q (q (q (q (w 0x218c4a680a7035a 0x9e0008003013e 0x2304420801512a1 0x276c0ee82a5057a) (w 0x7401a40158752 0x44a00ec0010146 0xf4056801d010e 0x19426d8a1d1602)) (q (w 0x540c382370166 0x218c4a680270462 0x560018eb5013e 0x95c1ff8cf5000d) (w 0x40404580431d32 0x3a003c00901e6 0x76059819314b6 0x2b744e68dbf01f9))) (q (q (w 0x774152801d12a2 0xea4340894513b6 0x7600082c31082 0x740c380b3000d) (w 0x21043408079010a 0x92003c9470586 0xc9a00ec0b314b6 0x2544318862906da)) (q (w 0x8844ed8187003a 0x1c15f80210462 0x1a044a2875f014e 0xb0c42083a910c6) (w 0xea44ff8001128e 0xc75a8015013e 0x3c3af8022800f 0x29441b8be10282)))) (q (q (q (w 0x1b403884bc801f 0x3a6c4d587e31a32 0x156452d800f0316 0x13f42b081e70abe) (w 0x3e47888eb0166 0x2ac56e802311f1 0xba416788f50ebe 0x62c2558837113a)) (q (w 0x23ac476859f0b3a 0x2cc041800f0002 0x1c47588590182 0x1e0008003014e) (w 0x23a4001809f1269 0xf4a003c0070007 0x3e0398195011e 0x8b200ac0f903e9))) (q (q (w 0x7607c82d90206 0xe5c173874f0209 0x2408080528043 0x1f40ff80148047) (w 0x3e40788870804b 0x1d64173800e804f 0x3e402782af0206 0x40c0de403580e6)) (q (w 0xd201dc3b3011e 0x9e01380f901e2 0x33dc41e4043800e 0x2cc03b8195005e) (w 0xbe497893314b6 0xba022c0f30045 0xe5c07c82af0e9e 0x1c021893310be))))) (q (q (q (q (w 0x8e0718022805f 0xac00481ad0021 0x2cc007824d0206 0x217c03382e701f2) (w 0x1c01787170a5e 0xae07c80f08023 0xbe04b80810065 0x2494015803510c5)) (q (w 0x406080070022 0x26e45a240118446 0x41c007402b8cd6 0x20c3ac82e7035a) (w 0xce07c80b3017e 0xb9c01081ad0075 0x317c1aa403b81f2 0x38ac11a40438212))) (q (q (w 0xe1413c82030cbe 0x9ac06f89848093 0x1c142b087fd00a7 0x2ea40158b4080cf) (w 0x2d240f58a1306a6 0x3ac00a83a1030e 0x3e406b80830042 0x1f1c0c58042802b)) (q (w 0x198413a866515fa 0x16b400a886d0057 0x21a443280a70772 0x31c02640158002) (w 0x10e173874f100e 0x12411a84b9024d 0x1141c280f90406 0x54433804310da)))) (q (q (q (w 0x3e406b808300e6 0x56434806710e2 0x2ebc0d58e9b0941 0x254c0c584b90cc2) (w 0xaa024c0011086 0x2112015c0a70b5a 0xae1dc802b19ee 0xac5ff84b9108d)) (q (w 0x1c5c05380a10092 0x8d2015c03b01da 0x114101801d008e 0x2cc03b80430106) (w 0x761c2839701f2 0x1c00a80330056 0x278400f40158022 0x8404781030c9e))) (q (q (w 0xe5c04380f90e9e 0x1c01988628043 0x317c715402b802a 0x1f1c1d0810907a6) (w 0x16b43308afd13fe 0x25244a2801d128e 0x218c010894d072e 0xac00080f9162a)) (q (w 0x30200ac015000e 0x18cc51e401d8002 0x29a4025402187e6 0x43c357402b9c5e) (w 0x9ec00984cd0126 0x56c0b081370272 0x42ff807304a6 0x86c0e2800a8067)))))) (q (q (q (q (q (w 0x25ac094832f0432 0x1d402f803301d2 0x240c4a2801b1082 0x11444a380011292) (w 0xeb41d7802b0912 0x2c544318557130a 0x2514481894912a2 0x28ca005c001129a)) (q (w 0x12ea00dc70500a6 0x6fc13b87ad1232 0x26145b880df193a 0x2cc00d855d0016) (w 0x2544431887f0e0a 0x744a289031292 0xc5c004400b8002 0x2e436786d9017a))) (q (q (w 0x1dc0c183b3011e 0x4c4318b150166 0x25343a78807018e 0x83c02d4013872e) (w 0x17c43198c570d22 0x1a3a00dc001128a 0x644016802b8962 0x199c3cb83630f8e)) (q (w 0x36440287ff1006 0x16ac176402d8ad6 0x16c0f583290be6 0x29fc4a386f90836) (w 0x1cfc32f8001128a 0x6c016870b0e86 0x252400987170772 0x17c3e6401b9206)))) (q (q (q (w 0xd8c0c8807517ae 0xb622987e30f2e 0x199c01b82c10055 0x39c361402b8d02) (w 0x210448c81bf0b6e 0x139406880a100b6 0x84015802d0e16 0x1a04431801b18d2)) (q (w 0x252448183b90026 0x740058001128a 0x2e0088015000e 0x24d443080c10069) (w 0x3c400080070016 0x2c49a80c101f2 0x20fa008c001000e 0x3540078cf70522))) (q (q (w 0x35c03b893f008a 0x2fc0ca81530e9e 0x44491806700e6 0x30407c893b10c2) (w 0x4003800b126a 0x28c012803c800f 0x1cc01780230206 0x2e07c8081009e)) (q (w 0xc007c535000d 0x1bec19e80188007 0x24dc49d803f11fe 0x33400140118002) (w 0x3c49a8011000e 0xc41f34003800e 0x27f4053851d031e 0x45405a88f6800f))))) (q (q (q (q (w 0x3c0308006801f 0x261c47340078006 0x3e001811513a6 0x4647b800511f1) (w 0x2df4009c8f30005 0x35744b34007800e 0x540028028802b 0x3b400581150b4e)) (q (w 0xa002c003000e 0xa002c00500c2 0x1600280078ce2 0x2e00180130021) (w 0x2c008c01311cd 0x2572005c00313fa 0x4e000895b09ce 0x28d435e8d6901bd))) (q (q (w 0x23c431889850a42 0xc4e9811511da 0x2e000800b000a 0x10400840158a76) (w 0x54001851d0016 0x2c00a800e8017 0x374153400b804e 0x4606e8966801f)) (q (w 0x4a005c00f0015 0x454053851d0d32 0x3e001800b000a 0xe40058d5d0021) (w 0x1a4005c003001e 0x18a007c003000a 0x3944e0855b0cce 0x460008d5d12aa)))) (q (q (q (w 0x188435e84850799 0x27042908a73193a 0xeb400886310e0a 0x454053800f130a) (w 0x1c00180050016 0x253c06e8950800b 0x1e002800307a2 0xc00288f311d5)) (q (w 0x2c38b80348017 0x3e0028863000e 0x251c08a85a71299 0x3c00280031aba) (w 0x32a005c00b019a 0x2ddc04886bf195a 0x3c141a585670736 0x252448184fd022a))) (q (q (w 0x18c47078b71193a 0x144a2800b0006 0x274400080070e0a 0x14cc001c0050006) (w 0x1e0008937000b 0xc4fe8537124d 0xa003c001000e 0x2c44758400b8a7a)) (q (w 0x312451c83371e3a 0xea42d681f30242 0x62454f400f814e 0x31c0cb83c88023) (w 0x1d340d680170b06 0x250c0018537094a 0x31c1e44015800a 0x17fc00b874d0b06))))))))) (q (q (q (q (q (w 0x3c41f84230336 0x248c25280150022 0x1c00189430a6e 0x23a461e80051276) (w 0x1400180b1000a 0x7a007c0030222 0x14f44a0401183ca 0x3e0018005001e)) (q (w 0x14dc001401591e6 0x166404480fe802f 0x5400780030a3a 0x1c5c00b8058802b) (w 0x3c28e89fd002a 0x5400b839e802b 0x3e001853d001e 0x2402e840912f5))) (q (q (w 0x2942c180fb01ea 0x14dc4ff8939070a 0x20fc26c88610336 0x3c00189431222) (w 0x274c00083a9000a 0x2341f48010802b 0x3d400480c30352 0x160c06b84d900ca)) (q (w 0x66c0078681010e 0x250a004c0010006 0x8841b48009130a 0x2444118883f10c2) (w 0x5453f89390072 0x24dc00783b90752 0xdea002c001000a 0x1600180050a66)))) (q (q (q (w 0x2da004cce9001d 0x2404488f91a0e 0x147400780030b32 0x38fc0074009800a) (w 0x343430d81c88023 0x19a435f82f9049e 0x3c7c656833700aa 0x38408a89f51e0a)) (q (w 0x4408b8009031e 0x1428e8013001e 0x1402883a90df6 0x19a43444009801e) (w 0xcdc199801100aa 0x3845e589f519ca 0x3c78288f9016e 0x22408a86fb0026))) (q (q (w 0xc2cc851d0012 0x1af433e4011800a 0x7c463185210a4a 0x3c14007866718e6) (w 0x3841d68005022a 0x2404488f9016e 0x1bec002851d0026 0xc2cc8011075e)) (q (w 0x260028115138e 0x254a008c3a9130a 0x140078c6d001a 0x242000c0010012) (w 0x16642b380cb0736 0x383c64e800313fa 0x1400486310e0a 0x6746d1400d801e))))) (q (q (q (w 0x21a45a6874101f2 0x3c001862111e2 0x32009c0090e0a 0x4408a8f050696) (w 0x240078631146a 0xda4009800d800a 0x3c0008631146a 0x605380110012)) (q (w 0x257c1608057108d 0x344788869169a 0x1c5c28e80030366 0x1c3188bf9014e) (w 0x440008009001e 0xe7c0024001800a 0x580170002 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h100 h108 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2692073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,(R u100 Z1752 100),Z2680⟩,⟨⟨(R u100 Z180 100),Z3990,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1130 21),(R u101 Z1939 101),Z2859⟩,⟨⟨(R u78 Z502 78),Z4084,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u121 Z1280 121),Z2124,Z3100⟩,⟨Z774,Z1527,(R u78 Z2370 78),Z3412⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z1020,Z1808,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z335,Z4008,Z335,Z335⟩,(R u85 Z1171 85),(R u101 Z1996 101),Z2899⟩,⟨⟨(R u12 Z567 12),Z4100,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1337,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z818 78),Z1553,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3909,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1049 21),(R u100 Z1867 100),Z2776⟩,⟨⟨Z400,Z4029,Z400,Z400⟩,Z1201,(R u100 Z2042 100),(R u57 Z2928 57)⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1443 u76 76) u91 91),Z2276,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z897,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3971 u15 15),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z443 65),Z4048,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,Z2064,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z723 78),Z4149,(R u78 Z723 78),(R u78 Z723 78)⟩,(R u85 Z1488 85),Z2341,Z3317⟩,⟨Z929,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3765,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z984 u91 91),Z1763,Z2684⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3996,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1142 21),Z1958,Z2875⟩,⟨⟨(R Z509 u76 76),Z4088,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1305,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u12 Z794 12),Z1533,(R u78 Z2375 78),Z3445⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1030,(R u108 (R u100 Z1846 100) 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z346,Z4013,Z346,Z346⟩,Z1188,Z2009,Z2903⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4117,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R u27 Z1352 27),(R u108 Z2200 108),Z3188⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 (R u27 Z1560 27) 63),Z2485,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3913,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u37 Z1876 37),Z2791⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,Z1205,Z2046,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z708 78),Z4135,(R u78 Z708 78),(R u78 Z708 78)⟩,(R u21 Z1449 21),(R (R Z2299 u47 47) u173 173),Z3302⟩,⟨Z902,Z1639,Z2586,Z3632⟩⟩,⟨⟨⟨Z139,(R Z3975 u15 15),Z139,Z139⟩,(R u21 Z1084 21),(R u37 Z1906 37),(R u63 Z2815 63)⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,Z1227,(R u57 Z2076 57),(R u121 Z2976 121)⟩,⟨⟨Z762,Z4154,Z762,Z762⟩,Z1500,(R Z2352 u14 14),Z3322⟩,⟨Z934,(R u101 (R u65 Z1692 65) 101),Z2641,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,(R Z1787 u36 36),Z2688⟩,⟨⟨(R u78 Z291 78),Z4000,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1157 85),(R u37 Z1971 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4092,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2154 108),(R u121 Z3138 121)⟩,⟨(R (R Z801 u14 14) u15 15),Z1539,Z2417,Z3470⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3899,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1038,(R u108 (R u100 Z1855 100) 108),Z2764⟩,⟨⟨Z370,Z4020,Z370,Z370⟩,Z1193,Z2021,Z2909⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4121,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u108 Z2252 108),Z3205⟩,⟨(R u85 (R u65 Z862 65) 85),Z1582,(R u121 Z2516 121),Z3525⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3961 u15 15),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1065 85),(R u37 Z1882 37),Z2795⟩,⟨⟨(R u1 Z411 1),Z4040,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,Z2051,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z715 78),Z4139,(R u78 Z715 78),(R u78 Z715 78)⟩,(R u21 Z1461 21),(R u101 Z2320 101),Z3306⟩,⟨Z908,Z1651,Z2591,Z3639⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3979 u15 15),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1106 85),(R u37 Z1911 37),Z2829⟩,⟨⟨(R u12 Z473 12),Z4073,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1235,(R u121 Z2096 121),(R u121 Z2980 121)⟩,⟨⟨Z766,Z4158,Z766,Z766⟩,Z1511,Z2358,Z3328⟩,⟨(R u27 Z944 27),Z1712,Z2645,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1798 100),(R u100 Z2692 100)⟩,⟨⟨Z331,Z4004,Z331,Z331⟩,(R u85 Z1167 85),(R u101 Z1986 101),Z2894⟩,⟨⟨(R u27 Z532 27),Z4096,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1328,Z2161,Z3166⟩,⟨Z811,(R u78 Z1543 78),Z2435,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3904,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),(R u108 (R u100 Z1859 100) 108),Z2768⟩,⟨⟨(R Z376 u136 136),Z4025,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1197,Z2031,(R u57 Z2924 57)⟩,⟨⟨(R u78 Z648 78),Z4126,(R u78 Z648 78),(R u78 Z648 78)⟩,Z1431,(R u108 Z2261 108),Z3209⟩,⟨Z883,Z1606,Z2560,Z3548⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3966 u15 15),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1073 85),(R u101 Z1892 101),Z2802⟩,⟨⟨(R Z429 u137 137),Z4044,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1219,(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨⟨(R u78 Z719 78),Z4144,(R u78 Z719 78),(R u78 Z719 78)⟩,(R u85 Z1478 85),Z2330,(R Z3311 u127 127)⟩,⟨Z924,Z1656,Z2610,Z3645⟩⟩,⟨⟨⟨Z173,Z3984,Z173,Z173⟩,(R u85 Z1111 85),(R u101 Z1934 101),Z2851⟩,⟨⟨(R Z484 u14 14),Z4077,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨⟨Z770,Z4165,Z770,Z770⟩,(R Z1521 u14 14),(R u78 Z2365 78),Z3359⟩,⟨(R u27 Z954 27),(R Z1735 u36 36),(R u100 Z2676 100),Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,(R u100 Z1753 100),(R u100 Z2681 100)⟩,⟨⟨(R u100 Z183 100),Z3991,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1131 21),(R u101 Z1940 101),Z2862⟩,⟨⟨(R u78 Z503 78),Z4085,(R u78 Z503 78),(R u78 Z503 78)⟩,(R Z1282 u91 91),Z2126,Z3105⟩,⟨Z775,(R u78 Z1529 78),(R u78 Z2371 78),Z3415⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1022,Z1809,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z336,Z4009,Z336,Z336⟩,Z1180,(R u101 Z1998 101),Z2900⟩,⟨⟨(R u12 Z570 12),Z4114,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1338,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z819 78),(R u27 Z1554 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨Z87,Z3910,Z87,Z87⟩,(R u21 Z1050 21),(R u37 Z1873 37),Z2777⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,Z1202,(R u100 Z2043 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z702 78),Z4131,(R u78 Z702 78),(R u78 Z702 78)⟩,(R (R Z1444 u76 76) u91 91),(R u37 Z2281 37),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z898,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3603⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3972 u15 15),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),(R u101 Z1901 101),Z2812⟩,⟨⟨(R u65 Z449 65),Z4065,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1224,(R u57 Z2067 57),(R u121 Z2945 121)⟩,⟨⟨Z754,Z4150,Z754,Z754⟩,(R u85 Z1490 85),Z2343,Z3318⟩,⟨Z930,(R u37 (R u1 Z1672 1) 37),Z2630,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3769,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z988 u91 91),Z1765,(R u100 Z2685 100)⟩,⟨⟨(R u78 Z284 78),Z3997,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1143 21),(R u37 Z1959 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u12 Z795 12),(R u78 Z1536 78),Z2376,Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1033,(R u108 (R u100 Z1849 100) 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z352 u69 69),Z4014,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1189,Z2011,Z2906⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4118,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,(R u27 Z1353 27),Z2222,Z3192⟩,⟨(R u21 (R u1 Z842 1) 21),(R u63 Z1562 63),Z2488,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3914,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1061 85),(R u37 Z1878 37),Z2792⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,Z1206,Z2047,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z710 78),Z4136,(R u78 Z710 78),(R u78 Z710 78)⟩,(R u21 Z1452 21),(R u101 Z2304 101),Z3303⟩,⟨Z903,Z1645,Z2588,Z3633⟩⟩,⟨⟨⟨Z141,(R Z3976 u15 15),Z141,Z141⟩,(R u21 Z1085 21),(R u37 Z1907 37),(R u63 Z2823 63)⟩,⟨⟨(R u12 Z462 12),Z4070,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1228,(R u57 Z2080 57),(R u121 Z2977 121)⟩,⟨⟨Z763,Z4155,Z763,Z763⟩,Z1501,(R Z2353 u14 14),Z3323⟩,⟨Z936,(R u101 (R u65 Z1698 65) 101),Z2642,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,(R Z1788 u36 36),(R u100 Z2689 100)⟩,⟨⟨(R u78 Z293 78),Z4001,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1158 85),(R u37 Z1974 37),Z2887⟩,⟨⟨(R u12 Z521 12),Z4093,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1316,(R u108 Z2155 108),(R u121 Z3150 121)⟩,⟨(R u78 Z805 78),(R u78 Z1540 78),Z2421,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1039,(R u100 Z1856 100),Z2765⟩,⟨⟨Z371,Z4021,Z371,Z371⟩,Z1194,Z2025,Z2910⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4122,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u108 (R u100 Z2254 100) 108),Z3206⟩,⟨(R u85 (R u65 Z868 65) 85),Z1587,Z2541,Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3962 u15 15),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨(R u1 Z415 1),Z4041,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,Z2052,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z716 78),Z4141,(R u78 Z716 78),(R u78 Z716 78)⟩,(R u21 Z1462 21),(R u101 Z2322 101),Z3308⟩,⟨Z920,Z1653,Z2592,Z3641⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3981,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1107 85),(R u37 Z1913 37),Z2838⟩,⟨⟨(R u12 Z474 12),Z4074,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2100 121),(R u121 Z2981 121)⟩,⟨⟨Z767,Z4159,Z767,Z767⟩,Z1513,(R u78 Z2359 78),Z3351⟩,⟨(R u27 Z945 27),Z1729,Z2646,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1799 100),(R u100 Z2693 100)⟩,⟨⟨Z332,Z4005,Z332,Z332⟩,(R u85 Z1168 85),(R u101 Z1987 101),Z2896⟩,⟨⟨Z551,Z4097,Z551,Z551⟩,Z1331,Z2168,Z3168⟩,⟨Z812,Z1544,Z2450,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3905,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1045 21),(R u108 (R u100 Z1861 100) 108),Z2770⟩,⟨⟨(R Z379 u136 136),Z4026,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1198,(R Z2033 u36 36),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z650 78),Z4127,(R u78 Z650 78),(R u78 Z650 78)⟩,Z1433,(R u108 (R u100 Z2263 100) 108),Z3210⟩,⟨Z894,Z1609,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3967 u15 15),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),Z2803⟩,⟨⟨(R u65 Z434 65),Z4045,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,(R u100 Z2056 100),(R u121 Z2941 121)⟩,⟨⟨(R u78 Z720 78),Z4145,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u85 Z1482 85),Z2332,(R Z3313 u127 127)⟩,⟨Z925,Z1657,Z2613,Z3649⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3987,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1112 85),(R u101 Z1936 101),(R Z2853 u127 127)⟩,⟨⟨(R u78 Z491 78),Z4081,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u57 (R u27 Z1251 27) 57),Z2112,Z3052⟩,⟨Z771,(R Z1524 u14 14),Z2367,Z3376⟩,⟨(R u27 Z956 27),(R u100 Z1749 100),Z2677,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R u1 Z6 1),(R u1 Z6 1)⟩,Z981,(R u100 Z1754 100),Z2682⟩,⟨⟨(R u100 Z186 100),Z3992,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2863⟩,⟨⟨(R u78 Z504 78),Z4086,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1288,Z2135,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z776,Z1530,(R u78 Z2373 78),Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1026,Z1810,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z343,Z4010,Z343,Z343⟩,Z1182,(R u101 Z1999 101),Z2901⟩,⟨⟨(R u12 Z576 12),Z4115,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1339,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨Z823,(R u63 Z1557 63),Z2464,Z3505⟩⟩,⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u21 Z1052 21),(R u37 Z1874 37),Z2778⟩,⟨⟨Z402,Z4031,Z402,Z402⟩,Z1203,(R u100 Z2044 100),(R u121 Z2930 121)⟩,⟨⟨(R u78 Z705 78),Z4133,(R u78 Z705 78),(R u78 Z705 78)⟩,(R (R Z1445 u76 76) u91 91),(R u37 Z2284 37),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z899,Z1633,Z2574,Z3604⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3973 u15 15),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),Z2813⟩,⟨⟨(R u65 Z450 65),Z4066,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1225,(R u57 Z2070 57),(R u121 Z2973 121)⟩,⟨⟨Z755,Z4151,Z755,Z755⟩,(R u85 Z1493 85),Z2346,Z3319⟩,⟨Z932,(R u37 (R u1 Z1677 1) 37),Z2636,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,Z1782,Z2686⟩,⟨⟨(R u78 Z287 78),Z3998,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4090,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u12 Z796 12),Z1537,Z2412,Z3447⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3897 u15 15),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1036,(R u108 (R u100 Z1852 100) 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z353,Z4017,Z353,Z353⟩,Z1190,Z2019,Z2907⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4119,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,(R u27 Z1355 27),(R u108 Z2250 108),Z3198⟩,⟨(R u21 (R u1 Z847 1) 21),(R u63 (R u27 Z1566 27) 63),(R u57 Z2490 57),Z3522⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3915,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1062 85),(R u37 Z1879 37),Z2793⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,Z1213,(R u100 Z2049 100),(R u121 Z2934 121)⟩,⟨⟨(R u78 Z713 78),Z4137,(R u78 Z713 78),(R u78 Z713 78)⟩,(R u21 Z1456 21),(R u101 Z2316 101),Z3304⟩,⟨Z904,Z1647,Z2589,Z3635⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z3977 u15 15),(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u63 Z2824 63)⟩,⟨⟨(R u12 Z463 12),Z4071,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1230,Z2086,(R u121 Z2978 121)⟩,⟨⟨Z764,Z4156,Z764,Z764⟩,Z1504,(R Z2354 u14 14),Z3325⟩,⟨(R u27 Z941 27),(R u101 (R u65 Z1703 65) 101),Z2643,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u100 Z1796 100),(R u100 Z2690 100)⟩,⟨⟨(R Z296 u69 69),Z4002,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),(R (R Z1983 u47 47) u167 167),Z2888⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4094,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,Z1322,(R u108 Z2156 108),(R Z3155 u127 127)⟩,⟨(R u78 Z806 78),Z1541,Z2426,Z3473⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3901,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1040,(R u100 Z1857 100),Z2766⟩,⟨⟨(R Z374 u136 136),Z4023,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1195,Z2026,Z2911⟩,⟨⟨(R u78 Z645 78),Z4124,(R u78 Z645 78),(R u78 Z645 78)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u108 (R u100 Z2257 100) 108),Z3207⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1601 u91 91) u127 127),Z2548,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3963 u15 15),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u101 Z1889 101),Z2797⟩,⟨⟨(R u1 Z417 1),Z4042,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1217,Z2053,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z717 78),Z4142,(R u78 Z717 78),(R u78 Z717 78)⟩,(R Z1470 u157 157),Z2325,Z3309⟩,⟨Z922,Z1654,Z2593,Z3642⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3982,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1108 85),(R Z1931 u166 166),Z2839⟩,⟨⟨(R u12 Z475 12),Z4075,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u57 Z1242 57),(R u121 Z2102 121),(R u121 Z2982 121)⟩,⟨⟨Z768,Z4162,Z768,Z768⟩,Z1515,Z2361,Z3353⟩,⟨Z946,Z1732,Z2674,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1800 100),Z2700⟩,⟨⟨Z333,Z4006,Z333,Z333⟩,(R u85 Z1169 85),(R u101 Z1988 101),Z2897⟩,⟨⟨Z556,Z4098,Z556,Z556⟩,Z1335,Z2170,Z3178⟩,⟨Z813,(R u78 Z1545 78),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),(R u108 (R u100 Z1862 100) 108),Z2771⟩,⟨⟨Z391,Z4027,Z391,Z391⟩,Z1199,(R Z2034 u36 36),(R u57 Z2926 57)⟩,⟨⟨(R u78 Z651 78),Z4128,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1435,(R u108 (R u100 Z2266 100) 108),(R u63 Z3226 63)⟩,⟨Z895,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3968 u15 15),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u101 Z1895 101),Z2804⟩,⟨⟨(R u65 Z437 65),Z4046,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1221,Z2057,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z721 78),Z4146,(R u78 Z721 78),(R u78 Z721 78)⟩,(R u85 Z1484 85),Z2335,(R Z3314 u127 127)⟩,⟨Z926,Z1658,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3988,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1128,(R u101 Z1937 101),(R Z2856 u127 127)⟩,⟨⟨(R u78 Z492 78),Z4082,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u121 Z1268 121),Z2117,(R u108 Z3084 108)⟩,⟨Z772,(R Z1525 u14 14),(R u78 Z2368 78),Z3378⟩,⟨Z959,(R u100 Z1750 100),Z2678,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z983 u91 91),Z1758,(R u100 Z2683 100)⟩,⟨⟨Z247,Z3995,Z247,Z247⟩,(R u21 Z1140 21),Z1957,Z2869⟩,⟨⟨Z505,Z4087,Z505,Z505⟩,Z1293,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z777,(R u78 Z1532 78),(R u78 Z2374 78),Z3420⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1029,Z1811,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z344,Z4012,Z344,Z344⟩,Z1187,(R u101 Z2000 101),Z2902⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4116,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1340,(R u108 Z2197 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z830,(R u27 Z1558 27),(R u108 Z2467 108),Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3912,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),Z2790⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,Z1204,Z2045,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z706 78),Z4134,(R u78 Z706 78),(R u78 Z706 78)⟩,Z1447,(R u37 Z2285 37),Z3301⟩,⟨Z901,Z1637,Z2580,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3974 u15 15),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),Z1905,(R u63 Z2814 63)⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,Z1226,(R u57 Z2074 57),(R u121 Z2974 121)⟩,⟨⟨Z761,Z4152,Z761,Z761⟩,Z1496,(R Z2351 u14 14),Z3321⟩,⟨Z933,(R u37 (R u1 Z1678 1) 37),Z2639,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,Z1785,(R u100 Z2687 100)⟩,⟨⟨(R u78 Z288 78),Z3999,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u12 Z516 12),Z4091,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2147 108),(R u121 Z3137 121)⟩,⟨Z797,(R u78 Z1538 78),Z2415,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3898,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1037,(R u108 (R u100 Z1853 100) 108),Z2753⟩,⟨⟨Z367,Z4019,Z367,Z367⟩,Z1191,Z2020,Z2908⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,(R u27 Z1358 27),(R u108 (R u100 Z2251 100) 108),Z3204⟩,⟨(R u21 (R u1 Z849 1) 21),(R u63 (R u27 Z1571 27) 63),Z2511,Z3524⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3916,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1064 85),(R u37 Z1880 37),Z2794⟩,⟨⟨(R u1 Z408 1),Z4039,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,(R u100 Z2050 100),(R u121 Z2935 121)⟩,⟨⟨(R u78 Z714 78),Z4138,(R u78 Z714 78),(R u78 Z714 78)⟩,(R u21 Z1458 21),(R u101 Z2317 101),Z3305⟩,⟨Z906,Z1650,Z2590,Z3637⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z3978 u15 15),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R u63 Z2826 63)⟩,⟨⟨Z469,Z4072,Z469,Z469⟩,Z1231,(R u121 Z2093 121),(R u121 Z2979 121)⟩,⟨⟨Z765,Z4157,Z765,Z765⟩,Z1507,(R Z2355 u14 14),Z3327⟩,⟨Z943,(R u101 (R u65 Z1704 65) 101),Z2644,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1797 100),Z2691⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4003,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1166 85),(R u101 Z1985 101),Z2893⟩,⟨⟨(R u27 Z528 27),Z4095,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1325,(R u108 Z2159 108),Z3158⟩,⟨(R u78 Z807 78),(R u78 Z1542 78),(R Z2429 u127 127),Z3475⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3903,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1041,(R u108 (R u100 Z1858 100) 108),Z2767⟩,⟨⟨(R Z375 u136 136),Z4024,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1196,Z2027,(R u57 Z2923 57)⟩,⟨⟨(R u78 Z647 78),Z4125,(R u78 Z647 78),(R u78 Z647 78)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u108 (R u100 Z2260 100) 108),Z3208⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1605 u91 91) u127 127),Z2551,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3964 u15 15),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1069 85),(R u101 Z1890 101),Z2799⟩,⟨⟨(R u1 Z421 1),Z4043,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1218,(R u100 Z2054 100),(R u121 Z2939 121)⟩,⟨⟨(R u78 Z718 78),Z4143,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u85 Z1475 85),Z2329,Z3310⟩,⟨Z923,Z1655,Z2594,Z3644⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3983,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2842⟩,⟨⟨Z479,Z4076,Z479,Z479⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨⟨Z769,Z4163,Z769,Z769⟩,Z1518,(R u78 Z2362 78),Z3357⟩,⟨(R u27 Z953 27),(R Z1734 u36 36),Z2675,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1017,(R u100 Z1801 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z334,Z4007,Z334,Z334⟩,(R u85 Z1170 85),(R u101 Z1995 101),Z2898⟩,⟨⟨(R u12 Z566 12),Z4099,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1336,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z817 78),(R u78 Z1546 78),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1048 21),(R u108 (R u100 Z1864 100) 108),Z2775⟩,⟨⟨Z392,Z4028,Z392,Z392⟩,Z1200,(R Z2036 u36 36),(R u57 Z2927 57)⟩,⟨⟨Z656,Z4129,Z656,Z656⟩,Z1438,(R u108 (R Z2272 u76 76) 108),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z896,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3601⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3970 u15 15),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u101 Z1896 101),Z2806⟩,⟨⟨(R u65 Z441 65),Z4047,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1222,Z2061,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z722 78),Z4148,(R u78 Z722 78),(R u78 Z722 78)⟩,(R u85 Z1487 85),Z2340,(R Z3315 u127 127)⟩,⟨Z927,Z1659,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨Z179,Z3989,Z179,Z179⟩,Z1129,(R u101 Z1938 101),(R Z2858 u127 127)⟩,⟨⟨Z495,Z4083,Z495,Z495⟩,(R u121 Z1271 121),Z2122,(R u108 Z3097 108)⟩,⟨Z773,(R Z1526 u14 14),Z2369,Z3388⟩,⟨Z968,(R u100 Z1751 100),(R u100 Z2679 100),Z3745⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
