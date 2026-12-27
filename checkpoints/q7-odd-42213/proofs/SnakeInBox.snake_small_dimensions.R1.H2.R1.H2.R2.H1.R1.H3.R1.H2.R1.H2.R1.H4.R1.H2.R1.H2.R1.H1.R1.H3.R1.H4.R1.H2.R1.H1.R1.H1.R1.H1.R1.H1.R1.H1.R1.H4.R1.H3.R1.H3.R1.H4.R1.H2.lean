import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s2690536 : Store4 := (node (node (node (node (node (lf 57349) (lf 22542538801160) (lf 1712209) (lf 3162411)) (node (lf 92918464454791) (lf 26941055115281) (lf 6376087635) (lf 117657408552976)) (node (lf 14295670933) (lf 12953559227) (lf 59930162274341) (lf 117659824472116)) (node (lf 4362346521) (lf 6912925767) (lf 62129856946225) (lf 4362346521))) (node (node (lf 873787397950718084) (lf 385059) (lf 123709085556881) (lf 3293509)) (node (lf 1171471) (lf 132503030833321) (lf 14832853205) (lf 123155503644696)) (node (lf 14429642887) (lf 12953575599) (lf 130857454854342) (lf 131954281152576)) (node (lf 123705863905425) (lf 5369282628) (lf 9445818463007429755056) (lf 123705863905425))) (node (node (lf 13221666949) (lf 7315267629) (lf 46734814781461) (lf 3227987)) (node (lf 3422724115) (lf 33538661834773) (lf 778331) (lf 14227767331)) (node (lf 7969714099905612644488) (lf 1153027620231151776) (lf 876643) (lf 117661971955796)) (node (lf 55528894341157) (lf 1925339) (lf 901182) (lf 55528894341157))) (node (node (lf 11208417415) (lf 11879702695) (lf 119311441649815) (lf 3244399)) (node (lf 46732801122309) (lf 4094124083) (lf 123709890961617) (lf 98967321215016)) (node (lf 990895282853200012) (lf 5704818693) (lf 1957999) (lf 15772418144)) (node (lf 56628003282983) (lf 5436465223) (lf 3211529) (lf 56628003282983)))) (node (node (node (lf 286739) (lf 92919941079177) (lf 53331750412305) (lf 3326251)) (node (lf 92919001325701) (lf 35737416572945) (lf 14967070875) (lf 9664552976)) (node (lf 47830433718291) (lf 12953559213) (lf 59380406452260) (lf 12080472116)) (node (lf 6510092321) (lf 47834057990151) (lf 62129789829168) (lf 6510092321))) (node (node (lf 4630585349) (lf 1433773) (lf 1008921229322190992) (lf 3293511)) (node (lf 44532435656713) (lf 106114751733905) (lf 14832804045) (lf 15771828248)) (node (lf 18143619768329) (lf 35738356162593) (lf 130857387475110) (lf 14362894422)) (node (lf 303139) (lf 745549) (lf 6577340466) (lf 303139))) (node (node (lf 2617319431) (lf 11879686309) (lf 46734747664404) (lf 3293533)) (node (lf 5570224147) (lf 32988906012692) (lf 123710025195735) (lf 15033172003)) (node (lf 972865490711117960) (lf 1597507) (lf 7584194661) (lf 14227955796)) (node (lf 88255274414894044026257412) (lf 6241787981) (lf 17248944352) (lf 88255274414894044026257412))) (node (node (lf 22541666164743) (lf 12819226791) (lf 122060287959190) (lf 3252619)) (node (lf 10268876947) (lf 12819325083) (lf 141302345441489) (lf 116559507521576)) (node (lf 6375612443) (lf 97926681115943859833552900) (lf 7584211023) (lf 15772450916)) (node (lf 11745435815) (lf 7449731143) (lf 3277077) (lf 11745435815)))) (node (node (node (lf 1204357) (lf 792726454291169416) (lf 7584096337) (lf 3326257)) (node (lf 756688309476966532) (lf 91880723694654925561987088) (lf 6241869909) (lf 10939990040)) (node (lf 5838659603) (lf 4362592315) (lf 61029808365639) (lf 13087801408)) (node (lf 53330676293649) (lf 118211393151111) (lf 141303419314385) (lf 53330676293649))) (node (node (lf 9463472261) (lf 1532079) (lf 5704933395) (lf 3244363)) (node (lf 114910844559497) (lf 7084346957107568115856) (lf 6510338139) (lf 12080021539)) (node (lf 17593863946248) (lf 35738289045536) (lf 132506789388457) (lf 15302418532)) (node (lf 1351843) (lf 1695949) (lf 15302557876) (lf 1351843))) (node (node (lf 4764917767) (lf 8707709976289488437388) (lf 52232641470535) (lf 3228003)) (node (lf 84672462880915) (lf 12819161239) (lf 53332690051153) (lf 15435874339)) (node (lf 14698373275) (lf 811075) (lf 7315693645) (lf 125358687682646)) (node (lf 99517145063557) (lf 7315628109) (lf 3187075) (lf 99517145063557))) (node (node (lf 1677795333) (lf 16040452239) (lf 119311441764505) (lf 9663963152)) (node (lf 14295408787) (lf 4362575931) (lf 9445746397716005126304) (lf 126455112319016)) (node (lf 4228079639) (lf 1026937276964839618) (lf 110620845065368920025317422) (lf 131956831289446)) (node (lf 127004935774343) (lf 14027448519) (lf 3195173) (lf 127004935774343)))) (node (node (node (lf 1335431) (lf 1044931881915941000) (lf 101553901350691461298487312) (lf 3178813)) (node (lf 13758505101) (lf 106114751783057) (lf 6241820749) (lf 10201096216)) (node (lf 10268893319) (lf 532543) (lf 60480052543526) (lf 125357211287616)) (node (lf 12953329809) (lf 1035945575395639430) (lf 9445818464107210014896) (lf 12953329809))) (node (node (lf 10000375941) (lf 1053944579064430754) (lf 102157552558725185994768402) (lf 3178833)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 6510338127) (lf 548899)) (node (lf 119307817394325) (lf 106115691323553) (lf 131957033566376) (lf 1597547)) (node (lf 55528357437477) (lf 1695939) (lf 753724) (lf 55528357437477))) (node (node (lf 11208302727) (lf 7449485359) (lf 47834259308566) (lf 3309933)) (node (lf 46732801122323) (lf 1360022) (lf 53332622934048) (lf 1335403)) (node (lf 14832279693) (lf 5704884293) (lf 132507057823949) (lf 131955757547606)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 3260675) (lf 8412490009117514285188))) (node (node (lf 2751602697) (lf 62125695688745) (lf 123159866671256) (lf 105562780467216)) (node (lf 99516071190661) (lf 4362575917) (lf 106993846205060452603936802) (lf 105565196386356)) (node (lf 423372451980984334) (lf 1630279) (lf 1080995317913600174) (lf 423372451980984334)) (node (lf 1384489) (lf 16040714439) (lf 3211559) (lf 1384489))))) (node (node (node (node (lf 286725) (lf 26391030841352) (lf 6510223439) (lf 3195179)) (node (lf 92919001325703) (lf 62125695672361) (lf 423388948615282714) (lf 123154966773776)) (node (lf 7822230218758660702340) (lf 12685107381) (lf 59380406698052) (lf 123157382692916)) (node (lf 6509830169) (lf 5839052807) (lf 62129856716849) (lf 6509830169))) (node (node (lf 1089541) (lf 876591) (lf 132505178579089) (lf 3342661)) (node (lf 5301739535) (lf 106114751766673) (lf 123709890928845) (lf 125354526933016)) (node (lf 1253401) (lf 105565935583406) (lf 130857454854310) (lf 14227767363)) (node (lf 123708011454617) (lf 4698177544) (lf 811091) (lf 123708011454617))) (node (node (lf 13221798021) (lf 4094009381) (lf 51132995510293) (lf 3277139)) (node (lf 5570207763) (lf 29140480991253) (lf 6376054863) (lf 14228414548)) (node (lf 972865490711134356) (lf 9445602264933595480224) (lf 1941739) (lf 123159530176596)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 770110) (lf 55528894275589))) (node (node (lf 13355901063) (lf 12819243183) (lf 122609976533143) (lf 3285391)) (node (lf 10182836929063844724740) (lf 4228341811) (lf 141302345474265) (lf 105564391079976)) (node (lf 990895282450497676) (lf 6778560517) (lf 7584211047) (lf 131956428636256)) (node (lf 56627600613383) (lf 6376005711) (lf 3260685) (lf 56627600613383)))) (node (node (node (lf 548883) (lf 97318121824393) (lf 6510223437) (lf 3178801)) (node (lf 92919001391241) (lf 62126769446953) (lf 1810525) (lf 15771762704)) (node (lf 1677910023) (lf 12685058221) (lf 15638241445) (lf 15772057652)) (node (lf 35736342700049) (lf 56630687883271) (lf 62129789599792) (lf 35736342700049))) (node (node (lf 2483200005) (lf 1532077) (lf 1080978823360118928) (lf 3342663)) (node (lf 44533509398537) (lf 132504104607913) (lf 1008927827197329612) (lf 131951596797976)) (node (lf 18143619751945) (lf 35738221944865) (lf 132506789404901) (lf 15033172035)) (node (lf 319523) (lf 745551) (lf 1876181) (lf 319523))) (node (node (lf 4764803079) (lf 12685025453) (lf 50583239688212) (lf 3342685)) (node (lf 3025491222364862709779) (lf 29140413874196) (lf 123710025162959) (lf 15033720928)) (node (lf 1269787) (lf 565315) (lf 7584194637) (lf 15772319828)) (node (lf 99517413531813) (lf 7315529805) (lf 17248944320) (lf 99517413531813))) (node (node (lf 1677795335) (lf 11745419407) (lf 118761685827734) (lf 3187075)) (node (lf 99516071190675) (lf 104466222637210) (lf 9445746397716005191888) (lf 117659019165736)) (node (lf 4228128791) (lf 125908377247941) (lf 7584210991) (lf 131956697071716)) (node (lf 127005338443943) (lf 7449862223) (lf 3293461) (lf 127005338443943)))) (node (node (node (lf 1335429) (lf 1044931881915957412) (lf 6510223377) (lf 3162419)) (node (lf 1207006484530044932) (lf 91882494582086001678942224) (lf 53332555767885) (lf 92369177608216)) (node (lf 5838659591) (lf 4362592315) (lf 56631493189671) (lf 116561118134336)) (node (lf 10805780625) (lf 127008023044231) (lf 141303419314353) (lf 10805780625))) (node (node (lf 10000343173) (lf 1925295) (lf 6107619411) (lf 3260747)) (node (lf 7674566190327676371080) (lf 8855301943827497320616) (lf 6510338139) (lf 12080930868)) (node (lf 17593863929864) (lf 35738154827808) (lf 131957033582820) (lf 15435874371)) (node (lf 1368227) (lf 1679555) (lf 7315628093) (lf 1368227))) (node (node (lf 4765048839) (lf 1433647) (lf 52232641372183) (lf 3309923)) (node (lf 1220629) (lf 12752044182) (lf 53332690051105) (lf 15436374118)) (node (lf 119859250946194) (lf 1614019) (lf 7315693613) (lf 126458199326806)) (node (lf 125905424130181) (lf 14027432133) (lf 3195139) (lf 125905424130181))) (node (node (lf 2751537157) (lf 1450033) (lf 123709622509721) (lf 10939924496)) (node (lf 10268876933) (lf 4094124085) (lf 9445746397715736690848) (lf 11275165736)) (node (lf 6375858199) (lf 954875284410613892) (lf 132507192058063) (lf 16107044971)) (node (lf 15503581351) (lf 14966989007) (lf 3227941) (lf 15503581351)))) (node (node (node (lf 1597575) (lf 385069) (lf 132506252353743) (lf 3350935)) (node (lf 112711552868493) (lf 132504104607919) (lf 12839366271999406669900) (lf 13087473688)) (node (lf 118207768879239) (lf 516155) (lf 56631426072614) (lf 126456722931776)) (node (lf 15100813457) (lf 5436399685) (lf 8892402629997261095088) (lf 15100813457))) (node (node (lf 11074117765) (lf 1417261) (lf 1744981) (lf 3211601)) (node (lf 1204243) (lf 11289668610479358230546) (lf 794719) (lf 1597475)) (node (lf 119307280490633) (lf 141300197744817) (lf 1925227) (lf 1925315)) (node (lf 29139809902597) (lf 1794255) (lf 7248511036) (lf 29139809902597))) (node (node (lf 13355786375) (lf 4228243495) (lf 51682885550102) (lf 3342701)) (node (lf 29138736029701) (lf 12752044182) (lf 53332622835744) (lf 1925283)) (node (lf 846764701211852940) (lf 6778626117) (lf 132507057823917) (lf 125359358771296)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 3293443) (lf 8412526040113556504708))) (node (node (lf 2751668233) (lf 35737416622097) (lf 1794139) (lf 9664225296)) (node (lf 117108257235077) (lf 4094074925) (lf 1876069) (lf 12080144436)) (node (lf 423372451980951566) (lf 5839118407) (lf 1076488969238724782) (lf 423372451980951566)) (node (lf 26940786663461) (lf 13893165199) (lf 3227943) (lf 26940786663461))))) (node (node (node (node (lf 155655) (lf 26391030824968) (lf 7583965263) (lf 3244331)) (node (lf 84122371432581) (lf 35737416605713) (lf 14967087323) (lf 125353990062096)) (node (lf 1237015) (lf 106115557138605) (lf 59380406698020) (lf 125356405981236)) (node (lf 4362346513) (lf 6912794631) (lf 62129722499121) (lf 4362346513))) (node (node (lf 1409359877) (lf 876603) (lf 132506252353681) (lf 3211591)) (node (lf 113809185431687) (lf 132504104607917) (lf 15101305045) (lf 126454038577176)) (node (lf 18143619768341) (lf 1581121) (lf 127558852591782) (lf 14228676692)) (node (lf 123708011454609) (lf 5369282568) (lf 811059) (lf 123708011454609))) (node (node (lf 7231862348606289805445) (lf 7315234853) (lf 50583239802948) (lf 3178845)) (node (lf 1812127763) (lf 33538661720085) (lf 778327) (lf 14362001443)) (node (lf 972861642219094152) (lf 1153027620231053472) (lf 1958123) (lf 125358553464916)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 7382745150) (lf 88253503491431971867082756))) (node (node (lf 13356032135) (lf 11879702671) (lf 122060287959238) (lf 3309935)) (node (lf 10182981044251920580612) (lf 279256166205636634) (lf 141302345474257) (lf 11274838056)) (node (lf 990895282853150860) (lf 55531042086981) (lf 62129856897103) (lf 126459138850916)) (node (lf 10846892702916925472774) (lf 7449747535) (lf 3178773) (lf 10846892702916925472774)))) (node (node (node (lf 9518817198302440767492) (lf 128104984289447) (lf 7583965261) (lf 3211569)) (node (lf 684626317392527492) (lf 62125695639569) (lf 53332555817045) (lf 131951059927056)) (node (lf 5838675991) (lf 864795044787683500) (lf 1062977070777794724) (lf 131953475846196)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 62129655382064) (lf 53328528744465))) (node (node (lf 4630683653) (lf 1925293) (lf 5839167571) (lf 3162443)) (node (lf 44533509529617) (lf 132503030800529) (lf 1826911) (lf 11274616867)) (node (lf 17593863946260) (lf 35738289143856) (lf 128108608659625) (lf 15033983072)) (node (lf 417827) (lf 876635) (lf 1876149) (lf 417827))) (node (node (lf 1543626759) (lf 15906250925) (lf 990910679573102740) (lf 3318163)) (node (lf 10134659219) (lf 32988905898004) (lf 123160269373646) (lf 15301640227)) (node (lf 1270064576834265106) (lf 581699) (lf 7584194605) (lf 131955623329876)) (node (lf 95119098552453) (lf 6241755205) (lf 17248813248) (lf 95119098552453))) (node (node (lf 2751537159) (lf 16040452263) (lf 122060220711062) (lf 3219847)) (node (lf 117108257235091) (lf 1548349) (lf 8302034753247350751392) (lf 123156577386536)) (node (lf 6375612439) (lf 117111747289221) (lf 7449927759) (lf 15435915366)) (node (lf 11342766215) (lf 7449731087) (lf 3293467) (lf 11342766215)))) (node (node (node (lf 1597573) (lf 8560081976655523119240) (lf 7583965201) (lf 3227955)) (node (lf 9731940485) (lf 91882494649641645491191824) (lf 6510321749) (lf 98966247473176)) (node (lf 10268893331) (lf 4362592303) (lf 61029808136231) (lf 117660629778496)) (node (lf 12953329817) (lf 963883583311200390) (lf 132506789224625) (lf 12953329817))) (node (node (lf 11074084997) (lf 1532067) (lf 5839151123) (lf 3293515)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 6510338135) (lf 12885426211)) (node (lf 84122774184073) (lf 106115691421873) (lf 128108541542568) (lf 15436636262)) (node (lf 1351717) (lf 1794253) (lf 884828) (lf 1351717))) (node (node (lf 9597689991) (lf 3288719399) (lf 51682885648454) (lf 3342691)) (node (lf 29138736029715) (lf 1556646) (lf 53332689952801) (lf 876579)) (node (lf 12684845197) (lf 1630403) (lf 7315497005) (lf 14362173526)) (node (lf 99517413499013) (lf 14832771277) (lf 3227907) (lf 99517413499013))) (node (node (lf 22541666230281) (lf 35737416622121) (lf 123709622493337) (lf 92368640737296)) (node (lf 12147957909) (lf 35738221977645) (lf 9445746396616225063072) (lf 15771959336)) (node (lf 423355958903881742) (lf 1026932878448541828) (lf 132507192058031) (lf 16108052592)) (node (lf 15503515783) (lf 16040730831) (lf 3309861) (lf 15503515783)))) (node (node (node (lf 1335443) (lf 368675) (lf 123709085573265) (lf 3178821)) (node (lf 13758472325) (lf 132503030849681) (lf 123709890978005) (lf 116558433779736)) (node (lf 14429659287) (lf 516143) (lf 60480052314150) (lf 12885778496)) (node (lf 15101075617) (lf 5436399625) (lf 9445818464107209818288) (lf 15101075617))) (node (node (lf 13221601413) (lf 3288703013) (lf 51132995625029) (lf 3293521)) (node (lf 1543675923) (lf 1482805) (lf 6376087639) (lf 1335363)) (node (lf 119307817394313) (lf 869299194305052832) (lf 893035) (lf 16107044931)) (node (lf 55528894308389) (lf 1925327) (lf 7449862207) (lf 55528894308389))) (node (node (lf 10134610055) (lf 7449468967) (lf 122610110881991) (lf 3162479)) (node (lf 46730922074117) (lf 1531963) (lf 53332488618016) (lf 16107044899)) (node (lf 990879889287708812) (lf 5167947781) (lf 1080994218402152652) (lf 126458870415456)) (node (lf 1368103) (lf 14832738445) (lf 3326211) (lf 1368103))) (node (node (lf 79790579942186610048679940) (lf 62126769446959) (lf 6376104027) (lf 13087408144)) (node (lf 12147925125) (lf 11658630518499585720364) (lf 59930162520101) (lf 13087703092)) (node (lf 1318945) (lf 6912860231) (lf 1974385) (lf 1318945)) (node (lf 26940786647049) (lf 14966972559) (lf 3309863) (lf 26940786647049))))) (node (node (node (node (lf 548871) (lf 97318121824421) (lf 62128917192783) (lf 3309867)) (node (lf 92918464454789) (lf 62126769446957) (lf 14832853147) (lf 126453501706256)) (node (lf 1677910035) (lf 12953559221) (lf 55531914428452) (lf 126455917625396)) (node (lf 6509830161) (lf 56630687948871) (lf 62129789829200) (lf 6509830161))) (node (node (lf 2483101701) (lf 10994736881380318609442) (lf 1080987069898670284) (lf 3227975)) (node (lf 113261375774854) (lf 132503030833297) (lf 15101305037) (lf 10201423896)) (node (lf 13745439023113) (lf 35738356260897) (lf 1071984270166769830) (lf 14362001475)) (node (lf 1335331) (lf 5369266184) (lf 679987) (lf 1335331))) (node (node (lf 1105927) (lf 7315365933) (lf 50583239802900) (lf 3277149)) (node (lf 3422740499) (lf 32988906012708) (lf 778319) (lf 14362632278)) (node (lf 972865490711134344) (lf 1153027620096835744) (lf 1941613) (lf 126458065109076)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 141303419248833) (lf 88255274378863047984037892))) (node (node (lf 1122313) (lf 16040468655) (lf 999917878962077846) (lf 3342703)) (node (lf 10182981059645083369476) (lf 12685107355) (lf 123709890896033) (lf 13087604776)) (node (lf 4228128795) (lf 55531042021381) (lf 62129856897071) (lf 15301697636)) (node (lf 10847144907794593103878) (lf 6375989319) (lf 3227925) (lf 10847144907794593103878)))) (node (node (node (lf 1106053) (lf 128104447402121) (lf 62128917192781) (lf 3260721)) (node (lf 756683911430455428) (lf 62126769446929) (lf 6510321755) (lf 10200834072)) (node (lf 47830433718279) (lf 1564735) (lf 1892455) (lf 12885450816)) (node (lf 53330676293657) (lf 127008023109831) (lf 132507192107217) (lf 53330676293657))) (node (node (lf 4630814725) (lf 1433763) (lf 6107603027) (lf 3195211)) (node (lf 2951623176328392572936) (lf 132504104607889) (lf 53332690034775) (lf 11275624488)) (node (lf 13745371906056) (lf 35738289143840) (lf 132506789404841) (lf 15301640259)) (node (lf 811043) (lf 12175328519692063703106) (lf 1745077) (lf 811043))) (node (node (lf 2617434119) (lf 11611185293) (lf 1761367) (lf 3162467)) (node (lf 10403111059) (lf 103366241058964) (lf 1843297) (lf 15302156388)) (node (lf 12550627475) (lf 680003) (lf 62129722466349) (lf 123159664394326)) (node (lf 125905692598437) (lf 7315497029) (lf 3162371) (lf 125905692598437))) (node (node (lf 22541666164741) (lf 16040583343) (lf 123709622509781) (lf 83572547584016)) (node (lf 12147925139) (lf 35738222026805) (lf 9445746397716005191840) (lf 125355600674856)) (node (lf 6375858209) (lf 125908377182341) (lf 7449927727) (lf 15772467302)) (node (lf 15503532199) (lf 4058707078566841466894) (lf 3178789) (lf 15503532199)))) (node (node (node (lf 1204359) (lf 1044931881915957384) (lf 62128917192721) (lf 3277107)) (node (lf 11611021453) (lf 106114751783081) (lf 6510321741) (lf 105563317338136)) (node (lf 118207768879251) (lf 4362592303) (lf 60480052543558) (lf 123158187999296)) (node (lf 15100813465) (lf 1035941177349128326) (lf 9445818464107210014928) (lf 15100813465))) (node (node (lf 13221568645) (lf 1925307) (lf 6107586579) (lf 3342667)) (node (lf 7674638256168252850312) (lf 3959857203) (lf 6510338135) (lf 12886237248)) (node (lf 119307280507017) (lf 141300197744829) (lf 131957033582760) (lf 1925187)) (node (lf 29140078370853) (lf 1925325) (lf 884796) (lf 29140078370853))) (node (node (lf 10134560903) (lf 4228259887) (lf 51682885648406) (lf 3178861)) (node (lf 46730922074131) (lf 1556630) (lf 53332622934096) (lf 1925155)) (node (lf 12684796045) (lf 1613893) (lf 110016382146554406048989228) (lf 15772336214)) (node (lf 125906229436549) (lf 14832738501) (lf 3252619) (lf 125906229436549))) (node (node (lf 1677860873) (lf 26941189333009) (lf 123159866687700) (lf 98965710602256)) (node (lf 14295441557) (lf 4362575925) (lf 6913040483) (lf 131952670539816)) (node (lf 423372451980984342) (lf 1026937276495052932) (lf 131407143362735) (lf 423372451980984342)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 3326245) (lf 8486285992611741450374)))) (node (node (node (lf 1597587) (lf 483373) (lf 132506252353741) (lf 3227973)) (node (lf 918828891648401540) (lf 106114751766697) (lf 15101305051) (lf 117657945423896)) (node (lf 14429642899) (lf 12953575611) (lf 128108608413863) (lf 15772155968)) (node (lf 106113677861009) (lf 5436383241) (lf 9445818464106941382832) (lf 106113677861009))) (node (node (lf 11074183301) (lf 4094042157) (lf 51132995624981) (lf 3162451)) (node (lf 1812111379) (lf 33538661834789) (lf 6376087639) (lf 1597603)) (node (lf 720660063086346376) (lf 1153027620231151792) (lf 909419) (lf 16107724912)) (node (lf 55528088969221) (lf 1794243) (lf 901214) (lf 55528088969221))) (node (node (lf 11208351879) (lf 7449600047) (lf 122610110881943) (lf 3211631)) (node (lf 46732801155093) (lf 4228358203) (lf 141302345490641) (lf 16107462768)) (node (lf 990895282853200020) (lf 6778691653) (lf 1067481769849749676) (lf 15033262176)) (node (lf 25841275035655) (lf 1695823) (lf 3350935) (lf 25841275035655))) (node (node (lf 84122371432583) (lf 35737416605737) (lf 6241869907) (lf 116557896908816)) (node (lf 14295408773) (lf 106115557187765) (lf 55531981545509) (lf 116560312827956)) (node (lf 2214797329) (lf 5302181895) (lf 62129856946257) (lf 2214797329)) (node (lf 26391030841380) (lf 16040714383) (lf 3326247) (lf 26391030841380))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3a3bbc38108a9 0x75607e81d50616 0x1de607e81d1059d 0x27a3bdc42d08ad) (w 0x12dc22d477d87b6 0x1e0606f82c88eff 0x17023c1c49709b1 0xb9c0a947858ac6)) (q (w 0x115a3c3c15d02ca 0x4343bf47898b4e 0x1e3627b85168f17 0x141a3c7c66d0c5d) (w 0x3d409f47918b46 0x1e5614f82388f27 0x18d23cbc2ab068d 0x89c1d786070c9a))) (q (q (w 0x1e6e0f682d88f33 0xb5a1f6c3ed0b7d 0x177c304479d861e 0x3a409f4609844e) (w 0x1e862d285068f3f 0x1bfa3d1c4b509b5 0x17123d2c0f501ee 0x92411c47a78ac6)) (q (w 0x1c0c0d186f88493 0x65c0ca87168f53 0x1eb62d384488f57 0xf0a303c607044d) (w 0x13d41fb848507ae 0x3d40a447af89e6 0x6cc16c47b1832a 0x1ed607981488f67)))) (q (q (q (w 0x197a3dbc4b508a9 0x15c43c7c3af0f1e 0x1eee18c83308f73 0x1e433747bd8312) (w 0x1f0633485d48f7f 0x170a3e1c00d0c0a 0x1f0431847c58632 0x135a3e0c3af001a)) (q (w 0xbb42db47c7892e 0x1f2e04c80b28f93 0x29a3e6c4bb09b5 0x6f428347cf84d6) (w 0x17762ef85dc8fa3 0x11142efc5a30a05 0x1f560de81fe8fa7 0x14223ebc4ad0f89))) (q (q (w 0xc7c1a047d9837a 0x1f761af87188fb7 0x165a3efc41109b9 0x165c2af859f049a) (w 0x1f862a685b6849b 0x136a3f1c07b0749 0x1ec10047e5882e 0x1fa61af84448fcf)) (q (w 0x17562eb85d50019 0x175e16585a7088d 0xe8a3f5c1dd0401 0x12ec26c47ed86be) (w 0x1fc625684688fdf 0x1c123f9c07b0745 0xbdc2dc47f586be 0x1fe630486668fef))))) (q (q (q (q (w 0x166a3fdc3cf0b69 0x7ac11c47fd8802 0x1ffe18785c083d7 0x2e2400c4110749) (w 0x1f0c11348038552 0x1b8c3fb86e08f87 0x201e20883a0900b 0xeba302c605044d)) (q (w 0xbfc11c46318c62 0xc2c181823885ff 0x202624581648607 0x592405c0df0595) (w 0x60c3e6480d812a 0x1ec03b8674901f 0x17442e7800c9023 0x1746176833c8b9f))) (q (q (w 0x202a409c1050f39 0x80240ac1a9035a 0xd541ca48178376 0x15c418987f8872b) (w 0x1fe62df85c304be 0x16d240cc07b0261 0x36c099481b8a92 0x207e3ce85c2903b)) (q (w 0xe52410c1bd0401 0x25c05a482380ca 0x209e1b7844c904b 0x170a414c319065d) (w 0x1ec410482b8976 0x20be0f786e2905b 0xc8a418c0850165 0x122c2da4833829e)))) (q (q (q (w 0x153417d85b6906b 0x20c604a8830906f 0xbfa173c2e70619 0xc2411c42ff860a) (w 0x15ac2df43018602 0x20ee1ab844c9073 0x141241ec4c50f89 0x80a41fc2cb0b4a)) (q (w 0x131422d484180f6 0x16fa422c3811087 0x8ac19148478ac6 0x132c23248498452) (w 0x21360ce83449097 0x11aa427c4c908c9 0x6740b24851823e 0x18c03282d890a7))) (q (q (w 0x215e0da82ce90ab 0x1e6242cc3f90af1 0x146a42dc56d0ade 0x122c275485d8b46) (w 0x217e13481f689d7 0x217a430c059028d 0x11ac16c82d710aa 0x158c28b485f823a)) (q (w 0xd1c190830090c7 0xc043ed4865868a 0x2194152829b0472 0x21a62b1858890cf) (w 0x217c435c11d0f65 0x106c26584f290bf 0x107c25384f490db 0x132424f84ee90df)))))) (q (q (q (q (q (w 0x21ce2a485b690e3 0x158443ac3790a51 0x21e618785c290ef 0x50a43dc10505b1) (w 0x113243ec1470066 0x3d4167487f8916 0xc8415282389103 0x220e1a08347063e)) (q (w 0x116a442c1f305a9 0xc7c11c48878702 0x222e23784689113 0x22360198035059d) (w 0x1d1a42bc0d310ad 0x170a447c74d0ac6 0x158c28c4891898a 0x92613182489127))) (q (q (w 0x14da131c05b0a49 0x13143bd48958a52 0x226620a83a6912f 0x14922eec5dd0019) (w 0x1e41d3489b8a56 0x227e14d82fe913b 0x1d5a450c30f1121 0x225e082811d112e)) (q (w 0xbfa451c1f505b1 0x22961a383450642 0xb62453c3810a39 0x1462454c2d704d2) (w 0xc3c16a48ab89ee 0x22be13082d2915b 0x146a458c4250171 0x22d61c088b389ee)))) (q (q (q (w 0x22de3b5828d0d09 0x22be19088af0689 0x227e452889f1105 0x93e01d824f03b1) (w 0x1f3a3bec03d0ef9 0x6c412747cf80be 0x15ee2a2857a849f 0xdc21cbc355072d)) (q (w 0xd4c1b9437186a6 0xdd61a9837486e7 0x7da1bbc35306ed 0xd541cc41f78366) (w 0x15e62a285788733 0x157a2aec5430ab9 0x6c40ec455f8a86 0x76e0d881da83b3))) (q (q (w 0x2162124c1b10491 0x14f42ab48598a8a 0x7960d581e48aaf 0xaea0f3c1ab03cd) (w 0xd3c21c42bb835a 0xda61a583688873 0x7121c6c34d0719 0x14fc2b841c58352)) (q (w 0x13e62a084f88ae3 0x7220e3c1a9038d 0x64c41841c98352 0x229608688449063) (w 0xfb23d7c3530f5d 0x14fc42d43ed8986 0x176e2ed800c90b7 0x322e9c5d30019))))) (q (q (q (q (w 0x1804113400d8bb2 0x89e30182268bb3 0xaea300c6150575 0x184c15d46038c2e) (w 0x184e31683ae8577 0xeba30ac62f075d 0x18d41d746178c66 0xebe31b83ae8c5b)) (q (w 0x10e2317c6410871 0x18fc21c46338c86 0x18d632884f88873 0x13e231bc65509f1) (w 0x193c27c463f8ca6 0x1906335865c89f3 0xaea2ecc66b0bb1 0x19ac30942bb8cd6))) (q (q (w 0x10e633584388c27 0x17c227cc66b09f1 0x19b42e945f18cda 0x89e33682268ba7) (w 0x179a30ac66d0c29 0x19a42f945e78cd2 0x17ee33485fa8be7 0x189a30fc6690c3d)) (q (w 0x19a430046278cd2 0x18be334862e8c03 0x178a31ac6690c69 0x198c30745e38cc6) (w 0x36331800c8c1f 0x17aa30bc6630c2d 0x19342f645eb8c9a 0x188632686208bdb)))) (q (q (q (w 0x18f2314c64d0c51 0x1934324463d8c9a 0x176e32685da8c87 0x17da316c64d0c59) (w 0x186c2ff45f78c36 0x184630d86108bff 0x8230dc73b0041 0xd4c01043b98772)) (q (w 0x192635d802086a7 0x82326c7390041 0xd5401043498692 0xece1d9802086ab) (w 0x821dfc3bf0041 0x1cc4010464f8dce 0x194e39280208ca3 0x8232ac7110041))) (q (q (w 0x1ca4010465d8e7e 0x19a639a80208cc7 0x82335c69b0041 0x1bf4010466d8e5a) (w 0x8633e80208d37 0xf0a00fc01f0785 0x541e1467d8d7e 0x6e00d83c2802b)) (q (w 0x186a1e1c6db0cf9 0x69c324461b8db6 0x193636c864c8c93 0x18da1a4c6bd0691) (w 0x6bc31f4637835e 0x13e60d784f88c7f 0x193a31ac1af0c69 0x1b3c328464f8d5e))))))) (q (q (q (q (q (q (w 0x194e36186528ca3 0x197232ac6b70ca9 0x1b1c331465d8dbe 0x19a636986688cc7) (w 0x19b2335c6910cd5 0x1acc34d466d8d96 0x8633980208cfb 0x1952339c1bd107d)) (q (w 0xb1a34dc119022a 0x1af60de86bb8f42 0x1afe15c82b70f85 0xd4a0ecc03503b1) (w 0x1492367c119022a 0x3ec32746d983de 0xe0438346e781da 0x10d41c185d48dfb))) (q (q (w 0x1c1a388c45708b6 0x19f2392c70d0ac6 0x1632394c119022a 0x7bc291472d882a) (w 0xa3403a82048e63 0x1ce60de82c68e6b 0xd0414c82a31111 0x63c3ef473b868e)) (q (w 0xb3c12781648e7f 0x10c421787c08fbf 0xb3c0da85068f83 0x112c22280d30b46) (w 0x2226256846c907f 0x1f0a45cc7ad0591 0x1fba3e1c1e103c6 0xc3c19e48bb82fa)))) (q (q (q (w 0x22fe25885c2917b 0x2306203840f075d 0x1362461c0ef0ca5 0x14fc2c448c58966) (w 0x6a40ff48c78a7a 0x10bc22348c98356 0x35c08585dc9197 0x2336099813101ba)) (q (w 0x233e06b81070259 0x2312468c0d30891 0x233c2ea48c5891a 0x2304466806f00d2) (w 0x103c20388c50c62 0x230600685e8881f 0x1952466c07b0409 0x234e00a801b003e))) (q (q (w 0xe9c10285010b19 0x2e246ac07b0822 0xd7c1d348d7812a 0x170a46dc07b11b3) (w 0x237e25d88dd8636 0x1a4470c10b0261 0x239621e85a891c7 0x239e29e853f0b0d)) (q (w 0x6a40d785050d99 0x136c2c185be91d3 0x12542da48eb8976 0x23be2a4850291db) (w 0x1724139817d068d 0x1cba478c4cf0afa 0x23ce1a5835111de 0x16da475c8f111d5))))) (q (q (q (q (w 0x21cc3a248f18a7a 0x23ae18388ea91eb 0x1c4c47bc54911d9 0x23ae14588eb0e32) (w 0xd1a47cc61905f9 0x103c3e648fb8b92 0x60c47988c71192 0x23543a2440f91d6)) (q (w 0xdd2207c8eb081e 0x23561ed87cd807a 0xcc2207c5af081d 0x9642e048eb862a) (w 0xd2c22248fd84ae 0x9642e248ff869e 0x13c100490184ae 0x1fba481c0690262))) (q (q (w 0xde41d249058306 0x24262b885be920f 0x242e14a85d90c15 0x18e2486c02d0a11) (w 0xb4099490f8c26 0xd341a587f29223 0x24562a085049227 0x80248bc5710b81)) (q (w 0x1f4a48cc1ab0352 0x16e21b2c55106ca 0x15442da491b85e2 0x230646080e6923b) (w 0x146a48fc18309b1 0x954455492180a2 0x374099492384b2 0x13dc282492580de)))) (q (q (q (w 0xf9c1f58516924f 0x244603789109253 0x140a490c04f1241 0x6fc486492b89ee) (w 0xf341e88508921b 0x11fc0618438925b 0x197c48b492f887e 0x15043cc86150626)) (q (w 0x245e4968505124e 0x170a498c53f0b7d 0xc1c16749338626 0x24de27b8920926b) (w 0x10e449780c9025d 0xb7c2db84fd0b52 0x24c4305890b05c6 0x63426982950b86))) (q (q (w 0x8f447e848f092a 0x134420489089273 0x183c0498295015e 0x17942f486410bc6) (w 0x2304073804d126e 0x24e40988133017a 0x125411e81fd037e 0x2372026c8fd092e)) (q (w 0x17e430a82270972 0x14f412084f703ce 0x2304488890d0a0e 0x8040988133017a) (w 0x16fa049c90311fa 0x2be25c84db07ca 0x16da2f1c53d1229 0x240e2a98641847e)))))) (q (q (q (q (q (w 0x182c14a80750125 0x178c0c180af0c26 0x125c24a82bd009a 0x13648188fd091e) (w 0x8942a082bb0b51 0x39c2f284390c26 0x6fc0988133017a 0xc4c197409383fa)) (q (w 0x245c3cc85b301cf 0x63c05780930bc6 0x125c24a82bd009a 0x13648188fd091e) (w 0xe9a049c5af0d81 0x13f42d442258a02 0x10e605e88c08577 0x1422021c04306a5))) (q (q (w 0xbc407345e38b66 0x242620983a681cf 0x125448980930099 0x1d12026c40f120a) (w 0x13424a80938b5e 0x7c00d8650809b 0x1344824911802a 0x24562d78748809b)) (q (w 0x245e0df806f0409 0x4c4099804f0871 0x20aa49cc8c90406 0x1ec49c493b861e) (w 0x24e615e89171226 0x24e249ec1050261 0x12b42e1404d809a 0x60c24a804c9273)))) (q (q (q (w 0x10e0d88042809b 0x234a49fc1730259 0xbb42dc48d38e3e 0x13602687ee9283) (w 0x1324a1c6610ae1 0x1504281404d8306 0xf2c2da49458a7a 0x18b432c8556928f)) (q (w 0x251c4a5c2471293 0x125426e85b90b6a 0x1d9c0578093118a 0x199c2b840938e5e) (w 0x1340c18092929b 0x9fc303404d881e 0x7cc291409384ea 0x198a2bac575081f))) (q (q (w 0x1d5c00f80150036 0x25464998798929f 0xe8a4a9c42f0889 0xc3c19f495586c6) (w 0x255e1d884cc867f 0x17524acc32305a9 0x238e47188cf124a 0x249625c84b10c59)) (q (w 0x256e25c84b10c61 0x109a4aec5490b19 0xa6c11c495f87e2 0x6641a34961854a) (w 0x25961bc846c92c7 0xe4c2354967820a 0x25ae4a0883e92d3 0x2d24b6c2af068d))))) (q (q (q (q (w 0x7ec2c4429d853a 0x5920fdc5051156 0x158c0fd496f8132 0x18ac1c641fb89ee) (w 0x242603b890892e3 0x23aa4b9c3e709b5 0x248c198427b84f6 0xd6c2a8850291d7)) (q (w 0x25de2f981c492eb 0x25e61f283e10a2d 0x25ee1a6834b0741 0x712142c2850665) (w 0x133c2e6497d848a 0xd9c06e844a92ff 0x260e17b85b69303 0x18c1fb84630729))) (q (q (w 0x54e067815288c7 0x26160c6841309b5 0x16220acc1590165 0xd7c4b549878a92) (w 0x262e08e81429313 0x132c4c6c05b072d 0x14324c7c46908d6 0x16413149918a8e)) (q (w 0x264e17b887284c7 0x136a4cac11d08d1 0x47423549978822 0x105e20b858c9333) (w 0x11a44cdc3f7072d 0xdf428b499d88d6 0x15c0a4499f8aca 0x25c05c49a18286)))) (q (q (q (w 0x77442e87769347 0x221c187810505a6 0x26961c0885d8b86 0x269e07480f30c9d) (w 0x4fa4d4c1890f45 0x7da4d5c0f3010a 0x43c2ee49ad80c2 0x18c41d787110212)) (q (w 0xfb61f683ee935f 0x23ba1f7c56906f6 0x17cc31849b189ee 0x22624dac1c51367) (w 0x48423549b780ee 0x177e2ef84489373 0x111a4ddc35f0895 0x11224dec47d0902))) (q (q (w 0x26fe1a5834f01be 0xd1c1a082e90491 0x23fe24a88fe9383 0x270e1a5834d0745) (w 0x1f924e2c19709dd 0xd3c2d447e5830e 0xd3440349c786a2 0xd2c28148078696)) (q (w 0x66c27649c986a2 0xd3c1a687b69397 0x27604e8786939b 0x11624e7c0670745) (w 0x273a4e8c34f069a 0xe824e7c34b069a 0x275627889d38802 0x275e00f80150691)))))))) (q (q (q (q (q (q (q (w 0x5024e0c9c1059d 0x276607981650062 0x276e23483f708d5 0x13c24eec2890661) (w 0x18c23449df833a 0xe4423349e188ca 0x19c15682148723 0xd441a6886293c7)) (q (w 0x27960cb814890c7 0x13d24f3c0770261 0x23440a049d393a6 0x1c9a4f4c34b069e) (w 0x107c27649eb939a 0x45c07580d093db 0x1cdc00d89d693df 0xe4608d839093af))) (q (q (w 0x8123f0c2f90fc1 0x10542c549f18392 0xd22147c28f13e7 0xbdc16349f581da) (w 0x27d607d89f493ef 0x108c4fcc0990171 0x27f60da850c93f7 0x27fe0ca80f502bd)) (q (w 0x255a500c8ff0e55 0x280e2348957876a 0x19ea502c1dd0405 0xd341d084130326) (w 0x16ac39189e90696 0x65c4f4467b823a 0x16ac391867b0e56 0x115233dc9cf023a)))) (q (q (q (w 0xd3c1a689e9898a 0x1c9a33dc67b0e4e 0xd34082811d08b2 0x65c3954a07869e) (w 0x282e4f487269413 0x1c8c33d84731401 0xd3c1a68a0b0b56 0x27ae4f5872a8cf7)) (q (w 0x113424284a913ad 0x474234846b07ee 0x275e4e6872708e2 0x27d2505c4850999) (w 0x11c423589d710aa 0x27364e68727023a 0x23fe4e688ff0e45 0xb5a4e6c065072d))) (q (q (w 0x281c0a349d7823a 0x282647f8a0893eb 0x28244e1806713e9 0x19c468813e93eb) (w 0x1c8c4e18a09140e 0x1cac1a5834f08ea 0xb62468c9f511fe 0x1040a248ff83de)) (q (w 0x16c4cc49c3806e 0x273e4e7814693eb 0x16bc37d4a09832a 0x11d423889ea941b) (w 0x27d40cf808e93d7 0x270e4e181450286 0xcba506c2f71419 0x27ac4e7817d0f3a))))) (q (q (q (q (w 0x2824387479d941a 0x1e7650389eb0f3a 0xf402080110f0d 0xdc41eb83b506ee) (w 0x65c468879d0cf6 0xdc63ce87231402 0x17f233dc5fb03cd 0x218c39e479d8c7a)) (q (w 0xdc4489869890c7 0x5400f865291a3 0x194a489c74b0036 0x15e24e7c0e901e6) (w 0xa5c3ca49eb84ce 0x280621684588f2b 0x281e1e8847d075d 0x145c28d825d03c9))) (q (q (w 0x16d41e683a09413 0x1772506c54b081a 0x16e2507c0d901c2 0x7c3354a11892a) (w 0x284e35480150036 0x16dc01585dd140d 0x285616385b90592 0x285e01d80310421)) (q (w 0xce01f80330421 0x16e201fc6bf0591 0x61c26d46bf85f6 0x43422b4a198826) (w 0x47423984669437 0x287e29686d8943b 0xbec16382450b75 0x8a4118830c8b77)))) (q (q (q (w 0x6a40d689f69443 0x21f4074864893ef 0x27dc3584a238286 0x289e08e86c4944b) (w 0x146a514c1ef05a9 0x28ae0d781ab0702 0x2692516c5490a09 0xd7c36049a5896a)) (q (w 0x16b436685070b5e 0x1f9a517c1af0352 0x141a3f3c1a90356 0x4843cd4a3186be) (w 0x6bc0d48a308f37 0x46408a86489467 0x21160828844946b 0xcf251bc1811051))) (q (q (w 0x27d40a34a398332 0x6c00f86489477 0xf3c1d04649802a 0x28fe30b8632947b) (w 0x6bc0d6842d0b51 0x6bc0d588929483 0x290e25a85be9127 0x2916366854911d1)) (q (w 0xe52523c39b09ad 0x4fa1fcc52307f2 0x1dfa524c1190106 0xde41cc88ff020a) (w 0x85a1ccca49089e 0x152436e82ab0a5e 0x287c0f786cd0a0a 0x22425b88870da2)))))) (q (q (q (q (q (w 0x6bc0d48105146a 0x52423a86c90732 0x80435643998112 0x6ac09f88ff00ce) (w 0x15f447d477f8352 0x9cc0a4829508ea 0x2464464806700f2 0x87635a8221043a)) (q (w 0x28d410e83990d59 0x65451586d10efe 0x3942f4860f0d6a 0x27dc16582c705da) (w 0x24001812301ee 0x28bc35886c10352 0x152436e4003835a 0x289210ec6cd11d2))) (q (q (w 0x12843244221945e 0x1b621ccc6d70952 0x85c13183f987f2 0x16ac52286dd0556) (w 0x14b410e426383de 0x15cc29145e98a5e 0x98a307ca450dba 0x28ac35686d10bd2)) (q (w 0x88435a844f0fce 0xe001868f0d82 0xa131c3991075 0x1f6c3ca40039482) (w 0x192651986cc8733 0x1ac40d481ad0595 0x12d426b47db945e 0x20ee069883a9193)))) (q (q (q (w 0x1b424fbc3f309e9 0xc51348939126 0x19262988648944b 0x289e0d0842509e5) (w 0x1b1451284730285 0x1f32515c19d0006 0x59422685ab083e 0x1b04252846f09ea)) (q (w 0x674515868f102a 0x88435a80030d8a 0x6b40d482c705da 0x23523e6ca2f0d62) (w 0x28ae0b2844d0b56 0xaac25d833f0b85 0x88435a87e70d5a 0x1b240d482c705da))) (q (q (w 0x6b451786b10f9a 0x1b5c0d38866867f 0x1a3c0ca82210d6a 0x1ad43ed80d3067e) (w 0xc041cc433f8442 0x1b5c0d388af10ca 0x9cc1768346834f 0x6b40d581ff058e)) (q (w 0xe6651786b10352 0x6541cc81a70d59 0x69e11086b5144a 0x1ac40d388150d1d) (w 0x16ac36041a7945e 0xcfc36e8a45034e 0xcfe2d58a44834f 0x287c0f7846105b1))))) (q (q (q (q (w 0x256a1ccc0030d8a 0x1ae400484b10c5e 0x1ff2230c0030daa 0x11842df84d70ac2) (w 0x23a44ba85470b66 0xb1c2f483990d9a 0x173415586c90352 0x1b1440a86c108de)) (q (w 0x6bc0d685a90006 0x28bc35887e70d5a 0x16cc5234399834e 0x25d4493850708c2) (w 0xe9a2f4c1af0352 0x1374230812b079e 0x151c2cd840109ae 0x123c51f44618b6a))) (q (q (w 0x1b342988461092e 0x14641f485610bd2 0x16a41cc86d10a36 0x240d585cd0556) (w 0xb1c36a86b9035e 0x1b240d481ad0596 0x1ab440a86c108de 0x28bc35881a70fce)) (q (w 0x11bc2e480030d8a 0xc36288150d82 0x260d38a2f0d62 0x100432482ab0b35) (w 0x8041d385610d5a 0x4fc36880670a32 0x16d422085470efe 0x17343ed80d30b52)))) (q (q (q (w 0x6a40d681ab0b92 0x69c3478a25035e 0x5f41ccc6c9092a 0x19c40c9839888c3) (w 0x1a3c23084dd0826 0x11cc36086c9092a 0x1b14004868f08e2 0x27d451140098006)) (q (w 0x4740048195028e 0x141a001c0030d8a 0x6a427d860f04c6 0x1b32131c009035e) (w 0x7bc13183998b56 0x146c2f4839884c7 0x16a416382630da2 0x1f6c06980df0d82))) (q (q (w 0x6b40d585c70d92 0x1a3c0d381af0352 0x98e51786b10006 0xe6651788150d61) (w 0x1b04131833f0db9 0xe001868f0732 0x16a416385e90a35 0x14c436886cd1466)) (q (w 0x6ac26785c90a5e 0x1ac40d781a9035a 0x8720d5c1a7145e 0x224a0d7c1a70b8e) (w 0x171c36e81af0a5a 0xc0d381ab0d92 0xc11086b48007 0x28940c981408007))))))) (q (q (q (q (q (q (w 0x1f9c03c868f0ce2 0x34c48c80670012 0x6b400186ad0596 0xe0d48a2f0d62) (w 0x18fa004c3710d31 0xd4431a41a786a2 0x6ae1a886368353 0x220d6c35109f1)) (q (w 0xc1c4ff41af937e 0x88629e8a06843b 0x9ea131c49906c9 0x130c1f7427b830a) (w 0xd961e4891c867f 0xcfa1b8c499128d 0x4744e1433f880a 0x123424983ae8733))) (q (q (w 0x118627b87d087df 0xc17982fb1215 0x13e603d87be891b 0x8022f4c1c30595) (w 0xfba307c1e300d2 0xc3f48449141e 0x10d408484588c6b 0x145a31fc3810c6f)) (q (w 0x19c627b86498702 0x792347c7691221 0x42422b46998092 0x12643fd84448d5b) (w 0x173c2f280e28d63 0x8f40e446b58006 0xa0c14084188d73 0x45c07581428503)))) (q (q (q (w 0x11d40d181488d83 0x1b262d184568d8b 0x82366c5490e59 0x1a2c00d8015003e) (w 0x1b564fb84ee8da3 0x111c22583610f81 0x1b5e00185b30a96 0x1b7620f84a709e1)) (q (w 0x1dfe12a825d0b15 0x16d433984430fb1 0x120431947bf8a92 0xa160c582848f9b) (w 0x1f4602b805b08cd 0x125c2c689030f31 0xc2a48411091e 0x1f9e25e85be8fb7))) (q (q (w 0x115a3f4c4c50b7d 0x1e6225fc10d097e 0x1ff600184bd0986 0x1fe23c0c2b70f01) (w 0xc42d47f98006 0x1f0e00187c2902b 0x322e7c0030b9d 0xc2e9400d8006)) (q (w 0x1f0600187c08ba7 0x17522eec0030bb9 0xc2ed45d58006 0x181e00186068bb7) (w 0x1812304c0030c11 0xc2ec46058006 0x89e00182268bb3 0x2542388c0030e21))))) (q (q (q (q (w 0xc3cc485b8006 0x24e00180928f33 0x238a449c0031215 0xc46048af8006) (w 0x10e600184389183 0xfa471c003135d 0xc50a403f8006 0xe0018a0e91d3)) (q (w 0x193a485c4030f31 0x624197491181e2 0x176c30349198632 0x2f405f8176923b) (w 0x254608e88fe82ef 0x26be0f7852d0a45 0x17d22bdc57b0b35 0x270e0e389bf8bb6))) (q (q (w 0x79630285fb03c9 0x19b24fbc4110b15 0x1d8400f80150036 0x281e2ee83ae93ff) (w 0x283e201837b0741 0x11a250ac1990685 0x6f41654a23823e 0x85c01a8212944b)) (q (w 0x68c23984f4945f 0x7ae0d981ea9467 0x28d630986450935 0xb1c164802b1385) (w 0x16fc1f185869387 0xdec22a4a418ad2 0xe4c2924a458986 0x9642b841f183e2)))) (q (q (q (w 0x292e1ac8a06948f 0x286a43ac1dd10e9 0x1efc3ba4a1b898a 0x81403c868b055e) (w 0x14a23dfc1bd04e6 0x1b343ba4a4d83de 0x1bd415482ab0da2 0xef41db82730f7e)) (q (w 0x24e42794a4f8782 0xef41db842b14a3 0x151450285228857 0xaac37a8a5380f2) (w 0x9cc368842b0a56 0xc3c1e083bd076e 0xcec52787690672 0x293e44b81468857))) (q (q (w 0x15143f188751081 0x295452786a894ab 0x9cc20080b10dea 0xc3c21582a914a2) (w 0x1e62058c33b0672 0x15ac2dc84b105e6 0x135c1f587370a76 0x10ae24a854b0a9a)) (q (w 0x1044527c9f70b1a 0x1a3a528c2730eea 0x1e42cb852b11b2 0xabc36884290826) (w 0x150c2a286f514a2 0xedc1de89ff0676 0x104c52748d98782 0xaa415586d10eea)))))) (q (q (q (q (q (w 0xef44ff827311b2 0x2c446cc3c1076e 0x293e25a85c28163 0xabc3ba4a51861e) (w 0x24ec4ff4a578d16 0x29661e083b7077a 0x24e452dc4a509dd 0x1d2c19c8a59061e)) (q (w 0x1cc2058c33b0162 0x1b343474a598a8a 0x1b441398a590a5a 0xedc1e083bd0552) (w 0x1b42366c2ab0eea 0x9cc157852b14a6 0x294e1e083bd076e 0x12b42bf883509e1))) (q (q (w 0xe9420085c30b82 0xc3c2a2852906f2 0x1d5a52ec20303ba 0x1aa42398a5f9122) (w 0x294c3ba8a5d00f6 0x9cc46c87bf0ed2 0xcec0588339061e 0x27fa3dfc6cd0dea)) (q (w 0x11c423a875714a2 0x23661e083bd076e 0x6f4529c5ab0ed1 0x2364509807b040a) (w 0x23661e083bd076e 0x1d2a52ec1bd0409 0x1b3437a87bf11b2 0x1c2a058c2730162)))) (q (q (q (w 0x1efe05886cd8b5e 0x151429180650a41 0x7d442a852891b3 0x27543b048558a8a) (w 0xd7c4c4848b092a 0xe5422e85ad0d1e 0xde41e083bd076e 0x12544e9876093ab)) (q (w 0x1a3c1af89890916 0xef41db83c10b5a 0x275429449d386f2 0x1ec50949d58a8a) (w 0x1d844a784730406 0x7bc25d84c50dea 0xedc4ea85c303ba 0x11924eac3c1077a))) (q (q (w 0x12b4262894f13a6 0x9cc42a89d50b86 0xc3c1e083bd076e 0x2c4385833b0672) (w 0xb62058c7bf0e96 0x16b43b447bf823a 0x51c4fa8a5e93a7 0x275619c830f0232)) (q (w 0x45452fc0e90285 0x51c066814894c3 0x2754530861a94c7 0x46430d49d58672) (w 0x4144434a61822a 0x4743ab84c510fa 0x275443e80b10ede 0x11cc3b048878672))))) (q (q (q (q (w 0x170c44884bb129e 0xc3c1e083bd076e 0x5fc0994887910e 0x284c532c07713ab) (w 0x37c1db83bd0782 0xedc1de83c11426 0x1d2c2d5853294cf 0xaa415586d114ce)) (q (w 0xef41e088870162 0x11bc3b04533876e 0x170c44884bb129e 0x299e1e083bd076e) (w 0xabc36884f913a9 0xc3c2e085630eea 0xef41e088871426 0x29a6058876f076e))) (q (q (w 0x1bd4533874b01be 0x221c509830f0a66 0x14ce1db83bd0782 0x34c167850b0a69) (w 0x1c2c05886f514d2 0x1dd219ac3350a66 0xc3c19a82ab0f0a 0x27fa19ac0b10ede)) (q (w 0x1654279850b8976 0x1e142e18775095a 0xf0419d8339061e 0x2c43b783b7077a) (w 0x14541d24335866a 0x1bd420080750406 0xabc15585970da2 0x9cc3c285c10eea)))) (q (q (q (w 0xcec18785430a8a 0xef41e088871426 0xcd4058876f076e 0x170c26088148163) (w 0x5fc09843358b82 0x14ce06f812e8673 0x12ec26b4887820a 0x80c0ee82d494cf)) (q (w 0x158c25d85be94d3 0x1ff40f088a694d7 0x158c2df87370a76 0x1c2c16286d6914f) (w 0x21042d6820503c6 0x253c2398a1300f6 0x122c2dc82df114e 0x12b41f184f309e2))) (q (q (w 0x16fc2a5854d0802 0x158c3c288690b16 0x14ec1e083bd076e 0x1bd43ba87690e6e) (w 0x15343cc46d78e96 0x29b608e8146914f 0xb5a537c2f30c0d 0x8cc4d6c2d5135a)) (q (w 0x29ce28780b114e3 0x27ca53ac0fb0d89 0xef415486d104e6 0x1dd42b183b70782) (w 0x24fa4f9ca730556 0x69427a4a7382fe 0x1dc154868a94ef 0x29e63f183a50dea))))))))) (q (q (q (q (q (q (q (q (w 0x7bc53dc8410de9 0x9cc53ec52303ba 0x284c2a289f30ede 0x29fe1db83bd0782) (w 0x295a53ec54514f9 0x1b4252bc4110826 0x5f40d2813100ee 0x2a061e083bd076e)) (q (w 0x9cc0ee820d14f5 0x1c2c443874a9507 0x1ec2d685ab05b6 0x1bd40588a830a72) (w 0xabc27c8a68950b 0x2c413986f5150a 0xedc1de83c11426 0x105453c4a8594fe))) (q (q (w 0xaa415586d10eea 0x2a0c2948379150a 0xef41e08a1314fe 0x27cc3b78545076e) (w 0x29fe0de870a94f3 0x14ac347807914b9 0x2a0e1e083bd076e 0x1dba542c1ef0edd)) (q (w 0x2a264f98a8794b2 0x41408e8a010ead 0x14843a5837905ae 0x7743ea87690b56) (w 0x2a2429185450dea 0x1dbc058854504e6 0x16a2500ca7913e6 0x2a0c3684a89886a)))) (q (q (q (w 0xef41db8273055e 0x2a0e4f9876f0782 0x1d5a545c4fb0a71 0x41408e83791086) (w 0x2c42a282d30a52 0x2a3653c89f30ede 0x1d2c44b80f3027d 0x298416b4a8f94ea)) (q (w 0x1d2c1b780449523 0x163421580f3012a 0x2a3c4ff8a5713ee 0xf041de83b704e6) (w 0x1da453c819f0eea 0xad40da81bd00ce 0x8b454181ff0406 0x9cc0ee86f50466))) (q (q (w 0x29e45008a8d1522 0x4641ca442b8162 0xb4c294811d14af 0x1514500842b041a) (w 0x27cc3b780b1077a 0x1e4101442b94f2 0x9cc29c82af0da2 0x7741e083bd076e)) (q (w 0xb540f786f50b5a 0x1dbc058842b0e16 0xde4421442b93e6 0x4743ab842b0a42) (w 0x2c42a282d7020a 0x2c653c89f30ede 0x1d2a215c06110c1 0x210e21686d18b5e))))) (q (q (q (q (w 0x29b2430ca7d0d51 0x29f403386a90342 0x20f43ab49f38406 0x9cc29181dd13e6) (w 0xac42a2871f0dea 0x27ce119822d0162 0xe52500c5450a41 0x2182536c3bd089e)) (q (w 0x2364536875708e6 0x21861398a0113e6 0x21843b082730f79 0xd52430c0b10e3e) (w 0x64c0a080f301d2 0x20ce41980d091b3 0x2141aa80e905b6 0xac436d811d11b2))) (q (q (w 0x147c0588233045a 0x1c2a28fc39310c2 0x1da4139804d14ba 0x23660c087ba8db7) (w 0x27ce058871f04e6 0x1fca28fc51f0d52 0x11bc354874b06be 0x1ec36d4a0188e6)) (q (w 0x1f0424a84448db7 0x1b4039840b0806 0x1d2c1af83a30742 0x1d8436d86a908e2) (w 0x14ec1bc851f1402 0x14ac3b486f50e6e 0x2c411682b310c2 0x20fa28fc44f0466)))) (q (q (q (w 0xcb41af82ed092a 0xb5c2d7830f0e96 0x4740ff81bd0e16 0x1c7c13986db0d52) (w 0x1b6e22787690162 0x214430d87cf1061 0x165415883bd08e6 0x77436d876103ea)) (q (w 0x14ac2a2851f0a52 0x8cc058822d0566 0x1aa22cac6f510c2 0x14a40ee85951082) (w 0x1bd413985450a3e 0x12f40848a068a3f 0x115422c83e306b6 0x210c3f187f3008e))) (q (q (w 0x14a43858379072a 0x80c10281dd037a 0xef42a2807b122e 0x1bd413987370a76) (w 0x14ac3b4851f0eae 0x2c411682b310c2 0x1b4438545958466 0x8141d181bd06be)) (q (w 0x27a236dc7690dea 0x1c2c17b82c70b4e 0xf8c50348318b5e 0xe8405e83c908fa) (w 0x1124222845508b2 0x1cdc29d842d06be 0x16bc53f8830907f 0x1b6c039883f0e96)))))) (q (q (q (q (q (w 0xef41bc8395008e 0x1bd4058871f04e6 0xaea36dc7570ed2 0x16dc35a88318182) (w 0x112406982cf05da 0x210c2d7874b06be 0x9c0de806d0e16 0x7740ff8203036a)) (q (w 0x1d5c2ca86db0a52 0x9cc39b85450a3e 0x218429587690dea 0x8cc058822d0566) (w 0x165625284f08a3f 0x9cc08e88d90d51 0x147c47f80b10e3e 0x1b6c42a83948db7))) (q (q (w 0xef42a281ef0a52 0x414096451f8a3e 0x2c417b871e8db7 0x90c1238504907f) (w 0x58401c815e90ab 0x8dc11989588073 0xae43e141618162 0x16b43854861856e)) (q (w 0x27a618c85c092b3 0x16d2500c35f08c1 0x22043854a6d8922 0x9cc19682ed05ee) (w 0x2ca440c0b10e3e 0x82c0fb4a79812a 0x1944dc420b80b2 0x20f438f4a7f83ee)))) (q (q (q (w 0x1192546c0b11507 0xef40f683970fae 0x11bc53f80b10e3e 0x1d5c119851f02c2) (w 0x17342cb4a8f951a 0x158c3ba82ad0852 0x8342d587691156 0x150c1de83b70a8a)) (q (w 0x2c4547816103ba 0x1aa22e6c51f0ede 0x29fc101847100f6 0x2a343ab85cd0dea) (w 0x77428f82730466 0x182433345cd82c2 0x834103850c8ccf 0x14342c984f4841b))) (q (q (w 0x1aa40d0814102b2 0x7fc212807b036a 0x83437a82b10406 0x3c030805f06e6) (w 0x9cc2a183b7045a 0x58410581dd0162 0x17e2e682330a3e 0xccc2dc817d1011)) (q (w 0xc341b9804105ee 0x274c106877d0e16 0x1da402f81f7055a 0xedc11b8233045a) (w 0x147c0b082730a86 0x106058871f0b9a 0x1d5c4f989990d51 0xef44e68041116a))))) (q (q (q (q (w 0x5840ee851f0ede 0x172c27584448083 0x8344238357095a 0x162c3b485a30802) (w 0xacc2b188ab0a32 0x8cc11680410eea 0x5840ee82730a86 0x17343a5851f0ede)) (q (w 0x225c35440418162 0x22e418780df05ae 0x1c2c1ab82f7065a 0x150c3b489d3041a) (w 0x1c7c2e6874b04e6 0xcca02fc1610162 0x1c7c139815985ee 0xe043ab420d8162))) (q (q (w 0x1b6c16b422d88e6 0xc3c38582cf01a6 0xccc198820d05da 0x1aa40c5820704e6) (w 0x1a2c02088b3045a 0x22ac2b18775055a 0x1c7c0b081dd00be 0x17e28f876f0162)) (q (w 0x9cc0b081dd14f5 0x16f4440420d80be 0x1d5c28e842d08aa 0x8343548473045a) (w 0x17c37a81ff036a 0x5840ee82730082 0x17343a5851f0ede 0x12543fb40418ec2)))) (q (q (q (w 0x1042d6870b00bf 0x17343a580b10e3e 0x8b62b38798841b 0x17840c8818f00f9) (w 0x102c2e98333074e 0x70c3e08431107e 0xd7c1c285070c6a 0x9cc39b853b03f2)) (q (w 0xfa427b85cd0e96 0x1c7c02088b31156 0x1dbc10687690162 0x1bd40b081dd0a3e) (w 0x5840ee82730faa 0x10203ec20d0ed2 0x646058871f0312 0xb3c06984951375))) (q (q (w 0x8343b485cd0e96 0x81c03e870b0082 0x644199420782c2 0x1c7c139820705da) (w 0x1e4c35441918162 0x2c438f817d031e 0x8cc28f81610416 0xfbc2de84d8840f)) (q (w 0xcc412f82df0c12 0x1840dc82070666 0x64437a81f703fe 0x14ec119807d0e16) (w 0x17343a582730e6e 0x10445988ab07d2 0x8343b480b10e3e 0x5840ee851f0ede))))))) (q (q (q (q (q (q (w 0x18617b89188083 0x17f203ec1b50431 0x58650480b18bb6 0x135a0c8c48f1029) (w 0x82e25a82078822 0x1e62106c0411099 0x37c45c42b185be 0xc3618c85c48567)) (q (w 0x16321f7c0f70285 0x12b44ca442d881a 0x34c1ab887e89d7 0x152416587d90b6a) (w 0x6f4516451f837a 0xd7c224456789ee 0x77441086cc8b27 0x1f8c3a583790a52))) (q (q (w 0x1da437a807b11b6 0x1664354852b0a5e 0x1dd42a2859d0802 0x1d5a2e6c0410a86) (w 0x24ec1a245e188ce 0xef43b084290332 0x1042a185450b3a 0x18d63ba871f076e)) (q (w 0x16bc3a5835f13a5 0x1a2c03b8401074e 0x150c2a2859d084a 0x24e236dc7750082) (w 0x11bc1068465061e 0x14c43b4835f0e96 0x1042a185450b32 0x1d2c06f89d48efb)))) (q (q (q (w 0x1d5c3be85350b56 0xe941d383790702 0x1a2c03b86db0e16 0x17343b78635084a) (w 0x15142cc859d0802 0x1dd438f80410a86 0x123c26b45cd8d52 0x14ec4ad86310c6b)) (q (w 0x1ec48346db8e6e 0x151452c86f50a42 0x1e4e24a89888efb 0x274c404c5af0e96) (w 0x141c033807c907f 0x774455407d874e 0xb1c15b82d5102a 0x13dc2a9807d0a02))) (q (q (w 0x1d2c52980410e6e 0x16dc2478495092e 0x66419e82ed0b72 0x24ec020883f0e16) (w 0x29c203ec77d0ede 0xef4214807d1276 0x166c200877d076e 0x1d842a185450082)) (q (w 0x1f63ba871f0b8e 0xae409780c90b51 0xe9c1b185d501aa 0x6642e882c88193) (w 0x175434580d50572 0x1b6c064807100ee 0x10439b838506fa 0xede3b784f712ea))))) (q (q (q (q (w 0x15b450485fb0db5 0xedc1d2851700d6 0x24ec3b784f712ea 0x16a406a862e876f) (w 0x18c440a82e30592 0x12542a985c30b7e 0x16e42db84d1091e 0x1a2c0cc833d05da)) (q (w 0x26941db84030826 0x10439b853b1276 0x1dbc27b897503f2 0x141c4be8502876f) (w 0xedc404870a877b 0x1d8429785310ed2 0x35450343b78b8e 0x24ec2878a708853))) (q (q (w 0x18be3e084468ba3 0x1dd42e385d10ec1 0xb1a36dc775076e 0x12344498809856e) (w 0x20fe313838c891b 0xd6c25a895b00a2 0x26143f180af0262 0x1234209818d1212)) (q (w 0x6f410288fd1206 0x1b6c3b7852b0ed2 0x1d8439b853b0e16 0xedc37a807b0b8e) (w 0x12363ba871f00fa 0xb5c421810508ad 0x1b6e25a85c3061e 0x17443b7852b009a)))) (q (q (q (w 0x1f41db86f5091a 0x1dd438f85c70ec2 0xede2b685be80fb 0x1f42e6448d8972) (w 0xb421c407d8d52 0x1f4192897e8b9b 0xde41c085e08ba3 0x4c40828a87074a)) (q (w 0x109434580770316 0x166c20084df09d2 0x137e02085430a8a 0x1dc09889370191) (w 0x1814113860d0526 0x14ec073833311fa 0x16dc2a984f70e6e 0xd7c45c40c985ee))) (q (q (w 0xbdc51b45e181be 0x1b461af86d09087 0x240c48e484d874e 0xdf42a989b490ff) (w 0x12441d085030a0e 0x16bc3a5835f12d6 0x1cdc29d884d00e2 0x1c2c27b897503f2)) (q (w 0x220625e8a06909b 0x154c455c5f50389 0x37428185070bb6 0x24dc2d7874b06be) (w 0x1cdc0988133017a 0x25ae385876909ee 0xe7420c879d1411 0x25e44ba807700d6)))))) (q (q (q (q (q (w 0x1e763b4896b09ee 0xd7c4b5c49112a5 0x10cc25e845492fb 0x1e724dac38112ff) (w 0x1da4421884d0302 0x137c29785310ede 0x137e3ba876103f2 0xc5c01580bd1239)) (q (w 0x4c409982f900a6 0x2104198820501ce 0x1a2c144818b0666 0x14ec20084250fc6) (w 0x195a3cec07b0e6e 0x155c47e89d38bb2 0x16dc19983d10482 0x2756073853b0b72))) (q (q (w 0x1f44ea82f712b1 0x143c29a818109f6 0x1d8437a879d0b36 0x1dd402086a900fa) (w 0x24a4eac5430a8a 0x2074199804f0bb6 0x1cdc29d82f71042 0x1ec0998131017a)) (q (w 0x1441b188c093e7 0x1cdc3f183a711b6 0x2102516c0bd00f6 0x14a431481dd0126) (w 0x14ec2a2844f071a 0x812049c3790ede 0x1d5a52cc1b904fe 0xf8404987f908a6)))) (q (q (q (w 0x1fca049c53b00a2 0x1c2c51680930da2 0x39c098813313e6 0x1dbc295876914b2) (w 0x1dd4020879d0b36 0x24e03d85430a8a 0x24a368c90f0831 0x137c37a89d50302)) (q (w 0x1f435485d10ec2 0x78c1c588b28127 0x1d84212868a89bf 0x16722e8c18f0316) (w 0x1042a185450f3a 0x125c1f386308f3b 0x1d8426e84db091e 0x2f401685d50f3a))) (q (q (w 0xe9c098813300a2 0x1cdc29d87e300f6 0x15142ce85d10802 0x21323cec0410a86) (w 0x1dbc2e884010192 0x1bd429887690a5e 0x1042cc859d0f3a 0x24c3ba85430a8a)) (q (w 0x137203ec6a900fa 0x24e20583a7079a 0x1c403585d30c19 0xc4c2e040c98526) (w 0x1e6423e85c28a87 0xbc4193856b06ca 0x16242c68a410b6a 0x1cdc29d854910e6))))) (q (q (q (q (w 0x15fc52a45d18fc2 0x170c2df83270b6e 0x1e7603e86a90516 0x1f4354828b14a9) (w 0xc9c2bf85c0909b 0x13c424585b90b6a 0x1e74256884d0802 0x1b5a193c07d02fa)) (q (w 0x162c25684010b2a 0xc9c3b78563108e 0xa2c2be817d0ba2 0x172c3dd807d0dea) (w 0x1d842be83250516 0x29f2193c07d0dea 0x1f42be86a91516 0x160c29c877c8b2b))) (q (q (w 0x1aa427d857d0b7e 0x28d22e8c07d0b2a 0x1b5e39b853b11b6 0xf343a587d90d99) (w 0x11f452086d70932 0x1aa403e85490b6a 0x1e6416f85c08d9b 0x11f436683650b06)) (q (w 0x165413c82830ba2 0x290443987370a76 0x1bd403e85490b6a 0x16540fd876e8b2b) (w 0x165637a807d0a92 0x12442e8c31b0f31 0x1b362dc87370a76 0x1b5e03e85690ad6)))) (q (q (q (w 0x1e6421781670905 0x1d2c36b82df0b66 0x16342a6854b0b56 0x15ac2e187370a76) (w 0x1df603e85bf0ad2 0x12443cc82431199 0x1e761e487370a76 0x1e74426c5ab0e95)) (q (w 0x15fc2da85b705be 0x16fc2b585690efa 0x1aa437a807d0b86 0x1e023bec5950ed2) (w 0x37c4de879905e6 0x15a43a585ad0e16 0x16ac2a6854b0ad6 0x1cdc29d858d0b16))) (q (q (w 0x1702487c07d0d52 0x1f42db857f02de 0x4ac06f89f093ab 0x254c4de85ef005a) (w 0x1cdc29d87990bb2 0x1a4095862e92a7 0x254c12d820300de 0xb7c2c4854d0b66)) (q (w 0x1aa439b853b0b7a 0x1ec097462f80fa 0x69c2d4843f02da 0x11f43ce862d05c2) (w 0x17042b5857f0b6a 0x14ec1b889d50c5e 0x1da448783e30e6e 0x1df442686a900fa)))))))) (q (q (q (q (q (q (q (w 0x18be2ca87690dea 0x18bc423816f0f09 0x1264158462f80fa 0x16042da85b70922) (w 0x14ec2e185bf0ad2 0xc6c2e042b18e6e 0x16dc23e85810f32 0xac439b853b0b72)) (q (w 0x1e6417989588efb 0x17042c085b508fa 0x1cdc29d877d02de 0x9e414182b10ed2) (w 0xf9c3f1477d80fa 0x152c24c85b4921f 0xac4487877d12a7 0x1f414182790d52))) (q (q (w 0x18bc2ca8769109a 0x5bc2df45958dea 0x18bc2ca85830b82 0x1b5c2e1459580fa) (w 0x22bc302462f8b7e 0x153431782df0daf 0x15ac2e187370a76 0x18be03e86a90b7e)) (q (w 0x16dc2c682df0f39 0x1df603e86a90b6a 0x15a43be854b0c5d 0x1f42e185bf0ad6) (w 0x1df645786308c5f 0x26f430c80df05f9 0x1cdc29d87990bb2 0x14ec260877c8f3b)))) (q (q (q (w 0x213631786a90e6e 0x25661f185690b15 0x18bc4ac89531099 0x1524529462f80fa) (w 0xb1421c484d80fa 0x4cc102804f0056 0x16dc420807b0262 0x1aa437a8737109a)) (q (w 0x13043cc49bd8e96 0x165431789bc93ab 0xb7c3ce462f8dea 0x152c2e084c70d9a) (w 0xa0c13c82b10b02 0x1df2366c07d0d52 0x29042da847d0932 0x1cdc29d82b10d9a))) (q (q (w 0x1f414182790d52 0x16e423e85d08563 0xa0c13c87370a76 0x16042df85c10a96) (w 0x174603e86f50c5e 0x14ec2e882df13a9 0x152c14182790e6e 0x18bc2c085c10b7e)) (q (w 0x16fc48786f500fa 0x1aa403e85810b0a 0x147a2e8c6f50c5e 0x11bc52986730582) (w 0x11fc17e84bf0eae 0xb7c2ec86190b6a 0x1aa437a807d0b6e 0x1ec1d342fd8a76))))) (q (q (q (q (w 0xbf431683cd0a3f 0x16fc16f85830c0e 0x9e439b853b0b86 0x16dc2da8a410506) (w 0xbf635486f500fa 0x186639b853b1469 0x18641e683c90a3d 0x29042da82fd08fa)) (q (w 0x18bc158874b0ba2 0x1aa437a83270b2a 0x1f2158c76100fa 0x96c10142fd840e) (w 0x125425d82fc864f 0xbf4426874a85fb 0xd0c0cc868a85fb 0xbe4121871f0e6a))) (q (q (w 0x20e418782df0f32 0x10439b853b0b86 0x29042be84cf0b92 0x16dc1768497091e) (w 0x1f435482fd0b6a 0xac637a82b10976 0x177217ec47d0b69 0x16da2cac109021e)) (q (w 0x18be3cc85d185e6 0x1e62366c56b0c09 0x942ea46f5847e 0xcf40828a80909b) (w 0xbb418c871f05a6 0x7bc4d7876910e6 0x1042a288470ede 0xc3c03e82b10d52)))) (q (q (q (w 0x23ba487c5c30ec2 0xcb2477c4f706be 0xb7c3ed49bd850e 0x1da42a488730b6a) (w 0x1dbc2b58569135e 0x14ec2a288470b7e 0x1f448782b10e6e 0xe0c2ea47db8b86)) (q (w 0x275626287da921f 0x27c651189e10c35 0x1f6a249c49309b9 0x27543ab49f38976) (w 0x16d41e4858693ab 0x5bc3ed4a2d8a96 0xb543c28a8494a7 0x8dc11983230632))) (q (q (w 0x8ce192807d0562 0x29563c288ff0edd 0xcf430d830f023e 0x1e6c183819d0ef2) (w 0x1c7c158807d0082 0x8ce4ea87610466 0x71c3b789291365 0xb2416689af0b4a)) (q (w 0x1d2c06f82b306c2 0x1da42a584ef08de 0x21cc2db848b08fa 0xbdc3f085cb0b72) (w 0x1cdc29d8545064a 0xac40fc857d0d52 0x27543b087db095a 0x24a603e82330e16)))))) (q (q (q (q (q (w 0x21cc17d82f30f39 0x1dbc4d7876904c6 0x17043c2856b0ad2 0xac4354854514a6) (w 0x1f4119870b0fb6 0x5723cec17d1252 0x1a2c252809501fe 0x222c4f8815302fe)) (q (w 0x8dc3ce874b08de 0x1f6c25686a90782 0x54e0be89d50ec2 0xac416b830f14a9) (w 0x54c06f812d020a 0x8cc38586a900fa 0xc6c516879882a7 0x1cdc29d85bd063a))) (q (q (w 0x1f6c26084c700fa 0x283430c85b4846f 0x1dbc4d787690a92 0x131c26082370f0a) (w 0xac42a2846506f2 0x11bc03e87db095a 0x54c41b874b0ec2 0x8cc38589d500fa)) (q (w 0xc4c303407d93e6 0x1f4430d4153862e 0x8ce03e814710fa 0x113211bc0e900f9) (w 0x8dc30d42b1806e 0x1f5c5118232846f 0x1d5c239811d032e 0x1c7c3b0807d1506)))) (q (q (q (w 0x1d2c44b82d68467 0x1516450807d08ea 0x21f40a1842b046d 0x209a30cc07d05a6) (w 0x225c530874b01fe 0x122c3b485450c32 0xbb43ba85b910e6 0x2284106833d0b8e)) (q (w 0x83603e81a30082 0x21f40a189f5046d 0x1d5c239811d028e 0x8cc03e81a3041a) (w 0x77428e420d8ec2 0xf40b2423385a6 0x1516212859c846f 0x83230cc48b0415))) (q (q (w 0xf943cc461b8db6 0xbd448087830d53 0x6244d485c5117e 0x24cc18c89190f7a) (w 0x83425a87370a76 0x1e1a29dc61b0e16 0x3dc5488011012a 0x16e424a848b0e96)) (q (w 0x1a2c0cf833d05da 0x12d402083c11432 0x1f429d871f041a 0x1e62020c20d14a2) (w 0x97c28c43c1891e 0x3ec0a2451984b6 0x186e01b83728a77 0x1043ab89d700f9))))) (q (q (q (q (w 0xc3c4eb4041861e 0x10602085c280fb 0x8321f7c19507dd 0x1e42020c0410976) (w 0x3842ea420d86be 0x1a4087812e8d17 0x3f407786508db7 0x1c7e2ed81528e17)) (q (w 0x16542ee838b08b1 0xf9c1f485be8e6f 0x1d5e24885b88e97 0x79a3b0c5530b6d) (w 0x1da6100820504aa 0x1dbe24f84a711a5 0x1dca3bac0530401 0x9cc1a147918b0e))) (q (q (w 0x1f4617085a88f3b 0x1ae610086b90405 0x1c723edc5b30599 0xb32413c53d1306) (w 0x1d8244bc2f50382 0xc2c3ef492985f2 0x3d418387de8617 0x27c617885b693ab)) (q (w 0x1812463c28b118d 0x6544ea467b8cf6 0x27ce0ca833c93ab 0x8e20fac1f50a49) (w 0xb6418f83210366 0x812506c04105ae 0xe9a528c0250056 0x15042d44a538da2)))) (q (q (q (w 0x29662fc876894ab 0xb32530c53d0b69 0x812538c1b705ea 0x12442414a7b8482) (w 0x29fe16f85c294fb 0x69a540c16b0b85 0x9e43024a838c5a 0x12443184a858506)) (q (w 0xbcc4044a878932 0xc4418a86049013 0xebc2ff81e69517 0x1dd2546c37b0702) (w 0x1dd608984590096 0x8e2547c1b305a9 0x1043d742398082 0xc0e02083028f5f))) (q (q (w 0xc0217fc04105fd 0x10412643018082 0x21960208864849b 0x92244fc041113d) (w 0x10444142498082 0x5602080149107 0x6a39dc0410e75 0x10400f401b8082)) (q (w 0x25860208960803f 0x2702433c04110cd 0x1043ca49c18082 0x10602081ea8f2b) (w 0x7220f5c0090d69 0xbfc16746b5848a 0x2a4e12385569523 0x19f244fc5c7113d))))))) (q (q (q (q (q (q (w 0xa2c2c64a95802a 0x1c0c4ea8716952f 0x96c2e049d58d42 0x176447c4a9984ba) (w 0x2a5600d8a9491f3 0x7c3274a9b803e 0xc7c3ca4a9d802a 0x28223cac3470682)) (q (w 0x25402249219242 0xbbc17a8606808b 0x2a7e27b85069413 0xc2a550c5490a11) (w 0x3cc336430b8b5a 0x287c38d4aa381d2 0x3bc07e866a954b 0x2aa65438444954f))) (q (q (w 0x8e254ec01b1539 0x41416b4aab863e 0x170c409877a955b 0xc84555477b898a) (w 0x85c29881da9027 0xd8452541db8422 0x35c06e85dc9497 0x2abe2b585c09557)) (q (w 0x26ba558c3c9074d 0xb1a559ca1f10b2 0x16041964ab5848a 0x16dc41b81530b82) (w 0x291c1964ab785ee 0x171c4334a478b82 0x8ce187823290cf 0x162255cc8fd0659)))) (q (q (q (w 0x17545434abb8ad6 0x112422280d901c2 0x2afe40a85c4957b 0x1fa21e4c3c90741) (w 0xa5c1804ac18a7e 0x148a561c79510ca 0x91c47c485990b2 0xb52563c25f158b)) (q (w 0x53c11c4ac99142 0x3d418182ce9597 0x2b3e47e8aba959b 0x7a453c54b114d) (w 0x2b0a568c49f094e 0x2b4454a4ac3833a 0xc5c55c4a95893e 0x2b4613e8aba9573))) (q (q (w 0x22e2569c5610a4d 0xc3c5144ad5805e 0x2b5e180833c9453 0x2b6624c84910f31) (w 0x22f227fc4ff0891 0x274c2ab48bd85da 0x2b6e20f84f493a7 0x4b256ec4a71425)) (q (w 0xbb44394adf8302 0x6c40d9821295c3 0x2b4e1bc8ad295c7 0xb4a572c11511fd) (w 0x26bc5598ae784de 0x1e444c4ae983de 0x2276209889c95d7 0x292a400c0791001))))) (q (q (q (q (w 0x22b42e14a4b8696 0x216642c852495db 0x2b4a577c81305a9 0xc4c40a4ad383ba) (w 0x4c2578c5c30b7e 0x2c40f3406980d2 0x2bce13e8a088163 0xb1a116c5650459)) (q (w 0x3cc4064565836e 0x2bd60f08202901b 0x273a57bc06d0405 0x11c44ca49cf81ee) (w 0x1f061a787c095f3 0x219a25fc433097d 0x12ec3f24867833a 0x229e29e88a68fcb))) (q (q (w 0x2a32116c53f0459 0x24c43fc4a8d8706 0x2a361a68a8c8ff3 0x281e2068073140d) (w 0x2bee0c580770265 0x281e1d08a070745 0x50257ec1bb0595 0xf4c1b94aff810a)) (q (w 0x9be1378ab29603 0xfa581c07b0dc1 0x225e44b82cd0386 0x79a582c10f08ad) (w 0x1ec0994b078092 0xcbc57983309613 0x1da2585c15315e7 0x3fc0b24b0d8376)))) (q (q (q (w 0x7bc1fc4b0f812a 0x2c46143815287f3 0x26ba36cc3550db1 0x2c44199426f84de) (w 0xd8c3d04b11865e 0xdd23d0c1c30bd2 0x60c4cb4b1387a6 0x2c4410d8a08962b)) (q (w 0xadc1644a099616 0x116c43b85be9617 0x19f2588c4c510ef 0x8f41994b1781e2) (w 0xcba58cc2f5059a 0xd3c22a4b1b831e 0xfa44a14b1d869a 0x250e22d85bf0e22))) (q (q (w 0x4c252cc5d314b1 0x4ac1d34b1f82fa 0x2c8e30e83689643 0x1be2034c10f00d1) (w 0x97c2e14b25907a 0x250e4a18b278b7e 0x2ca594c18b13cd 0x2cae1ba803d006e)) (q (w 0x173c596c5e501c9 0x153c3664b2f8012 0x2a14206858d0b16 0x44c388454f8c62) (w 0x2bac33c41138baa 0x2a1617688288d9b 0xb32575c1bd0a09 0x2532598c6bd1076)))))) (q (q (q (q (q (w 0x204c16b494d8c12 0x2cd62d184549667 0x1f6259bc2551125 0x1e41d24b3986ae) (w 0x6fc1b185069677 0xc5c13a8330837f 0x141e209868c86c7 0x44638881110225)) (q (w 0x2072089c06f0b29 0x17fc583406f80de 0x97c2b8459583fe 0x3dc2264b3d8b7e) (w 0x2d062e7861c967f 0x845a1c2a90421 0x2d1e18e85c4968b 0x2d2622686cf0289))) (q (q (w 0x1e4629e853f0f21 0xe941d0802906d1 0x36c06a85dc8053 0x2d3628885a89697) (w 0x211a5a7c3810fe5 0x151c4344b51898a 0x2d5623a84ec96a7 0x25521fdc3fb016d)) (q (w 0xe2c22d495580e2 0x10d4356410f821e 0xe0431f81608717 0xbae18f82ea82c3) (w 0xc7e29088230a45 0x79a356c3170659 0x99c10a482384ba 0x2d5e2ec860a84cf)))) (q (q (q (w 0x121c2554b598526 0x25141af8914890f 0x25160cd84f0922b 0x1e42575caeb0ecd) (w 0x28c23c8c7730822 0x11bc2324b5b837a 0x14fc3ff89d696bb 0x2d862b9852096bf)) (q (w 0x11324efc5c713bd 0xbb407f819d046e 0x1de42d687de846f 0x34c06f819d0e12) (w 0x1c7411b8749025a 0x484326816f0632 0x11a424582ed020a 0x16dc53085bf0b82))) (q (q (w 0x8de511853f0a7a 0x37c3bcc16f127d 0x1d545af86a7127f 0x16b448a876694c3) (w 0x17042df8a610e12 0x8dc23787490a7e 0x8de3aa8b5f0d4e 0x8de11b84ad1261)) (q (w 0x145a48ac4bb1261 0x1d7a28bc5410a7e 0x260a11bc237122a 0x2a1c59749158a8e) (w 0x155a530c0090baa 0xf8c59a43cf879e 0x27841cb4b3592f2 0x4c44b383a496bf))))) (q (q (q (q (w 0x41c08585dc92cf 0x177c3824b63875e 0x5fc33c4b658fea 0x19416d4b678302) (w 0x1bfc3bd870080cb 0x208412a820496d3 0x24aa12ac1bd00f6 0x19c0974b6b86be)) (q (w 0x2db60d981b10422 0x22561bc85611129 0xce25b7c31d155d 0x1dec489407580ea) (w 0x6c1cb4913929e 0x47c1a94b7187e2 0x940964b738242 0xbc43fe4b758262))) (q (q (w 0x69405b4b7785f2 0x159617d856496f3 0x4c4024804b0a35 0x47c0684b7b926e) (w 0x2dfe1aa846496fb 0x2e0624a85af0ca5 0xb625c1c77b0e29 0xc041a04b8583e6)) (q (w 0x24542864b87833a 0x245617b82cd036a 0xf4e1d883d30af5 0x1bfc3fa851f0dc1) (w 0x2d6c2d185928af7 0x2b8e1558ae296b7 0x8d41178323151d 0xbdc2d786b29713)))) (q (q (q (w 0xf261e683c89717 0x2e362a485850051 0x11aa5c7c3d11469 0x11c408e8af91336) (w 0x25e41be83a09337 0x2e4605380b492f3 0x1a2a5c9c3e70f31 0x10c4223468b81b2)) (q (w 0x104c1d24b9581b2 0x2e661cb8b5c972f 0x1b1c450884505a5 0x211634881b310d6) (w 0x2a3a5cdc86b0d21 0x2d5c1484b9d9276 0x2d6e06f8b5a96af 0x193a5cfc54b0b69))) (q (q (w 0x123c2da4ba180f6 0x2e96252844c9747 0x2e9e264849d09dd 0x2e661dd84c91731) (w 0x4c2d688730ca1 0x148a5d4c019003a 0x2b7a5d5c1b30a72 0xb3c06987b3020a)) (q (w 0x4c17681b10caa 0x2eaa56fc019003a 0x1b4c033817f168a 0x158c097812d0ac2) (w 0x1ecc18781050b82 0x6cc0d8857d05aa 0x2d1600c801d0026 0x2d0e0d981b11685)))))))))) (w 0x6c416780d31689 0x2ea42d68adf05da 0x2e2407a893495bf 0x2b7e56f81b10d22))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(4,548888),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(20,11953940565911384195142),(25,792726454291046533),(28,990895282853200005),(31,2150098844208105591415719610859524),(32,1040433780048076967),(33,108312969494662),(34,7231862348606625349765),(38,8412530502476195242009),(47,53332018733109),(48,6510092341),(50,109414158876807),(52,391835709717291015),(55,238713322386694149),(58,22541666271249),(62,14429659199),(73,53331481591816),(78,66498963782546636447826053),(87,6510207008),(88,30830043577577798159613956),(100,18610530701354691351287750754771795977),(115,4362559520),(135,463922444504342535),(136,1787980734951604228),(137,123615875086324775648419849),(169,1819512527936544812),(172,35737685065760),(176,255045269985399623436778651652),(187,423372451980943379),(200,274853822140296724579724247084),(211,222108194734179),(212,218259904036963),(213,224307217989731),(214,213861857525859),(215,5704802357),(223,55531914207237),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608644),(234,12148121733),(236,1026915284316102793),(237,596741507091464576815783280772),(242,32038674249289998237229062),(243,1324114368627269638),(245,1918569481602930360324),(248,1044962121572753543),(250,127558852591751),(251,1035923583082487942),(253,508966138433806377),(259,62128917299292),(261,62128917282903),(262,55531042136100),(270,990898033041555609),(272,15053034108739421585474),(274,490947890089598984),(275,1769972931565568044),(278,279808000370424893023302664236),(281,675600424157888575),(283,876630),(284,102266259734690),(292,105015844151461),(294,77380144857964065150599372),(295,125355601207437),(298,454892702577008665),(305,6778691661),(307,72241877799447149084442760),(311,1080990919531421865),(317,4362461201),(320,831924723608170158329017245737),(322,292766964148019217),(327,62129789476881),(334,72845455265533976401526924),(344,8117540287059636330629),(345,382843355748802585),(349,490947890223923237),(371,864795044384964763),(373,106115490078874),(382,7248535643),(383,869298644079460514),(384,106115557081250),(385,103915996954786),(389,8117382639083788173460),(390,7382745153),(399,1071984270166900942),(403,283753167957860360),(410,3800371589043892731948),(412,13745371881480),(415,7584014415),(420,80273342496835),(425,887298196832829572),(426,896305396087570564),(433,35737282355232),(434,6778658893),(436,11953940565911115702276),(440,5704917069),(441,116561924366468),(442,125358017388676),(443,125358554259588),(453,51682885181459),(454,12027736550504854511622),(456,8191327264457945718919),(458,117661570228358),(459,126457663250566),(460,65289927246456911280939156),(471,15053020595190753755202),(473,923326993851793540),(475,6912983119),(476,932334193106534532),(478,88255311515560969450618884),(479,986377388634980484),(480,2150175606465101769137225524953132),(481,119860593524899),(484,6241755206),(487,13429734148748914237484),(489,596758434119235746451376439470),(502,4058707082415199346758),(503,972894630453649558),(508,1044962121505644678),(509,62871780468320326447669384),(519,130857454854319),(523,508966138030718993),(532,17614096554156082120614521895129235460),(533,972869339471618183),(534,62129655357488),(540,25389877416324768745963524),(560,463926291520200745),(561,14966907031),(579,1008927826794610843),(582,6913007695),(585,436895898468458528),(607,6107619353),(623,463926292795170823),(629,118761685459039),(636,83572547723273),(639,3726688205987186515988),(643,1080943082923106385),(645,1008926177124515935),(651,7181492294),(652,56631426015279),(655,43985028849689),(665,382835107062530056),(669,7969952790685863182469),(673,7382507579),(674,77380144857966263972266129),(679,980482667179540401472563265577),(683,13429734148748914294828),(686,131957302001868),(687,130307430383788),(690,29140413947945),(691,508963389520125993),(696,13503521126143398363182),(698,132506722295983),(700,131957436039342),(701,68916593948261413080694809),(713,55531042127892),(714,123616428407584943495217161),(733,50581092057133),(742,25389988159855548839403526),(743,1751936540138848260),(744,7248240693),(745,1769950938648330244),(746,1787965337157812228),(747,414377898519330836),(748,1751958533056086060),(749,1823994134176776196),(750,1842008532686258180),(751,486444290798026772),(752,454910295635566617),(753,454914694219014180),(755,3252501),(756,454892702778163205),(757,3318037),(758,3318043),(760,3219749),(761,3252517),(763,3350821),(765,3252519),(767,3350823),(768,1787960941393371154),(769,1801471740275482642),(770,1783483730447679532),(771,1819512527466643500),(772,1842030525603495980),(775,463893304023654407),(776,3350833),(777,14352044320389790793794),(778,14499618272979467206722),(779,14794766178158820032578),(780,121503618965591),(781,116561924366473),(783,3252549),(784,3318085),(787,3252551),(788,3318087),(790,14942340130748496445506),(791,2190762707686417882119095995187244),(792,14610298737421724516418),(793,14757800630218742456338),(794,53332622925904),(795,47833453633555),(798,3318097),(799,56630687506451),(800,7248158765),(801,3318109),(804,60480052543575),(806,80273342496875),(807,756685010740740136),(808,1026900988382969956),(809,954843394345042004),(810,864771401797632064),(814,1080944183911415920),(817,963850593599782998),(819,1652879341253935148),(820,1035908187637710950),(821,684627416702812184),(822,1008886589873487968),(824,60480052568151),(825,486444288650321940),(829,32040297616812779986280454),(830,810728206269186100),(837,14647097636781151133702),(839,1026940575633997924),(844,1324083581899038729),(845,864775251229179968),(852,2251609936497483573855380341899308),(854,35738154827823),(856,5704925261),(858,10773389486384832880644),(860,88255274414892394825711620),(861,454900949786730532),(862,454900949786730537),(863,6174449709),(864,7969961813278951940243),(866,8301994206003069091976),(868,54432134520854),(870,7084198304777780068393),(871,887298197302730884),(872,2271892347914856037619194541916176),(874,9445746396616225054880),(875,2150145887743171632728848044654617),(876,70126220694607953212260484),(877,391835709247488007),(878,9445818456959444689056),(883,7859069664260307075112),(890,2150158270771006118243477641109550),(894,1035926876180766772),(901,1026920230843105380),(904,14647138180723541983236),(911,262463238002884740209226858500),(914,1080990366486618164),(916,810732055700734004),(918,62129655119889),(920,130857454854313),(922,508929300297359377),(923,1012666085185398941849200246788),(924,454896551270432809),(925,9445602263832338890897),(927,508960090381361177),(933,647239),(939,6107603004),(944,6778486829),(948,10847144905045612494854),(951,1013431426019229760),(954,391858250309730311),(955,56631157776466),(956,52231030382612),(957,712789),(958,2150158272886700134584117446836249),(959,62127776063527),(960,382838957635182617),(961,53332622811168),(962,7584145470),(963,8117549265121833009292),(964,51682885394454),(965,53332152991769),(966,60480052568134),(967,13540387581146570522690),(968,16107004001),(969,99512581103701),(970,9445602263832808669344),(971,9445818439364976648352),(972,262470492037476332793191841836),(973,14429790343),(974,9445602264933595349041),(975,720660063086338184),(976,55528894136325),(977,53332153073696),(978,84122639433780),(979,62129319952446),(980,6641553030194527731764),(981,88520954478656),(982,46733808001044),(983,77379554463061318557016224),(984,972883634532065416),(985,1335446),(986,972865490711019653),(987,53332153090118),(988,2271904730338006202848682145497134),(989,4362469408),(990,6510092336),(991,14429765785),(992,32039670540121858879045636),(993,2150190453584585897409895756611588),(994,770113),(995,53332622835789),(996,1548396),(997,7674768860557446594696),(998,14757823148216879308818),(999,13825794191),(1000,53881573187643),(1001,486444291267928132),(1002,454892702644117542),(1003,1826881),(1004,486444289657053225),(1005,490943490231140372),(1006,1026926273861558336),(1007,68916889132202542184530068),(1008,7583834157),(1009,43985163067417),(1010,7584096273),(1011,7382720599),(1012,901207),(1013,91811972677640),(1014,55531042029576),(1015,6510313504),(1016,118761685434463),(1017,38487470710809),(1018,1026919676791791668),(1019,6174548021),(1020,4132530091355212881964),(1021,6174646341),(1022,262472003526792244406432153644),(1023,1564782),(1024,508960088904769553),(1025,62871263824369476659413128),(1026,864790095776677928),(1027,7584096323),(1028,3959857188),(1029,382835108740366361),(1030,8117414157133347430533),(1031,6510215193),(1032,92368640614409),(1033,106115691282594),(1034,33551491928950896100589612),(1035,238713322789208069),(1036,22542136057878),(1037,7584129116),(1038,238708374114467845),(1039,1228894),(1040,454892702174330888),(1041,1324119320187691014),(1042,7674638263316085088398),(1043,12885778485),(1044,4362567712),(1045,794686),(1046,454892702174330905),(1047,1040437078246555688),(1048,4021845116713506611219),(1049,7084410007500874743955),(1050,1810540),(1051,7583735853),(1052,7584071727),(1053,990910679572062229),(1054,712769),(1055,14647174208971610841094),(1056,26391030841369),(1057,4362510361),(1058,10939588632),(1059,7584145502),(1060,12886466733),(1061,1013428677844263110),(1062,14647012043646870560774),(1063,1013430327178879174),(1064,118761685827731),(1065,8302025731202809495692),(1066,55531914371117),(1067,103366240018453),(1068,1080991469421314214),(1069,2150168177918171692144604718940204),(1070,56631157776454),(1071,1035946675980796057),(1072,2150190453584401461496005454520324),(1073,16106971203),(1074,1153027619291414688),(1075,132506252222626),(1076,62129655570480),(1077,14429741209),(1078,77380144799408473029337248),(1079,9445818456959042035872),(1080,9445746396066469306528),(1081,7584129084),(1082,130857386434599),(1083,1040422779696635926),(1084,1564766),(1085,1359895),(1086,972865490711134341),(1087,2150185501824428778409541666652164),(1088,2150170652891555898194179481714692),(1089,9445818439364976591008),(1090,15503704239),(1091,680090276534099976),(1092,118210788769887),(1093,1013431976379195542),(1094,103366240837765),(1095,1080990368634101844),(1096,712766),(1097,277330607695589446404865884176),(1098,8855486586463879815239),(1099,2150185501824687082370019671310342),(1100,62126970511368),(1101,1085494519158849702),(1102,53330877685777),(1103,8892344059559182352544),(1104,1564759),(1105,15503376519),(1106,6912925721),(1107,34156176199688194714189870),(1108,1433750),(1109,14905203422929881440260),(1110,1359935),(1111,14647097636780345917465),(1112,72846082459336082153635976),(1113,56631627399206),(1114,56631627538470),(1115,8855464055267173736489),(1116,382843355748802580),(1117,10805321820),(1118,869291495843684413),(1119,6510305342),(1120,25389877416323669033009156),(1121,7822234720708013883476),(1122,53332421550112),(1123,62129588150313),(1124,53332488675408),(1125,50583642480660),(1126,26391030824985),(1127,46731391868947),(1128,548905),(1129,981897982156210240),(1130,15302434957),(1131,7674638256168252801157),(1132,4362469401),(1133,454910296977645593),(1134,770107),(1135,794683),(1136,17593863831559),(1137,2150168177918503742550628370685956),(1138,441403896477818930),(1139,7584178256),(1140,2150170650171030010138756093460486),(1141,3800484178484821090336),(1142,7248552021),(1143,62129320009813),(1144,876604),(1145,15301746755),(1146,1026937270857007164),(1147,62129185759317),(1148,32038895677780574549164076),(1149,8855446067812605755552),(1150,401455),(1151,15503532182),(1152,6308634671),(1153,6778396717),(1154,6510313497),(1155,13355319304),(1156,53330877554705),(1157,2150175605558518084890695901233196),(1158,486444287844851717),(1159,14647106646730057334788),(1160,7859069662060277170216),(1161,981902380739707084),(1162,8560320682272401825812),(1163,454889953395154949),(1164,6510092348),(1165,6174548027),(1166,262463237744553761983627837444),(1167,53332622934041),(1168,10847149439983603220503),(1169,56631627227183),(1170,14942340134597927993410),(1171,59380540940324),(1172,6778527789),(1173,59380540940356),(1174,55531578957860),(1175,1751951388109856789),(1176,876638),(1177,6308765755),(1178,106115020128404),(1179,56631627014151),(1180,1826878),(1181,1564769),(1182,83015275585544),(1183,427888698072670233),(1184,1548380),(1185,33853686508386851798302724),(1186,9445746397716005126289),(1187,6174679117),(1188,2271899778577775274351287710793772),(1189,2271899778577775274351287710793789),(1190,277332120402588641210264829996),(1191,981902380337037398),(1192,127008022798489),(1193,7583998029),(1194,55530035027973),(1195,15034212557),(1196,62128782958640),(1197,14610298741271156064322),(1198,62129185620016),(1199,1080987069898653895),(1200,1085473625552068770),(1201,1153027620096835729),(1202,122060220317767),(1203,8191322686629538373640),(1204,1040450275608019079),(1205,6107603012),(1206,9445818439364976574609),(1207,8117490733720645304465),(1208,15053002578593220976646),(1209,436893149622231072),(1210,6778798157),(1211,14646949005897947717636),(1212,56631426146372),(1213,655427),(1214,6778740821),(1215,6107619398),(1216,454914145603756037),(1217,7248289845),(1218,53332622385169),(1219,62129789771824),(1220,99512581062741),(1221,972895727750684820),(1222,126457663250569),(1223,8486515702584237539465),(1224,1044961020786016365),(1225,62129185497141),(1226,122060287959193),(1227,62128917299232),(1228,118761685827737),(1229,1035946126090641542),(1230,1035946675980648582),(1231,62129319985231),(1232,972865490711117959),(1233,7674638263316085088392),(1234,6913007703),(1235,756688860038086696),(1236,53332153073729),(1237,720660063086321797),(1238,126456589303976),(1239,130857387729065),(1240,62129320009796),(1241,10810269458237556883522),(1242,6912958551),(1243,62126970576913),(1244,118761685827719),(1245,55531511914516),(1246,508942496182009901),(1247,1319590975911280644),(1248,77378373745324965554774164),(1249,2028404386586195586886435954900998),(1250,9445746397716005191833),(1251,548914),(1252,7248584771),(1253,8302034753247350751377),(1254,126457663250599),(1255,84122639843412),(1256,5839020054),(1257,277331515939669825596911108140),(1258,564568365877355874538238672920),(1259,14429962393),(1260,66498889919009148279898245),(1261,118761685901462),(1262,292768063391268881),(1263,8892344075504718577857),(1264,122060287959175),(1265,72846340682231216505757705),(1266,1013428673683030152),(1267,17593863946257),(1268,901185),(1269,131957436039345),(1270,72846082666534655126773920),(1271,968373436022988947),(1272,7248289851),(1273,869299194305052825),(1274,972895727280791687),(1275,62129789739056),(1276,7674768869354546274440),(1277,8892253978219376681096),(1278,1062977070777794597),(1279,1008926177124515936),(1280,463926292661051433),(1281,1008925078216876182),(1282,91812442480648),(1283,18777495598732707489532599266479063046),(1284,14905478176593689354272),(1285,123160269398222),(1286,12953419926),(1287,53332153065540),(1288,6510256188),(1289,981897982155882520),(1290,9445602264933595480209),(1291,792726454290980997),(1292,6510329873),(1293,5839142937),(1294,1013431976379072665),(1295,127008962560169),(1296,105565801316527),(1297,122060287959187),(1298,454892702778335252),(1299,77380144799411771630887057),(1300,15503532095),(1301,8117540287062320873620),(1302,7584202829),(1303,1044931881915957381),(1304,55531914567716),(1305,77379554481079565961142425),(1306,262472305979671137239970709570),(1307,4362567705),(1308,869299194305052817),(1309,7969961801733610061959),(1310,59928753053766),(1311,2150158273189152981948456065581074),(1312,7584186447),(1313,7382769751),(1314,5839142991),(1315,110620845024821127733035068),(1316,761196308224704647),(1317,32039855016569794759639046),(1318,130857387475113),(1319,6510272574),(1320,26391030702085),(1321,18611342114118500549486965647818752008),(1322,7181320242),(1323,963883583310864535),(1324,252559716803036370987714134020),(1325,9445746397715736731808),(1326,454892702644117512),(1327,972865490711134355),(1328,262471398731606831842753298436),(1329,972865490711109768),(1330,1677885457),(1331,6510313552),(1332,104456826200072),(1333,7584145505),(1334,7248502869),(1335,14905446626656480772140),(1336,292763115857453076),(1337,427876600894357521),(1338,8301994206003068993669),(1339,77379554481080115716956305),(1340,7674566190327676338309),(1341,490917101146767368),(1342,423388398456815642),(1343,6308732987),(1344,6308503575),(1345,262474119626695511910847709250),(1346,12684107808),(1347,14610298739071461736514),(1348,53881908641811),(1349,1783483730917580844),(1350,32039855025575894637199399),(1351,1556643),(1352,7121258459652959781012),(1353,13429734148748914294845),(1354,8302030241950336450612),(1355,508966136890007593),(1356,385063),(1357,981897982156111924),(1358,981897982156013608),(1359,56631627382820),(1360,62129185521700),(1361,1008890439170834528),(1362,8449500604049652498496),(1363,815235105438089240),(1364,119687567234442968259133506),(1365,15089819494548301324294),(1366,1556503),(1367,7583809583),(1368,51132458631176),(1369,1080990919531282601),(1370,490925348289396781),(1371,1819516378978721845),(1372,4362567727),(1373,62129655119919),(1374,262468981027784775395703169030),(1375,255044061170305523542269575212),(1376,876631),(1377,1153045212618367138),(1378,32947139582506186584784942),(1379,274855635860936928313903366196),(1380,1359959),(1381,783720904035360915),(1382,815247201072857241),(1383,7584186415),(1384,62129655259183),(1385,1044962114592628775),(1386,3136216737647807332357),(1387,7121298993149788831904),(1388,262471398990104467996261335084),(1389,77380144799410672119685280),(1390,8302030248547540205592),(1391,12148039793),(1392,12684501093),(1393,1085495066498506915),(1394,127004935659667),(1395,131403384930454),(1396,1080990919531241622),(1397,8412201745201760739369),(1398,1359966),(1399,106114416165026),(1400,31133308248328310979305516),(1401,122105677222655503794348064),(1402,463897153052680200),(1403,26391030841351),(1404,122060220833945),(1405,35735805788177),(1406,238718270792957957),(1407,65287897906426778783719557),(1408,116562259910788),(1409,810740295393288201),(1410,423386199231766535),(1411,1324114368627269641),(1412,22542136057876),(1413,32989308690452),(1414,88859811116179601865359365),(1415,8117526762517664243845),(1416,127004733792278),(1417,125358352932996),(1418,62128917299225),(1419,7859123705255805616180),(1420,292763115857379348),(1421,436884902144081945),(1422,6308945987),(1423,88512363937800),(1424,360325355799781397),(1425,14315123807345938309124),(1426,105565196574772),(1427,770095),(1428,35735805804561),(1429,68916446482411162749247630),(1430,14315051716762860142596),(1431,3099161102320341663748),(1432,544758907138594382882588139556),(1433,106114416132246),(1434,463918595811434566),(1435,277330607695589446404731625488),(1436,887268506998317097),(1437,43985163067409),(1438,13503521121195059167295),(1439,990910679573102745),(1440,1463706163987136516),(1441,869287647754985608),(1443,7382745135),(1444,544758907138869153593524551812),(1445,15089733919008555704326),(1446,499956188990464050),(1447,463918594938707993),(1448,7584145495),(1449,130299712036912),(1450,68010268698600648087961753),(1451,262462633281657466569179332624),(1452,277330607474187983474303238160),(1453,454910295165706265),(1454,1013431976379195590),(1455,8486502191785355886791),(1456,1085495069048955078),(1457,262470492037476332790977060868),(1458,8412526004923814805524),(1459,105562780213273),(1460,117661972725812),(1461,59380540940373),(1462,6494015111894663348244),(1463,925743),(1464,1035947775090065607),(1465,968382232652865668),(1466,17593863946245),(1467,262472003526792244406902038574),(1468,68009752068149049088393352),(1469,3800484196624749502471),(1470,118207835963539),(1471,67103352950414751847989380),(1472,6678378953904592003165),(1473,117660629770304),(1474,15503581334),(1475,9445746381771072979106),(1476,1573027),(1477,117108927635517),(1478,97927160843884165482463281),(1479,269902968640626434002379194434),(1480,515045322516465976012119834758),(1481,2150170653798176453410861072367660),(1482,50583239565331),(1483,53331011706888),(1484,8486515704233505497222),(1485,14429741080),(1486,1335393),(1487,7584055373),(1488,6198763607988143071241),(1489,7248552027),(1490,1013428677709955220),(1491,77379554476576516559511712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690536,get4 s2690536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c21984bd1609 0x36c06f80d50936 0x22845474b058c86 0x2a3c5cd8662951f) (w 0x2d1600c801d0026 0x2b7c33e80df14c9 0x6400e8013168a 0x2e6e08287b294cb)) (q (w 0x2d0c3574ba9825a 0x414097806700f6 0x37c53280210f66 0x4c5a28adf0cfa) (w 0x211a532c019003a 0x1b0a3bcc7850ef2 0x2db2361c5ab14ca 0x1ecc01081050552))) (q (q (w 0x19cc5d486af02fe 0x194c2378a2b01a6 0xbb4245819d14ca 0x19442a488731036) (w 0x2e743658b450d86 0x2a3c3318adf0cfa 0x2e2400c801d0026 0x284c23989988d87)) (q (w 0xee41aa83bf0302 0x19aa365c6c30766 0x6244ff4a658302 0xecc1dc83bf0d96) (w 0x158452646cb8d86 0xd543d385c50cd2 0xcc4145864f0d86 0x17744a983ae8b8b)))) (q (q (q (w 0x4c406b80dd00d6 0x27fc2378653025a 0x41425d84c1098e 0x1934256846d16fe) (w 0xee41aa83bf0692 0x1e9e36586c30766 0x1b2c3d383190b89 0x11cc4cb89fe8b8b)) (q (w 0xecc2e28a130d96 0x1b2e36183bf0772 0x284c3d3c3551331 0xefc1dc83b30b8a) (w 0x12b4365c6cb0d86 0x2dfc239850a9333 0x29361d983b9077e 0x171450989990d96))) (q (q (w 0x1b0c1df83b90766 0xee423984cc8b8b 0x266636186cb877e 0x474361835508d5) (w 0xd5408e846d1332 0x3742ed49998d86 0x16b433e4a1381ae 0x2b7e2d5865301be)) (q (w 0x2d0e097816b1611 0x14b4327807b15be 0x15e256fc9990cd6 0x2d16292852104da) (w 0xee45a28adf0a71 0x7bc2be86c306aa 0x23bc32848ad915a 0x19a42d785ad0ca6))))) (q (q (q (q (w 0x29ac33448ef915a 0x24fc3294a6b915a 0x27fc2df84ad16ba 0xefc1dc835514d6) (w 0x266433586c30766 0x19f445686690ac6 0x1ec29948ad91de 0xd04124834691df)) (q (w 0x171418388d28493 0x1b0c1d983bf0772 0xecc28585c29333 0x1b0c45683bf0772) (w 0x193c13988408a17 0x67416881ef067a 0x11b40ee866b0a16 0x15843348529149a))) (q (q (w 0x170c25685c10f0a 0xee42e288d306aa 0x22b436183b3077e 0x2e8409742d19332) (w 0x19ac08281ef01be 0x19a4526846d0a52 0x17043c284ad0ac2 0x22b436183550b86)) (q (w 0x2dfa168c2d10cfa 0x24e2285c4711272 0x12ec58a45c5915a 0x17145ae89ff1333) (w 0xb44329850b0cd6 0xecc1dc8355077e 0x16da168c8ad0d86 0xd7c2c98509058a)))) (q (q (q (w 0x8b417e810e8a17 0x13dc4aa835b02c2 0xe042b3892b0ce2 0x14e20b0c5490ba2) (w 0x1716294852103de 0x7740f7882d0c9d 0x10cc17e8454915b 0x15f4129857892ab)) (q (w 0x18344c1829084a7 0x14e40fc8253044e 0x162420a88ad0a4a 0x19a42e285610b0e) (w 0x152441b85d102c2 0x16bc2d5867d0ca2 0xd24326857d0cd6 0x253c3bd865306aa))) (q (q (w 0xefc1d983b905a2 0x273c22641618d86 0x122c24789ff08ea 0x206c2d5868e84a7) (w 0x1dec329835304a6 0xecc1dc82d1129e 0x94e0b086c3077e 0xee4168820b129d)) (q (w 0x82e36183bf0766 0x158411685c50cd1 0x19442a485870ba2 0x16bc33e88370b56) (w 0x15f4208820b092e 0x1dec32983550692 0xecc1dc82d1129e 0x82e12986c3077e)))))) (q (q (q (q (q (w 0x82c4ff8475167d 0x253c3bd865302c2 0xefc1d983b905a2 0x27fc25286c306a6) (w 0x253c3bd86530416 0xefc1d983b905a2 0x11d45d241618d86 0x8b626489e08417)) (q (w 0x94e09885cd0265 0xb464ac85690b7d 0x15e62e3842514ed 0x171608a81190cc5) (w 0x173604180890cc5 0x23aa2e9c0d50ba5 0x1112347c4f70a32 0x125c26e420d841a))) (q (q (w 0xe3c5b048ad8816 0xa6614c830091d7 0x253e2ea806b11c1 0x27fe035804f0261) (w 0x128625484a10029 0x2b6a425c38f1095 0x9041994a6b8946 0x33c0ad4a77848e)) (q (w 0x43403a40cd819a 0x5741738164819f 0xb9e0398b2e82bb 0x11a256dc3c706d1) (w 0x3dc1054adf8992 0x27760c289dc8417 0x2c561b189250c0d 0x12141f983d51535)))) (q (q (q (w 0x107c20d8a9487e7 0x108420e8a9a967f 0xed4253809c96c3 0x2db641e8700813b) (w 0x2a6a138c271014d 0x15a456c4b7f894e 0x46c08b867c973b 0x25b60cc896c9743)) (q (w 0x2e9620d841f1535 0x13ba5d4c17f0ced 0x2eae43686dd152a 0x13bc27a84c91749) (w 0x2e942648b7e974b 0x2dfe0ce886d1756 0x1c1438386fd1165 0x109459d8676974b))) (q (q (w 0x158428a824d0802 0x1bfc5358ba50c92 0x1c1427b86e10ef6 0x151c4aa424d8e0e) (w 0x10042ea85970c62 0x1f8c0df85610ada 0x1bf431f89750ce2 0x1c2437d84750d2a)) (q (w 0x19da324c70709ee 0x68c0d28695019e 0x1bfc324824c819f 0x1b8438284df0ef6) (w 0x15240fd424d8e0e 0x1c14126870d09bf 0x1bfa126c7070dc2 0x934324c77b0b56))))) (q (q (q (q (w 0xd0a067c6e1019e 0x15842e0830f0f92 0xaac2d0859f0a8e 0x10ac33e424d819e) (w 0x11d4531821701f6 0x1dc37f86950d8a 0x19dc1d2877b00ce 0x93420084250dfa)) (q (w 0x1fa2067c0cf0556 0x33e067824d8e4a 0x33c0d188a50d29 0x171c12640cf8e0e) (w 0x126c2da40cf819e 0xc7418d824d914e 0x1304215c6170c8e 0x19044344647898e))) (q (q (w 0x130426388a70f32 0x28b4423831d0636 0x1c1c38486fb0b82 0x2dfa320c70d0e4a) (w 0x2bd2338c5c708de 0x91c1a188f904e6 0x16e42da82ed05be 0x29ca3e4c30f064a)) (q (w 0x109428f86770886 0x1f2424584f10802 0x1c242e085bf095a 0x1f26370807b0b8e) (w 0x21a6370807b1685 0x2aac57ac3850745 0x5b42e14b3b8886 0x2c2409788691687)))) (q (q (q (w 0x124424c83af1676 0x1b8403d87090df6 0x23e416e896090d3 0x16d42a382470b32) (w 0x15bc2b688690b72 0x1a540ce87c90ac2 0x171c19287090d66 0x1f242398b7e8f93)) (q (w 0x190433886ff0b8e 0x33e38380cf0e02 0xe9a338c31b15b1 0xe4c4dc47c980e2) (w 0x2cee180834290d3 0x2dfe1bc87f50fe5 0x16fa5d2c2830b19 0xa6439d4bad8ac2))) (q (q (w 0x5cc2df429990ca 0x12ec4cb41738b82 0x2ec64808798975f 0x9c23d2c7a50289) (w 0x1ac2ea427187fe 0x259e4b383ff80e2 0x2ece239847516d1 0x11925dac5ab06e9)) (q (w 0x10045334bb788e2 0x2ee63818a678916 0x1004381818309b9 0x119a5ddc6950916) (w 0x4c2233c695127a 0x5fc2338701021a 0xfc420e867700ee 0x2eec270869507e6))))))) (q (q (q (q (q (q (w 0x119e1ea8bbb152a 0x14a249ec3d51529 0x1e454ac20303ba 0x2eee38686e1051a) (w 0xfd440d89af0e09 0xfc420e86771776 0x1c34245893d07ea 0xfc430c870287e3)) (q (w 0x2edc38043f58e1a 0x257c1dd84ab07ea 0xf541f983f1084e 0xfc65dc8b3f08ce) (w 0x2eaa1fac18709b9 0x139427383f309c2 0x1be2233ca670e06 0xa3c2c5830f0f3a))) (q (q (w 0x16e4392878505da 0x139c24f8b610cee 0x1c34245840109ca 0xa3e1f8870708ce) (w 0xfcc147895f08c9 0x1a52147c46707aa 0x12ac23883f18306 0x1c0c21384dd0776)) (q (w 0x1004233828f09c2 0x1c0a147c3d50916 0x1dec37f88c9094a 0x122c200828f0e02) (w 0xa630f8028851f 0xc321eacbb50899 0xabc50a430d8976 0x109e4998abe87e7)))) (q (q (q (w 0x170a233c52b11d5 0xfa41d044ab967a 0x138625c84030b7e 0xe841d3804b0719) (w 0x15c42df84d109cb 0x18c430a86270cbe 0x100c26b44d189c2 0x2b1c2df44e78972)) (q (w 0x170c2dc82df0b6a 0x1e7604388d68c33 0x11120f8c52d03e1 0x1862464c0dd0f82) (w 0x22fc5d848d7831e 0xcc458d823f11ba 0x23ae25d81830632 0xe8c2df8b4d0719))) (q (q (w 0x18cc30185dd005a 0x4cc0988aab017a 0x18c43138617075e 0x1b840f681da817b) (w 0x8ec05e806700f6 0x1bec2e1831d0f32 0x11c007870d0e12 0x12ec0c1848f11ba)) (q (w 0x100c47586f9055e 0x104438686fb0e12 0x19dc0c1878309b2 0x113c40784bb1432) (w 0x180e08f82d883b7 0x21c50b81990171 0x151230bc6030cfa 0x11a22a2c2af0b8e))))) (q (q (q (q (w 0xdc105463388e2 0x18ce3198ba11267 0x11c45d081350561 0xac607d82b0826b) (w 0x23fc1cc87c50df1 0x19f4076844d131e 0x2a6c25181350562 0x18cc25684cb0992)) (q (w 0x16c4dc439988e2 0xe6623883990c67 0x122c33b841307e9 0x4d65d08135010a) (w 0x2be4428838f1415 0xfd626784711336 0xd5c23583790745 0x3b41fa893d889a))) (q (q (w 0xfd603384710cfa 0x136a319c4710c65 0x104c0c38469095a 0x18cc1fa80850cee) (w 0xe6438143f588e2 0xe621fac3f50733 0x1e6209ac3f5026a 0x10ec3d243998966)) (q (w 0x4d608e8471026a 0x1a521fac0ff162d 0x122c2568135123e 0x132c2518a9a8967) (w 0x12ce24284b30e06 0x24f44e681ef1605 0xc3c5b9846b05b6 0x132c54d836d0b86)))) (q (q (q (w 0x4d434a86b30992 0x18ce259844d095a 0x16dc3d2c2430a11 0x2bc24787990aa6) (w 0x60c18d84d90f06 0x1c0c2e185bf04be 0x16ac1ab87050c66 0x1bec25684b3089a)) (q (w 0x12ce09a86950e12 0x265c2a9892b09a1 0x2bc26c848f0f32 0x170c3c1831d0636) (w 0x11342d583570e0a 0x12ec22787090df6 0x134609a86950306 0xb740c78b1509b1))) (q (q (w 0xab411c86f90dc2 0x2e413282a7055e 0xdc01e88bb1656 0x1bec48483750cee) (w 0x15441ab86b30e12 0x206c2da870d048e 0xa3c2d587050b72 0x4d434a87030916)) (q (w 0x2412147c70309a2 0x1c0c147844d0916 0x1702147c1350d2a 0x129414742a78a32) (w 0x10044e5867685bb 0xde41d183a100ee 0xb74226846506ae 0x12cc09a8695051e)))))) (q (q (q (q (q (w 0x11341b68b72851f 0xa3c25984690d66 0x1362147c28f0952 0x69440142dd91ae) (w 0x66c3eb84ec8967 0x34c57d867716c2 0xa3c1da8a030952 0x1c92268c1350d2a)) (q (w 0x170c2e084ad13da 0x200e2e38a6a8c67 0x206c4cf847d0855 0x18cc401870d108e) (w 0x1bec26886f9033a 0x12a41e2843b0e12 0x25a438384f7099e 0xfd450185ab0e0a))) (q (q (w 0x2d843e5442b851e 0x4b40be817f0cee 0x1a541fa805700ba 0x4141da80d3026a) (w 0xfc202ec28f0856 0x174381812d026a 0x4d434a842b020a 0xfd202ec28f01a6)) (q (w 0x4d434a828f03b6 0x13242658a9a876b 0xfc44f083f487e3 0xa3c02e83b50e06) (w 0x4d4407869480bb 0xa3e02e846f0e06 0x7bc4e6819907f5 0x19c154846d0c2e)))) (q (q (q (w 0x4cc37c86e1020a 0x76c4758b09025a 0x104c20186770306 0x1bec14784010816) (w 0x1c0c09a86950e12 0x1e72147c05d08de 0xab408f867d0332 0x23ac33b86e10df2)) (q (w 0x206420084030e1a 0x203c4cb8783130a 0x1bec25d818303b6 0x256a1dac1050e12) (w 0x6344f343f592ce 0x4d41da869487f7 0xed602e846f0e06 0x19f420080a114f1))) (q (q (w 0x12ec0ed880f02ea 0x230405f80bb00ce 0x4c4035843b0df6 0xfec33b818316ea) (w 0x1a5402e846f0e06 0x5da050c28f026a 0x66437c84bb0632 0x10ec37d88c10142)) (q (w 0x60c098806b16ea 0x1c0c14783fb0cee 0x4d434a805d08de 0x94c4b283a28143) (w 0x28409381250216 0x10ec37d828f076a 0x2f2050c1350d2a 0x19f205ec1310216))))) (q (q (q (q (w 0xffc05c80bb012a 0x18c405e819900ce 0x100448288dd091e 0x100c47586f9055e) (w 0x1bec3848783101e 0x265c38689850cee 0x1a5422781db0306 0x11bc38180a1095a)) (q (w 0x18c202ec13500ba 0x3cc04e40a187fe 0x247204ec1970022 0x2f627b892316f6) (w 0x2fe01e83db06e5 0x49e382854916c9 0x5d61af85490bbd 0x2cd20bbc0db0ba5))) (q (q (w 0x45432941db87c2 0x263423542538232 0x10d4503428f93b6 0x118c16d43b58866) (w 0xfee29781ef0a4e 0xe8c2c183791529 0x4ba215c07b0a3e 0x255451a44639022)) (q (w 0x97c33344d18b6a 0x1f9c2e184ab14fe 0x168c49045d3897a 0x1c7a2efc45b08aa) (w 0x9fc30bc1070216 0x60419783330262 0x41c08585d48c67 0xc5418885d88ccf)))) (q (q (q (w 0x7cc573840e8e3f 0x1f2e3bd8742881f 0x7d232ec1610cb9 0x1b0c36f41f58726) (w 0x1ec0c081328d87 0x401787688dbf 0x184c2fc861d06d2 0x46445147698c2a)) (q (w 0x230607e865c9177 0x2302451c1211145 0x1dec37548c181de 0xd7c3e948d78dd2) (w 0x23ae2178a7c8fa7 0x16041f5847d0f71 0xcb42e185c104b2 0x16e44c183d111e2))) (q (q (w 0x128c54e425985ee 0xb7c562449d893a 0x291c1e8878e91e3 0x16e423e85b90b6e) (w 0x1e3e2e085c307d6 0x242a48fc4251289 0x1e0c26c84db091e 0x284c21885929217)) (q (w 0x1c42f785f50b9e 0x2b8419e492180d6 0x26bc15481a50e0a 0x1ec03b86e10cee) (w 0xe8c41f8a869247 0x23ac4538a4b0b6a 0x4c4083810b02e2 0xc3c18c86f91246)))))))) (q (q (q (q (q (q (q (w 0x15842b4856b0e4a 0x1c242df85c3108e 0x23743bd857d0df6 0x2a1c5cf41718b7a) (w 0xe3431286270c2a 0x1bec38484c111c2 0x170c2b185690ef6 0x1b842218b088b7b)) (q (w 0x1c142bf89af0b6a 0x16f43f683a3074a 0x5c42be87250ac2 0x10ac28a870682e3) (w 0x2a2c19845bd8ac2 0x1bec3848181115e 0x18140ef8a12907f 0x10bc248891b088e))) (q (q (w 0x17bc2fa85f30c26 0x1bec38482450d6a 0xc4c3e8832c8d6b 0x6b430985d9085e) (w 0x1bec38481c90bde 0x6b41218632835b 0x1c2435a858904ba 0xa2c46688410df6)) (q (w 0xe8c1b083590fda 0x6b603d83a5080a 0x143c29b8b530a19 0xe8c3828357035a) (w 0x1ec0fc857d0fda 0x6b614588cd036a 0x16242c6839b0b79 0xe6c122883e8737)))) (q (q (q (w 0xa2c42088cd035a 0x232422541ad8d2a 0x14de12085b68737 0x28f22dec2f9065a) (w 0xf261e485b50796 0x1b0a2f7c25f0b7d 0x4742e246b595c6 0x1f460c9880c8b8b)) (q (w 0x23c2406c1191475 0x14fc4a6483f8a7a 0xf4e1ec83d29193 0x1c42106c35f0419) (w 0x2c7408843d9963a 0x1c462568a4c8223 0x29a319c07b0c65 0x2ce05c80b304ca))) (q (q (w 0x546180815105d5 0xa12132c49f13bd 0x5432e428585f2 0x295454185a885d7) (w 0x184c322824c91c3 0x191623e85b8849b 0x242249c40b0925 0x1c4a00bc011002e)) (q (w 0xf9446440919706 0x135c40a825f0afe 0x19b2478c5c30b7e 0xa7248dc1170236) (w 0x132c276429d884a 0xf345cf4923883a 0x10cc1ae862c927b 0x12ac22b89430cca))))) (q (q (q (q (w 0xf8c2df434b8696 0x48416d435d87ca 0x96c12f851c929b 0xe9456d83a284b7) (w 0x1f041ff8af492bf 0x10bc21889790c62 0x11965af846492cf 0x292a4c2cb4112bd)) (q (w 0x112c223842f0862 0x164c1e887c0931b 0x1b424cfc35f0896 0x25c24d7c4910932) (w 0x44c09949719556 0x1743804113825a 0x27b607b814893cf 0x21562a988550b6d))) (q (q (w 0x1c32501c4b5164d 0x281e386858d0822 0xe5e54d8397109d 0xde41ce8a050a4d) (w 0x1e6417e87c4940b 0x290454b8abb06ca 0x1bec38487e113e2 0x2b2a50ac28b0a92)) (q (w 0x25404b867d04da 0x57c02385210a4a 0x122c33b897102ca 0x1fcc20280d305da) (w 0x49c43987d3136e 0x5f429c87f50af6 0x15f40fc86fb0d66 0x13ec5bf877b0a92)))) (q (q (q (w 0x18c2093c7070876 0x1bec38488af1482 0x1524131812714da 0x1bec0348438824f) (w 0x4c42a4890d024e 0x1bfc4f38b0900f6 0x10e60c1826d824e 0x176c10185fd1045)) (q (w 0x255422b80510252 0xf9440d8a3508fe 0x245c4c3858d06ca 0x10e42a486fb0e12) (w 0x9b402e87010716 0x23e2136c1270dfe 0xa0c1f2c87314fe 0x2854384826d04f2))) (q (q (w 0x7f41d3426d8d2a 0x28d44968365127a 0x1bec38485b50986 0x1c040fec54905fa) (w 0x10e409386ff00ba 0x13422bdc26d0d2a 0x7e427d8539140a 0xd944c385610afa)) (q (w 0x15ec4ac85490b1a 0x174380843904da 0x1c2434a81270dfe 0x13b2093c7070df6) (w 0x1c0c3d48475106a 0x49c2a484ad0822 0x2a82136ca150802 0x23e410581b906ae)))))) (q (q (q (q (q (w 0x1c0c4398abb14fe 0x2da42c6826d140e 0x15242be8709089e 0x812136c127142a) (w 0x29040dc83af0b2a 0x170c41c82df11f2 0x1bec384849910e6 0x1bfc50a854914da)) (q (w 0x49c1368701026a 0x23dc37f44399036 0x122c40d44d1826a 0x1c0c3d48bb309da) (w 0x100421c84ad09a2 0x152413687010b1a 0x1fc2136c127142a 0xbb43e88a7f1742))) (q (q (w 0x16d4439848b15b2 0x1bec3848bb31482 0x19dc14182790a92 0x2da4093826d051a) (w 0x23b438144398876 0x29fa21cc5490872 0x1c2443988f9096a 0x1c04136828304f2)) (q (w 0x49c21c86ff026a 0x7f41f244d1942a 0x1bfc09a870109a2 0x9b413c82830872) (w 0x137c3848a15024e 0x9b60bf88ae83fb 0xd961ad8365074d 0x16d21b6c36d0899)))) (q (q (q (w 0x6243f743e595b2 0x13461b186d68873 0x29b221cc4950871 0x137e32d83af0aae) (w 0x15ee2da883f0b71 0x1d2c2c6c10d08b5 0x7bc56445958986 0x15ec55887b88daf)) (q (w 0x22443f48b270696 0x1c2408684c5097e 0x143c192807b0df6 0x165436b8b250dc2) (w 0xb8c06086008697 0x114c31888e1025e 0x1f9c2e08a2d08a2 0xde429485610b7e))) (q (q (w 0xb8e28786fb0e12 0x1fcc1e4897f0ed1 0x26fc35c445180f6 0x16fc2b0842b005e) (w 0x143c09386fb0716 0x1314091807b0402 0x11441c182e303ba 0x1b5c370807b024e)) (q (w 0x143c37d8709067e 0x49e1a5877b0246 0xb8e08684c50d91 0x2904543824312ed) (w 0x206c4398aa101ba 0x1bec38481750a92 0x9bc16a424386be 0x7bc0fc82430e0a))))) (q (q (q (q (w 0x1c0402e86ff0e1a 0x14bc3984243824e 0x19f409088fe8697 0x7bc1558603145e) (w 0x15844f4438b8a5e 0x90c1c586f90696 0x4c2121c1270e02 0x17042df817302de)) (q (w 0xe2e370807b0697 0x1802228c2430ac2 0x11042d485b905c2 0x4bc0d380d70886) (w 0x13040b6862d0c62 0x254c28786fb0e12 0x1bfc1c581710ad2 0x90c370807b00ba))) (q (q (w 0x1862170c1270e02 0x1c240b5812f0886 0x1ec0b882e10b86 0x1b841c5842b035a) (w 0x17437f84510e1a 0x48c12181270e02 0x125425d82dc82e3 0x1bfc38481710e06)) (q (w 0x5c6093870100ba 0x7242fb835d09bd 0xe8c11e835906c2 0xde410082030fc6) (w 0x14ac291852103ba 0x114403d81710afa 0x1bfc37d87090e0a 0x1b84093870100ba)))) (q (q (q (w 0x2b420c41718486 0x14c098820309aa 0x18e4255838d00a2 0x18c430986650c4e) (w 0x25f43f983e10c5a 0x98c1af807b11b6 0x143c37d8709015b 0x1c0402e86ff03fa)) (q (w 0x49c12186e102e2 0xe3c2658a1c824f 0x6b6256881e82e3 0x1a54239811d08d2) (w 0x13b20e4c703024e 0x1924380423d884a 0xac453a42438392 0x16e4599848b0e52))) (q (q (w 0x220c1a282ed054a 0x1be43d4830f0b8e 0x1c0c359883d1122 0x49c34a81350e02) (w 0x1c3409386951766 0x1c0c121870503fa 0xb861ae86d08487 0x72612181c916d1)) (q (w 0x90e0e484390dfd 0x1c2424a84bb0c31 0x90e12186ff0392 0x72438084b5103d) (w 0x49c34a8243026a 0x290c1c488c88717 0x10d430285d508b6 0x170c22b831b063a))))))) (q (q (q (q (q (q (w 0x1bec384870503fa 0x168c28241fd896a 0x115c2a981b90713 0x8c2d5870503fa) (w 0x143c1c581050e52 0x4d40e48701096a 0x4d609386950486 0x1c020dcc4b515d9)) (q (w 0x49c34a81b90f7e 0x6e609a86e103de 0x1a5409a89510dc1 0x228416941c9824e) (w 0x1c0409a86e103de 0x3ec4f241fd8392 0x2da40fe87290112 0x6e43818bb30392))) (q (q (w 0x49c34a81350dc2 0x24842d183bc824f 0x4d6099859300e2 0x26041b385b31255) (w 0x11cc23440bd817a 0x11c1cb41b9823a 0x166c509841b09d2 0xf3c298844b0b32)) (q (w 0x16d41e286e10a8e 0x1c1440a865b115e 0x1824303860515b2 0x15842b680bd0982) (w 0x170407385c311fa 0x9cc51b88cf047e 0x6e434a81810f76 0x1c1c37d87090632)))) (q (q (q (w 0x2f63eb857d024e 0x4cc098810b1555 0x233c1d7863107fe 0x246411f84268393) (w 0x231437d83190f7a 0x49c38381890926 0x1c0c25d80bd0e06 0x2f621d8b69017a)) (q (w 0x231424980af0391 0x2f439289e883fb 0x3cc57f40bd824e 0x1bfc02e8b6c8487) (w 0x251c26b40bd817a 0x2694383438b892e 0x12ec50c4397824e 0x10ae3848618884f))) (q (q (w 0x1c0402e86ff092a 0xe5e25d80bd072e 0x21720fec18303f9 0x49c38386fd098a) (w 0x1ea414781468883 0x2f40938473023a 0x15642a2428f8e06 0x2b0c0bf85350cee)) (q (w 0xf1421584910392 0x171c37d87090d66 0xa3c34a805d0dfe 0x15b42b084410e02) (w 0x1be41cb87030b7e 0x10ae0938707017a 0x13c40e484251751 0x1c2424584990922))))) (q (q (q (q (w 0xfc430c81c98df6 0x1c242df856d0856 0x1c0c09387070b8e 0x17437f80bd0df2) (w 0x1104380828f0d2a 0xd6428f43f1872e 0x14d427d894906e2 0xbb412387950dc2)) (q (w 0x13040e485b90b6a 0x1acc1f884ad098e 0x171c2be86fb0e12 0x2f437c8703024e) (w 0xa3c34a805d0dfe 0x6741cb84410e02 0xe5c38180bd0df2 0x1acc56180ce80bb))) (q (q (w 0xe5c38185c7024e 0x17602e80bd0df2 0x1df205ec4c70ce1 0x33e260816f098e) (w 0x176093805d0c81 0xce2093c54d1749 0x12944e541c980ee 0x162c1208b56851f)) (q (w 0x1f0422442418b0e 0x136c11f86a88673 0x240445f88dd0f06 0x6241988829061a) (w 0xbfc02e430d8632 0xe5e1e687fa85ff 0x1d121f8c46f174d 0x2abc4a4442b8ef6)))) (q (q (q (w 0x170c2e083eb0f32 0x1b6408f82da8883 0x19720f8c52d03e2 0x128c1b6445192d2) (w 0xc1e183805c8957 0x3c607f80f10cb9 0x296a274c2f30b71 0x2ce422644ed833a)) (q (w 0x2a22294c48b0b66 0x47c32e45458572 0x45432e454d8242 0x13cc24284f48af7) (w 0x13ce06f85d6890b 0x161e2a3835713f9 0x15e02c805705a5 0x1d1a2cac4850785))) (q (q (w 0x1b722ccc7530ef6 0xabc5bc4619833a 0x19262a385b68c83 0x167c2ce85590a69) (w 0xe5c21789488ccb 0x91c0de84470896 0x175e2da85b90bae 0xe2c478816711d5)) (q (w 0x12ec2e18a7f09b2 0x19c624a85b5048e 0xb322d7c5af00b9 0x19de17d85b7048a) (w 0x19f618d831d0f31 0x1a562e188bd0b71 0x10a20c8c4970321 0x3544e1442981b6)))))) (q (q (q (q (q (w 0xde444446a98592 0x1ae64928a088d67 0x16d433980d30a51 0x19ce21084f48a53) (w 0x2cc2364c2f90c11 0x122c2dc46d7837a 0xc8444246d78dae 0x11462a684508db3)) (q (w 0x1812026c04d00b9 0x60435046e18222 0x129c24f80148df3 0x1bf65ad866a8df7) (w 0x12162428add09e9 0x149a37fc9ff14b1 0x2322293c573071e 0x1c0612f857387d2))) (q (q (w 0x1af2381c0fd1185 0x121c0ad470585ee 0x54250836c890f 0x128641b862e86db) (w 0x10411c82670a45 0x5d421f850a8083 0x1972133c5491036 0x122c4ea450b8236)) (q (w 0x142e28584688c5f 0x11a6285811708d1 0x1ba207ac0f500b9 0x6c175450b86be) (w 0x66c33942eb803e 0x2a8417688568ce7 0x1c1e1af887302ea 0x256a181c30300b9)))) (q (q (q (w 0x15a4453470987fe 0x1c9615489628e1b 0x13b2394c6131645 0x2ad42db4731895a) (w 0xd5c48a476985f6 0x1e5615f88e48efb 0x206a3d4c42f0f31 0x60437147bd95b2)) (q (w 0x1f9e2648a9c8faf 0x219a3f7c811074d 0x21bc54e47f18d5e 0x1bbc1ab89b08feb) (w 0x66415789f88ff7 0x1c406d812e9047 0x125433885b8906b 0xd7447587988ce3))) (q (q (w 0xe2c123831d02ce 0x170c2dc84d909ae 0x12ec46e84950b6a 0x20fe3c286f09073) (w 0x16942d184ff1015 0x252c2da44ff81be 0x12c424a83c91422 0x12ec186480b8972)) (q (w 0x215e07f8910861b 0x1722efc3810bbd 0x3dc34941018202 0x26044d983bc90bb) (w 0x123c26c486f92fa 0x22162d387689107 0xf2422d86371101 0x15ac47e858a8c6f))))) (q (q (q (q (w 0xadc43986a89103 0xf62354c83705e6 0x22043548605098a 0x1ac41b8637073a) (w 0x260a1ecc33f13a2 0x1044093463794ee 0xe9a354c799049a 0x1162444c397081a)) (q (w 0x96c1da88e1018e 0x261c1ce839f0baa 0x2abc440854f145a 0xcfc111856b11fa) (w 0x1ec004807300da 0x12b45aa875e8447 0x24c43c8819f0802 0x1d2438e88e70d12))) (q (q (w 0x1ec2be86a7118e 0x6ac2a243b580f2 0x2a5c47c86090fb2 0x28b42068563174a) (w 0x153c35485d5072e 0x16dc2da848b076a 0x1b419f8223114e 0x88e03d800900e6)) (q (w 0x2c9c1ce81270dc1 0xeb421984bd08aa 0x172093c0730446 0x75402e41cb8396) (w 0x88e182805c83ab 0x40a167c2cf00b9 0x3f402e4103857a 0x3be077805c81fb)))) (q (q (q (w 0x172075c0eb00b9 0xaf42d840f981f2 0xe762d6805c860b 0x1720e8c1d100b9) (w 0x1ec402e41d783ae 0xed615e8804875b 0x172206c88d00b9 0x270402e44558fbe)) (q (w 0x12f64f7805c88b3 0x1722a7c2bd1441 0x1b0402e421d843a 0x16c64c4805c8b5b) (w 0x172344c79300b9 0x1c2c02e46a9926a 0x1b86553805c8d83 0x172385ca9100b9))) (q (q (w 0xc2c02e4793913e 0x1ec6566805c8617 0x5723eccb8100b9 0x230402e415d857a) (w 0x1c0e381805c857b 0x17a202ec70700b9 0x4fa1b3c3670f5a 0x30c59645e98b8a)) (q (w 0x22c25940c3925e 0x1c1e14682048967 0x29045368acf0941 0x1d623efc5490f5b) (w 0x98c3ef880590ce 0x1d0439386c70eaa 0x131c260867c911b 0xd743a583a48cfb))))))))) (q (q (q (q (q (q (q (q (w 0x38456a82cc913f 0x5ae0b58b429143 0x37c58488bd91de 0x18c1fc48c18e82) (w 0xfe62968ae9143e 0x1bac1fc87790ea5 0x5d43a8857d1182 0x14320bac74101be)) (q (w 0x162c1d281dd112a 0x80c1ab81b50a8e 0x2264383872d082a 0x7e42be828d00f2) (w 0x80c43a83a48e0f 0x11607980448e5b 0x1142e2879f0cc5 0xd5c55e40459176))) (q (q (w 0x19c03687c1008a 0x158c2bf87530e5a 0x6d439387550ac2 0x1f0455e40458376) (w 0x29a4396c06d073e 0x1142e0858b061e 0x254c39387550376 0x158c33d404585a2)) (q (w 0x1cc39688810b16 0x20240ff82050092 0x29b455d84a08093 0x20dc1688049008a) (w 0x1f7c3a887070d02 0x1163aa872712a6 0x1265368a410941 0xc3c19e80bd1281)))) (q (q (q (w 0x1242c085bf0b82 0x1c9c3aa827311fa 0x11441b8953017b 0x1d040ce81750d3e) (w 0x1741ce8750808b 0x1163a080450e5b 0x2f2396c72d0e81 0x55c2f440bd906e)) (q (w 0xaa4045879d067a 0x100420a86810966 0x158c3c2858b061e 0x1d441fc8753017a) (w 0x1cb40ba869f111a 0x1d044a980450dd6 0xb32022c57d033a 0x11440240bd836e))) (q (q (w 0x1b1c43340458d8e 0x36c57e41758eb2 0x173407b86c487f3 0x158c3a9804515ca) (w 0x16ac02244b382ea 0x14a42d745cd8e9e 0x1d442a488730bd3 0x5d425986eb0b9a)) (q (w 0x12ce3a7804508ea 0xbf416f88fd0de9 0x17042db8a410b12 0x191a2c4ca2d0b7e) (w 0x12cc2e085bf145a 0x10ec0ba87270eaa 0x2da259c74f008a 0xc0c0cd826104d6))))) (q (q (q (q (w 0x173617886c884c3 0x1b1e2b185490b11 0x1b265c487a70cd5 0x16e42db8645171d) (w 0xbec29b81fe8deb 0x1e0c3184537836e 0x49606d81250baa 0xa3c27784250b95)) (q (w 0x72433c84a50336 0x1cb6445810508de 0x34c1fd80170f0d 0x16fc097830f0ac2) (w 0x26405980670b86 0x48c0e486790336 0x5e25688d3083e 0x172a1fdc1050359))) (q (q (w 0x19e44348673002e 0x132446984a30392 0x1cb41fd846f1096 0xfee2d9844a802f) (w 0x1482251ca291271 0x42c52c4673975a 0x156428688ef036a 0x1c641ab8361073a)) (q (w 0x19cc1bc87ed0746 0x1c3c0fa86550176 0x1324469807b0a1e 0x5c38984ad0996) (w 0x2962396c4a30dc6 0x23bc0da810b020e 0xd5c1ce85590a1a 0x8c3f683a30e32)))) (q (q (q (w 0x1c3c339872d06f2 0x1324469807b0a1e 0x132c25186e3095a 0x1c62339c0170e26) (w 0x15f4339852b015a 0x143c227871d0e1e 0x5c38984a30dc6 0x23bc5408132815b)) (q (w 0x1cb61ce867381be 0x1c623bcc07b0a72 0x1cb603d87ed0e5a 0x1de439683791689) (w 0x132c25186e3015a 0x2b600b8713095a 0x11b2251c5391689 0x128c1ce88ef020a))) (q (q (w 0x1b8c00b8713015a 0x4cc0b6872c8947 0x1c641ce80df11de 0x1ec25183790fda) (w 0x5b600b87130dc6 0x1042078067110d 0x7c4114823103a6 0x14b41ce826f1566)) (q (w 0x99c38c404183de 0x10438c805d03e3 0x5c38986b702da 0x122c4a240418e42) (w 0x107439085cb1036 0x1c643ee89b70cf2 0x5c38980ad073a 0x7c20b6c0410e42)))))) (q (q (q (q (q (w 0x41447786e3154a 0x1041c7816d08da 0x2b400b87130a1e 0x101405040418e42) (w 0xe8c1d084910862 0x29ea050c44b0892 0x178c10640ad836e 0x131c464416d86be)) (q (w 0x8c61e8855683e3 0x10ec24a80450e9d 0x103e186874e84df 0x8c2251c0f5027d) (w 0x87c40485d1037a 0x172e40e86668463 0xd1e0d28307068d 0x1922f1c1870cdd))) (q (q (w 0x153416b406380c6 0x44c0348b4a80cb 0x1ade24786148227 0x11bc4368a6b1539) (w 0x2be40d185c70992 0x1cb62e183190dc6 0x1cb426084c71469 0x10ec37286f30b72)) (q (w 0x1bbc2db8551099e 0x65c51582ed0b56 0x1cb623780f7094a 0x1bc443486e70285) (w 0x2be408e84ad108e 0x65c39686f708de 0x118c0be823c8dcf 0x1dc170423d825a)))) (q (q (q (w 0x11341ab83a30742 0xde41e4823d01a6 0x1bcc23d84c9109e 0x1b9c34984cf0dca) (w 0x11bc425849d0afa 0x11342558b7285c3 0x11bc357823d01a6 0x34c255423d820a)) (q (w 0x47c3eb864f025a 0x72433a857910d2 0x212c24e82e1153a 0x414373869308de) (w 0x193c07f84aa85c3 0x132c54e8121023e 0x72433a472d88de 0x1a4c082841b051e))) (q (q (w 0x2a723bcc46f0dce 0x1cb43bc849d047a 0x119211ec6e70d26 0xb8411e83bb0992) (w 0x200a11ec88b08de 0xc6437182e1833a 0x2a74256846f0b86 0x8f611e84cb0992)) (q (w 0x26e442880ff0c9d 0x1bc41c9885688cb 0x1bdc2378465108e 0x278442b4465847a) (w 0x11962378465095a 0x1b8c17681a51455 0x26dc4c988730cea 0x16bc2d583570dde))))) (q (q (q (q (w 0x11bc24e8465089a 0x8f437b86e70d26 0x11342d587fa8c9f 0x8f437b84a50dcf) (w 0x11bc327884b0de2 0xf64464423d88ca 0x19dc41a88dd164e 0x40426288a50fd2)) (q (w 0x34c379810d025e 0x8f437583df07b3 0x16ac595446590ba 0x66c147844d07fa) (w 0x119420e83b1094a 0x226403386c4851f 0xff607b820b06ae 0x4344db883b025d))) (q (q (w 0x1bdc1fe86931022 0x1bac0ce86d50b8e 0x12941478675047a 0xff641e86e2851f) (w 0xa3e11e86eb051e 0x8f437587f107f9 0x11962d586ee87fb 0x152418f85610b11)) (q (w 0x1bc42d586ef0a72 0x1bdc37286f30dce 0x8f41fe828f093a 0x3dc1ec8692851f) (w 0xff437b833f051e 0x2472147c23d0dd6 0xe0c2d782fb106a 0xc7418d84350b1a)))) (q (q (q (w 0x22440868a1b098a 0x11d434986e50de6 0xc7e11e86eb051e 0x16341bd824d0f71) (w 0x1fa4262831d0636 0x1b9444884bf114a 0x16dc2dc83d10de6 0x133c23a8693063e)) (q (w 0x8f4375828f0876 0x8f44cc86ec847b 0xa3c25f87b8851f 0x290c37286f30702) (w 0x1d2c25a838b1406 0x1bb43c5823d0dda 0x12c2ee428f847a 0x102420382928097))) (q (q (w 0x1c7c12b860b0f32 0xcbc3c1888301ce 0x6244d4863702b2 0x2b5a18fc4b705ee) (w 0x172416a82af03e6 0x19d44d282990de2 0x6544488a19061e 0x1bcc25b831f0dc6)) (q (w 0x8f437686e50d5e 0x7ce2d7828f0d26 0xebc304831d1055 0x1b940578497051f) (w 0x253a18fc6f3091e 0x19dc1c1c0db01aa 0x125c2478631063e 0x2bc37986e50b72))))))) (q (q (q (q (q (q (w 0xa3a18fc23d0dda 0x1bb405786e50de6 0x220a147c2fb047a 0x22b414743d98962) (w 0x8f4376831f07b2 0x24942f788be851f 0x195c32c89490bb2 0xc7e2d9855709ce)) (q (w 0x8f43768183051d 0x8f446f86ec851f 0xaec232428f851e 0x16e4164802b0186) (w 0xbcc2db82b71012 0x30e14781f30876 0x205412f84e10f71 0x265425685bf0b86))) (q (q (w 0x1bcc2db88730aa6 0x123c24b80c30dca 0x16ac377844d06ae 0x8f437680f70916) (w 0x1bac147869308e2 0x65451540c383e6 0x30c17682f70dc6 0x7cc37584710916)) (q (w 0x30e147869301ee 0xbdc37181951315 0x11c407b80c30b72 0x7cc375828f0d26) (w 0x7ce254896e8187 0x2c2a061c0c30b5d 0x106c4ef423d85de 0xa3e06188d70996)))) (q (q (q (w 0x13bc436841f0fcd 0x171c0d184731466 0x2aac063846287fb 0x1f041d78a4b0b52) (w 0xd841ac83850a22 0x204423d83a7074a 0x100420f8425153a 0x30c37486e50de6)) (q (w 0x199414d89ac818f 0x31c4ef84c9153a 0x15b41fe8693051e 0x170c2df830f0ac2) (w 0x1bdc28788d70b8e 0x1f1437180c3108e 0xb7c123831e8537 0x284424a85b50716))) (q (q (w 0xa6c37682df8b86 0x1ba437286f3108e 0x16e214dc4fb0186 0x1df4159431f95b2) (w 0xc7a1fec2f701be 0x232c386431f8f02 0x12418f8a7f0b66 0x254c33b856b0ad2)) (q (w 0x1bcc1ce80df0b7e 0x30c37486930dca 0x3f40b240498dee 0x1bcc16f431f812a) (w 0x30c37484fb0dca 0x1b8c2e3859685bf 0x170c2df83190ac2 0x132454e8559083e))))) (q (q (q (q (w 0x30c374877b0dd6 0x15844838520880f 0x100421288110b7e 0x119c20385c709e2) (w 0xb7c376877b0dd6 0x12429586930afa 0xa6c37880c30dd2 0x1ba41fe839c880f)) (q (w 0x67420344098186 0xb7c37684090dc6 0x1a4c024857d0a56 0x170a024c29b0de2) (w 0x235c024807d80fa 0xf8c26f40498186 0xb7e25d80488537 0x13ca203c3c90f59))) (q (q (w 0x282204c0df0fb6 0x254c20384090b0e 0x37c37286f30dee 0x28606186e90d26) (w 0x2841fe88670dc5 0x12b435781b90d26 0xde416f86ed0092 0x30c374839d0a42)) (q (w 0x6e449f86928143 0x1ba402484ad0b82 0x158416f86ed0186 0x4fa050c39d0142) (w 0x71a03fc07f0236 0x17d417988091142 0x2dbc250862d114e 0x254c41b84c1098e)))) (q (q (q (w 0x1bdc27d86e50de6 0xe7406186e90a56 0x1392050c0a10092 0x1b9445341b98c4a) (w 0x158c37286f30b12 0x28437880490982 0x20fa16fc049098e 0xc7441f44078636)) (q (w 0xb7e050840705be 0x101e2b7831d0b81 0xa6a20dc0a10de2 0x17541c283a50792) (w 0x37407386050c12 0x2bec0c5828501ae 0x1b8c48f86751022 0x1bdc25686e50de6))) (q (q (w 0x62e34980c30dd2 0x292c2e080d714e5 0xe9c1f38385018e 0x19d4408847b074a) (w 0x100420f8425153a 0x1a4c0c5828f13be 0x12425684fb0de6 0x1bc416f86f70836)) (q (w 0x31e06186e90142 0x12b406384731389 0x29bc0f540c78092 0x10c4012812b0bb6) (w 0x102c3588493074e 0x91c4c6894906b2 0x284440585b5070a 0x35e25884b9092a)))))) (q (q (q (q (q (w 0x10c41d383851099 0x112c22283710792 0x4ae2da83cf0aae 0xf8c28e86990749) (w 0x11f456c881507ce 0x196c2fc812b0932 0xbe42e682270c0a 0xfac2a1418b85e2)) (q (w 0x16f20f5c94913a6 0x12640f582858632 0x62c2db86450b72 0x1bb406385c70dc6) (w 0xb7c37b841b01ae 0x30c37486e50de6 0x284378804909f6 0x130426383ae8143))) (q (q (w 0x28426286ea818f 0x1dec37440498092 0xed41ce40a18186 0x35e024848b064a) (w 0x71c21783591365 0x13cc223844b005e 0x1bcc1ce802f81be 0x16e412384fb0dca)) (q (w 0x1ba4024848b0b6a 0x269c4c5418b8186 0x62c34984730722 0x6743bd86eb0996) (w 0x2a741ef80d70dc6 0x30c37484a7093e 0x1bcc41c40498092 0x35e06186e90dca)))) (q (q (q (w 0x121a024c0490dda 0x1ef20c5c0bf07ae 0x1f844f88ad11482 0x18540dc429b8a92) (w 0x1b94379829a8373 0x12437780c30dd2 0x34c0da86a885bf 0x14242d1859304ce)) (q (w 0x30c374850b0a06 0xb7c37180490dde 0xb7e02486ef0a92 0x2a7a1b3c0e106cd) (w 0x91c3d24371836a 0x30c13186e88723 0x1fd21dac0490dde 0x284c45543cf90da))) (q (q (w 0x2bec49b83e381ba 0x10bc52943e79652 0xf8c09a84490252 0x13dc4bc8a9f126e) (w 0x4bc01389668253 0x17cc55441358892 0x4d406e81c512ce 0x1b9437983e70252)) (q (w 0x25e41da80d705be 0x1ba454f824509ee 0x1bbc061850b1256 0x259c22441298092) (w 0x1bcc09480df06ce 0x30c28586e90dca 0x12437784f7076a 0x4d617b88b88253))))) (q (q (q (q (w 0xb0c15d843f0b71 0x4d609a82c506cf 0x4a4349847310bd 0x4a606b86ed0a1e) (w 0x4013838d0fd9 0x18542fb8625077a 0x168c518842f075e 0xe9c1f087ec87c7)) (q (w 0x11cc07a814887cf 0x7144908693032e 0xf8c1f38067004e 0x168c5188503048a) (w 0x113c37486e50de6 0x12437780c30a16 0x4a41da80d70dda 0x17ac41880e287c7))) (q (q (w 0x140c1de85f51242 0x164c015850b0dca 0x30c37480490dde 0x16dc17682ce8837) (w 0x34c0da841b09fa 0x12437783e30b26 0x71220dc0c30dd2 0xf9c1d785f71252)) (q (w 0x1bcc015896b0836 0x164c1da850b0dca 0x1ba402486ef07c6 0x2ca407141c58186) (w 0x189c1c6800500a2 0x1654389af0bce 0x14605480ab0665 0x1fb400280010719)))) (q (q (q (w 0x18ec272841900a2 0x25ac54386150c4e 0x1d2c1ae83a0800b 0x7140b6800500a3) (w 0x1bcc1f18593088a 0x142c22786e90dca 0xb7c02486ef0186 0x1609483b501ae)) (q (w 0x16dc35d83671171 0x30c28586e905ee 0x1600280490dde 0x1bdc2e38871079d) (w 0x35c376819d05be 0x12b422f881e8157 0xb7c37b85c70dba 0x1437180ab033a))) (q (q (w 0x1fba071c0d70dda 0x1324132891f0802 0x30c285828f153a 0x1bdc2e380490dde) (w 0x2ac239869305be 0x35c37680050dc6 0xf7c437412981c6 0x2a742a884fd01be)) (q (w 0x127c3e9820d0896 0x1a4c07181290916 0x1437180ab08e6 0x142c37486e50de6) (w 0x1bb402486ef0186 0x284375400581ae 0x7441674005800a 0x28641e86968093)))))))) (q (q (q (q (q (q (w 0xa2055c1eb15e1 0xfb2014c6310da2 0x30e1ae856d0986 0x21e206bc77b0d39) (w 0x1a7a071c46f0e62 0x38e18780e31122 0xc3c071882b0d41 0x171c36386aa81c7)) (q (w 0x24352882b0d42 0x1a8c071830f0d4e 0x12ac2ae82508253 0x11440e68033142e) (w 0xce23781ef0c06 0xcc00285e90b6d 0x171c23786ab0a92 0x4a4351882b0d42))) (q (q (w 0xcdc19d88910d3e 0x1a44409830f01c6 0x2441c40338b56 0xcc34e86a701c7) (w 0x71634888668253 0x4a609481cd8d42 0x13942d4843d0b71 0x69c31382b705e6)) (q (w 0x18b431887990afe 0x1e1455785c10942 0x170c26384c112a6 0x243bd81290d56) (w 0x13ec34e823b0d4e 0x1a444098033073a 0x5b435e4129861e 0x16d424c87de82db)))) (q (q (q (w 0x69e35380090a92 0x72c3cd86e10e15 0x228c15e42518d22 0x122c352819d0616) (w 0x94400285b503f6 0x7143558549034e 0x1a8c34e877b0d3e 0x69c41c86a0834f)) (q (w 0x204c019869d0252 0x1a9c34880090642 0x10641af84e48067 0x1ee4313863b04f6) (w 0x13042a886310c2a 0x170c2e085b5098e 0x1a9c004830d0ef6 0xcc34b830f0a1e))) (q (q (w 0x180406084468253 0x181440a84810b52 0x15442a982f705e2 0x17042da85b90ade) (w 0x4a435284f70b86 0x1a5c18786a70012 0x14d42cd40c18066 0x19bc149842503f2)) (q (w 0xcb40c2854704e6 0x18342e680e713e2 0x215430a83af15b2 0x17042b0856d0ade) (w 0x1a9c00486a509ee 0x13ec3558697061e 0x125435084910932 0xd7c4d784e48253))))) (q (q (q (q (w 0x2a1c3dc862704f6 0x143c2e185c107d6 0x1264248877b0252 0x1a9c00480c1092a) (w 0x3060198697061e 0x2428782590739 0x69e4f883e48253 0x1734302865b0255)) (q (w 0x2522095c2f10b66 0x4ac2dc86450932 0x17042b6856f034e 0x1a9c00485bd0b86) (w 0x30435181290d4a 0x3060198697061e 0x16e4094c2f70b5d 0x30434e80330d2e))) (q (q (w 0x4a609486968257 0x16dc1e884d31469 0x4ac23e8129065e 0x242e185c10ada) (w 0xcc34b830f0d4e 0x16ba094c0c10d3a 0x4a434b800904b2 0xcc18780c10d3a)) (q (w 0xa6c2d7869c8183 0x158c12c839d0d46 0x1a9c00480c10b82 0x3060198697061e) (w 0x4a648580af0731 0xe9c1d080250095 0x12e0c58164804b 0x4ae33f877b0d01)))) (q (q (q (w 0x5e20c5c1870d01 0x19c20bcc4c70146 0x7ee09181a78012 0x12cc0fd85af0e81) (w 0x99608d83ee84a3 0x103210cc2190009 0x18bc2d8428f860e 0xb3c02481d70eb6)) (q (w 0xc1c07c83250246 0x5220ebc5af0e86 0x75c0d18473051e 0x1e5a0ebc25101f2) (w 0x13bc047848b1282 0x68c2e184ad144e 0xd0418783ad0b8e 0x16b432e85c7060e))) (q (q (w 0x1d6a147c4730346 0x11b41bc87ed073a 0x4fc033881f095a 0x19b43a1891b01d6) (w 0x9442d781d7051e 0xd7c1b841d7832a 0xb6402c84a2851f 0x9440eb81950236)) (q (w 0x75e42286d280b3 0x94408e893b05ad 0x1044283405980b2 0xb7e08e813e84a3) (w 0x194a0cfc251033e 0x474454430b8ce2 0xf74392809e8643 0x8740ad803b049e)))))) (q (q (q (q (w 0xe7412484590456 0x172401dc195059e 0x29242bd8a0c813f 0x68c16781cb0092) (w 0xe7422a4049813e 0xee01d81a309c6 0x1974066839d049d 0xeb44d08143006a)) (q (w 0x68c16780490076 0xd432e403b813e 0x11da024c9a10292 0x164227809f8b5e) (w 0x454185866c819b 0x3342d789a10286 0xb3c01a81230012 0x33404f8148819b))) (q (q (w 0x1660ca8059089e 0xec02c81a30f25 0x3d418382cf0362 0x16604180048077) (w 0x28ca041c11714bd 0x1e9a04fc4a7083e 0x286434340cd90d6 0x1f54583820482b7)) (q (w 0x82c129421d837a 0x62437c422b8d9e 0x212410481d88493 0xb5c16c839d0f62) (w 0x4aa0eccb891152 0xc940ec4209830a 0x17143bd822a849f 0x2142d782088457)))) (q (q (q (w 0x2e24127811d0456 0xeec0594085864a 0x1d6404a8787084a 0x16c414d812b0916) (w 0x8dc3a88741030a 0x2e24004822b107a 0x46408e83250246 0x11d409f839d022a)) (q (w 0x3d40be80850292 0x62441e874e810b 0x4fa042c085023a 0xc9404280f503b2) (w 0xa74355408582fa 0xbb4181887304d6 0x982059c095081a 0x122c355831f084a))) (q (w 0x1a9c00485b10536 0xc945c4869d0166 0x484335839d0d46 0x30416b82d5023e) (w 0x16bc0c2866f02fa 0x92419280a10d3e 0x42c181010a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1376296),(4,548888),(6,1805979735667294212),(10,119860593524869),(11,69823768085969034895949849),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,15089796977652427563026),(20,152464114680003253823547980636583344226320),(23,17614299412917160263183961939352289305),(25,106115691118616),(28,990895282853200005),(29,12953264180),(31,2150098844208105591415719610859524),(32,72544072586067930838990873),(33,108312969494662),(34,1013427578131193942),(36,72543518913499502723891346),(37,67707668205218978057060492),(38,8412152194057900466201),(40,647236),(43,12751806599),(44,84121834545192),(46,62129185660980),(47,53332018733109),(48,6510092341),(49,13356220551),(50,131955825295492),(52,391835709717291015),(55,238713322386694149),(58,22541666271249),(62,14429659230),(63,7932820611758059298951),(65,972895727750684819),(66,4362502177),(72,117661972824128),(73,53331481591816),(78,123708816695429),(79,77380144799407922602320025),(85,152464613262213464971996238384523347607596),(86,490921499461754888),(87,6510207008),(88,30830043577577798159613956),(94,270245117720600596),(95,14228693133),(96,12819038232),(97,56630687948870),(99,1837526928459399234),(100,18610530701354691351287750754771795977),(102,7969961797884849471620),(103,262472003453005268111929450521),(107,116558433804312),(113,58280626528280),(115,4362559520),(117,84122639949876),(119,10000425012),(120,131955690741894),(122,10268876852),(124,84122639835188),(126,10000310324),(128,14295408692),(129,7822104116319625445429),(135,463922444504342535),(136,218259367059460),(137,123615875086331373792002073),(146,1182071540700742911100902374766373612128714758),(147,4169356020009320914953),(148,262472607583828641704283832352),(154,32946955209644890424516645),(168,986394433817002146),(169,1819512527936544812),(172,35737685065760),(173,1035907085978312798),(174,66498004403236015847866421),(176,80273342496881),(181,270359),(182,3726625146244608368676),(184,1040455223410811033),(185,901143),(186,1013427576855461974),(187,14499438108649850052614),(188,355818457570426897),(197,963849491604750369),(200,33551491960485439341019180),(207,594276205740919162837582749777),(211,6510256152),(212,218259904036963),(213,224307217989731),(214,1826966),(215,5704802357),(220,2150187984959095424155178775380034),(223,55531914207237),(226,1085491218207670296),(227,10773348923201055662084),(228,1677901841),(229,95119098552372),(230,1085473623269703704),(232,92919806599220),(234,11610923060),(235,15436374040),(237,56630687965263),(242,32038674249289998237229062),(243,1324114368627269638),(245,152464613262206035820603251584587484479532),(248,33854018585813373099032620),(249,7859236316688711581841),(250,127558852731015),(251,1035923583082487942),(253,10268450901),(254,477434892520013849),(259,62128917299292),(261,123709353918617),(262,55531511914532),(268,1044931881580167208),(270,88859811332358983733592105),(272,15053034108739421585474),(273,106115557072948),(274,490947890089598984),(275,1769972931565568044),(277,1013398986869104772),(278,1013430327178879111),(280,13429734139950069620777),(281,675600424157888575),(283,876630),(284,102266259734690),(286,35738087759892),(288,2292184664060767528668248936874000),(289,7969714099905612619909),(292,123155503390753),(294,18777495613591615254969882012170010670),(296,131951059804241),(298,454892702577008665),(300,459403450238091317),(301,56629546967087),(305,6778691661),(306,7969961830873352577159),(307,62129185660981),(310,14647097636780345860113),(311,963876429371195477),(312,16040190086),(317,4362461201),(320,831924723608170158329017245737),(322,532525),(327,90716622331989),(332,1153027618351874193),(339,60480052543535),(344,8117540287059971874949),(345,382843355748802585),(349,490947890223923237),(350,131951395651636),(359,103365100077108),(360,7583948848),(366,3911146644473500827673),(367,968361891083747464),(368,8892344072205713907905),(369,6644490265),(371,25388954953019193989079046),(373,131956026753228),(382,7248535643),(383,869298643609600052),(384,106115557081250),(385,103915527094324),(386,15302557749),(387,12953559092),(390,58280626372673),(399,8117414157132810461236),(400,14429839513),(403,283753167957860360),(410,3800371589043892731948),(412,262468980880201815603684622340),(415,7584014415),(419,9445746381770133217332),(420,80273342496835),(421,7382179848),(425,887298196832829572),(426,896305396087570564),(430,663631),(433,35737282355232),(434,6778626056),(436,11953940565911115702276),(438,8043753310768690528389),(441,116561924366468),(442,125358017388676),(443,125358554259588),(449,14647012061239996260373),(452,59380406575140),(453,6510329933),(454,12027736550504854511622),(456,55529901105197),(458,117661570228358),(459,630853),(461,262471096758649569837196713990),(462,1876020),(471,15053020595190753755202),(473,923326993851793540),(475,6912983119),(476,932334193106534532),(478,88255311515560969450618884),(479,986377388634980484),(480,2150175606465101769137225524953132),(481,119860593524899),(484,630854),(489,72846340956972236466946222),(490,8117540287063394517124),(492,6510305312),(503,972894630453649558),(504,9445746396066402181280),(505,9445818439365111021713),(506,302206466978355682239199407134988411543570),(508,238718270792998917),(509,490939093191467028),(510,8560320621249506484249),(511,1787965337627672585),(515,843823),(516,490939092184629273),(519,8265105173622024585281),(523,508966138030718993),(531,794641),(532,2150158270771006118239077379776518),(533,125358553464919),(534,62129655357488),(540,6510256193),(544,2211045120312826823437385816555564),(552,8855477605656192761988),(560,463926291520200745),(563,1085494519158989007),(564,8855437073259546484868),(578,633893310161398325464884510744),(582,6913007695),(585,53332018831392),(592,2292179712300979385088915261530158),(601,963876433397809238),(606,968358592548855860),(607,6107619353),(616,2150145887743429941189075506823193),(623,8275500448898905409603325349347372),(624,6510207044),(626,12027736550504988786756),(627,6510313551),(628,6174498869),(629,118761685459039),(630,9445746397715736731841),(636,83572547723273),(639,454917993894682649),(651,7181492294),(652,56631426015279),(655,43985028849689),(659,8892375605649576943782),(660,65289853058609664890413097),(665,382835107062530056),(667,29140078370854),(669,7969952790685863182469),(674,53881908666387),(678,131955824976004),(679,105565801275445),(687,130307430383788),(690,29140413947945),(691,508963389520125993),(696,13503521126143398363182),(697,33854018585800178959499308),(698,132506722295983),(700,8892344074404938391697),(708,508967238281019458),(710,51682885550105),(714,633893310161398325467837391008),(716,126458200227942),(727,1744948),(728,55531511914548),(733,50581092057133),(734,4362584109),(738,84122774044758),(741,119988322805678049364992008),(742,1842030526073380910),(743,1751936540138848260),(744,7248240693),(745,277330609097690635687363584044),(746,1787965337157812228),(747,2271892346705745737046430776107028),(748,1751958533056086060),(749,1823994134176776196),(750,1842008532686258180),(751,1324114921604702248),(752,454910295635566617),(753,684626314707345432),(758,3318043),(760,3219749),(761,3252517),(765,3252519),(767,3350823),(768,1787960941393371154),(769,14429765779),(770,1783483730447679532),(771,1819512527466643500),(772,1842030525603495980),(775,463893304023654407),(776,3350833),(777,14352044320389790793794),(778,14499618272979467206722),(779,262463238002884740209696759812),(780,9445818456959444689089),(781,116561924366473),(783,3252549),(784,3318085),(788,3318087),(790,14942340130748496445506),(792,14610298737421724516418),(793,32038969482772366670110724),(794,53332622925904),(795,35737685041184),(798,3318097),(799,56630687506451),(800,72846082603469412171366536),(801,3318109),(802,6376087612),(803,279806488954918480101755076671),(804,1941564),(806,80273342496875),(808,1026900988382969956),(809,954843394345042004),(810,864771401797632064),(814,131951194325124),(817,963850593599782998),(819,1787965337627713540),(820,1035908187637710950),(821,684627416702812184),(822,1008886589873487968),(824,6510256194),(825,3468370720965532000264),(827,3557138452),(829,32040297616812779986280454),(830,3911137627376896696364),(836,55531847458868),(837,14647097636781151133702),(839,463926291318824992),(842,869291495843938396),(845,864775251229179968),(854,35738154827823),(857,118207567093831),(858,127556302217379),(859,118780872923781239220568130),(860,2292174757820923607862940237471776),(862,454900949786730537),(863,6174449709),(864,1026902637650149428),(865,1966243),(868,65289927223913072338960408),(869,552186849679823315194916946052),(870,7084198304777780068393),(872,2271892347914856037619194541916176),(875,7969952762092520382505),(876,15503728815),(877,391835709247488007),(879,35736879570964),(890,32040076422537974687219772),(893,123709890871429),(894,376377902679493479970225168425),(895,16948995686814389966223647953607786500),(896,33854018585800179295141932),(897,954845043612090420),(898,454900950122274857),(899,125901665017873),(900,262472608284849956898157510665),(904,64985740238497216365363295),(911,1751958533525987372),(916,2150183033198864486649485104529412),(922,508929300297359377),(923,1012666085185398941849200246788),(924,454896551270432809),(925,9445602263832338890897),(927,508960090381361177),(933,647239),(939,6107603004),(944,6778486829),(948,3557179437),(951,1013431426019229760),(954,391858250309730311),(955,56631157776466),(957,712789),(959,62127776063527),(961,53332622811168),(962,7584145470),(963,8117549265121833009292),(964,51682885394454),(966,60480052568134),(967,33853834118356693554806844),(968,16107004001),(969,8892344059557907267636),(970,29622114057800030328627237),(972,262470492037476332793191841836),(976,55528894136325),(977,53332153073696),(979,65289927088808932613865604),(980,2150145892881844370974055009206316),(981,88520954478656),(983,77379554463061318557016224),(985,1335446),(986,972865490711019653),(987,53332153090118),(988,2271904730338006202848682145497134),(989,4362469408),(990,2292174759029480501603294006067244),(991,14429765785),(993,2150190453584585897409895756611588),(995,53332622835789),(996,43985028718597),(997,123159530176599),(998,14757823148216879308818),(999,13825794191),(1000,990895282383364229),(1002,454892702644117542),(1004,5387052824447534473268),(1006,1026926273861558336),(1009,43985163067417),(1010,7584096273),(1012,901207),(1013,91811972677640),(1017,38487470710809),(1019,6174548021),(1020,4132530091355212881964),(1022,262472003526792244406432153644),(1023,1564782),(1024,508960088904769553),(1025,72846082639509208333557920),(1027,7584096323),(1028,3959857188),(1030,972895727750684807),(1031,6510215193),(1033,106115691282594),(1034,33551491928950896100589612),(1035,238713322789208069),(1036,22542136057878),(1037,7584129116),(1038,238708374114467845),(1039,1228894),(1040,454892702174330888),(1041,8892267504963391987848),(1042,7674638263316085088398),(1043,12885778485),(1044,4362567712),(1045,794686),(1046,454892702174330905),(1047,1040437078246555688),(1049,7084410007500874743955),(1050,29138736037893),(1051,7583735853),(1052,58280626528322),(1054,712769),(1056,26391030841369),(1057,4362510361),(1059,7584145502),(1064,118761685827731),(1065,8302025731202809495692),(1066,6778798125),(1068,1080991469421314214),(1069,2150168177918171692144604718940204),(1072,2150190453584401461496005454520324),(1073,16106971203),(1074,1153027619291414688),(1075,132506252222626),(1076,127008090284167),(1078,77380144799408473029337248),(1080,9445746396066469306528),(1081,7584129084),(1083,1040422779696635926),(1084,1564766),(1085,1359895),(1086,972865490711134341),(1087,2150185501824428778409541666652164),(1088,7583957039),(1089,53332622925856),(1090,5570469933),(1092,7583932424),(1095,1080990368634101844),(1096,712766),(1097,277330607695589446404865884176),(1099,2150185501824687082370019671310342),(1101,1085494519158849702),(1102,53330877685777),(1103,647176),(1106,6912925721),(1110,6510190624),(1111,14647097636780345917465),(1112,72846082459336082153635976),(1113,56631627399206),(1114,56631627538470),(1115,8855464055267173736489),(1116,382843355748802580),(1118,382835108136362009),(1124,33854018585804027250196524),(1125,50583642480660),(1126,26391030824985),(1127,46731391868947),(1128,548905),(1130,15302434957),(1132,4362469401),(1133,454910296977645593),(1134,770107),(1135,794683),(1136,252569994480491213132006965298),(1137,2150168177918503742550628370685956),(1140,2150170650171030010138756093460486),(1143,382835108136296470),(1145,15301746755),(1146,1026937270857007164),(1148,32038895677780574549164076),(1149,8855446067812605755552),(1150,401455),(1153,6778396717),(1154,6510313497),(1156,53330877554705),(1157,262472608247911428357827690528),(1159,14647106646730057334788),(1161,981902380739707084),(1162,8560320682272401825812),(1167,9445818456959444811921),(1169,68010194893611054184792209),(1171,59380540940324),(1172,6778527789),(1173,59380540940356),(1176,876638),(1177,1013427024415498373),(1183,427888698072670233),(1184,1548380),(1185,33853686508386851798302724),(1188,2271899778577775274351287710793772),(1190,118210252030087),(1191,14647012049694654349316),(1193,7583998029),(1195,15034212557),(1198,62129185620016),(1199,11953940565910712549380),(1200,1085473625552068770),(1202,122060220317767),(1206,1153054008711544977),(1207,8117490733720645304465),(1209,436893149622231072),(1210,6778798157),(1212,56631426146372),(1213,655427),(1214,6778740821),(1217,7248289845),(1218,247613397882129379983378923524),(1219,62129789771824),(1222,3911124121526621863942),(1223,8486515702584237539465),(1224,1044961020786016365),(1227,62128917299232),(1228,7584096281),(1229,1035946126090641542),(1230,1035946675980648582),(1231,269902968825057839341090422788),(1233,7674638263316085088392),(1234,6913007703),(1237,720660063086321797),(1239,2271892347914966736099684710367248),(1242,6912958551),(1245,55531511914516),(1246,508942496182009901),(1251,548914),(1252,7248584771),(1254,126457663250599),(1255,84122639843412),(1257,277331515939669825596911108140),(1259,14429962393),(1260,66498889919009148279898245),(1261,118761685901462),(1262,35738288988177),(1265,72846340682231216505757705),(1269,131957436039345),(1270,972894628239057032),(1273,869299194305052825),(1274,972895727280791687),(1275,62129789739056),(1277,8892253978219376681096),(1280,463926292661051433),(1281,6510272559),(1284,14905478176593689354272),(1285,123160269398222),(1286,12953419926),(1287,53332153065540),(1288,6510256188),(1292,6510329873),(1293,5839142937),(1294,1013431976379072665),(1297,122060287959187),(1298,454892702778335252),(1301,8117540287062320873620),(1302,7584202829),(1304,55531914567716),(1306,262472305979671137239970709570),(1307,4362567705),(1308,869299194305052817),(1311,2150158273189152981948456065581074),(1312,7584186447),(1313,7382769751),(1314,5839142991),(1319,6510272574),(1320,26391030702085),(1323,963883583310864535),(1324,252559716803036370987714134020),(1326,454892702644117512),(1328,262471398731606831842753298436),(1329,972865490711109768),(1330,5608467797629437747233),(1333,77380144799408472895103136),(1336,292763115857453076),(1338,8301994206003068993669),(1343,6308732987),(1346,12684107808),(1347,14610298739071461736514),(1349,1783483730917580844),(1350,32039855025575894637199399),(1351,1335383),(1353,13429734148748914294845),(1356,385063),(1359,56631627382820),(1361,1008890439170834528),(1365,15089819494548301324294),(1366,1556503),(1367,7583809583),(1368,51132458631176),(1371,1819516378978721845),(1372,4362567727),(1376,876631),(1383,7584186415),(1385,1044962114592628775),(1388,262471398990104467996261335084),(1391,1013430327178879126),(1397,8412201745201760739369),(1398,1359966),(1399,106114416165026),(1400,31133308248328310979305516),(1401,122105677222655503794348064),(1402,56629412298759),(1403,26391030841351),(1404,122060220833945),(1405,35735805788177),(1408,116562259910788),(1410,8214613602077204696530230297436181),(1412,22542136057876),(1413,32989308690452),(1414,88859811116179601865359365),(1415,8117526762517664243845),(1416,127004733792278),(1417,125358352932996),(1420,292763115857379348),(1423,88512363937800),(1424,360325355799781397),(1427,770095),(1428,35735805804561),(1431,3099161102320341663748),(1435,277330607695589446404731625488),(1437,77378373754329416970027168),(1443,7382745135),(1444,544758907138869153593524551812),(1445,15089733919008555704326),(1446,499956188990464050),(1447,463918594938707993),(1448,7584145495),(1452,277330607474187983474303238160),(1454,1013431976379195590),(1457,262470492037476332790977060868),(1459,105562780213273),(1461,59380540940373),(1463,925743),(1464,1035947775090065607),(1466,17593863946245),(1467,262472003526792244406902038574),(1469,3800484196624749502471),(1470,118207835963539),(1474,15503581334),(1475,9445746381771072979106),(1476,1573027),(1477,117108927635517),(1478,97927160843884165482463281),(1479,269902968640626434002379194434),(1480,515045322516465976012119834758),(1481,2150170653798176453410861072367660),(1482,50583239565331),(1483,53331011706888),(1484,8486515704233505497222),(1485,1335319),(1486,2292187139941325809354706210111532),(1489,7248552027),(1495,7584096288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd2050c77b0cc5 0x170c2b7856d16ee 0x132c1e140b38b82 0x214c32a412b8992) (w 0x22e41fe83d705da 0x2fc1b980df0206 0x48c2d5839d0ca6 0x16ac580410386ae)) (q (w 0x171c0d1889b0f5e 0x1a445c481d708e6 0xd4c0d9865d0206 0x1fcc1bc8b5c8207) (w 0x141ab836b0256 0x40c29581d70a62 0x2a1a0ecc65d06a6 0xe141cd89af04da))) (q (q (w 0xf1428f83a307c2 0x1ec0ec865306e6 0x14ac00281d70cd2 0x58432e81030a62) (w 0xd4c1ab83490c9a 0xb8432e4103899e 0xdd41a98b8908de 0x198a081c10306ee)) (q (w 0x40e1a98103151e 0xe8a0ecc4610099 0x843f9800513c6 0x1974292890906f2) (w 0xd4c0d9804306ae 0x224a021c1030cda 0x202412a8705048e 0x6f435e88cd0a12)))) (q (q (q (w 0x14bc002804d1212 0x19340b0865d0086 0x40c336865106ae 0x8bc0cc8b908087) (w 0xab41d883db06a6 0x191444142098cba 0xa4c3068615045f 0x63c3478b8b0666)) (q (w 0x93c1048654849f 0xd4c1a4864d02c2 0x154454f824506ee 0x13dc4bc8b131256) (w 0xd5c484802106ea 0x40c33686510cd2 0x10c33481d9000a 0x1944081866d06ae))) (q (q (w 0x2e2429786b48087 0x11c406641d983ae 0x198c0218691019b 0x82021c37706a6) (w 0xbb41ba889d03e6 0x1af40ca843b139e 0x76400281030cda 0x16bc1ab86510cba)) (q (w 0xd4c5c4869106ee 0x12fc5ba88e283b3 0x7ce0c1810d096e 0xf1450783490c9a) (w 0x40c33681d906ae 0x12a021c04306ea 0x19543488195017e 0xbb417b80d301be))))) (q (q (q (q (w 0x12541ce8a110896 0x40c33683570ca6 0x10c2d583530086 0x12e4cf8b6a8087) (w 0x1c0a05fc4730f4d 0x8d40a841018202 0x5460c982428207 0xdb20ecc1931355)) (q (w 0x109432040ff81fe 0x8d621188228413 0x274a121c1990531 0x14fc3dc424f8a7a) (w 0x98629e894884a7 0x30a135c495135d 0x152c5c640c3870e 0xa6e27b8b7a8533))) (q (q (w 0x1b5a14ec3ab0ba5 0xa7c00242e18a52 0xa861508004853f 0x120e5c1cb0009) (w 0xaa40024297852e 0xaae15580048553 0x12185c5310009 0x14bc002432d8a5a)) (q (w 0xab615680048677 0x12045c08b0009 0x21c00240898112 0x2060408004810f) (w 0x120e8c1d10009 0x7a4002420f841e 0x7be0f7800483d3 0x120e7c1cf0009)))) (q (q (q (w 0x7b400241d383a6 0x84e109800483db 0x12108c2110009 0x8540024217842e) (w 0x7de0fc81f6800b 0x14e210ac1f90569 0x7e404742b583f2 0x7e629e8440811f)) (q (w 0x19521a0c4730d91 0x19b429983538f26 0x4c40be81830302 0x19ac235807b020a) (w 0xd9e1aa865d0f4e 0x4c4042817d06a5 0x19ac23c807b11de 0x194c32e81050b8a))) (q (q (w 0x19ac03d867286a7 0x11b4256839d0d96 0xd9c227835506a6 0x16ac32e830b0ca6) (w 0xbec05685b686a7 0xdae0f7852486cf 0x193441c88670cd9 0x194a1b6c65d0692)) (q (w 0xc6432a836d0b56 0xff41b6865486e3 0x28745ae866b0ca6 0x12b41a9839d06aa) (w 0xdc441585c30cda 0x85e155821686a7 0x82a1b6c10707fd 0x15bc15343718086)))))) (q (q (q (q (q (w 0xdce0f68654854f 0x6cc0eb833b0425 0x1f0a1bac1230362 0x266c33188b50a8a) (w 0x6fc49388090aa6 0x143c3268349037a 0xdde2d5865109ee 0x290c2df87110cc5)) (q (w 0xe1e1aa85210ac2 0x19a44d2899b0cc5 0xe6419d83868733 0xaac1ba43878cba) (w 0x82c33643759712 0x10c32e8375070e 0x3360668662870f 0xae40168775165d))) (q (q (w 0x1ce435e82cd0b4e 0x10ec1ccc123037a 0xdde1bb83868737 0x16d42a884e704a5) (w 0x16cc1c48a448743 0x290c14e83a11192 0x202417d83771406 0xd241b8866d0736)) (q (w 0x6f406681610c9a 0x16bc1c385ab0ca2 0x3342d88652819b 0x244a14ec39d0ca2) (w 0xa7424a866d0682 0xefc1d980cd0ca6 0x48c01d8b890772 0x14ac4c885b4853b)))) (q (q (q (w 0x198c1a981b103ae 0x10c32e84950ef6 0x194406686530246 0x15642c785948683) (w 0x68c2e3850d0a46 0x75c5c4852b08ce 0xd4c23981b10366 0xd04336877b0cc6)) (q (w 0x48c021865d0ca2 0x5b20ebc0cd0ca6 0x6f4329816d86be 0x75e06681d7053a) (w 0x83450882c51375 0x8361a98651092a 0xa7406686530142 0xa7632e81d706ea))) (q (q (w 0xa7433680bf1225 0xdd41d983bf0772 0x2fe32e80cd03ae 0x2e6c47740cd8dfa) (w 0x19441a980bf0cd6 0x192428640cd819a 0x4ac48f808c83af 0xaac33680050b8e)) (q (w 0x16d432a848b092a 0x15640d980df122a 0xd4c0d8850d0a8e 0x1974066830b0086) (w 0x1782046c0bf0cd6 0x37c1af8b6b07f6 0x14041fd82b2819b 0x16da095c0df0812))))) (q (q (q (q (w 0x141428185b50f2a 0x19ac095c4ff0256 0x2360468651017e 0x2974404804f10fd) (w 0x1ec0de882d04aa 0x6ce2d586508363 0x19ac326834916c5 0x25cc1d2429d817e)) (q (w 0xb14117829d0806 0x19ac09981310126 0x18c2049c1c3017e 0xb141ff822f015e) (w 0x19ac326834901aa 0x41c335422f817e 0x19341a48709017e 0xa72159c0bf0cd6))) (q (q (w 0x4b415984d9091e 0x2bc159c0bf0cd6 0x24e04981c3045e 0xb342d285b30a09) (w 0x3541fa41c38596 0x137426d84ad0386 0x22b4049864d0692 0x4c2117c0bf0cd6)) (q (w 0x36c06a83ff053a 0x123c0e18631053b 0x22b4049864d0692 0x8bc20180bf0cd6) (w 0x2fc14e866a8127 0x70e32683490c62 0x70c09987a10565 0x100c04984d90962)))) (q (q (q (w 0x2fc33588ad045e 0x24e04686530366 0x8141008903166d 0x19ac0c180928387) (w 0x28dc3354093817e 0xb32117c2f7017e 0x34c2008077044a 0x15e422685a10042)) (q (w 0x122c2a382ab0676 0x171c2dc85b70dae 0x194432e822f0caa 0x19b4021846f0b56) (w 0x19ac04686530126 0x1c041d24043817e 0x10042df85c300ee 0x15e427a84ad0042))) (q (q (w 0xbcc252819d09da 0x19ac0b0804305f6 0x197411786550b8e 0x19b405f846f0a1e) (w 0x10e04686530126 0x8423581050391 0x15e440184f516e2 0x10c252819d10e2)) (q (w 0x11bc11786550b8e 0x23432980930cda 0x10e05f866b0cba 0x93c44b810f0ff1) (w 0xadc55c8a450ffa 0xb3412283d10b4e 0xbdc3fb89830592 0x19ac0b0864d0692))))))) (q (q (q (q (q (q (w 0x2360218663017e 0x167c2ce830b0abd 0x82405c8271012e 0x8411a82ab084a) (w 0x5f40bf806700f6 0x171c086812d025e 0x198c32e808d0caa 0x23605f866b0086)) (q (w 0x168c1bd897511c5 0x247c25684570b1a 0x43425f81c90042 0x19ac32e864d0692) (w 0x19440218663017e 0x23432e85c701b6 0x24e2d580bf0cd6 0xf440a980b304b1))) (q (q (w 0x2ce17b85b90b6e 0x2c1405989290365 0xbdc2dc85b707a2 0xd2404680930caa) (w 0x19ac267843b0c9a 0x12940218663017e 0x7cc0c180ae811b 0x19341a484b50716)) (q (w 0x2fc335808d0cda 0x282046c0430cc6 0x10e04686530086 0xd52046c1ad08d9) (w 0x4c4082808d0f66 0x2d62046c0bf0cd6 0x24a446c809391fa 0x19ac0b0864d01ce)))) (q (q (q (w 0x10c1ce8651017e 0x19ac046807b00ee 0xd1a059c655017e 0xab402180b30b8e) (w 0x23403d80770042 0x23632e80bf0cd6 0x5fc010830712d9 0x10c05f866b0cba)) (q (w 0x8632e85c7011a 0x195404680bf14c9 0x241433540218042 0x8433687d9017e) (w 0x23605080218086 0x23432980430b5d 0xab40cd88b0811b 0x9c16540a1812a))) (q (q (w 0x82013c0db025e 0xd601a80218c06 0x12a010c0890041 0x83c16c404b86fa) (w 0x204c03183948167 0x15405a406386d6 0x152c21640558172 0x192c305849b0522)) (q (w 0x50a087c6090bb2 0x22453a415381da 0x51c08c808c82c3 0x4540a9411994c6) (w 0x46402b808c82a7 0x15c4998a7480af 0x11d40a98891061e 0xdc11540578346))))) (q (q (q (q (w 0x82c07b83ef0292 0x2c320a4c4750346 0x2c42093c001024e 0x16a20d6c2d3020a) (w 0x9c08841b38866 0x2c9c302810d0f12 0x131446e8931106e 0x49c0f781ac804f)) (q (w 0x17ec01386a50222 0x2c9c41b830f0c0a 0x24c43bd8891108e 0x21da013c4c511ba) (w 0x2320d6c1ef10f6 0x6b208cc11900b2 0x49c08841f3898a 0x2c9c41b86050bf6))) (q (q (w 0x49e26288dd1262 0x44400080731619 0x49c0f940018bf6 0x90c0ad41278ef6) (w 0x1b0c02b875d0b92 0xc6438d877b0e8e 0x49c2be84c50b86 0x71a013cb51004e)) (q (w 0xadc40482c90056 0xae2f8822705e6 0x23202bc1d30425 0x1524170412781d2) (w 0x82618c825882b7 0x211c51682370c8d 0x2532107c5630f0a 0xbd44de422583da)))) (q (q (q (w 0x50c4fa81268457 0x1c6a093c11d028e 0x13c52c4017802e 0x1e8409782b910c2) (w 0x20b403d81bd144a 0x161402987e2809f 0x1694430850514b2 0x36c06a882d00f6)) (q (w 0x6f44668283009e 0xc3c17e85c2845f 0x22241a18a410942 0x1ce417685c90a92) (w 0xa2c38b8199045e 0x1ec12a88cd04e6 0x1cd4341875f0e56 0xb2a117c1bd0ec6))) (q (q (w 0x1b5a11ac0d50572 0x53c068424585ee 0x53e044853a81a3 0xb3a12ac3f71399) (w 0x11aa07cc0f903a2 0x7bc010405b80b6 0xb5c13481f68507 0x1b420fbc11f0c06)) (q (w 0x8cc3c24269878e 0x13142ef42338ac6 0x26d41e483af0bfe 0x1d7c39583810517) (w 0x1314088429d8186 0xe041e489b50c62 0x4463af872b0186 0x8140f082810f31)))))) (q (q (q (q (q (w 0x1cc4048201074a 0x1d7c30986390376 0x26d41e481110e56 0xec14e80c30702) (w 0x1d72088c83d0e2e 0x1c5a140c11103e6 0x232214ec03b107a 0x116c2b283e9004e)) (q (w 0x2c9c2df829d0f12 0x44414084c511ba 0x446448830f155a 0x1f52140c2090e2d) (w 0xa7613c898704ba 0x1492159c2f31615 0x1702164c1ef065a 0xffa165c3170ade))) (q (q (w 0x14645c942e18c7e 0x20542e0878d0b7e 0x704282431789ee 0x7a457741c18aa6) (w 0x288a111c22305fe 0x84046885104aa 0x8602c8089027a 0x5400f801b0085)) (q (w 0x9560ce8b3a827b 0x7c00d80150119 0x46200dca6b002b 0x11d40d1815302c2) (w 0x21b41f8801a803f 0xfe4471401b88de 0x4663bb85a70866 0x21b4438809f0029)))) (q (q (q (w 0x224021409f8346 0x176c579404380b2 0x48416c40598c2e 0x22c4d1415383da) (w 0xd06088874e85ff 0x9606c84430049 0xbaa1a3c47f0b51 0x15405b8099014a)) (q (w 0x108420e82ea8133 0x1c430b40998132 0xccc099812d050e 0x4c2143c181065e) (w 0x36c302861707fe 0xc4418a863701aa 0xb3a143c181050e 0x1e440fe41018202))) (q (q (w 0xbe56c802e83fb 0x260a175c1950f69 0x28e2188c2b3049e 0xa5c5c343498552) (w 0x9c214bc19d068a 0x1f3c29185250726 0xd160f787be84e3 0xcba020c0410d2d)) (q (w 0xa1e17b8181050e 0x25ba0f1c1e315ed 0xdfc1d243538326 0x18121aac40500da) (w 0x6bc5ca85d509d2 0xdd613988fa86e3 0x1f8c2c582b515a5 0xa3420a87071082))))) (q (q (q (q (w 0x4a6456812886ef 0x2a341bdc4af0c69 0x93a1bfc4110efe 0xe1e2dc85b70932) (w 0x91e2dc82470b69 0xe2638c803b0d45 0xcca12bc2570251 0x2d8a1c9c27f05f2)) (q (w 0xf6440c80af115a 0x60c03d881d0306 0x32603b80c8815f 0xe5604080870cb9) (w 0x2c64096810700b1 0x4b4099810b00e2 0x4c00c808c80b3 0x74c10c4013803a))) (q (q (w 0x761ff83a28033 0x41e10f82610ba1 0x35408581b11309 0x1ec584806f0262) (w 0x2fe07d80be8737 0x4c406a810b0249 0x199a07dc1830266 0xa4c57d8b2901b6)) (q (w 0x18dc545871f0c16 0xbdc19783150666 0x3140a641258302 0x2ebc338874c818b) (w 0x12e1c2804a829b 0x26640a6c0090299 0x100c1cf83388527 0x1cf40fe431589b6)))) (q (q (q (w 0x5360a682930e9a 0xb7c07483730f7d 0x9aa0fec1930116 0x136c26c84130806) (w 0x5342be84bb1262 0x1d2418642938012 0xd240ab813e8673 0x1c4c2e1830f023a)) (q (w 0x64c15680b90672 0x1004209867f0116 0xa4c34e84bb09b6 0xc520a6c14d0012) (w 0x1c403584bb1262 0x55e06f84930266 0x1da2149c7230671 0x3ec09483ff0572))) (q (q (w 0x170c247825f0c62 0x1c8c3a488df0b7e 0x136c20184d90f06 0x3ee0a681570976) (w 0x3cc4c680470419 0x11e00980d301d2 0x1f20a6c18901f5 0x7f203ec0fb09a6)) (q (w 0x61c08e867903b2 0x1c84045819e82af 0xaac34a408b84a2 0x135c208808b02ae) (w 0x113c11b80470976 0x3ec03e84e702fa 0xd242f14047829a 0x1f64a086970066)))))))) (q (q (q (q (q (q (q (w 0x3ec0a68047092a 0x170a023c0fb0306 0xbfa045c30f09a6 0x61c26b867f0802) (w 0x1c4c409829f0976 0x47416b808b0312 0x3ec34e801302fa 0x11e07d8183008e)) (q (w 0x22e02388d10ce1 0x3ee40a8b470f31 0x5362b28739049d 0x27da0abc9d70d39) (w 0x55a0c3c56b04f2 0x13820abc749015e 0x6ec130862106d2 0x8c440487390cb2))) (q (q (w 0x87c15b85d105e6 0x55a0cfc48f092e 0x22c02388d1061e 0x3140bd41579056) (w 0xe340bb8624818b 0x160e9800482f7 0x7f620e84210029 0x2f2106c4950d39)) (q (w 0xe1421440bd85f6 0x164410b421f86fa 0x21c18080b903d2 0x6641218b0f012a) (w 0xb62043c0130556 0x27ac02b409583da 0x180c291838f011a 0x15e0f7836b03ea)))) (q (q (q (w 0x2e630181ef131d 0x15a0ccc3610f91 0x15ac5ce4057865a 0xbfe009886683db) (w 0xc5600981ef15dd 0x4c432829f1025 0x11cc2e3809e853f 0xbcc17d8604813f)) (q (w 0xd8644982028673 0x16d4217835904c1 0x2e21b4c4470896 0x2e62378395023e) (w 0xc0a11cc0130471 0x4c18043038026 0xdae009873a8603 0x204a1b9c01312c1))) (q (q (w 0x4c5a4437d8026 0x90e0098242871b 0x522031c01300c5 0x4c14b41498026) (w 0x9560098254852f 0x6a009c0130445 0x10a111c5c7033a 0x3a4021439581da)) (q (w 0x80a074c1470286 0xa5a0f0c1e111fa 0x186a14bc19d053e 0x73c10c850d07a6) (w 0x73e11482a10ab6 0x148c114857700c5 0x18e19681ef10b2 0x8a630284c50001))))) (q (q (q (q (w 0xa7e0f7832d0a45 0xb62150c2af0679 0x3b405f439f83de 0x161858004817f) (w 0x27b4076c1150085 0x11d40cb811581d2 0x209402a80a68743 0x5742a7824b012e)) (q (w 0x63c3d1405582ca 0x7a416a40978822 0x1f0a0aec301014f 0x5f441441bf837e) (w 0xe9e029895e8497 0x125c2478a410c59 0xbcc40d85490c0e 0x15a425c85be8757))) (q (q (w 0x1d4c0318750875b 0x12ec57643b18e2a 0x90c128880e8767 0x9464cc87210b92) (w 0x139202bc05700c5 0x12e43148063879a 0x25c4cb8a090d72 0x63c40384110e7e)) (q (w 0x25c39e830c812f 0xe9204bc2510f22 0x9420c7c38500d6 0x25c3c88863061a) (w 0x5fc2e581c8812f 0xce4121868300ee 0x17244398549159e 0x1cac3af80570eb6)))) (q (q (q (w 0x253c30242518ec6 0xbbc13e80db01aa 0x20a43dd80590456 0x1c5c395875f0632) (w 0x92404b876304a2 0x25c3ae82510e2e 0x83e49f820e80b3 0x1cac3c2884716a2)) (q (w 0x16604b80590ec6 0x7bc34b803305a9 0x1a941868059012f 0x16435086a70012) (w 0x1f9446f82408457 0x220418685630d4e 0x1a9c35084110456 0x16602c80090d56))) (q (q (w 0x1643c888d1015d 0x42c2b4817a815f 0x113c0b9c1730736 0x4c43af8b0901be) (w 0x6ca0bdc8d100f6 0x29640d583af0586 0x1d3c19f80690226 0x4c406a81b102f6)) (q (w 0x2224468806f1612 0x802034c75f00f6 0xb1431085db074e 0x234427485b90c0e) (w 0x5ee2d5875a8227 0xc9c55741ab845e 0x6ac3a141b384f2 0x1a63b18069117a)))))) (q (q (q (q (q (w 0x87c51a835d0fc5 0x37c06a811308fa 0x1ec468806f1612 0x159c3c2884702de) (w 0x20dc44481b300d2 0x1ec05787630ebe 0x22c34e406980b2 0x81c3e383c0815f)) (q (w 0x20dc1d684bb11be 0x61c20886a711a2 0x1a435580590d42 0x1a62d586a280b3) (w 0x5be515833705a9 0x3c451583090629 0x1c6a0c3c869094a 0xde423540418082))) (q (q (w 0x4b41b686048357 0x29a096c2b30266 0x12945158301066e 0x29e2378297033a) (w 0x2dbc41b812d01a6 0x1ccc02b88f2840f 0x16142db4207840e 0xbdc199828712f6)) (q (w 0x262103c207002e 0x3c415480b9045a 0x29e23780a70d0e 0x20611680810131) (w 0x5fc053846f030d 0x604103817d002e 0x8842df4099840e 0xa642c086090e96)))) (q (q (q (w 0x39c55c85b90c42 0xbdc55b898302b2 0xe0c09640a7906e 0x15241798acf0c0a) (w 0x10ec05383b110e6 0x29e04c88370e4e 0xd2405cc4c110f1 0x2b3c0bf8681021e)) (q (w 0x152440d82ed05e6 0x10ec38a83b110e6 0x2640538181106e 0x253c19c4099899e) (w 0x3543a3805711ea 0x2dbc09680df01b6 0x20dc02c80990082 0x61e0d78722814f))) (q (q (w 0x2640c38287014d 0xb4401740a780b2 0xacc015860d0522 0xae41b80df04ce) (w 0xbcc08780b90679 0x1d1447a881b05da 0x1d1c33f80570552 0x1040bf8b6f0056)) (q (w 0x29c04c818702fa 0x60441b8059099e 0xcb41fe402b814e 0x11413387150ea2) (w 0x26401587530e82 0x6ac3f9402b80b2 0x1294017c44d06ae 0x37c0b9409988de))))) (q (q (q (q (w 0x1ec4688b090262 0x8041618346814f 0x190c4af80530936 0x181c30f81a90baa) (w 0x35403d88d10c0a 0xc6c0b482e48173 0x43e17982b711ba 0x222441b80b90225)) (q (w 0x1f8a05cc0d500f6 0x20b452e80530b06 0xebc26085bf0172 0x181430485d506aa) (w 0x20d409780d5021e 0x20dc44488bd02d6 0x234402c84cf0366 0x205c33340b980f6))) (q (q (w 0x5a608586050cf6 0x8dc01580b9014d 0x211c10787848057 0xac02c84cf10c6) (w 0x17ec58685d48057 0xae013802a814f 0x1ca4318890f0745 0x21a4078816e8173)) (q (w 0x3c60ce846f094a 0x1dac078812b0e99 0x1dc40f78057052e 0x15c421872080af) (w 0x4ba02bc02b00b2 0x1ec58480f182d6 0xbb435e876a8257 0x113451583570b56)))) (q (q (q (w 0x1d3423784a5033a 0x5be09580d301be 0x11342a6836f0ed5 0x11bc2528099048a) (w 0x1b7c06980df0e9a 0x16402b816f0e42 0x7cc3b840578056 0x5be01580570eb2)) (q (w 0x130c22983c90c61 0x29c30284bf164e 0xacc05e812f0212 0x1cf43b9807b0db6) (w 0xb0c0ef88e88213 0x130c4668203058a 0x35403d8b2711fa 0xf445828658825f))) (q (q (w 0x44c11485d10462 0x4bc06a80db00f6 0x20243fe894282e7 0x5cc0de81b106ca) (w 0x36c03d812f06ce 0x1dec267810901aa 0x1d640b7873d0ee6 0x15e015805900ae)) (q (w 0x1532078c0f10265 0x248c5cc899d01fe 0x20623784a50102 0x16dc24c831d03f1) (w 0x3fe2dc83870eae 0xcd4263849906d1 0xbb41a4830f0b86 0x2043a680cd01fe))))))) (q (q (q (q (q (q (w 0x1dc34681a50552 0x1cf4159867701e2 0xd1c51a40818a1e 0x13dc54f89790586) (w 0x16e42db876b07a2 0x28ac1ab82ed0b56 0x11bc0ce84a5089a 0x20406980df0e9a)) (q (w 0x2063b9873d099e 0x1d6404081250e41 0xac3b9873d00b2 0x96c2e0408180ae) (w 0xf2433b88150f32 0xacc1c080c3136a 0x13a42dd8316819b 0x1cdc51a80b90b4e))) (q (q (w 0x18c41d780db05c2 0x30c4da83c9019a 0x1dec05cc63f0702 0x1cf402c84cf0102) (w 0x20602b802b0ee6 0x47c01e8b990f0d 0xbc226854d0242 0x674069850f08de)) (q (w 0x4ac06f874d094a 0xbc05c8758805f 0x1cf4267812b01be 0xb2c127402f8ee6) (w 0x260c02785b907a2 0xbdc39e8a710566 0x36c319404f8ee6 0xbc39082f7009e)))) (q (q (q (w 0x1cf43b980570102 0xb52015c0590056 0xac35280c103de 0x13e01386aa805f) (w 0x19f202bc0090411 0x211c3c28a2d106e 0x1aac2b186a70012 0xbe01780818056)) (q (w 0x1aac237815b00d1 0x7b4465879880d3 0x182406385bf0ad2 0xadc47040c18566) (w 0x3362e181f9098e 0xc6c33e81ed0b7d 0x16dc3ab843f019a 0x16a2066c8370b72))) (q (q (w 0x1a2c0d483550f52 0x33417983390582 0x254c41b8b6f0182 0x1a434e80c184ce) (w 0x1aac00480590d3e 0x13c015802f0d4e 0x1d4a015c0810056 0x1d02017c75d008e)) (q (w 0xd2027c743008e 0xaac10b821303ea 0x5201ac1ef0676 0x150457540598992) (w 0x1bc37f40698a7a 0x8d4416807b11a2 0x20d44a1406f837a 0xd7412f82528103))))) (q (q (q (q (w 0xe2c2df85c3091e 0x33625d8905101e 0x1d8207fca3f0575 0x15f4066410985f6) (w 0xd4030870e8243 0x18609087330e4e 0x1d743a780350501 0x18601580610e56)) (q (w 0x48647e8a990405 0x1d0a066c8d10199 0x9240e1412582f6 0x6f4037880902fe) (w 0x33407880df024a 0x15f4030807b046e 0x5d438a40618056 0x2da066c02b0afa))) (q (q (w 0x1094156819b04e2 0x149c03380770cf2 0x4ca092c33b105e 0x37c092853302d6) (w 0xbfc38d80170e26 0x210c030802b019a 0x41458f801a824b 0x1ec00b80990b8e)) (q (w 0xa540298202802f 0x1834053807512be 0x89c30281690c46 0x6e03d88d10c12) (w 0xbcc15b831b05c9 0xc040af814b0036 0x1d14245852b0aea 0x4841b3857d0226)))) (q (q (q (w 0x1c4c06a80db01a6 0x1ec07880df0e8e 0x20240bf81c28037 0x67400d81bd00de) (w 0x34c06f80170e26 0xac2be80cd01e2 0x8dc092807b00c2 0x2974194806e802f)) (q (w 0x16e41e88313049e 0x5c17b898304b2 0x234403d83670242 0x5e015857d024a) (w 0xd3c08684c50101 0x2e3c274401b9436 0x6c00b40538ba2 0x3ea00bc02b0afa))) (q (q (w 0x60c25d83d9115a 0xacc11b801b891a 0x792030c0170cee 0x1c1a8851b054e) (w 0xacc33b8061069a 0x2c82003c017046e 0x18620588ad072e 0x13a424780ff020d)) (q (w 0x1be15b88090ba2 0x87c31887290039 0x123408486bf091e 0x18406a80db01be) (w 0x123411b806f0036 0x7603080d501be 0xd4428d81dd0765 0x5c003801d069a)))))) (q (q (q (q (q (w 0xcd2003c02b0afa 0xcf427b8975061e 0x17cc1768235038e 0x181c302803f0bb6) (w 0x1c403586770566 0x5f4096403f81e2 0xfe2038677007e 0x7241e4835d0831)) (q (w 0x176c3338385031e 0x101c30386050c7a 0x1914263805280c3 0x5ea029c2f311ba) (w 0x13c02980610212 0xfc06f80db01aa 0x15f411b80070e56 0xbfc01582ab002e))) (q (q (w 0x1c3c00d40078056 0x6e33b82b30e3a 0x25d400a847b062d 0x2340e380a509ee) (w 0x2ec11a89fb016e 0xffc15684250142 0x1c40be8b670be6 0x3c4096860500ce)) (q (w 0x19dc00d8717080e 0x6e387871d0566 0x14c38c810900c1 0x35400e87130b56) (w 0x1c3c00d80df01b6 0xac2be80070e3a 0xa6c4af4007802e 0x18842ed83ff070a)))) (q (q (q (w 0xe144af401b8c0a 0x181a00ec6210bb6 0x210c003401b8036 0x4ac003c017114a) (w 0x78446f801a807f 0x13e468823700f6 0x16a2030c7c306c1 0x145428985bf0f9a)) (q (w 0x3430682950406 0xadc06f838502ee 0x3540f0823700c2 0x1ae468807b01b6) (w 0x173c308829503c5 0x1ce44af861d0c46 0x1ac3f184d514fe 0x13c0c68061056e))) (q (q (w 0x78406a80db01be 0x13e468823700f6 0x23742e087cd1699 0xadc1c2800d0636) (w 0x23745a580c6801b 0x1f8c3f983c70216 0x37c098801b001a 0x1ec0f080d501b6)) (q (w 0x72006c8d1046e 0x23443e18607105a 0x35406d80df00f6 0x1f8c13487f28037) (w 0x237403584c1098e 0x15f4027800d02fe 0x78446882370036 0x14541a5400d80f6))))) (q (q (q (q (w 0x249c5a5862312be 0x6dc056860f0402 0x234406d80df001a 0xbbc51b400d80f6) (w 0x6dc13f88cc803b 0x8dc006801d0036 0xac01f807b03c2 0x2e2006c007002e)) (q (w 0xf1c08c877b096a 0x1f8c0ed88d1169e 0x1c00683810a2e 0x88c3504007802e) (w 0xac01a8696801b 0x5e003869f0d4a 0x15a00dc0090619 0x1a9200bc017000e))) (q (q (w 0x5c41e8007012e 0x76111802a802f 0x16fc094819100f9 0x237c41584bb063a) (w 0x5c00386a70012 0x1c34b802b039a 0x1e6426980e6806b 0xfe246848f10b6)) (q (w 0x10ec18c80530669 0x16e41e886a70012 0x28c2027c98305ee 0x7ac27b835f026a) (w 0x13c34e875715e2 0x16e44c183d1007e 0x15f401a82cb05ee 0x5c35380090056)))) (q (q (q (w 0x47c5064035800e 0x18627b81c080a7 0x74c10c803703ad 0x23403086a30616) (w 0xbec019822500a6 0x5c01586970556 0xd411d80070d3e 0xa2a01ac035050a)) (q (w 0x1a9c00480378186 0x1c00b80350702 0xd644287b6802f 0x1ae00385ab015d) (w 0x1b42f281210bb1 0xae40168b2f01ca 0x202416382cd0d7a 0x2a643ea402d837a))) (q (q (w 0x2864449406f91fa 0x89c2fc84bb043a 0x1a8c0de880900de 0x1a9c015857d00d6) (w 0x93a035c007002e 0x2ae40168313092e 0xbdc3c789830b72 0x15f4057843b00d6)) (q (w 0x5c35380090056 0x1174242406b800e 0x77420f86191136 0x13e40818203002a) (w 0x95413982af06e6 0x14ac0ce80330aea 0x1a9400b86a308ce 0x1ac350802b0b8e))))))))) (q (q (q (q (q (q (q (q (w 0x5b434e4071800e 0x5c03881bd003a 0x76003806b0d42 0xbdc035c3190f1d) (w 0xac2be801d0d2e 0x7600386a70012 0x1f52038c19f09d1 0x93c2d18437037e)) (q (w 0x18b40c885b50906 0x16fc1c581671126 0x12ec0948a190c0e 0x123403884071056) (w 0x1a9c004802b0afa 0x1c34f801d002e 0x1a7c015843b001a 0xe2006c0070d2e))) (q (q (w 0x41404680cb0296 0x253405d84310916 0x7743e1837105b6 0x80c34581bb057e) (w 0x13e413981e3040a 0x181417683f30686 0x24015857d070e 0x7450080330d4e)) (q (w 0x98201cc007002e 0x237424c8491098e 0x101c01c84e90ba2 0x2804350819d0b8e) (w 0x1a5c006869d015e 0x5c004802b0afa 0x36003869f003a 0x1a7450087570155)))) (q (q (q (w 0x16e41e8803f009e 0x3417b82cb1306 0x1a9c004802b0afa 0x1c34f801d002e) (w 0x29841db81e6801b 0x17742aa85fd018e 0xae435f85b70bb6 0x14dc17d806d00e6)) (q (w 0x86c05e83670aca 0x1c3538009001a 0x5ac22d400d802e 0x1c448588c90e96) (w 0x2450184b51486 0x4302401d8ef6 0x2244262831d0636 0x5c00680070d4e))) (q (q (w 0x1b403980b08073 0x86c1b385370572 0x5c00480390ed2 0x1c43034039800e) (w 0x1e6201fc77b1406 0xa4083807903c2 0x202418b404f8792 0x18b401f804f037a)) (q (w 0x1dec4da80c30792 0x1e4014403f8702 0xfc0308367006a 0x1dec4da80c30792) (w 0x3401c80298702 0x1c00486a7002e 0x1342003c02b0afa 0x1544495400d8302))))) (q (q (q (q (w 0x19f44234017872e 0x1e14516883710c6 0x1c52015c57d0ac6 0xa741d54039808a) (w 0xc4201fc83710e6 0xbac04640458cee 0x3a408b811b0086 0x48c004806a809f)) (q (w 0x18617b8755000e 0x18438a801f0071 0x15a030c0070682 0x1a02bc0070246) (w 0x27400a406b868a 0x4743018adf08a2 0x1c239817103de 0x1ce0358060802b))) (q (q (w 0x1dc402b809f0e35 0x1ce030800700e6 0x1cc03ac3450eb9 0x28aa030c00700c2) (w 0xbb401c847501ee 0x21cc4c181970916 0x1f600385491036 0x3a42e280890f69)) (q (w 0x1f43a84081800e 0x1f603080070682 0x25e030857d002a 0x45c08d81610119) (w 0x15ac3de80e9111e 0x162452082f305f6 0x15f409180090b6e 0x15240d1876d08e6)))) (q (q (q (w 0x25c3b2871b000e 0x18603e806100ae 0x1843ae806b00f9 0x1ae0ca800680c3) (w 0x21642bb8a571709 0x1c0f7829f0592 0x1cc2be8753065a 0x13c003406180c2)) (q (w 0x18203ec1a3009f 0x56039857d002a 0x5402b807d0e35 0x56003806108e6) (w 0x1c00a80750681 0x27b2030c83d002b 0x7c34d80890f56 0x1c0888475073e))) (q (q (w 0xe7c076821680e7 0x1d34048833b03de 0x1dec227806100e6 0x52039c015000e) (w 0x592039c073004e 0xe540a3407591aa 0x1c6a03ec0070286 0x1cc2cc8061003e)) (q (w 0x1c00a844f0222 0x6e091801a80c3 0x22611b8073800e 0x2fc08e82830289) (w 0x1ca04bc47110d2 0xc942878061104e 0x18425a81ac80e7 0x65402740998a1e)))))) (q (q (q (q (q (w 0x25e04b8714809f 0xcec1cf8137042d 0x62a04ec1ef000e 0x1d642e489970486) (w 0x12ec0ca8081013a 0x25c2878061099e 0x27600380730132 0x25c04e8471009d)) (q (w 0x13e00380730132 0x143c04c80570e29 0x1c09180e280af 0x1c0ca808080e7) (w 0x133c02b809908ee 0x11c027850f00c2 0x13e2878061009e 0xcba02bc115000d))) (q (q (w 0x39c31b815904ae 0x243b680610312 0xbdc02780070246 0x1a04bc04f0e36) (w 0x25c4d283410742 0x57419e4097800e 0x1ac01387710556 0x2660278a4f061e)) (q (w 0x27cc16981e90601 0xd044d28098813b 0x7e0038097003e 0x92c02b40898112) (w 0xbdc044874f08ea 0x21a02bc007003e 0x27434a85c50916 0x1a0418787590552)))) (q (q (q (w 0x12ec50c882b108e 0x12cc0278753032a 0x7c00380570e2a 0x1840398746803f) (w 0x15e00f804f0eda 0x48c0048381006d 0x1c3bd874900ae 0x16f43044037803e)) (q (w 0xc6441480c7021e 0xbdc00381230012 0x16e424c875500af 0x7c3a082f71572) (w 0x2a41d14061806e 0x110c012838504d6 0x18dc33b83af0006 0x16fc4238af10ada))) (q (q (w 0x16e424c849100c2 0x1d5400381230012 0x7c3a082f70ea6 0xd02001c037009e) (w 0xe4030c00703f6 0xdc00f87410006 0x6e3aa801a8007 0xf4418c80570b85)) (q (w 0x7e17b89830b72 0x8450580f70719 0x1f457c814f13b6 0x13c267804708e2) (w 0xde0018007023a 0x51402bc0951545 0x113c0408021032e 0xc003811d009e))))) (q (q (q (q (w 0x15c16f4021806e 0xc003811d00af 0x1c08e809480e7 0x7a4191407d8006) (w 0x20630180d105ae 0x14108828f0eb5 0x661858018800b 0x28c445982c50095)) (q (w 0x77400c875b09ee 0x2043368023000a 0x1eec197827300fa 0x474039817d0272) (w 0x1d0c2278015046e 0x11cc38b831908e2 0xc0108037000e 0x10c09d8080800b))) (q (q (w 0x660018007023a 0x1d8c11986b3108d 0x842398019000a 0xdc00a8007023a) (w 0x15a002c003089e 0xc1200ac11d032a 0x541be80b3039e 0x11c002811d05ae)) (q (w 0x84003847108e6 0xb5a002c04f0006 0x1d8c08e85630ffe 0x13c227802f000a) (w 0x842398471008e 0xf52001c0070006 0x1c4ab8a0b01ee 0x4744ed899d001e)))) (q (q (q (w 0x58a002c00715f2 0xf40a0817d150a 0x12241ea844d0562 0x1c4ab84cd1416) (w 0x2be40028869017e 0x3e003811d13b6 0x28641ea81510cf1 0x12b400389571416)) (q (w 0x3c0028869017e 0x1c08e8af913b6 0x22c1868712800b 0x48c0048005001f) (w 0x162278237000e 0x1a0c0a88193024d 0x1c08e831913ba 0x1600287170006))) (q (q (w 0x5600182750d59 0x8dc0918009001d 0x14227800708e2 0x6617b8716801f) (w 0x18242e18359018d 0x29c400c80151172 0x8dc0918009047a 0x1c5c18c87430006)) (q (w 0x1c0028471001e 0xd8c00f4019889e 0x86001844f046e 0x1b433d825d0b81) (w 0xb140ff82050f86 0x2417a82ef0656 0xc11b80070246 0x8e07080d90632))))))) (q (q (q (q (q (q (w 0x7a017c06d15e9 0x840118037802a 0x113c38b82370032 0x14238800f0e86) (w 0xd4c09e4005800e 0x1c0cb84731246 0x113c11b801e801f 0x50200ac2f7002a)) (q (w 0x11cc26787ab00b6 0x276c37d4019823a 0x133c3d5847313b2 0x1c08e8015000a) (w 0x5040478002803f 0x86003811d08e6 0x1dba00fc2ed003d 0x84511800f0996))) (q (q (w 0xbb400c801f011a 0x1eac08e847315be 0x540028007099e 0x1c00c8004803f) (w 0xc43c34019802a 0x55402a40118022 0x2df40fe800f1246 0x64008808d0042)) (q (w 0x2b7c00f85b90916 0x1eac08e84730282 0x1400a8007099e 0x182444f84de801f) (w 0x2403c87070242 0x4600180070246 0x11cc00780f3024d 0x1c00284cf0f56)))) (q (q (q (w 0xac40a24005802a 0x255c50580bf07aa 0x11c457c826513b6 0x133c0ab800f823a) (w 0x1a2a00ac007000a 0x18141cb85d7005e 0x48c004801115b2 0xd9c44f8a01000e)) (q (w 0x982008c00300f2 0x13a42e884c10932 0x227c1b3801111ba 0x1c091800900f2) (w 0x460018a01080e 0x1e6406380250ced 0x2424c826b020e 0x130426380070246))) (q (q (w 0x25941e487988033 0x130400c86bf09d2 0x4440f84ad098e 0x242038a010eb6) (w 0x8dc08e80030246 0x13a2008c007089e 0x2446482530932 0x2a8a00cc0070246)) (q (w 0x1d6c09f852b03ea 0x64090806f00ce 0x170c2e084c70982 0xa94184833d061e) (w 0x443ae8a0d0476 0x65408e80030ec6 0x302008c007000a 0x3c3a180110056))))) (q (q (q (q (w 0xc00381230012 0x542278237000a 0x4f404d80b4801f 0x180c1c782a30f9e) (w 0x7f442881f700a6 0x51c406808f011a 0x68c2398adf10fa 0x4740028003001e)) (q (w 0xe640034005800e 0x123c546400f8006 0x7401a85370d7e 0x1c09180090052) (w 0x2912008ca030006 0x18142b885650b4e 0x2401480010cc2 0x16fc59380070246))) (q (q (w 0x600185c30636 0x14003801b0681 0x29440368b2e802b 0x53413f83670572) (w 0x1c424b8045049e 0x2455c85b90b6e 0xbdc00180070246 0xb200cc43b09f6)) (q (w 0x643a889830aa6 0xc00381230876 0x6617b80050eaa 0x1400c805f0e81) (w 0xae403682e68033 0x93c0a6867706ce 0xc7419e82ed0b6e 0x12ec415838b061e)))) (q (q (q (w 0x240018071032a 0x1a0415780070246 0x1d6400c8715084e 0x6e21d84fb000a) (w 0x286418782a10d01 0xb425d882b05da 0x10ec00d87510212 0x6543ac87550246)) (q (w 0x1400c80070e2a 0x1843a040198006 0x1c00283410032 0x6e2e482428033) (w 0x16ac3a8401d8afa 0x74340828d12ba 0xc00a87150822 0x6400380050682))) (q (q (w 0x543388740802b 0x1c09180090682 0xbdc01b4015800a 0x5426784b30e2a) (w 0x560028755000e 0xe2c0084019907a 0x2a32008c015096a 0x29744108b9704ee)) (q (w 0x104c03c835b06f6 0x1a433c8719113a 0x4200ec003002a 0xd042d5800300d2) (w 0x80a008c007000a 0x200403c854b06fe 0x1a434288b7082e 0x7e00180150afa)))))) (q (q (q (q (q (w 0x21cc4ae82ed06e9 0x15f400e806b003e 0x1c00283410822 0x48c004803e803b) (w 0x1c6200fc003000e 0x15f400e801f0036 0xc2d580690022 0x1c00283410032)) (q (w 0x3c17680748007 0x16ac00a877b0e32 0x3dc10584a50292 0x640038003032e) (w 0x5426280008007 0x543bd80030e92 0x16bc000c015004e 0x16000839c8007))) (q (q (w 0x1e51a83971561 0x9841e583970a3d 0x1c52007c5b5048e 0x46000869f0076) (w 0x5600083070201 0x662da8a930b71 0x75200dc001060d 0x4167401d8002)) (q (w 0x8600080ea803f 0x1802011c0010605 0x402640258002 0xa600084bc804f) (w 0x1a22015c0010b61 0x4360402d8002 0xc600088f8805f 0xb7201ac0010779)))) (q (q (q (w 0x407740378002 0xfe00080f4807b 0x172021c0010579 0x407e40458002) (w 0x12e000831e808f 0x74201dc0010075 0x4042404d8002 0x15600081ca809f)) (q (w 0x4a02bc00101f1 0x41c440138002 0x28c06281788003 0x181c56c80c70bda) (w 0xbc413d81850b9a 0x16e248849905f2 0x170417882f903e1 0x11a202ec78f0b86))) (q (q (w 0x11cc3e8835300b2 0x23202cc923007e 0x39c0064047808e 0x3618c81810b7a) (w 0x3e1d48499001d 0x196c1d784910031 0x68423980588033 0x211c51680ce80b3)) (q (w 0x271a02fc5630f0a 0x1a72005c00b004a 0xc012c7130076 0x1a5c0e286aa80c3) (w 0xc391830c80cf 0xc3a14069846e 0x1c4a034c06900d7 0x1a6034806d8006))))) (q (q (q (q (w 0xcbc073805b0125 0x15411c405b8f76 0x84014801f05d2 0x1a2010c057011a) (w 0x8c01040298872 0x1a8419089d702a6 0x1fc419808c8043 0x47401f819303b2)) (q (w 0xa24341832113ae 0x275c18780210662 0x1e62010c04f0d42 0x1304178826311fa) (w 0x28dc11f85c3098e 0x1cac3ad831911b2 0xa40108237000a 0x1c3c338402180d2))) (q (q (w 0x8603480210e2e 0x1c543938755081d 0xc34e40218042 0x134029808c8047) (w 0x54014c15300aa 0x8a00ac02102a6 0x54010803b004e 0x11a00ac06b000a)) (q (w 0x8e014801f007a 0x6e010801b02a6 0x9e0028027034d 0x227c543826d04d5) (w 0xf603d802b11b6 0x1a0c176817d06d5 0x290454388af04da 0x152440d88730b92)))) (q (q (q (w 0x1d7c395803d0afa 0x143ad803b0d42 0x8400a801b004e 0x1d041378904802b) (w 0x1d3c19280110006 0x24200ac0150042 0xa4c389401b8006 0x8600a877b0006)) (q (w 0x10aa013c03b01ad 0x6b43a34047800a 0x269425a8047005a 0x197c1b286b6805b) (w 0x1d2412f8571006e 0x1dec2df889f0e8a 0xb403d88d10b86 0x9c00284b5134a))) (q (q (w 0x9e01080150006 0xe2c3cc82e310a9 0x14fc4398ba314fe 0x29042e185bf04be) (w 0x142a484b511e6 0x4106881a805b 0xde002803b064a 0xc01b802d008d)) (q (w 0x8600a80270042 0x8400a80030f95 0x11cc27585c2802b 0x864eb830f002a) (w 0x9e00287510d46 0x14016c0030e89 0x4c406e8666806f 0x3242b6860506d2)))))))) (q (q (q (q (q (w 0x233c2e085bd00b6 0x1d9c39783190f76 0xdc165804f01ce 0x62023c005004e) (w 0x1ec304889f001e 0xb2c01b80470726 0x1d9c397804f01ce 0x1c62007c005004e)) (q (w 0x1dac007801985fe 0x24a007c005002a 0xc3c59483310b7a 0x7bc16c82d5020a) (w 0x39c00787650ece 0x34002804f004e 0x1d9c39780030e8a 0x1dac00c8005004e))) (q (q (w 0xb2006c005002a 0x14006800f8ef6 0x17400b8798801b 0x170c47e83eb0982) (w 0x39c18c87bb0b82 0x13c00cc00d1252 0xb60048237004f 0x4601680210021)) (q (w 0x19a010c1c50d2d 0x4601680150022 0x6447e800b0c09 0x24a40c088d901ce) (w 0x2e11b8011001a 0x2c00a82ff00d9 0x6e427b80348033 0x2aac078402d8332)))) (q (q (q (w 0x9ac0e480770216 0x2a1c1d785f3005a 0x1f744be802b00a2 0x340088263046e) (w 0x14005870f0032 0x18c413686d08057 0x1f744be88db00a2 0x54267870f0056)) (q (w 0x4413182370016 0x660028019001a 0x6600c82ff0029 0x54c0098043003d) (w 0xc3a6402b8052 0x1c84015803d005b 0x1d6439e87730016 0x2e008800d0032))) (q (q (w 0x240018749004d 0x6a004c00b0ef6 0x24010844f0076 0x3ea004c00b002a) (w 0x2c26284bf11ba 0x661a78a1a8023 0x5c06188550021 0x34560801909ee)) (q (w 0x2c9c2b940118016 0x13143f4858d11ba 0x168c42a40178016 0x2c0088a1b002e) (w 0xb2004c009001a 0x26004800b0ef6 0x18ac06380630b69 0x173426385830b02))))) (q (q (q (q (w 0x2dbc3c285c30b82 0x23cc18c88290f76 0x8dc02780050012 0x20c024801e8017) (w 0x1a5c2398197007e 0x36004857d002a 0x2402280030e8d 0x1f7402c86cc8023)) (q (w 0x94004857d0d2e 0x5e00280150006 0x4c014802f003d 0x2162009c00502a6) (w 0x34c00f81b50fd6 0xc0415a807b01e2 0xdc02f87650db2 0x1cbc38c80010026))) (q (q (w 0x8dc004800b0afa 0x48c0064001800a 0x242be80150082 0x16dc17681530046) (w 0x5a006c0090a92 0x15f400a80410246 0x85419e40138012 0x67436c804b003a)) (q (w 0x5401986a500ca 0x5e01d80090afa 0x12c2e1830f00c9 0xc33f82fd034a) (w 0x4403d8377000e 0x15a42be8015099e 0x158c0068013002e 0xbb411b89c90b12)))) (q (q (q (w 0x15242da848b0b6e 0x11400580090002 0xe2000c0090002 0x400580150006) (w 0xe42003c83d0003 0x133c1268031072e 0x2b3c52080150ef6 0x2e00480010a92)) (q (w 0x36002800f0001 0x131425f88dd0015 0x3443988f300c2 0x43bd80070012) (w 0xc3a44005800a 0x877b000a 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h60 h62 h63 h64 h78 h91 h92 h100 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690536 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1013 u28 28) u52 52) u148 148),Z2011,Z3517⟩,⟨Z173,Z1194,(R u37 Z2287 37),Z3908⟩,⟨(R u78 Z504 78),(R u78 Z1529 78),Z2560,Z4040⟩,⟨(R u15 Z783 15),(R u36 Z1773 36),Z2863,(R u15 Z783 15)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1049 21),Z2052,Z3639⟩,⟨Z300,Z1221,(R u78 Z2362 78),Z3931⟩,⟨(R u91 Z558 91),(R u91 Z1584 91),(R (R Z2641 u113 113) u123 123),Z4075⟩,⟨Z821,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2911,Z821⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1080 21),Z2126,Z3701⟩,⟨(R u1 Z414 1),Z1294,(R u63 (R u15 Z2398 15) 63),Z3995⟩,⟨Z613,(R Z1655 u92 92),(R u37 (R u21 Z2719 21) 37),Z4114⟩,⟨Z901,(R u101 Z1901 101),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z901⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),Z2205,Z3821⟩,⟨Z479,(R u21 Z1452 21),Z2472,Z4017⟩,⟨(R u78 Z721 78),(R u36 Z1727 36),Z2806,Z4136⟩,⟨Z943,(R u37 Z1959 37),Z3352,Z943⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1018,Z2020,Z3525⟩,⟨Z181,Z1199,(R u101 Z2317 101),Z3912⟩,⟨Z516,(R u78 Z1540 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4044⟩,⟨(R u15 Z787 15),Z1783,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u15 Z787 15)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1060 85),(R Z2059 u100 100),Z3649⟩,⟨Z371,Z1225,(R u78 Z2373 78),Z3935⟩,⟨Z570,Z1614,(R (R Z2646 u113 113) u123 123),Z4084⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1875 37),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1103 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3747⟩,⟨(R u1 Z421 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2409,Z3999⟩,⟨(R Z617 u92 92),Z1659,(R u62 Z2764 62),Z4118⟩,⟨Z908,(R u37 Z1907 37),(R (R (R Z3311 u124 124) u126 126) u127 127),Z908⟩⟩,⟨⟨Z149,(R u85 Z1166 85),(R (R Z2219 u105 105) u123 123),Z3854⟩,⟨(R u78 Z486 78),(R u85 Z1487 85),Z2478,Z4023⟩,⟨(R u15 Z728 15),Z1737,(R u63 Z2814 63),Z4143⟩,⟨(R u91 Z967 91),(R u37 Z1970 37),Z3417,(R u91 Z967 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1036 u92 92),(R u36 Z2028 36),Z3551⟩,⟨(R Z191 u100 100),Z1203,(R u62 Z2335 62),Z3921⟩,⟨(R u15 Z525 15),(R u15 Z1556 15),Z2606,Z4066⟩,⟨Z797,Z1809,Z2902,Z797⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1066 85),(R u57 Z2074 57),Z3665⟩,⟨Z398,Z1229,(R u63 Z2385 63),Z3983⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2686,Z4088⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R (R (R u122 Z2998 122) u124 124) u126 126),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1128,Z2181,Z3769⟩,⟨(R (R Z455 u89 89) u105 105),(R u91 Z1384 91),Z2437,Z4003⟩,⟨(R u78 Z654 78),(R u37 (R u1 Z1678 1) 37),(R u62 Z2770 62),Z4125⟩,⟨Z923,(R u37 Z1913 37),Z3318,Z923⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1171 85),Z2253,Z3898⟩,⟨(R u78 Z492 78),(R u62 Z1504 62),Z2485,Z4027⟩,⟨(R u15 Z736 15),(R Z1759 u100 100),Z2829,Z4150⟩,⟨Z972,(R u101 Z1985 101),Z3489,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1041 u92 92),Z2035,Z3598⟩,⟨(R u78 Z288 78),Z1216,(R u62 Z2346 62),Z3926⟩,⟨(R u91 Z546 91),(R u63 (R u15 Z1563 15) 63),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4071⟩,⟨(R u78 Z817 78),(R Z1815 u100 100),Z2907,(R u78 Z817 78)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 (R Z1075 u69 69) 85),Z2086,Z3689⟩,⟨Z405,(R u57 Z1245 57),(R u63 Z2390 63),Z3989⟩,⟨Z604,Z1640,(R (R Z2699 u100 100) u124 124),Z4093⟩,⟨Z896,(R u101 Z1894 101),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),Z896⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3816⟩,⟨Z469,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4007⟩,⟨(R u78 Z715 78),(R u36 Z1723 36),Z2791,Z4129⟩,⟨Z932,(R u101 Z1937 101),Z3323,Z932⟩⟩,⟨⟨(R u36 Z160 36),Z1189,(R (R Z2275 u100 100) u124 124),Z3903⟩,⟨Z499,(R u62 Z1515 62),Z2511,Z4035⟩,⟨(R (R u15 Z748 15) u143 143),Z1765,(R Z2856 u127 127),(R (R u15 Z748 15) u143 143)⟩,⟨Z989,(R u101 Z1996 101),Z3500,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2016 36),Z3519⟩,⟨Z175,Z1195,(R (R Z2299 u61 61) u173 173),Z3909⟩,⟨Z509,(R u78 Z1532 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4041⟩,⟨(R u15 Z784 15),(R u36 Z1774 36),Z2869,(R u15 Z784 15)⟩⟩,⟨⟨Z35,(R u21 Z1052 21),Z2053,Z3641⟩,⟨(R u15 Z309 15),Z1222,Z2366,Z3932⟩,⟨Z565,(R (R Z1603 u79 79) u127 127),(R (R Z2642 u113 113) u123 123),Z4081⟩,⟨Z822,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z2926 57),Z822⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1081 21),Z2135,Z3703⟩,⟨(R u1 Z415 1),Z1296,(R u63 Z2399 63),Z3996⟩,⟨(R Z614 u92 92),Z1656,(R u101 (R u85 Z2736 85) 101),Z4115⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z903⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),Z2214,Z3823⟩,⟨(R Z480 u14 14),(R u21 Z1458 21),Z2473,Z4019⟩,⟨(R u78 Z722 78),(R u36 Z1728 36),(R u63 Z2811 63),Z4137⟩,⟨Z946,(R u37 Z1960 37),Z3376,Z946⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1021,(R u36 Z2022 36),Z3545⟩,⟨Z184,Z1200,Z2329,Z3913⟩,⟨(R u15 Z517 15),(R u78 Z1543 78),(R u122 Z2582 122),Z4045⟩,⟨Z794,Z1785,(R (R (R Z2884 u52 52) u64 64) u184 184),Z794⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1062 85),(R Z2060 u100 100),Z3651⟩,⟨Z372,Z1226,(R Z2376 u126 126),Z3936⟩,⟨Z576,Z1620,Z2674,Z4085⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),(R u122 (R u121 Z2980 121) 122),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1104 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3749⟩,⟨(R Z429 u137 137),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2413,Z4000⟩,⟨Z618,(R u37 (R u1 Z1666 1) 37),(R u62 Z2767 62),Z4119⟩,⟨Z920,(R u37 Z1908 37),(R (R (R Z3312 u124 124) u126 126) u127 127),Z920⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1167 85),(R (R Z2220 u105 105) u123 123),Z3866⟩,⟨Z488,(R (R Z1496 u89 89) u125 125),Z2482,Z4024⟩,⟨(R u15 Z730 15),Z1755,(R u63 Z2815 63),Z4144⟩,⟨Z969,(R u37 Z1972 37),Z3418,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1037 u92 92),(R u36 Z2029 36),Z3553⟩,⟨(R (R Z272 u5 5) u14 14),Z1205,Z2340,Z3922⟩,⟨(R u15 Z530 15),(R u63 Z1557 63),Z2610,Z4068⟩,⟨(R u78 Z814 78),Z1811,Z2903,(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1068 85),(R u57 Z2076 57),Z3666⟩,⟨Z401,Z1230,(R u15 Z2386 15),Z3984⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2694 u100 100) u124 124),Z4089⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u62 Z3178 62),(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1129,Z2188,Z3773⟩,⟨Z459,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2439,Z4004⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),(R u62 Z2771 62),Z4126⟩,⟨Z925,(R u101 Z1932 101),Z3319,Z925⟩⟩,⟨⟨(R u36 Z157 36),Z1182,Z2256,Z3899⟩,⟨(R u78 Z496 78),(R u62 Z1507 62),Z2486,Z4028⟩,⟨(R u15 Z743 15),(R Z1760 u100 100),Z2838,Z4154⟩,⟨(R u91 Z980 91),(R u101 Z1986 101),Z3491,(R u91 Z980 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1044 21),Z2045,Z3613⟩,⟨Z289,Z1217,(R Z2351 u14 14),Z3927⟩,⟨Z547,(R u63 (R u15 Z1569 15) 63),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4072⟩,⟨(R u78 Z818 78),(R u36 Z1819 36),Z2908,(R u78 Z818 78)⟩⟩,⟨⟨(R u65 Z67 65),Z1076,Z2117,Z3690⟩,⟨Z406,(R Z1256 u27 27),(R u63 (R u15 Z2392 15) 63),Z3990⟩,⟨Z606,Z1641,Z2700,Z4094⟩,⟨Z897,(R u101 Z1895 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z897⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3817⟩,⟨Z473,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4008⟩,⟨(R u78 Z718 78),(R u36 Z1724 36),Z2792,Z4133⟩,⟨Z934,(R u101 Z1938 101),Z3325,Z934⟩⟩,⟨⟨(R u36 Z161 36),Z1190,Z2276,Z3904⟩,⟨Z500,(R u62 Z1518 62),Z2541,Z4036⟩,⟨(R (R u15 Z749 15) u143 143),(R u36 Z1770 36),(R Z2858 u127 127),(R (R u15 Z749 15) u143 143)⟩,⟨Z990,(R u101 Z1997 101),Z3501,Z990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2017 36),Z3521⟩,⟨Z178,Z1196,(R u101 Z2304 101),Z3910⟩,⟨Z512,Z1537,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4042⟩,⟨(R u15 Z785 15),(R u36 Z1775 36),Z2875,(R u15 Z785 15)⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1057 21),Z2057,Z3644⟩,⟨Z333,Z1223,(R u78 Z2368 78),Z3933⟩,⟨Z566,Z1606,(R (R Z2644 u113 113) u123 123),Z4082⟩,⟨Z823,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z2927 57),Z823⟩⟩,⟨⟨Z87,(R u21 Z1083 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3742⟩,⟨(R u1 Z417 1),Z1305,(R u63 (R u15 Z2401 15) 63),Z3997⟩,⟨(R Z615 u92 92),(R Z1657 u92 92),(R u101 (R u85 Z2742 85) 101),Z4116⟩,⟨Z904,Z1905,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z904⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1158 85),(R (R Z2217 u105 105) u123 123),Z3824⟩,⟨(R Z481 u14 14),(R (R Z1470 u61 61) u157 157),Z2475,Z4020⟩,⟨(R u78 Z723 78),Z1729,Z2812,Z4141⟩,⟨(R Z957 u27 27),(R u37 Z1961 37),Z3412,(R Z957 u27 27)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1022,(R u36 Z2023 36),Z3546⟩,⟨(R Z189 u100 100),Z1201,Z2330,Z3914⟩,⟨(R u15 Z519 15),(R Z1548 u126 126),(R Z2590 u113 113),Z4046⟩,⟨Z795,Z1791,(R (R (R Z2885 u52 52) u64 64) u184 184),Z795⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1064 85),(R u57 Z2067 57),Z3661⟩,⟨Z373,Z1227,Z2382,Z3981⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2677,Z4086⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1885 37),(R u122 (R u121 Z2981 121) 122),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1106 85),(R Z2165 u105 105),Z3756⟩,⟨(R u65 Z434 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2432 u79 79) u127 127),Z4001⟩,⟨(R (R Z643 u5 5) u14 14),(R u37 (R u1 Z1672 1) 37),(R u62 Z2768 62),Z4120⟩,⟨Z921,(R u37 Z1910 37),(R (R (R Z3313 u124 124) u126 126) u127 127),Z921⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1168 85),(R (R Z2222 u105 105) u123 123),Z3868⟩,⟨Z489,Z1500,Z2483,Z4025⟩,⟨(R u15 Z731 15),Z1756,(R u63 Z2823 63),Z4148⟩,⟨(R u91 Z970 91),(R u37 Z1974 37),Z3447,(R u91 Z970 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1038,(R u36 Z2030 36),Z3557⟩,⟨(R u78 Z284 78),Z1206,(R u62 Z2341 62),Z3923⟩,⟨(R u91 Z541 91),(R u15 Z1561 15),Z2613,Z4069⟩,⟨(R u78 Z815 78),(R Z1813 u100 100),Z2904,(R u78 Z815 78)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1069 85),(R u57 Z2080 57),Z3668⟩,⟨Z403,Z1231,(R u63 Z2388 63),Z3987⟩,⟨Z593,Z1634,(R (R Z2697 u100 100) u124 124),Z4090⟩,⟨Z883,(R u101 Z1891 101),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z883⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3774⟩,⟨Z462,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2444,Z4005⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1698 65) 101),(R u62 Z2773 62),Z4127⟩,⟨Z926,(R u101 Z1933 101),Z3321,Z926⟩⟩,⟨⟨Z158,Z1187,Z2262,Z3900⟩,⟨(R u78 Z497 78),Z1511,Z2487,Z4029⟩,⟨(R (R u15 Z746 15) u143 143),(R Z1761 u100 100),Z2839,Z4155⟩,⟨(R u91 Z982 91),(R u101 Z1987 101),Z3495,(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1045 21),Z2046,Z3632⟩,⟨(R u78 Z291 78),Z1218,Z2356,Z3929⟩,⟨(R u91 Z548 91),(R u63 (R u15 Z1573 15) 63),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4073⟩,⟨(R u78 Z819 78),(R u36 Z1825 36),Z2909,(R u78 Z819 78)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1077 21),Z2122,Z3694⟩,⟨(R u1 Z408 1),Z1288,(R u63 Z2394 63),Z3991⟩,⟨Z609,(R Z1653 u92 92),(R u37 (R u21 Z2710 21) 37),Z4095⟩,⟨Z898,(R u101 Z1896 101),(R u63 Z3231 63),Z898⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1142 21),Z2201,Z3818⟩,⟨Z474,Z1447,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4009⟩,⟨(R u78 Z719 78),(R u36 Z1725 36),(R Z2800 u126 126),Z4134⟩,⟨Z936,(R u101 Z1940 101),Z3327,Z936⟩⟩,⟨⟨Z162,Z1191,(R u37 Z2278 37),Z3905⟩,⟨(R u78 Z502 78),(R Z1521 u14 14),Z2548,Z4037⟩,⟨Z777,(R u36 Z1771 36),Z2859,Z777⟩,⟨Z1001,(R u101 Z1999 101),Z3505,Z1001⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1016,Z2019,Z3524⟩,⟨Z179,Z1197,(R u101 Z2311 101),Z3911⟩,⟨(R u15 Z513 15),(R u78 Z1538 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4043⟩,⟨(R u15 Z786 15),Z1782,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u15 Z786 15)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 (R Z1059 u5 5) 21),(R Z2058 u100 100),Z3645⟩,⟨(R (R Z352 u69 69) u79 79),Z1224,(R u78 Z2370 78),Z3934⟩,⟨Z567,Z1609,(R Z2645 u123 123),Z4083⟩,⟨Z830,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z2928 57),Z830⟩⟩,⟨⟨Z88,(R u21 Z1085 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3746⟩,⟨(R u1 Z420 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 (R u15 Z2402 15) 63),Z3998⟩,⟨(R Z616 u92 92),(R Z1658 u92 92),Z2753,Z4117⟩,⟨Z906,(R u37 Z1906 37),Z3310,Z906⟩⟩,⟨⟨Z141,(R u85 Z1159 85),(R Z2218 u105 105),Z3825⟩,⟨(R Z484 u14 14),(R u85 Z1481 85),Z2476,Z4021⟩,⟨(R u15 Z727 15),Z1732,Z2813,Z4142⟩,⟨(R Z962 u27 27),(R u37 Z1969 37),Z3415,(R Z962 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1025,Z2025,Z3548⟩,⟨(R Z190 u100 100),Z1202,(R u62 Z2332 62),Z3920⟩,⟨Z521,Z1553,Z2594,Z4065⟩,⟨Z796,Z1808,Z2888,Z796⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1065 85),(R u57 Z2070 57),Z3663⟩,⟨(R Z375 u136 136),Z1228,Z2383,Z3982⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2680,Z4087⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2982 121) 122),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1108 85),Z2170,Z3765⟩,⟨(R u65 Z443 65),(R (R Z1335 u89 89) u92 92),Z2435,Z4002⟩,⟨(R u78 Z650 78),(R u37 (R u1 Z1677 1) 37),Z2769,Z4124⟩,⟨Z922,(R u37 Z1911 37),Z3317,Z922⟩⟩,⟨⟨Z155,(R u85 Z1170 85),Z2250,Z3895⟩,⟨(R u78 Z491 78),Z1501,Z2484,Z4026⟩,⟨(R u15 Z734 15),Z1758,(R u63 Z2824 63),Z4149⟩,⟨(R u91 Z971 91),(R Z1983 u167 167),Z3488,(R u91 Z971 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1040 u92 92),Z2031,Z3559⟩,⟨(R u78 Z287 78),Z1213,(R u62 Z2343 62),Z3925⟩,⟨Z542,(R u63 Z1562 63),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4070⟩,⟨(R u78 Z816 78),(R Z1814 u100 100),Z2906,(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1073 85),(R u57 Z2083 57),Z3670⟩,⟨Z404,(R u57 Z1242 57),(R u15 Z2389 15),Z3988⟩,⟨Z600,Z1636,(R (R Z2698 u100 100) u124 124),Z4092⟩,⟨Z894,(R u101 Z1892 101),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),Z894⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3810⟩,⟨Z463,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4006⟩,⟨(R u78 Z714 78),Z1712,Z2776,Z4128⟩,⟨Z929,(R u101 Z1936 101),Z3322,Z929⟩⟩,⟨⟨(R u36 Z159 36),Z1188,(R (R Z2270 u100 100) u124 124),Z3901⟩,⟨(R u78 Z498 78),(R u62 Z1513 62),(R u57 Z2490 57),Z4030⟩,⟨(R (R u15 Z747 15) u143 143),(R Z1762 u100 100),Z2851,(R (R u15 Z747 15) u143 143)⟩,⟨Z985,(R u101 Z1995 101),Z3496,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1046 21),Z2051,Z3635⟩,⟨(R Z296 u69 69),Z1219,(R u78 Z2359 78),Z3930⟩,⟨(R u91 Z554 91),(R u91 Z1580 91),Z2630,Z4074⟩,⟨Z820,(R u36 Z1831 36),Z2910,Z820⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1078 21),Z2124,Z3697⟩,⟨(R u1 Z411 1),Z1293,(R u15 Z2395 15),Z3992⟩,⟨(R Z612 u92 92),(R Z1654 u92 92),(R u37 (R u21 Z2716 21) 37),Z4096⟩,⟨Z899,(R u101 Z1898 101),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z899⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),Z2203,Z3820⟩,⟨Z475,(R u21 Z1449 21),Z2469,Z4010⟩,⟨(R u78 Z720 78),(R u36 Z1726 36),(R Z2804 u126 126),Z4135⟩,⟨Z942,Z1958,Z3328,Z942⟩⟩,⟨⟨Z172,Z1193,(R u37 Z2281 37),Z3907⟩,⟨(R u78 Z503 78),Z1527,Z2551,Z4039⟩,⟨(R u15 Z782 15),(R u36 Z1772 36),Z2862,(R u15 Z782 15)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z2000 101),Z3506,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
