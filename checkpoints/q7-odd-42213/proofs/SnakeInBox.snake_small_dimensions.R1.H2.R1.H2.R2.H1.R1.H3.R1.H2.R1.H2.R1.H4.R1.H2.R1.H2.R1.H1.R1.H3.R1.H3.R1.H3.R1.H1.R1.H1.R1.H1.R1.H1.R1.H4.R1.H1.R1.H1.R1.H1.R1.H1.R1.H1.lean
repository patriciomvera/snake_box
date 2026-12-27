import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2710773 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228455508) (lf 155653) (lf 155653)) (lf 96768365985928) (lf 16174948559) (lf 25502392442)) (node (node (lf 11342585993) (lf 16912449603) (lf 11342585993) (lf 11342585993)) (lf 1466419) (lf 139103322218701) (lf 3522845)) (node (lf 47830433718291) (lf 69823350956091) (lf 1892455) (lf 3539287)) (node (lf 35736342732817) (lf 14430036103) (lf 62129454063665) (lf 138548129792016))) (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 6107603027) (lf 1720444884831944766)) (node (node (lf 44533509398541) (lf 126458199326806) (lf 44533509398541) (lf 44533509398541)) (lf 169328347856916) (lf 15101321435) (lf 3424565)) (node (lf 118207768879239) (lf 1441187619047604256) (lf 893035) (lf 3424615)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 1153054011731607728) (lf 15771828248))) (node (node (node (lf 2617319431) (lf 126456051843126) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 121510330671253) (lf 1157561459784024256)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 1396149973036711958) (lf 141302345474257) (lf 3440961)) (node (lf 1261025489527668744) (lf 565315) (lf 139104396091621) (lf 3449251)) (node (lf 125906229469349) (lf 15906513101) (lf 1859795) (lf 15435874332))) (node (node (node (lf 13745036271621) (lf 16644571200) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446929) (lf 122060220809414) (lf 3227913)) (node (node (lf 46732801122309) (lf 16644964464) (lf 46732801122309) (lf 46732801122309)) (lf 12819341499) (lf 55531981545509) (lf 3342667)) (node (lf 1279038238836817932) (lf 13758931077) (lf 69826438291535) (lf 3539327)) (node (lf 100616656707719) (lf 16040730831) (lf 17181909236) (lf 14362632278)))) (node (node (node (node (lf 1335429) (lf 15436415078) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 15101206733) (lf 141304224653501)) (node (node (lf 42333143965709) (lf 117661971955796) (lf 42333143965709) (lf 42333143965709)) (lf 3959873587) (lf 1135028616763703500) (lf 3227941)) (node (lf 47832446984211) (lf 69823216705591) (lf 13208364209916567371846) (lf 3408225)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 13577312605488242360368) (lf 11275534360))) (node (node (node (lf 4630814725) (lf 15772057652) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 14430150867) (lf 141304224751809)) (node (node (lf 7674638256168252850316) (lf 16644751446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103915996995733) (lf 14967070935) (lf 3359031)) (node (lf 118209782145171) (lf 1441187619047604256) (lf 1941739) (lf 3285391)) (node (lf 1351843) (lf 1695939) (lf 1007667) (lf 10201579544))) (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 1098995421161226388) (lf 3227907)) (node (node (lf 29139004465171) (lf 131956831289446) (lf 29139004465171) (lf 29139004465171)) (lf 105015642841255) (lf 1013431976714698912) (lf 3547567)) (node (lf 87971199107220) (lf 1614019) (lf 139104396091565) (lf 3391869)) (node (lf 6641602578041397330052) (lf 14832738445) (lf 16980582645) (lf 2031644))) (node (node (node (lf 9731907719) (lf 14228676692) (lf 9731907719) (lf 9731907719)) (lf 132503030849705) (lf 6376087579) (lf 3211543)) (node (node (lf 99516071190661) (lf 2031742) (lf 99516071190661) (lf 99516071190661)) (lf 9224227824150620029082) (lf 59930162274341) (lf 3342673)) (node (lf 14966595735) (lf 125908377247941) (lf 132507191861423) (lf 11275468816)) (node (lf 127005875298439) (lf 16040845519) (lf 8523849851) (lf 1925283)))) (node (node (node (node (lf 1597575) (lf 16912810108) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 123709085556881) (lf 9445872513900345131196)) (node (node (lf 112161729912964) (lf 14227955796) (lf 112161729912964) (lf 112161729912964)) (lf 12148170899) (lf 69825498701915) (lf 3244331)) (node (lf 10256777044238822162438) (lf 106115691405495) (lf 13208364209366475784230) (lf 3514795)) (node (lf 10805780625) (lf 114362498449544) (lf 141303419363505) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 12080627764) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 14430134419) (lf 141303956250849)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 1098981675319574676) (lf 193520556818512) (lf 3506487)) (node (lf 118209782145159) (lf 141300197728417) (lf 1941613) (lf 3482023)) (node (lf 1351717) (lf 1679437) (lf 1666398938913718322) (lf 12080021532))) (node (node (node (lf 13355786375) (lf 116561118134336) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 52232641470535) (lf 3326211)) (node (node (lf 29139004497941) (lf 16107044971) (lf 29139004497941) (lf 29139004497941)) (lf 100617260679318) (lf 1153045214430625952) (lf 3227975)) (node (lf 1269787) (lf 1613893) (lf 8855504637150434525356) (lf 3506557)) (node (lf 56628540203047) (lf 6376005711) (lf 16980549861) (lf 12080021539))) (node (node (node (lf 84122371432581) (lf 15033983072) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 14832853147) (lf 3424537)) (node (lf 810731505810817156) (lf 106115557138605) (lf 13134568224772871192612) (lf 3473749)) (node (lf 999887088542466190) (lf 56630687948871) (lf 1076488969238724782) (lf 13087408144)) (node (lf 8486322024707295297670) (lf 62128917192783) (lf 8523833403) (lf 16912449571)))) (node (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 132506252353681) (lf 9445872510601273245884)) (node (node (lf 13892706439) (lf 138552693194836) (lf 13892706439) (lf 13892706439)) (lf 1482805) (lf 69825364451415) (lf 3522863)) (node (lf 10268893319) (lf 12953575599) (lf 127008761233574) (lf 3457381)) (node (lf 15100813457) (lf 13960249480) (lf 132507057660081) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 116560447045686) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 186922681647124) (lf 1157563659344281824)) (node (node (lf 14161191059) (lf 16644833376) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 1585320401457250336) (lf 3309887)) (node (lf 10330320810210796666888) (lf 1153027620231151776) (lf 68727060930637) (lf 3391859)) (node (lf 99517413531813) (lf 5167947789) (lf 2007219) (lf 14227767324))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 35737416622097) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 46732801155093) (lf 16912449643) (lf 46732801155093) (lf 46732801155093)) (lf 4228341787) (lf 8634112179769926238370) (lf 3195211)) (node (lf 14698111123) (lf 11953868503918561476612) (lf 62129856897103) (lf 3408255)) (node (lf 10847144912192639614982) (lf 5302181903) (lf 16443547829) (lf 1335363))) (node (node (node (lf 10268778629) (lf 16107044931) (lf 10268778629) (lf 10268778629)) (lf 106114751733905) (lf 139103322218715) (lf 3277083)) (node (lf 954862087049461892) (lf 864795044787683500) (lf 1062975421309026468) (lf 3408215)) (node (lf 1318945) (lf 14430101703) (lf 62129856913489) (lf 125353990062096)) (node (lf 96768366002340) (lf 62128917192721) (lf 1135045110511911098) (lf 12215189558))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362673238) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 14027448465) (lf 208915598884972)) (node (node (lf 11342651529) (lf 16913031292) (lf 11342651529) (lf 11342651529)) (lf 3691421747) (lf 139103053717709) (lf 3211553)) (node (lf 30238247673863) (lf 35738356211759) (lf 61029942616135) (lf 3211615)) (node (lf 53328528777233) (lf 15503777927) (lf 13577312605488510992464) (lf 9664708624))) (node (node (node (lf 2483134469) (lf 125356405981236) (lf 2483134469) (lf 2483134469)) (lf 12685025453) (lf 5704933395) (lf 1720444884026638398)) (node (node (lf 114910844690577) (lf 14362173526) (lf 114910844690577) (lf 114910844690577)) (lf 1387137825643986964) (lf 123710025162959) (lf 3473717)) (node (lf 118209782161559) (lf 175926223028272) (lf 909419) (lf 3457383)) (node (lf 303139) (lf 1695949) (lf 1153054011597390000) (lf 131951596797976))) (node (node (node (lf 4764803079) (lf 12214689846) (lf 4764803079) (lf 4764803079)) (lf 91277957943850287122137102) (lf 1098999269653364932) (lf 3162371)) (node (node (lf 15944596496403) (lf 16644866148) (lf 15944596496403) (lf 15944596496403)) (lf 1396146124410372118) (lf 141302345474209) (lf 3473729)) (node (lf 84122774184073) (lf 581699) (lf 132507057823949) (lf 3187075)) (node (lf 125905424130181) (lf 14832738501) (lf 1859763) (lf 876572))) (node (node (node (lf 1188959098322862084) (lf 138551351017536) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11216124826914795126800) (lf 122060220809366) (lf 3178765)) (node (node (lf 99516071190675) (lf 138554572243056) (lf 99516071190675) (lf 99516071190675)) (lf 12685107355) (lf 59930430971973) (lf 3178833)) (node (lf 1279039888305586188) (lf 15369674949) (lf 69826438291503) (lf 83572547584016)) (node (lf 127005875314855) (lf 14966972615) (lf 2040052) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 1376363) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 16174948557) (lf 141304224522429)) (node (node (lf 42333143932933) (lf 123159530176596) (lf 42333143932933) (lf 42333143932933)) (lf 3691405331) (lf 1135030266232471756) (lf 3211559)) (node (lf 47832446984199) (lf 69823216672815) (lf 13208364209916567371814) (lf 3440993)) (node (lf 53330676293657) (lf 13356277897) (lf 13577312604388730732592) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 14698586323) (lf 141304224686305)) (node (node (lf 7674638256168252850312) (lf 138552827412566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103915996881045) (lf 14967038159) (lf 3408183)) (node (lf 12282159239) (lf 175926222913568) (lf 1958123) (lf 3375473)) (node (lf 1368227) (lf 1794255) (lf 811091) (lf 286748))) (node (node (node (lf 9597689991) (lf 12214845494) (lf 9597689991) (lf 9597689991)) (lf 12819226791) (lf 9003002017000365523092) (lf 3252619)) (node (node (lf 46731190509587) (lf 16644882534) (lf 46731190509587) (lf 46731190509587)) (lf 105015642742935) (lf 1153045214564941984) (lf 3178821)) (node (lf 84122707067016) (lf 1630403) (lf 132507057627309) (lf 3416479)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 16712114405) (lf 16912449564))) (node (node (node (lf 92919001325703) (lf 14362001475) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783057) (lf 8255135771) (lf 3277079)) (node (node (lf 117108257235077) (lf 16912466044) (lf 117108257235077) (lf 117108257235077)) (lf 106115557187765) (lf 13134568226422340206660) (lf 3375445)) (node (lf 14966841505) (lf 125908377182341) (lf 131407143362735) (lf 98965710602256)) (node (lf 6715398561535624495238) (lf 16040714383) (lf 8389615707) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 1376382) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 16175079633) (lf 9445872513900345000124)) (node (node (lf 9731956871) (lf 15772319828) (lf 9731956871) (lf 9731956871)) (lf 12550856883) (lf 53332690001999) (lf 3260715)) (node (lf 10268893331) (lf 12953575611) (lf 131407143297191) (lf 3539297)) (node (lf 12953329817) (lf 114362498449544) (lf 132507191877809) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 1744981) (lf 141303956250817)) (node (node (lf 10134659219) (lf 15033262176) (lf 10134659219) (lf 10134659219)) (lf 1098977826827436180) (lf 1585320401457250336) (lf 3522871)) (node (lf 1253401) (lf 141300197630113) (lf 68727060930661) (lf 3506545)) (node (lf 55528894341157) (lf 5436448837) (lf 2056437) (lf 12214255644))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 52232641372183) (lf 3350935)) (node (node (lf 46731190542357) (lf 16108052592) (lf 46731190542357) (lf 46731190542357)) (lf 104465886920854) (lf 1859683) (lf 3293511)) (node (lf 1270064574820999186) (lf 55531042086981) (lf 9298240007368015970476) (lf 3539325)) (node (lf 56628540137479) (lf 7449747535) (lf 16980549845) (lf 12080930868))) (node (node (node (lf 92918464454789) (lf 15301640259) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833321) (lf 14967070875) (lf 3490073)) (node (lf 954846693886673028) (lf 139101174472885) (lf 13134568226422339960868) (lf 3490133)) (node (lf 999903581619568790) (lf 56630687883271) (lf 1974385) (lf 116557896908816)) (node (lf 92919941079177) (lf 53331750412305) (lf 16980599003) (lf 16912769148)))) (node (node (node (node (lf 872488965) (lf 13087703092) (lf 872488965) (lf 872488965)) (lf 3020201997) (lf 8855446076609906966672) (lf 69826438225983)) (node (node (lf 13892968591) (lf 14228111444) (lf 13892968591) (lf 13892968591)) (lf 29140480991253) (lf 69825364418639) (lf 3309873)) (node (lf 12282175639) (lf 12819325111) (lf 130857387475110) (lf 3539301)) (node (lf 15101075617) (lf 647245) (lf 1153054011731837136) (lf 125354526933016))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 1531270608053633044) (lf 1157563659344281792)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 34638307680295) (lf 193520556703776) (lf 3350935)) (node (lf 1261025489527685140) (lf 1153027620231053472) (lf 68727060930605) (lf 3424627)) (node (lf 95119098552453) (lf 7315496973) (lf 2056419) (lf 14362001436))) (node (node (node (lf 7305658333200028598407) (lf 12885778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446959) (lf 1540282755446259734) (lf 3547567)) (node (node (lf 29139004465157) (lf 16913358972) (lf 29139004465157) (lf 29139004465157)) (lf 8254906427) (lf 1876069) (lf 3244363)) (node (lf 14698373275) (lf 11953940561512599404548) (lf 62129856897071) (lf 3441023)) (node (lf 100617059377319) (lf 7449862223) (lf 16443416757) (lf 1597603))) (node (node (node (lf 11342520453) (lf 16107724912) (lf 11342520453) (lf 11342520453)) (lf 132504104607913) (lf 139103053766869) (lf 3326235)) (node (lf 954862087250813060) (lf 1135012671898730668) (lf 1099004218327990436) (lf 3424599)) (node (lf 18143888220177) (lf 15503843527) (lf 62129856716849) (lf 126453501706256)) (node (lf 792726454291169416) (lf 12396644407632502292496) (lf 2072701) (lf 12886278208))))) (node (node (node (node (node (lf 1106053) (lf 15033761888) (lf 1106053) (lf 1106053)) (lf 483373) (lf 132506252353743) (lf 25502392428)) (node (node (lf 6198790635083801870468) (lf 1032259) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3959857203) (lf 1135030266232520916) (lf 3293473)) (node (lf 47830433718279) (lf 69823350956087) (lf 61029942616103) (lf 3318163)) (node (lf 53330676293661) (lf 127008023109831) (lf 13577312605488510992432) (lf 10200776728))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 6107619411) (lf 141304224751857)) (node (node (lf 6493974569610265067656) (lf 15772336214) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387137825643986964) (lf 15101321431) (lf 3506485)) (node (lf 12282159251) (lf 175926223028256) (lf 876643) (lf 3506535)) (node (lf 319523) (lf 1679555) (lf 1007715) (lf 16644243480))) (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 990909030104334484) (lf 3187075)) (node (node (lf 29138736029715) (lf 138553766936676) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973036613654) (lf 141302345375905) (lf 3506497)) (node (lf 720660063086346376) (lf 680003) (lf 132507057823917) (lf 3219847)) (node (lf 125906229502117) (lf 15906480325) (lf 1728691) (lf 1925148))) (node (node (node (lf 84122371432583) (lf 12885934144) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783081) (lf 118211594469526) (lf 3293453)) (node (node (lf 117108257235091) (lf 16107159664) (lf 117108257235091) (lf 117108257235091)) (lf 16845873339) (lf 59930430971941) (lf 3211601)) (node (lf 10805797015) (lf 14295801989) (lf 132507192058063) (lf 9663905808)) (node (lf 127004935774343) (lf 16040714439) (lf 2097401) (lf 15302156388)))) (node (node (node (node (lf 1204359) (lf 16107503728) (lf 1204359) (lf 1204359)) (lf 1433763) (lf 14027432081) (lf 139104127525053)) (node (node (lf 9887797121270329483268) (lf 125358553464916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282405043) (lf 1826911) (lf 3227943)) (node (lf 10256632912558071889926) (lf 11732417495893935570990) (lf 13208337187768711561254) (lf 3473761)) (node (lf 53330676293649) (lf 14027382921) (lf 141303419363565) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 16644472884) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 14295916691) (lf 141304224686273)) (node (node (lf 7674638256168252833928) (lf 14362329174) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846776247694688404) (lf 1008928926708973774) (lf 3424567)) (node (lf 14429642887) (lf 141300197744817) (lf 1925347) (lf 3408241)) (node (lf 1466531) (lf 1794243) (lf 811059) (lf 1335324))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 1098999269653250196) (lf 3260675)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 104465887019174) (lf 9445746397716005126304) (lf 3162439)) (node (lf 87971199107208) (lf 1728707) (lf 139104127590605) (lf 3441021)) (node (lf 8412526040113556504708) (lf 1695823) (lf 16712114389) (lf 1032220))) (node (node (node (lf 10268778631) (lf 14362894422) (lf 10268778631) (lf 10268778631)) (lf 132504104607919) (lf 14967087323) (lf 3375385)) (node (lf 117110136316053) (lf 139101174472891) (lf 13134568226422340206628) (lf 3391829)) (node (lf 14966513807) (lf 8412670172895966150788) (lf 1080995317913796814) (lf 100065222246416)) (node (lf 8486322024707362447522) (lf 8781650092566125265038) (lf 8389615675) (lf 2031651)))) (node (node (node (node (lf 1597587) (lf 100067638165556) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 15101206673) (lf 9445872513899808129212)) (node (node (lf 11745239183) (lf 131955623329876) (lf 11745239183) (lf 11745239183)) (lf 12282388627) (lf 69825498701911) (lf 3309867)) (node (lf 100615582834835) (lf 106115691372719) (lf 130857387704518) (lf 3391845)) (node (lf 15100813465) (lf 13289160840) (lf 141303419347153) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 12214362166) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 46734814781461) (lf 141303956119745)) (node (node (lf 10403094675) (lf 15772418144) (lf 10403094675) (lf 10403094675)) (lf 9002857884217955877012) (lf 193520556818464) (lf 3522875)) (node (lf 18143619768341) (lf 869299194305052832) (lf 62129722662989) (lf 3539313)) (node (lf 55528894275589) (lf 5436448781) (lf 2007267) (lf 12885426204))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 3416479)) (node (node (lf 29138736029701) (lf 2031723) (lf 29138736029701) (lf 29138736029701)) (lf 855784546461073558) (lf 6913040483) (lf 3342663)) (node (lf 1270064576834265106) (lf 46734412128261) (lf 1957999) (lf 3359103)) (node (lf 10846928735012479320070) (lf 6375989319) (lf 16980549813) (lf 12215148598))) (node (node (node (lf 9731907717) (lf 15302418532) (lf 9731907717) (lf 9731907717)) (lf 106114751766673) (lf 9224371956933029675162) (lf 3522841)) (node (lf 954862087250813074) (lf 139101174472877) (lf 1099008066820260036) (lf 3539285)) (node (lf 999903581619536014) (lf 12027664488512300269574) (lf 62129856946257) (lf 117657408552976)) (node (lf 97318121808009) (lf 62128917192781) (lf 16980598971) (lf 1335422)))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 1728595) (lf 1720444884832075870)) (node (node (lf 26939175837705) (lf 123159664394326) (lf 26939175837705) (lf 26939175837705)) (lf 1387137825643986964) (lf 12913288357932669026382) (lf 3375413)) (node (lf 14429659287) (lf 12819292335) (lf 1071983720075411622) (lf 3359079)) (node (lf 123705863905425) (lf 745549) (lf 1153054011731837104) (lf 126454038577176))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 1531270608053633044) (lf 1157563659344150720)) (node (node (lf 14161207443) (lf 15033417824) (lf 14161207443) (lf 14161207443)) (lf 34638307581975) (lf 141302345490641) (lf 3375425)) (node (lf 1261021641035644936) (lf 1153027620096835744) (lf 68726792429645) (lf 3539315)) (node (lf 125905692598437) (lf 14027432133) (lf 2056403) (lf 15033171996))) (node (node (node (lf 1122313) (lf 15772155968) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 12617996332616565440534) (lf 3383707)) (node (node (lf 46731190509573) (lf 1032299) (lf 46731190509573) (lf 46731190509573)) (lf 8254873627) (lf 59930430972003) (lf 3260747)) (node (lf 10477894764999764770828) (lf 14295867589) (lf 69826572574799) (lf 3473791)) (node (lf 96218610196615) (lf 14027448519) (lf 17181909236) (lf 14227767331))) (node (node (node (lf 92919001391241) (lf 2031683) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 123709890928845) (lf 3440925)) (node (lf 1237015) (lf 1564735) (lf 9003074083391570215076) (lf 3473751)) (node (lf 35736342732825) (lf 13893165191) (lf 62129722695729) (lf 131951059927056)) (node (lf 92919873962120) (lf 12396716465226540220432) (lf 208915598884972) (lf 1376323))))) (node (node (node (node (node (lf 1204357) (lf 15302197348) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 123709085573265) (lf 141304224653533)) (node (node (lf 15944059559941) (lf 1597566) (lf 15944059559941) (lf 15944059559941)) (lf 3557187603) (lf 1135030266232520908) (lf 3178789)) (node (lf 47832447000599) (lf 69823350956079) (lf 61029808136231) (lf 3375457)) (node (lf 35736342700049) (lf 127008023044231) (lf 13577312605488510795824) (lf 10939990040))) (node (node (node (lf 4630683653) (lf 12080472116) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 5839151123) (lf 141304224751841)) (node (node (lf 7674566190327676371080) (lf 131955757547606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 169328347742228) (lf 15101321423) (lf 3522869)) (node (lf 14429642899) (lf 1441187619047604256) (lf 1007723) (lf 3539303)) (node (lf 417827) (lf 1794253) (lf 1007699) (lf 138548666662936))) (node (node (node (lf 4764917767) (lf 16644489270) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 1098999269653364884) (lf 3195139)) (node (node (lf 46730922074131) (lf 15301853284) (lf 46730922074131) (lf 46730922074131)) (lf 11437260579116744491030) (lf 1153045214564942032) (lf 3522881)) (node (lf 720660063086346376) (lf 811075) (lf 139104396091597) (lf 3375485)) (node (lf 125906229436549) (lf 15906611405) (lf 1126034062429536434) (lf 16107044892))) (node (node (node (lf 92918464454791) (lf 14227767363) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 122060220711062) (lf 3326221)) (node (node (lf 117110136283283) (lf 16913465468) (lf 117110136283283) (lf 117110136283283)) (lf 16845889723) (lf 57731139018789) (lf 3244369)) (node (lf 12819112091) (lf 15369543813) (lf 132507192058031) (lf 10939924496)) (node (lf 127005875364007) (lf 13893165199) (lf 17181909236) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 2031784) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 132506252353741) (lf 9445872513900345131228)) (node (node (lf 112161729937549) (lf 126458065109076) (lf 112161729937549) (lf 112161729937549)) (lf 12550840499) (lf 53332690034775) (lf 3309863)) (node (lf 10256777027746147745798) (lf 11732696719070832541742) (lf 13208364209916567142438) (lf 3490145)) (node (lf 10625612834976674545680) (lf 13960265924) (lf 141303419363537) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 14698602707) (lf 141304224555201)) (node (node (lf 1543675923) (lf 125359358771296) (lf 1543675923) (lf 1543675923)) (lf 1098981675319574692) (lf 1843297) (lf 3473719)) (node (lf 14429905047) (lf 141300197728433) (lf 2056427) (lf 3457393)) (node (lf 1859747) (lf 1053962173398220994) (lf 679987) (lf 1376284))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 1761367) (lf 3293443)) (node (node (lf 15944596496389) (lf 15436071014) (lf 15944596496389) (lf 15944596496389)) (lf 104465887019158) (lf 1153045214564843680) (lf 3211591)) (node (lf 87971199090824) (lf 1859779) (lf 139104127590573) (lf 3473789)) (node (lf 1368103) (lf 5436465223) (lf 16712114357) (lf 1376419))) (node (node (node (lf 11342520455) (lf 15033172035) (lf 11342520455) (lf 11342520455)) (lf 106114751766697) (lf 16846135515) (lf 3408153)) (node (lf 117110136283269) (lf 139100906021045) (lf 13134550210374361710628) (lf 3424597)) (node (lf 855771900466610318) (lf 1630279) (lf 1080995317913600174) (lf 105562780467216)) (node (lf 8486285992611741450374) (lf 1712209) (lf 8523833435) (lf 2031779)))) (node (node (node (node (lf 873787397950718084) (lf 105565196386356) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288702989) (lf 16174948497) (lf 9335178535360133824700)) (node (node (lf 13892722831) (lf 16644735060) (lf 13892722831) (lf 13892722831)) (lf 12550824083) (lf 69825498701903) (lf 3326251)) (node (lf 118207768879251) (lf 12953575607) (lf 130857387704486) (lf 3424613)) (node (lf 12953329809) (lf 13960265864) (lf 141303419347121) (lf 117657945423896))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 186922681647172) (lf 141303419248833)) (node (node (lf 12013707411) (lf 131956428636256) (lf 12013707411) (lf 12013707411)) (lf 1098981675319459988) (lf 1585320401457250336) (lf 3277119)) (node (lf 10330320810210796666888) (lf 1153027620231151792) (lf 62129722662957) (lf 3359091)) (node (lf 10773348923200854310916) (lf 7315497029) (lf 2007251) (lf 1597468))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 1540282755446358038) (lf 3449251)) (node (node (lf 46730922074117) (lf 2031851) (lf 46730922074117) (lf 46730922074117)) (lf 1531963) (lf 15504023779) (lf 3162443)) (node (lf 12550627475) (lf 55531042021381) (lf 69826572574823) (lf 3383707)) (node (lf 10847144907794593103878) (lf 7449731143) (lf 16443547861) (lf 12886237248))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 132504104607917) (lf 123709890978005) (lf 3244315)) (node (lf 7822230218758660702340) (lf 139100905971885) (lf 1099008066820260004) (lf 3359063)) (node (lf 999903581216882830) (lf 12027736546106338197510) (lf 62129856946225) (lf 123154966773776)) (node (lf 792726454291169416) (lf 62127843418129) (lf 16846119099) (lf 12080971828)))) (node (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 7315234829) (lf 5839167571) (lf 1720444884832075838)) (node (node (lf 44531361882121) (lf 125358687682646) (lf 44531361882121) (lf 44531361882121)) (lf 169328347856932) (lf 123710025195735) (lf 3391797)) (node (lf 100615582834823) (lf 1581121) (lf 62129454243941) (lf 3408231)) (node (lf 123708011454617) (lf 745551) (lf 1085498367919390896) (lf 10201423896))) (node (node (node (lf 1543577607) (lf 125356540198966) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 186922681532436) (lf 1157563658807279808)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036711974) (lf 141302345490593) (lf 3408193)) (node (lf 1261025489527685128) (lf 1597507) (lf 68726792429613) (lf 3252619)) (node (lf 99517145063557) (lf 14832771277) (lf 2056371) (lf 15301640220))) (node (node (node (lf 13745036271623) (lf 131954281152576) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446957) (lf 118211661586583) (lf 3178761)) (node (node (lf 46732801187861) (lf 1925246) (lf 46732801187861) (lf 46732801187861)) (lf 11585104751532957909018) (lf 57731139264549) (lf 3293515)) (node (lf 1279039888305635348) (lf 15369609413) (lf 69826572574767) (lf 3506559)) (node (lf 127005338443943) (lf 14966989007) (lf 17181909236) (lf 14228414548))) (node (node (node (lf 10268844169) (lf 2031811) (lf 10268844169) (lf 10268844169)) (lf 8855301943827497320592) (lf 139103322218709) (lf 3490077)) (node (lf 30238247673875) (lf 35738356244535) (lf 1099008066820014244) (lf 3490135)) (node (lf 53328528777241) (lf 15503909063) (lf 62129722499121) (lf 16644177936)) (node (lf 96768366002312) (lf 15101206735) (lf 208915598884972) (lf 1597608))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23b61b8849308a9 0x12d433887410e15 0xada477c13b0e17 0xb3a156c2ad0b72) (w 0x17a431042b7851a 0x23ce20f845691e3 0x1c5247ac5a70c41 0x23de39687158e96)) (q (w 0x19b432e86f708b5 0x18642d9861491f3 0x186606c82a08c2b 0x1d5c37b48fb8506) (w 0x23fe3ab86a891fb 0x4ec16089018cda 0x1d2c3a449038506 0x17f4483c709120b))) (q (q (w 0x14f4485c4b51213 0x13e42da84fe921b 0x191434381b689f3 0x145a27fc0030c86) (w 0x41c09d46878b86 0x24462ab861e921f 0xb02489c8fd0cd9 0x245e31089158b52)) (q (w 0x195c32c875b0d62 0x115a48cc6fb0dfe 0x16dc222491b8b5e 0x107c21c4445889a) (w 0x24763ab8754889b 0xde4233491f8e8e 0xd9422449218946 0x16cc492c0ef1247)))) (q (q (q (w 0x241439649278b7a 0x24ae2c185fd1253 0x16bc496c0d10541 0x173c2ea88e6925f) (w 0x18a431388549263 0x22ec31a88629267 0x6540a649339266 0xc4c18c8210926b)) (q (w 0x24de0c9814c8633 0x179a49cc4d50a11 0x1baa2f3c6270b92 0x218249dc6f70eae) (w 0x19f249ec8b90336 0x58c49fc6a10e82 0x16c214ec29d1283 0x1bac39bc65d0e6e))) (q (q (w 0x25163a586be9287 0x251e475862910c9 0x1d544a4c7570e0d 0x17724a6c4b91297) (w 0x1d04350494f8b9a 0x254e31885e492a3 0x255632c870f0971 0x251c47449578d8a)) (q (w 0x1c8c39886fc92b3 0x19e439486dc92b7 0x23fc34e495d8742 0x25862f2884692bf) (w 0x1c244b1c74b0dd9 0x25264a486f692cb 0x1bb432a87090975 0x25a60f1851892cf))))) (q (q (q (q (w 0xdfc28c496b86fe 0x1e5c4b5878892db 0x1c3a4b5c78d0f3a 0x251434f496f8e22) (w 0x5524b9c32112e3 0x119216ec46b05ba 0x17a430e446b86fe 0x25de3a086ee92eb)) (q (w 0x25e60b1843d0cfa 0x18724bdc4a508c5 0x1d2c384497d8b4e 0x26061ae844292ff) (w 0x260e13781b90401 0xca24c2c5e90c3d 0x12ec38786590d8a 0x261e1c084668e1f))) (q (q (w 0x17a44c4c3050c41 0x26363ab86bc9317 0x19744c7c6bd0651 0x264e30f89918eaa) (w 0x4324cac7570e8d 0x23fc35e410d8cd2 0x265e13782108cd3 0xcf24ccc35d0889)) (q (w 0x104c268499b84f6 0x267e14182a2933b 0x16a4142861d061d 0x268e3ab872a9343) (w 0x26962e785c9105d 0x269e40a80ed1071 0x18424d4c9a50bc5 0xca24d5c5b90b7e)))) (q (q (q (w 0x196433f49ad8cd2 0x17242e988968cff 0x1a5438286de935f 0x20b24d8c2070742) (w 0xb424d9c5d50b92 0xa4415849b583c2 0xe0400b49b781ce 0x26ee31485e49373)) (q (w 0x26f62ea82f30c25 0x1a5e10386530d2d 0xb4a4dfc8f508a9 0xb3a4e0c31703c2) (w 0x17d410849c3852a 0x271e2ab8622938b 0xe5a4e4c28d0561 0x8424e5c395077a))) (q (q (w 0x1d2c34f49cd8442 0x1fbc43f8016939f 0x274638886a490ff 0x1cc437849d38de6) (w 0xe0423246f18e32 0x275e0ed82d293ab 0x188a4c6c98d0ea9 0x147c49549919322)) (q (w 0x27662f485330aae 0xa944edc5af0879 0x277e4b3843e93bb 0xb3a4f0c7110de5) (w 0xd2c4dc49e3862e 0x279613d82009373 0x7f24f3c5c508c9 0x261a4f4c1a90356)))))) (q (q (q (q (q (w 0x129423349eb893e 0x27be3ab871c93db 0xb424f8c5ef0c41 0x17cc23a49f38b8a) (w 0x27de24084c693eb 0x1d5234ac695040d 0x27e630f89a39346 0x15c24fdc1e503fd)) (q (w 0xf0c1d749fd87ca 0x133c26883e308da 0x28062dc860e93ff 0x280e2a482730b45) (w 0x1f52502c8f508ad 0x281e0d581ad05a2 0x282608f8115002d 0x212a505c27b03fd))) (q (q (w 0xc92504c8871412 0x25443a64a0d8cd2 0x34430082a1141f 0x284e3a0874c9423) (w 0x178a50aca0f0c01 0x1fc0a34a178b9a 0x286e0f188029433 0x60c25b4a1d9076)) (q (w 0xafc47f8746943f 0x28862f483050c02 0xafa511c305057d 0x1d22506c305141a) (w 0x289e1928a25928a 0x12b2514c1e31001 0x5d40b783e308e6 0x11ce1b184fa82df)))) (q (q (q (w 0x26fa256c5af0541 0x195c32c875b0dfe 0x125415f86ad0d62 0x1d0437d49bf860a) (w 0x28ae22a875b0df7 0x26fc2d485af1312 0x1d0435649bf892a 0x1cfc32446ad8eb6)) (q (w 0x28be0018691145b 0x13d427d822d0aa5 0x89c11682009463 0xbdc1084a338aa6) (w 0x28b436d4a3585de 0x12c2516c3a10006 0x1d2430049099212 0x241c3004a378caa))) (q (q (w 0xa7a51dc4bb1473 0xa341594a3d8506 0x18042f487a8947f 0x290e24a84549483) (w 0x13d2039c0730401 0xc141944a458a9a 0x292614182be948f 0x1942525c94b0c41)) (q (w 0xa4405f46518ca6 0xc6c1148210817f 0xa3415b82b30562 0x29364b784b08ca7) (w 0x23f43a34a4f8ebe 0x1ea424a8a4108aa 0x2946257863e9483 0x107c2e48a410f4d))))) (q (q (q (q (w 0x294e38886fe9483 0x29042f14a558d62 0x285c3ca837f0f2e 0xa4c1084a4186de) (w 0x29663a3860094af 0x115452dc6f70cba 0x292252ec5e9083e 0x37c21c4a5f860a)) (q (w 0x298e2e785de94c3 0x1a7a532c5e90c01 0x241c25d497f92fe 0x299e4b284b4920f) (w 0x21124bfc97f0541 0x1802534c83f0a66 0x25c41924a6b944e 0x1132537c2a114db))) (q (q (w 0x28e425a4a7181b2 0x29d64a484b494e7 0x17fa514ca291071 0x29e61958a77944a) (w 0x116c53dca550585 0x29f624a81070506 0x17fa53fc53b0bfd 0x196c33a45778aee)) (q (w 0x2a061bf883a8ceb 0x177a541c0d30f61 0x25dc3a64a858b96 0xd442fe843f150f) (w 0x2a2627b84fb0a62 0x1804545c5a70871 0x19643a686f3151b 0x2a3e35086a50cae)))) (q (q (q (w 0xa548c4ad0871 0x10e2324c64b0c92 0x16bc325c6570dde 0x2a3c30082a10e9a) (w 0x2a4e2e584f48caf 0x107c21c893b1485 0x2a5e06c8656952b 0xaba54cc5310b3d)) (q (w 0x196c3594a9b851a 0x14cc319882a8d67 0x267a54ec823102e 0x196c353499f81b2) (w 0x1a9e51782068cb7 0x16a4517ca8f0541 0x2a5e54b80d9153f 0x1a441034aa18fee))) (q (q (w 0x2a8e54384388d23 0x169c2fe4aa58bfa 0x2a9e37587470872 0x2aa640981e31095) (w 0x84236dc6db0741 0x28943024aab85d6 0x10dc2d38600944b 0x2ab632a86ed0e92)) (q (w 0x1c34397c7310e5d 0x2392557c4bb0b16 0x19ba558c8eb0c4a 0xac2559c69f0e96) (w 0x8a41584ab5806e 0xc144d68a22956f 0x2a0e06c8a82935b 0x288c55cc5a91311))))))) (q (q (q (q (q (q (w 0x2aee32e86a90eaa 0x1ed255ec54f09ed 0x188255fc18b02fe 0x258c3374ac18b52) (w 0x191432180029587 0x2b160f188108c87 0x1f2a563c17f0f95 0x19b4563813b01a6)) (q (w 0x41c22c86f70cba 0x2b1420f836f1092 0x2b161bf88ab1482 0x1162563c8fd0d39) (w 0x2b26083890f1226 0x5fc25a4acb883e 0x2b3e53d8458959b 0x2972550c5cf1541))) (q (q (w 0x3f422d4a5d892a 0x2a860f18aa095a3 0x2b4e2e78a97103d 0x17f454e89bf1061) (w 0x1d1c35882c30b52 0x1bdc37f865d0cb2 0x2a5c40a810708b2 0x172c5508ad3083e)) (q (w 0x1bfe0e7836f0b9e 0x2a7621c8ac30275 0x2b142f286ff0bc5 0x10da37fca4106fe) (w 0x34c3da4aa186a2 0x1bdc32e86eb0872 0xdbc419810708b2 0x1bdc22c4ac5883e)))) (q (q (q (w 0x78c3fd4ad38cba 0x214c5628a4095ab 0x2b5437f862906fe 0x18a562c6ff0c52) (w 0x19c2322c6450cbe 0x2b5636086718e82 0x78c3d74ad78276 0x1ecc4df87cc95b3)) (q (w 0x2b140e7836f15b2 0x125453a8a4295b3 0x34c5658aa914eb 0x62c1b7841f15b2) (w 0x286c554ca41158a 0x15ec25d4a1b86fe 0x195435f87090652 0x16a421c861f0dda))) (q (q (w 0x286c41d83051446 0x22b4562818b039e 0x18941bf8aa9114e 0x1aa452080d30dfe) (w 0x288c50e47558eaa 0x2b140e787550b5e 0x1aa41bf8aa9115a 0xe8432286d68eab)) (q (w 0x12441fa83f90c8b 0x12ec01f8021092e 0x4ec0a0843f096a 0x197433686eb0e0e) (w 0x2b140c580d30eaa 0x22b4451886b1482 0x18941bf8aa9114e 0xdfc55487bb0dfe))))) (q (q (q (q (w 0x1d5620f8a428cbb 0x177a376c9450dd9 0x197637f85c90cba 0x4fa37fc37f1111) (w 0x17242f149139226 0x286e2bd84b8928b 0x287632a869f0541 0xb0a554c5cf0bc5)) (q (w 0x13ea562c4590b5e 0x16bc22c4acb86d6 0x1aa437b8ac495b3 0xcac56a813e8d53) (w 0x17a41828a6a958b 0x196632c875095b7 0xb3a53eca7d1135 0x29f45144add8b72))) (q (q (w 0x207452081cf06de 0x197437f865d1552 0xbf407e816e8cbb 0x18020b7c2bf0586) (w 0x1d2437fc2a10b52 0x1c2432ac6550d3e 0x19cc4e882a08d3f 0x12e2514c13b13a3)) (q (w 0x1eba520c45b1292 0x17a44094a7d9422 0x200c24a881295bf 0x1d4435286fe95c3) (w 0x197650b865c95c7 0x2042572c0df1529 0x2982573c5e30b92 0x1f2a4b3c41f12ce)))) (q (q (q (w 0x1bdc3ab86eb14c2 0x532574c7550def 0x2ba44754aeb8322 0x22641bf88ab083e) (w 0x26a42f185c90b9a 0x37c5174ae986de 0x3040bc8148945f 0x28bc3e68a9514ea)) (q (w 0xdbc0e78acf01fa 0x1eea576c41f0506 0x2ba432e8aed145e 0x20c0f54aed8506) (w 0x5bc07e824d126e 0x1d2c3ab86ab0d52 0x6ac0e787490e8e 0x18040c9805906de))) (q (q (w 0xdbc0e789bf10a2 0x226c2f48283095e 0x5c20b7c5cd1112 0x2bb40b746a9816a) (w 0x5be1bf8ae90cba 0x20e44258a5d1501 0x1734574836f02de 0x1d5e060843882df)) (q (w 0x12340b588f50292 0x118c40149bf85fa 0x1d043ac86ef137e 0x18043a4874d0e96) (w 0xdbc400881314ba 0x2b7456f85cd0b6e 0x29b414f46ef8236 0x26fe29985fc8e93)))))) (q (q (q (q (q (w 0x19740b781e30ddd 0x10a4231416f95d2 0x5be0b785e28cbb 0x1d92377c083029d) (w 0xc9a536c18d030a 0x295422c4a8184c2 0x2b7e50b885094ab 0x1ec2576ca171111)) (q (w 0x1d444df4aef830a 0x9841fc870e95e3 0xdbc52e88308e1f 0x207c50b881d15d2) (w 0x2aaa0b7c16f06fe 0x8a417d4aab85e2 0x5be554816e8453 0x2ba630e89a30b09))) (q (q (w 0x13224afc95f0541 0xf1427b4af3894a 0x1d343024af589f6 0x1f32350c6a10e82) (w 0x1a841508af781be 0x204c0f1884b0506 0x1734463889b0a66 0x189c47585e30b96)) (q (w 0x5bc45e863111ca 0x2aa44184af98bca 0x2a1c21b4af995f2 0x2b5e56b832a95f7) (w 0xb3a57ec17d0655 0x2a1c3004aff8236 0x1612581c44d1603 0x16ac28449f993f2)))) (q (q (q (w 0x9ac5554b0588b2 0x1132583c33b0672 0x8841574b0981a6 0x2c2e11386110b7e) (w 0x1872586c0950155 0x268c2c44b0f8aae 0x2c4e3a0875a9623 0x1c5a58ac6310bbd)) (q (w 0x2ad454d4a139426 0x127c2304ab5851a 0x10c42324b17885e 0x4a443f4b198252) (w 0x24ee49d84389637 0x265438e4b1d91e6 0x1354299850b0bfe 0x265655186008e3b))) (q (q (w 0x2c7e0698aa38bd2 0x2c8602b805905a1 0x2a6c059803710fd 0x15ba591c28d0562) (w 0x158c4d84b2587ca 0x16ac2864b278ac2 0x2cae26b85169653 0xb3c596c24b03dd)) (q (w 0x2cb2597c5c513e6 0x119416882cf1642 0x155c38e4b2d8246 0x23dc2c24b318bd2) (w 0x277606f89dc9667 0x134259ac5a50a11 0x2ce62408b378812 0x10f4301ca870c05))))) (q (q (q (q (w 0x2cee1a9853d150f 0x13aa38bc7410e2d 0x2c4c39046f18de2 0xcf413b83189627) (w 0x1cc43914b3d8672 0x2cfe25284ce8e47 0x2cb65968123140d 0x2d0624682fd11e1)) (q (w 0x52238cc7310e31 0x178a398c14d005a 0xb841144b438b96 0xcea114c2b30562) (w 0xbc45558319048a 0xcf413a8318968b 0x25412a4b478672 0x2aac5a2831904d6))) (q (q (w 0xb3a12acb4705e2 0x2d2617e8b4581fa 0x11625a5c1e70599 0xd441c84b299652) (w 0x2d3e2a08610969b 0x2d4644a8557111d 0x27325a9c22b0159 0x14428c49cd848e)) (q (w 0x2d5e076844896ab 0xaba5acc03109f5 0xaca5adc5b50b86 0x16825aec5b50b86) (w 0xf2c0484b5f8826 0x1946328800296c3 0xaca5b1c0930155 0xb325b2c5d9038e)))) (q (q (q (w 0x92c1684b67849e 0x8445b4c28d056e 0x13542854b6b8bea 0x2dbe1c1839696db) (w 0xb4a55bcab70565 0x1b1a5b8c1cf05fa 0xbf416646c78d92 0x194e5b4865296e7)) (q (w 0x2c7a5bac413072d 0xc6419d4b1f883e 0x1541664b778336 0x2dee589862296f3) (w 0x111a390c7410e41 0xd7c27a4b7d88fe 0xbb41084b7f8a86 0x135c28a4b8185ea))) (q (q (w 0x2c7620f8b1c9707 0xc9a5c2c31705a5 0x18125c3c533144a 0xcf232cc6f30cb2) (w 0x7b2379c2f104ee 0x14bc2fc41ed8356 0x15c629585708a5f 0xe222b6c52b0ad9)) (q (w 0xd3c26c43898696 0xdb61a4836c89b3 0x7c20f5c1ab03d5 0x6ac0f741f18356) (w 0x15be295856e83df 0x154a2a8c5290aa1 0x6a40e545538a52 0x7260d481c88397)))))))) (q (q (q (q (q (q (q (w 0x27f20e6c1a90399 0x173c54d45f98a56 0x28fe2e78a3e93fb 0x2c924e6c1a91399) (w 0x6940ec4b258a56 0x7560d281d483b3 0xd6a0d2c1a503ad 0xd0c1ba41d78682)) (q (w 0xdd61a1837686b7 0x6da1acc34106b1 0x4ac4e041b78346 0x270603789fa86ef) (w 0x11ca4fdc7f51411 0x174455e44738bae 0x2af62eb8aca9413 0x2c2a565c5db16ad))) (q (q (w 0xd244ff4b0b85ee 0x14a62948a3293ff 0x2d1a519c0df0cad 0x147c5984b47832e) (w 0x2c9e2918b269663 0x1c7212ac19704a9 0xae4596471d8a3e 0x268614189a0965b)) (q (w 0xa0d1c1a309fd 0x191c00144ff8c9e 0xe32680028c8f 0x90a103c693040d) (w 0x1ad416f42438d32 0x193636b83a085bf 0xe82327c6d90741 0x1b7c1d046938dba)))) (q (q (q (w 0xe8637083a08d33 0x16c235ac7390b61 0x1cf42d846d78e76 0x1ad63a586b48b63) (w 0x19ca36bc7410dad 0x1b2434046738e22 0x90e36482428d03 0x1b3216fc6c905bd)) (q (w 0x1d0c32646c98e86 0x191e3a286468c9b 0x1982327c7450c9d 0x1cfc34446618e7e) (w 0x1a3639f868c8d13 0xa366c73f0da1 0x1ca410340038e52 0x1a4e3948692840f))) (q (q (w 0x1a12332c7050cc9 0x1c1436946858e0a 0x13fe38284fe8da3 0x19ea34cc7050d31) (w 0x1aec333467b8d76 0xea61d480168ccf 0x5a1a6c34d002d 0xcfc00b43498692)) (q (w 0xd2e1a58016867f 0x5a1a7c34f002d 0xeb400b43a5874a 0x1aee3ff8016875b) (w 0x5a369c875002d 0x213c00b46d990d2 0x1b7e44180168dbb 0x5a370c887002d))))) (q (q (q (q (w 0x21b400b470590f6 0x1ca641b80168e23 0x5a39cc877002d 0x21c400b473b8f26) (w 0x1cfe40d80168e7b 0x5a3a0c771002d 0x541d740178f6e 0x1d0e3ed83ae802b)) (q (w 0xeba005c00b075d 0x1fa43a140118022 0x13660d784d8875f 0xd3a19fc7d9067d) (w 0x173c55a434f835e 0x1aee3e786ba8e87 0x1b62369c7e50da5 0x1f5c36e46d98fbe))) (q (q (w 0x1b7e3f986de8dbb 0x1c12370c7f50dc1 0x1f8438847058fd6 0x1ca63ea87288e23) (w 0x1cea39cc7e70e71 0x1f8c39e473b8f0e 0x1cfe3e9873e8e7b 0x5a3a0c7670e81)) (q (w 0x175458540178f5a 0x10b41b2834c8e8b 0x174c23f8447088a 0xa1c14286a68e97) (w 0x1d9e1b183988d4f 0xbc0e547718826 0x21fa3c9c2b3156e 0x235c0058011002a)))) (q (q (q (w 0xcac32a86be8f5b 0x1acc16047b781be 0x9cc17c47d58ec2 0x185430785a30bea) (w 0xbea3ecc5d10a82 0xacc27b828f0a8a 0x7042ec8b5d055a 0x154411886128fb7)) (q (w 0x7f411081cc8fd3 0xaca3ffc1e51382 0x1aea40dc1c10522 0x209241bc0e501d6) (w 0xaca427c82b0aae 0x17541468869837e 0x1fa63f4860e90db 0x25e2438c405098d))) (q (q (w 0x23ca43ac357010e 0x78c28b48779232 0x1a8c38c84ec90f7 0x221e18a833a9107) (w 0xd6255ac037055d 0x108451643598d96 0x276c1504b0b8846 0x27125abc9cf12c6)) (q (w 0x271630a8613044e 0x84232bca9f0cad 0x1922135c27504d6 0x12444f8427581fe) (w 0xfc41fa83a093e3 0x2e2629a8582953f 0x44608880030cd5 0x27c45c5c94b0969)))))) (q (q (q (q (q (w 0xa2c1604b8d8922 0x278a5c8c0ff171f 0x211c1468b93825e 0x2e5e24884b4972b) (w 0x258c48e88f50871 0x2e6625a87090e0e 0x184a5cdc5550b11 0xdf41c84b9d8bea)) (q (w 0x2e862418980973f 0x2e8e25584a90f59 0x2e840978ba588c6 0x30c27f4ba78852) (w 0x13542ab85088187 0x4400a86dc9753 0x443704bab8016 0x12ea5d6c8df0016))) (q (q (w 0x40c13a4baf87ea 0x261e096898684eb 0x1c1c359891d122d 0x17a44df49178e26) (w 0x275609689d49763 0x18025d9c4ab08cd 0x176c4924bb58bda 0x49c096887e924b)) (q (w 0x2c6e0988b1a976f 0x2ee611c823b0c3d 0x2eee1a28341086d 0x2ef611c823b0c45) (w 0x2efe1fe864d0dc5 0x28d2292c52509d9 0x14ae0d5852b049e 0x2f0609881290dbd)))) (q (q (q (w 0x2db25e1c0470a19 0x2c2a11dc23b046e 0x2eec21c843f06a6 0xf541ed8508978b) (w 0x2f0e0228bc287b7 0x2a6a5e3c4d509d5 0x111a5e4c5d505e6 0x148c30e4bcb8852)) (q (w 0x176c44c4bcd8a4e 0x2f461bf8514979f 0xd22292c5210a49 0x17545e74bd38076) (w 0x2f4e0d48bd2979f 0x119a5eac12f05a9 0x21745d54bd7891a 0x1b9e37383fc90bb))) (q (q (w 0x187a5d5c36f17ad 0xf0c2434bd78be2 0x541a54bd98892 0x159c0f3851697b7) (w 0x2c008871097bb 0xc3a452c8a5002a 0x2c6c231430f8d6e 0xe04098846497bf)) (q (w 0x19c4360832497c3 0x2b5656a814097c7 0x2f965db8ba308cd 0x23fc48e8ab90581) (w 0x2f9e48e86209573 0x13aa5f4c5f30f59 0xecc2fe8a139426 0xdbc2334beb8a7a))))) (q (q (q (q (w 0x2fbe1bf839697db 0x2fc6200840b0f59 0x29925f9c3ab090d 0x17d43084a27944e) (w 0x10dc27185fc97eb 0x2e2e5c588f097ef 0x84451a85490c21 0x2fee2f48a7297f3)) (q (w 0x1c9a5fec01117a5 0x29dc1924bff8d66 0x125c248869894ef 0x4fc48082c49803) (w 0x125c24886da9203 0x30160698b989807 0x237e46f80151759 0x2eb625484ab10b9))) (q (q (w 0x2aaa603c673026d 0x2d1c12a8b0704a2 0x9b41084255832e 0x6a4157426d84ee) (w 0xe045ed4277835a 0x443824b0786f2 0xb025a3c8d3002a 0xd2a5edc6bd11fe)) (q (w 0x10a44924c0981ce 0x30361b083989817 0xcaa607c5eb0bf9 0x1182512c53b144a) (w 0xe52608c3790956 0x12ea609c9cb06da 0xc1455c4c158e26 0x145412781ea9573)))) (q (q (q (w 0x14b426c41eb8a32 0xe5c018838e89b3 0x305e1b6838e8a5b 0x263e1828ab9131d) (w 0x2cba55cc0e70891 0x117e15c845f140e 0x12d44b2c9650871 0x2ad655a82b0940f)) (q (w 0x119a597c04d0721 0xd3260cc3810262 0x252c30e4c1b8862 0xc745a5494b896a) (w 0x30761f0856e9697 0x12e260fc23b0651 0x1241ad43db87b6 0x308e0e982c29843))) (q (q (w 0xf4e1e983cf0a11 0xac05443db87b6 0x76c166402b8156 0xd5c06b843e8153) (w 0x145457c8516984b 0x122c1d3848495f3 0x72e1b181ca890b 0x1792245c17f1215)) (q (w 0x61425a4c278c66 0x30ae1ff84ce9853 0x17a45744c2d894e 0x24144df4ae98aae) (w 0x242618c759185f 0x2ac11280330792 0xf8c1c44033814e 0x30ce2e684488793))))))) (q (q (q (q (q (q (w 0x27e629985e913f1 0x534071806d0d75 0xdfc58c4c358292 0x1e4074814e986f) (w 0x1aea61acc351873 0x30e461a81130232 0x18ac3074c358fee 0x30f623f84449877)) (q (w 0x2a1a61fc5410c1d 0x2d52543c5a50b56 0x23f422b4b55809e 0x284c3024c418e0e) (w 0x310425a4a138a66 0x310e09184629883 0x17a451bca370eb1 0x29ca478c8f1188b))) (q (q (w 0x1c244b18a610b4e 0x1c40a74c47896a 0x312e31485e09893 0x1782626c8fd11e5) (w 0x2a7a627c5c90c4a 0x199c0464c518cce 0x314e036834c8ccf 0x315613083f9155d)) (q (w 0x44c08c80710d75 0x53262bc149029e 0x1940c88c598232 0x524026814e80cb) (w 0x31762d38c4098b7 0x13ea0e5c3650395 0x1b2c0eb4c5f96ba 0x241c30241d78c86)))) (q (q (q (w 0x2541f780aa8d97 0x14540b78516920f 0x318e18e8afe98c3 0x2a4a632c4d709ed) (w 0x9445b34c6789ae 0x31a6214846496cf 0x1aea0e5c1cb0889 0xada635c0ef01ce)) (q (w 0x12d25bcc28d16f2 0x135c6304a4b9496 0x31be06c843898db 0x1432638c55d0c39) (w 0xdfc1c7495b92b6 0x268e4d1858298e7 0x110a63ac557161e 0x9ac19a4c778852))) (q (q (w 0x5440af426b832e 0x31ee1b1844298f3 0x2c1647e89ef1609 0x1852626cc4d0cd9) (w 0x4c46344c7d88fe 0x135428f84ec98ff 0x123c2128c409903 0x321608384589907)) (q (w 0xa82643c4d70b8d 0xe42234c898506 0x32362e68c8b8886 0x4ea647c0d10275) (w 0x34c21f4c918316 0x125418289189927 0x325e2bb861e992b 0x1afc3ac87470646))))) (q (q (q (q (w 0xd1414186b50e6e 0x326618285e9068e 0x30a257dcafb14c9 0x274c1504c9b892a) (w 0x5d61298174993b 0x1322129c413098d 0x10542644c9f8332 0x328e1bd85149943)) (q (w 0xd14141873714b1 0xd8c2244347868e 0x329606f82a094b3 0x72240dc5d91035) (w 0x20c0a54ca7845a 0x305e2968c169953 0x11ca655c689036d 0xd8c27c4cad89ae))) (q (q (w 0x2df62e98b7c995f 0xce2658c65b0e35 0xf8c2324cb38326 0x64450c4cb588c6) (w 0x32de35a86aa9433 0x32e60c8807d0289 0x32ee35f89631925 0x32f622383c30891)) (q (w 0xc925eccbd9088d 0xdfc4e54cbf97b6 0x330e31a85e49983 0x118a662c47d0889) (w 0x10a4663c46100ae 0x332e2a084f69993 0x160a666c05508c9 0x1962275c4eb11ee)))) (q (q (q (w 0x219c4398bbb0a66 0x36421d48738b96 0x131a47bc341068a 0x12544c54ccf894e) (w 0x29662eb8a5899a3 0x10a45d0c5d31741 0x335618c833499a7 0x261a66bc3ef0961)) (q (w 0x174461f4cd98956 0x336e14186b4987f 0x261a66ec17d0649 0x4640a24cdf894a) (w 0x10241af839099c3 0x24844f5801099c7 0x2fd62a08bf493d7 0x4841c08ce313d5))) (q (q (w 0x8cc2a949eb80da 0x33962168a5899c7 0x27d2673c4d709f5 0x17445a749f5893e) (w 0x327664e843a969f 0xe5a1a3c5e9068d 0x16f43074ce98106 0x33b618282c099d7)) (q (w 0x33c60838cef8506 0xa7a679c0e5067d 0x178a67ac1b1139e 0x2202439ca1710e6) (w 0x11aa439c873128a 0x25343114cf78862 0x33ce0758cf299f3 0xd1e44283471101)))))) (q (q (q (q (q (w 0x21e441a85dd0c4a 0x17241a34cfb90e6 0x20d4554881919f6 0x1e4e0418792868f) (w 0x16762d183e10b39 0xe3a1a3c34710f9 0x20d61bc840106c6 0xe4267dc1850649)) (q (w 0x7940fe4cfd87be 0x31de1b18c7699ff 0x340621784a908c5 0x118a681c16b0299) (w 0x170427a4d05885e 0x13ec65384f49a0f 0xe62684c5b70b82 0x3946724d0b8826))) (q (q (w 0x343e036814c9a1b 0x29744404d11823e 0x21cc43e4d13910a 0x219c6278d129a2b) (w 0x21f4689c343142e 0x2cb268acd1510f2 0x11240a585b90106 0x48c5f0846b19e6)) (q (w 0x34544358429068e 0x345e2dc85e299e7 0x346e0918d19859e 0x5ac60c4d1d868e) (w 0x178c43e4d1f9a22 0x1c2466b83989a43 0x2eec0f789630106 0x11942468b2102de)))) (q (q (q (w 0xb2409185b708c6 0x21f468e824b068e 0x219c6908d1510d6 0xb2468b82d08593) (w 0x21ac43e83470246 0x24d2164ccf31a2a 0x335e08d8bbb8106 0xb2443783470ffa)) (q (w 0x33ce04183988593 0x345623f85d30885 0x522690c1e305a1 0xe40a54d23832a) (w 0xe2c68140318062 0x10c458c82cf08c6 0xa821c5c123052a 0x347c19f4d038502))) (q (q (w 0x48c018838b1a3a 0x21ba164c2c9068e 0xb244358d130c62 0x21cc43c42c98bca) (w 0x48c23542c98592 0xa342ec82b2867f 0xb26164887c8717 0x17640e080e30565)) (q (w 0x344e041814c90e7 0x7223c9c7930295 0x55c1744d1d8456 0x34960e0838a9a3f) (w 0xe3c29683c506d9 0x34a606c890e9a4f 0x1b62695c91b0585 0x224c008800b002a))))) (q (q (q (q (w 0x118c1c38c1a9a5b 0x9242b74c1b88ce 0x70414782ae9a5f 0x265e13289969a63) (w 0xe641f280510711 0xc2c4d84d33871e 0x17a44854d358612 0x34e626b89689a6f)) (q (w 0x194269dc5e91295 0x1cea69ec0cd01c2 0x1e840058011002a 0x10b407380be8f43) (w 0x1aa605986a8817f 0x27d623c842f13e9 0x34fe1ff84090021 0x23fc083891b0581))) (q (q (w 0x2c5a34d4191fa 0x46c16948d391a6 0xdc01681f6968f 0x1a9e35382a09a87) (w 0x260263bc5d718ed 0x874302498188fa 0x87648289cf053e 0x28126a2c3cf06e9)) (q (w 0xb32502c305092a 0x2f8c09d4d4783c6 0x2a618a80a897c7 0x21a62ed80ef10d1) (w 0xb426a4c1311369 0x8026a5c1e1023e 0xb40fe4d4d8106 0x2aa43f64d4f837e)))) (q (q (q (w 0x2cae0f38b2a9aa3 0x354e20c819d0155 0x18424bec97d08ad 0x115a6aac4810aa2) (w 0x10a452c4a7b94f6 0x356626b8bd09aaf 0x187a5bdcb7b0a15 0x2c3a6adc3050d5a)) (q (w 0x12545874d5d891a 0x125430e4d5f8bd2 0x1cc460d4d618bd2 0x14a26b1c195023a) (w 0x359627b84fb078a 0x34c266ac19319a9 0x5026b3c5d905d6 0x16d428b4d6982f6))) (q (q (w 0x1f7450b87ec9ad7 0x1f7451787aa8fbb 0x69e0d38d510fa2 0x5123d5c27903fd) (w 0xfbc1c747d18106 0x1fb23eec35106de 0x69e0d387f1128a 0x178a3f6c627129d)) (q (w 0x99c58647f18ba6 0x2c364e9843884cf 0x33da6a8c077029d 0x103c2d14cf7822e) (w 0x2c4c5874d6d8a8e 0xb2616487909adf 0x2f2a3c8c3cb19c5 0x23dc1644ce38b9a))))))))) (q (q (q (q (q (q (q (q (w 0x31ee2eb8c7a91ef 0x34c25fac5d117e9 0x147c5d44d318bb2 0x2e9e2e98ba69753) (w 0x29aa3ffc0050ffd 0x37443a4a6b830a 0x2fe62ea8bf890eb 0x28925f9c3a317e5)) (q (w 0x5fc6024a2584be 0x3d400380fa980b 0x3ee148887281eb 0x304a3ffc06f0ffd) (w 0x1dfa439c3950072 0x21fa6b8c80f0102 0x2f226b9c80f00de 0x33c0614bc98372))) (q (q (w 0x545fe40c3834e 0x2ff60978832819f 0x75a6bac1b50545 0x13642e341d7834e) (w 0x23fc47e8d2a9aef 0xa8c65884ee9a57 0x35e620984cc9963 0x2652626cc4d0275)) (q (w 0x30724cac5a90b5e 0xbdc30a4d7b8492 0x1040ea4d7d8a92 0x360608084569aff) (w 0x360e03581e103f9 0x3616006800501f1 0x115408083711459 0x1272516c1a711e6)))) (q (q (q (w 0x302224ec64f0e06 0x3026223870381de 0x31226c3c1d7086d 0x38c0a44c4981d2) (w 0x16e46904d89822e 0x36361418a209b17 0x2526258894911e5 0x363e11b823f0b11)) (q (w 0x2c3a638c5a718e1 0x2f6c191494d929a 0x43a5edc3050506 0x43e16082bf008a) (w 0x15602a805908cd 0x3646026805108cd 0x1c25281271835 0x2c4431140078026))) (q (q (w 0xedc29b89b09623 0xede0d384ef09da 0x1872277c37f162d 0x5c26c9c5ef0932) (w 0x1b541ba4d958332 0x126424d89b09b2f 0x1b1c1914d99834e 0xa1430c4d9b8ea6)) (q (w 0x16d42e0844a9b3b 0x2c9e0d38b269b3f 0xa321c1a70c85 0x69c3234003834e) (w 0x2c2e0d38b0a8c8f 0x1922328c1a70ca1 0x69c27f4649834e 0x1a560d3869489ff))))) (q (q (q (q (w 0x1a4234bc1a70d2d 0x69c1034691834e 0x2f160d38bc4840f 0x26c2088c1a70221) (w 0x69c13a49b1834e 0x34d60d38d3484eb 0x34f2353c1a70d4d 0x4bc4bd41a7834e)) (q (w 0x1ac0f081fe9a7b 0x226431288949b43 0x13fc34781a49b47 0x1a3e27f8694834b) (w 0x29ba6c5cd8b0bc5 0x135c43d4da581b2 0x369e2b8859e90f7 0x1d846d4c6c70649))) (q (q (w 0x8b4110859e9b57 0x155c28f8b7a9b5b 0x190c32f4b7b89aa 0x1a340ea465f80c6) (w 0x123c50341d58d22 0x36c60838c4c9b5f 0x5400580110e79 0x102c2cd48b5916a)) (q (w 0x19441d04db38a8e 0x2bc02383cf1b6b 0x23cc258802706a6 0x25bc21c843708aa) (w 0x1d6c3af89630df6 0x36de24a841f0eb2 0x36e6218812908c5 0x36ee20985410b45)))) (q (q (q (w 0x36f60ff802f03f1 0x68a500c5bf1401 0x9614f82a1004a 0xbe2086c6470219) (w 0x14626dfc209041e 0x1b6a6e0c1e5070e 0x295a6e1c493091e 0x295e16982cf03b6)) (q (w 0x24144e780df0dfd 0x2d960748b648dff 0x11126e2c233011d 0xb026e3c36501d6) (w 0x1f126e4c283020e 0x1b341ba47c581be 0x48c16843758db6 0x534059814e9b97))) (q (q (w 0x373e2f489109b9b 0x143a4fcc55713f1 0x29343994bed97da 0x29361b78ba88e67) (w 0x116a6e8c0eb029d 0x19446cb4dd3820e 0xb541b78ad09b2f 0xb0c2d78c8495a3)) (q (w 0x375e08484569bab 0xd2a6ecc1230299 0x263a6edc039016a 0x263e24a818b020e) (w 0x11fc2e984291915 0x377e4f984629bbb 0xe626f0c11b1269 0x61c1fd4de38102)))))) (q (q (q (q (q (w 0x379e4b883229bcb 0x250a4fcc51f13f1 0xb324a1c439132a 0x42c5944de98b72) (w 0x16463f4b2986e6 0x33320f6c1ef03da 0x129423041ef80b2 0x33362ad89b098ff)) (q (w 0x325448d87d50c45 0x37ae24a8107060a 0x251446d87c50cad 0x2aa450b88931052) (w 0xb0405780248f8b 0x26fc0e982830542 0x1acc2f48a5f14fe 0x1d6448287610cb6))) (q (q (w 0x1d22012c3051b9e 0xbf46e748298506 0x17a4618861e9127 0x125425848db8aae) (w 0x17a4617871e9863 0x14dc29a89b0985f 0x246448d87d49bdb 0x1f5618281071316)) (q (w 0x374a48ccd9b137d 0x4bc32e498b892a 0x125c2b0861c9b37 0x2f2e2e98bca9ba7) (w 0x11526f7c30117ad 0x1942638c3cf18e2 0x17fa6f8c101020a 0x2d1409d45ed8bda)))) (q (q (q (w 0x37ce2f48b0e968b 0x160a6fac25f0645 0x1a426fbc5890432 0xc92031c0630cc2) (w 0x1046ea46618316 0x366a020c1070086 0x10542664dd5891a 0xc1c18086949bf3)) (q (w 0x37f659a89109bf7 0x2c3c6ffc5a50a15 0x74c5944e018aae 0x8f4120850a9653) (w 0x380e075814a8483 0x43e08780030cd5 0x258c65285af14c1 0x384324466b8cb6))) (q (q (w 0x381e0c987d09c0b 0x11623e2c7c511ad 0xd4c21b48d786e6 0x382e06987ae9c13) (w 0xa9a706c3050c3d 0x104c1c74e0f8366 0xbcc317833c9c23 0x38045b889c69c27)) (q (w 0x2dae3e28b6a96e3 0x84270ac1e90a31 0xb4418883150356 0x160a70bc7c5059e) (w 0xe8270cc3cf07ae 0x188c31083d70bde 0x386e049805a87af 0x347270ec54109f1))))) (q (q (q (q (w 0x16ec27a4d1d806a 0x2e3e0848b8e9c3f 0x13d2710c54f0391 0x1f141084e2389ae) (w 0x27fe3e289fe8423 0x194a18cc7c50631 0x1f1451846538f8a 0x2aae3e28aaa9463)) (q (w 0x273259ec7c51679 0x1f145bb49cd8f8a 0x2e063e28b8096ef 0x2a51ac7c51469) (w 0x1f144e2400b8f8a 0x463e28010938b 0x2fe200ac7c50029 0x1f1412a4bf98f8a))) (q (q (w 0x9b63e2826c84ab 0x27aa583c7c5160d 0x1f1413549eb8f8a 0x265e3e2899684d7) (w 0x335269fc7c51a7d 0x1f140674cd58f8a 0x1f163e28a56819f 0x43252bc2bb0e6d)) (q (w 0x1b7a057c2c9015e 0x1e62086c1490226 0x1ef2712c1930336 0x2c39f4e27833e) (w 0x38ae09582d29c53 0x1a52716c3d50939 0x34d424e4e2f8606 0x2c00a8728893b)))) (q (q (q (w 0x38ce03f89349c63 0x237e20483ff11bd 0x241471ac5330c09 0x38e606987cc9c6f) (w 0x1ed271dc0df0f09 0x176462f4e3d81be 0x34c3de4c5f8382 0x38e43d44e3f8f32)) (q (w 0x39060ed8aaa9c73 0x38ee5418e3b0f15 0x38a600a80111c51 0x1aea2a2c54509f1) (w 0xcea721c00b002a 0x6f41004e45932e 0x17d46aa4e4799aa 0x1d144cb89c51ace))) (q (q (w 0xbcc709899b04ca 0xc444cb499b8baa 0x221a4e2c33d0672 0x27141768b81132e) (w 0x27160408394910f 0x355640a80d90f19 0x1bba709c04308b1 0x37c3e54e49832a)) (q (w 0x393604183949c97 0x393e3cc80d91041 0x39460d681a90565 0x20aa729c1dd03f9) (w 0x1e6a72ac7a301b2 0x1ef272bc82301b2 0x1f40a74e59832a 0xfbc12b8b9a9cb7))))))) (q (q (q (q (q (q (w 0x78c1c98dbd0a36 0x397613e81fe9737 0x1162279c53309e5 0x9cc1084e2d9c5a) (w 0x70454d4e5f84d2 0xc6c1084e618bb2 0x95c1904e63863a 0x2be07080ae9ccb)) (q (w 0x2c00a8011002d 0x39a652984549ccf 0xc8a735c1b3053d 0xa546904e6d84b6) (w 0x390e0088e429cdf 0x447184e719672 0x39ce18882109c63 0x34826dac3571b69))) (q (q (w 0x170c4b44e75851a 0x66c41e4e779a42 0x266e317899a9cf3 0x34ce13d8d3316bd) (w 0x84273dc1e11c55 0x398c4eb4e7d85d2 0x3a0617b8e7f946a 0x3a0e317819b110d)) (q (w 0xab40dc811b1c2d 0x265c1004e17851a 0x3382742c1c11ace 0x9bc18c4ce180d6) (w 0x2dda659ccb3067a 0x3a1e17a82ed132e 0x1cf218ac3151ce5 0x187a739c1250256)))) (q (q (q (w 0x258c7044e898abe 0x3a3608d8ca89d17 0x21ee69c8b2510f5 0x133631584050999) (w 0x16125dccbb90645 0x1ec5cd4e8f8abe 0x49422c873b06de 0xc740ba4b9b81fa)) (q (w 0x5d64b48517164a 0x30fc2a085d11c3d 0x3a4670c8d969c3f 0x3a4e6de81cd03f1) (w 0x348a74ac62d066d 0x28fc3f74d238236 0x194a74bc1a90fa6 0x22e441085cf0236))) (q (q (w 0x21fa74cce971a46 0x20aa74dc12b024a 0x2c9428b4e9d92a6 0x1f2406987a49d3f) (w 0x3a6471d8aa91d43 0x38e274cc0c1092a 0x30415c865313f6 0x23a42e78a3f037e)) (q (w 0x3a6471cc8310182 0x3a8274cc0c11d2e 0x3a3655480c11d1a 0x5e40c586ef0f15) (w 0x2c92751c0c117f6 0x1a1c1698ea584a2 0x39de0f18e771a42 0x3a9e71d80c11a45))))) (q (q (q (q (w 0x3a9c4108ea31351 0x38e474c8e8d105a 0x385a71cc0c11d2e 0xc5c7508b471c82) (w 0x1b725a3c0c110c2 0x398c09282cd1c82 0x6fc329828d0256 0x173c51f82b1156e)) (q (w 0x3a5c14680c1168e 0x16e44f14b478182 0x38ec08d8e178bc6 0x2d1e5a3882d102e) (w 0x2d1a054c0a91555 0x259464d4b479c72 0x2a8c4734965883e 0x17a44a1486d90da))) (q (q (w 0xac455b8e7e9287 0x13544a1893111ce 0xa3474d8e751196 0x21b469288c30fde) (w 0x26d443f486d883e 0xa3408d80e901c6 0xd4c04489789287 0x28d40ed8d4e936b)) (q (w 0x1fbc1468e9b156a 0x107c55188e71262 0x2dac4eb8e7c9c73 0x3cc0dc80b51cc6) (w 0x38e47408ab51536 0x250c3f7828d0866 0x107c55188e71262 0x2aa44748b4710da)))) (q (q (q (w 0x18042f488e890db 0x10e44f087511287 0x2a614680a89c73 0x294c391875f1c01) (w 0x2a8c4d446fd8dfa 0x38064168831083e 0x3802720c5e31059 0x2c02436cb4710da)) (q (w 0x18cc2f04b018bd2 0x35cc05982d2968f 0x353c0fc81fd048e 0x28d40ed81c11a4a) (w 0x1fbc47388c31cc2 0x24a649489be9c03 0x3a8272ec0811cb9 0x392655180c11c92))) (q (q (w 0x39f6089811910fd 0x125452dca5b11e5 0x107c7244e7f8bd2 0x392607e8e7f1172) (w 0x3a82746c5670a2d 0x107c55180c11952 0x2c4c5b64ca99c92 0x101c20887ac9627)) (q (w 0x243e561890e880f 0x3212561c41f0876 0x30e473e495b92b6 0x2a72724c7a5032a) (w 0x5f44874e9782fa 0x3a843d2890f8872 0x2d3274cc7c9083e 0x9641934b4d86de)))))) (q (q (q (q (q (w 0x2ac04a8aaa84b3 0xfe43bf8279066a 0x23a204ac7ef07de 0x39245dd43359952) (w 0x392625387ac9953 0x39f2266c4a70999 0x32a2751c2ad037e 0x3a9e45c8ca98266)) (q (w 0x1e943e48ea11d2d 0x3a9c3d281071d2f 0x1f42753c847083e 0x12544744ea39d46) (w 0x107c755cc411d53 0xf5a756c7c9030a 0x37438486511d16 0x2e3424a8db714ea))) (q (q (w 0x107c18289651936 0x42408588e9030a 0x23ca6dbc7c91d5a 0x3a5a64ac495192a) (w 0x36dc7534e8b883e 0x2f8a6dbc847068e 0x24f44cd4ead82fa 0x266e43087ef1172)) (q (w 0x310406081791d45 0xbcc754841f163a 0x3aa47508b1c9d5f 0x266c4308eaf1d63) (w 0xcb45b14eb391ce 0x60c1f780950efe 0x1ac38484b50962 0x10e443f88e112c6)))) (q (q (q (w 0x38c074862d092a 0x32cc3e488e90182 0x41c3d281931d46 0x2184179899b1d66) (w 0x107c19a88e71b6e 0x25643687ef108e 0xcb635589630899 0xa3c17d823109ed)) (q (w 0x7042ec82b316ba 0x1dc43f43358bf6 0xab24cdcce1028a 0x399219ac1c1066a) (w 0x87c4d882010606 0x58c5da86050776 0x1ac36386810ea2 0x1d5c43f86f513c2))) (q (q (w 0x124c19a80c101d2 0x1f240c28c831882 0x107c18f81c101f6 0xd44556421f9d32) (w 0x8c425d84fd0e12 0xa3c3bf82fb07f2 0xacc5ae8cb911c2 0x7042ec87db055a)) (q (w 0x124c4ae43038bf6 0x180430283bb05ba 0x1d440b1815f1852 0x258c4f086810e12) (w 0x3043ab8daf0dea 0x1e943e481850606 0x87c07e81070212 0xd1c20f831f1d4e))))) (q (q (q (q (w 0x254461886d108e 0x22e473f88e8843f 0x3a8471c43039952 0x3a12181c303083e) (w 0x266c074887f00d6 0x41c3d2819301f6 0x87c430830301fa 0x230c43687ef108e)) (q (w 0x18ac61f421f812a 0xcd62ab8b348607 0x153c6a1824b0421 0x16fc148861101e6) (w 0x265c15682af066e 0x21841798d670c5e 0x1fbc2198ca91d16 0x239c46181c10bb2))) (q (q (w 0x21840c28eaa8c23 0x3ac420f87c91d5e 0x184647386111172 0x1c2427e89631541) (w 0xfe462a84bb0a62 0x32e4665877f11c2 0x1f240c285d916ba 0x282410847578382)) (q (w 0x28d42698d310fb7 0x7f40e781dd0a1a 0x33fc25a88cb08a6 0x258c03589ef0e12) (w 0x3a421c887f0dd6 0x107c0c287570182 0x2eec45c80fb0fde 0x3ee0e087c901fa)))) (q (q (q (w 0x265c5ad8a0919a9 0x3ec43082f31ace 0x239c30881070f4a 0x25446181c1043e) (w 0x25643687ef108e 0x21ca07dc261170d 0x2d6c3ed421f8706 0x8041228a351a62)) (q (w 0x70404184d383fa 0x3f40bc8c408c23 0x8446b98e528eaf 0x282414880390692) (w 0xab45ad82af09f6 0x1f6e0e087ef1a62 0x24d24aec1130e51 0x4324cdc06b0232))) (q (q (w 0x1942086c19519c2 0x282647683a11652 0x2cd63a3891d1b9d 0xe8c1ee836d0731) (w 0x2aa404a4b639826 0x1cd63638734812b 0x134e0e089e909a5 0x2b0a5c3c0491b2d)) (q (w 0x1612561c0d302fa 0xdb41c94c3f842a 0x9246978c1d0746 0x7944e083830a36) (w 0x18a453149c180de 0xa3c0dc8210983b 0x2a8a62ac2b1055a 0x10409f4c83883e)))))))) (q (q (q (q (q (q (q (w 0xfc41b88a408083 0x5f43de44938926 0x156c0e8850a99ff 0x34c6089873e8ab7) (w 0x1bbc6a1c0c11545 0x359e20f8831032a 0x3f40a6817914e5 0x36de24a8e7f0bd2)) (q (w 0x2bc2378c6f1086d 0x10dc37889e10b4a 0x36dc4184af18a66 0x20bc0418d671042) (w 0x1cd41944d67812a 0x1dac0c382610b16 0x1ec22c5c3ef082a 0x61c4894ac39586))) (q (q (w 0x2041b7876b190a 0xd441cc838f00ba 0x107c299858b1586 0x2d0c411458b820e) (w 0x205c182858b1227 0x179431a88311056 0x1e2c417882d12a6 0x21b404a88151ace)) (q (w 0x208473f88308b17 0x359c3c581070b16 0x21b404a8815105e 0x21b64a2882c8b17) (w 0x2c7204ac0950b16 0x1d442fe458b9c76 0x10dc37889e10b4a 0x1fa2378c53d06a6)))) (q (q (q (w 0x5f43d84ac38812 0x150c1af84f8990b 0x36de0bd8a9c9acf 0x1a9c5dcc3071771) (w 0x196c1538e0f036a 0x38ee35f87590dea 0xc141b78a550581 0x2d5c71d4a558506)) (q (w 0x28cc3e44e3b8876 0x254729c8e90bd2 0x3a2e32c8a609ccb 0x12406680e11d21) (w 0xb0c150845909aa 0x196c47e87370e5e 0x1d4c3a3874f0d66 0xa0c299841f137e))) (q (q (w 0x23cc70c849c9d23 0x12761608e6b08b2 0x39ae74885a51425 0x196c47e872f0939) (w 0x1d4c3a3874f0d66 0xd4c3028283083e 0x14cc74885eb1cd6 0x39ae73288e6893b)) (q (w 0x1bba751ca330f8d 0x14cc74584af1cb2 0x3a3a72cc095083e 0x30432b4e8f84b6) (w 0x2547518e591d4f 0x14cc74587cc9cb3 0x107c72c85e911ca 0x2a5c3d14e59812a))))) (q (q (q (q (w 0x2e6a751c0950c62 0xd443ce8e770ffe 0x14cc20f84f31902 0x1d3438b874711fa) (w 0x17a44df874f0e5e 0x13543ce44f38f52 0xa6c2da873712d2 0x1e341b784f30bc6)) (q (w 0xa6420f8e9108b2 0x25dc47b874711fa 0xa6e06c89bf0e9a 0x39dc0238ba90f39) (w 0x3643d4878d015e 0x42c0d244f381fa 0x13cc1418a23004a 0x3843d48e8f0536))) (q (q (w 0x1acc29980d9019a 0x1cbc3a389ef0ea6 0x1d344bb88f70e9e 0x107c5528095137e) (w 0x2a5c3d4429b8a66 0x3a8c14d85e909e7 0xa6e04a86311cb2 0x43247bccd71091)) (q (w 0x692086c1951aa2 0xc8c022823706ae 0xb045c789110876 0x24744f086bf1446) (w 0x1a7435289cf11fe 0xc1408680c10542 0x220420f88f70506 0x97c34748f791d6)))) (q (q (q (w 0xc8c022823706ae 0x288c1608b8f0876 0x273c47f89e10d7e 0x304150869d0d4a) (w 0x335c4248305021a 0x107c47b85a90be2 0x4364758881012a 0x78c4b48b4b1d3d)) (q (w 0x38ec37c88d68d1f 0x235e06c841f16ae 0xe541cc83dd0711 0x233446b835111ef) (w 0x4ac36f807b0d1e 0x23ac440844f024a 0x73c58989109103 0x16e456e82d105fa))) (q (q (w 0x3f444048d78aae 0x16e434788cd11ae 0x18c447185e30b6a 0xa82440c09511d6) (w 0x107c44085a9161a 0x4343d3809501b2 0x39ac14d863111c6 0x235e2aa851a9103)) (q (w 0x1c7c511c9630871 0x2e6e51186aa9627 0x220442483051b92 0x107c08687a701b2) (w 0x23ac31888e3012a 0x1efa086ce6b0536 0x231c2f480951466 0x1b7a086c10d118a)))))) (q (q (q (q (q (w 0xd9c27c429b80ae 0x10243d648818386 0x246e48d82a09aa3 0x396635289e10899) (w 0x1f12747c5c11461 0x2d0c08647c59cc6 0x37c3e4410d9cd6 0x257608c895c9d23)) (q (w 0x3a8e08c81130dc1 0x2ab414f84e90c09 0x2ab614189cf120a 0x12c4374818d07f9) (w 0x23b424781a7096a 0x33420f8a091652 0xf545c343fd81c2 0x107c22c88f30586))) (q (q (w 0x43418f863c9413 0x1aac67a82008c7b 0x1dc5ed82c104ae 0x22f439e8283060a) (w 0x3345044b29907a 0x1c2438f865707fa 0x6414186ab0df2 0x1b8442586f1155a)) (q (w 0x2ca420f8e7f118e 0x15cc08d81190226 0x3f409982c9012a 0x22bc24e88b687fb) (w 0x28bc3e3449d907a 0x254594c8450506 0x1ecc1418a08970f 0x370c066864906e6)))) (q (q (q (w 0x25dc22c88f30872 0x1d1c3a686b311fa 0x3a2c30283570ea6 0x1bc45c3853315e2) (w 0x107c04a81330592 0xa0c51787be8de3 0x25407e86f1107e 0x3f41fe811b093a)) (q (w 0x4cc1648095021a 0x1d34057864a87fb 0x107c52e8a65008e 0x20c753814a815f) (w 0x1e621fec3fd012a 0xff404a810d152e 0x1ea40578e7e893b 0x2be04a8a970572))) (q (q (w 0x2ab43ac8cd10f51 0x25454b80af0f1a 0xff424e8a970f36 0x37c4b240af812a) (w 0x21cc1b78a9487fb 0x46c041814b0182 0x43445d843311d6 0x274c652449d815e)) (q (w 0x1bc6141864b94c2 0x107c24e88490f96 0x281a24ec0af012a 0x107c4e9c8eb092a) (w 0x1e9c0c5809501b2 0x43405788bb093a 0xa82057c63d1686 0x9140f8410d9cb2))))) (q (q (q (q (w 0x127610081fd048b 0x359231ec6a11949 0x95c2c446a189ae 0x28cc3da4a0987de) (w 0x399431a88650bd2 0x1ef254ac0af012a 0x2a5445e85e91466 0x24cc4734a33812a)) (q (w 0x239a519c0af1466 0x28cc07e88e91cfe 0x64c75387d0952b 0x2a5447387a510c2) (w 0x239a54ac0af012a 0x2a5604a8a95152e 0x310406081790ddd 0x38f45514aad963a))) (q (q (w 0x218c4328095083e 0x1a8424e4af1815e 0x162a350c5cb0386 0x3f408d87a9092a) (w 0x15d4552458b8532 0x2e1e20f85e91ac2 0x162c54a8e1715e1 0x2a9a2c5ca33012a)) (q (w 0x21cc060836f15a6 0x1a8446385330dde 0x46408986e100ee 0x107c21984950326) (w 0x3f420f8aad01fa 0x63c34286948d43 0xc2437c83f9043a 0x23cc62089490616)))) (q (q (q (w 0x1254517821d90ee 0x1a843c687a90506 0x2ca4057841f01fa 0x2a5457886330b16) (w 0x344a342c0951466 0x258c6c346a18326 0x242438485390a66 0x2e1c25848778962)) (q (w 0x1bac4b1891d0e12 0x2bc2484c41f0872 0x107c10e49498d42 0x8761418a2f092a) (w 0x29d469d85571a89 0x125420f83f9031e 0x191c36a868310ee 0x38410e810b034e))) (q (q (w 0x12544848a2f019a 0x1e343d482830bd2 0x162c59486851292 0x28cc0578095083e) (w 0xb2454a8af10c66 0x3f437b88f2831f 0x256424a8095083e 0x1a8451980af031e)) (q (w 0x63e578818f0f4e 0x1d440d3ca6511c9 0x107c06c843913c2 0x162e24a8908843b) (w 0x1a0e0c483f90975 0x14cc342cb43118d 0x8742c586a18c0a 0x107c21c89e10ea2))))))) (q (q (q (q (q (q (w 0x5fc533421d81b2 0x12543e586d594c2 0x63c10e841f12b2 0x28cc54a8af10c66) (w 0x3342057c095015e 0x1f220c7ca65123e 0xc7416a421d8de2 0x21de0f1887b0def)) (q (w 0x1f241fc818312cd 0x1342484c2790efe 0x9746cc4949881e 0x2b5c6268301060e) (w 0x2bc2f2425d97c6 0x273c65240af9cd6 0x6a40d581f89467 0x2a5666188ae94cf))) (q (q (w 0x1aaa46bc36f11ad 0xb043e48a339466 0xa0c1828bbb01fa 0x18bc4308cd7108e) (w 0x1f22556c0af012a 0x2bc604a8ad387fa 0x1622594caad1172 0x8ac100458987f2)) (q (w 0x2b41338b8119aa 0x60c1f7877f04f2 0x258c38484b50962 0x107c0c987c914c2) (w 0x20c3f780af012a 0x2ca443088b9092a 0x6345404267955a 0x1e9413388e8955b)))) (q (q (q (w 0x2ca604b80aa84cf 0xb025c3c3531b69 0x255c5564b9b9736 0x8724abc3f9031a) (w 0x125445c4cd1883e 0x17ec43089590c5e 0xd4c1ab864499eb 0x4ec09e8187193a)) (q (w 0x191606c8a230cde 0x2e1c6a2c5a91c75 0x2e1c64e4d65850e 0x35943228101170f) (w 0x191604a80d9083e 0x19bc37c8e130279 0x19145118c9d820a 0x33d406c887d083e))) (q (q (w 0x126424d809504ce 0x3a5a322c0af11d2 0x33d46c3c41f0266 0x37ea6dac0af04ce) (w 0x2c3430c4e1389fe 0x25406c8e3b883e 0x1422732c2671c7b 0x21dc46585571626)) (q (w 0x211c73282810b5a 0x36d407e810708a6 0x25413380d9083e 0x22e4474862b11c2) (w 0x3aa432288c3015e 0x191606c8b1c88a7 0x35945c34b13812a 0x359632d82a0970f))))) (q (q (q (q (w 0xf640ec825b0485 0x115451686951bf6 0x196c37d868b1c1e 0x1d843ad864709fe) (w 0xa146a2861d06ae 0xe6c2ae8e3d0b52 0x25406c841f170e 0x2c4c0828101020e)) (q (w 0x35d4709862083b3 0x1bac32d891d1c1e 0x40406c8a710dea 0x2c42121c5ef020a) (w 0x96c2af89911bca 0x220a1cdc6951bf6 0xe6c70781b30a6e 0xd5c6f884ff0dd2))) (q (q (w 0x90c2d682851a8a 0x4140ec839f073a 0x36420f8b130202 0x186404a41d9812a) (w 0x36472c424384ce 0x2c3c51187588737 0xa042d488771196 0x41c423839b0486)) (q (w 0x36420f864501fa 0x23840ec88c3012a 0x23a431788610c56 0x99c22980af1172) (w 0x1b543e4424390fa 0x90a1cec41f0737 0x107c13384530736 0x3a4404a4243812a)))) (q (q (q (w 0x22e466b87a484cf 0x107c1828b9a8737 0x2c3465243d98506 0xe6c42382830f92) (w 0x99e04a841f04ce 0xe6e23c84810f59 0x132c61684790f59 0x22e2229c1951672)) (q (w 0x12843d646199672 0x2b4c4744645985a 0x38ba374c0950d17 0xc64722488385fe) (w 0x32cc17a82ed145b 0x2c464308b0d8326 0x114e45c84530f49 0x174418185bb1995))) (q (q (w 0x114c30c86449627 0x114e45c87a5032a 0x99a30cc64b0f91 0x1e9458888e915e2) (w 0x99e12187ef015e 0x36746fd82590d2d 0x19cc4e786c51c1e 0x9660be80d90cde)) (q (w 0x4ec0a080611be1 0x26d41d0869904b2 0x126c0be80d9083e 0x31e46ca42598932) (w 0x3f437a80970d02 0x120474b84390f5a 0x1dfc0cc8df908f2 0x21f420f848d04b2)))))) (q (q (q (q (q (w 0x1f240be80d90266 0x398c0f182d48c8b 0x36fc6d98a030ae2 0x103c2a386151402) (w 0x35e426684a10f5a 0x280c73144cd8fde 0x1a040af815102e6 0x1eb437a84a7080a)) (q (w 0x133423c84810872 0x5463e487ef083e 0x58c04e8dfb0641 0x196c34081411c1e) (w 0x1bd427f86c70cea 0x5f406c843910ea 0x2760a881990efe 0x3f4080810511c2))) (q (q (w 0x23a43228c4d03b2 0x21f40578299083e 0x22e418f80d90486 0x99c3e4817d012a) (w 0xa4c746821082a3 0x5ce73182d50b86 0x54642386e902a1 0x17cc202840f019d)) (q (w 0xc0c58987d91c3e 0xcac51186be83b3 0x55432486768607 0x5040b1815f0036) (w 0xa1437a86750d02 0x40408286190872 0x21f420f84991b0e 0x1f240be809501b2)))) (q (q (q (w 0x68a190c8e904ce 0xa9c0b1801f0436 0x19d432d86810282 0x40408284390dea) (w 0x21f420f8321189a 0x5f404a815101b2 0x34a20a8c2670f92 0xa0c0be8ca51566)) (q (w 0x2a72190c7c90347 0xc840a844cd8316 0x2ba0a8c09504ce 0x54443087ef1d06) (w 0x1bd432d88fa8c33 0x19de06c841f0872 0x99c45c8619108e 0x159c1c44619812a))) (q (q (w 0x15045c08d270ad2 0x9ec2d183370b42 0x12cc1f783f911c2 0x1f2453089630e12) (w 0xddc18b81970efe 0x5e420f844f0866 0xdde75487ef110e 0x41c3e4817f1539)) (q (w 0x218430c8377108e 0x90c13380d902a2 0x90e0578095083e 0x2442057c0af128a) (w 0x20410042678b52 0xc1c12f81d48acf 0x107c26645a38602 0x2b3a266c10701b2))))) (q (q (q (q (w 0x145c28a81cf06de 0x115c07e8b708c33 0x1ba647e89ef123a 0x31823ecc7450631) (w 0x1f6419e48758aaa 0xce617987ef0672 0x251419ec243101d 0x15e46c983748fb3)) (q (w 0xdd625883f518e2 0x26d627a8e2109f5 0x1fbc3d28b0d101d 0x1c241ba4a01928a) (w 0x258c02388fd123a 0x29845728b1d0dd6 0xdd624a841f01be 0x1f224dac5d11369))) (q (q (w 0x280431688e106ea 0xdd64a282c90fb2 0xdd445c862f08a5 0x25645004375928a) (w 0xce21bac5fb06ea 0x260a19cc7a50326 0x71c27d47d98106 0x270443f498386ce)) (q (w 0x3aca4e0c0e901c6 0x18444e087d101fa 0xce43168193101e 0x232c3f785fb0866) (w 0x25143d28375105a 0xd7c2ce80ce8673 0x13dc27a85f304da 0xdd62e88cca819f)))) (q (q (q (w 0x16764f4899703fd 0x2d3c5fa85bb019d 0x27a2067c5410ba2 0x339a3c3c7870106) (w 0x12c23e8c3670386 0x251446a49c18e12 0xdbc60943398672 0xcf646a833c93d3)) (q (w 0x23843f789091c8d 0x20b431788b90c5a 0x203c46180830c22 0x18b4470833d0a3e) (w 0x25143d287ef1402 0x1fc48343398672 0x60c384877f0962 0x22e45308a0712c6))) (q (q (w 0x18bc67a832f0662 0x20b45c080df1402 0x107c3d287ef0f92 0xce619c82f3128a) (w 0x1462124c2491655 0x24f4443433d9d3e 0x1fbc33b884706ee 0x203c308c339128a)) (q (w 0x125449e4887928a 0x3aca483c1791b62 0xce42fd8909820e 0xc541664a01928a) (w 0x2a7614681e31792 0x1fbc54e8a01108d 0x221c416880f128a 0x22e2443c9451196)))))))))) (q (q (q (q (q (q (w 0x211a1cec62f073a 0x280607e81071cee 0x28041ce8eb31059 0x33d43168339101e) (w 0x232c44385fb128a 0x2f2418a4887928a 0x280448488469403 0x147c470827b066e)) (q (w 0x26cc41687db1186 0x1fbc19c85fb0c22 0x251446a880f0486 0xce41ce882c8c23) (w 0x2514443861119ea 0x1f6c28f88c2873b 0xe742ea880f0486 0x184431688e111aa))) (q (q (w 0x211a1cec945110e 0x22e419d8377120e 0x2a0c17a8e870632 0x265c179882d0672) (w 0x23a417689450fde 0x25141ce880f128a 0x33d436a88b885eb 0x1f2441682f50c5e)) (q (w 0x251420f839d05e6 0x9ec53342f58672 0xdde27382a68673 0x1c0437c865b16ae) (w 0x139e0ed81fe873b 0x87a308c35f1489 0xbd4430421f80de 0x152410842f5928a)))) (q (q (q (w 0x16ec2fa8bdd0c2a 0x159465146158c26 0x15a62b4859a8dab 0xc94380c98d1581) (w 0x235a3edc305141a 0xff43d74887839e 0x18741808b2687fb 0x2ccc64046218c42)) (q (w 0x241e1ff8cce91af 0x1e72484c11b0299 0x28062aa855718da 0x271a086c2870219) (w 0xff417a4a458d5a 0x204c2f28627100a 0xf043f443fd8fee 0x79c37b4a838c1e))) (q (q (w 0x2a761418ca48def 0x29ba2acc5591999 0xff440747018e02 0xc146f382a09583) (w 0xf2c6e24ae58506 0x21a6146886895e3 0x2572588c28d16c9 0x18ac6b6495d8236)) (q (w 0x2d960ce8ca09667 0x36ea4c1c5d91305 0xd145854b878c56 0x75e1a081d69617) (w 0x31525cdc3431b2d 0x39443294bc984ee 0x2f762ed8c088ca7 0x37b2604c4a51ac5))))) (q (q (q (q (w 0x148c2ac4c558a42 0x31b62128dae8ab3 0xf5a46bc51f11ad 0x14941db43438686) (w 0xd0e5e68342876f 0x30b21ebc6270bbd 0x254c4024525832a 0xf6608383d898e3)) (q (w 0x10f263cc0650835 0x30b47384ca186a2 0x25145694c2d832a 0x22e44a288e905ea) (w 0x41404e4ad3928a 0x191462680fd0202 0x211c18f887d083e 0x1f240be88d50642))) (q (q (w 0x1e9417a8ac10c56 0x5da04ec945105a 0xfac1f48bf505c6 0x166c72f87ad1d36) (w 0x2e1c23c84811102 0x27446181d90a82 0x280c18f87ef1cc6 0x18ac19088470826)) (q (w 0x1e945608ad305ea 0x25144748945105a 0x5d60f18174813b 0x2d5a0ecc2871735) (w 0x188c5cd875906ae 0xb542b782fd079a 0x146c2e185550dee 0x404082836f12d2)))) (q (q (q (w 0x107c479845501fa 0x7ea143c1e30a02 0xb54731827116a6 0x10540cc81750b86) (w 0x1f2412c8d710efe 0xbd441687ef10fa 0x78c47488d50f4a 0x7641504175891a)) (q (w 0x1bd44b1865b193a 0x3a6c22c80190872 0xa1c24d817501fa 0x23540a8841f073a) (w 0x2742808ac115a6 0xbd447483d9108e 0x5d64a287a5105a 0x3a6c37b82950695))) (q (q (w 0x34e43e8887b0706 0xf6442381751186 0xbd456087ef11d2 0x2744a2882d0f4a) (w 0x7662508e4882eb 0x1d6458785a91c75 0x25e20fdc41f1446 0x366427f83550116)) (q (w 0x97c12d83011bf6 0x1f240be8303064a 0x107c0828a230d7e 0x251417a88d510fa) (w 0x23a40fd810d1b0e 0x232c4a288e105ea 0x27441687a502ea 0x24ec22c408b928a)))))) (q (q (q (w 0xdbc59286f701fa 0x211c0f189690a2e 0x232c20f88e907b2 0x235417a81510a3e) (w 0x1744461894511c2 0x27404585b50b72 0x25143d28ac1105a 0x20b434588b88117)) (q (w 0x22c66b894505ea 0x874416408b9582 0x107c4a2808b108e 0x2764b287c88117) (w 0x23a445c894505ea 0x2514407410d928a 0x7ee0be87c882eb 0x36f474d421d8f4a))) (q (q (w 0x28d474081db04d2 0xba45fc42598fde 0x3cc5b589d7016a 0x9644e48ab51646) (w 0x5d45018e631cf6 0xa342ea87ef0866 0x18ac0458945108e 0x114a12cc10d0826)) (w 0x12bc4a282590266 0x86c10d0c56 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(3,127008694263955),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496796),(18,314474553079777614694311190581),(21,7674638256168252850309),(24,108312164221061),(25,66800826099900788803485832),(32,6937351691901245574968838457573383),(42,122060220457095),(49,262460819450183652363227676676),(50,10268844167),(57,792726454156796037),(69,1139509667610402836),(74,6235476935654773530676),(78,74958086725998729373425684),(84,7121294493398921978018),(87,761166618121920597),(95,959366236768223379),(97,14942159953224739758086),(103,77380587593330981445533858),(122,116560313385109),(125,37783101282017120721567761),(134,9335137916641689911316),(135,51509329287318229683920247373133037572),(136,25994340335139282386731012),(168,74959636293042663605313601),(183,1121523314164293729),(185,72846303851796762539081878),(186,2072744),(199,4686035998007800373303),(209,26297272815874931079487513),(210,30830043577577798159613956),(211,208923316428912),(219,1315106069726666756),(228,810742502202318980),(229,8117526753722108256404),(230,1026919682631049348),(234,32038674285319895036256262),(235,3689691126247949647876),(236,136354543165644),(245,8523413684433464918150),(246,8486470664935945076903),(247,118211594215559),(248,1035927981531652230),(253,136343804190745),(259,1806001728584532012),(264,102266259734690),(270,136349642924065),(271,8523422699328428482695),(276,76171329511625752231428244),(285,13208337187768912715823),(288,13208337187768711503919),(289,9150346227178059522133),(290,1035927981732978822),(292,1040457420286337199),(297,1153054010859307228),(298,1153027619626958993),(302,1416241614287347694560132736583961003998478353),(307,14093884491596093177907),(309,7121298999747663904913),(310,1085473625552068770),(314,14647012062339038109700),(315,134153036538019),(333,9298055312498387615868),(334,16020111946448388237721612),(342,103366241058964),(347,104465887043734),(356,548888),(366,155039394127890),(367,15975429841075831193626),(378,139094060081216),(391,14757962747159199006766),(394,869299743725289634),(396,106115691282594),(406,170979897286676),(410,108203546882508916916019270),(412,132504104542371),(414,1080990919329956006),(415,1040449725516931225),(417,123324527485173324740878398),(419,1491011),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(428,1747442840008957956),(429,1468220762757849094),(438,1026937276964839556),(442,1139543212245663908),(443,11363667282895925846036),(452,1035945575865442438),(453,1031424932129833108),(461,1139547060267884750),(462,12654939368056668200980),(464,15053020595190753755202),(466,923326993851793540),(468,932334193106534532),(470,986377388634980484),(471,119860593524899),(475,484580867950477526198262923972349360717860),(484,1035950524204638342),(489,13208337187768711651407),(491,139104933019873),(493,886471457437845056170932953120),(510,9335173996571569872981),(515,1117016417277452433),(546,120960574849172),(550,186922815889428),(559,69521167678161807717236870),(565,127008023134358),(569,125909249728676),(578,138553499295956),(581,37783433354953239218593817),(585,34155954870289456265691158),(590,8486322021958314688646),(598,169330361147412),(614,29319661241965289094422553),(617,1139536611954204808),(620,15436906723),(627,824255500577480840),(629,279807698323500494243930701892),(631,127008694296791),(633,684616420982169653),(636,129757741613220),(639,1823994134176776196),(658,140752589545625),(660,9298240007366002417800),(661,1139542110049312935),(662,13960265861),(663,138555311210682),(674,1085493417432424612),(680,1080994217999302828),(681,1135039063399170220),(684,279808000370424893023302664236),(685,108203030288100962167349295),(691,96768365985937),(692,9445818463005819134127),(694,131957436235982),(695,131957436039342),(696,131407076245678),(699,14020088513050474045489),(708,111225344864159682556985361),(709,38388006967742993730805780),(718,869296994006646920),(721,2576145826151573220057150113767430),(728,1945622115810689074),(755,16980582625),(758,208915598770235),(764,131407076188334),(769,187475122143340),(776,1139544861513105613),(778,5192923329948073398537975766638754),(780,589329282504243935254789111830),(784,63473212966837899587181743815665393708),(798,4612172453919945277469),(801,1751936540138848260),(803,1769950938648330244),(804,1787965337157812228),(805,382851051860410397),(806,14352044320389790793794),(807,14499618272979467206722),(808,1842008532686258180),(809,1098978926540275860),(810,229256563433492),(811,68725181423636),(812,22885146732),(813,3547445),(814,122060220833942),(815,2435051291319650533380),(816,1441205211435089945),(818,3318029),(819,15089778950056423038980),(820,2629943),(821,1950287892530503709),(824,3449113),(825,3514649),(826,3547417),(827,391859900516835353),(829,3350811),(831,3514653),(832,3547421),(833,1585329197751148561),(834,16711139428),(835,130857387319462),(836,3252517),(838,3252519),(839,8855477611151603679401),(840,1783483730447679532),(841,14794766178158820032578),(842,1819512527466643500),(843,1842030525603495980),(844,14942340130748496445506),(847,194072191344660),(848,1711504756055187569),(851,6247244621162274576897000062631940),(852,999887088206897294),(854,3137847),(857,3547447),(858,1878068121400131634),(861,92368775725188),(867,3547457),(868,3187015),(869,563009333559427104),(870,3252551),(872,3318087),(873,1026900988382969956),(874,132506655146191),(875,1896082519909613618),(876,954843394345042004),(877,14610298737421724516418),(878,864771401797632064),(879,1134987379439861884),(880,80273342496894),(883,14610325754071686414352),(884,8377088290750082539626954920484946),(886,2793793),(887,92919471218836),(888,382851051994652701),(889,9445818439364506919072),(893,3449175),(894,103670075013913113367658534),(895,1878069769794920477),(896,794795892084267554883126951956),(897,7859209291242790887558),(898,1080944183911415920),(901,154487894032416),(903,4169401045560502517777),(904,963850593599782998),(906,3416421),(907,3449189),(908,3481957),(910,37783433377478384785596454),(912,3449191),(913,3481959),(916,819735405523927094),(919,3481969),(920,87971199107205),(921,202866405654608),(922,3023169),(923,1860053722890649650),(924,1035908187637710950),(925,684627416702812184),(926,1008886589873487968),(927,810728206269186100),(928,657604719426961424),(929,1121499673590669445),(930,1153060604975915181),(932,2398355981899552555040),(933,9335065928322052685958),(938,12618144956902162473030),(939,5940531688610831458386),(947,125908377272456),(952,1085493419378909320),(963,11342733336),(968,138554573168781),(969,73752887527039390570430612),(976,981897982155882520),(981,869287647956312200),(982,136354073264332),(987,37782068102212808392048669),(994,824253301151514774),(1000,1099005318040723589),(1002,38388006882169101775986713),(1004,869294245496037529),(1005,4685896368825018138656),(1006,5436399685),(1012,633901773896676373164203933900),(1014,139104932864213),(1016,16980582613),(1023,1040456870329131143),(1037,1031423831812767891),(1044,2398355982999265509408),(1050,1085493418707820751),(1051,959359089875525766),(1063,8855473082259450224692),(1070,981897982156210240),(1076,959367338091946117),(1078,16980017204),(1080,9445818456959444811983),(1081,1026937276561793160),(1082,1121523315975774305),(1083,72544072604064736223764630),(1087,136349240836228),(1088,129757741392005),(1089,14905446628856175190060),(1091,127001042673703),(1097,14094172729670303096935),(1106,981902380337037398),(1114,1008926177124515936),(1129,1080983771162443888),(1131,34156213174254881670037540),(1133,4686036006804967432254),(1135,123709689569406),(1142,12618036870511105556559),(1143,3579091706258489786388),(1144,69827377741886),(1145,1540282755446382614),(1146,1720444882952806462),(1147,1035945575193837702),(1148,1265563178176659478),(1149,1387155418165714969),(1150,3383639),(1151,3383607),(1152,18740379517029239962648584),(1153,18740379584583234373206036),(1154,3416445),(1155,140752589652175),(1156,100616052613256),(1157,4612235516962065334304),(1158,37783433323428041827393568),(1159,215427259534881771005071794196),(1160,14093884496544566927422),(1161,136901278072884),(1162,1396183508611162134),(1163,13023973324872827199510),(1164,37783433377473434432815152),(1165,103374521194786396806758420),(1166,3383679),(1167,3137917),(1168,123709488226454),(1169,1098995421160833157),(1170,117112082702469),(1171,138003004956805),(1172,1661896990164656229),(1173,37783433377478385121165392),(1174,1387137825643929625),(1175,1387154318519672857),(1176,16443154556),(1177,1157562001754161216),(1178,123705327009928),(1179,106113140965512),(1180,13208364209916567396422),(1182,136350247157824),(1183,2531613),(1184,1391629878989848588),(1185,25503400061),(1186,2072825),(1187,1157562001888608320),(1188,9445818456959310471328),(1189,4686022494356415168544),(1190,314473646385412920766806753312),(1191,17181909205),(1192,3449141),(1193,16712081633),(1194,1932097572764778528),(1195,4169401061503622692881),(1196,141295700901952),(1197,2109625644049759195788039638269977),(1198,84122774044726),(1199,170977615298580),(1200,17181360182),(1201,3416405),(1202,38386973832974677137661972),(1203,29319661241973535297241117),(1204,1040455772025577641),(1205,8338612924540942467096),(1206,127008761372838),(1207,3514721),(1208,2629941),(1209,1391648023146528800),(1210,1720444885033402462),(1211,3449173),(1212,25692699239101327122530316),(1213,123709488251030),(1214,115465033918161135642271766),(1215,194067359481876),(1216,1099002018432434381),(1217,125909249466501),(1218,1720444885033402430),(1219,14899929223),(1220,14093884496543291547703),(1221,103367843486942513972305945),(1222,3137857),(1223,38386973832963681350451225),(1224,38387453479834795660148768),(1225,38387896273750158727315488),(1226,68725181407252),(1227,869296994543542434),(1228,120960574922900),(1229,123706400776327),(1230,1153054010859290784),(1231,11363577185613537116185),(1232,945882303675396962261567692846),(1233,14130714927699797540944),(1234,136905640345652),(1235,6715303975492518330420),(1236,16711122996),(1237,1153060608666992819),(1238,38385793097219529056239648),(1239,16980549716),(1240,262470492037476332793191841836),(1241,16980549684),(1242,76473007717332334281031812),(1243,1098995419684708499),(1244,968383332164452484),(1245,16980582593),(1246,9445872513898734166197),(1247,1711436586065731685),(1248,228704928907344),(1249,104465886789779),(1250,108864805871761),(1251,14093884491596093440062),(1252,1098981675453816980),(1253,13758939272),(1254,105015844151461),(1255,3416373),(1256,154484940881940),(1257,623959260079299922255556116500),(1258,14430126215),(1260,4686036006804967432272),(1261,1531270607113969684),(1262,102770058244436240212721693),(1263,3579051200253008281620),(1264,3514709),(1265,106115154460822),(1266,1085473624411111560),(1267,118210789007510),(1268,1026937272400904263),(1269,1031448024155627655),(1270,123709488152726),(1271,3383655),(1272,1720444883154198590),(1273,116010759012502),(1274,1139534415481462938),(1275,9445872500154973159629),(1276,38388006967746293205024816),(1277,689133764974985270),(1278,1121499673590669476),(1279,9445746390018014355616),(1280,616563356175674532110252384280),(1281,9445872508950126370985),(1282,945889557857517472536567668758),(1283,3579091735399373209620),(1284,13577744987886713684072),(1285,1085473624411127944),(1286,4685765758937930711072),(1287,3121461),(1288,4612235486722340921369),(1289,4612194982366664212548),(1290,20737663098),(1291,2040021),(1292,84122707067025),(1293,106389641590200916993515552),(1294,229251731570708),(1295,12986944728737794727953),(1296,4686035980413466722342),(1298,563012080190726176),(1299,572025876515373088),(1300,1955580069388444942356),(1301,1724930340168548422),(1302,77378373736312819101745312),(1303,562996686222671901),(1304,76171329727819428086251716),(1305,1400666216913584157),(1306,1139514621721690274),(1307,25703719034),(1308,23690453114),(1309,563017030140821536),(1310,169328482099236),(1311,1121496924677243028),(1312,29319919505397767626555414),(1313,12618144956902162448454),(1314,11474446833129337110590),(1315,11806488200064608370720),(1316,1396149973036736550),(1317,4686022487209387999264),(1318,13208765042928458195045),(1319,210562987049040),(1320,1157563658807017569),(1321,3514711),(1322,492738522240456913618874048534),(1323,124826092322162295106363431),(1324,125908377288852),(1325,4612235509264812777494),(1326,4686035998007800537158),(1327,11437553318590417379366),(1328,1531270608053510173),(1329,17181909173),(1330,25502408829),(1331,11812544675),(1332,8855464076159572877366),(1333,4612235510912603635741),(1334,79171347292193),(1335,2398355981899552522260),(1336,1531271707766464537),(1337,563017030140936224),(1338,4685909891720340357152),(1339,4612235516959917588512),(1340,4612235516959917473824),(1341,28412966863738020437475350),(1342,6198669025793597128729),(1343,1711436586065731629),(1344,11806425149670294814737),(1345,633901773896676373164203933905),(1346,17181909221),(1347,4612172461618674302996),(1348,604183958513105492054295355412),(1349,186925231808532),(1350,1711554783766814740),(1351,169882935795732),(1352,1531393203801333780),(1353,1121526064957112516),(1354,1121521664493650016),(1355,68725181423641),(1356,1085498366040080493),(1357,1098981675453816996),(1358,1387155418165714973),(1359,123314603042287727034376258),(1360,186930197864530),(1361,572025877857714196),(1362,4612235516961259929620),(1363,1855551773201834004),(1364,2039989),(1365,869298644079460514),(1366,11806425167262682431505),(1367,34156139369260888378179616),(1368,1157562001888608368),(1369,2531609),(1370,1098981675319574661),(1371,1098977826827509908),(1372,9002970490152766840979),(1373,15237582613718174720038),(1374,1031448573777313925),(1375,105559626096665),(1377,5192923331761572848961158962184401),(1378,2398292919958219440136),(1379,2810165),(1380,26297162157928485549711380),(1381,959382182505652377),(1382,1585320401456832537),(1383,26297162157928486757777430),(1384,846811137941312940441556729943),(1386,1445673074249859080),(1387,2398292919958219440148),(1388,1540278906014556182),(1389,572025876515315744),(1390,134702926586006),(1391,136902083248192),(1392,117659019255903),(1393,235303877386260),(1394,4685765758938132119572),(1395,16711483516),(1396,314474553079800153585719427120),(1397,84122707042440),(1398,136903559659604),(1399,810701263603138593),(1400,15905980557),(1401,1013430876867526816),(1402,1099004218328064164),(1403,69274937237525),(1404,1121527164602957950),(1405,572025877857714244),(1406,1441187618107924505),(1407,104465887019161),(1408,22885163133),(1409,563017029469773844),(1410,124825649627337670324174870),(1411,8043748802220791185540),(1412,1531271707766267929),(1413,32039670540121858879045636),(1414,9445872482559229968537),(1415,14093884496544566927454),(1416,1031424932129742981),(1417,9335137994716412084388),(1418,136905574195425),(1419,123709756727494),(1420,118210789040275),(1421,1117010917370028164),(1422,423386199433068564),(1423,4686035992510107721753),(1424,109413689344135),(1426,131957435981998),(1427,314470321470415540720478142508),(1428,7674777876553801015432),(1429,1071983720276615343),(1430,69521167673649411661299865),(1431,936857587298787463),(1432,4686036006804967432230),(1433,1139543211977056432),(1434,14056991010046415265854),(1435,1153045214430601376),(1436,1153060607928934560),(1437,37783433323421443952320532),(1438,9445818439364976591008),(1439,1153045214095081632),(1440,1720497666020860029),(1441,2040037),(1442,84631817960028642350407700),(1443,136905574195393),(1444,100617259835415),(1445,127005875388591),(1446,114358336675909),(1447,9445872513900143747260),(1448,8855473099851636269140),(1450,127008760733831),(1452,9003042556540749947013),(1453,124807187701924),(1454,124806717800596),(1455,1153054011731746992),(1456,130303671771268),(1457,1026937277165666436),(1458,1013431976714248337),(1459,131403921899695),(1460,100617462079638),(1461,76473819180408546650243222),(1462,13208364209916567396390),(1463,127007552766087),(1464,7748766888976957276835357435682910),(1465,100617260679231),(1466,132506252263560),(1467,9445746381770133438626),(1468,104465887043719),(1469,38387564200851427920691238),(1470,1139534415078768788),(1471,1099010815599329485),(1472,1139516821281816738),(1473,130857387729094),(1474,106115154362518),(1475,1139543212245655728),(1476,111225344864159682825683021),(1477,4686035998008270110752),(1478,572010485097414688),(1479,1396163717401862163),(1480,1396149973036507155),(1481,118210453495986),(1482,1117010918041362486),(1483,1585336894333083680),(1484,38386973864499874327953428),(1485,3763487110841554223108),(1486,9445872510600199241915),(1487,936862535100989575),(1488,139102516822221),(1489,136354408882380),(1490,1117010919182401686),(1491,1139547059596730551),(1492,13208440776058035019846),(1493,118207567093831),(1494,1004420928095387712),(1495,1585329197751574560),(1496,1711437685778686053),(1497,118211393142934),(1498,25502392379),(1499,136353871487108),(1500,14094753694022032171055),(1501,123706400776342),(1502,1720444882952527919),(1503,277330608654923736974124138512),(1504,9298127387684947132540),(1505,13208337187768711176199),(1506,841831266974903526344485814276),(1507,13134568226422474448964),(1508,9002857884217687482516),(1509,1139531666433941652),(1510,210015244607582),(1511,134702322122836),(1512,130857387704535),(1513,108312969494662),(1514,968378385771675814),(1515,1720444884026376251),(1516,76171329655755785862004884),(1517,4685765758938132119574),(1518,66498779337645340180627590),(1519,9150584977888808198276),(1520,118211594346631),(1521,2398355970353002627092),(1522,1117010918779699332),(1523,1860056473280430142),(1524,1139548711078707404),(1525,37783433336941040001228877),(1526,886432171444096440866301599782),(1527,127008023117960),(1528,136355616866513),(1529,138553499295951),(1531,940937193163791767716250689618),(1533,572025878663118880),(1534,968379483134885942),(1535,2941239),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,38386973864499874327928857),(1539,15827450544176243048456),(1540,1040455223410442393),(1541,118211795656837),(1542,114362967720069),(1543,208915598770267),(1544,14430126287),(1545,1026937276561686660),(1546,237501021814816),(1547,1026937277233332422),(1548,122060220588167),(1549,8523395679379461947524),(1550,139104932602037),(1551,7261894951168312449307894763348000),(1552,1468220762757849127),(1553,11437445226701466550279),(1554,1531279404347629573),(1555,16712081601),(1556,1585320401457127453),(1557,1153045214564835488),(1558,9445872500154704396441),(1559,1616862093603905637),(1560,1585336894333050960),(1561,1121513419298078868),(1562,92369715404852),(1563,127008022913171),(1564,99516540985477),(1565,76473782561672966145056988),(1566,1139534415078654100),(1567,111225344864161882049978405),(1568,3579091736498884837398),(1569,999917328870596761),(1570,25703735421),(1571,37782510954692559136620573),(1572,815239503753126021),(1573,139104933019841),(1575,16980582641),(1576,81304430810679363213336642),(1577,7785255666367503343748),(1578,279807395833728110513388732462),(1579,756692708597334161),(1580,87971198992519),(1581,87971199090823),(1582,4538335942979289874454),(1583,1031432078955454612),(1584,1121527164602957921),(1585,100617260753049),(1586,1099008066954502308),(1587,1121526065091354820),(1588,118211795796118),(1589,959366237707739270),(1590,3579078225700204052500),(1591,1531270608053510169),(1592,136905372270688),(1593,127008023118020),(1594,314473646385435442613838397520),(1595,125908847091925),(1596,72543814259588357871050887),(1597,125908847075538),(1598,9445872506202488479932),(1599,123709488251078),(1600,13134590746619634556964),(1601,572025877991956500),(1602,810683670544523289),(1603,9224471042172816867506),(1604,169328482099220),(1605,1098999269653364869),(1606,1121517267790217349),(1607,10330415389651731947542),(1608,10330613566177009647636),(1609,1531270607113789465),(1610,38386973832974677137874966),(1611,945901042652929931547968520241),(1612,38388006967726499579748405),(1613,12987079838376353341469),(1615,1013431976714698897),(1616,1531332180906229780),(1618,1387155418031472669),(1619,1067452079008948356),(1620,1117016414794096793),(1621,1787984030600568836),(1622,127008962683044),(1623,129757741752484),(1624,257522057164172478927826354196),(1626,118211594543254),(1627,1400686560898859058),(1628,761192459732680849),(1629,1445702214193750041),(1630,1098995421161300116),(1631,2398355982999064150038),(1632,127008023093384),(1633,16711950529),(1634,1013427027905642644),(1635,122060220809351),(1636,122060220833927),(1640,1116940542048395317),(1641,139102651064525),(1642,7121289985950399873177),(1643,123707340431513),(1644,14430101639),(1645,15385134050509878386741),(1646,1441187619047448601),(1647,15101255815),(1648,761196308224704647),(1649,1121517267924459668),(1650,125908376780947),(1652,114362498228377),(1653,9445872510601273245907),(1654,11437553318590417354774),(1655,11437553318590417379350),(1656,93696436884977388666396697),(1657,114362364010649),(1659,127008022667411),(1660,38387453493361538668937248),(1661,1441205211435089949),(1662,1004416529646256264),(1663,1008859097451470873),(1664,14698602646),(1665,169336803598356),(1666,122060489285782),(1667,1099008066820137156),(1668,8449559153044570308740),(1669,132506252247176),(1670,125908376821907),(1671,87971199107207),(1672,100616052613255),(1673,92919471218838),(1674,1139534415078768836),(1675,2039987),(1676,136901949841558),(1677,1121514517467422873),(1678,98967322140813),(1679,9224227824150620029075),(1680,1040432131183288470),(1681,123707340300436),(1682,1031424932129874068),(1685,15237433991081509568534),(1686,981901280825409620),(1687,131957436039345),(1688,6641517000300547833908),(1689,5192893615155299808382027172421801),(1690,2576128490155799620174094440783916),(1691,4686036004055785652256),(1693,4686036005155297280032),(1694,123709488251063),(1695,123709689569415),(1696,15237433991081979469849),(1697,671106171855872082),(1699,1040435979809603753),(1700,968374537145360519),(1701,824256599686324359),(1702,96768365985945),(1703,815244452427899013),(1704,1117016417277452494),(1705,72846082459332233862955144),(1706,6715425574331791884309),(1707,125908511531156),(1708,130857387729111),(1709,11474446838077608960055),(1710,14094316844858177626215),(1711,115457101809203891151839319),(1712,14093884498193632993367),(1714,238047824592916),(1715,132506520756388),(1716,10330307299411780313096),(1717,134706148204710),(1719,13245334269153927553118),(1720,16644120592),(1721,136349240860804),(1722,11363649242107861958661),(1723,9224471041622993944754),(1725,131957436063921),(1726,9445872508950931742893),(1727,1324087980348203017),(1728,12617996332616565071891),(1729,824251651548455047),(1730,116560313360519),(1732,968373436425642131),(1733,1121523313090568342),(1734,4686035980413466746918),(1735,13577312602188096593959),(1736,122060220211335),(1737,1720444884026613847),(1740,2576128491667288936085707345477676),(1741,122060220833975),(1742,1387155418434150425),(1743,1022438075987951764),(1744,824255500174696583),(1745,9482747966750479745108),(1746,25692072022792769515028505),(1747,72846488530926476014780590),(1748,238048629997600),(1749,210560839303200),(1750,1085498366040055973),(1752,28412966877248818111520788),(1755,25692699063457092894621713),(1756,122060220588179),(1758,96768366002309),(1760,1040455773166313607),(1761,119687567288493311217205314),(1763,120960574496901),(1764,11437373172956055117849),(1765,968374537145335961),(1766,87971199082632),(1767,14093884498193834369086),(1768,959354691828908165),(1769,14093884496543895789647),(1770,118211795673183),(1771,12617996332616565317651),(1772,968374535937269896),(1773,7342691439533838475398),(1774,1139534415213011077),(1775,999917327058518166),(1776,123707340300424),(1777,114362364010641),(1780,134702926586022),(1781,38387453493357689371549721),(1783,1720444884026400827),(1784,15089828501747556081668),(1785,14093884498193834369118),(1786,1441214007528112173),(1787,13577312605488242360365),(1789,14905541226988472623148),(1790,7748766872050630666602952947974206),(1791,13208422760010325221414),(1792,9150409318808891129956),(1793,959350843336884357),(1794,119989023840511190087385094),(1795,869287647083937940),(1796,1531279404348096589),(1797,92364681191445),(1798,14093884496544365289527),(1799,1387164214124453908),(1800,132506252263620),(1802,1040455772025577607),(1803,136902151168150),(1804,13577312604388730724423),(1805,7305658333200229924999),(1806,1139543212245418148),(1809,1099008066954502340),(1810,106113677393944),(1811,869283249036984348),(1812,981897982156111924),(1813,104465886920839),(1814,465527215438950561632823577518010874216470),(1816,981897982156128310),(1817,123705327009937),(1818,208915598811237),(1819,229256563925093),(1820,1116961432769544212),(1823,1008889885857849365),(1824,16376037428),(1825,119860593524904),(1829,1134975281522974741),(1830,108864805871769),(1831,8264952076524132671509),(1833,136347831148597),(1834,8855247886883912065045),(1835,8412526029114077519893),(1837,761196308224704657),(1838,132502493905041),(1839,1085469776657326242),(1840,1031427681043259561),(1841,105015642783906),(1843,119860593524764),(1844,1932095923027591238),(1846,1441214007528112175),(1847,1040432130579153043),(1849,1008906931979452512),(1850,1040432131384615062),(1851,1080990916444233878),(1852,869294794445946934),(1853,104465886945415),(1854,136349710737540),(1858,8449478080004202184840),(1860,14093884496544566591535),(1861,4612172453921891459101),(1863,76171329727819427079618756),(1864,136345146531861),(1865,8412526042313049579686),(1866,9335137974922853712048),(1868,9150269655537758511159),(1869,136351724003460),(1870,1121520014353891380),(1872,136349643087893),(1873,84122774044798),(1874,131957435982015),(1876,136345952182359),(1878,2398355968703735185428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710773,get4 s2710773 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710773 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9662ae85571735 0x3a6c51a81bf16b5 0x232c73a8b4b0d1e 0x23540ba81510a3e) (w 0x211c14682f50fde 0x251408688e10116 0x17ec700880e821b 0x251408688470116)) (q (w 0x43474c82f4821b 0x27445c410d928a 0x22c17a81751952 0x22e086894511d2) (w 0x27620483ff0015 0x4ea086cbff0a19 0x1c04192415182fa 0x1ea424a8c4082eb))) (q (q (w 0x1e12138c41f1c16 0x9c4143c1850316 0x204a138c0fd1c7e 0x16b456742e3992a) (w 0xb8a174c10712b6 0x1e2417a87f9020e 0x304138865285c7 0x201417182f50b92)) (q (w 0x194a138c08b07fa 0x22c06083fd0236 0x1da2171c5c904e2 0x32544ab80fd1432) (w 0x12543fc8305101a 0xbd462780c11026 0xb8c138808b100a 0x382c3c44271901e)))) (q (q (q (w 0xc0e0c6870e85c7 0x9c2190c6ad0589 0x13140a742718bce 0x9c6138880e86ab) (w 0x23fc47e86710081 0xd22020c6bd0d82 0x206c269836700de 0x3a4441643d998be)) (q (w 0x22a1f5c9450116 0x139a1fec9451d42 0x27241778a351cbe 0xd4c1a144538baa) (w 0x247408584370ca2 0x1c1c53a8c4112c6 0x32c64d81850e12 0x211c18287c901ba))) (q (q (w 0x12541fe808308a6 0x107c1ec88c311d2 0x1fbc43e808b0182 0x251445c827105ea) (w 0xc14311434387d6 0x247473a8259108e 0x310438380fd008e 0x23a424a8c9b14ea)) (q (w 0x2f221fec185083e 0x32c1fe4453946a 0x147c46587c901ba 0xd0c47083d91186) (w 0x1fbc04580c107d6 0x2354138824305ea 0x9c465489451172 0x25141f5808b1d42))))) (q (q (q (q (w 0x11e425084ca8117 0x3762e182ce8197 0xd2a121c3050ff1 0x56c23a42718706) (w 0xbd61bb843a82b7 0x155416a82fd0c45 0x3f428c851b0b86 0x2474521845706de)) (q (w 0x11521a1c49511fa 0x175422943778a06 0x28d45ce821087b3 0x2c1a743eb8baa) (w 0x2eea1fec011002a 0x2b0c1cc443b81fa 0x115608c8d3088a7 0x1e8a22cc0fd19dd))) (q (q (w 0x1c4c25a44e78106 0x16b654f89548a07 0x41402188f90275 0xa9c0da86a68c8b) (w 0x25bc25a468b9c1e 0x5d4183868b0d4a 0x1ff40c586450d1f 0x113c57088131016)) (q (w 0x191438581408c8b 0x62c227880715c2 0x1fb440246458fee 0x22c322880f1002) (w 0x1bde2f987e88c8b 0x72a322c6450f11 0x26d41168607006e 0xd8c23985dd1526)))) (q (q (q (w 0x22c4d7880f1002 0x1fea0e5c64509ae 0x72c04589af1896 0x177601b84448397) (w 0x132a303c36b157a 0x18bc49e8b3903b2 0x191623f88611172 0x72c40747019172)) (q (w 0x1c3e0bf87ae8397 0x206e23c84811a59 0x39dc24a80fd11dd 0x2144627818b1136) (w 0x21ee04588971116 0x5d2477cd0305a9 0x23bc17e88e9092a 0x21840c581e301fa))) (q (q (w 0x23a424a850291df 0xc3e103830e8a07 0x23bc09d86750a05 0x21ec50b88610316) (w 0x120c3d648ef8396 0x91c10848f988f6 0x24ee75484b4848f 0x285c430818b0a05)) (q (w 0x72c43d88ef0cb6 0x140c50b88b88a07 0x26bc72081cb10f6 0x15544be45038116) (w 0x1c1c28d88fd123a 0x125452084b906de 0x22c50b88388973 0x1eb2281c503108e)))))) (q (q (q (q (q (w 0x21ee2de85f31742 0x398c16a829305f1 0x21ec309860f0462 0xf5c3f781e3120e) (w 0x10145f442f988fe 0x9cc501860f1666 0x78c30a81730462 0x94a0b9c3d70fde)) (q (w 0x11fc0b9899d02d2 0x22c4d783d7112e 0x1f4403d845282d3 0x241c74d887b06ca) (w 0x5a423f83d705f2 0x22c4d783d7112e 0x25a4645827082d3 0x5ce2e185c5052a))) (q (q (w 0x24744e78e890d15 0x29bc35e86bf0b52 0xbf43e4817d064a 0x41443b82d51186) (w 0x21f446a81e301fa 0x11fc0b988e111d2 0x26bc1eb87ef112e 0x3ab43e442f98116)) (q (w 0x5cc0f182d505fa 0x5ce1eb87ef08fe 0xe64215837b1aa1 0xd9403d8c8b072a) (w 0x11fc17c81731d36 0x22c4d783d7112e 0x26bc1eb862b105a 0x17456a41738116)))) (q (q (q (w 0xf5c0b9886085f3 0x5a60b4808b135e 0x5a442387ed1071 0x5a60e5808b0a06) (w 0x3a6c14989971b79 0x78c18b8b85059a 0x22c4d78c4b0fde 0x5cc625884682e7)) (q (w 0x72c04589af02d2 0x5ce12f8dfa82d3 0x72e26b81c31579 0x155428d868715a1) (w 0x169c47a861d05fa 0x247447e84950686 0xf5e23f87b88687 0x114e1a7834b12d1))) (q (q (w 0x5ce19281730655 0x151c5d085bd1875 0x19e0338e1a8a07 0xa822a3c1e30685) (w 0x285c3d245c3850a 0x5a604581690f2a 0x25f2307c4150731 0x18564c58d2b110e)) (q (w 0x1a1e43087ed10a1 0x41c64881510f79 0xa9c10a832a8fa3 0xe641ae81d890ef) (w 0x225c3bf84150992 0x22c3e885e707ae 0x5e409e805d02a2 0x5a4083813b030e))))) (q (q (q (q (w 0x4f60b4828313a2 0x41c47e891d0c29 0x2afc09d43d7892a 0x177c4ac83d70cda) (w 0x4f4430868710aa 0x22c4d781070bf6 0x191444b413d82d2 0x26bc257862f0bbe)) (q (w 0x1f2230ac31f0116 0x41c09d864582fe 0x19b2343c6151172 0x185445c868707ae) (w 0x26bc09e8c4b11d2 0x20c209ec1690116 0x2084648866d07ae 0x207462587ed102e))) (q (q (w 0x5a4083813d105a 0x2b9209ec08b135e 0x2ce43d043d784be 0x1a1e09e87a48c2b) (w 0x1f4604587ed0f29 0xdbc6ba8ac71485 0x73c11f851b034a 0x33bc52f8b8f0216)) (q (w 0xa0c15c83470a02 0x177a3f6c555060a 0x1a1c04587950ba6 0x42427f45df827a) (w 0x294c6ba8a050216 0x1fb435586b1139e 0x28041eb86950f36 0x23d431185f10abe)))) (q (q (q (w 0x1e7c15c83471312 0x42618284950506 0xa0c0848d650ec1 0x18943d1878f0f32) (w 0x1a1c3e8878b0bbe 0x174c625813d02d2 0x4f4343808b0f2a 0x1f22084c13d0f52)) (q (w 0xd22084c10901a2 0xda41d78011002a 0x424416413d86d6 0x109422b4109928a) (w 0xdae2138dd682d3 0x1e543f881090f49 0x1da21ebc1090116 0x454737455f84c2))) (q (q (w 0x19e1b780668bbf 0x654315847f1339 0x1f462e88c648d0f 0x15041b18d0714b1) (w 0x10ac22147ed8ba6 0x6da3f8c5d308f6 0x11d43d648878046 0x1e1e3c387ce91df)) (q (w 0x28a247ac0831415 0x41c4aac17f01a2 0x23f448d49578506 0x4ec337866d139e) (w 0xaba4acc0d11237 0x3c4225495b8372 0x540058011069a 0x174c2a6813d075e))))))) (q (q (q (q (q (q (w 0x15362dd8b4e8897 0x2b3c16185ab0219 0x110a086c2e90b5e 0x11fc48342e98b7a) (w 0x436083810c8b77 0x31f22dec0b301e1 0x16fc179895b0aa2 0x15462e9847f0fd2)) (q (w 0x34522dfc95f1b91 0x174c09e844b19d6 0xebc1a6444b88fe 0xfae6be83ea8fd3) (w 0x111c0a3842d18a5 0x44c1a441479b8e 0x371c0a384450232 0x241e0c287ae828f))) (q (q (w 0x271c58782db0619 0x2c3c2d386e885b7 0x174c17486128dd3 0x9de13b87d285d3) (w 0xcac192825f1105 0x220e2e084fc8c27 0x159a4adc5571b25 0x1a64309456784f2)) (q (w 0x1d9408d8cb89313 0xd8c679498b8f66 0x26d62e08610932f 0x323a4e8cbaf1311) (w 0x31432849d7820e 0x100c59440c581aa 0x16ac22885088807 0x1ba648e86e89403)))) (q (q (q (w 0x34341b182710729 0x32b40d481cb0106 0x444da8ba08397 0x1fc41ca83dd0712) (w 0xd8c2e98083132e 0x6a40d7847284e3 0x11fc2e98502932f 0xe64028838e8a07)) (q (w 0x280e0cd899c936b 0x1544179835d05d1 0x2a2a8c62f08fe 0x116a502c4010816) (w 0x360222dc10506e6 0x30c3094427884e 0x2c12061c17d02a2 0x143a309c10506e6))) (q (q (w 0xaf64f78b05057a 0x143e312862d10c1 0x204a3a4c1850e91 0x6d414f42438486) (w 0x2e3c160810b034a 0xa0c359865b1492 0x69603c8e028217 0x188a511c42908c1)) (q (w 0xb4c6ef82fd091a 0x1d6448285fe9483 0x148c29385210c46 0x251446c8d1b05fa) (w 0x118c2db85e28a43 0x23540918521091a 0x15945c145219086 0x149e09784668a47))))) (q (q (q (q (w 0xb3a2b2c5b708c1 0x292617e8a43825e 0x385a53acaa911a9 0x285c4484ac1825e) (w 0x2362563ca971587 0x4ea563cac7128a 0x2b1c46a4acf81b2 0x14843cf8a75104e)) (q (w 0x36b2290c8a311ba 0x8241d1840b0ae2 0x22ec31888e294eb 0x24743a98c96958f) (w 0xa84572869d0cb6 0x319a568c5e90506 0xa341684ad386c6 0x1b6423a8014960b))) (q (q (w 0x5ac0b385b30b6e 0x362c0dd8a7516c6 0x2d0c68985e30106 0x9cc2428da11a9a) (w 0x1f7c08d87c5189e 0x2c8e4a288988fbf 0xc9c35f890514ca 0x6143ef889504c2)) (q (w 0x1ee468c87df9116 0x24dc0c888510ee6 0x2ca608d80831212 0x1f7a599c11b1a31) (w 0x214449a8b3305fa 0x1ee40c88773126e 0x1dce44d811b1212 0x2cc444a89531651)))) (q (q (q (w 0x2d0c2e4888d1132 0x226c17e81cf0bc6 0x1b6414a8aff05a2 0x223c3b9807700d6) (w 0x9b23b9c11b1b16 0x1bcc59e8b7705d6 0x104c63d8a8284db 0x3412379c4790be6)) (q (w 0x11e426589f502ca 0x26bc21586f28fbf 0x1f7c45446f3912e 0x11e426386f30116) (w 0x1cd639a85868de7 0x17242098a851505 0x131c37985f308f2 0x28cc67746f388f2))) (q (q (w 0x26ba3efc8470506 0x11824fac8a90116 0x3c45be4a3386f2 0x28ca541c4291bba) (w 0x14b41a64a338946 0xde45198c191b72 0x30aa542c4a307fe 0x2ce47218b298946)) (q (w 0xd245838e10967b 0x4400a800b11a6 0x22940458d2c9697 0x1bce24f86f2914b) (w 0x39340cf862f167a 0x541d78349160e 0x1bcc59c800b0022 0x2ce6317819f1652)))))) (q (q (q (q (q (w 0x2cf624b855d0c45 0x35c0a08021087d 0x1c244b187130cea 0x4c40948348969f) (w 0x4fc00e813a96a7 0x74c1b9810c803b 0x2e4400e8650821b 0x1af436088ff0ce2)) (q (w 0x50401f8bc4803b 0x347a328cc250276 0xbea176c5f505da 0x84585415782ae) (w 0x50421f8439007e 0x10c28642fb8276 0xd2c1a684608087 0xc142f489188a1b))) (q (q (w 0x1b061fa8b888ce3 0x1af248cc63114c5 0x1dcc4004b5797ce 0xe8c1de8da68ee7) (w 0x16fe14185be877b 0x7f46c1807708a5 0x14625bbc5df03c6 0xdfc5bec1ab035e)) (q (w 0x329c5494b838fc2 0x1f42549c5cb09f6 0x4c35d47d18a82 0x43a5c2c00f0012) (w 0x38614180cd01c2 0x10e2066c0cd1c09 0x16dc4bd4b898846 0x2e6e5078a649723)))) (q (q (q (w 0x9da59bc47d166d 0x9de3e982f30baa 0x154c0d781a915e9 0x6bc0d4820b09ee) (w 0x17561848bd68aa7 0x14222a9c5cb0aa5 0x21fa57ac50b1842 0x2e7600780090026)) (q (w 0x7f4533808104fd 0x82c2b987cf04ff 0x2f2610681ab0352 0x1b4a13bc2770fad) (w 0x15cc3f985530a66 0x2e7400780090026 0x6a4105827e97cf 0x2aba105c20d0356))) (q (q (w 0x95c3a083f90312 0x2e140fe8a670102 0x2400989bb17ce 0x2e740d581a9001e) (w 0x82a13fc7871792 0x4c35d8573063e 0x154a105c00f0012 0x2c9428c4a679376)) (q (w 0x1b4c28f87e718c2 0x9fc10587d714ce 0x240098573173a 0x8340d781ab001e) (w 0x9fe0cd8b3e8417 0x8342b98b2516f9 0x6be0d781ab0a2e 0x155c2f489290b09))))) (q (q (q (q (w 0x1f3a369c5330a3e 0x1fd4369825703f2 0x6bc39c81ab0352 0x1fcc00780090026) (w 0x6bc2a987e4835f 0x82c3f185e70ae6 0x24009800f10fe 0x82e23b84ca835f)) (q (w 0x154e13081870655 0x1f9623e8477075d 0x1ce23f3c41515e5 0x399a28ec1cf0a3a) (w 0xe941d483ad02fa 0x4744f64929835e 0xeb449487a113db 0x6bc1d283a90696))) (q (q (w 0x22d40c28e668f43 0xe941d483ad0f42 0x4bc23247a1835e 0x22d60d7834d0696) (w 0x2aec4e385550a39 0x6bc1a5834f1322 0xc1419486bd123a 0x6bc246850c8653)) (q (w 0x9844e287408a3b 0x1ca435d851d0652 0x6bc1a58349116a 0x13fa194c6e10f42) (w 0xe52063c0c701ae 0x15ba06bc34b0692 0x147628c8515049e 0x1b6c370c6cd15e9)))) (q (q (q (w 0x22d62ed84428f43 0x21fa494c5cb1461 0x20420d49c58b9a 0x3c2533c38f072a) (w 0xd2c1a484491c9a 0x271435d8299069a 0x61c56a49c5835e 0x1d0436e80d90aa6)) (q (w 0x20c0408cc30e76 0x1eb41ca8a6700ba 0x15cc35d89c50db2 0xea41d6834b0692) (w 0x1cfa3a0c1af074a 0x1d0643f87411552 0x331a4e2c5b91a95 0x127c6634a678946))) (q (q (w 0x2aee0758448955f 0x90626a8241183d 0x234e469800b0e81 0x2b562048d3f002a) (w 0x226a59fc37b182d 0x26541524b7d942e 0x2df44744a8f951e 0x148e1c28522970b)) (q (w 0x34222eec03b0bb9 0x2acc09f4b9d86c6 0x296209fc107147a 0x16a44df4ab3973a) (w 0x1c6432d874f053e 0xa7e2998c810e36 0x119a38cc4291865 0xfa4230471b99fa)))))))) (q (q (q (q (q (q (q (w 0x176c55c4b9d8a2a 0x252623e89489573 0x2ae25e4c0d1054d 0x14ec3024ab9885a) (w 0x2f9e0c0832a8a77 0x38425f4c49f1a09 0x7bc24e4bf586fe 0xd9455d41ef83fa)) (q (w 0x29642e084fa9577 0x10242944bf986c6 0x22061b388810732 0x176c21680e7088d) (w 0x1c4c335870897ff 0xdc05b834a8cd7 0x5f40688a6e9833 0x300434a4c1f8506))) (q (q (w 0x30ae24a8bfa9843 0x106a619cc5d1295 0xde40054c3b87be 0xf8459f4b07960e) (w 0x2cfe28a851d0746 0x160667c85811321 0x17fa1b4c3691989 0x95c19d82fd166a)) (q (w 0x2cd62f485330da6 0xc9c20a81810ed5 0x1ec401c83050732 0x65408d86ef102a) (w 0x6740a74c4b80ee 0x984100876b006e 0x312a626c07704ae 0x14cc2ff87530d8e)))) (q (q (q (w 0x208c3fb8c4d0bd2 0x269466188171686 0x312e74e88310bc6 0x312e62581950e61) (w 0x313653b85a9197d 0x115262ecc2f1751 0x157c5f344559896 0x38cc5dd86c70ed6)) (q (w 0x11543d889bf0ea6 0x205c313882f0bd2 0x18c441588310c6a 0x11565a188230bca) (w 0x2c3a625c30516f5 0x1b343278c030bde 0x279c16a46cf8d9e 0x142c28481cf06de))) (q (q (w 0x2ebc1ed87a093cf 0x1b86370869087b7 0x20723d0c86d105d 0x14078486d942e) (w 0x26045198e2898bf 0x31fa4c0c5cd0852 0x15cc26d8b3f0b82 0x244c277898106fe)) (q (w 0x31960cd8b349303 0x2f1a039c27900e5 0x31f62998c678a3e 0x209263fc41f140d) (w 0x323e1b7837f1752 0x178a258ca390961 0x32466308a398b6a 0x3a4a64acb431059))))) (q (q (q (q (w 0x2c9469782098412 0x16d459f816f06f6 0x20942f18a171922 0x20b464a88230a3e) (w 0x2cfa64ac5730fee 0x207c3a389ef191e 0x173440e8095137e 0x17a441385e30b6a)) (q (w 0x1e8441185731062 0x1b3e3678af4992f 0xfc464dc9ef123a 0x26fc495874707ea) (w 0x17a44138819012a 0x213c43684d50a66 0x208c64b88250ae6 0x1e8441887f7192a))) (q (q (w 0x32564168b43105a 0x20b464a8c271055 0x32546618820992b 0x150c7114c95905a) (w 0x325e08e8d048a87 0x29641b185c11251 0x27bc48e8dfc9253 0xfe450f4c9d8aae)) (q (w 0x308e5e18c22943f 0x24da39fc1270e7d 0xdbc2844ca3823a 0x142620e85ab08c2) (w 0xdfc26b824f0a31 0xe422b6c56d0ade 0x24547064ca780da 0x32a602481d4922b)))) (q (q (q (w 0x314a659cbd30729 0x2e5c1ed407980f2 0x314e1b2839087b7 0x26c2117c22f0121) (w 0x4a41684cb98baa 0x147c49c4cc5852a 0x2cc1a54ccb985e 0x33265118cc90cba)) (q (w 0x1a52096c12d0e7d 0x18dc4a4423f847e 0x360068c5e8e7f 0x25262218ddb08e9) (w 0x317e24f84a31c51 0x338a666c5b308e9 0x333e2148c8d1992 0x15ba256c4ad14c1))) (q (q (w 0xdfc6094ce784a2 0x1b243714ceb8106 0xf3c13083fb06b6 0x332c63a8ae90092) (w 0x155c28f8c2f0a16 0xd6e29985e909aa 0xf3e67b837f1965 0x88e1708223048d)) (q (w 0x353c51f424783ee 0x1eea364c1bf03c6 0x29ca371c79701a2 0xe0c70a4ae9830a) (w 0x332e67385169967 0x79c595825105a9 0x2cae17089c884a3 0x2e459580bd056d)))))) (q (q (q (q (q (w 0x2cc15b40b98bb2 0x171c17282e71392 0x176414684d70172 0x13dc1188a9a8173) (w 0x135c0f38211038a 0x2f605c80130bb2 0x2f414680b305a1 0x13dc11882b4817b)) (q (w 0x9420e2c5d9038a 0x2f40e28211024a 0xa3426b80130172 0x2f626b8cb28173) (w 0x6ac0f489830695 0x2e426b85170a2a 0x2f422986ba838b 0x2e626b89830172))) (q (q (w 0x13dc2c68a630fdd 0x2e40d481af0fd6 0x2e62ec84d7038a 0x2f627d8abd0691) (w 0x71c0e2c7410e09 0x385205ec5d9017a 0x6bc3f541e7870e 0x28bc06f8994835f)) (q (w 0x4f609e84f483d3 0x4f2118c41f0c95 0x22c454413d8bae 0x342244251912e) (w 0xa4c4e642b58856 0xd74205839885cb 0xe1e0688d6885cf 0x17fa229c5d7190d)))) (q (q (q (w 0x1eb210cc3230432 0x27d22c6c47708fa 0x11fc40d45c78b92 0xce619c81ae8d77) (w 0x366a382c5db136d 0x6a460c47eb894a 0x26562548c969037 0x3382308c5d10c21)) (q (w 0xc4c17649b78326 0xc4e2178aae85db 0x2fe23f3c1990fcd 0x326401249cd8b9a) (w 0x33e31680ce804b 0x9c24fac3851739 0x18dc13641cb8396 0x9c61d78b4a84db))) (q (q (w 0x22021d7c3c50779 0xb2407043bd80f6 0x22060f487ae81c3 0x20be3d380d9105d) (w 0x351a440c8810fed 0xd7c2a14aaf862a 0x20c437887cc8a87 0xdde1bb8974957b)) (q (w 0x148c277835f04e1 0x1802291c57317ea 0x1bec22b4b2b8bd6 0x2c3c4a5875b026a) (w 0x13ea09ac4950aae 0x135c4b6445786ce 0xc146d58e0c9697 0x317441f4b9d82fa))))) (q (q (q (q (w 0x23aa5fac8491096 0x82a5fcc0fd19de 0x307c3e5420b8942 0x1a9260cc8eb060a) (w 0xeac2444c07980e 0x132c1df84ce8757 0x226472589a48913 0x6c46584c878b9a)) (q (w 0x140415c828303de 0x4bc4244c9789aa 0x218c4d28c199832 0x325c4244c999986) (w 0x32643d381230106 0x2b1c28f89a50b6e 0x172c46284af0bca 0x1bbc2628398992f))) (q (q (w 0x30643d344c58106 0x179464b8351098a 0x330c4318c87134a 0x2b1c2f244c59022) (w 0x23640578ac78a3e 0x22642e588c5095e 0x325e4558c198b9a 0x1272262c811098a)) (q (w 0xe401b88f70246 0x2cc43980570dbe 0x17342e587a70286 0x326626285011022) (w 0x325c280812f0939 0x3dc002802d006e 0x13140598c990266 0x3de40885cd1262)))) (q (q (q (w 0x78c6a386311995 0x24cc2f244c58bca 0xa0c4af8bf8992f 0x257e2578c97134a) (w 0x21244b4837b0989 0x23342dc85b512be 0x3de4088c8701ee 0x12bc563495f9722)) (q (w 0x2e465b18388958f 0x2042563cac7015d 0x2fe64af88ab1832 0x325c4758a55167d) (w 0x172c2da84af12a6 0x173444c841f134a 0x23344558d8b1092 0x204407b895f17f2))) (q (q (w 0x257e07e897a81ef 0x21246c58ac71199 0x22ac21d87a7020e 0x226407b80fd12be) (w 0x16dc2e585cd118a 0x178c07bc81111b2 0x1acc3ae89148877 0x245618287270e46)) (q (w 0x396a4afc25703f1 0x984523497b833a 0xf0c60b49a5830e 0x27fc6854a55871e) (w 0x278e07e89e293ff 0x2b1e215847718f5 0x238c28f8b431189 0x6241fc84b897f3))))))) (q (q (q (q (q (q (w 0x20404187810f4e 0x16746de8bc11156 0x3484188826f01fa 0x78c68b8d47155e) (w 0x238c4758bf9119a 0x309c21d88bb0fe6 0x12e621d88e68623 0x167606089650f95)) (q (w 0x1f2a3f9c31715fd 0x259625c88bb12ce 0x344c6e680390535 0xe5c1cc81910dde) (w 0xfbc1fc878100fa 0x1e9c25c88bb12ca 0x16740a5429b9022 0x1e9c25c88bb01fa))) (q (q (w 0x20c61388631882 0xa6c47188eb092a 0x239c25c88bb083e 0x1e0214dc7a71022) (w 0x60c01b886300e6 0x37343e580f9030a 0xa6c0bc80830dde 0x22ec40882990f4e)) (q (w 0x1782039c4330972 0x239c46285cb0c7e 0x2043d5429b8972 0x12546d881890f02) (w 0xcb416181cf11d6 0xc444248283020e 0x239c25c88bb0536 0x2bc03980d91022)))) (q (q (q (w 0x23ca14dc81111b2 0xc444248107073a 0x22ec46c8495015e 0xa6c03980d90972) (w 0xb0e47588e71022 0x2b3c336854711d5 0x21244668d8b01fa 0x2bc0c584cd0a3e)) (q (w 0x238c14d82c310c6 0x239c25c88bb11b2 0x274a14dc0731022 0x12e445d841f0316) (w 0x2c72161c07301b2 0xa6c5a385b913c6 0x239c161886301b2 0x125447542c380e6))) (q (q (w 0x12e445d82c30623 0x12e418888ba8587 0x73c72e87808623 0xc446d88a7b0312) (w 0xb0c4248283020e 0x107c03980d90536 0x1ce40884b91176 0x1cc0c4c9a911cd)) (q (w 0x5660ac8bd880e7 0x14b4100859317a1 0xdfc24e429b893a 0x484687429b8536) (w 0xb0e1308be68243 0xd62188c415193d 0x41c020432d8c9a 0x2b641604041864a))))) (q (q (q (q (w 0xe821acc8ff11fa 0x241429c83d51656 0x7453b8d4106b2 0xc942d486bd0d7e) (w 0x20644138041197e 0x41c64a88170f42 0x325440b8c85102a 0x145c1f284c4803b)) (q (w 0x178c2da85b912d2 0x147c489404183c6 0x1fdc04a8041104a 0x209c00e8a17103a) (w 0x21b200ec4550f16 0x2d0c411851f012a 0x20c21cec827104a 0x205c0208815060a))) (q (q (w 0x1fdc1ce801d192a 0x172c58a401d9d3a 0x178c0f18d6a8083 0x12341d8835a873b) (w 0xdbc58b84611c52 0x2d0c2db882318ba 0x205c3e98a850bc6 0x20c43d084af192a)) (q (w 0x254c4158981104a 0x118a1adc01d103e 0xca462f8431025a 0xe04411836706be) (w 0x2041cb8399191e 0x1c844d2876b082a 0x38343b0875b0d8e 0x213c3fb835b102a)))) (q (q (q (w 0x20ac41885e91302 0x1e2c00e881f12a6 0x325440b87a108aa 0x4b62468a4a803b) (w 0xc142f48a6b0f61 0x20843d08c95102e 0x205a1adc831003a 0x744108c9515de)) (q (w 0x118c17e812c87ab 0x16dc00e882115ba 0x20c409787a10bd2 0xd6c40a83d50bc6) (w 0x34240178472825b 0x18fc2f2402f8b82 0x1ec21eac5fb06b7 0x205c2f4849515d2))) (q (q (w 0x4b440f87a1192a 0x52a00ec01d1042 0x732096c6ef0eae 0x7fc0fe8221006e) (w 0x20c222ac87302de 0x18dc501401d803a 0x7600e882c8973 0x131627a83c71461)) (q (w 0x33a2119c23316c1 0x2aac00e44cd86fe 0x164e2098d328a8f 0x167614189730541) (w 0x1dd2179c2f30039 0x3f45568d130322 0x16a431382c1113a 0x1d746e789111156)))))) (q (q (q (q (q (w 0x178618286c30d5e 0xdbc0ff8a09072d 0x1cbc2858ba9039e 0x20c2f285e10e46) (w 0x135428f85571006 0xc4c53380108a17 0x178631589f68627 0x2a944b185751381)) (q (w 0xcd458745758872 0x29842d38a3a866b 0x193625d870912c6 0x7fa3abcc2711c9) (w 0x53c59f833302de 0x285c2f184550b6a 0x46424e4333984e 0x1d4c32d82a50362))) (q (q (w 0x304422828314ca 0x139c19986ef1a26 0xa6409984db101a 0x18a44718635116e) (w 0x309c0c987570bca 0x139e0368c5888ab 0x309c22a8b431181 0x1d5e08981c488ab)) (q (w 0x38c0a4876b89ce 0x7461c84e7038a 0x11560c98c2708aa 0x1cc40e282950fe5) (w 0x11540c98d11184e 0x226222ac4550236 0x723c0c8ab00e6 0x16e45c9478b9552)))) (q (q (q (w 0x32242f188450f43 0x30ac3a988a70cb6 0x1f1c068817f14ca 0x179431488e511c6) (w 0x11543d18cc3116e 0x300a3d5cc270f16 0x92c0f847b184ea 0x1fe433b88008497)) (q (w 0x125463f47d39006 0x31042d38a4a8fe7 0x2e6c5e447f7892a 0x205e66f81c4902b) (w 0x20660368119126d 0x71240ec47d1331 0x207e61c8d890242 0xe3a410c1271241))) (q (q (w 0x26dc3ab482386fa 0x209615681bf1c0e 0x3a12413cc390ed5 0x10c4596482b8106) (w 0x1cc40e2829519ee 0x20b609181211a26 0x712418c02d0731 0x712427c1310252)) (q (w 0x1eac470486d824a 0x244e1bf852c91c7 0x2596209863704fd 0x25ce027804d05a5) (w 0x4a45a9834b071d 0xd241c749818262 0x17b62f689b09333 0x111c5ff85dd0699))))) (q (q (q (q (w 0xb41d445dd8bb6 0x26de06c888e9353 0x1e322b7c6330add 0x1cd419549c1952e) (w 0x274e3b987948e6b 0x1f324f1c91d1ac1 0x189c37949f7988e 0x1afc2d48a1c9407)) (q (w 0x16a42ff4a0994f2 0x28c621d88ba943b 0x17fa533c08b1139 0x3a9428b4a7b941e) (w 0x178c2da8de912d2 0x30040b9496983c6 0x27d41bf851c950b 0x1d1c48e8d611076))) (q (q (w 0x20f463085551762 0x18d42da85b71096 0x26ec2f285e31092 0x25a44228b43107e) (w 0x2ab64a2835b1557 0x1d3432d897705e9 0x17fc057841f0ea6 0x35541bf85e91076)) (q (w 0x20e459f884b003a 0x178c50b85b50b9e 0x20fc29988430266 0x2ab42f388491686) (w 0x3ea17ac969108a 0x161c3b6861b0302 0xe6412b83ef082a 0xdc01c87b31a9a)))) (q (q (q (w 0x3f44ae86ef08ba 0x23f43978bbb032a 0x2ec420f87470e9e 0x212c1b7837f1076) (w 0x20c2da8839167e 0xbd43c685e3142e 0x20fc2f388490a66 0x2aac41988451686)) (q (w 0x358207dcaad12d2 0x3ec3fc42f59346 0x169c53d82a088bb 0x287415049698b5e) (w 0x278432d8751143b 0x7a44004aab8dea 0x2aa400e8a170f5e 0x10ea557c0fb155b))) (q (q (w 0x2abe5578ad98bce 0x16d4577c37f167d 0x2c5e50b8aff8bc6 0x3584479804704b1) (w 0x1d02023c4950eaa 0x53c62d811500e2 0xc5c71541158292 0x1d560c18bfa84b3)) (q (w 0x364375857513c5 0x17a424a841f14e2 0x2d9c5928b3e8aeb 0x178c64885b50b72) (w 0x201422e8b43142e 0x242207dc0fb155e 0x25b222ec07f0322 0x23ce0f185e30b6a))))))))) (q (q (q (q (q (q (q (q (w 0x393c0c38b3b04b9 0xa64459886f0f32 0x33ca12ec41f0bd2 0x17945e9839d0b1e) (w 0x1ddc12e8b770bbe 0x285c72e87ff1116 0x313c51881e30532 0x362c07e889d117a)) (q (w 0x3ec5a188af11e6 0x97640287e3107a 0x3ec12e8c2710a9 0x1b247398e7484bb) (w 0x20f412e801d100a 0xe7620989fe84bb 0x1ca2364c95301f5 0x1b2412e48f3824e))) (q (q (w 0x1b263a98a6484bb 0x38c2484cae90f65 0x23ca4f1c4010816 0x2d5439448f3809a) (w 0x23cc23285c10862 0x12a44f18bef1226 0x1ca607d883b06fe 0xdfc39485650bc5)) (q (w 0x242441947299076 0x12542f485730f56 0x3ec12e87291096 0x23ce531801c8e53) (w 0x3ec3948c4f1091 0x1b741b08c728e53 0x79c36a885d0b1e 0x9742e0842f18c2)))) (q (q (q (w 0x2c6407d85e50c66 0x324236ac72906fe 0x2f8436e852d0b1e 0x9741bf8b190daa) (w 0x3ec2f286330e52 0x173c54b801c8dab 0x1894431885d8bc6 0x3ec2f2863310a2)) (q (w 0x2a841c74909942e 0x29743ac836f12c6 0x15542c7841f1ac2 0x1dcc36a8c9110a6) (w 0x1ca4484878f142e 0x18cc312886304ba 0x29ca36ac0fb0bca 0x22244e984950316))) (q (q (w 0x260423549098bd2 0x1c442ef880293c7 0x1d1c48e8d610f2e 0x155465985e90c02) (w 0x31842c7878713c6 0x16dc2f2825d0b6a 0x1e0407d87290bc6 0x16dc312872913c6)) (q (w 0x16d4630858f0b9a 0x17943c3825d0bc6 0x46c3cb45df81f6 0xdbc0b78a5d05a2) (w 0x177c489852d0f02 0x16e4312872913a6 0x16d4630858f0b9a 0x179407d825d0bc6))))) (q (q (q (q (w 0x1e0454b890882df 0x244c5c189808bbf 0x5bc2ef844f08d6 0x1734630801d0b1e) (w 0x178c2da85b70b9e 0x1894394825d0daa 0x2df20b7c0fb0bca 0x2aa400e85df952e)) (q (w 0x17940b785731562 0x36f44fd46d581f6 0x164440981e31b16 0x1ca436a87a91922) (w 0x3ec2f2816f04ba 0x22c54b807281f7 0x107c55e80fa82df 0x2ac212ecaa9115a))) (q (q (w 0x7458b8573152e 0x1b562f2825d1552 0x2bfc2da83cf0535 0x178c0418ceb0ffe) (w 0x3ec15c86d50f52 0x204c12e8aa90866 0x5a212ecb7d1686 0x1d5c0a44169891e)) (q (w 0x14cc5a1879a8537 0x10dc0138046879f 0x23f448e897706d6 0x17f4013c7470e9a) (w 0x285c3ca841f0b16 0x9742f4849501f6 0x15547064047879e 0x1d1c0e7891d0a2e)))) (q (q (q (w 0xdae2f48a651442 0x3ec14185e30b6a 0x123e3c583cf84ba 0x123e2478a171645) (w 0xcca2f6ca7f0bd9 0x155464843338106 0x29943a3891d1ac2 0x26ec44c888904ba)) (q (w 0x123c4288cc31116 0x2d0c6138b168dab 0x123c42886d50e53 0x11c3d5448f942e) (w 0x10cc4dd87810f2e 0x107c0134047891e 0xcca013c4950b16 0x11c55485e51686))) (q (q (w 0xcce661889c808f 0x1cdc15284e1150d 0x18043a987470cb6 0xa0c3de84e181be) (w 0x2a542998aa9003a 0x17a407d848f083e 0x2d0c12e8cc30f56 0x123c21989bb0f02)) (q (w 0x3ea023c0470666 0x254c45343338de2 0x1d5e4a987c68dab 0x1afc3ac8bb90215) (w 0xae41a38cdb0b62 0xc142f4841f0506 0x137453d8a3c8217 0x42e2f4810b09be)))))) (q (q (q (q (q (w 0x1d5a26ec4d706d5 0x107c554801d0666 0x22ba199c6d5091e 0xa0c057810b09ba) (w 0x97407d88b30a02 0xccc44e88550f16 0x1ef2199c047091e 0x14cc554801d1d16)) (q (w 0x22ba26ec48f083e 0x227426e84df9686 0xdac12e44dd8666 0x42e08580ae86d7) (w 0x984060897b0ee9 0x974182867115a2 0x9722d8c0fb0f2e 0x18f42d887c30216))) (q (q (w 0x137424785010a66 0x7407d82830666 0x37c5a187be8217 0x2b4226ec48f003a) (w 0x97426e85b1860a 0xccc085801d01f6 0x13843da410b9552 0x215c14185e90a66)) (q (w 0x2aa45a1801d04ba 0xccc0858853083e 0x42e023848f01f6 0x42e08589451461) (w 0xa0c2da836b10a5 0x1e0407d8aa9003a 0xcce21985e30b92 0x178c2e48a510bc9)))) (q (q (q (w 0x33a21b5c10b008e 0x163c12e8a5d06de 0x17243c0833306d6 0x10cc64885e50bc6) (w 0x11e0858047091e 0xa8c070c04501c1 0x1acc32d8cef14be 0x1e2a085c283060a)) (q (w 0x1e5c20f87850de2 0x11e24780fb008e 0x3f431186ad19dd 0xc142308465091a) (w 0x42e08587608667 0x1d4c35980e119dd 0xdae1828d8d14ca 0xa0c16080e1057d))) (q (q (w 0x195c1b5825c81c3 0x742478047089e 0x12ea15fc0fb1552 0xfbc3c282870cd6) (w 0x1d8c1bf8081072e 0x123c12e83050606 0x1e6407d8aa9003a 0x11c15f87a70bce)) (q (w 0x137462787a289bb 0x82215fc2bf0f4e 0x8265928d2f0a26 0xc7c31f83cf01ed) (w 0xf3e2f285c9003a 0x31845188a2f0f79 0x178c2e485b50506 0x42c31144dd81f6))))) (q (q (q (q (w 0xd2c08b8c1b091a 0x144c0fc8dbd0362 0x13742aa85910666 0x97418283cf0c62) (w 0x17942da85b71b82 0x2aa400e82bf0bc6 0x11c227848f01f6 0x1ca43c7410b8f0e)) (q (w 0x133208bc0470216 0x45c64885e50b1e 0x82428e42bf808e 0x10cc15f8afe879f) (w 0xafe0238b43091e 0x42c3c38c0910a9 0x42e0238117057e 0x16d40858c2715dd))) (q (q (w 0x10cc02385e31686 0x299c4454047891e 0x5419488a48217 0x120423f800b0022) (w 0xafe08e8bb2822f 0x2dba013c0271761 0x312414d432996aa 0x2ab214dc19100ca)) (q (w 0x11c408448f808e 0x6144ef4047891e 0x10362068398891f 0x1eba023c945008d) (w 0x1fec4008243180a 0x245c50d44cd900a 0x27604e852c89bb 0xe52270c0d31549)))) (q (q (q (w 0x1fa2289c38316aa 0xc143fb45918016 0x29c11280908ce3 0x4446940918156) (w 0x41c0c58670844b 0x89600a82248ce3 0x214a356c55d19f1 0x1ef236ac8510116)) (q (w 0x1642378c53309c2 0x17a453545918022 0x96c2bd8cb88e53 0x12ec5238b3d04be) (w 0x62c1828b97175e 0x1c2435f82b9068e 0x11b411247578eb2 0x11ec24182248ec7))) (q (q (w 0x222c0b7889c8f87 0x22246f588508fd3 0x11c07d825d152e 0x1fde3c589450f02) (w 0x1fda452ca971111 0x1fa243ac7e910ea 0x1fde3c580470fee 0x163e28a858f182d)) (q (w 0x1464127856f0bc9 0xdb4289424f8a2a 0x163c20d4513800a 0x305c1f080810bca) (w 0x173428981eb0a2a 0x3ec15c8b430bc6 0x1fdc254846083d7 0x93c0f58c130016))))))) (q (q (q (q (q (q (w 0x145460b855507c2 0x2d0c2f185cd0b6e 0x1e2c43a804683d7 0x41c20f86188837) (w 0xa0c630889d1116 0x144e02380fb0f16 0x1f4a28ac31f0835 0x21443d585730412)) (q (w 0xa6415c86770a2a 0x2d0c1bf851306f6 0x82607d80470f16 0x7ac1bf8781114a) (w 0x11c3c585e30b9a 0xa0c53e41eb928a 0x17a402380fb0f16 0x7ae51c81ea8a27))) (q (q (w 0x240428ac30504b9 0x33040e780fd00ba 0x173420d896d08d6 0x3ec2f185b50b6e) (w 0x28c4431818b03d6 0x1e022b7c047128a 0xf3c648458f942e 0x2b9c2f183cf8b6a)) (q (w 0x28c42b787ab0ae6 0x2d0c4a2878b0532 0xf3a2b7c1eb0746 0xa643d585e30ae6) (w 0x7ac1d18b430f16 0x1ec09383a4879f 0x25b42358cc10356 0x1ffc2da85b70836)))) (q (q (q (w 0x1e2c14c85e3142e 0x6ae1e781eb1686 0xf3e2f48d5b19dd 0x972206c0810819) (w 0x106e3c580fb079e 0x106c182855515f1 0x10343bb8187197e 0xa0c3f4885506ba)) (q (w 0x41c2b781eb0f16 0x3ec02381ab113a 0x93c2e68208881b 0xe8c44e840d0bc6) (w 0x972104c1ab03d6 0x155442a85b70666 0xdfc5e8824f0bc6 0xe8c3c580fb0412))) (q (q (w 0x6ae51c81ab03d6 0x15bc0d5851304b9 0x107c32587b48357 0x1e2c141885110a6) (w 0x18c45af41eb81f6 0x3642aa8257112a 0x41c2df83cf17b6 0x251421d8305008e)) (q (w 0x23ea104c0fb0f16 0x3ec10488891736 0x6ac21d878b008e 0x3ea104c25d128a) (w 0x15dc1e7424f8a2a 0x1af4191825d0bd2 0x372435588ff120a 0x11c07d8107049e))))) (q (q (q (q (w 0x25140d5843b0f16 0x93c568825c8647 0x824191888901b2 0x11c07d878b03d6) (w 0x7ae4a281ab0876 0x17fc42b853115a5 0x24b432d8753137e 0x2c54141885f0f6a)) (q (w 0x17a4023878b01f6 0x6ac21d85cd04ba 0x24145d84209928a 0x24a435587bf049f) (w 0x1eec0608cf1103a 0xc1460f8b1515a2 0x6ac21d85cd04ba 0x3ec023878b128a))) (q (q (w 0x8241828c1f0f8e 0x7ac2e68b1504ba 0x1e2c0d5804701f6 0x27d44a9851c808f) (w 0xdfc2f185b50b6e 0x6ac66181ab008e 0x17fc5078c88808f 0xcb20d5c0d101f7)) (q (w 0x38d446341eb8052 0x154c3c1420994ca 0xe6404180810f52 0x14cc25e8c6706a2) (w 0x233c43288c70bca 0x1dea12eccc3008e 0x20c040879d0aa6 0x24bc416896a8647)))) (q (q (q (w 0xf8c21e8389083e 0xe641cb83511642 0x7444780df0646 0x285c25e84bf0b72) (w 0x21042f285e31552 0x1c5c12e8df310b2 0x1b1c32d891d12ee 0x8243a987470e9a)) (q (w 0x10ec5a184d91986 0x272104c047091a 0x4bc25081c50792 0xbf456e81250256) (w 0x211447285e311e2 0x10ec24680470412 0x82648f8bb0813b 0x1efc3e6825d9be6))) (q (q (w 0x2d0c04e87c70f82 0x27621d848d008e 0x37ca199c30511e1 0x11c1998859146e) (w 0x123421d85e91986 0x25c42a943cf813a 0x2043d48783125a 0x1284112440d8106)) (q (w 0xe5c1ae83e387c6 0x128446f441b8732 0x18f444d840d0836 0x14cc554801d0506) (w 0x226a20dccc310ca 0x2b1c13081810f6e 0x128620a88df0f06 0xe641cb835f07c5)))))) (q (q (q (q (q (w 0x74141840d0942 0x1f3420d88c71552 0x10ec66183cf10ca 0x241453243cf813a) (w 0x217c19988e487c7 0x1234661809d079e 0xd446f1409d8876 0x1c5c2a98c670f06)) (q (w 0xcce3a9874d0d8e 0x126024823703a9 0x8de1828a4519e1 0x29e204ec5e70139) (w 0x254c04e43cf8bd2 0x1b4410a8dfa813b 0x2bd46e78c810b0a 0xf4c48e87170e5e))) (q (q (w 0x24ac3a3874d0e9e 0x155c61784d51762 0x8562f4851f0a66 0x103631a819f1669) (w 0xe541f7835109d5 0x1e2a20dc08319d2 0x11c3ce84a1804a 0x37a448e8892897b)) (q (w 0x2cc44df81cf0e8e 0x178c3c685cb0f36 0x17a4023879d097a 0x106a25ec5e70876) (w 0x14cc28f8c5d06de 0x20fa20dc55709aa 0x257468944bf99ae 0x106c25f83bd032a)))) (q (q (q (w 0x10ec250843b0ae6 0x24d40ca88268943 0x136604184bf803a 0xe4420882d11ed) (w 0x361407e80f919de 0x11c3778d131b9a 0x1acc0ca82990106 0x128426c8a650ea6)) (q (w 0x285c2f3843b097a 0x293443944a18ae6 0x373407c83bd10ae 0x1d1c4f781950dde) (w 0x11c42c85730c02 0x330c2f485e70106 0xa6425785e51266 0x12843c78a170f16))) (q (q (w 0xdc28640f99986 0x11c4168121093a 0xef60418dcd0dde 0x266c3b580370939) (w 0x6543778d130236 0x128602389530106 0x3e425089530f45 0x135428f8a1281f3)) (q (w 0x136601c88f6897b 0x13ae0ca8ea31a25 0xef4275800509b1 0x254c04181950dde) (w 0x11c3c380f90f52 0xccc71a40f9813a 0x1afc2a98783082a 0x3dc47285331c6e))))) (q (q (q (q (w 0x178c4a985e7118e 0x11c46788651686 0x257a07bc0f91986 0xcce59886d3039e) (w 0x10541decca10731 0x160a191c3230ef6 0x317428f8c670fba 0x1d3438b83230aae)) (q (w 0x26fc2a989691556 0x1cb42f480d90a66 0x2041de43238d7e 0x2d2409b43bd882a) (w 0x1df40c3805f064a 0x1d4c32d868b077a 0x25a455585ff108a 0x21e42dc80d901f6))) (q (q (w 0x2d1453443bd91a2 0x16e419282fd060a 0x5f43e344d98b96 0x3645dc83bd09b2) (w 0x1afc3ac866f0bd2 0x276a191c0470646 0xa9c15085ff09d2 0xc8c4e78963120a)) (q (w 0x1efa191c5e901b2 0xf0c1d543bd8dfe 0xe5c264812f0712 0x6641678e7b0732) (w 0x1de417e84150102 0x1afc3ac85530c3e 0x942ab883f077a 0x254c19188bf1182)))) (q (q (q (w 0x17a402385b90b96 0x49c23143238876 0xc8c2f143ab8862 0x179c07c80f7013a) (w 0xdbc61789388647 0x147c05788530aca 0x155c2f185cb10ae 0x11c42c885b10be)) (q (w 0x254c66185e70876 0x1e2c07b809d0646 0xa7c0d88332813b 0x2232191c5e70876) (w 0xc8c44643339686 0x179431888951686 0x2744478aa9003a 0x27650b80f7008e))) (q (q (w 0x3de42285530ed9 0xc8e141830514dd 0xdda1dec3730b45 0x2fda1bbc8fd123a) (w 0x17a41bb87470dd6 0x214c24a80af083e 0xdde42d804710b2 0x292a1e1ca9710a1)) (q (w 0xb3c68982fd02f2 0x108466d44d98246 0x14fc38483091362 0x292c48685610ac6) (w 0x135469d890b096a 0xdc36e44e98bd2 0x5e409086ef1b9a 0x136441981ef09d2)))))))) (q (q (q (q (q (q (w 0x16e41e1878f0106 0x213442d85e30b6e 0x742f4804710b2 0x215442883771552) (w 0x2744318b4310ae 0x1d1c1fa8c9a8243 0x14cc28f89bf1256 0xf0e2f484d50aae)) (q (w 0x1e3c23181ab17f9 0x353420e842302a6 0xa1472f873705be 0x2bd430d8b2705ae) (w 0x300c1d086cd0cf6 0x13b41a981b10366 0x1d344f78717178e 0x1f5c2fe87530e8e))) (q (q (w 0x2aa400e85e909aa 0xf0c42f8491091a 0x21341bb844f092e 0x2154023885910b6) (w 0x60c0a944d9813a 0x1cdc51d876f0846 0x1d1c1f7841705be 0x397c300859f0ea6)) (q (w 0x186c59382d7050a 0x19ec2f487d70aaa 0x125c42684910742 0x2ff468c415390b6) (w 0xb5e17e8d351066 0x2bd4391875d0c3e 0x14f460186cd02a6 0x135426c85310a7e)))) (q (q (q (w 0x1244554801d0bd2 0x113c24b83c310be 0x216442d884d06ee 0xb7e04e8855008e) (w 0xb5e426885b05ad 0x196c4b189dd0f69 0xb5c30f87610eb2 0x14f427184e502a6)) (q (w 0x216426a85310a7e 0x2aa400e85e9008e 0x54e248849706ee 0x118c07e82c717f9) (w 0x1f12163c6d7083a 0x20cc5fe86970426 0x14141638283050a 0x216c3eb861f0ac6))) (q (q (w 0x1b5a163c04710b2 0x13c45478283086a 0x81410181b3061a 0xe8435c82c705ae) (w 0x1354426885b1802 0x2aa400e804710b2 0x124424b848d06ee 0x1d1c48e87530d66)) (q (w 0x17a42fe874d0e2e 0x118c08e878e8407 0x10dc21f841d01b2 0x1d344bb820306a6) (w 0x217c16f81530bfa 0x48424684970786 0x213442d804710b2 0x113c554801d0bd2))))) (q (q (q (q (w 0x2d0c42b886306ee 0x48604e885510a2 0x1c9a0a9c9ef1751 0x80e06c82831aca) (w 0x712090c9450241 0x89409389cb00f6 0x30444ea84650952 0x1e042f185b70aca)) (q (w 0x2a5c2f28629184e 0x4843d58ba906de 0x159c3bd42038406 0x25bc15186830362) (w 0x26fc3a987510cb6 0x80c45888cd0bd2 0x1eac04e80470506 0x36409085e50c52))) (q (q (w 0x178c3d088a08407 0xf0a151c0471082 0x247415182c79ba6 0x2a945538521068a) (w 0x1eac2f485330aea 0x2b043c042a381b2 0xa8e31482a31092 0x16e40578b931139)) (q (w 0x22c445985e30a3e 0x11c10182a3107a 0x4842f287ab013a 0x17a416342038f16) (w 0x386411d85ec8547 0x303c5d486c10b0a 0x1d7448287210e5e 0x219c15187590eb6)))) (q (q (q (w 0x147c04e888b1122 0x14cc2f48047111e 0x320460781ea8477 0xfc438a890518ce) (w 0x358417a875907ea 0x226428f85330476 0x223c4488b511116 0x274023820310ce)) (q (w 0x17943148c270f56 0x4d42c541eb8242 0x1efa09ac5e9083e 0x2aa400e85e91422) (w 0x16bc2f28629118a 0x2aa472b8b010872 0x4cc0f5888d118a 0x4842f286291686))) (q (q (w 0x80e0418ca283d7 0x12542c580c10259 0x20c101889f083e 0x1e6c2f28629118a) (w 0x1e743cf82a2825b 0xa8c45042c78592 0x11c16382031146 0x17f43a3891d0592)) (q (w 0xb1e2f487ab0a66 0x30c45e68579015d 0x25bc16384951ac2 0x17f43a38751123a) (w 0x2be3d585e90a66 0x2bc3c082030f4d 0x18a43d58b43025a 0x2be0f581210bca)))))) (q (q (q (q (q (w 0x1c541cc835118cd 0x37cc63a875907de 0x4b629985e90a3e 0x24cc457841b0f31) (w 0x4b2163c0471162 0x1e54041823b092a 0x223c5a8888d1132 0x18a40f582c7015e)) (q (w 0x4843d58c270bca 0x2be04e80471686 0x97c29b81b311ad 0x4b62d4897e8243) (w 0x2cf40f5c6c10d9d 0x8ee4f7891d0e5e 0x13542ab869d0d46 0x251431f42c78a3e))) (q (q (w 0x15cc04e82d78bca 0x10da16fc0af063e 0x252422342f5883e 0xd162f9847b0ba6) (w 0x19cc35e80c30f5d 0x144435888ff03a6 0x38342d485a50582 0x90c48a8da90ec2)) (q (w 0x1ff40c5812f0ff2 0x1fec07e836f1016 0x155c31388050c52 0x11c4048625101a) (w 0x1e22061c8111026 0x56a061c0c3023a 0x28420adc42f0952 0x36da1bbc01d0506)))) (q (q (q (w 0x1bda20dc41f01a6 0x293c6f9442f874e 0x330c3878804886b 0x31240718740886f) (w 0x60c3b4829b00ca 0x2014613880d0f5e 0x1e2444081791986 0x2d0c403429b886e)) (q (w 0x202440587fd0786 0x252c24a8497008e 0x202440985570bd2 0x2014613880d008e) (w 0x315a14dc29b1986 0x1e243b48065106e 0x20143d7817f0306 0x5e414d88011986))) (q (q (w 0x1d0460583768787 0x47409387f90f12 0x19742148cc7025e 0x1ebc4a5848d15c2) (w 0x11c4048557100a 0x330c1e188130bd2 0xa6c4008c27101a 0x82610482a28537)) (q (w 0x19d44f7871307b5 0x10ba151c5570cda 0x169c4a5437788f6 0x41c0bf8c328787) (w 0x26ec408442f892a 0xe04653429b8536 0x2f642218837077e 0x203a21bc35d0852))))) (q (q (q (q (w 0x2ad400e44d98536 0xafe1bc82be89c7 0x13b2093c12708cd 0x203a272c537187e) (w 0x1fea274c809008e 0x103c2f044eb95b6 0x359c2978d76881f 0xa0416a81ed041e)) (q (w 0x196c15382a10362 0x12340ba82fd0d92 0xc8c3fc812f0cba 0x204440983a7008e) (w 0x32f4060829b0ff6 0x1fec48385cd0852 0x241c3fd41ed8536 0x2ccc121420f8536))) (q (q (w 0x1e241078a2705fa 0x1fec0f68801152e 0x1e2c40888130536 0x18fc531888083db) (w 0xb5640884af0536 0x377c233805908bd 0x200222fc1231886 0x10da16ac1ed05aa)) (q (w 0xb542e683a7095e 0x284448e89a0874f 0x181435b85eb0e8e 0x15fc2bd82071362) (w 0x198419582d904b6 0x12dc1f8818b144a 0x23400c8cc9091a 0xb6412d86950cca)))) (q (w 0x1afc33085530656 0x25bc0b1815f0caa 0x2b8c51287af0cfe 0xec43e7880b0ffa) (w 0x17342148cbd0182 0x81e14d87fb0316 0xc9417e8b790485 0x21bc29b0ff6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(3,127008694263955),(5,119860593524869),(6,98966248267911),(8,119860593524871),(10,119860593524883),(11,80273342496796),(14,1474612),(18,38388006967746290789048373),(19,314474553079768624538963320887),(21,7674638256168252850309),(23,69218862436280206116585609),(24,108312164221061),(25,66800826099900788803485832),(32,136905372770529),(33,108202698242201282962071559),(35,2040039),(36,32039153918684608376176679),(42,122060220457095),(49,262460819450183652363227676676),(50,10268844167),(51,6235747176925075923015),(57,138546787311701),(60,950348592085876873),(69,16979255381),(72,62871669612198455084646532),(74,6235476935654773530676),(78,16711950505),(84,7121294493398921978018),(87,1121512866790236224),(92,127008962437301),(94,594280438199043157025853948038),(95,959366236768223379),(97,77682671357171964398723196),(98,15089733919008555704326),(99,14942245541958624911366),(101,1153060607929049248),(102,14647097636781151133702),(103,9335137994714264338594),(107,729663413110751364),(110,124807321936022),(112,767548819398283230912360677397),(122,116560313385109),(123,96722920826060015942418457),(124,136904298536984),(125,4612235516959246426132),(132,9335092931777203462169),(133,1139533865390080096),(134,3837386685925652897799),(135,51509329287318229683920247373133037572),(136,25994340335139282386731012),(138,6752228991040647995505),(139,76472860120873842840051777),(144,34156213151735781605679149),(147,122060220711059),(150,194072057126932),(154,314474553079777631738218061849),(158,8707894651365021622478),(159,26296165957176866208161800),(163,73752592523240603670225044),(168,10330469431197724491796),(169,15237582624166085697606),(171,9298023808193461969043),(172,623995532539928878130448728211),(173,1126020867820282043),(180,1540284404982276118),(183,47834460495897),(185,122113314269304002955452448),(186,38386863053418397889200148),(196,16912449588),(199,4686035998007800373303),(209,26297272815874931079487513),(210,117108257243269),(211,208923316428912),(213,37783433354930146722947097),(215,1966243),(219,1315106069726666756),(226,131951194325124),(228,810742502202318980),(229,9335083943273740705945),(230,1026919682631049348),(234,32038674285319895036256262),(235,3689691126247949647876),(236,136354543165644),(243,1040455773166428295),(244,68725181423645),(245,2341928589438092901400758895743217881400723334151568736322),(246,76171514199756066818162785),(247,69521167673648861301473416),(248,1035927981531652230),(253,136343804190745),(257,118210453381273),(259,41376582614294712035768411111230447641),(260,2576175538829649066693219771400258),(261,1153045214363558048),(263,136900472741921),(264,102266259734690),(266,314474553079791145836574588993),(268,114859759342613973703311405),(270,136349642924065),(271,8523422699328428482695),(273,105016045478050),(274,131956026753228),(276,76171329511625752231428244),(279,112162870763652),(280,391859900382593053),(281,15905955972),(283,2576145825245948874594892160344089),(285,318060482710469224948275920870053297158474257626841150),(287,14905469169393964777511),(288,886461786031288140784654999584),(289,100066832949311),(290,1035927981732978822),(291,57733181517058012800630920),(292,1040457420286337199),(293,1035932929870848134),(295,1878070871991394405),(296,139104865665236),(297,1153054010859307228),(298,1153027619626958993),(300,106115154362503),(302,4686036006804967432286),(307,14093884491596093177907),(309,7121298999747663904913),(310,8892344059559182352544),(312,8302016736099391078512),(314,14647012062339038109700),(315,139099160182836),(319,1153045214095081665),(323,83569393803297),(333,16711688360),(334,16020111946448388237721612),(335,4612194981816908029988),(337,382498484205742678409154445880345707954208),(342,103366241058964),(346,73752555629771149290963079),(347,104465887043734),(350,1022571721747150195295640870967),(351,14430101657),(353,1441214007527841809),(355,51344007483018528566253314883191324734),(356,548888),(362,76171514082660827239088225),(363,136905305620672),(365,7748667836847487804650263450927150),(366,155039394127890),(367,1121512866790236273),(369,92369177976853),(370,860288146155643045),(371,132505447014536),(372,9445872497405590012092),(374,1139516821147631763),(377,139101174472756),(378,186922815889476),(380,1445730799080120340),(381,6896712543703238274698767224741908),(385,508960088569397265),(391,38085074311363111413989420),(392,123709958094993),(393,1013428127752880263),(394,869299743725289634),(396,106115691282594),(400,1724912745834659862),(401,4685765758938131988500),(404,127008761315463),(406,262470492258846274375257702404),(409,136903425556564),(410,945894393560867997995703713862),(412,12953395363),(414,1080990919329956006),(415,1040449725516931225),(417,124830114095222515898785879),(418,626464763342024317485643481222),(419,1491011),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(426,9482639878712101863560),(428,15237402456538739040278),(429,1135044011402985664),(436,1031448024021835924),(437,2576175530668624849881299480150037),(438,1026937276964839556),(442,1139543212245663908),(443,77380587606847829990662357),(451,10330415388002196004872),(452,1035945575865442438),(453,1031424932129833108),(461,1139547060267884750),(462,9445818456957900816520),(464,15053020595190753755202),(466,923326993851793540),(467,76171514082656976465240161),(468,932334193106534532),(469,14899929235),(470,986377388634980484),(471,8892366584155462828206),(475,484580867950477526198262923972349360717860),(478,172882219891467661308025227170367893020711),(481,4685968444013859725344),(484,1035950524204638342),(487,4686036004053637791776),(489,13208337187768711651407),(490,1121528263644545149),(491,1139537711398584407),(492,9334867748498441519252),(493,32705024239316114157085090920425913444605788438560),(497,27985436797),(501,77380587593326032837787810),(510,124809201172684),(513,932341890627543176),(515,1117016417277452433),(518,5050877122663260428804862715420773),(519,1139543211977195725),(525,3210116290738384977937),(531,1540282755445891091),(535,38387453493357688700248089),(538,38388006967746292936851536),(539,11807037702998405996576),(541,138555177050236),(546,120960574849172),(549,5192923325414011220622115417260184),(550,186922815889428),(553,9224412494277075681458),(554,136902150922352),(555,1099004218327728261),(556,11437661439067005837365),(557,12618036868861837647879),(558,12282175633),(559,8486502191233452277913),(565,127008023134358),(569,125909249728676),(578,138553499295956),(580,1153045214564819104),(581,37783433354953239218593817),(583,29319587432472646057697300),(585,34155954870289456265691158),(590,8486322021958314688646),(592,136904298537113),(598,12545173125540526399508),(600,563017030140936272),(604,132506252443841),(606,563012082741321796),(607,1080987615895814196),(610,76171329727819428086390980),(614,554661217752659410305216659481),(617,1139536611954204808),(620,1581224),(622,21103786620222760761853058180589027350),(623,136904230862944),(624,37783433354946641343520793),(625,1098981675117879348),(626,911231467481445198121057140781),(627,10738671751),(628,1376358),(629,7084306398869243486240),(631,127008694296791),(633,684616420982169653),(636,129757741613220),(639,1823994134176776196),(641,1139543211977121997),(644,108207052178212438181470291),(645,41376562183308727587128935009516789815),(647,141304224686144),(656,7181353014),(657,1085494519159070935),(658,140752589545625),(659,122060220711095),(660,9298240007366002417800),(661,1139542110049312935),(662,13960265861),(669,208915598811181),(673,1099010815733571789),(674,1085493417432424612),(675,869298643609600052),(678,9445872508951536099516),(680,626470203840308021488094978217),(681,1441214007527809041),(684,279808000370424893023302664236),(685,108203030288100962167349295),(687,756683909819277361),(690,134705074331846),(692,9445818463005819134127),(694,1080995317578129614),(696,131407076245678),(704,2576145827361974932342054689685536),(708,111225344864159682556985361),(709,38388006967742993730805780),(710,1117016417478811854),(711,138555176960124),(712,981900731069595794),(713,633898146381262183639578845353),(718,19647332212729983858376724),(726,8702163913194689032935436039241760),(728,38388006967725399397015572),(733,1153060607929000143),(734,810731505945059460),(737,169328750534676),(739,16980549846),(746,1720444884026351671),(750,66498779207022258014027910),(751,1121465584836845593),(755,16980582625),(764,131407076188334),(769,187475122143340),(771,1031448574247477381),(775,123708212650120),(776,139103590695117),(777,124825649627337670323806215),(778,633901772974222057192153088024),(784,63473212966837899587181743815665393708),(801,1751936540138848260),(802,136345951674393),(803,1769950938648330244),(804,1787965337157812228),(806,37782510914157413711216669),(807,14499618272979467206722),(808,6896712543703828602035422833614868),(809,1098978926540275860),(810,229256563433492),(811,68725181423636),(812,22885146732),(813,3547445),(814,122060220833942),(815,2435051291319650533380),(819,15089778950056423038980),(820,2629943),(821,194069506990109),(824,4685909891719199383577),(825,3514649),(826,3547417),(831,3514653),(832,3547421),(833,1585329197751148561),(834,16711139428),(835,1139543211977121945),(836,3252517),(837,762603104460553606615871422470),(838,3252519),(839,172881056715544448323342376535520027246598),(840,1783483730447679532),(841,14794766178158820032578),(842,1819512527466643500),(844,14942340130748496445506),(847,194072191344660),(848,1711504756055187569),(851,6247244621162274576897000062631940),(852,999887088206897294),(854,314470925711982435748956061728),(857,3547447),(858,1878068121400131634),(861,1139534415615606868),(864,111225344864159682825822285),(867,3547457),(869,563009333559427104),(870,3252551),(873,4686036006804967432240),(874,1139528367697559616),(875,1896082519909613618),(876,954843394345042004),(877,14610298737421724516418),(879,1134987379439861884),(880,487302628465918862921509093492559708536876),(881,963853888912793621),(883,14610325754071686414352),(884,1022593785491953435013056020567),(886,2793793),(887,92919471218836),(888,4543569273104202437356101883805721),(889,1153060607929049303),(893,3449175),(894,103670075013913113367658534),(896,1139547059461554240),(897,7859209291242790887558),(898,117110606307475),(901,154487894032416),(904,963850593599782998),(906,3416421),(907,3449189),(908,1121514519011033236),(909,7933032305682778603656),(910,37783433377478384785596454),(912,3449191),(916,4686035998006323953693),(919,3481969),(920,87971199107205),(921,202866405654608),(922,34156213174242234870399008),(923,1860053722890649650),(924,1035908187637710950),(925,684627416702812184),(926,1008886589873487968),(927,8892344070555909496992),(928,80273342496881),(929,1121499673590669445),(930,1153060604975915181),(932,29318849481636657039179805),(933,9335065928322052685958),(938,4686035998008269840401),(939,1030004500249650748741904687129),(945,1080986520948162764),(947,125908377272456),(952,1085493419378909320),(953,1121512867729973332),(960,138552828133500),(963,1335320),(965,2039860),(968,138554573168781),(969,73752887527039390570430612),(981,16711688304),(982,136354073264332),(984,21103644608692608973194863281422131204),(993,1139542661952872654),(994,824253301151514774),(1000,1139543212379906212),(1002,38388006882169101775986713),(1004,869294245496037529),(1005,4685896368825018138656),(1007,614073270296196918405652258838),(1010,1013431426489106595),(1011,123709823836305),(1013,123709488275639),(1014,1139543212245557396),(1016,139102919499972),(1017,4685909891720541372436),(1034,4686035973815121715225),(1035,1080987620056645764),(1036,12953264263),(1037,896314743211597958),(1038,123709353992340),(1039,1080982120216920217),(1040,123709488226451),(1041,114363102429319),(1042,72542670466866449459912852),(1044,2398355982999265509408),(1045,8449478080004202184857),(1046,1080982120351137945),(1047,9297969744653746610197),(1048,114362363846789),(1050,1085493418707820751),(1063,1080982120351064196),(1070,136897586962457),(1076,959367338091946117),(1078,1080964526017396868),(1080,9445818456959444811983),(1081,1026937276561793160),(1083,96725429056282854917668884),(1085,1139548711078764750),(1087,136349240836228),(1089,9003074083390563582116),(1091,1315106069726666765),(1106,7896161295393939169305),(1114,990909030104334517),(1131,34156213174254881670037540),(1133,4686036006804967432254),(1137,16107708528),(1142,12618036870511105556559),(1143,619044981234851520566003335322),(1144,69827377741886),(1145,17181909044),(1146,1085473624411127961),(1147,1035945575193837702),(1148,1139547059999383758),(1149,1387155418165714969),(1150,3383639),(1151,3383607),(1153,18740379584583234373206036),(1154,3416445),(1155,92365486825505),(1159,215427259534881771005071794196),(1160,14093884496544566927422),(1163,13023973324872827199510),(1164,136905372737717),(1165,28412966733120985182158868),(1166,3383679),(1168,123709488226454),(1169,1098995421160833157),(1170,117112082702469),(1171,138003004956805),(1173,37783433377478385121165392),(1174,1387137825643929625),(1176,16443154556),(1179,106113140965512),(1180,13208364209916567396422),(1181,1585403414786531360),(1182,136350247157824),(1183,2531613),(1184,1391629878989848588),(1185,25503400061),(1186,2072825),(1187,1157562001888608320),(1189,4686022494356415168544),(1190,314473646385412920766806753312),(1191,17181909205),(1192,3449141),(1193,16712081633),(1194,3578907068569640706070),(1195,3579060193707361017881),(1196,28412966733120985450618902),(1197,14093884491596093415511),(1200,17181360182),(1201,3416405),(1202,132506252402881),(1203,29319661241973535297241117),(1207,3514721),(1209,104465886683271),(1210,1720444885033402462),(1211,3449173),(1212,25692699239101327122530316),(1214,115465033918161135642271766),(1217,125909249466501),(1218,1720444885033402430),(1219,14899929223),(1220,53171412006152339592386521244270780448),(1221,6235688629024300695568),(1222,3137857),(1223,38386973832963681350451225),(1224,38387453479834795660148768),(1225,38387896273750158727315488),(1226,14698602649),(1227,15369674915),(1228,7674737336459633672324),(1230,1153054010859290784),(1231,11363577185613537116185),(1233,14130714927699797540944),(1234,96718751551107551914565649),(1235,6715303975492518330420),(1236,7637681711578803675270),(1237,1153060608666992819),(1238,38385793097219529056239648),(1239,16980549716),(1240,262470492037476332793191841836),(1241,16980549684),(1242,13960249479),(1243,8486457093106046279701),(1244,968383332164452484),(1245,16980582593),(1246,9445872513898734166197),(1247,1711436586065731685),(1248,6715299458698818535477),(1249,104465886789779),(1250,1103482525362364551),(1251,14093884491596093440062),(1252,1098981675453816980),(1253,13758939272),(1254,1121522215592165524),(1255,3416373),(1256,479170744036687511012086748975743252226080),(1257,1121512867729408024),(1258,14430126215),(1259,84628017354219986402648089),(1260,4686036006804967432272),(1264,3514709),(1266,1085473624411111560),(1267,7261635009754919340917610303512674),(1268,1026937272400904263),(1269,1031448024155627655),(1270,123709488152729),(1271,3383655),(1272,1720444883154198590),(1273,116010759012502),(1275,38085775440780092997279776),(1276,38388006967746293205024816),(1278,1121499673590669476),(1280,108202919607636519708975187),(1281,1139547610023682263),(1282,132505782591621),(1283,3579091735399373209620),(1284,794795288137866576684269174804),(1285,1085473624411127944),(1286,4685765758937930711072),(1287,3121461),(1288,4612235486722340921369),(1290,20737663098),(1291,2040021),(1292,84122707067025),(1294,14020912673431214268436),(1295,12987016787982039621649),(1296,4686035980413466722342),(1297,122060220833990),(1299,572025876515373088),(1300,1955580069388444942356),(1301,1724930340168548422),(1302,77378373736312819101745312),(1304,138555176222816),(1305,123709488251087),(1306,1139514621721690274),(1307,25703719034),(1309,563017030140821536),(1311,1121496924677243028),(1312,115460348697398782632910958),(1313,118210252169394),(1315,11806488200064608370720),(1316,118209782366271),(1321,3514711),(1322,1026942225304125638),(1323,124826092322162295106363431),(1324,125908377288852),(1325,4612235509264812777494),(1326,4686035998007800537158),(1328,1531270608053510173),(1330,25502408829),(1333,4612235510912603635741),(1334,79171347292193),(1335,2398355981899552522260),(1336,1531271707766464537),(1338,1085493967792218277),(1339,4612235516959917588512),(1344,11806425149670294814737),(1345,76472860093849494552248466),(1346,53171695977222787670108087562583679008),(1348,604183958513105492054295355412),(1349,186925231808532),(1350,1711554783766814740),(1351,562996686222557204),(1352,1531393203801333780),(1353,75264081897717705106325636),(1355,68725181423641),(1356,1085498366040080493),(1357,1098981675453816996),(1358,1387155418165714973),(1359,123314603042287727034376258),(1361,572025877857714196),(1368,1157562001888608368),(1369,8449568151446926557316),(1371,1098977826827509908),(1372,117111143178387),(1373,1098995421160874117),(1375,105559626096665),(1377,16710983764),(1378,2398292919958219440136),(1379,125909182669013),(1380,26297162157928485549711380),(1381,959382182505652377),(1382,1585320401456832537),(1383,10330559516384881221654),(1384,314474553079606475708776751124),(1386,1080987620258488526),(1387,2398292919958219440148),(1388,16711950460),(1389,572025876515315744),(1390,134702926586006),(1391,136902083248192),(1393,235303877386260),(1394,4685765758938132119572),(1396,4612235510914549817373),(1397,84122707042440),(1398,136903559659604),(1400,15905980557),(1401,1013430876867526816),(1402,886463599641382996314285588558),(1403,69274937237525),(1405,572025877857714244),(1406,1441187618107924505),(1409,563017029469773844),(1410,100617462005910),(1411,981902929958592674),(1412,1531271707766267929),(1413,32039670540121858879045636),(1414,9445872482559229968537),(1415,14093884496544566927454),(1416,1031424932129742981),(1417,9335137994716412084388),(1418,136905574195425),(1421,1117010917370028164),(1422,423386199433068564),(1423,4686035992510107721753),(1428,1153045214095073440),(1429,25502392411),(1431,936857587298787463),(1432,4686036006804967432230),(1434,633883636688441236072824627301),(1435,1153045213960839328),(1436,1139534415212847257),(1438,14093884491595690663998),(1440,1720497666020860029),(1441,2040037),(1445,127008962699430),(1446,114358336675909),(1447,1589817399853654021),(1448,8855473099851636269140),(1451,1445725307562344510),(1452,9003042556540749947013),(1453,124807187701924),(1454,124806717800596),(1455,1153054011731746992),(1457,1026937277165666436),(1458,1013431976714248337),(1460,100617462079638),(1461,76473819180408546650243222),(1462,13208364209916567396390),(1464,7748766888976957276835357435682910),(1465,100617260679231),(1466,132506252263560),(1468,104465887043719),(1469,38387564200851427920691238),(1470,16711139412),(1471,1099010815599329485),(1472,1139516821281816738),(1473,15503482966),(1474,1032276),(1475,1139543212245655728),(1476,186922681139219),(1477,4686035998008270110752),(1478,572010485097414688),(1479,1396163717401862163),(1480,569521334739154296395780898948),(1481,118210453495986),(1482,1117010918041362486),(1484,38386973864499874327953428),(1485,20737679485),(1486,38387896273750158257397785),(1487,936862535100989575),(1488,139102516822221),(1489,136354408882380),(1490,1117010919182401686),(1491,1139547059596730551),(1492,13208440776058035019846),(1493,118207567093831),(1494,1004420928095387712),(1495,1585329197751574560),(1496,1711437685778686053),(1497,118211393142934),(1498,25502392379),(1499,136353871487108),(1502,1720444882952527919),(1503,277330608654923736974124138512),(1505,13208337187768711176199),(1506,841831266974903526344485814276),(1508,1387137824704405529),(1509,1139531666433941652),(1511,134702322122836),(1513,108312969494662),(1514,968378385771675814),(1515,1720444884026376251),(1518,66498779337645340180627590),(1519,9150584977888808198276),(1521,2398355970353002627092),(1522,1117010918779699332),(1524,123709756727446),(1525,37783433336941040001228877),(1526,886432171444096440866301599782),(1527,127008023117960),(1528,136355616866513),(1529,138553499295951),(1530,76170739170736511063212086),(1533,572025878663118880),(1534,968379483134885942),(1535,120960574726291),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,38386973864499874327928857),(1539,11400231966485950660616),(1541,118211795656837),(1542,114362967720069),(1544,14430126287),(1545,1026937276561686660),(1546,237501021814816),(1550,139104932602037),(1552,2576128492272046993798201285656620),(1553,886458763716739102561779728391),(1554,1531279404347629573),(1556,1585320401457127453),(1557,572025878663061536),(1558,9445872500154704396441),(1559,1616862093603905637),(1562,92369715404852),(1563,127008022913171),(1564,99516540985477),(1565,8855446084306689687696),(1566,1139534415078654100),(1569,999917328870596761),(1570,25703735421),(1571,37782510954692559136620573),(1572,815239503753126021),(1573,314470925933374897526504087590),(1574,37782916652445147303510038),(1575,16980582641),(1576,81304430810679363213336642),(1577,959381083127873669),(1578,279807395833728110513388732462),(1582,4686036006804967432262),(1585,100617260753049),(1586,633893309312483261971052683365),(1588,118211795796118),(1589,959366237707739270),(1590,3579078225700204052500),(1591,1531270608053510169),(1592,136905372270688),(1595,125908847091925),(1596,72543814259588357871050887),(1597,125908847075538),(1598,13134644792563942072388),(1600,13134590746619634556964),(1601,572025877991956500),(1604,169328482099220),(1605,1098999269653364869),(1606,1121517267790217349),(1609,1531270607113789465),(1614,124826276857169123924820030),(1615,1013431976714698897),(1618,1387155418031472669),(1620,32039153918684608174850087),(1621,1787984030600568836),(1622,127008962683044),(1623,129757741752484),(1626,118211594543254),(1627,1400686560898859058),(1629,1445702214193750041),(1630,1098995421161300116),(1631,2398355982999064150038),(1633,16711950529),(1634,118209782268051),(1636,8191322759755786788996),(1638,9039904516195934159002),(1639,9187478468785342161058),(1640,1116940542048395317),(1641,139102651064525),(1642,7121289985950399873177),(1644,14430101639),(1646,1441187619047448601),(1647,15101255815),(1649,1121517267924459668),(1650,125908376780947),(1654,11437553318590417354774),(1656,93696436884977388666396697),(1659,127008022667411),(1661,1441205211435089949),(1663,1008859097451470873),(1664,14698602646),(1666,122060489285782),(1669,132506252247176),(1670,125908376821907),(1672,100616052613255),(1674,1139534415078768836),(1678,98967322140813),(1681,123707340300436),(1682,1031424932129874068),(1687,131957436039345),(1691,4686036004055785652256),(1693,4686036005155297280032),(1694,123709488251063),(1695,123709689569415),(1697,671106171855872082),(1700,968374537145360519),(1705,72846082459332233862955144),(1707,125908511531156),(1708,130857387729111),(1710,14094316844858177626215),(1711,115457101809203891151839319),(1715,132506520756388),(1719,13245334269153927553118),(1720,16644120592),(1721,136349240860804),(1723,9224471041622993944754),(1725,131957436063921),(1726,9445872508950931742893),(1727,1324087980348203017),(1732,968373436425642131),(1735,13577312602188096593959),(1736,122060220211335),(1737,1720444884026613847),(1740,2576128491667288936085707345477676),(1742,1387155418434150425),(1743,1022438075987951764),(1745,9482747966750479745108),(1746,25692072022792769515028505),(1750,1085498366040055973),(1756,122060220588179),(1761,119687567288493311217205314),(1763,120960574496901),(1765,968374537145335961),(1766,87971199082632),(1767,14093884498193834369086),(1768,959354691828908165),(1770,118211795673183),(1772,968374535937269896),(1776,123707340300424),(1781,38387453493357689371549721),(1783,1720444884026400827),(1784,15089828501747556081668),(1785,14093884498193834369118),(1786,1441214007528112173),(1787,13577312605488242360365),(1789,14905541226988472623148),(1791,13208422760010325221414),(1796,1531279404348096589),(1798,14093884496544365289527),(1806,1139543212245418148),(1810,106113677393944),(1811,869283249036984348),(1814,465527215438950561632823577518010874216470),(1818,208915598811237),(1819,229256563925093),(1820,1116961432769544212),(1825,119860593524904),(1833,136347831148597),(1834,8855247886883912065045),(1840,1031427681043259561),(1841,105015642783906),(1844,1932095923027591238),(1846,1441214007528112175),(1849,1008906931979452512),(1852,869294794445946934),(1853,104465886945415),(1854,136349710737540),(1858,8449478080004202184840),(1863,76171329727819427079618756),(1866,9335137974922853712048),(1869,136351724003460),(1872,136349643087893),(1876,136345952182359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710773 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af448e8df31025 0x31ac664848d086e 0x62c103801d01de 0x10a465e83a70f12) (w 0x7b440682d50b9a 0x11c40488110f9e 0x19220f6c29b0ff6 0x4140808dc30036)) (q (w 0x4ec0a08acd02c6 0x2b8c33787090cfe 0x204a103c0d10caa 0x241c16ac8031856) (w 0x7b414d87fb1022 0x265415f8e4283db 0xade15b801c874f 0x34047218b071765))) (q (q (w 0x14e436544378f9e 0xe9c3c444b787ea 0xe9e14d87fb0316 0x4bc3fc8adb1025) (w 0xe9c14d87fb086e 0x720f6c1ed1022 0x31146f942918522 0x7b410782d4874f)) (q (w 0x1d0c00e41ed9022 0x6142d48a6e841f 0x149435d42d594d6 0x1bd43a98a8c886f) (w 0x13c4340816289e3 0x6e60dc801c8a0b 0x72157c2af0039 0xac400e42b38566)))) (q (q (q (w 0xbae175801c8563 0x72178c2f10039 0xab400e40ed81da 0x3c614c80f0855b) (w 0x72071c0e30039 0x3a400e40e781ce 0x3be077801c81d3 0x72286c5cf0039)) (q (w 0x176400e45118bb6 0x6fe0df801c8a27 0x72146c28d0039 0xa3c00e42a98552) (w 0xbbe177801c851f 0x720e0c1c10039 0x249c00e41c7838e 0x72614c81c88a2b))) (q (q (w 0x720e6c2990399 0xbdc00e42ab8556 0x1476498801c85ef 0x72297ca9b0039) (w 0x194c00e453793fa 0x15be51f801c8acf 0x722bacacb0039 0x2adc00e45778e8a)) (q (w 0x8a6114801c8af3 0x722bdca350039 0x2d6c00e457f96d2 0x16165ae801c8b07) (w 0x722d1cb950039 0x272400e45b5979e 0x173e492801c8b7f 0x72295c52b0039))))) (q (q (q (q (w 0x2de400e425584aa 0x176e61c801c8bb3 0x722f0c9bd0039 0x2fc00e45eb8f26) (w 0x17b6605801c817f 0x722fecd250039 0x35f400e438b8716 0x186e5ee801c8c33)) (q (w 0x7231ecd890039 0x1c0c00e464b9892 0x3d614c80f48ca7 0x72330c8690039) (w 0x2dac00e46659622 0x2a6054801c8cef 0x395233dce850039 0x398400e46978532))) (q (q (w 0x134e269801c8d63 0x42235dc9830039 0xf6400e41098532 0x112e14c844a87b3) (w 0x721f5c3eb0039 0x9b400e45518aa2 0x1b2614c8a9284db 0xf5a365c9190039)) (q (w 0xa642de43d78532 0x1b3e14c8a828b7b 0x72368cbff0039 0x2ae400e46dd916a) (w 0x1bfe382801c8def 0x20ba381c2991a39 0x2f400e47058532 0xad614c82b4817b)))) (q (q (q (w 0x72006c2990019 0x2c1400e40b98172 0xbe14c802e8e1f 0x72391c8250039) (w 0x177400e4727903e 0xa6614c8ab28bbb 0x723a1c7d90039 0x307400e47459056)) (q (w 0x225c023888e803b 0x13542ab8af48ed7 0x4ac09287108edb 0x4ae2f48a10824b) (w 0x1c460e8825b1359 0x2b523c9ce8f14b1 0x28242a943ff87fe 0x38d23d0c18704c2))) (q (q (w 0x1ede2d482a1141e 0x1a3409b8d7f0085 0x367434586911786 0x3ec2ff87530cb6) (w 0x14cc195825b0f6e 0xa7c0d984d501b2 0x38dc38f866f0d7e 0x1e4444140438a3e)) (q (w 0x3bc01e844901f7 0x71e37b887f038e 0xa7a12dc58509f5 0x1d4c4a1468d8366) (w 0xa0c3c8c92d0cb6 0xe046b983908f6f 0x1edc07385ed10fe 0x22a466983bf11ce)))))) (q (q (q (q (q (w 0x1ede4548ba30882 0x1f4e23683bf0f59 0x1f5e4e789051439 0xdfc465836f18b9) (w 0x17362e68b148fb3 0x9c613885730449 0x1f761c08b2f18d1 0x371c07287870695)) (q (w 0x1e1c1d247e98266 0x1fde0998dc701ca 0x129432e88310b79 0x10a43ee87f70dba) (w 0x102640e840906ba 0x5946458ccd0015 0x10a4519865d0b7a 0x1f6447441658812))) (q (q (w 0x104c46188e711c2 0x7142e6887e8fb3 0x24845f480148fbb 0x1f723fbc4090166) (w 0x13223eeccdf0bda 0x1b3c0b28c8d0fb2 0x129451187dd01e2 0x59663b84290fee)) (q (w 0xd2463481430729 0x102421483130fd2 0x4cc3c380e51b8e 0x338c43f414382ca) (w 0x50c189844506ca 0x11d20b2c4090852 0x5424f8d050176 0x111c2d98a3302ca)))) (q (q (q (w 0x2ee21484090286 0x11f423b88210029 0x36444d441438176 0x217a0b2c4410722) (w 0xd9440b431391c6 0x128c2b281650892 0x6bc11283ff160e 0x2ec23e84770852)) (q (w 0x248c1d441af8286 0xde42b2842902ca 0x50c05d8cdf0fde 0x128c0d785cd0826) (w 0x2c1a5899882cb 0x104c0b280110fca 0x11dc23e8143035e 0x120458340bb8176))) (q (q (w 0x20c5a6414388f2 0x1c5c400893918fa 0x1d1c3a683ef13de 0x14045a88bb11256) (w 0x225429985e90a3e 0x6be3148b0c82cb 0x33a00ec01d112d 0x22c03940cf85e6)) (q (w 0x6760ce864a80e7 0x10264e789631521 0x2e72220c283197d 0x11d61828cbf0b52) (w 0xc140c580c117c5 0x15960e084f8893f 0x128645484a11005 0x1e2c1b5c36b0cad))))) (q (q (q (q (w 0x22a40998a171112 0x2d0c44f45b390a6 0x16ce2d988ac8c97 0x22b2367cc4f1151) (w 0x229c21988a905be 0x178c45442df8d9e 0x16cc16f88aa8d9f 0x72c285889e85bf)) (q (w 0x222462788a7115a 0x22842d988ab05be 0x72e42988a9008e 0xc413983af06d9) (w 0x229c08d8c630f8a 0x22ac47b8351097a 0x227c2dc85c7138a 0x2d0c2f18a170106))) (q (q (w 0x20ec02388a10fc2 0x8220e5c8a90396 0x11c450886b1146 0x229c45684a1113a) (w 0x179445481cb0c66 0xb7e4548b43113e 0x22aa1d7c5e51151 0x22a43f082df035e)) (q (w 0x9b20d7c8030396 0x1e43b341cb8336 0x1642136cd0d132e 0x13d41ca83c107ba) (w 0x10ac2e083630bae 0x9b4686899700f2 0x34fc5cf822484db 0x31ec1b18ac708fa)))) (q (q (q (w 0x2aec68681c500da 0x31e2112c5d704da 0x34340e2822507ba 0x31ec1df85d71576) (w 0x714036839504da 0x9b42eb8abb1a1a 0x714036839906c6 0x175c55d83631a1a)) (q (w 0x1b41a5422584da 0x1b2216fc399071e 0x21fc1a783950106 0x15d468689970696) (w 0x175c1368abb06c6 0x13d62eb85e287bb 0x218416a82fd02ed 0x1f24473880f11ea))) (q (q (w 0x16402984f51172 0x11b4238847b00ae 0xf740368011072a 0xefc52c80c10aea) (w 0xb7c200841318f6 0x34342eb826d1576 0x14e112899706c6 0x121c1fe85410279)) (q (w 0x1dfc24a875480db 0x253c47488e70f92 0x4fa09ec4170b2a 0x1e943e4884702fe) (w 0x6c40f98b4305a2 0x174029813d195e 0x4fe2eb86ce827b 0x4fc09e85e31171))))))) (q (q (q (q (q (q (w 0x2dc23384130bae 0xb407880850b7a 0x10ac236847b14b2 0x104c20b840100da) (w 0xd8c1ca838f077e 0x1fc403640b780a6 0x4f641a836319a6 0x164a09fc4c302e1)) (q (w 0xb404242258c6e 0x133c01781a114b2 0x14c1b183c9044a 0x21631b87710826) (w 0x1ec016802f14b1 0x7d40e4402f86c6 0x6ac09788468343 0x239c3e488e90bd2))) (q (q (w 0x14c42ca894f0f4a 0xdc1cc84f90cba 0x355c0298363005a 0x8942de8462844b) (w 0x8962148d5700a6 0x2e146b381b11029 0x4f423684870866 0x1e9447387c90176)) (q (w 0x2ec09e82250bc6 0xe2209ec0530bae 0x1812112c3a30a86 0x196c2cf87530a62) (w 0x36b40e48bc903ea 0xe241c6802f07ca 0x4f405b836311ee 0x6c43e480530f4a)))) (q (q (q (w 0x206c22941c991ce 0x1b4215846f14b2 0x8940e4837b0b1a 0x72609e85d7016e) (w 0x23dc6d681a10b3d 0x4245f8803707ca 0x1fc43f6854111f2 0x1e9405b83630392)) (q (w 0x68609e88a900a6 0x14c412b83cf11d1 0x21840be813f0b42 0xd2c04285bd016a) (w 0xf9c5f983e514b2 0x239c2e0838d005e 0x13e447b83c90712 0x6846568e1d08e6))) (q (q (w 0xd8c4cb87a50f92 0xbe09e80b700a6 0x2fcc2a086250b35 0xe241c683e50b9a) (w 0x4f4017804711ee 0x121a017c363016e 0x17040378b7f0ee2 0xad452c87ed0532)) (q (w 0x175c0178005001a 0x3c2006c05306c6 0x11142e0842d0c0e 0xd8c2eb800d0886) (w 0x1004411400d80a6 0x104c036402f8022 0xea41a6838f0dba 0x1bdc4cb834b074a))))) (q (q (q (q (w 0x26d2036c363001a 0x173a017c02f0816 0x1b2042c6bb0b82 0x340428363005e) (w 0x15942cc81fe805f 0x178c0288059101e 0x265c04283ad136a 0xd8c006802f0dee)) (q (w 0x5e40b840518bae 0x19d460a880480db 0xfbc3c4806d0282 0x174037804d0096) (w 0x2b1c0298051072a 0x11c42368a590182 0xeb44da842b0dba 0x1bdc4cb8085005e))) (q (q (w 0x19ea006c363001a 0x12e407802f80de 0x17f433080e710fd 0x182c2b4857a809b) (w 0x1e940fd886080a3 0x12c43f406d80a6 0x181c029899701e2 0x110c22285c1085a)) (q (w 0x12e03683630bae 0x9e452c870301f5 0xac0e38033014e 0xd8c2eb800500ea) (w 0x1b418f870102f2 0x25c0068ac707fe 0x1dfc45c804b0b1a 0x14c3d287c902f6)))) (q (q (q (w 0x7143548ce48057 0x25c015809100d2 0x12c23e858d03b2 0xffc3e4817b0efe) (w 0x1e9400688b9158e 0x25f2015c17900a6 0xaa019c8fd123a 0xae02987a50c8a)) (q (w 0x14c3d286831ae1 0x19d4389800d11c2 0x34402e802b0282 0x12e02987a50f92) (w 0x98442381071589 0x203c6b8806f009a 0x14c3d2800d11c2 0x12c430805d0056))) (q (q (w 0x21fc073825a809b 0x1364017807b0382 0x175c4cb804b009a 0x32d43b1402f86c6) (w 0x3465783c70cba 0x118a025c42918ee 0x13645484290f6e 0x7cc0268cc5108d)) (q (w 0x203c6b980b30096 0x31dc3e480530f4a 0xbc4548d57005a 0x12e0168d72805f) (w 0x12c1b48c3d0f25 0x22e400683630bae 0x19cc1c3404b805e 0x1e9402e80d115c6)))))) (q (q (q (q (q (w 0x10b468a88e700a6 0xd8c02586f70f92 0xbe6b8802f1172 0x12e46584d70989) (w 0x10744f98ac9108d 0x16422284430182 0xac1b185d700ae 0x14c3d28c771152)) (q (w 0x10b405e404d86de 0x134329861b1b3e 0x1360068363132e 0x159426983c10a51) (w 0xe4c407800d06c6 0x136026802f06c6 0x159426983c70a51 0x341b1804d101e))) (q (q (w 0x155c69d404d805e 0xffc1cc4057892a 0x341b188b9158e 0x12dc1034069805e) (w 0x1d61bc839480db 0x15c6f98dd51151 0x247464488470096 0x29943a987470cb6)) (q (w 0x175c47487c901a2 0x1e9400688e106c6 0x1a4026802b00a6 0x1b43e4404b91ce) (w 0x238446a87a510fa 0x134006802b11ce 0x1a40258c771152 0xac385404b80a6)))) (q (q (q (w 0x19fc0b1406d80d2 0x6c4a082a6810b 0x3540368141003e 0xac02687a50f92) (w 0x1b60348ea900a6 0x23e41bc85bd0e35 0x1b44548d5718ee 0xbc02983630032)) (q (w 0x23e200cc04b009a 0xbc1b18c7700ea 0x32ac153402f8096 0x24ea036cbaf0db6) (w 0x1a401788a90056 0xeec0ae40758e0e 0x1a0439786db0b0e 0x1c4c3868bbd11da))) (q (q (w 0xb6c54f85a705ba 0x155c6c98b0f096a 0x1ae433c88e9092a 0x37c427f80030c92) (w 0x21f40828101020e 0xca053c31f11aa 0x211a059c4950aae 0x2cc47440b792ae)) (q (w 0xac3e480d1014e 0x3447080690032 0x12c02681091196 0xbc45480530f4a) (w 0x29e03a891d11fa 0x97c4e7871300d9 0x54456b866f0cea 0x23f40b487c901a2))))) (q (q (q (q (w 0x424465849300ea 0x22a405388610096 0x1340348019005e 0x14c3d288d50056) (w 0x136c00688e110fa 0x364c2d686c480db 0x23a424a855702e6 0x4140808df109fe)) (q (w 0x2474053886100da 0xac46a887d00ea 0x3447080690032 0xbc45481091196) (w 0x14c3d2804b009a 0xae38384b48033 0xbe40281ed101d 0x279a026ca17101d))) (q (q (w 0xbf458785a513de 0x155c3118243025e 0x2d0c40740539006 0x1b6252880280d3) (w 0x94a03ac0d901c1 0x30c23040a78c56 0xc1467d40bd88c6 0x16e04c805a8187)) (q (w 0x2a1204cccbb0185 0xecc17d40d58d7e 0x63c03940e1887e 0x169c6ae850881f7) (w 0x313c0f641018aae 0x1b0427289b08213 0x9046f78491092e 0x27bc48e80530e5e)))) (q (q (q (w 0x1c4c383870d0d8e 0x147c26a87fd1016 0x14e2ab8069100e 0x1a4403851f09d1) (w 0x1c54029413d901a 0x34c48740538e12 0x254c40740d3883e 0x134400808b005e)) (q (w 0xdbc62e8812827f 0xd4403f84150722 0x2c2463e87690f12 0x1b1c4bb87170586) (w 0xbc30287530e9a 0x11c14d88090ff6 0x4fc4068533101e 0x1a4403808b00e6))) (q (q (w 0xbe3d7804d1002 0x204403fc2151025 0x202403488071016 0xbc14d87fb008e) (w 0x189c5018c2c827f 0x203409f802f1006 0x201c405807e827f 0x11c404802f00d2)) (q (w 0x1fe406829b0ff6 0x149a036c02f00d9 0xffc03684c70286 0x1fc40886271406) (w 0x1b601788030f9e 0x50c23380fd08e9 0x12942ab817d098e 0x20443138a0307fe)))))))) (q (q (q (q (q (q (q (w 0x20243e7881309d6 0xbc401880d008e 0x1ebc09f878902fa 0x1b43fc829b0ff6) (w 0x157c0c88c3480db 0x155c26689910f12 0x1ff412182c7153a 0x20043fc8813030a)) (q (w 0xa6c3fd8805009a 0x1ebc01780471012 0x1fe4058069100e 0xa8c09fc9630ca1) (w 0x202c3c482e30eae 0x201c26a802f0ffa 0x134400813d00d2 0x1ebc14d87fb030a))) (q (q (w 0x125c02388090ff2 0x204c402880d00fe 0x3a42f5415d80da 0x2f42e28431069a) (w 0x261c0ae88f3023a 0xb1c54e807f091a 0x202c3fc88130486 0x1a440387fd0f9e)) (q (w 0x200c40680471012 0x1fec0268801005e 0x17242fd87af0536 0x1fe036880503da) (w 0x11742468a1f0ed1 0x200c409805308be 0xa6c3fd87af030a 0x2f601780471012)))) (q (q (q (w 0xa8c38f8497027d 0x1e2417183db096a 0x204c2ab8053017a 0x135401787fd1016) (w 0x1a440380471012 0x134400813d101a 0x1fec0368805030a 0xbe03f87af0536)) (q (w 0x16bc2d38a151949 0x13657189e1087a 0xbe017810918e1 0x45a029c37f13d9) (w 0xffc13f406988f2 0xbe017880e80db 0x18bc379896500d9 0x1fe04584a080db))) (q (q (w 0x267426880cb07fd 0x18bc21b819f0c5e 0x330c3d2407f80fe 0x2ca430a407f80fe) (w 0x1fc59c8e250de6 0x94203fc62f095e 0x42036c06d1986 0xd241298b5f07d2)) (q (w 0xbc13b855104f6 0x17cc28a835d06c6 0xbcc36885e105d2 0x1b423f862f063e) (w 0x18bc2dd806c8117 0x32e563844a817b 0xddc1ff819b09a1 0x12e42e9847f0c5e))))) (q (q (q (q (w 0x4cc31780bd0196 0x22c036847f00fe 0x1fe132802e80db 0x8bc11985f30c2d) (w 0x2ac0528411080e 0x2966b78ba88117 0xba055c2470599 0x1ac401740bd837a)) (q (w 0x4260f1802e8197 0x12ea08bc1e90f09 0xba09ec3f90306 0x26c1f6407d80fa) (w 0x57604e802e8137 0x2f8c1a983570f61 0x5c61e18a0682d3 0x4920b9c9a30c3d))) (q (q (w 0xc1441d82b7041e 0x21b415b419b85fa 0x6e40cfce630bb2 0x1f8441d8537041e) (w 0x188c5eb8c208343 0x1af43b086c11bea 0x1abc47f86b30e5e 0xa0444f82c10a3e)) (q (w 0xab415882350382 0x21ac451849f07b2 0x228445385570fc2 0x684456819b008e) (w 0x313c0178627113a 0x214c0d787970b92 0x26c20dec5e50c52 0x97c39681c78d82)))) (q (q (q (w 0x31541db88d70e2a 0x155c4f88bd7167a 0x1dd20e4c51f09aa 0x1c844d28ba900ce) (w 0x25bc1ed40678d8e 0x228c3ad875f0e42 0x13540c5855710d6 0x12720f1c8a70a3e)) (q (w 0x285c0798005005a 0x7240d882af0522 0x78c30f85a90e22 0x62c2ab886b1146) (w 0x6bc3cb82b90336 0x78e45380471142 0x1d843ad81dd00cd 0x6fc14881c90e82))) (q (q (w 0xab415882350362 0x2d0c44f81e307b2 0x66c0d081bd01fa 0x17243f0886b1146) (w 0x6bc3cb80471142 0xbc4568c4f114e 0x189c44e862910a6 0x26340e440678bca)) (q (w 0x15fa0cdc30519ba 0x227c0cd883b024a 0x21ac45181b10382 0x214c45680471142) (w 0x8d444e81af0f2e 0x147c0f541258f76 0x1cbc59e84f7113e 0x1af436189ef123a)))))) (q (q (q (q (q (w 0xc145ce8cdd0b4a 0x228c2b785851076 0x11c450855710d6 0x4920cdc1af0f2e) (w 0x8ec3614125837e 0x155c1828cdd0d7a 0x228c325851f09aa 0x1e5c02388a110d6)) (q (w 0x189c44e87bb035e 0x22b42f2862910a6 0x2aa0d0cc4f114e 0x20ec0ed819f005a) (w 0x4940cd82a90342 0x182417b857b0f76 0x189c429889d00ce 0x17243f085e50c52))) (q (q (w 0x22b40178c4f114e 0x5c45d780d480cf 0x285c444866b0812 0x22842ab886b1146) (w 0x1e5c068818b008e 0x36451440ab835e 0x227405587ba81ab 0x19c4dd8853013a)) (q (w 0x313c453802f115a 0x13606f804c80cf 0xba04ec1bf005d 0xbcc15840ab8402) (w 0x6e401741259366 0x1ae035802e8337 0xba0cfc1e5005d 0xa4415941a18382)))) (q (q (q (w 0x2e0c06b41bd81c6 0x6fe101802e81af 0x7dc01741c1835e 0x77e0ef802e8393) (w 0x6e4391827b19a9 0x6e601782ad0352 0x28b20f1c6ef005d 0xbac178802f0672)) (q (w 0x230a0f2c1930372 0xcc40f141eb8032 0x2520dcc1b903ca 0x2a401741e591aa) (w 0x27941558cd48153 0xc7c189874304f6 0x1e1c01780830372 0x2bc46e41ed8266))) (q (q (w 0x70418f81e5012a 0x231a04ac1b901da 0x25428f88c3015e 0x1d140dc80ed063e) (w 0x7b40998787005e 0x15cc0b2889a812b 0x1e1c3a2888d03da 0x25400e81890266)) (q (w 0x7601781b901da 0x1fbc0768745043d 0x6e407180e910fe 0x256017801d1196) (w 0x3a407188190e71 0x740dc8095008e 0x2561418230803b 0x1f043e680570f8d))))) (q (q (q (q (w 0x1d9202bc1791c4e 0x10d406083f9022a 0x1f343e384950b16 0x18d43e087bd0f66) (w 0x11c2f2863300ae 0x456057802e80af 0x11520b2c0df1905 0x27843a88a650d42)) (q (w 0x107c00e805714c2 0x15e3e6801d012a 0x15c219831f015d 0x3e40174057805e) (w 0x6e621980ae81f3 0x231c0f781b1053d 0x20c2f188cf0b6e 0x7418f8b430372))) (q (q (w 0x115402b81af008e 0x212a0dcc02f0572 0x82441e41c1905a 0x20b4420883f081a) (w 0x11c09982c91686 0x15cc0dc81c10a42 0x64c02b81af08aa 0xc7c219811480af)) (q (w 0x4544a385e4822b 0x226a02bc057063e 0x15c18f802f015e 0x7f40174057942e) (w 0x456505802e815f 0x35e2278cf701ad 0x10a46698345160d 0x5fc51d41b98702)))) (q (q (q (w 0x79602388a08383 0x5e39e8185002d 0x7b61438cff0f31 0x1eb20f7c1791a21) (w 0x7141d483ad0d96 0x1e1c07480e3074a 0x7be0f78d230266 0x29b43bb81810f79)) (q (w 0x5e4074814500e2 0x1dda038c11b03de 0x46c3de81811432 0x320c0c441f383de) (w 0x7d6445810b113a 0x7d40fbcd49005d 0x30407680e3002e 0x7bc14688bd03e6))) (q (q (w 0x19400b41f380e2 0x1c40f780e314da 0xae44c5802e802f 0x7cc00b818d030a) (w 0x1c614681f6802f 0xba0f0c1e1005d 0x66c29741ef9cf6 0x7b40ae821c83e7)) (q (w 0x265c1a44017802e 0x8342b8859a82bb 0x7d61a48047038a 0x7d4312885d0dbd) (w 0x102c36c83490f0e 0xdb41e283a3038a 0xd243f78a1710fe 0xaca0aec15d03eb))))))) (q (q (q (q (q (q (w 0x1e1c54480c101b2 0x17a41a481ad0b96 0x7d41ba86df0db2 0x21fc0e2834f17a6) (w 0x5761a487f502ba 0x1b7c0e28c4f10fd 0x71462787ee835b 0x104c1ff41f58dbe)) (q (w 0x7d600981f483ef 0x56a0fdc29705d9 0xf7c3e9415b8bee 0x80652e807283fb) (w 0x1772101cb1f00e5 0x9c03941a98352 0x81e1a0832c804f 0x142106cc2b00e5))) (q (q (w 0x147c3b640518c1a 0x5960b28072841f 0xba10fc26f005d 0x6ec017422584e6) (w 0x8be13c802e8377 0xba118c27b005d 0x9a4017423384fa 0x206040802e846b)) (q (w 0xba041c083005d 0x1bc017407780ee 0x76e0ed802e80df 0xba0eec1dd005d) (w 0x1ec01741c38386 0x7e60fc802e80f7 0x13ea017c1ff005d 0x15120ffc5130342)))) (q (q (q (w 0x42428c423b817a 0x91e04183948487 0x91a12dca1710fd 0x4cc3c3815d0696) (w 0x6b654b81ac84cb 0x1c62134c2650e76 0x9a436c815d01e2 0x8c419d40f184ca)) (q (w 0x96c0d686d882bb 0x1e2c0d6c2650e76 0x6ec18a425b90fe 0x13fa134c0af059a) (w 0x2e92063c0c71712 0xd9c5db84f906be 0x2f140eb426d89f2 0xc33c8155073e))) (q (q (w 0x232001c0b1007e 0x300c10284b307e6 0x29841dc8b0b0006 0x198c35289e11926) (w 0x444321864911f6 0x10243378141007e 0xe05880d90cd6 0x4440b1893f11f5)) (q (w 0x19bc0a0803f0006 0xe05880d90812 0x6c14e85af12f1 0x12b200dc01f0042) (w 0x57c33e897712a2 0x19bc0a0801b0006 0x216a001c0d90812 0x218a00fc8d50f56))))) (q (q (q (q (w 0x2c618987ab189e 0x354001c17f0005 0x119a06ac17f0506 0x15c42c4111823a) (w 0x8420ebc0470f3a 0xcd2102c225046a 0xe5a137c75f0e4a 0x3a6c16942738106)) (q (w 0xd427e427783c2 0x47c12d40358796 0x96a08fcdcd029a 0x70c0fc427980d6) (w 0x78409882d284f7 0xca4296825a8263 0x356426b856d07c2 0x44c12d427d86fe))) (q (q (w 0x8142cf41138232 0xe0c0cf851a8233 0xa1e64585bc84ff 0x27bc48e81010e6d) (w 0x12340e78bec8203 0x27bc48e8b711482 0xa4c13442918aae 0x87c03f81cd0422)) (q (w 0x9a6084802f015e 0x48c19f810913e5 0xbc1498204852f 0x2eac64e42999b96) (w 0x47a14dc91d138e 0x3f4676411f9ba2 0x3a404e82ac853b 0x2ac12280ae8547)))) (q (q (q (w 0xb44172802e848b 0x89405542a985a6 0xec08d82448557 0x113c00288f70062) (w 0x304a002c083008e 0x2d0c0f08a171722 0x304a018c083008e 0x1645a18083142e)) (q (w 0x11c0578031048a 0x7343c540318106 0xe2402c802f0442 0x20c0238c1316c6) (w 0x145a18a170062 0x6841c54005889e 0x1600288b88063 0x66c7398e63056d))) (q (q (w 0x42a110c7e3013a 0x2ba085c44f142e 0x78403782a98552 0xb3411181f88563) (w 0xc1c2b18984856b 0xb0624a845a856f 0x7d6004800f03e9 0x2aa161ca051819)) (q (w 0x77402782110336 0x120423c8270809f 0xb1e251887084e3 0x14416dc54d06e9) (w 0x7d62fd81f50342 0x7e216ec1a109f1 0x2c12d404f809e 0x129c005c0150022)))))) (q (q (q (q (q (w 0x11dc0fb40118416 0x133a00ac4cf0996 0x13da16fc73f0022 0xb8e2e8854f017a) (w 0x89e113822d0155 0x7ce4d982f703e5 0x96a116c0051139 0x260098009001e)) (q (w 0x2bca007c2610b11 0x66c155401383ee 0x1b6c29c86048557 0x241454642e59656) (w 0x8d405542e992c6 0xb2c11181c885d7 0x2bc02c82448597 0x8bc04080aa80b3))) (q (q (w 0xbb60bf8bae845f 0x35a116c22d0f31 0xdfc041824706ce 0xaba06bcb4b033e) (w 0x108c39b4247851e 0x743cd428b8516 0x11ec00542f190ae 0x1ec0e180aa85ef)) (q (w 0x996075826485f7 0x6b642789c30359 0x4c218ac08305cd 0x76c5c04131862e) (w 0xcb624b86ac8653 0xcc6363865b10ed 0xc14192866900e9 0x15042cf40758646)))) (q (q (q (w 0x2e8c0dc8be4866b 0xce62148cd31916 0xcee44b89af0012 0xcfe465851f03d5) (w 0x398c1088293059d 0x17e408c43418012 0xc6c731840b0a96 0x3404167800b063a)) (q (w 0x16dc2dc8465196a 0x2402385e3025e 0xc6e254800a8233 0xc1447f84590535) (w 0xbe617c8324863b 0x115a1a2cb570649 0x96a1a4c5cb0386 0x76c1a0434b9b9a))) (q (q (w 0x37606e82d305c6 0x9240e18b590391 0x135c0f3833d04b6 0x2a124c1090ba2) (w 0x18ac20786f3058e 0xa1e1438446858f 0x8743f58323108d 0xb8e3e487a501a2)) (q (w 0x2ea401e80351185 0x2c1c465836100f6 0xa9c0d8837f1372 0x1af435f89ef139e) (w 0x4c0cc877f0aa6 0x2fa41b785b70b82 0x4bc6dc846708c6 0xb8c07a8323108e))))) (q (q (q (q (w 0x1f243d280d1043a 0x1f7a01ac009094a 0xb1a19ec0fd0246 0x654009434d894a) (w 0x155c0b9401397d2 0x92661b824882e7 0xce600485d30671 0x9a4662807b1ae5)) (q (w 0x9ea1a7c0090212 0x145c1c2825b1a5e 0x42412181e7198a 0xa1c23541e789ae) (w 0x90e44b89af0852 0x1c4c33a80030275 0x2fba001c0d102fe 0x12ec3bf83ef0102))) (q (q (w 0x23a412180030d06 0x238443e88d5089e 0x1e9445c87c902fe 0x90e63b88c28007) (w 0x225c3a986050a66 0x239c4968a970cb6 0x1f2447082830006 0x9241a740038f4a)) (q (w 0x79c1a74249908e 0xe00181e7908e 0x35213dc1fb04b5 0xa1e43e88d5089e) (w 0xcee19d834f91d2 0x6ee0dd807b0155 0xa4c0ed8211043e 0xc5c5c982d3035a)))) (q (q (q (w 0x211c004812f0262 0x22e43d2833b035b 0x824121433b8f92 0x23a443e88d5089e) (w 0x90e47088cb112e 0x57c046846918a1 0xfd41fc821b0046 0x14146238a8f0d02)) (q (w 0x239c12184f10c9a 0x21f446a80030676 0x34445c817f11c2 0x71a001c7a50f92) (w 0x1cbc2ad85d51bee 0x1a7435189ef123a 0x1b82046c4d50aae 0x23415041c78ab6))) (q (q (w 0x2532046c28301a2 0xfbc04684910bde 0x230c03d83650722 0x23a400c8b0717ca) (w 0x232c0bf887d11aa 0x241e688e1067e 0x7f403d8c52811b 0x2c1c65a84611636)) (q (w 0x1f0c241808d108e 0x243e4842908f6 0x225c1a781ac811b 0x1f2445c87a5011a) (w 0x10a4608408d8006 0xd3c12441ad8f86 0x22e404681ad112e 0x23600187a50f92))))))))) (q (q (q (q (q (q (q (q (w 0x64461820911d1 0x21f446a844f1196 0x181429981ea835b 0x344644865b0ea6) (w 0x121447381ad03ce 0x1e943e48003011a 0x2f92001c8e11172 0x11ec0dc8bf10a5a)) (q (w 0x2466983391746 0x6b61418954811b 0x1f240468287112d 0x1e44473408d91d2) (w 0x23614187c9011a 0x241698329066d 0x96c0dd82108373 0xb4c14a829303b6))) (q (q (w 0x4bc09883171726 0x23442380090462 0xe00187a51172 0x23a2046ca151911) (w 0x21840c580d10646 0x239c2468bfa8263 0x23a40978ba70cba 0x4c442388610316)) (q (w 0x196c19886a68263 0x1bd411c803f0036 0x33ec1958acf0282 0x1afc33783d101c2) (w 0x19ac20484b50976 0x21f446a8131112e 0x6e06888610316 0x12ec01483b31615)))) (q (q (q (w 0x1c4c4cf8439087e 0x19bc33a89cf12c6 0x6c3e4403f81b2 0xe00188b90f4a) (w 0x322200dcd010015 0x225a070c0d1180e 0x239c098c0bb1ca6 0x79e43081bb80da)) (q (w 0x2fa400541eb8006 0x2410841fd9242 0x90e00483188423 0x2e02124c0090a8d) (w 0x242bd42878012 0xa56004874a8527 0x9aa18cc009160d 0x2433b426b8012))) (q (q (w 0xcae0048e628653 0xfaa0a3c009028d 0x2403c43318012 0x88e004822280f3) (w 0x95219cc009199d 0x240e542558012 0x33e00480ce8397 0x1420a1c0090285)) (q (w 0x244dc40518012 0xa6600482988677 0x9a2165c0090595 0x2410242698012) (w 0x13e004804e840b 0xad2054c0090151 0xb8c44b40098012 0x1e9400183051b4a))))) (q (q (q (q (w 0xad614181eb043a 0xe6427c841515e1 0x1ec1b381c3007a 0x18442e08bde8387) (w 0xc58d81fd094a 0x211c15a88e885c7 0x3d40e182e2856b 0xe6a07ac0030176)) (q (w 0xc01a812f1242 0x23a415a88e103d6 0x211c182859c806b 0x3645c380f504ae) (w 0x8743d280bb112e 0xc01a88e903d6 0x50e0a18a5481eb 0x104c07a84a5014e))) (q (q (w 0xe00180bb006a 0x211c17e82811485 0x17a456d8a271422 0x1f2410e800311ce) (w 0xe47481eb0f4a 0x218201ac0370399 0x30a01bc003037e 0xcfc474831d0d7a)) (q (w 0x23a207ac8cb11c2 0x113c07a889700ea 0x1cac00740f5830a 0x13e2007c5570522) (w 0xd7c1a08227017a 0x147c15488c303b6 0x6443d6877f001e 0x20c09182bf1a02)))) (q (q (q (w 0x238441688e90006 0xdc07a88471196 0x3e00187c91172 0x20c4e58ba30221) (w 0x3e007837f0006 0x12941cd8b650efd 0xc8c47389210302 0x23840018025067a)) (q (w 0x79c05d889701be 0x2f63e4800f11d2 0xc05e80531195 0xe6c0094053801e) (w 0x65424440138006 0x1d1c48e8b0f091a 0x239c31d8a650bd2 0xc7c00188e10026))) (q (q (w 0x24840f388cb11d2 0xa5c001812303fa 0xc0078053108e 0x4e0c28322801f) (w 0xa0c06480db021d 0x74c47f801300a7 0xc140618a0d0d7a 0x4cc43e844f11d2)) (q (w 0x1f240c282830006 0x196c0298c888027 0x28843a981d30d66 0x14e141830514ca) (w 0x167a05ec39b0699 0xd042b8854b044a 0x474041829903b6 0x34045f887ad057e)))))) (q (q (q (q (q (w 0x47415f8013108e 0xdc4658003001e 0x1e45f740139172 0x474680846b17e2) (w 0xc007801319ee 0x3a01bc1bb0027 0xc19e8921017a 0x4c05d88970f92)) (q (w 0x239c09880128007 0x23a401b88610006 0x10041bc82728007 0x1e6c0d687be801f) (w 0xde3b988388027 0x30445d687c30671 0x215a03cc4291742 0x10e41a486eb02a6))) (q (q (w 0x119c20e85c106de 0x2f6023885908c6 0x2f407e81ad0f69 0x3644c383ab038a) (w 0x2f64dd807910a2 0x2f42468abf02e1 0x155c03c885101b2 0x1e3c432885910aa)) (q (w 0x1f0203cc0471376 0x75c46788cd0256 0x1f2a05ec283008e 0x236450b889901aa) (w 0xd1c22787a711d6 0x82444640db8572 0x2a7207ac8911136 0x4a087ca65141e)))) (q (q (q (w 0xec1cc83ef13b2 0x71407e807b048a 0x275415c83ab08c6 0x2ec447d879a8027) (w 0x1d843ac865b120a 0x3d4009848d161e 0x17a422782b9068e 0xae41a380f509e6)) (q (w 0x4043a34013889e 0x17a428f84d51762 0x2d0c2db80128077 0x36c05e80470bc6) (w 0x137a009c079142e 0x22c445e88bb0076 0x11c14180790026 0x11c5c988408027))) (q (q (w 0x1e65c988488077 0x14841a38209107d 0x212a05ec44f1726 0xec03c80bd1726) (w 0x25142f18b430b72 0x2e4c41e403b8026 0xb5c2f1803b0b72 0x43c3da40138026)) (q (w 0x12bc51880bb10a2 0xa4201dccc30bce 0x147c5d8874717fa 0xec4198b4310ae) (w 0x28c4661886510b2 0x11c00984af0bce 0xd6c4a280028027 0xee0018013063e))))) (q (q (q (q (w 0x9456889b70f39 0x2043074079860a 0x36e3c18351017b 0x1afc2d38553087a) (w 0x1a944e7808d13c2 0x1ea444d88fb01b2 0x854199407980f2 0x3d62908047111e)) (q (w 0x1dec10a8b430ef1 0x16bc21e8351017a 0x11c2a980d90542 0x1d4c32d86c70a42) (w 0x28c4532874d12ee 0x28c407a85e7095e 0x36a07ac5e7095e 0x231c35f84bd0aa6))) (q (q (w 0x226c06c8b430caa 0x1e407c80f5119e 0x12bc05d85e71462 0x11c22780130076) (w 0x1eac16b40138006 0x34f201dc0030026 0x23442285e30b6e 0x28c444a85e90d2e)) (q (w 0xec25780bb0bce 0x4e001801311ca 0x222a01dca170005 0x23654b8079942e) (w 0x31c324828b0dd5 0x18fa05dc2b9068e 0x179402b813301f2 0xc00985e30b92)))) (q (q (q (w 0x20e44e088488027 0x36e4a9888a818f 0x213441980d50f69 0x7c01d811910a2) (w 0x4c2b987ab10ca 0x215200fc003089e 0x1eac00f803b92a6 0x7e00180130ae6)) (q (w 0x3c418c805d0585 0x261c1d584670282 0x123424b8d01007e 0x240c5cc80fd0206) (w 0x23ac46c8705060a 0xfe627818b1132 0x62c54b8adb1135 0x464063403f807e))) (q (q (w 0xfe6278a17007e 0x28c450b8a9701b5 0x4c00f8c4f007e 0x4643c6401f8006) (w 0x113c50b879506d6 0x1e3c62787a70f52 0x4c00f85730f56 0x2754122401f8006)) (q (w 0x1d4c32d82a50362 0xae43da80df14ca 0x23c201fc0830506 0x2b7462182fd091a) (w 0x214401f88330246 0x15cc02380b110ca 0x178c2db8a1700ae 0x223c1b588cc807f))))))) (q (q (q (q (q (q (w 0x14c3dc40b1919e 0xb24227889b1132 0x61403a40c78266 0x2c406388eb0f96) (w 0x285c22780470266 0x35657b865680eb 0x2c4063807506d6 0x313c0998047089e)) (q (w 0x212201fc03f142e 0xd203acc4f0232 0x52c005824514ea 0x11c08e899513aa) (w 0x16dc0078b430106 0x2d0462140358bc6 0x247401a812315ba 0x178c2db8a650e8e))) (q (q (w 0x27da01ac03f00ea 0x37646218179091a 0xdc03a80351096 0x285c2f185b7007e) (w 0x15c01d40358106 0x6cc24686208077 0x2a3c21083531886 0x37c530843f107a)) (q (w 0x1ef448e897700a6 0x17a453287470e9a 0x22c4457888b0b6e 0x254c50b85e3117a) (w 0xb24023844f1686 0xd4518803b0266 0xc009801f189e 0x24b45078bb08007)))) (q (q (q (w 0x7e0bd81388027 0x9bc2d38a5311d9 0xd624a8371014a 0x17a41b8849b0149) (w 0x35c407e801e8077 0x19d413482d100ba 0xa0442387530212 0x34400981ab1762)) (q (w 0x1f2446185330bd2 0x9bc2d38e688027 0x7e1b8849b014a 0x2cc062869d0541) (w 0xa8201fc107021a 0x1bf434e82c1018a 0x211c186823d0dd2 0x271c2d485f1007e))) (q (q (w 0x22e424a887d161e 0x22a4473886100da 0x6d4153403f8006 0xb0421380c50c92) (w 0x1d843ad865b0df6 0x21f401f8053892a 0x239c430806d1172 0xe8435b80031152)) (q (w 0x235443e86db0d26 0x94400c88c3006a 0x239c430806d1172 0x1b0201ac0031152) (w 0x252a01fc3f50e66 0x23842ab85ef0c8a 0xd403688b9092a 0x125400c88c3007e))))) (q (q (q (q (w 0x1e94430806d1172 0x232c2ab8251067e 0xc45488e707ae 0x29ba01ac8e911c2) (w 0x1af42d48613018a 0x61c13085531326 0x11fc18840758aae 0x2c624684951172)) (q (w 0x116c6c780c50d15 0x196c37d872f07f6 0x1d843ad875d00a6 0x1dfc05889c716f6) (w 0xe843728dfb00ea 0x21f436d864f0d32 0x64461812111aa 0x22a4474855704a2))) (q (q (w 0x64461801f0006 0xc45488e904a2 0x9841fb8734803f 0x2c43bf821d00a7) (w 0x1d600c88c30a6a 0x327a029c18700a5 0x1dfc20a80b183b2 0xfc45c847f00a6)) (q (w 0x14d41d887a500ea 0xcfc00f80191186 0x23a42ab82510f4a 0xc45483d71196) (w 0x7e01a88e111ce 0xa140ea83071cd9 0x2945b686b506e6 0x6446184d50242)))) (q (q (q (w 0x1d643ad86c70e42 0x10944ad82370ec2 0xd400f85ef0932 0x944465833f0aae) (w 0x1e9446a88e707ae 0xc45488e911c2 0xd65388896803f 0x17ec02580130f49)) (q (w 0x364581401391d2 0x22a43d28013112e 0x7c2f488e10006 0x4e43088cb11d2) (w 0x32045f58029040d 0x14cc26a89d918fa 0x10cc025833f1186 0x14042f485fb11aa))) (q (q (w 0x1c5c6f9849b006a 0x1d1c3a6891d12ee 0x180401ac0031152 0x7c00985e90f4a) (w 0x225a01fc8e111d2 0x2ec4461804b18de 0x256c3ac8963120a 0x1e94009803f084a)) (q (w 0x7c2fd80031152 0x52009c8e111d2 0x22e40cc8b3703b2 0xc45481090686) (w 0x232c4ad8034807f 0x211c54b8897007e 0x24742a98cf10efe 0x1d4c3a386c70d66)))))) (q (q (q (q (q (w 0x4c18f8a650c76 0x22a4474801f0bf6 0x4e47087a50006 0x57200fc18b12b1) (w 0xd645c893d0c6e 0xfe118850f0371 0x1f2400180b71151 0x104c16f404b8f4a)) (q (w 0x334444b40538c6e 0xc454801300a6 0x12c45c893d108e 0x1ec08a404b90c2) (w 0xfc1438e9b03b6 0x23a201fc861062e 0xfc029c8e71856 0xc5c00188a9066e))) (q (q (w 0x14a01fc8610462 0x1f240bf803f0c5a 0x1e9402588610026 0xc5c01a80031152) (w 0xd643080130096 0x2b8a01fc3e30cdd 0x11fc053404b810a 0x224025405384a2)) (q (w 0x12640308df10742 0x34401f81410936 0x24404b858c8097 0x12c3bf81990162) (w 0x225c68582e706ca 0x17420981e902a2 0x14c473803f0282 0x4c24684951172)))) (q (q (q (w 0x1f24068887d11aa 0x22a43d28035043a 0x23a201fc8e90006 0x94400688c30d1e) (w 0x87400988d510fa 0xfc00f810501a2 0xc45480350f92 0x1a7c614401f8f4a)) (q (w 0xd401f801f11ce 0x7e3d287c901a2 0x944029850303b1 0x7c45c80130006) (w 0x155412b8a988097 0x1d4c4ba8afd0bfe 0x273c32d891d0d7e 0x34461868b0d3a))) (q (q (w 0x5d418381e9112e 0x235443e88e90bd2 0x4c00f88b90826 0x246c082804b11ce) (w 0x1f2401f821d01a2 0x1e9400188a9006a 0x4e1be805a801b 0x24dc0a780eb1cf9)) (q (w 0x2184041801f8326 0x239c1288035801a 0x87c108403f8006 0x14e00f800c8097) (w 0x6c409e822f0efd 0x37c1748a8f0e12 0x340418053112e 0x7c44b40538f92))))) (q (q (q (q (w 0x12542f48a5b003f 0xc454808311d2 0xfe01f8861001a 0xc4548073003d) (w 0x14c02dc00d0106 0x5140608a8e80a7 0x6c40068193003e 0x14c47082310156)) (q (w 0x2184006808300b6 0x187200fc03f01fa 0xc14414403f9456 0x13fc11f862280a7) (w 0x32402285f1123a 0xd1435e81b50366 0x1d2419187db0882 0xc1414181850186))) (q (q (w 0x6446187c9008b 0x235443e88e704a2 0x22a44748495003e 0x7c18288f10006) (w 0xc45488e9092a 0x186072826480b7 0x2e8447740758126 0x27cc43d816b02ce)) (q (w 0x78400988f905a6 0x3943aa887f11ce 0x69408f814b0f92 0x7c0c6820d112e) (w 0xc45488e9092a 0x211c006811b0106 0x2bac3bf401380b6 0x16c423811b0026)))) (q (q (q (w 0x53a009c00d0106 0x22a200fc06500c2 0x239c06f80031906 0x4c45c886100da) (w 0x1f2401a889711d2 0xe5c6bd802e806b 0x149459b87ac80b7 0x22a042c1950416)) (q (w 0x95c130877f0126 0x371c060806115ca 0x18ec4d7847f028e 0x6544708433010a) (w 0x4c45c800d063e 0x43c039406191d2 0x23a40418061112e 0xd4001800d1152))) (q (q (w 0x522030c7c9108e 0x8cc03e8d5300ea 0x16342644075832a 0x354c03a816d012e) (w 0x1dfc20c823300fa 0x239c4748adb0302 0xd442381950d0e 0x3400988b900c2)) (q (w 0x1343e440358f92 0x18ac4738035112e 0xd441398195073a 0x18404184130732) (w 0xd600988b9001a 0xd4026c0831bc1 0x3600988b9001a 0x2182009c47f04a1)))))))) (q (q (q (q (q (q (w 0x2b6a01ac8e700da 0x9340bb40618302 0xae374802a80eb 0x1f400f4085892a) (w 0x1e5c54b8aec803f 0xc03388ab035e 0x12545c24089801a 0x1c2c4eb408b80e6)) (q (w 0x4ec059866c8123 0x12d4096894a8127 0x24442588410aae 0x246006804701a2) (w 0x216a04bc9450019 0x1ea2052c79f00ae 0xd6a053c86500ae 0x3404b87a700ae))) (q (q (w 0x246044808b0122 0x6c406089cd1181 0x22540298323008a 0x234418988e5108a) (w 0xd1c039808b0122 0x1dba022c00d0112 0x18a43c786d5003e 0x15c431405382f2)) (q (w 0x14c2f2408b8f4e 0x5fc0c281830116 0x1160068003008a 0x285c42889bb1131) (w 0x2232029c00d00e6 0x147c07e82fd01ba 0x125404280930b02 0x226c447889916a2)))) (q (q (q (w 0x1cc0238a17112a 0x14e02980d1001a 0x1cc0298a1713a5 0x11743b74053801a) (w 0x60c04589bb0f1e 0x114029817f030a 0x212a022c089001a 0xe9a029c9571856)) (q (w 0x75c0538085892a 0x199a029c0530117 0xfd454f80230436 0x31b42828a8f07f2) (w 0x8e5be80df12ce 0x14e00680530625 0x114029831f07a9 0x552029c00d0112))) (q (q (w 0x1a4c0b080010cf2 0x14cc29c8887036e 0x181429d8bb50d12 0x1d4447682e51656) (w 0x2a3c34089e10df2 0x37c278844d05d2 0x2140528b7d083e 0x614189800d03ae)) (q (w 0x2241a3805302fe 0x23740114001808a 0x14e1898c2b110a 0x85c16c8ac3061d) (w 0x2bf40b1815f0472 0x2b8c16a86bf0cfe 0x30ac0298a970caa 0x8a029c2b901a2))))) (q (q (q (q (w 0xc4c0eb80a5010a 0x8e00680530592 0x34011831f06b5 0x402285fb0112) (w 0x61404583128003 0x224022800102fe 0x285c3dc4001801a 0x8a022c0730047)) (q (w 0x112011c045152e 0x8c3c2805707aa 0x400187bb001a 0x8e0858a308003) (w 0x1160068003113a 0x1ef402281e900f1 0x2cd2000c00d0002 0x6bc3cb40459cf2))) (q (q (w 0x247415e8dce80a7 0x179c00640578aae 0x3400084af1462 0x210404a888e80f3) (w 0x2261018864810b 0x330c429885101f2 0x40068003142e 0x20ec2d888ac8117)) (q (w 0x24600181af0dc6 0x24e4208adb119d 0x1afc09b810701ed 0x2b8c32a805d0ce6) (w 0xd8c0fb80bd0732 0x944634095958e 0x18c0704097907e 0x41c17f8c2311ba)))) (q (q (q (w 0x18e0be8283004a 0x2fd45cd83730d4d 0x90403188431096 0x1afc355871f064a) (w 0x1a343d087d7036a 0x135428f8533053e 0x5f40498095012e 0x3e41a385fb01a2)) (q (w 0x3400080470122 0x1e2031c08b00f2 0x226a048c08b0122 0x20e2012c0250346) (w 0x214012884b0406 0x18c04880f9008e 0x22c03c8001001a 0x5f400f87a2804b))) (q (q (w 0x18456d877d02f2 0x1d4c0d3401f91ca 0x7c44a8a9d0cb6 0x22c03c8025108a) (w 0x227c10a88ac803f 0x233a012c8a31142 0x122030c88f0406 0x1c7462e86d30b86)) (q (w 0x224444681211736 0x34410185e916a2 0x226c46e80428093 0x1840248885118e) (w 0xc01280f902fa 0x2d0c50b82b9008e 0x1343d14025801a 0x285c0128895152e)))))) (q (q (q (q (q (w 0x1e4000800d003e 0x285c006401f8116 0x1ee454b80f8804b 0x403c800d004a) (w 0x19c4554001803e 0x1ec037825a803f 0xde01b87948087 0x12600180251111)) (q (w 0xc00688a5003d 0x32024c0490866 0x18cc56f404d8bca 0x186000800d009a) (w 0x186030816f0091 0x13431280030b1d 0x122031c00d0002 0x18c404680631856))) (q (q (w 0x18c000800d009a 0x18c4030813303da 0x1260068001009a 0x13402485df1561) (w 0x1260008573001a 0x126c2b08371007d 0x17944788da2807f 0x214401b8495060a)) (q (w 0x15cc3d580251136 0x124029800d0002 0x254c11640258006 0xc00680010092) (w 0x45c0394025804a 0x1240018053004a 0x14f432c82f4806f 0x1ed2026c07306a6)))) (q (q (q (w 0x1a12030c0a702ca 0x20c0a78179041a 0x195c0608037001a 0xc024805300e6) (w 0x14c01b8005004a 0x182031c0030092 0x14c00085730f56 0x3402480250006)) (q (w 0x233c0b287c080c3 0x1240298025008e 0x1b9a033c00d0006 0x12c432b818d019a) (w 0x125401f820d06e6 0xb242b985e90402 0x1840268073083e 0x18c01b8001000a))) (q (q (w 0xc0248053004a 0x9406a8072806f 0xdc001804900a6 0x4006895300ce) (w 0xe03f804a8003 0x2e005815b0409 0xbda006c47f058d 0x10c402140258906)) (q (w 0x7dc2528461072e 0x2f5201bc37f09de 0x2cdc008403f8656 0x12ac18d4011802a) (w 0x1e003827c802b 0x12ac66c812704b5 0x11ec01283650632 0x174c2148bcb0892))))) (w 0x47415f801a804b 0x1262838e0c8037 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,12953534641),(2,123155570753623),(3,1080990919531700439),(4,851280946833703076),(5,8892321553657351471281),(6,9335137992517187461333),(7,132505581248665),(8,140752589594784),(9,1139547060267884758),(10,14967038156),(11,100609676443681),(12,16644874453),(13,14430077081),(14,12953264180),(15,136903559970902),(17,1121519460839850071),(18,1139528917520580756),(19,38387564191842029173121079),(21,3711995428394225964976871377133600),(23,11812520072),(24,125906363514932),(25,15237582622516214161430),(26,136354542354496),(27,15503990999),(29,38388006967746293205229647),(31,968374537145385126),(32,136905372770529),(33,1196169),(34,42539210820819375012159814104955748406),(35,2040039),(36,945824577910272758283002896423),(39,837766298721116212),(40,76473450416678704055296052),(41,14362001432),(42,122060220457095),(43,8376949640861219667228851161317431),(44,1035937327917334664),(45,1080995315497353352),(50,10268844167),(52,9335065932723051700289),(53,10268778631),(54,16980385985),(55,1122439),(56,118209782014004),(57,8322211925),(58,8191210148874717184150),(59,10268778629),(62,10268844169),(64,1187977),(65,1253513),(68,7083941584205588439065),(76,314466089565865017624968273945),(77,8781650092566125265071),(78,11074052148),(84,106115557154868),(85,11812503688),(87,11141415048),(92,127008962437172),(93,8215358850745972556557750150152196),(95,959351393092788276),(101,125906699345972),(103,1139543212245393460),(105,3210116310531607601177),(107,127008962699417),(113,84122639949876),(115,117107988783156),(116,84122639835188),(118,117108257234996),(119,117107988668468),(125,4685909891720541642807),(132,15503646887),(137,10268893316),(146,1139516820543406132),(154,314474553079777631738218061849),(159,8458458083185007224679361182638100),(161,76472970819354333479076048),(168,10330469431197724491796),(171,9298023808193461969043),(172,623995532539928878130448728211),(180,95042366040471626455577920363799373042385032851955732),(184,38387453493361539004235796),(185,314473646385435442613838282814),(196,16912449588),(199,4686035998007800373303),(205,11611185204),(206,1013394038529761332),(207,15503515783),(208,15369281588),(212,8117526749872475127860),(222,1098968479300739124),(224,4612235510913609998361),(227,3991987216445864941503620972782266136431878188),(228,96768164659336),(229,132506252222516),(235,136896043286552),(236,136354543165644),(237,12282355879),(238,11745419399),(239,15503581351),(240,12282290311),(241,10738671764),(242,136903559790678),(246,123155503390753),(247,12752183431),(248,1035927981531652230),(249,139100503253044),(250,633901773564567415396318699572),(252,11812520100),(253,139101174456467),(255,125909249589300),(257,572004987136352281),(260,2576175538829649066693219771400258),(263,886463600268612827217258004558),(264,12483674284),(268,114859759342613973703311405),(270,136349642924065),(272,1008906932918681652),(273,12819341489),(274,16174686381),(276,76171329511625752029855796),(278,123159664394264),(279,12953354385),(280,16174817457),(282,16174686383),(285,132506520682669),(289,12953575596),(290,1035927980860309638),(291,1098981675722113076),(292,106115557081140),(293,1035932929870848134),(295,1878070871991394405),(296,139104865665236),(297,1153054010859307228),(298,140750441553972),(300,106115154362503),(301,9798992004),(302,4686036006804967432286),(307,14093884491596093177907),(309,869299194305134737),(310,9150648035980508545188),(312,1139534415615680718),(313,13960265881),(314,14647012062339038109700),(315,1116997173474549892),(316,84122438541444),(317,1139516821147271300),(319,15973802119),(326,12282388532),(327,12550823988),(329,139100905914420),(330,1139534415078260870),(333,1022603457747123634779745738814),(334,11437661439067005837362),(337,103364361756724),(341,132502762094644),(342,103365100077108),(343,1098981675118133300),(344,12282151047),(345,1098976176620339252),(347,14093884498193162969135),(357,7047507517102942773384),(365,9445872508951535780004),(366,129757741613108),(372,229256563695636),(373,132502896541832),(374,12987016787980898770969),(375,139100906020916),(376,1026875694917255192),(377,139101174472756),(380,5054700644259204374548),(381,15369371781),(385,508960088569397265),(394,132505447014553),(400,1724912745834659862),(404,9335183005420361007156),(405,12819292332),(406,38387564173818284277743648),(408,9445872508950931685428),(410,9335137999664482746544),(413,118210855846020),(419,1491011),(421,720660062146707588),(426,9482639878712101863560),(428,15237402456538739040278),(442,1139543212245663908),(469,14899929235),(471,17181622358),(478,172882219891467661308025227170367893020711),(489,13208337187768711651407),(513,932341890627543176),(525,3210116290738384977937),(535,38387453493357688700248089),(541,138555177050236),(570,314470017836850437282561466390),(578,138553499295956),(581,37783433354953239218593817),(583,29319587432472646057697300),(607,1080987615895814196),(622,21103786620222760761853058180589027350),(624,37783433354946641343520793),(625,1098981675117879348),(626,911231467481445198121057140781),(627,10738671751),(636,129757741613220),(642,4612068841989846761484),(646,16712114228),(648,16443416628),(649,16443547700),(654,16442687540),(656,7181353014),(657,1085494519159070935),(661,1139542110049198132),(669,208915598811181),(673,1099010815733571789),(684,279808000370424893023302664236),(691,1098978924459884596),(695,1121496923536261172),(699,1153060604707446836),(700,1098976177224319028),(703,100617059221556),(705,124807187562548),(706,124805576818740),(709,38388006967742993730805780),(710,1117016417478811854),(721,1117010918040322100),(730,134698496589876),(735,1098981675453546548),(746,1720444884026351671),(749,87971198967860),(755,16980582625),(758,118211795263540),(769,187475122143340),(780,9445872508950931677236),(798,968361891083739188),(803,1769950938648330244),(815,2435051291319650533380),(818,1031424930250530868),(824,4685909891719199383577),(825,3514649),(826,3547417),(833,1585329197751148561),(840,1783483730447679532),(842,1819512527466643500),(857,3547447),(867,3547457),(870,3252551),(872,120960574447668),(873,4686036006804967432240),(875,1896082519909613618),(886,2793793),(888,4543569273104202437356101883805721),(895,117110606028852),(903,100616455241780),(906,3416421),(907,3449189),(912,3449191),(915,1080982118807576628),(916,4686035998006323953693),(919,3481969),(920,87971199107205),(949,14227914836),(960,138552828133500),(965,2039860),(981,16711688304),(1000,1139543212379906212),(1002,38388006882169101775986713),(1011,123709823836305),(1017,4685909891720541372436),(1038,123709353992340),(1081,1026937276561793160),(1133,4686036006804967432254),(1151,3383607),(1154,3416445),(1160,14093884496544566927422),(1163,13023973324872827199510),(1166,3383679),(1182,136350247157824),(1193,16712081633),(1200,17181360182),(1201,3416405),(1202,132506252402881),(1207,3514721),(1209,104465886683271),(1211,3449173),(1219,14899929223),(1220,53171412006152339592386521244270780448),(1223,38386973832963681350451225),(1234,96718751551107551914565649),(1235,6715303975492518330420),(1237,1153060608666992819),(1241,16980549684),(1245,16980582593),(1247,1711436586065731685),(1251,14093884491596093440062),(1253,13758939272),(1256,479170744036687511012086748975743252226080),(1260,4686036006804967432272),(1264,3514709),(1268,1026937272400904263),(1269,1031448024155627655),(1271,3383655),(1276,38388006967746293205024816),(1280,108202919607636519708975187),(1283,3579091735399373209620),(1291,2040021),(1299,572025876515373088),(1304,138555176222816),(1307,25703719034),(1309,563017030140821536),(1313,118210252169394),(1315,11806488200064608370720),(1316,118209782366271),(1323,124826092322162295106363431),(1330,25502408829),(1339,4612235516959917588512),(1344,11806425149670294814737),(1348,604183958513105492054295355412),(1349,186925231808532),(1361,572025877857714196),(1382,1585320401456832537),(1388,16711950460),(1389,572025876515315744),(1396,4612235510914549817373),(1405,572025877857714244),(1406,1441187618107924505),(1412,1531271707766267929),(1417,9335137994716412084388),(1421,1117010917370028164),(1422,423386199433068564),(1429,25502392411),(1432,4686036006804967432230),(1441,2040037),(1447,1589817399853654021),(1462,13208364209916567396390),(1465,100617260679231),(1466,132506252263560),(1477,4686035998008270110752),(1478,572010485097414688),(1479,1396163717401862163),(1489,136354408882380),(1492,13208440776058035019846),(1495,1585329197751574560),(1496,1711437685778686053),(1498,25502392379),(1499,136353871487108),(1503,277330608654923736974124138512),(1506,841831266974903526344485814276),(1525,37783433336941040001228877),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,38386973864499874327928857),(1554,1531279404347629573),(1557,572025878663061536),(1559,1616862093603905637),(1565,8855446084306689687696),(1573,314470925933374897526504087590),(1574,37782916652445147303510038),(1582,4686036006804967432262),(1586,633893309312483261971052683365),(1598,13134644792563942072388),(1609,1531270607113789465),(1620,32039153918684608174850087),(1627,1400686560898859058),(1633,16711950529),(1634,118209782268051),(1641,139102651064525),(1647,15101255815),(1654,11437553318590417354774),(1691,4686036004055785652256),(1693,4686036005155297280032),(1697,671106171855872082),(1711,115457101809203891151839319),(1715,132506520756388),(1720,16644120592),(1721,136349240860804),(1723,9224471041622993944754),(1740,2576128491667288936085707345477676),(1767,14093884498193834369086),(1781,38387453493357689371549721),(1785,14093884498193834369118),(1791,13208422760010325221414),(1796,1531279404348096589),(1798,14093884496544365289527),(1814,465527215438950561632823577518010874216470),(1820,1116961432769544212),(1849,1008906931979452512),(1854,136349710737540),(1866,9335137974922853712048),(1869,136351724003460),(1872,136349643087893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2710773 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2c4a012ccd30049 0x72a025c0010342 0x88c4b9404d8002 0x1860f081f9015e) (w 0x2dca00cca170031 0xfbc2474063839e 0x38c19a87950f0a 0x13c0fc825b0a56)) (q (w 0xbbc0608039046a 0x160c2c283510526 0x642a0837505ba 0x2aa01cc0010342) (w 0x3c0418d670016 0x912005c0010342 0x2a007c25b00ee 0x1e942578019090a))) (q (q (w 0x30ea005c0530072 0x91c10840398146 0x2bc2bb81dd0526 0x13e000806b0156) (w 0xa8c05781df0525 0x13c12d800f00ee 0xe2027c001037a 0x16402a83971396)) (q (w 0x1c9c00780ab015e 0x144c0de80d70106 0x2c25780010342 0x6a005c7a500a6) (w 0x6e00085130a86 0xe63d2801d10c1 0xa4a005c0010016 0x3c2c1806b05d6)))) (q (q (q (w 0x144c0de87d106ea 0x23a202ac0010342 0x6444b884701f6 0x2e00080390016) (w 0x2b6a01cc69b04c5 0x170413640678316 0x19c473854106ea 0x238433888a90342)) (q (w 0x33a033c8e90002 0x2d403a40778002 0x10c12581f1176e 0x2e8c26b858500de) (w 0x2a2405581f905f6 0x144c0d082311ace 0x1dc4738019112e 0x1dc47385e90002))) (q (q (w 0x211c033886111c2 0x1f240bf87f31152 0x225c00581331d42 0x2622033c8e90032) (w 0x845d78c930dda 0x3fc081865f169e 0x860c581510282 0x19d4362871313a1)) (q (w 0x860c580210ce6 0xc0c01083f10659 0xc145c687c91d42 0x225c09988610316) (w 0x239a010c8d50032 0x160c29882f30c0a 0x324c1a881ff09f2 0x1a0c3848963120a))))) (q (q (q (q (w 0x225c3e4822f0efe 0x1d600081a10032 0xd1c03a802111d1 0x2e03388470016) (w 0x2a010c27b0421 0x43c5400b9686 0x1d6039801e80cf 0x22544458953112d)) (q (w 0x7d203bc00b0032 0x18ac0258271080a 0x400580550f32 0x1e600082ae80ab) (w 0xab203dc0010565 0x4071407f8002 0x22e00080e6810b 0x3ba046c00101d1))) (q (q (w 0x428640918002 0x25600089b28127 0x144a04bc0010a21 0x414640a38002) (w 0x29e000828e814b 0x269a058c00105e5 0x428e40b38002 0x2de0008566816b)) (q (w 0x92205ec0010add 0x42bc40c38002 0x31e0008228818b 0x15fa064c0010525) (w 0x42d140cd8002 0x34600085b4819f 0x176a06ac0010b7d 0x427140d78002)))) (q (q (q (w 0x2fe00080be81b3 0x186206dc0010bd9 0x431e40dd8002 0x386000866481bf) (w 0xcc2071c0010651 0x436840e58002 0x3a600086fe81cf 0x1c3a05cc0010171)) (q (w 0x40c440eb8002 0x3c600081a881df 0x3b207ac00104a9 0x40ce40ed8002) (w 0x146000805081ef 0x68207cc00103fd 0x400e40ff8002 0x4060008124803b))) (q (q (w 0x5a04ec0010139 0x40cd40178002 0x42e00081bc820b 0xc2065c0010195) (w 0x40f940318002 0x43e00082aa821b 0x12fa088c0010441 0x403841158002)) (q (w 0x2a600080a880e3 0x3a000c00105e1 0x3fc051810b13d6 0x3bc02a8052822f) (w 0x2d0c45c405580e6 0x1ac02c8b750233 0x2c051810b001e 0x1e92007c0ff0a02)))))) (q (q (q (q (q (w 0x3c3cc805992a6 0x19c470400f8016 0x522007c00f0237 0x35c089825b010a) (w 0x6c11640d789ce 0x2c4588799116e 0x148c465401b801e 0xd4457d411f8082)) (q (w 0x23a426b841f01f2 0x15408f805312a6 0x254c00788cb00ee 0x11c470401b8036) (w 0x3e007801b1192 0x14200dc00b0231 0x12c16d8271080a 0x10447380ff0c56))) (q (q (w 0x87456d404b8036 0x3c02ac13300a3 0x23a4025801b0082 0x1f22020c01b0082) (w 0x254c44b88a901a6 0x6c00780410032 0x1344a98860801f 0x2182007c01b001e)) (q (w 0x2382020c859008e 0x211a007c00f1686 0x3c41e884512a6 0x2d0c3d2400b8016) (w 0x15cc003801b022e 0xa6a007c01b0016 0x12e18288ff053a 0x1f9c0cc840300d1)))) (q (q (q (w 0x291c6b8877f04ae 0x1b4430821d134a 0x2a2c48840698266 0x1af435f891d12c6) (w 0x218418280691d42 0x1b609988e700da 0x337c12283ab0085 0x3fc0368df3091a)) (q (w 0x3c00c88971196 0x28dc00d8b430016 0x225c465806d0bd2 0x6c5a1800b0032) (w 0x2c2b98007001e 0x28c447340078036 0x216466188ca801f 0x1de041811480db))) (q (q (w 0x34e00c8b43112d 0x19c03bc0770f49 0x2e00585730036 0x6e3c0807504a1) (w 0x8bc3e4841b0efd 0x14443040f981fe 0x4cc454810701f2 0x64003801b0016)) (q (w 0x22a2003c06701a6 0x1c474400b83ca 0x660c08a80800f 0x211a003cb43000d) (w 0x22003c0071686 0x29447380c903b6 0x2d0c00380cb01fe 0x384085825a8037))))) (q (q (q (q (w 0x28e00380ff0146 0x8ec10882e11485 0x1d344bb843f06a2 0x76c01880c114ca) (w 0x32c05280ff0012 0x2d0c47088e9000e 0x23a2004c0d30036 0x30445488b90fe6)) (q (w 0x3e600380170062 0x304454841f1c71 0x2400d80070062 0xb2a004cb4301a6) (w 0x3341668b1b005a 0x29447380c903b6 0x1c01880cb01fe 0x24745248dce805b))) (q (q (w 0x23a40528a650e8e 0x2e45a1802d1196 0x3e4016c0070012 0x88c0e440f981a6) (w 0x28c03581e104ee 0x1c06580ff01c2 0x34c10187c880d7 0x1ac3d2802d1152)) (q (w 0x3f47168b1c81c3 0x37fa07ec41f0182 0xbf40e783270afa 0x156407e82cf05a2) (w 0x1804302853b0a72 0x1c7c3a88b2b176a 0xba44f086bf0df2 0x1e9407087c91612)))) (q (q (q (w 0x232c45488d500d6 0x29407c84af10fa 0x5c01880c10172 0x6c004802d000e) (w 0x1ed2004cb4301a6 0x214c051878f0112 0xb406980a900c2 0x1c07f80cb0012)) (q (w 0x267508aa2800f 0x6e06d898704b5 0x23c04e83650079 0x52c08781910226) (w 0x3b4041831501ae 0x22c00a801a805b 0x239a00ac02519a6 0xc1400a87c90e52))) (q (q (w 0x21844548897108e 0x36412d40259172 0x96a018c09701d2 0x1ea01ec08b0122) (w 0x18604b8091013a 0x2c6c12d808b016d 0x225c04b807100c2 0xc2012c025014a)) (q (w 0xb4c0ed81e10192 0xc6052810d0656 0x21ca012c0251151 0x52c042808d0676) (w 0x47421980070106 0x262035c0250f4a 0xc14602818b02d2 0x1ac09987c91d42))))))) (q (q (q (q (q (q (w 0x211c46a88c31172 0x21840038347004a 0x214046825a80d7 0x1c409180830296) (w 0x294524407b8f4a 0x30040508038810b 0x1d641da8327056e 0xba42828a3b0d7e)) (q (w 0x232c47382090bd2 0xcac0848213021a 0x301409782cf01d6 0x4cc3e48ea1010a) (w 0x230c45c801700f6 0x294290886110fa 0x1c012806b0572 0x8c474a40259152))) (q (q (w 0x27403f40398162 0x1ae074825b0122 0x4142a489ab00f1 0x25431680390486) (w 0x77c01040398162 0xbc082809d033e 0x36407940218156 0x7405381fb0202)) (q (w 0x2e8a03cc0b1012a 0x35cc00d833b1396 0x56405f401b81b6 0x36c5db801b0116) (w 0x4e200dc429012e 0x2ec13a877f00be 0x1a543488c25082e 0xc2c33a89630b3e)))) (q (q (q (w 0x14fc2aa85ab0612 0x2e2c38987090a62 0x2b3469b8d3b140e 0x230c2f488d510fa) (w 0x324a02fc00702fe 0x1ee1a9853d0c06 0x21c33782750271 0x14141748bbf013e)) (q (w 0x124424b8c030382 0x8c446a887d00be 0x1ec750817f11c2 0x1e942f487c9112e) (w 0x6c00388c3003a 0x1a0a00dc8b911ce 0x26fc3bf875112de 0x6c2b9863901ea))) (q (q (w 0x17a400e87a51186 0x33c00388b911ce 0x4fa00dc0251152 0x1c4c384855d0cea) (w 0x5fc46a84b502e2 0x1c461801d0f4a 0x8601088ca80bf 0x300c6b886cd041e)) (q (w 0x27bc38482ed0d06 0x235443e86eb12c6 0x125c00e87a51186 0x174010407b800e) (w 0x19d44f78139041e 0x1e9446187130e0e 0x2aa010c007003a 0x9ac05682430456))))) (q (q (q (q (w 0xfbc3bf8d71032e 0x1b3401084bb0d06 0x2f141a981031806 0x21f403d8c93184a) (w 0x743d2817f11aa 0x17c24b80031186 0x1c05888a9019e 0x5444b80791d42)) (q (w 0x22a445c803911c2 0x1f24012801b003a 0x78401e400380ce 0x230a00ac0b705a2) (w 0xb43d2401b800e 0x860018073112e 0x84430818f0005 0x245c25a402191c2))) (q (q (w 0x125443083050316 0x860018021020e 0x185c0378597005d 0x9606480e500d6) (w 0x76c0f080c900d5 0x113c0188250805b 0x17d4012405d8006 0x39c02140258422)) (q (w 0x960128235005e 0x2940308e9b00b9 0x211c001844f04a2 0x17619582cc8087) (w 0x86010804311cd 0x10e4308ae90f91 0xc24a80210bd2 0xb4086805c8043)))) (q (q (q (w 0x17e07d879480bb 0x2382010c0670041 0xe601088e70072 0x30aa03cc01d0f49) (w 0x8403c87c902fe 0x843d580390006 0x13c04e8e7c8043 0x1cc06880830296)) (q (w 0x19043d280ed0572 0xc07780210ae6 0x263c26e8dea8073 0xc24a818b020e) (w 0xe4027c3050042 0xc039889710c2 0x29402e88e68073 0x1cc44b8039108e))) (q (q (w 0x125402140398006 0xe601c80030bd2 0x179401c4043942e 0x2ea202ec5fb0c7e) (w 0x2bc390809d13d2 0x271c04181cf0eb6 0xc14027805f1896 0x1dac4468851092a)) (q (w 0x113c010803900ea 0x13e00380430006 0x13c41c80170055 0x223428f8851092a) (w 0x8401c80750ed6 0x1c0218003089e 0xae010857300ba 0xe63e48557085d)))))) (q (q (q (q (q (w 0x232c13f8555085d 0x1f24058806b0072 0x211c01682588073 0x239c058806b0072) (w 0x7401080030f4a 0x1f22016c0670056 0x6e00d85330916 0x84001849500f2)) (q (w 0x285c01685e90056 0x1e044dd8896805b 0xac001844f00e6 0x357c0eb4039805a) (w 0x2ec43a3891d0f4a 0x1c00e831f0002 0x17a424a801a8003 0x8401580390002))) (q (q (w 0x4d445f401b8006 0x223a00ec007111a 0x7424a802704ba 0x122c09a87b8804f) (w 0x12542f4801d0a66 0xe4000801b008e 0xc010802b005a 0x2a406080d4803b)) (q (w 0x743b588410b16 0x6c02380270126 0xac01680390002 0x22e2000c0030042) (w 0x6e00080030046 0x24741ac80490589 0x4116810711fe 0x761828003089e)))) (q (q (q (w 0x442a83050649 0x1af4001800503da 0x215402388b1003a 0x1600d85e90002) (w 0x39cc05280970029 0x20f4052800100c2 0x1600088b9000a 0x143d580011171)) (q (w 0x373c2288a56800b 0x247402b803316da 0x135400d85e913de 0x11c458851f0aae) (w 0x41c00288af1172 0xc2278001045a 0x1d1c5d84015800e 0x22bc00d80150043))) (q (q (w 0x5600380050002 0x24745b680631b9d 0x147c2ab801b13de 0x1445780471162) (w 0x22e400a883d014a 0x1401080070002 0x1c00088af0036 0x21bc7048d98800b)) (q (w 0x222c001841f1166 0x1c00088af000a 0x107c65b8cec802b 0x1444580730bd2) (w 0x4227822d020e 0x744190401b8006 0x6c1448015056e 0x1af43a386eb0432))))) (q (q (q (q (w 0x215400e87d5060a 0x11c45884d50f56 0x113c11681071172 0x222c03985e9115e) (w 0x1c0018001000a 0x4446a180bc802b 0x107c00a883d1172 0xc002888b00e6)) (q (w 0x107c2f486f10002 0x8b4002888b00e6 0xc2278001115e 0x50c1294001800e) (w 0x1c006862b0826 0x40ca81e28007 0x254c000400581da 0x5343988278801b))) (q (q (w 0x40ca811d01be 0xe2528002802b 0x14c00a80590f45 0x4246bb40158002) (w 0x10c40948cc501c6 0x1c408680d904b6 0x6e0038095014a 0x6c01f81db0191)) (q (w 0x1aa00dc0a5021a 0xf414a401d8186 0x12bc001800e8043 0x3c31583af0002) (w 0x2182001c001095e 0x54000805512ca 0x5600089530006 0x8e00b8085144d)))) (q (q (q (w 0x254c42380cf10c2 0xe0018001002a 0x22a200ac055108d 0xe08d8003001a) (w 0x360ca80ed03c5 0x1e92013c0050f49 0x1e94000819501ae 0x840ee80248057)) (q (w 0x9631580dd01ca 0xb60308e9b0061 0x2d4009802504a1 0x113c00084af001e) (w 0xc01580550027 0x3140ab80be804b 0x25c035803d04b6 0xbe40e4403180c2))) (q (q (w 0x31c08282250182 0x7840f782fd0656 0x5c0308e9b0062 0x25c0128847014a) (w 0xac009831f0bf6 0x107c00440258006 0x4c0998025112e 0x2182001c0030056)) (q (w 0x254c0008003009a 0xac401840038002 0x2605280611d36 0x2382009c07910c1) (w 0xaa001c0670006 0x28dc6e7402580ce 0xc41f88bf060a 0x92018c0070bd2)))))))) (q (q (q (q (q (q (w 0x4257800f00d2 0x99c02540338006 0xc01986bd123a 0xdc4654033860a) (w 0x211c00080330073 0xcc28f80388067 0x1c46180030002 0x5600a80248067)) (q (w 0x96001824f0d7d 0x6c00ac0150065 0x8c00084af001e 0x22a200ac067002a) (w 0x22a200dc015003e 0x236c450401f802a 0xc00d801f008e 0x1c1828015113e))) (q (q (w 0x29da00fc0151076 0x2db40e782cd05fa 0x2c2ab851f185e 0xc00d85e90a66) (w 0x5c0528015113e 0x200ac007003e 0x456c8015006a 0x6e01b8000802f)) (q (w 0x1c4618cc310ad 0x8e0338860803f 0x17540e34033802a 0x1c5c39783d309ca) (w 0x1d343a789ef123a 0x23545d889d90e8e 0x147c26a85571986 0xc0008015003e)))) (q (q (q (w 0x7c00d806c803f 0x540198cc3108e 0x33a00dc0170002 0x5415c80231986) (w 0x319200dc01b0002 0xc44f80170c6a 0x5442988a90016 0x2e003801b0002)) (q (w 0xbc12b8afd0f7d 0xb143bc81cf0102 0x143cd8107134a 0x373c3b086c70d66) (w 0xc1445f85e70876 0x4461883f008e 0x16003800b0006 0x42f3800d0f49))) (q (q (w 0xc2ab8474802b 0x5e0058847020e 0x67c1c1805b04fd 0x6e03780030ae6) (w 0x8400d80171195 0x4cc2f387c9043a 0x191a00ac001002a 0x31f427686e50052)) (q (w 0x1acc38a83fb171e 0x1d843ac826117d6 0xc1470689f902e6 0x14cc2f48001095e) (w 0xdcc26a85570076 0x5e005800318ba 0x2cc041835504e5 0xdbc00b878d12c2))))) (q (q (q (q (w 0x10cc1a3800318ba 0x12bc00a800f000a 0x343ce401f8002 0x7a006c001008e) (w 0xc013800d0a3e 0x87453b400d800a 0x14cc2f48847060a 0x42578015001e)) (q (w 0x3409980050006 0x1f040be8c4c803f 0x5e28f80168043 0x2c18281070042) (w 0x4257800f0a66 0xef446d40218006 0x210459886d318ba 0x7c02380211086))) (q (q (w 0x12bc00a800f001a 0xd1c00580030002 0x179c44b4005800a 0x42578073001e) (w 0x5c001400d8016 0x3dc032834a802b 0x1dec3ce819500fa 0x543e080250032)) (q (w 0x340018001060a 0x97c6544015808e 0x1b4c59883070602 0x210c4208c5d11b6) (w 0xac0238031002a 0x141a38003001a 0x211c028800e801b 0x113c00084af04a2)))) (q (q (q (w 0x3409980050016 0x5e56c8000802b 0x8441c82030f65 0x11c00b85fb0062) (w 0xd1c005800d002a 0x179c01a4005800a 0x3600084af001e 0xaec4f78a010dad)) (q (w 0x97459887470e9a 0x147c26a8bb111b6 0x17a400580030aae 0x344618847002b) (w 0x7e200bc007000a 0x26a00cc03d01e2 0x13042c6837b0ad6 0x440e801903b2))) (q (q (w 0x30c197803d03be 0x24f4008801b00d6 0x425780171196 0x1f22008c00510c2) (w 0x225c20f801789c2 0x4c46185330022 0x1400685e90016 0x102008c0070006)) (q (w 0x330c0038857002a 0x112009c00d0002 0x20cc41f88410c6a 0x3400880470026) (w 0x140018001095e 0x2940164005800e 0x4257800f000a 0x360058073112e)))))) (q (q (w 0x342fd831f0011 0x33400e4009800a 0x218418b8e9b03de 0x1405280610012) (w 0x400b8076800b 0x3429985e90ae6 0x225c20f88c30006 0x19c003800b000a)) (w 0x6711d2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h30 h44 h46 h58 h59 h64 h78 h79 h92 h100 h108 h116 h123 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2710773 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4023 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1041 u92 92) u116 116),(R u100 Z2043 100),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u100 Z186 100),Z4099,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1235,Z2369,Z3458⟩,⟨Z516,Z1557,Z2594,Z3724⟩,⟨Z791,(R u100 Z1800 100),Z2878,Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u57 Z2070 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z369,Z4126,Z369,Z369⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u79 Z2412 79),Z3566⟩,⟨Z547,(R (R Z1627 u28 28) u30 30),(R u37 (R u21 Z2710 21) 37),Z3787⟩,⟨Z823,(R u37 (R Z1888 u5 5) 37),(R Z2910 u116 116),Z3935⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4058,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),Z2161,(R Z3315 u127 127)⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,(R (R Z1364 u28 28) u59 59),Z2475,Z3616⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2790,Z3861⟩,⟨Z924,(R u101 Z1934 101),(R u121 Z2942 121),(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z152,(R Z4076 u60 60),Z152,Z152⟩,Z1202,(R (R Z2217 u108 108) u123 123),Z3353⟩,⟨⟨Z479,(R Z4162 u60 60),Z479,Z479⟩,(R u85 Z1475 85),Z2551,Z3670⟩,⟨(R (R Z696 u30 30) u46 46),(R u100 Z1751 100),Z2823,Z3886⟩,⟨Z970,(R u101 Z1987 101),(R (R (R Z3101 u92 92) u108 108) u123 123),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4027 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u100 Z2048 100),Z3199⟩,⟨⟨Z262,Z4114,Z262,Z262⟩,(R u57 Z1248 57),(R Z2380 u78 78),Z3491⟩,⟨Z528,Z1566,(R Z2615 u59 59),Z3759⟩,⟨Z795,Z1817,(R Z2884 u64 64),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u121 Z2093 121),Z3303⟩,⟨⟨Z403,(R Z4130 u60 60),Z403,Z403⟩,Z1320,(R u79 Z2421 79),Z3572⟩,⟨Z554,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),(R u57 Z2925 57),(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4063,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R Z2167 u108 108),Z3321⟩,⟨⟨Z465,Z4150,Z465,Z465⟩,Z1378,(R Z2483 u108 108),Z3620⟩,⟨(R (R Z614 u92 92) u108 108),(R u101 (R u65 Z1692 65) 101),Z2794,Z3874⟩,⟨Z930,(R u101 Z1940 101),(R u121 Z2973 121),(R (R Z3958 u60 60) u78 78)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4082,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1215,(R u37 Z2291 37),Z3424⟩,⟨⟨Z499,(R (R Z4166 u60 60) u127 127),Z499,Z499⟩,Z1496,Z2560,Z3696⟩,⟨(R u79 Z757 79),Z1755,Z2842,(R Z3900 u20 20)⟩,⟨Z982,(R u101 Z1998 101),(R u57 Z3106 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4032 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2052,Z3206⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4118,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 Z1271 121),Z2385,Z3521⟩,⟨(R Z538 u15 15),Z1580,(R Z2620 u59 59),Z3763⟩,⟨(R u79 Z808 79),(R (R u100 Z1866 100) u108 108),Z2894,Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4049 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z3307⟩,⟨⟨(R u1 Z417 1),Z4134,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1337 u92 92),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3578⟩,⟨Z558,Z1648,Z2753,Z3830⟩,⟨Z883,Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2181,Z3327⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,(R (R Z1391 u92 92) u123 123),(R Z2487 u108 108),Z3645⟩,⟨Z618,Z1712,Z2802,Z3878⟩,⟨Z954,(R u37 Z1960 37),(R u121 Z2977 121),Z3983⟩⟩,⟨⟨⟨Z178,Z4086,Z178,Z178⟩,Z1220,(R u101 Z2311 101),Z3434⟩,⟨(R Z506 u78 78),Z1537,(R Z2566 u58 58),Z3712⟩,⟨(R u79 Z772 79),Z1782,(R Z2858 u127 127),Z3905⟩,⟨Z988,Z2019,(R u57 Z3118 57),Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u21 Z1080 21),Z2057,Z3210⟩,⟨⟨(R u79 Z344 79),Z4122,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1288,Z2394,Z3543⟩,⟨(R u79 Z543 79),(R u79 Z1587 79),(R (R Z2644 u116 116) u123 123),Z3780⟩,⟨(R u79 Z812 79),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2901,Z3931⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z3311 u127 127)⟩,⟨⟨(R u65 Z441 65),(R Z4138 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1341,(R (R Z2460 u44 44) u64 64),Z3611⟩,⟨(R Z587 u44 44),(R Z1655 u92 92),Z2767,Z3835⟩,⟨Z920,(R u37 Z1912 37),(R u121 Z2934 121),(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1190,(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨⟨Z475,Z4158,Z475,Z475⟩,(R u21 Z1461 21),Z2537,Z3663⟩,⟨(R u79 Z657 79),(R Z1734 u36 36),Z2812,Z3882⟩,⟨(R Z960 u20 20),(R u37 Z1971 37),(R u121 Z2981 121),Z3991⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4095,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1225,Z2358,Z3446⟩,⟨(R Z510 u78 78),(R Z1547 u78 78),(R Z2590 u116 116),Z3718⟩,⟨Z777,(R u100 Z1796 100),Z2865,Z3910⟩,⟨(R (R Z1037 u92 92) u116 116),Z2031,(R Z3155 u127 127),(R Z4018 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4024 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R u100 Z2044 100),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨(R u100 Z187 100),Z4100,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1239 57),Z2372,Z3470⟩,⟨Z520,Z1558,Z2600,Z3752⟩,⟨Z792,(R u100 Z1801 100),(R Z2880 u64 64),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4042,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1104 85),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z399,Z4127,Z399,Z399⟩,(R (R Z1312 u28 28) u58 58),Z2413,Z3568⟩,⟨Z548,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),(R Z2911 u116 116),Z3936⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4059,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,(R Z2164 u108 108),Z3317⟩,⟨⟨Z460,(R Z4145 u60 60),Z460,Z460⟩,(R (R Z1365 u28 28) u59 59),Z2477,Z3617⟩,⟨Z593,(R u37 (R u1 Z1672 1) 37),Z2791,Z3866⟩,⟨Z925,(R u101 Z1936 101),(R u121 Z2943 121),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4077,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1205 u20 20),(R (R Z2219 u108 108) u123 123),Z3372⟩,⟨⟨Z488,Z4163,Z488,Z488⟩,(R u85 Z1481 85),Z2553,Z3689⟩,⟨(R (R Z697 u30 30) u46 46),(R u100 Z1752 100),Z2824,Z3895⟩,⟨Z971,(R u101 Z1995 101),(R (R (R (R Z3102 u92 92) u108 108) u116 116) u123 123),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4028 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u100 Z2049 100),Z3200⟩,⟨⟨Z265,Z4115,Z265,Z265⟩,(R u57 Z1251 57),(R Z2381 u78 78),Z3500⟩,⟨Z532,Z1571,(R Z2616 u59 59),Z3760⟩,⟨Z796,(R u100 Z1848 100),(R Z2885 u64 64),Z3923⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R u121 Z2096 121),Z3304⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,Z1331,(R u79 Z2426 79),Z3574⟩,⟨(R u79 Z555 79),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 (R u85 Z2742 85) 101),Z3826⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),(R u57 Z2926 57),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4064 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1166 85),Z2168,Z3322⟩,⟨⟨Z466,(R Z4151 u60 60),Z466,Z466⟩,Z1384,(R Z2484 u108 108),Z3632⟩,⟨(R (R Z615 u92 92) u108 108),(R u101 (R u65 Z1698 65) 101),Z2795,Z3875⟩,⟨Z932,(R u101 Z1941 101),(R u121 Z2974 121),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z175,Z4083,Z175,Z175⟩,Z1216,(R u37 Z2296 37),Z3427⟩,⟨⟨Z500,(R Z4167 u127 127),Z500,Z500⟩,Z1527,(R Z2562 u58 58),Z3707⟩,⟨(R u79 Z760 79),Z1758,Z2851,Z3901⟩,⟨Z983,(R u101 Z2000 101),(R u57 Z3111 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4033 u20 20) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u100 Z2054 100),Z3207⟩,⟨⟨(R u79 Z331 79),Z4119,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1274 121),Z2387,Z3522⟩,⟨(R u79 Z539 79),(R u79 Z1582 79),Z2639,Z3764⟩,⟨(R u79 Z809 79),(R (R u100 Z1867 100) u116 116),Z2895,Z3927⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4050,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),Z2117,Z3308⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1338 u92 92),(R (R Z2457 u44 44) u46 46),Z3579⟩,⟨Z565,Z1652,Z2764,Z3831⟩,⟨Z901,(R u37 Z1906 37),(R u121 Z2931 121),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),Z2188,Z3328⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,(R (R Z1392 u92 92) u123 123),Z2488,Z3649⟩,⟨(R (R Z640 u5 5) u15 15),Z1729,Z2803,Z3879⟩,⟨Z956,(R u37 Z1961 37),(R u121 Z2978 121),Z3984⟩⟩,⟨⟨⟨Z179,Z4087,Z179,Z179⟩,Z1221,(R u101 Z2317 101),Z3437⟩,⟨(R Z507 u78 78),Z1539,(R Z2567 u58 58),Z3713⟩,⟨(R u79 Z773 79),Z1785,Z2859,Z3907⟩,⟨Z1018,Z2020,(R u121 Z3137 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4037,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1082 21),Z2061,Z3231⟩,⟨⟨(R u79 Z346 79),(R Z4123 u127 127),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1296,Z2399,Z3550⟩,⟨(R u79 Z544 79),(R u79 Z1591 79),(R (R Z2645 u116 116) u123 123),Z3783⟩,⟨(R u79 Z813 79),(R u37 Z1873 37),(R Z2906 u116 116),Z3932⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),(R Z3312 u127 127)⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1352,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3613⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1657 u92 92),Z2768,Z3837⟩,⟨Z921,(R u37 Z1915 37),(R u121 Z2939 121),(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z139,Z4073,Z139,Z139⟩,Z1191,(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨⟨Z476,Z4159,Z476,Z476⟩,(R u21 Z1462 21),Z2541,Z3665⟩,⟨(R u79 Z660 79),(R Z1735 u36 36),Z2813,Z3883⟩,⟨Z967,(R u37 Z1972 37),(R u121 Z2982 121),Z3992⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4096,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1226,Z2361,Z3449⟩,⟨(R Z511 u78 78),(R Z1550 u78 78),(R Z2591 u116 116),Z3719⟩,⟨Z788,(R u100 Z1797 100),Z2869,Z3911⟩,⟨(R Z1038 u116 116),(R Z2033 u36 36),Z3158,(R Z4019 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4025 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),Z2045,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z188,(R Z4101 u127 127),Z188,Z188⟩,(R u57 Z1242 57),(R Z2378 u78 78),Z3473⟩,⟨Z521,Z1560,Z2601,Z3756⟩,⟨Z793,Z1808,(R Z2881 u64 64),(R Z3918 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),(R u57 Z2076 57),Z3301⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,(R (R Z1313 u30 30) u58 58),(R u79 Z2415 79),Z3569⟩,⟨(R u79 Z550 79),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 (R u21 Z2719 21) 37),Z3791⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R u57 Z2923 57),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4061,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R Z2165 u108 108),Z3318⟩,⟨⟨Z462,Z4146,Z462,Z462⟩,(R (R Z1366 u28 28) u59 59),Z2481,Z3618⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1677 1) 37),Z2792,Z3868⟩,⟨Z927,(R u101 Z1937 101),(R u121 Z2944 121),(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z172,(R Z4078 u127 127),Z172,Z172⟩,Z1213,(R (R Z2220 u108 108) u123 123),Z3378⟩,⟨⟨Z489,(R Z4164 u127 127),Z489,Z489⟩,(R u85 Z1482 85),Z2554,Z3690⟩,⟨(R u79 Z751 79),(R u100 Z1753 100),Z2838,(R Z3896 u78 78)⟩,⟨Z972,(R u101 Z1996 101),(R (R (R (R Z3103 u92 92) u108 108) u116 116) u123 123),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1065 85),(R u100 Z2050 100),Z3204⟩,⟨⟨(R Z270 u5 5),Z4116,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1265 121),Z2382,Z3501⟩,⟨(R Z533 u15 15),(R Z1574 u15 15),(R Z2618 u59 59),Z3761⟩,⟨Z797,(R u100 Z1851 100),Z2887,Z3924⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4047 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u121 Z2100 121),Z3305⟩,⟨⟨Z405,(R Z4132 u127 127),Z405,Z405⟩,(R Z1335 u92 92),(R Z2429 u127 127),Z3575⟩,⟨(R u79 Z556 79),Z1641,(R u101 (R u85 Z2745 85) 101),Z3827⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u57 Z2927 57),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4065,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R Z2169 u108 108),Z3323⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,(R (R Z1389 u92 92) u123 123),Z2485,Z3642⟩,⟨(R (R Z616 u92 92) u108 108),(R u101 (R u65 Z1703 65) 101),Z2796,Z3876⟩,⟨Z934,Z1958,(R u121 Z2975 121),(R (R Z3960 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4084,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1217,(R u101 Z2304 101),Z3432⟩,⟨Z501,Z1530,(R Z2563 u58 58),Z3708⟩,⟨(R u79 Z768 79),Z1763,(R Z2853 u127 127),Z3902⟩,⟨Z984,Z2009,(R u57 Z3112 57),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),(R u100 Z2055 100),Z3208⟩,⟨⟨(R u79 Z334 79),Z4120,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1277 121),Z2388,Z3524⟩,⟨Z541,Z1584,(R (R Z2641 u116 116) u123 123),Z3776⟩,⟨(R u79 Z810 79),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2899,Z3929⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4051,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,Z2126,Z3309⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1339,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3596⟩,⟨Z566,(R Z1653 u92 92),Z2765,Z3832⟩,⟨Z903,(R u37 Z1909 37),(R u121 Z2932 121),(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1180,(R (R Z2191 u44 44) u59 59),Z3331⟩,⟨⟨Z473,(R Z4156 u60 60),Z473,Z473⟩,(R Z1393 u123 123),(R u57 Z2490 57),Z3651⟩,⟨(R (R Z644 u5 5) u15 15),Z1730,Z2806,Z3880⟩,⟨(R Z957 u20 20),(R u37 Z1969 37),(R u121 Z2979 121),Z3986⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4088,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1222,Z2325,Z3439⟩,⟨(R Z508 u78 78),Z1541,(R Z2588 u116 116),Z3715⟩,⟨(R u79 Z775 79),(R Z1787 u36 36),Z2862,Z3908⟩,⟨Z1027,Z2025,(R u121 Z3138 121),(R Z4016 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),Z2064,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z365,Z4124,Z365,Z365⟩,(R (R Z1309 u28 28) u30 30),(R Z2406 u15 15),Z3563⟩,⟨(R u79 Z545 79),(R u79 Z1596 79),(R Z2646 u123 123),Z3784⟩,⟨Z821,(R u37 Z1875 37),(R Z2907 u116 116),Z3933⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,(R u21 Z1140 21),(R (R Z2142 u46 46) u58 58),(R Z3313 u127 127)⟩,⟨⟨(R u65 Z447 65),(R Z4140 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1358,Z2469,Z3614⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1658 u92 92),Z2770,Z3841⟩,⟨Z922,(R u101 Z1932 101),(R u121 Z2940 121),(R Z3952 u78 78)⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,Z1196,(R Z2196 u59 59),Z3341⟩,⟨⟨Z477,(R Z4160 u127 127),Z477,Z477⟩,(R u21 Z1467 21),Z2542,Z3666⟩,⟨(R Z693 u46 46),(R u100 Z1749 100),Z2814,Z3884⟩,⟨Z968,(R u101 Z1985 101),(R (R (R Z3099 u108 108) u116 116) u123 123),Z3995⟩⟩,⟨⟨⟨Z184,(R Z4097 u60 60),Z184,Z184⟩,Z1227,Z2366,Z3454⟩,⟨Z512,Z1553,Z2592,Z3721⟩,⟨Z789,(R u100 Z1798 100),Z2872,Z3914⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z2034 u36 36),(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z4020 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4026 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,Z3198⟩,⟨⟨Z258,(R Z4102 u127 127),Z258,Z258⟩,(R u57 Z1245 57),(R Z2379 u78 78),Z3488⟩,⟨Z522,Z1562,Z2613,Z3758⟩,⟨Z794,Z1811,(R Z2883 u64 64),Z3921⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),(R u57 Z2080 57),Z3302⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u79 Z2417 79),Z3570⟩,⟨(R u79 Z551 79),(R (R Z1630 u30 30) u64 64),(R u37 (R u21 Z2720 21) 37),Z3792⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),(R u57 Z2924 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4062 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R Z2166 u108 108),Z3319⟩,⟨⟨Z463,(R Z4147 u127 127),Z463,Z463⟩,(R Z1367 u59 59),(R Z2482 u108 108),Z3619⟩,⟨(R Z613 u108 108),(R u37 (R u1 Z1678 1) 37),Z2793,Z3873⟩,⟨Z929,(R u101 Z1939 101),(R (R u121 Z2945 121) u123 123),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,Z1214,(R (R Z2221 u108 108) u123 123),Z3380⟩,⟨⟨Z495,(R Z4165 u60 60),Z495,Z495⟩,(R u85 Z1488 85),Z2557,Z3691⟩,⟨(R u79 Z753 79),(R u100 Z1754 100),Z2839,Z3899⟩,⟨Z980,(R u101 Z1997 101),(R (R (R Z3104 u92 92) u108 108) u116 116),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4031 u20 20) u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),Z2051,Z3205⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4117,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u121 Z1268 121),Z2383,Z3505⟩,⟨(R Z534 u15 15),(R Z1579 u15 15),(R Z2619 u59 59),Z3762⟩,⟨(R Z798 u15 15),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2893,Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R u121 Z2102 121),Z3306⟩,⟨⟨(R u1 Z408 1),Z4133,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1336 u92 92),Z2435,Z3577⟩,⟨(R u79 Z557 79),Z1647,(R u101 (R u85 Z2746 85) 101),Z3829⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2170,Z3325⟩,⟨⟨Z470,(R Z4153 u127 127),Z470,Z470⟩,(R (R Z1390 u92 92) u123 123),(R Z2486 u108 108),Z3644⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 (R u65 Z1704 65) 101),Z2797,Z3877⟩,⟨Z936,(R u37 Z1959 37),(R u121 Z2976 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4085,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1219,(R u101 Z2310 101),Z3433⟩,⟨Z505,Z1533,(R Z2565 u58 58),Z3710⟩,⟨(R u79 Z771 79),Z1765,(R Z2856 u127 127),Z3903⟩,⟨Z985,Z2011,(R u57 Z3117 57),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4035,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1079 21),(R u100 Z2056 100),Z3209⟩,⟨⟨(R u79 Z335 79),(R Z4121 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1280 121),Z2390,Z3525⟩,⟨Z542,(R u79 Z1585 79),(R (R Z2642 u116 116) u123 123),Z3778⟩,⟨(R u79 Z811 79),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2900,Z3930⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3310⟩,⟨⟨(R u65 Z440 65),Z4137,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1340 u92 92),(R (R Z2459 u46 46) u64 64),Z3610⟩,⟨(R Z586 u28 28),(R Z1654 u92 92),Z2766,Z3833⟩,⟨(R Z906 u20 20),(R u37 Z1911 37),(R u121 Z2933 121),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R (R Z2193 u44 44) u59 59),Z3333⟩,⟨⟨Z474,(R Z4157 u60 60),Z474,Z474⟩,Z1447,(R u121 Z2516 121),Z3661⟩,⟨(R u79 Z656 79),Z1732,Z2811,Z3881⟩,⟨(R Z959 u20 20),(R u37 Z1970 37),(R u121 Z2980 121),Z3988⟩⟩,⟨⟨⟨Z181,Z4090,Z181,Z181⟩,Z1223,Z2356,Z3445⟩,⟨Z509,Z1544,(R Z2589 u116 116),Z3716⟩,⟨(R u79 Z776 79),(R Z1788 u36 36),Z2863,Z3909⟩,⟨(R Z1036 u92 92),Z2027,(R u121 Z3150 121),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1086 21),(R u57 Z2067 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z366,Z4125,Z366,Z366⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2409,Z3564⟩,⟨Z546,Z1606,Z2648,Z3786⟩,⟨Z822,(R u37 Z1879 37),(R Z2908 u116 116),Z3934⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4057,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3314 u127 127)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R (R Z1363 u28 28) u59 59),Z2471,Z3615⟩,⟨(R (R Z590 u28 28) u44 44),Z1659,Z2771,Z3854⟩,⟨Z923,(R u101 Z1933 101),(R u121 Z2941 121),(R Z3953 u78 78)⟩⟩,⟨⟨⟨Z146,Z4075,Z146,Z146⟩,Z1197,Z2211,Z3351⟩,⟨⟨Z478,(R Z4161 u127 127),Z478,Z478⟩,(R Z1470 u30 30),Z2545,Z3668⟩,⟨(R (R Z694 u30 30) u46 46),(R u100 Z1750 100),Z2815,Z3885⟩,⟨Z969,(R u101 Z1986 101),(R (R (R Z3100 u92 92) u116 116) u123 123),Z3996⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4098 u60 60),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1232,Z2367,Z3456⟩,⟨Z515,Z1554,(R Z2593 u116 116),Z3722⟩,⟨Z790,(R u100 Z1799 100),Z2875,(R Z3915 u60 60)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u100 Z2042 100),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4021 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
