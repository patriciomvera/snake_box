import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2722677 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106115557187765) (lf 208915397312572) (lf 141838207991812)) (node (lf 86321931657349) (lf 15906513101) (lf 3178833) (lf 86321931657349)) (node (lf 35736342732817) (lf 53332555817045) (lf 131953610063926) (lf 35736342732817)) (node (lf 11879702695) (lf 7315693645) (lf 11879702695) (lf 11879702695))) (node (node (lf 2617319431) (lf 11806208975238779502624) (lf 3449251) (lf 2617319431)) (node (lf 5838675991) (lf 53331750412305) (lf 3514795) (lf 5838675991)) (node (lf 12148056197) (lf 1008927827197264028) (lf 1867876) (lf 12148056197)) (node (lf 16174686353) (lf 141303419363505) (lf 16174686353) (lf 16174686353))) (node (node (lf 10268778631) (lf 15369674949) (lf 3162411) (lf 10268778631)) (node (lf 118209782145159) (lf 14698586323) (lf 3441009) (lf 118209782145159)) (node (lf 11879637157) (lf 141302345490653) (lf 11879637157) (lf 11879637157)) (node (lf 1387141674136010772) (lf 2023669) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 46730922074131) (lf 114362498449544) (lf 3375425) (lf 46730922074131)) (node (lf 1286173) (lf 1761367) (lf 3539325) (lf 1286173)) (node (lf 4094009381) (lf 1099004218327990436) (lf 4094009381) (lf 4094009381)) (node (lf 8254890043) (lf 16443416757) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 9798992004) (lf 103915996946589) (lf 17248952513) (lf 9798992004)) (node (lf 117108257235077) (lf 1695823) (lf 3424597) (lf 117108257235077)) (node (lf 53330676293657) (lf 6510321749) (lf 131954281152576) (lf 53330676293657)) (node (lf 1450033) (lf 131957301805228) (lf 1450033) (lf 1450033))) (node (node (lf 4765048839) (lf 141300197744801) (lf 3178761) (lf 4765048839)) (node (lf 3691175955) (lf 12396716465226540220432) (lf 3424613) (lf 3691175955)) (node (lf 1026919682631049348) (lf 6510338135) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 3959857203) (lf 141303419117745) (lf 3959857203) (lf 3959857203))) (node (node (lf 1122437) (lf 1026937276964839556) (lf 3375413) (lf 1122437)) (node (lf 10330320810210796666888) (lf 1744981) (lf 3359091) (lf 10330320810210796666888)) (node (lf 11812520100) (lf 141302345375905) (lf 11812520100) (lf 11812520100)) (node (lf 1098977826827436180) (lf 2056439) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 29138736029701) (lf 13960249480) (lf 3522881) (lf 29138736029701)) (node (lf 2214830097) (lf 1540282755446259734) (lf 123154966773776) (lf 2214830097)) (node (lf 11879686309) (lf 13208364209916567371846) (lf 11879686309) (lf 11879686309)) (node (lf 4362575931) (lf 16577781975) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 2483200005) (lf 4362592311) (lf 3187075) (lf 2483200005)) (node (lf 117110136348821) (lf 6375989319) (lf 3359063) (lf 117110136348821)) (node (lf 106113677861009) (lf 6510321693) (lf 1736788) (lf 106113677861009)) (node (lf 62126769446957) (lf 62129856700463) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 11208351879) (lf 141300197630113) (lf 3375385) (lf 11208351879)) (node (lf 5838921751) (lf 16174948557) (lf 3359079) (lf 5838921751)) (node (lf 1324087980348203014) (lf 123710025162959) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12282405043) (lf 1153054011731607728) (lf 12282405043) (lf 12282405043))) (node (node (lf 1253513) (lf 1468229558850871302) (lf 3506485) (lf 1253513)) (node (lf 1261025489527668744) (lf 1531270608053633044) (lf 3187075) (lf 1261025489527668744)) (node (lf 11812503688) (lf 59930162274341) (lf 11812503688) (lf 11812503688)) (node (lf 1396149973036711958) (lf 1859795) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 46732801122309) (lf 14631420108) (lf 3342661) (lf 46732801122309)) (node (lf 4362346521) (lf 1108007568553951382) (lf 123155772080156) (lf 4362346521)) (node (lf 15906218149) (lf 1108016365720846534) (lf 15906218149) (lf 15906218149)) (node (lf 35738221977629) (lf 17181884660) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 13221568645) (lf 106115691372719) (lf 3293443) (lf 13221568645)) (node (lf 1677910035) (lf 16040730831) (lf 3318163) (lf 1677910035)) (node (lf 1351717) (lf 121510733455517) (lf 131955757547606) (lf 1351717)) (node (lf 16174686383) (lf 1974385) (lf 16174686383) (lf 16174686383))) (node (node (lf 1122313) (lf 1459212463857246212) (lf 3522841) (lf 1122313)) (node (lf 100615582834823) (lf 5839167571) (lf 3539303) (lf 100615582834823)) (node (lf 12282290311) (lf 1585320401457348640) (lf 12282290311) (lf 12282290311)) (node (lf 1387141674136125476) (lf 811091) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 12013723795) (lf 15503909063) (lf 3506487) (lf 12013723795)) (node (lf 87971199107208) (lf 990909030104334484) (lf 3416479) (lf 87971199107208)) (node (lf 12483674284) (lf 13134568224772871192612) (lf 12483674284) (lf 12483674284)) (node (lf 1107989974220161190) (lf 2007253) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 117108257235091) (lf 6241755205) (lf 3195211) (lf 117108257235091)) (node (lf 6510092321) (lf 6376087635) (lf 117659958689846) (lf 6510092321)) (node (lf 7449485359) (lf 1941613) (lf 7449485359) (lf 7449485359)) (node (lf 4094074925) (lf 1007707) (lf 4094074925) (lf 4094074925))))) (node (node (node (node (lf 1106053) (lf 103916399665309) (lf 1711434935858593852) (lf 1106053)) (node (lf 99516339658901) (lf 14832738501) (lf 3211601) (lf 99516339658901)) (node (lf 53328528777233) (lf 6510321755) (lf 1490998) (lf 53328528777233)) (node (lf 12819243183) (lf 7315693613) (lf 12819243183) (lf 12819243183))) (node (node (lf 4764803079) (lf 1441187619047604256) (lf 3514795) (lf 4764803079)) (node (lf 30238247673863) (lf 62128917192781) (lf 3539297) (lf 30238247673863)) (node (lf 15369412773) (lf 1826911) (lf 1884262) (lf 15369412773)) (node (lf 8855301943827497320592) (lf 132507191877809) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 1122439) (lf 14295801989) (lf 3244331) (lf 1122439)) (node (lf 963870385950048390) (lf 14295916691) (lf 3457393) (lf 963870385950048390)) (node (lf 11208532105) (lf 141302345490641) (lf 11208532105) (lf 11208532105)) (node (lf 846776247694688404) (lf 2007267) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 46732801122323) (lf 114362498449544) (lf 3408193) (lf 46732801122323)) (node (lf 85837127663781805736230924) (lf 1540282755446358086) (lf 3383707) (lf 85837127663781805736230924)) (node (lf 3020201997) (lf 1099008066820014244) (lf 3020201997) (lf 3020201997)) (node (lf 12819341499) (lf 2023655) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 1409359877) (lf 864795044787617948) (lf 17248821441) (lf 1409359877)) (node (lf 117110136316053) (lf 5436465223) (lf 3473749) (lf 117110136316053)) (node (lf 106113677893785) (lf 53332555767837) (lf 1572928) (lf 106113677893785)) (node (lf 35737416622097) (lf 130307430383788) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 10134560903) (lf 106115557105825) (lf 3227913) (lf 10134560903)) (node (lf 47832446984211) (lf 15101206735) (lf 3457381) (lf 47832446984211)) (node (lf 1368103) (lf 6376087639) (lf 1368103) (lf 1368103)) (node (lf 3557187603) (lf 1153054011731837136) (lf 3557187603) (lf 3557187603))) (node (node (lf 10268844169) (lf 1630279) (lf 3391797) (lf 10268844169)) (node (lf 1261025489527685140) (lf 51132995510293) (lf 3424627) (lf 1261025489527685140)) (node (lf 96768164659336) (lf 1153045214564942032) (lf 96768164659336) (lf 96768164659336)) (node (lf 1098981675319459988) (lf 2023651) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 46730922074117) (lf 181425459019852) (lf 3547567) (lf 46730922074117)) (node (lf 4362346525) (lf 135804653068487) (lf 1179664) (lf 4362346525)) (node (lf 12685025453) (lf 13208364209916567371814) (lf 12685025453) (lf 12685025453)) (node (lf 4094124085) (lf 16577781943) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 4630683653) (lf 4362592303) (lf 3195139) (lf 4630683653)) (node (lf 117110136283269) (lf 7449731143) (lf 3473751) (lf 117110136283269)) (node (lf 123705863905425) (lf 6241820749) (lf 123159664394326) (lf 123705863905425)) (node (lf 62126769446929) (lf 1648379043718479918) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 11208417415) (lf 1613893) (lf 3408153) (lf 11208417415)) (node (lf 47832446984199) (lf 16175079633) (lf 3408231) (lf 47832446984199)) (node (lf 12282355879) (lf 1843297) (lf 12282355879) (lf 12282355879)) (node (lf 12550840499) (lf 1007715) (lf 12550840499) (lf 12550840499))) (node (node (lf 9887797121270329483268) (lf 14430101703) (lf 3522869) (lf 9887797121270329483268)) (node (lf 720660063086346376) (lf 12544200348022960848916) (lf 3219847) (lf 720660063086346376)) (node (lf 163831125229612) (lf 13134568226422340206660) (lf 163831125229612) (lf 163831125229612)) (node (lf 1396146124410372118) (lf 1859763) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 83418980732527781374738436) (lf 5436448837) (lf 3227975) (lf 83418980732527781374738436)) (node (lf 6509830169) (lf 1108003719927611542) (lf 1277980) (lf 6509830169)) (node (lf 15906349229) (lf 1108016365720846502) (lf 15906349229) (lf 15906349229)) (node (lf 4362575925) (lf 2015476) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 11074183301) (lf 1581121) (lf 3326211) (lf 11074183301)) (node (lf 30238247673875) (lf 16040714439) (lf 3375457) (lf 30238247673875)) (node (lf 55528894341157) (lf 123709890928845) (lf 1753174) (lf 55528894341157)) (node (lf 12953460909) (lf 13577312605488510992464) (lf 12953460909) (lf 12953460909))) (node (node (lf 13745036271623) (lf 1459221259950268420) (lf 3522845) (lf 13745036271623)) (node (lf 118207768879239) (lf 5704933395) (lf 3178861) (lf 118207768879239)) (node (lf 15503646887) (lf 12986944728738600452128) (lf 15503646887) (lf 15503646887)) (node (lf 1387141674136125460) (lf 811059) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 7748434236364146507923) (lf 14430036103) (lf 3522871) (lf 7748434236364146507923)) (node (lf 87971199090824) (lf 1098999269653364884) (lf 3441021) (lf 87971199090824)) (node (lf 3288703013) (lf 1099008066820260036) (lf 3288703013) (lf 3288703013)) (node (lf 1107989974220161174) (lf 2007221) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 99516339626131) (lf 7315497029) (lf 3244363) (lf 99516339626131)) (node (lf 18143888220177) (lf 14967087323) (lf 123157516910646) (lf 18143888220177)) (node (lf 4228243495) (lf 7584194661) (lf 4228243495) (lf 4228243495)) (node (lf 4094074909) (lf 1007675) (lf 4094074909) (lf 4094074909))))) (node (node (node (node (lf 1204357) (lf 106115557138605) (lf 208914457788476) (lf 1204357)) (node (lf 117108525703317) (lf 15906480325) (lf 3375445) (lf 117108525703317)) (node (lf 35736342700049) (lf 6241869909) (lf 123158187999296) (lf 35736342700049)) (node (lf 16040452263) (lf 13429734148748914294828) (lf 16040452263) (lf 16040452263))) (node (node (lf 2617434119) (lf 1441187618913386528) (lf 3547567) (lf 2617434119)) (node (lf 47830433718279) (lf 53331750395921) (lf 3375461) (lf 47830433718279)) (node (lf 15369281669) (lf 53332690034775) (lf 1966192) (lf 15369281669)) (node (lf 1466419) (lf 141303419347153) (lf 1466419) (lf 1466419))) (node (node (lf 10268778629) (lf 125908377247941) (lf 3309867) (lf 10268778629)) (node (lf 1253401) (lf 14698602707) (lf 3482023) (lf 1253401)) (node (lf 11879620745) (lf 141302345490593) (lf 11879620745) (lf 11879620745)) (node (lf 1098981675319574692) (lf 2007251) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 29139004497941) (lf 13289160840) (lf 3440961) (lf 29139004497941)) (node (lf 121508719763613) (lf 1540282755446358038) (lf 85771570872336) (lf 121508719763613)) (node (lf 7315234853) (lf 1892455) (lf 7315234853) (lf 7315234853)) (node (lf 9224227824150620029082) (lf 2023639) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 4630585349) (lf 35738356244535) (lf 141303352131776) (lf 4630585349)) (node (lf 99516339626117) (lf 6376005711) (lf 3490133) (lf 99516339626117)) (node (lf 123705863938201) (lf 6510321741) (lf 123159530176596) (lf 123705863938201)) (node (lf 62126769446959) (lf 62129856897103) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11208302727) (lf 141300197728433) (lf 3326221) (lf 11208302727)) (node (lf 3691175943) (lf 16174948559) (lf 3506533) (lf 3691175943)) (node (lf 56628540203047) (lf 6376054863) (lf 56628540203047) (lf 56628540203047)) (node (lf 3959873587) (lf 1153054011731837104) (lf 3959873587) (lf 3959873587))) (node (node (lf 10268844169) (lf 56630687948871) (lf 3424565) (lf 10268844169)) (node (lf 1261021641035644936) (lf 1531274456545771588) (lf 3252619) (lf 1261021641035644936)) (node (lf 11141415048) (lf 6913040483) (lf 11141415048) (lf 11141415048)) (node (lf 1499191) (lf 2023635) (lf 1499191) (lf 1499191))) (node (node (lf 46732801155093) (lf 1695949) (lf 3178821) (lf 46732801155093)) (node (lf 6509830173) (lf 1108007568553951430) (lf 131951596797976) (lf 6509830173)) (node (lf 15906250925) (lf 13208337187768711561254) (lf 15906250925) (lf 15906250925)) (node (lf 4094124061) (lf 16577650871) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 10000343173) (lf 4228341815) (lf 3227907) (lf 10000343173)) (node (lf 6641530511650192507012) (lf 7449862223) (lf 3490135) (lf 6641530511650192507012)) (node (lf 123708011454617) (lf 6241820701) (lf 125358687682646) (lf 123708011454617)) (node (lf 12953460911) (lf 132507191861423) (lf 12953460911) (lf 12953460911))) (node (node (lf 13355901063) (lf 55531042086981) (lf 3424537) (lf 13355901063)) (node (lf 100615582834835) (lf 15101206673) (lf 3424615) (lf 100615582834835)) (node (lf 11745419399) (lf 53332690051153) (lf 11745419399) (lf 11745419399)) (node (lf 12148170899) (lf 1007699) (lf 12148170899) (lf 12148170899))) (node (node (lf 7674638256168252850312) (lf 15503843527) (lf 3359031) (lf 7674638256168252850312)) (node (lf 87971199107220) (lf 1531274456545656852) (lf 3375485) (lf 87971199107220)) (node (lf 1433773) (lf 13134568226422340206628) (lf 1433773) (lf 1433773)) (node (lf 1396149973036613654) (lf 1728691) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 86321931657363) (lf 6241787981) (lf 3342663) (lf 86321931657363)) (node (lf 4362346513) (lf 1108007568553853078) (lf 1474612) (lf 4362346513)) (node (lf 3288719399) (lf 1108012517094375590) (lf 3288719399) (lf 3288719399)) (node (lf 4362575917) (lf 2097398) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 13221666949) (lf 11806208975238779502624) (lf 3350935) (lf 13221666949)) (node (lf 47830433718291) (lf 1712209) (lf 3408225) (lf 47830433718291)) (node (lf 55528894275589) (lf 123709890928797) (lf 131956428636256) (lf 55528894275589)) (node (lf 16174686381) (lf 13577312605488510992432) (lf 16174686381) (lf 16174686381))) (node (node (lf 1188959098322862084) (lf 14295867589) (lf 3211559) (lf 1188959098322862084)) (node (lf 118209782161559) (lf 6107619411) (lf 3211631) (lf 118209782161559)) (node (lf 15503515783) (lf 1585320401457250336) (lf 15503515783) (lf 15503515783)) (node (lf 1387137825643986964) (lf 679987) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 1220629) (lf 1035945575865442438) (lf 3178813) (lf 1220629)) (node (lf 119857237680274) (lf 1098995421161226388) (lf 3473789) (lf 119857237680274)) (node (lf 4094042157) (lf 1099008066820260004) (lf 4094042157) (lf 4094042157)) (node (lf 1107986125593821334) (lf 16443547861) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 117108525670547) (lf 14027432133) (lf 3293515) (lf 117108525670547)) (node (lf 35736342732825) (lf 14832853147) (lf 125356540198966) (lf 35736342732825)) (node (lf 7449468967) (lf 7584194637) (lf 7449468967) (lf 7449468967)) (node (lf 4094009373) (lf 208915397443676) (lf 4094009373) (lf 4094009373))))) (node (node (node (node (lf 1204359) (lf 106115557138589) (lf 17248952545) (lf 1204359)) (node (lf 99516071190661) (lf 15906611405) (lf 3391829) (lf 99516071190661)) (node (lf 53328528744465) (lf 51133398294557) (lf 125357211287616) (lf 53328528744465)) (node (lf 16040583343) (lf 132507057823949) (lf 16040583343) (lf 16040583343))) (node (node (lf 4764917767) (lf 141300197744817) (lf 3383707) (lf 4764917767)) (node (lf 47832447000599) (lf 62128917192721) (lf 3391845) (lf 47832447000599)) (node (lf 125906229436549) (lf 53332690001999) (lf 125906229436549) (lf 125906229436549)) (node (lf 3691421747) (lf 141303419347121) (lf 3691421747) (lf 3691421747))) (node (node (lf 10268778629) (lf 125908377182341) (lf 3326251) (lf 10268778629)) (node (lf 10330320810210796666888) (lf 14430134419) (lf 3539313) (lf 10330320810210796666888)) (node (lf 96768164659336) (lf 141302345474209) (lf 96768164659336) (lf 96768164659336)) (node (lf 1098981675319574676) (lf 2007219) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 46731190542357) (lf 13960265864) (lf 3506497) (lf 46731190542357)) (node (lf 1318945) (lf 1540278906820018198) (lf 100065222246416) (lf 1318945)) (node (lf 7315365933) (lf 57731273252903) (lf 7315365933) (lf 7315365933)) (node (lf 1548349) (lf 2023607) (lf 1548349) (lf 1548349)))) (node (node (node (lf 2483134469) (lf 35738356211759) (lf 3162371) (lf 2483134469)) (node (lf 117108525670533) (lf 7449747535) (lf 3539285) (lf 117108525670533)) (node (lf 123705863938193) (lf 53332555702301) (lf 131955623329876) (lf 123705863938193)) (node (lf 35737416605713) (lf 62129856897071) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 13355786375) (lf 141300197728417) (lf 3178773) (lf 13355786375)) (node (lf 5838659591) (lf 15101206733) (lf 3539301) (lf 5838659591)) (node (lf 56628540137479) (lf 123710025195735) (lf 56628540137479) (lf 56628540137479)) (node (lf 3691405331) (lf 1085498367919390896) (lf 3691405331) (lf 3691405331))) (node (node (lf 1187977) (lf 56630687883271) (lf 3473717) (lf 1187977)) (node (lf 1261025489527685128) (lf 1531274456545771540) (lf 3449251) (lf 1261025489527685128)) (node (lf 11812520072) (lf 1876069) (lf 11812520072) (lf 11812520072)) (node (lf 1396149973036711974) (lf 2023603) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 46732801187861) (lf 1794255) (lf 3227973) (lf 46732801187861)) (node (lf 2214797329) (lf 999917328870719638) (lf 1245208) (lf 2214797329)) (node (lf 12684992677) (lf 13208364209366475784230) (lf 12684992677) (lf 12684992677)) (node (lf 35738221977645) (lf 17181884660) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 11074084997) (lf 4228309039) (lf 3252619) (lf 11074084997)) (node (lf 1237015) (lf 14027448519) (lf 3539287) (lf 1237015)) (node (lf 1008911880453062800) (lf 123709890978005) (lf 126458199326806) (lf 1008911880453062800)) (node (lf 11879702673) (lf 131957436039342) (lf 11879702673) (lf 11879702673))) (node (node (lf 13356032135) (lf 55531042021381) (lf 3490073) (lf 13356032135)) (node (lf 118207768879251) (lf 8855446076609906966672) (lf 3457383) (lf 118207768879251)) (node (lf 15503581351) (lf 1585320401457348688) (lf 15503581351) (lf 15503581351)) (node (lf 1482805) (lf 1007667) (lf 1482805) (lf 1482805))) (node (node (lf 10134659219) (lf 13893165191) (lf 3408183) (lf 10134659219)) (node (lf 84122707067016) (lf 1098999269653364932) (lf 3391869) (lf 84122707067016)) (node (lf 1532079) (lf 13134550210374361710628) (lf 1532079) (lf 1532079)) (node (lf 855784546461073558) (lf 2007269) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 99516071190675) (lf 7315529805) (lf 3162443) (lf 99516071190675)) (node (lf 6509830161) (lf 6376104027) (lf 105565330604086) (lf 6509830161)) (node (lf 4228259887) (lf 62129454243941) (lf 4228259887) (lf 4228259887)) (node (lf 4362575901) (lf 2097396) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 13221798021) (lf 1441187619047702560) (lf 3416479) (lf 13221798021)) (node (lf 3691192343) (lf 62128917192783) (lf 3490145) (lf 3691192343)) (node (lf 12148121765) (lf 121510330736797) (lf 1835104) (lf 12148121765)) (node (lf 12953460881) (lf 13577312604388730732592) (lf 12953460881) (lf 12953460881))) (node (node (lf 10268778631) (lf 15369609413) (lf 3227943) (lf 10268778631)) (node (lf 118209782145171) (lf 14430150867) (lf 3408241) (lf 118209782145171)) (node (lf 1035927981531652230) (lf 1585320401323032608) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11363464594523139899412) (lf 1666398938913718322) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 29138736029715) (lf 13960265924) (lf 3350935) (lf 29138736029715)) (node (lf 119859250954395) (lf 1098999269653250196) (lf 3506557) (lf 119859250954395)) (node (lf 7315267629) (lf 1062975421309026468) (lf 7315267629) (lf 7315267629)) (node (lf 1107989974220062870) (lf 16443547829) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 117110136283283) (lf 14832771277) (lf 3342667) (lf 117110136283283)) (node (lf 53328528777241) (lf 1810525) (lf 126456051843126) (lf 53328528777241)) (node (lf 7449600047) (lf 7584194605) (lf 7449600047) (lf 7449600047)) (node (lf 95507501207548606221221916) (lf 208915397443644) (lf 95507501207548606221221916) (lf 95507501207548606221221916))))))
set_option maxRecDepth 65536 in
private def p2722677 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149e0758211043d 0x14a6126832705c5 0x75e0eb83cf03bd 0x70e0e183c70395) (w 0xb320e5c2b905c9 0x129a0efc3fd076a 0x14b625f852b89b2 0x10c4213849105d1)) (q (w 0x1b40dd452f819e 0x1242299c1a70a63 0x138c22a453589c6 0x74429bc43108ab) (w 0x135a29cc1a70196 0x14f624e853b89b2 0x150619c853f87fa 0xd7e1af83c306c5))) (q (q (w 0xd8e1e783d306e5 0x10c22a1c0a70195 0xef417245458a6a 0xb7c1e282d88a8f) (w 0x2c40d381d085b3 0x152615c82ce85bf 0xbbe17783cd05e9 0x71a17ac33104a6)) (q (w 0x90c16e454b8782 0x1940dd454d8126 0x15461a683688a9f 0x12122a9c08b05b5) (w 0xefa2aac49109c6 0x118a213c4270992 0xf041fa44c989b2 0xacc1a543f587ee)))) (q (q (q (w 0xfde271849a8697 0x11322abc3d907dd 0x126c19e4559899e 0x12dc26284928ab7) (w 0x12de22a84488927 0x12742aec4d9090d 0xfde1fb84908abf 0x121c20f849d067d)) (q (w 0x127e250849e8923 0xcea2b0c4c90895 0x964179433b893e 0x159626784888ac7) (w 0x154a2b3c23d05ad 0x1154230455387c2 0x15ae0cd81588ad3 0x146a2b6c23d05b1))) (q (q (w 0xf9c1f9456f87ca 0x13d404585108ae3 0x15d6296839e8ae7 0x9ac222849908f9) (w 0xf941f8457782a6 0x15e60da81c687e3 0x111a2bdc25b0011 0xb6a223c153083a)) (q (w 0xdc0a6457d857e 0x99413e82668aff 0x160626c844a84fb 0x12342c1c4a108a1) (w 0x12ac262848a8b0b 0x16261ab82d10b0f 0x12322c5c5610449 0x434069458d8942))))) (q (q (q (q (w 0x12c627184b08b1f 0x53a222c44502a5 0x47c0a844e3827a 0x6540a7419b8336) (w 0x6cc06181590066 0x36a02cc19b00b2 0x220cdc10b0106 0x140c05ac0b9016a)) (q (w 0x164e2b4821e8b23 0x136a2acc55909b5 0xc7c2b64595899e 0x132626484d68adb) (w 0x20406d4597843e 0xa1614283888b33 0xfca2cdc24106c1 0xf8c1f9459d87b2))) (q (q (w 0x10522d0c3d90b3f 0x422185a3899a 0xd840b883888b4b 0x168c23d45a786b6) (w 0xcda2d1c26b0002 0x14f4200453f8a7e 0x16ae0d381b88b53 0xd522d6c4cd08f5)) (q (w 0x69c0e745af8766 0x106e20e841a8b63 0xd840b683a70509 0xa16091835d02a2) (w 0x129c16683b906a5 0x125220ec41f090e 0x129e22c84958942 0xb3a2bcc07b0af1)))) (q (q (q (w 0xcfa2d9c30b00de 0xf5c1f745b58a7a 0x165e2cb840087df 0x6ec2dbc561043d) (w 0x16a62d483388b73 0xe2c1d8816d0755 0x13241ff43ab8756 0x16f60f982250b77)) (q (w 0x10e22dfc4a703a5 0x159426d4439884a 0x10041da82ce8b83 0x108c26d848d0b87) (w 0x108e22684510842 0x105620b84150001 0xef42108489059d 0x108c20081bb09b6))) (q (q (w 0xec4140838a882f 0x7cc20b43ad875a 0xf6c1f943b180da 0x11361eb83f28843) (w 0x116a244c1b10389 0xf8c210445b884a 0x10962128452891b 0x6ea2d2c5a502a5)) (q (w 0x171e1db85c58846 0xec61d881f300da 0xb3a221c44302a5 0x172e1fe85c98b82) (w 0x135416783b507f9 0xecc1a945cd890a 0x11ee23d826a8b9f 0x5622e8c20102b1)))))) (q (q (q (q (q (w 0x1012104c2090406 0xed420044c98992 0x107c24384d7059a 0x130e26284c2890f) (w 0x136622584d90865 0x10ca0b7c16f038d 0x103c00045d38aba 0x14d4224440f8822)) (q (w 0x150c2a282e68823 0xb9a2a2c2b9014e 0x174c06545bf8b7e 0xb3a2ebc2cf0bab) (w 0x133c21a45d98ba6 0x176e0658465086b 0x6ea2eec21103a9 0x146a2efc41f0896))) (q (q (w 0x91c1b045e18652 0x34603480d08bc7 0x10022d8c5930b61 0x135c2f2c1bb076e) (w 0x16c220fc41f0896 0x160c0dd444b83e6 0x160e06584d7886e 0xfde17483f70679)) (q (w 0x17922d8c24705b1 0x16fa2f3c4df08a2 0x12442d945e98162 0x17a2185c2b90616) (w 0x12460d3824b0256 0xdec28584090a49 0x7ec03785c48bd3 0x146c15c84908b8b)))) (q (q (q (w 0x12441ec85108923 0x6e2248c50304b2 0x4ec24845b78b6e 0xdfc0fc83fe8923) (w 0x1246248859e8bd7 0xb9a2f6c05101b5 0x3e419c44a7894e 0x124624884f48bdf)) (q (w 0x12422e8c2050ba1 0x6ea248c3e30842 0x8cc16c45f1896e 0x176e2ed82248be7) (w 0xd522e2c3150b89 0x12a40de85f58776 0x136c23584cf08a6 0xee41b4445389c2))) (q (q (w 0x19c18a85488bef 0x17ee18a82ce8bf3 0xbb22cac5950951 0xb3a162c2c5065e) (w 0x3222aac1cb0aaa 0x172420040c98bb2 0x176608c81c28b93 0x13022fec29b072d)) (q (w 0xdac25a839d099e 0x130601680d8896b 0xe0416985c10805 0x133c25442d3846a) (w 0x12a62c383528807 0xffa023c0470b31 0x1314255458786f6 0x13161f1844c8957))))) (q (q (q (q (w 0xb722ccc40707e9 0xf4c0e245c18116 0xf4c0e445ff8786 0xafc2e046018786) (w 0x106c00045c187c2 0x180e0ab820a8837 0x18161ef81270391 0x722303c34d06d5)) (q (w 0xc061416f82de 0x79c2ec4609800a 0x11a623584688bb3 0x17ea305c2b304cd) (w 0xae42aa460d80de 0x183e00c82dc8aab 0x13261bd84c90441 0x8ec13585ad08dd))) (q (q (w 0x6c40da80c28b5b 0x18461ed84888187 0x1672309c3e50aad 0xf3c2a5461587ca) (w 0x138e02184e28a97 0x178a2cdc3dd0b35 0x2c42ee45e387ba 0xb4e18982d28bbb)) (q (w 0x2142c3db0509 0x104c00044198832 0x54e22081528003 0x9aa209c47704d5) (w 0x11f4135444188f2 0x9ae23f826a88ef 0xefe26784cb077d 0x10ea21bc4a1086d)))) (q (q (q (w 0x13440a9443b88d6 0x104e268841282a7 0x1102000c4d30001 0x1334215444189a6) (w 0x10fe266843e8857 0x11ca235c4cd08dd 0x126420c446f899a 0x11ce24c84768833)) (q (w 0x162216c45f0859 0x15a410e40598362 0x169210ec21105be 0x9a20d5c1ab0352) (w 0x11de159845f8482 0x118a23cc52b06a9 0x7c418a8225083e 0x2c40e8447d80de))) (q (q (w 0xfac1ba447f8422 0x5a409444998276 0x4f609e84e3029a 0x15da250c1b50391) (w 0xd541ab815f04f6 0x133610885028997 0x72223fc1a708fd 0x7c410e44cf8242)) (q (w 0x69c2f882de843b 0x12ac1aa42df8422 0x11b6236823889a3 0x14ec1aa83b307f9) (w 0x174c16a44d38a56 0x105e2e3841685ab 0x9aa271c09b0829 0x7422b4c29f0546))))))) (q (q (q (q (q (q (w 0x26e04d81af835e 0x26603080990195 0x115416783bd03a1 0x32c21984310aba) (w 0x24416d45a5813e 0x28e05184e28b8f 0x7840a9845d03fd 0xdec18484d283c3)) (q (w 0x10140f083fc83ff 0x11761fd840083c3 0xf842a641ed83da 0xaa4209848089c7) (w 0x5760ae84048903 0x10761c082350839 0xdb222ec1e908b9 0x5d43034027804e))) (q (q (w 0xa541b4417982f2 0x9401342958522 0x9e1398238804b 0xdc22a6c34d06a5) (w 0x173c1ff45d384b2 0x7e00f80088b9f 0x32a0aec15f02b9 0xa0c190415f886e)) (q (w 0x30417945f185ba 0x87a060c3ed04b6 0xd4a30bc43508ca 0x116c25c46198b2a) (w 0xc440fb85968c37 0x16ee2dd821e8b2f 0x74230ec437018d 0x1886230861f88aa)))) (q (q (q (w 0x992311c3f907f9 0xada312c27d0492 0x97a13ec26704fa 0x97a00cc2670032) (w 0x79c20242b78492 0xce42af82ce8c4f 0x24410481c68abf 0x5e60bc82228c53)) (q (w 0x88e04f821103a1 0x77a14ac2950679 0x14ec2ae8381046a 0x11841db861e83bf) (w 0x27c10885270b2e 0x83c09681ce8b2f 0x187e09781d2839f 0x111422184190146))) (q (q (w 0xa3c14583688147 0x4cc0ec428f852a 0xa560f983fe8267 0xb92315c40907e9) (w 0x1012316c49b0a6a 0x18660f9837b0c32 0xbc2316c62d0671 0xed42d4462f817a)) (q (w 0x12742ae860d03f6 0xe7a318c3090672 0x10b40294633854e 0x10b6020800880a7) (w 0x36a2cac5950809 0x18b231ac0d50056 0x18e62d48637876a 0xdca2dac5b50809))))) (q (q (q (q (w 0xdb231dc3710922 0x90416b44938926 0x12a625482d08c7b 0x18fe1a6837706a9) (w 0xc0c19282bd0c59 0x7d40ae82248c83 0xbdc17c82ce8c87 0x191605382e685f3)) (q (w 0x1142323c1a70375 0x7416d415f82be 0x32a324c3d905ae 0x6d400f42d585aa) (w 0x32a325c1c3038e 0x16140dd464d8212 0xca4076862c8b0b 0x90c16c464f8162))) (q (q (w 0xfa42e94651811e 0x194e12082dc8ba7 0x35a32ac06f0375 0xfa42b1465780a2) (w 0xade00c82b68ac7 0x19661ee82bf0ca5 0xb6a32dc3e505e1 0x188410f45f18be2)) (q (w 0x35232ec1f30c43 0x102c1fa465f821a 0x198e1f283f28cc3 0xafc176803505e1) (w 0xcc179466587ca 0xd4c296839a85e7 0x199e02e81ba8a5b 0x9a2329c3dd0ca5)))) (q (q (q (w 0x3c410f4669855a 0x90416c466b8422 0x6d4163805a8cdb 0xb6a02dc0b700ee) (w 0xcc0a6466f8586 0xb0c329467181b2 0x19d602882668ce7 0x158a0b9c1730711)) (q (w 0x25c0e84389858e 0x19de1f284208ac7 0xce233cc11906bd 0x22c2be467b8652) (w 0x19fe15982688cfb 0x19ca340c1f3043d 0x10406c407980f2 0x1a161f3844c8d07))) (q (q (w 0xfca343c3e70b39 0x7720edc1db078e 0xf840e446898276 0x14406c468b8116) (w 0x1a3e03685428d1b 0x22348c54703a5 0x712349c0750102 0x15aa34ac1230366)) (q (w 0x5f4098456b832a 0xfc20bec36906da 0x1c420d436987b6 0xc2424343f180c6) (w 0xaac1578270890f 0x29c2a381d0855f 0x6ea34bc53508aa 0xc6c2b341ab8356)))))) (q (q (q (q (q (w 0x6e40b284048acf 0x59629d858103f2 0x108230bc6170195 0x864099469987ce) (w 0xf8404984ce8267 0x4e405c81dc8433 0x77602881508173 0x133e2ce83cf0d15)) (q (w 0x17b22a4c3090a91 0x1a52345c1150116 0x19ea34ac3df0402 0xa041ad467b81e6) (w 0x1a7619486308d37 0x12e22f9c05d0be5 0x144069469f884a 0xe2605b838881a7))) (q (q (w 0x196a2bec3d90af9 0xf8433e465b857e 0x18ee1f1863a8cfb 0x87231ec3dd0c79) (w 0xc4c0ef421d81d6 0x4f6001813c83bf 0x4f2314c3e10c51 0xc4c20e413d8086)) (q (w 0x99400e8624883b 0x1a8e08e81bc8d43 0x1a42352c0a70aa9 0x4c2348c4550a6a) (w 0x45406d46a78042 0x8641ea84e28d53 0x51e09a81468433 0xfca1eac5af0b0d)))) (q (q (q (w 0x165431f44e3879e 0x8ac0a280da8b2b 0x514028814e828b 0x97413e41458116) (w 0x15ac0a381588457 0x8040da8009007e 0xf840e181c9040a 0x8aa0a3c2190116)) (q (w 0x5640c28137075a 0xb0c05b85f104de 0xf84100822f0012 0x50408f81230432) (w 0xcc06d81110336 0x22c0a3814301ae 0x192c2e080c2826f 0x35c0198137038e))) (q (q (w 0x51c04583e10286 0x35c05d80588187 0x71c0da8009007e 0x5141f0808b0432) (w 0x139201fc1470186 0x1a2202cc0ed01ee 0xbba061c3c70782 0xb12015c02b005e)) (q (w 0xb92017c3e904b2 0x94209bc0a10656 0x6a4298414188ea 0xcf413a83388287) (w 0x12040c78576828b 0x30e0618570828f 0x63e01e840f0851 0x4c6221843f0261))))) (q (q (q (q (w 0x66e19283010abd 0xbc2102c3e30a45 0x2fe16383ed017e 0x5e0a780170291) (w 0x8ae193832508f5 0x160418a806f0bc9 0x7c432a42c58a76 0xc061f5868885df)) (q (w 0x9821d6c3090bdd 0x98612182d9002a 0xfa60d380a703a1 0x94623d846f04a1) (w 0xfae06c805701b5 0x15da214c3e50899 0x1a2c01f437f86fe 0x50620d814088df))) (q (q (w 0x11d60e983bd0c89 0x68a260c0330981 0x3620d1c267056a 0xd412e44e5817a) (w 0x16be02782688a63 0x5860b0816706a9 0xec20b3c3c703b1 0xc141fe45e58612)) (q (w 0xf3c0e245f187f2 0xdc17946558782 0x1a261c7857685e7 0xfa2271c4e30391) (w 0x6442bb43e98b26 0x35604280d48b27 0x12ea345c05f0145 0x7f42bb415382a6)))) (q (q (q (w 0xcf4181856883fb 0x29420d44bb8672 0x7ac1ff46ab813a 0x10ac22146ad87f6) (w 0x42434046af807a 0xc2403686a48d63 0x8c01084748d4b 0xa420d4021814e)) (q (w 0x23e04785b088eb 0xdaa059c0b30829 0x3520bdc17b02fe 0xfec1ff40d58216) (w 0xa4400685ac82ff 0x72c17c82e7019a 0xae416782d104f2 0x7bc08d81c08397))) (q (q (w 0x5fe0f4817e84f3 0xa2e14582930735 0xa4e189830508f5 0x11120d7c0ab035d) (w 0x176420242f9841e 0x11ee10a85768737 0x10120bec02502f9 0xedc0dc45ad83e6)) (q (w 0x6bc23a82e68b63 0x9ac10880b10bba 0x11d6196832b035f 0x10022ecc10d0bd9) (w 0x4d40a645b18b62 0x12e02580da8d67 0xf20d0c1a1029d 0x33407782370046)))))))) (q (q (q (q (q (q (q (w 0x28406581cb05ce 0xae416882930856 0x3be04b868c807b 0xb461ef81230911) (w 0x11c028859101b1 0x7bc08d81b88857 0x1ad605885028913 0xf4e18083d30931)) (q (w 0x1ade0d381f30375 0x48c34a856b02a1 0x50614581408d2b 0x13ba34cc69909e9) (w 0x17f235cc4f300ce 0xd8c0eb8187830e 0x75e09d83d30602 0x19ea180c0f90c59))) (q (q (w 0xd8e167855d093a 0x11d20d0c04f0341 0x115429a8697083a 0x185c230846300d6) (w 0x84405382b90cd6 0x124c32243d381e2 0xc061948300883b 0x17542fd44758162)) (q (w 0x3cc316449381fa 0x10dc24a81ca8bab 0x17ee22b84590aba 0x13220d2c1a50389) (w 0x39c31644c98326 0x25c18045fd812e 0x92612482688cd7 0x6043508037027d)))) (q (q (q (w 0x1440ee814d0392 0xf6c1f983e3079e 0x9b414b82488d2f 0xd3410242498c4a) (w 0x162613482330b12 0x162235dc2b90692 0xae435d840d0752 0x36402e85210462)) (q (w 0xdc01a814f0cae 0x484312824904ba 0xfd414286970232 0xfcc02883cb07c6) (w 0xf6c34c82e10592 0xefe1df84da850b 0xf4a2c4c12b0299 0x14d40d743d383ce))) (q (q (w 0x10c4126830708aa 0x3f42a185450bae 0x140a0d7c0a70572 0xf4c0e343078d32) (w 0x10c35943d380ba 0x82403d808d0012 0x150e1e786550392 0x1914167824d0079)) (q (w 0x12b421c85350b1a 0x46431f84af094a 0x8dc0d784f30a86 0xdec1e984a9046a) (w 0xae41a685250a16 0xf6c1f983cf0b32 0xc1c29083f50816 0xf6c2cf84ef0a46))))) (q (q (q (q (w 0xa1427741af850a 0x150e01080ce87a7 0xfda34bc3090601 0x1ace193829f049a) (w 0x175235dc3090bad 0xae42eac2e10bc2 0x6bc28f80a70612 0x5ca0d7c30707a6)) (q (w 0xd841e9c35d047e 0xfcc2cc83cb0caa 0xdaa35ec12307b6 0xdfa1b5c38f025a) (w 0xf6c271437f86fa 0x8240d244e38246 0x534095813503a6 0x1ec04680090086))) (q (q (w 0x29c2fd849309e2 0x69602e82b909f6 0x42428180a70d75 0xf6c15c84ef034a) (w 0x17435e8123069e 0x3ec06441a589c6 0x13a403d84f1062a 0x10c024804f0012)) (q (w 0x141405386950072 0x3ee02e82b909f6 0x13c064810709d5 0x29c28586950072) (w 0x13bc07d83090a06 0x1af4271805d034a 0x6bc14286990572 0x8406640c989ea)))) (q (q (q (w 0x33623c84328043 0xc542c684df0b59 0xa2c01e40fb8c1a 0x130c21b858d05ce) (w 0x112422784510a6a 0x1c40a0403d8376 0xb9c1a6802900c6 0x109c26181d30376)) (q (w 0x137422d84250a6a 0xae42c384e109aa 0x11ea031c1a706f6 0x1224173820f0516) (w 0x14d425f814183a2 0x1294295845b084a 0x18641a98313095e 0xecc0d3837b0572))) (q (q (w 0x6960f9806307f2 0x109429a84c30281 0x138426a84dd08b6 0xb7a0a0c1a70572) (w 0x8d40a085ad0596 0x7cc03183f9034a 0x3c4065406386f6 0xf20a0c4e10872)) (q (w 0xae40a08295076e 0x3241d8806d03e6 0x9ac1c8839c807b 0x46c0d586ab031a) (w 0x114c21284c3023a 0x69605284e109ba 0x18a0d7c5d909e5 0x13cc086842b01de)))))) (q (q (q (q (q (w 0xae4292837b01f6 0x101c29240638192 0x32403684ee81df 0x13bc0d2814081f7) (w 0x3ec2e582d3060a 0xdec0f982b90b0e 0xa2c0be40fb8192 0x75c149843d0a46)) (q (w 0x105400084b10986 0x112422782370a06 0x25c053809d014a 0xec401e81bb0952) (w 0xedc1d984ef00da 0x18c077837b01f6 0x3240f984070572 0x9a414b825c8003))) (q (q (w 0x1aac135403d84ca 0x6000852080c7 0x27602e806f035d 0x72a077c5470375) (w 0x114429a84370b1a 0x1b407dc5330892 0x5f604e82de8283 0x140c0be814109dd)) (q (w 0xf5c1a780970ae2 0x3620a0c0c903e6 0x4340408075085a 0x29c07d40758cbe) (w 0x13cc03a84ef00da 0x1a1428181a70b8a 0xd3c06481f30282 0xf2c1b040018002)))) (q (q (q (w 0x1a5c28f40818782 0x3ee00080970572 0x14406b805d082d 0x147c18480c903e6) (w 0x17ba07dc0fb0002 0x428f41418652 0x3242f284ee8003 0x4fa000c0fb0002)) (q (w 0x3ee0a8814d0302 0xc5417785590b59 0x147c205850a82fb 0xc142bb41818002) (w 0x1b41b141a58626 0xe120d7c3090572 0x4285415382a6 0x39c2f684ee8003))) (q (q (w 0x17842aa862d00ba 0xc2415c82e1012e 0xf9c11481da8397 0x19d20e8c05d0bda) (w 0xb8c19b824b053a 0x12142ae8535093a 0x415c81d1059e 0xca427781810612)) (q (w 0x602000c1810396 0x39c06941cb8396 0xae42aa862d00ba 0x60419486b50612) (w 0x600081cb09de 0x34e08382a7067d 0x60406481af0001 0xdec238823a8003))))) (q (q (q (q (w 0x16b403883f106fa 0x157429d8487059e 0xeb4180849d015e 0xc240f982b90652) (w 0x2be05385d680e3 0x502000c00107e9 0xca43524141893a 0x93c12685a28303)) (q (w 0x72e10682f8835f 0x3f417784d90d1d 0x15ac0a741d1834e 0x156087805483af) (w 0x4da087c38d0d11 0xaf40cd4137857a 0x76e0fd82c48337 0x140a104c0a10ba9))) (q (q (w 0x198428542298ae2 0x8ee30d836c846b 0x16fa142c0fd0195 0xa4e053841d0776) (w 0x115429a84350a85 0x1892162c46108ca 0x6f2124c2490a62 0x4740d5415f82be)) (q (w 0xb620d5c2790382 0x6f612385e30036 0x32c21c84a30cf5 0x60e0c18158848f) (w 0x89213cc2b504d1 0x56e0f781c102b6 0x70610880f107d1 0x1ca0f7c1a70445)))) (q (q (q (w 0xb5a039c40f085e 0x136432342d38582 0x1942c142df8196 0xbbe0d380a701fe) (w 0x10c42c0853501dd 0x1932077c0cb0866 0x69c0f8806509ae 0x74c1dc823a85f3)) (q (w 0x8ee14983bd0b7e 0x3ba149c0a705bd 0x29c11d40ef8142 0xc06187833e8477) (w 0x89410f81910395 0xc061518300866f 0xd3e1c6824d0aa1 0x106a055c0ab0165))) (q (q (w 0x98a059c06900be 0xd9c17442638482 0x13ba1b1c5350d22 0x2ac30f43858ae6) (w 0x8340e584430832 0xab415882708157 0x29412782e88563 0x18f41e8859a814b)) (q (w 0xe46049860485d3 0x32a1d6c3c505d9 0x161430643bb80da 0xf2c2d343e980de) (w 0xf040b343f18782 0xcc412982ec82cf 0xeb61e083ac85db 0x91e07f830f048d))))))) (q (q (q (q (q (q (w 0x32a177c1fb05dd 0x8ea005c0cf0016 0x106a11dc12f049e 0x115421a809b0016) (w 0x178a04dc46108ca 0xdb2187c1270c02 0x63424040238046 0x114216418b8316)) (q (w 0xb6417f8404808b 0x8e2207c23306a2 0x1076186844708e2 0x1342213c3030c45) (w 0x17d435143b38766 0x10be08e85810a56 0x88a208c4110c89 0x7cc299844908aa))) (q (q (w 0x10f61658404886b 0x111e0c981050449 0x1972229c3170c79 0xf6416b4465834e) (w 0x184035841888e3 0xdc40c2839680c3 0xf5c2d3406b86ea 0x172c1d9848a830b)) (q (w 0xc9c2bb42cf859e 0x2e21bac30d0606 0xb9a05cc3c70782 0x1a6c2d342e7876a) (w 0xece04482dc872f 0x5e2041c0830b1d 0x14ca0bcc34d02f6 0x3ba0bdc2b90822)))) (q (q (q (w 0x95415b40ef80da 0xedc1de85c884ab 0x16c215bc423037e 0xfa21e3c5810a76) (w 0x8341ba43e983f6 0x87c19f833d02ee 0xcc09f433d844a 0x82c08b81a102ae)) (q (w 0x11bc1a380e5081a 0x152c2a985ed0cae 0xfd41f98687079a 0x15cc08f83d90b3e) (w 0x15da072c4f50a22 0x142c084852902f2 0x14942cc84090a3e 0xe041da83f907f6))) (q (q (w 0x1014200837b0706 0x11a429a84b109ba 0xd5c25784a50956 0xe040a34117869a) (w 0xc9c202845d041e 0x190c10f8225067a 0x11a41b1849f09ba 0x12bc25284ad0956)) (q (w 0x4bc04d415786ee 0x9ac0e5821f03aa 0x11541b1832708e6 0x51a04dc109014e) (w 0x117419c820f051a 0x126c10f8225067a 0xe0404d846109aa 0x19040ab83590706))))) (q (q (q (q (w 0x102428f850b0212 0x45c1bb85250b32 0x79c05382ff0466 0x152c28182db05ba) (w 0xfd42b883cd0ade 0x167c291834d07e6 0x26a08bc52107b2 0x10c4123853b02ba)) (q (w 0x7dc32085db0866 0x142c0848311050a 0x166420480a70a3e 0x15c4292856f0a06) (w 0x148c1bb83f307ea 0xa3c265409b8b3e 0x83c106852b0946 0x185c2ed84330872))) (q (q (w 0x3fc1a6828503ee 0x10140f681fc82af 0x12ac24e84dd0602 0xdac1a7835509a6) (w 0x142c204852506f6 0x3fc188864102ae 0xf9c28180a7069a 0x33414240ff8ade)) (q (w 0x102c292850b06f6 0xf9c28180a7080e 0x19342f440cd8ade 0x12e4259843909a6) (w 0x33428f831101fe 0xf9c28180a7069a 0x148c08c83f30ade 0xfd41ec809b0b3e)))) (q (q (q (w 0x45c02e809109e6 0x144409185210232 0x26e07284ef09ea 0x16da066c30d067d) (w 0x158c03a40e583e6 0x3ac22484f308aa 0x7cc26680e50b56 0x8d43438503034e)) (q (w 0x10341fa40758232 0x39208bc21b01ff 0x1a1c28184cd034e 0x46428f80f902af) (w 0x7ec279415d80ea 0x68602e8085037e 0x37401a826f04f9 0x36c1f580850012))) (q (q (w 0x8b4113823103ca 0x2160a781d7033e 0x4fc0aa80790251 0x182404280330012) (w 0x167430a83c9079e 0x1a1c1ec859f07ea 0xc4419d84508067 0xa9c30a85e10342)) (q (w 0x13cc073811109d6 0xcc06a80d901ae 0x4643438503034e 0x142c03a851f036e) (w 0x142c315852502ba 0x57a019c05102ba 0xb9c1fe407580ba 0x1124212853509c2)))))) (q (q (q (q (q (w 0x3761db8586810b 0x12ac21284dd0372 0x5761bd863f095e 0xdfa03ac07505b5) (w 0xd8c2a081eb06d6 0xed41dc83c70962 0xce4316849d0936 0x1d20afc6b30c82)) (q (w 0x2840d3815f05fe 0x15bc10285e10a06 0xf641e683e507ce 0x14942ce84ef01e6) (w 0xfd420584090a3e 0x4640ab40758232 0x1d428584ef01e2 0xce288809b0066))) (q (q (w 0x94203ac1f90145 0x3740df409b8522 0x12bc255842509ba 0x12d2051c37b0c7e) (w 0x1ab41fc8313021e 0xd341bd8587080a 0xbcc07d415786ee 0x90c1d9415f829a)) (q (w 0x6e618c82da8343 0xf84161807f05b5 0x9b41378320837f 0x9b414c82548397) (w 0x612035c37100d6 0xf2c1eb85670482 0xedc3104185879a 0xf6416941d78b76)))) (q (q (q (w 0x7b6001809483cb 0xdec0fec3770a99 0xae418482088417 0x15041da855e8487) (w 0x18ec1e183f2848f 0xfb4317425187c6 0x9b6294857684ab 0x15d2137c2b908e9)) (q (w 0x9f61bd854d0326 0x992142c0250c3d 0x95c131401f803e 0x22430742638086) (w 0x196c02b80088113 0x1c0f6428f8cca 0x1924147857c800f 0x14ec2e741ed857e))) (q (q (w 0x96431242918a56 0x96400f429980a2 0x5ac0c1401f8712 0x3411c418383c6) (w 0x1ec0468008801b 0xb5c18c800680f7 0x15da046c2c105ba 0x87c202817704ee)) (q (w 0x78e321845d044a 0x49c0e381b50011 0x752093c1c307be 0x75615c80a7094e) (w 0xc3a11cc1b70191 0x62c0a342778126 0x1ae1f1806a828f 0x16b41e383790cf1))))) (q (q (q (q (w 0x7cc29d82330596 0x5560aa86028317 0xb2e1fc82f70801 0x22169c1fb0a9d) (w 0x19ba05bc0b70176 0x26c17242dd80fa 0x114204dc0a70c8a 0x69c2dc42e58c3a)) (q (w 0xbce160845285cf 0x174a055c1cf0155 0x3ec00c81510746 0x6412c80fa8033) (w 0xbde05d86828033 0x7240f381190b29 0x3320e3c37b038e 0xc9c192826b0ad2))) (q (q (w 0x104c23640cd8976 0xfac01a80088603 0x188206cc0d9008e 0xb120d6c1e9035a) (w 0xa6c1d541e9814e 0x18603084448537 0xb162f685fd01ad 0x5340b4801b0251)) (q (w 0x4a63508491029e 0x13d209fc02d027d 0x4c18041698ba2 0x2a405680728027) (w 0x3942dc86210022 0x1492039c211034e 0x1d429940a98c56 0x10cc218858108aa)))) (q (q (q (w 0x85c10a82bb046e 0x16942eb82d50776 0x1b40d380f3013e 0x14434a40758612) (w 0x39605e868c815b 0x15da10ac2870715 0x5400442378d5a 0x13b42f2850e850f)) (q (w 0xb5631884f28577 0x16f423183b70bbd 0xcee1db8294861f 0x59c24c818706e5) (w 0x15c409d83e30786 0xb7400441878a06 0xcec0dd433d8ca2 0xd1e26b80c68677))) (q (q (w 0x1aa066c41b0199 0x1ae33183c304b2 0x14ec1ea434f8b42 0x61a1abc37b0a56) (w 0x13d21acc51f0b32 0x168428843638842 0x108427a83590bca 0xfd4204850b07c6)) (q (w 0x5c2c84359830e 0x9441d0813b0186 0xfd4281835909de 0x6042774017830e) (w 0x10dc010809a8187 0xc4c18284550a6a 0x14cc1d8844908a2 0x7cc15c80a700da))))))))) (q (q (q (q (q (q (q (q (w 0x131406c86a08043 0x13bc08680510bda 0xd941f484f30042 0x142c0d382b90592) (w 0xb1204dc0170cc2 0x14426281290bc2 0x26c28f83090186 0xae400b82c909ea)) (q (w 0x26e1f184210a36 0xd3c31585e50a15 0x30e04d848d09ea 0x1ac1e1801f0031) (w 0x167c0288299027a 0x5c0e680c309de 0x6604d848d0592 0x41421b809f018d))) (q (q (w 0x14cc03684eb08a2 0x7cc2778039009e 0xabc285867504ce 0x6428f802f0cc2) (w 0x96400b848d09ea 0x5e1f1844d0136 0xf8c00b859d0a21 0x6610681ac802f)) (q (w 0x7e0f980f900e5 0x1492017c5eb046d 0xccc206406b8b32 0xb040dc407387ea) (w 0xa4420783568137 0x7fa061c53b06f6 0xc241bd853b0736 0x4ee10884648253)))) (q (q (q (w 0x606084813d813e 0x61e1ff85590c8d 0x20d6c1f30381 0x115401081d306ce) (w 0x7cc299817b0892 0x140a000c0a7034e 0xc5428840218d0a 0xdec2ce84f50b5a)) (q (w 0x142c29083e70842 0x111c275417b8a06 0x9a4028804f09de 0xdec1a181fd0466) (w 0x142c29083f503ee 0x100c33080170a46 0x5ec27084db08d2 0x13cc29280210cc2))) (q (q (w 0x10c2bf82668043 0xcc10c81bf0012 0xd0428d82390a22 0x5ee1fa86770686) (w 0x13ac1698561088d 0x7dc028804f09de 0x6fe23185268373 0x7dc13482330522)) (q (w 0x64c10e856e83a7 0xad41a184eb0aae 0x5f428881b903a6 0xdec0bd84f5034e) (w 0x142c00b852306ee 0x11f4288417d8cc2 0x13ac17981930202 0x6fa080c2b5055e))))) (q (q (q (q (w 0x9a4120851103b6 0x13d40d381b90202 0x7dc0be85210d7a 0x84330850b09e6) (w 0x8cc2d740218a4a 0x100c22381fd09d6 0x40627084db08d2 0xe7401481750261)) (q (w 0x12c426185510c0e 0x6ec0878449089e 0x5fc20283b70626 0x46c08085870be2) (w 0xddc1bd806d0146 0x1084290851109ea 0x140c1f386850b3a 0x5c1fa83430a46))) (q (q (w 0x36433a40298a4a 0xd1427780d980a2 0x8401483f50686 0xa40f983068053) (w 0xddc0bd4029846a 0x13d435e85210a46 0x10f40dd4131802e 0x5d62c0853b0522)) (q (w 0x694087828b0aa1 0x10140bf85f10626 0x13ba0bdc37706f6 0x27629981bb013a) (w 0x73c0bd84e1084a 0x5d422b84b3097e 0x46c1bb837b034e 0x7cc00b852302ba)))) (q (q (q (w 0x6ec2f981fc82fb 0x138426d84250806 0xc415a80548373 0x6240c9814b09d6) (w 0x9d408740318086 0x30a02ac39d073e 0x131c25f84250cce 0x5fc1fc803100aa)) (q (w 0xcf40dc8295080a 0x5f428883d9063a 0xddc0ae81190236 0x69c00b837b0a46) (w 0x69c04e403183e6 0x4341a180d880ab 0x4288409d87ea 0x7ba061c1850ade))) (q (q (w 0xba202ac055096e 0xd0402a85110066 0x148427780c307de 0x8d4098803103e6) (w 0x8404e85250052 0x6c00440218b32 0x5c07282f701f6 0xa602883eb0bda)) (q (w 0x130401b83490ce9 0x1a1c019814d01f6 0xfd402880170592 0x13d423f851a8063) (w 0x118435e842908aa 0x133426482210a42 0x198428581930a06 0xd341bb861880ab)))))) (q (q (q (q (q (w 0x108429084f5013b 0x8cc02a83e70d0a 0x13cc13481f7062a 0x44c086834909d6) (w 0x142c00b852301ce 0x166429280510cc2 0x156018851107ea 0x2d400ec01d0079)) (q (w 0x14400b85710172 0x3d40f982e6816b 0xad435e84eb09ea 0xd433a86a1099a) (w 0xc4330850b0012 0x17402883eb0d1a 0xc628180550bda 0x2d401880030039))) (q (q (w 0x1542f6868d0052 0x7600b84ef00a2 0x1482014c31703c9 0x32435e803186ee) (w 0x5c291800109ea 0x6330850b003a 0x13d40f9858b0a65 0x1444000851b0cee)) (q (w 0x13ac08281930052 0x9a429282b5055e 0x1984285801d0cfe 0x198421a850a8053) (w 0x144433b84f5034e 0x146c000806a806b 0x7428880350003 0xc5c14d8270806b)))) (q (q (q (w 0x101c159860b0696 0x12c42c4836c80ab 0xd341bd81fd094a 0x148c133824b06ee) (w 0x14941648033002e 0xad413e84ea80d7 0x148c2928377053a 0x148402a806b002e)) (q (w 0x8cc01a823d0482 0x198428580210052 0x31c29b82228053 0x13d404b806d034e) (w 0xf9433b82c705e2 0x2401c80210002 0x13ac08280490086 0x142c00e8029009e))) (q (q (w 0x1fc25040018cc2 0xc7416e403587b2 0x29c32d851a80ab 0x7c40328347012e) (w 0x13d40d3805509e6 0x144401983d9006a 0x13ac00481050002 0xe4024804f0086)) (q (w 0x142c00e80210052 0x3740ba40018cc2 0x55a010c37b0a76 0x4040a681890256) (w 0x13ac15a804f02a2 0x46c0108463088e 0x7cc03680a30232 0x1494288837706f6))))) (q (q (q (q (w 0x16642ce852109ea 0x140c1f386850842 0x5c291850b0002 0x139a000c01d0cc2) (w 0x9a2014c501088e 0xd612082f3055e 0xb3202ac18903b9 0x13d2035c2b90612)) (q (w 0xafc17640b5840e 0x4bc03040b987ca 0xb2c0f14061825a 0x24604884f48187) (w 0x13d206cc67709e9 0x5dc13640dd838e 0x1ac411283bd0352 0x119c0dd815b0606))) (q (q (w 0x10dc2c0841f0a6a 0x4240f984330862 0x4060f9841681eb 0x10cc07a830d083d) (w 0xa8c1be85b481eb 0x44e0da84f4821b 0x4c61fc83030b51 0x52e1c082a50b69)) (q (w 0x55e24784e10b85 0xc540ab843b01c5 0x47e08f84f481c7 0x13d20abc1c509e9) (w 0x80427a415b8392 0x22e04584f482eb 0x2520bbc1c309e9 0x1dc27a4095836e)))) (q (q (q (w 0x1fe03f84f480ef 0x13d2043c08709e9 0xf6c27a40938126 0x6161f084f482fb) (w 0x13d20c4c3df09e9 0x6c427a41218242 0x6ce0d984f48363 0x13d20dac20309e9)) (q (w 0x184427a41238246 0x6fe2e084f48373 0x13d20b7c16f09e9 0x180427a41c38bfe) (w 0x71e31484f4838b 0x13d20e4c64b09e9 0xda427a405b80b6 0x76e33e84f483a7))) (q (q (w 0x13d20f1c54b09e9 0xfc27a41e5899e 0x7be32a84f4807f 0x13d20fec69509e9) (w 0x15e427a41ff85a2 0x80e13b84f48403 0x232041c08309e9 0x1ec27a408d836e)) (q (w 0x1e0db800680f7 0x13d2093c12709e9 0x2b427a41b78722 0x4a609484f4815b) (w 0x4ea103c5c709e9 0xc7c138413b8162 0xc3c22342198632 0x4160f981050326))))))) (q (q (q (q (q (q (w 0xedc0dd855902f5 0x12fc259815d0236 0x5ee0f983770042 0x10fc06386a70045) (w 0x50c0d58443004a 0x61c14a84e1084a 0xdec112818d02f6 0x57408d834d00da)) (q (w 0x84259843308c6 0x37a010c1f306ee 0x7141b0402385fa 0x7e408d815c804b) (w 0x436186810c81bf 0x46e2c0853b0675 0x19b41618007050d 0x11c201ac63d006a))) (q (q (w 0xcbc0f64143847a 0x24015826682f7 0x9841e082db00ae 0xaac19882ed04a6) (w 0x9c202bc2bf05ea 0xafc0a1805702f6 0xc5c05c827080af 0x142202bc0570636)) (q (w 0xf3c0ad40b98152 0xe1c1ad41438782 0x7c4310417b847e 0xac41344187834e) (w 0x7cc0c58486831b 0x117a0c5c3090202 0x9c20c9c079008a 0xd6c1328281052e)))) (q (q (q (w 0xb041e8824107ba 0x64e0c98079008a 0x9fc12083f10899 0x10413481930c7a) (w 0x68412080790012 0x9a20d5c19307ba 0x1e400441bb885a 0x7b61ee81930342)) (q (w 0x6ec1fa83a9029d 0x64c03c83dd0342 0x6ac0208265006e 0xfd203cc1ed0482) (w 0x9041ee835b074a 0xf2c1ee83f28327 0x90412f81930343 0xd7c1d286128327))) (q (q (w 0x90400a801b04d2 0x5632c828f0cb2 0xf7400a82eb07e5 0x40e540158326) (w 0x64c00a801704ba 0x5ec23b8320802b 0x23432983d10086 0x9041ee8015000e)) (q (w 0x6f404a400780f2 0xb5c16c83d10586 0x1e412083dd000e 0x10c3348270800f) (w 0xb04004817b002b 0xb5c04782dd07a2 0x6e003824107ba 0x9c400482ad04c5))))) (q (q (q (q (w 0x1f400440798586 0xc6400a80790ca6 0x904003801b063e 0x54024818c802b) (w 0x904003801b0632 0x684091859a800f 0x1fc0ad4007800e 0x6e1ca83ae802b)) (q (w 0x82203cc07d0ce5 0x1f61be83fd076a 0x14d425885f705c5 0x236193838d049a) (w 0x10dc24f800b0199 0x1f6186807c811f 0x23e24a80a5011d 0xca40a2853d00f9))) (q (q (w 0x844058818680fb 0x51634f836e812b 0x30e14681f30185 0x16b42438351078d) (w 0x5ee29d830903e6 0xae403380fd015d 0x3ac04a4067862a 0xa9c081833e812b)) (q (w 0x3ae0368582815f 0x2d40ba802300b5 0x76c0c281c90012 0xc82011c08b037e) (w 0x35408a802b05f6 0x22c05d863501ae 0xae0ed81bf0506 0x8c04486a9007d)))) (q (q (q (w 0x61404582bf0056 0x8bc0e940238a36 0x48404380db02ee 0x1628d8005008a) (w 0x2403b80b70cad 0x1892002c0050a36 0x96c001804103fa 0xe011851b000a)) (q (w 0x17b2002c1e306c5 0x2c431c4023822a 0x13c407484e88057 0x193c279403f80b2) (w 0x44402540418a06 0x13cc188802a808b 0xc17085e10a06 0xfc28f80b503ce))) (q (q (w 0x1405a8023008a 0x5a41f381328047 0x1601181b1000a 0x2b401880c90005) (w 0x1404585110152 0x1624e80ae8007 0xc011c0170a45 0x10ac08584f28007)) (q (w 0x428f402b89e6 0xc634285208003 0x140c054840506f6 0x42d9858d09be) (w 0xc01581fb062a 0x134275402b8572 0x18b402e80f701b6 0x10408580b10aaa)))))) (q (q (q (q (q (w 0x73415c82e10bc2 0xae00083090056 0x11c17b83eb0011 0x5740fd84f30216) (w 0xf14290815f0232 0x10a402883f30a46 0x146c1f280170006 0xfe0e680a90056)) (q (w 0x28a020c0e50a05 0x102022c1fb00de 0xfe015851b007e 0x46426180550c65) (w 0x7ec202804509ba 0x13cc1bd83770612 0x148c29084eb0a3e 0x10a405480170006))) (q (q (w 0xfc08a810b0222 0x1444015c02b0a36 0x8c433880fa807f 0x7340ee83f500a2) (w 0x8a40158033002e 0x81a015c03f07b2 0x624012403f830a 0x1060f9811a804b)) (q (w 0x3d2022c0f300f9 0x6640ac404783e6 0xc242d6404b833a 0x1240218008809b) (w 0x5441d3835c80ab 0x7640c1814880b3 0xc4c109859280b7 0xcac0d486170bb6)))) (q (q (q (w 0x3ac0368101065a 0x1de0f980a101de 0xb40ac811f02a1 0x542016c149026a) (w 0x3ea03ec16d02e2 0x54201bc14d006e 0x522043c19f009e 0x55a044c151027e)) (q (w 0x1ec093408b8366 0x9ec0a9407b816a 0xc24026848708ba 0x542026c1f30a76) (w 0x1442050c049024a 0x4434540a38612 0x16ac35b820d0322 0x10943588225039e))) (q (q (w 0x69c0f9846908b6 0xc2430a85108023 0x2be2cc850c815b 0x2058c3090a1d) (w 0x85c2bb4001815a 0x2cc16f853903d6 0xb7a056c09f04d6 0x9ac05680b303f2)) (q (w 0x30c19f409f813e 0x14ec23384a30672 0x2b621984370872 0x7ec03282e50c8d) (w 0x5940bd804c816f 0x87c2258463025a 0x7cc07c81a70422 0x2ee0c08500809b))))) (q (q (q (q (w 0x144427780750a41 0x147c30a80230852 0x59c113814e80eb 0x15ec1b680490256) (w 0xc8c1d680bf0496 0x173425880f3048e 0x1b41bb834d06f6 0x144427785210a06)) (q (w 0xfcc21483f50046 0x147c03a861507ca 0x1d611a804981fe 0x9e2024c0010091) (w 0x13ac119804f809e 0x1484231809d088e 0x1444036844d083e 0x15c0f9801d0a46))) (q (q (w 0x5c00080750092 0x1032024c52507ca 0xfd401580c5003a 0xec405740498092) (w 0x2a428540578c2a 0x1d6024806d8732 0x424343813d0a05 0x2742f28510813b)) (q (w 0x124000807500ae 0xac285405789de 0x148c026851080eb 0xf942ce8399002e) (w 0x1a4c16a404d80ea 0x95406b80e70646 0x140c05e80c109ca 0xfcc1e2804d0a22)))) (q (q (q (w 0x1361f280510b3a 0x15c02685990a3d 0x27a000c0010092 0x12605380f30d66) (w 0xa9c08386370a7d 0x10bc180820a809b 0xdec06584330a56 0x13741fd802e80af)) (q (w 0x14b4255838f021e 0xbe1a6837b0a9a 0x34217843301a1 0x37c01780130602) (w 0x1acc02b400d86f6 0x23c256854c805f 0xdec017805f0026 0x11c06540138d66))) (q (q (w 0x23414f855a805f 0xbe084802e808f 0x2cc135830d0295 0x14bc1fb82a10076) (w 0x1594035403b8262 0x30c0a384db04e6 0x1a04112833f041a 0x7cc1848463093a)) (q (w 0x146a02bc327064a 0xac277406b8002 0x1a1c28840758a16 0x1d41778502811b) (w 0x3c0b18052811f 0xadc15382a30ad2 0x1bc185819b01c6 0x992007c31103f6)))))))) (q (q (q (q (q (q (q (w 0x45c0474053806e 0x3c046406f80d6 0x1a1c34e850e801f 0x3b4037806b001e) (w 0x1402007c51f09e6 0x8d4007406f812a 0x31c0538028811f 0x107c01c843708c6)) (q (w 0xbfc02782690bce 0xbcc01a8241055e 0x1abc05b4029818a 0x69c053820d050a) (w 0x87c0bc850301fa 0x47423184570966 0x57406f81050082 0x14841a6837706f6))) (q (q (w 0x19407e85230052 0x5c035801d03f6 0x1442014c08f001e 0x1ac00e850303a2) (w 0xa6047800f0052 0x4014806f0a31 0x842884029811e 0x7407e85230a42)) (q (w 0x14943428687002e 0x13cc047800f0052 0x11c41e88396801f 0x861ec824104d2) (w 0x1672014c56f0b39 0x95c10c4035840a 0x1540108265007a 0x8600b824100f2)))) (q (q (q (w 0x41c18683030025 0xddc1bd84eb009a 0xcc29080a7010e 0xe634382c90a06) (w 0xddc11d80450091 0xaf41df8426807b 0xd341bd803d07f2 0xe427b8507034e)) (q (w 0x434380210652 0x147c014800f006a 0xcdc0f480b28053 0x33201ac1f30526) (w 0x128c034805f014a 0x7cc0088293092e 0xdac20e40398212 0x5fc2d6811d0416))) (q (q (w 0x37c25784b909c2 0xd341bb837b02ba 0x145c27c85150022 0x4240f980170002) (w 0x42409d84fe8023 0xcd40138618807b 0xddc0ae800d023a 0x11ac01a84fd069a)) (q (w 0x434115847304d6 0xc9c19281f30212 0x9e0c780ce801b 0x11c009811d00c5) (w 0xe427e837702ba 0x43401e800d0262 0x42434380210022 0xb2400780170002))))) (q (q (q (q (w 0x13ea006c02903e6 0x3428986870382 0x36000802903e6 0xc340a580ad004d) (w 0x19040f9824f035e 0xe4c0a240118212 0x105425e8489025e 0x69c11584410aee)) (q (w 0x116c0554013869a 0x2142d6848909c2 0x860d3830d0702 0x147434380bb0171) (w 0x9e03a800d801a 0x1a1c013801f0a05 0x147c164800f01c2 0x6b4035400d801a))) (q (q (w 0x7e0188502801f 0x34330800f0a15 0x32007c6870a06 0x1442006c00f003a) (w 0x147c035800d0486 0x3c403b400f80ea 0x1c40068510804f 0x3c000851f0a36)) (q (w 0x17433580d68053 0xae405880510202 0xaec00085190a1e 0xa4006851d001e) (w 0x1442014c235001f 0x34035801d004e 0x362928029001e 0x6b427d400f80da)))) (q (q (q (w 0x76035800f0bca 0x120c1fb803b0551 0xa2401084410026 0x26c29082710022) (w 0x17c003820f0ada 0x1884279805d00d2 0xbe401786410032 0xf640d380a70212)) (q (w 0x140c28f852303e6 0xe6400b801d0a22 0x341fa8407001e 0x1794046400780d6) (w 0xfd420380070a3e 0x140a003c00d001e 0x1c27740118d0e 0xdc1d48674800f))) (q (q (w 0xfd4019805102a2 0x3400b81cd000e 0x502008c5110022 0x15a009c30902f6) (w 0x18b4290801f0316 0x36c06b80e7012e 0x3415c839900a2 0xc24080805d000e)) (q (w 0x3c00880010a36 0x4428f80130a3e 0x166400780010a36 0x6540ac4001801a) (w 0x904040805a800f 0x40ff81b10246 0x3e0e1835c801b 0x4600081130029)))))) (q (q (q (q (q (w 0x4400481390019 0x48c0d881b70312 0xe9c044400d8002 0x244122815502e6) (w 0xf2c0a1808106ba 0x48c22681ef07ea 0x4e00080170312 0x7bc11681750059)) (q (w 0x5600083f307ea 0x48c00880090026 0x3400082030312 0x5ac03e800e801b) (w 0x409181510312 0x10c0d98151000e 0x62405a807b02ae 0x162003c0010246))) (q (q (w 0x40c4812300a2 0x13bc1fa844d0796 0x3e19980a901fe 0x4e00081b50115) (w 0x2200ec00d0a21 0x56c050802d0226 0x175c009805d0096 0x29c03382b909e6)) (q (w 0x62409184290a36 0x4084801d0612 0x3c28180a90a16 0x7141e980248027) (w 0xae42eb805d02ee 0x48c2148519014e 0x4006850f0312 0x143c05c81090612)))) (q (q (q (w 0x3c0098501001a 0x3e1cc8072801b 0xe64000800301fd 0xe277800d0666) (w 0x3e10d800f0019 0x12003c0070a15 0x21c2fc84eb0aba 0x16285851b09e6)) (q (w 0x10a41848123000e 0x34001800f003a 0x40bb40038002 0x360008090800f) (w 0x24a007c00100fd 0x408940138002 0x7e000817c803b 0x6c2010c0010311))) (q (q (w 0x40d940258002 0xa600081b8804f 0x5ba016c00106c5 0x40e3402f8002) (w 0xd600081e48063 0x80201cc00103dd 0x41c2403b8002 0x10600081e0807b)) (q (w 0x362021c0010105 0x406e40458002 0x1260008698808f 0x4a201fc001007d) (w 0x405a404b8002 0x13e0008142809b 0x48202bc0010245 0x408f40598002))))) (q (q (q (q (w 0xe41e980808003 0x15c010802d0796 0x1664001851e8043 0x1840d285d68007) (w 0xc292402d825a 0xb412685448007 0xb605382b900c2 0x1a1400183990041)) (q (w 0x3c00980088007 0x854156801a801f 0xfc01781990432 0xf3c001800d0062) (w 0x4e00f859d079a 0x146a00dc197029d 0x7d40eb4021808a 0x4242cb402f8706))) (q (q (w 0x4dc0d7403183ee 0x10dc24a800b0132 0x75422b845903be 0x64017802d0bba) (w 0x2e10880f1014e 0x6616480330069 0x6428880a304dd 0x166428f80450a36)) (q (w 0x35a016c4ef0a06 0x11d2017c4ef007a 0xb24021851f0146 0x5c02940358572) (w 0xd4c1aa82330232 0x7dc20284db0806 0xdec01a84f3062a 0xd342778503005e)))) (q (q (q (w 0x5c291852506ee 0xc01680210a42 0x13bc00c8510805b 0xb2430482488033) (w 0xb8400b802d0032 0x13bc02880030042 0x2409a801a8033 0x74000805902b2)) (q (w 0x5ac0ac4001804e 0x3ec0a68151026a 0x11c0138001000e 0x13ca000c01f002e) (w 0x1664009851f0062 0x1e28880190a06 0x340b581550345 0xe401b8151081a))) (q (q (w 0x167402a83f5009e 0x7c00880170436 0x1e2888033000e 0x146a004c0030a41) (w 0x1c00b85230016 0x140c00480450032 0x189c01440078092 0xb3c2c6811909be)) (q (w 0xddc023805d0a92 0xdec15c8025003e 0x1040b084048013 0x16341b584ab09be) (w 0x17342a484b10916 0x2e1bd8377069a 0x3a006c0070a15 0xcc2ce804f002a))))))) (q (q (q (w 0x3e006801f0a22 0x424e80d309d5 0xec02e80550096 0x7c070804d0016) (w 0x8c290837700ea 0x3c28d8309000e 0x3428180a9008a 0x46416740018006)) (q (w 0x1d401586b9000a 0xae4003802306ee 0x14841bd851b0612 0x340548045001e) (w 0x2400040058006 0x146c0078309000a 0x2a401185210a3e 0x1984001800d008a))) (w 0x1a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2722677 : (runProg 5 (evenMask 217) (s2722677,get4 s2722677 0) p2722677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h63 h64 h79 h92 h100 h108 h116 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u84 := (R (R (R Z4033 u20 20) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u124 := (R (R (R Z4166 u60 60) u63 63) u127 127)
  have good : Claims4 f s2722677 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1527,(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z496,(R u101 Z1934 101),Z3689,Z496⟩,⟨Z791,Z2330,Z4061,Z791⟩,⟨(R u85 Z1156 85),(R u62 Z2770 62),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1630 u64 64),Z3333,(R u1 Z91 1)⟩,⟨(R u15 Z519 15),Z2020,Z3763,(R u15 Z519 15)⟩,⟨(R u84 Z923 84),(R Z2379 u126 126),(R (R Z4147 u63 63) u127 127),(R u84 Z923 84)⟩,⟨(R u84 Z1227 84),Z2894,(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u100 Z176 100),(R u100 Z1752 100),Z3517,(R u100 Z176 100)⟩,⟨Z558,(R u121 Z2096 121),Z3828,Z558⟩,⟨(R u84 Z1016 84),Z2464,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2930 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z463,(R (R u100 Z1866 100) u108 108),Z3614,Z463⟩,⟨Z671,Z2170,Z3879,Z671⟩,⟨(R u21 Z1081 21),(R Z2591 u116 116),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1456 21),(R u121 Z2982 121),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1543,(R u124 Z3308 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z500,Z1958,Z3710,Z500⟩,⟨Z796,(R u62 Z2341 62),Z4075,Z796⟩,⟨Z1182,(R (R Z2803 u117 117) u126 126),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z104 1),Z1642,Z3351,(R u1 Z104 1)⟩,⟨(R u15 Z524 15),(R Z2034 u36 36),Z3778,(R u15 Z524 15)⟩,⟨(R Z934 u81 81),(R u15 Z2389 15),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u57 Z1242 57),Z2905,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z1763 u97 97),Z3563,(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z587 u44 44),Z2117,Z3833,(R Z587 u44 44)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z2481,(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R Z1338 u92 92),(R u121 Z2935 121),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨Z473,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3619,Z473⟩,⟨(R u15 Z779 15),(R (R Z2195 u44 44) u59 59),Z3909,(R u15 Z779 15)⟩,⟨(R u85 Z1103 85),(R Z2615 u59 59),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u62 Z1504 62),(R u121 Z3039 121),(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u15 Z1559 15),Z3318,(R u1 Z43 1)⟩,⟨Z504,(R u37 Z1969 37),Z3716,Z504⟩,⟨Z820,(R u62 Z2345 62),(R (R Z4123 u63 63) u127 127),Z820⟩,⟨Z1197,Z2816,Z1197,Z1197⟩⟩,⟨⟨(R u65 Z126 65),Z1652,Z3432,(R u65 Z126 65)⟩,⟨(R u15 Z531 15),(R u100 Z2049 100),Z3784,(R u15 Z531 15)⟩,⟨(R (R Z957 u17 17) u20 20),Z2413,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u121 Z1265 121),(R Z2910 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z1788 u33 33) u36 36),Z3569,(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z2141 u44 44) u58 58),Z3866,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z2560,(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u121 Z2942 121),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z479,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3641,Z479⟩,⟨(R u15 Z783 15),(R Z2219 u108 108),Z3952,(R u15 Z783 15)⟩,⟨(R u85 Z1109 85),(R Z2641 u116 116),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1512,(R u124 (R (R Z3101 u92 92) u108 108) 124),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1584,Z3325,(R u65 Z65 65)⟩,⟨(R u15 Z513 15),(R u101 Z1987 101),Z3756,(R u15 Z513 15)⟩,⟨Z883,Z2362,Z4129,Z883⟩,⟨(R u84 Z1215 84),Z2859,(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨Z141,(R (R Z1734 u33 33) u36 36),Z3439,Z141⟩,⟨Z546,(R u57 Z2067 57),Z3792,Z546⟩,⟨(R u84 Z970 84),(R (R Z2458 u44 44) u64 64),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z2926 57),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R u100 Z1799 100),Z3578,(R u65 Z446 65)⟩,⟨(R (R Z616 u92 92) u108 108),(R Z2165 u108 108),Z3875,(R (R Z616 u92 92) u108 108)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2566 u58 58),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1389 u92 92),(R u124 (R u121 Z2975 121) 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨Z489,(R u37 Z1910 37),Z3663,Z489⟩,⟨(R u15 Z787 15),(R u37 Z2287 37),Z4055,(R u15 Z787 15)⟩,⟨(R u21 Z1133 21),Z2753,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u62 Z1518 62),(R u62 (R u57 Z3111 57) 62),(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1532,(R u62 (R Z3183 u58 58) 62),(R u65 Z19 65)⟩,⟨Z497,(R u101 Z1936 101),Z3690,Z497⟩,⟨Z792,(R u62 Z2332 62),(R (R Z4064 u63 63) u127 127),Z792⟩,⟨(R u85 Z1157 85),(R u62 Z2771 62),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1631 u28 28) u64 64),Z3337,(R u1 Z92 1)⟩,⟨Z520,Z2025,Z3764,Z520⟩,⟨(R u84 Z924 84),Z2382,(R (R Z4153 u63 63) u127 127),(R u84 Z924 84)⟩,⟨Z1232,Z2895,Z1232,Z1232⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u100 Z1753 100),Z3521,(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z564 u79 79),(R u121 Z2100 121),Z3829,(R Z564 u79 79)⟩,⟨(R u84 Z1018 84),Z2469,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1335 u92 92),(R u121 Z2932 121),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨Z469,(R (R u100 Z1867 100) u116 116),Z3615,Z469⟩,⟨Z697,(R (R Z2191 u44 44) u59 59),Z3881,Z697⟩,⟨(R u21 Z1082 21),(R Z2593 u116 116),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u85 Z1475 85),(R u124 (R u121 Z3027 121) 124),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1550 u126 126),(R u124 Z3309 124),(R u1 Z37 1)⟩,⟨Z501,(R u37 Z1959 37),Z3712,Z501⟩,⟨Z815,Z2342,(R (R Z4078 u63 63) u127 127),Z815⟩,⟨Z1190,(R (R Z2804 u117 117) u126 126),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z116 65),Z1646,Z3353,(R u65 Z116 65)⟩,⟨Z528,(R u100 Z2042 100),Z3780,Z528⟩,⟨Z936,(R u15 Z2395 15),Z936,Z936⟩,⟨(R u57 Z1245 57),(R Z2906 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u84 Z184 84),Z1765,Z3564,(R u84 Z184 84)⟩,⟨(R (R Z588 u28 28) u44 44),Z2135,Z3837,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z2482 u108 108),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1340 u92 92),(R u121 Z2936 121),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨Z474,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3620,Z474⟩,⟨(R u15 Z780 15),Z2213,(R (R Z3917 u63 63) u127 127),(R u15 Z780 15)⟩,⟨(R u85 Z1104 85),(R Z2616 u59 59),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u62 Z1507 62),(R u121 Z3040 121),(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u15 Z1561 15),Z3319,(R u1 Z44 1)⟩,⟨Z505,(R u37 Z1970 37),Z3721,Z505⟩,⟨Z821,(R u62 Z2346 62),Z4124,Z821⟩,⟨Z1202,(R (R Z2830 u53 53) u63 63),Z1202,Z1202⟩⟩,⟨⟨(R u65 Z128 65),Z1712,Z3433,(R u65 Z128 65)⟩,⟨Z532,(R u100 Z2054 100),Z3786,Z532⟩,⟨(R u84 Z967 84),Z2435,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u121 Z1268 121),(R u57 Z2923 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z1796 100),Z3570,(R Z270 u5 5)⟩,⟨(R Z613 u108 108),(R Z2142 u58 58),Z3868,(R Z613 u108 108)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2562 u58 58),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u121 Z2943 121),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z481,(R u37 Z1906 37),Z3645,Z481⟩,⟨(R u15 Z784 15),(R Z2220 u108 108),(R (R Z3960 u63 63) u127 127),(R u15 Z784 15)⟩,⟨(R u85 Z1111 85),(R Z2642 u116 116),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u62 Z1513 62),(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1606,Z3327,(R u65 Z69 65)⟩,⟨Z515,(R u101 Z1996 101),Z3758,Z515⟩,⟨Z901,Z2366,(R (R Z4132 u63 63) u127 127),Z901⟩,⟨(R u84 Z1219 84),(R Z2880 u64 64),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨Z146,(R (R Z1735 u33 33) u36 36),Z3458,Z146⟩,⟨Z547,(R u57 Z2074 57),Z3810,Z547⟩,⟨(R u84 Z971 84),(R Z2459 u64 64),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u57 Z2927 57),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z455,(R u100 Z1800 100),Z3579,Z455⟩,⟨(R (R Z617 u92 92) u108 108),(R Z2166 u108 108),Z3876,(R (R Z617 u92 92) u108 108)⟩,⟨(R u21 Z1077 21),(R Z2588 u116 116),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1390 u92 92),(R u124 (R u121 Z2976 121) 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z491,(R u37 Z1911 37),Z3665,Z491⟩,⟨Z788,(R u101 Z2304 101),Z4056,Z788⟩,⟨(R u21 Z1140 21),(R u62 Z2764 62),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u62 Z1519 62),(R u62 (R u57 Z3112 57) 62),(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1537,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u65 Z21 65)⟩,⟨Z498,(R u101 Z1937 101),Z3707,Z498⟩,⟨Z794,(R u62 Z2335 62),Z4070,Z794⟩,⟨(R u85 Z1168 85),(R Z2776 u53 53),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1632 u28 28) u64 64),Z3339,(R u1 Z102 1)⟩,⟨Z521,Z2026,Z3775,Z521⟩,⟨(R u84 Z925 84),Z2383,(R (R Z4164 u63 63) u127 127),(R u84 Z925 84)⟩,⟨Z1235,Z2899,Z1235,Z1235⟩⟩,⟨⟨(R u84 Z181 84),Z1755,Z3524,(R u84 Z181 84)⟩,⟨Z565,(R u121 Z2102 121),Z3830,Z565⟩,⟨(R u84 Z1027 84),Z2471,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1336 u92 92),(R u121 Z2933 121),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨Z471,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3616,Z471⟩,⟨Z713,(R (R Z2193 u44 44) u59 59),Z3896,Z713⟩,⟨(R u21 Z1083 21),Z2594,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1496,(R u124 (R u121 Z3028 121) 124),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1554,(R (R Z3314 u126 126) u127 127),(R u1 Z39 1)⟩,⟨Z502,(R u37 Z1960 37),Z3713,Z502⟩,⟨Z816,(R u62 Z2343 62),Z4115,Z816⟩,⟨Z1191,Z2812,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z117 65),Z1647,Z3380,(R u65 Z117 65)⟩,⟨(R u15 Z529 15),(R u100 Z2043 100),Z3782,(R u15 Z529 15)⟩,⟨Z954,(R u15 Z2400 15),Z954,Z954⟩,⟨(R u57 Z1248 57),(R Z2907 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u100 Z185 100),Z1782,Z3566,(R u100 Z185 100)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2138 u44 44) u58 58),Z3854,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u57 Z2490 57),(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1341,(R u121 Z2937 121),Z1341,Z1341⟩⟩,⟨⟨Z475,(R u101 Z1889 101),Z3632,Z475⟩,⟨(R u15 Z781 15),(R Z2217 u108 108),Z3936,(R u15 Z781 15)⟩,⟨(R u85 Z1106 85),(R Z2618 u59 59),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u62 Z1510 62),(R u121 Z3041 121),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u15 Z1565 15),Z3321,(R u65 Z63 65)⟩,⟨Z506,(R u37 Z1972 37),Z3722,Z506⟩,⟨Z822,(R u62 Z2348 62),Z4125,Z822⟩,⟨(R u84 Z1213 84),Z2842,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z129 65),Z1729,Z3434,(R u65 Z129 65)⟩,⟨Z541,(R u100 Z2055 100),Z3787,Z541⟩,⟨(R u84 Z968 84),Z2437,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u121 Z1271 121),(R u57 Z2924 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z404,(R u100 Z1797 100),Z3572,Z404⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z2143 u44 44) u58 58),Z3873,(R (R Z614 u92 92) u108 108)⟩,⟨(R u85 Z1060 85),(R Z2563 u58 58),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 Z2944 121),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z486,(R u37 Z1907 37),Z3651,Z486⟩,⟨(R u15 Z785 15),(R Z2221 u108 108),(R (R Z4049 u63 63) u127 127),(R u15 Z785 15)⟩,⟨(R u21 Z1130 21),(R Z2644 u116 116),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u62 Z1515 62),(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1627 u28 28),Z3328,(R u65 Z70 65)⟩,⟨Z516,Z2011,Z3759,Z516⟩,⟨Z903,Z2368,Z4137,Z903⟩,⟨(R u84 Z1221 84),(R Z2881 u64 64),(R u84 Z1221 84),(R u84 Z1221 84)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u100 Z1749 100),Z3500,(R (R Z164 u20 20) u36 36)⟩,⟨Z548,(R u57 Z2076 57),Z3820,Z548⟩,⟨(R u84 Z972 84),(R (R Z2460 u44 44) u64 64),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2928 57),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z459,(R Z1817 u97 97),Z3598,Z459⟩,⟨(R (R Z666 u69 69) u79 79),(R Z2167 u108 108),Z3877,(R (R Z666 u69 69) u79 79)⟩,⟨(R u21 Z1078 21),(R Z2589 u116 116),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R Z1391 u92 92),(R u121 Z2980 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z492,(R u101 Z1932 101),Z3668,Z492⟩,⟨Z789,(R u101 Z2311 101),Z4057,Z789⟩,⟨(R u21 Z1142 21),(R u62 Z2767 62),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u62 Z1520 62),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1538,(R u124 Z3307 124),(R u65 Z25 65)⟩,⟨Z499,(R u101 Z1939 101),Z3708,Z499⟩,⟨Z795,Z2336,Z4071,Z795⟩,⟨(R u85 Z1170 85),Z2791,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1641,Z3341,(R u1 Z103 1)⟩,⟨Z522,Z2031,Z3776,Z522⟩,⟨Z929,Z2387,Z929,Z929⟩,⟨(R u57 Z1239 57),Z2900,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u100 Z182 100),Z1758,Z3525,(R u100 Z182 100)⟩,⟨(R Z586 u28 28),(R u121 Z2106 121),Z3832,(R Z586 u28 28)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2477,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1337 u92 92),(R u121 Z2934 121),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨Z472,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3618,Z472⟩,⟨Z777,(R (R Z2194 u44 44) u59 59),Z3902,Z777⟩,⟨(R u21 Z1085 21),Z2604,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1500,(R u124 (R u121 Z3029 121) 124),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1558,Z3317,(R u1 Z41 1)⟩,⟨Z503,(R u37 Z1961 37),Z3715,Z503⟩,⟨Z818,Z2344,Z4120,Z818⟩,⟨Z1196,Z2813,Z1196,Z1196⟩⟩,⟨⟨(R u65 Z118 65),Z1648,Z3412,(R u65 Z118 65)⟩,⟨(R u15 Z530 15),(R u100 Z2048 100),Z3783,(R u15 Z530 15)⟩,⟨Z956,Z2409,Z956,Z956⟩,⟨(R u57 Z1251 57),(R Z2908 u116 116),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1785,Z3568,(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z2140 u44 44) u58 58),Z3861,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2541,(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u121 Z2938 121),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z478,(R u101 Z1895 101),Z3635,Z478⟩,⟨(R u15 Z782 15),(R Z2218 u108 108),(R (R Z3939 u63 63) u127 127),(R u15 Z782 15)⟩,⟨(R u85 Z1107 85),(R Z2620 u59 59),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1511,(R u124 (R (R Z3099 u108 108) u116 116) 124),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u15 Z1570 15),Z3322,(R u65 Z64 65)⟩,⟨Z512,(R u101 Z1985 101),Z3724,Z512⟩,⟨(R Z827 u79 79),Z2356,Z4126,(R Z827 u79 79)⟩,⟨(R u84 Z1214 84),(R (R Z2856 u117 117) u127 127),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1732,Z3437,(R u65 Z130 65)⟩,⟨Z542,Z2061,Z3789,Z542⟩,⟨(R u84 Z969 84),(R (R Z2456 u44 44) u64 64),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1288,(R u57 Z2925 57),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z1798 100),Z3574,(R u65 Z434 65)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z2164 u108 108),Z3874,(R (R Z615 u92 92) u108 108)⟩,⟨(R u85 Z1066 85),(R Z2565 u58 58),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1388 u92 92),(R u124 (R u121 Z2974 121) 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z488,(R u37 Z1908 37),Z3661,Z488⟩,⟨(R u15 Z786 15),(R u37 Z2278 37),Z4050,(R u15 Z786 15)⟩,⟨(R u21 Z1131 21),Z2648,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u62 Z1516 62),(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124),(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1629 u28 28) u64 64),Z3331,(R u65 Z71 65)⟩,⟨(R u15 Z518 15),Z2019,Z3762,(R u15 Z518 15)⟩,⟨(R u84 Z920 84),Z2373,(R (R Z4140 u63 63) u127 127),(R u84 Z920 84)⟩,⟨(R u84 Z1225 84),(R Z2885 u64 64),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u84 Z175 84),(R u100 Z1750 100),Z3501,(R u84 Z175 84)⟩,⟨Z554,(R u121 Z2093 121),Z3827,Z554⟩,⟨(R Z988 u81 81),(R (R Z2461 u44 44) u64 64),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1313 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z462,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3613,Z462⟩,⟨(R (R Z668 u69 69) u79 79),(R Z2169 u108 108),Z3878,(R (R Z668 u69 69) u79 79)⟩,⟨(R u21 Z1080 21),(R Z2590 u116 116),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1392 u92 92),(R u121 Z2981 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z495,(R u101 Z1933 101),Z3670,Z495⟩,⟨Z790,Z2329,Z4058,Z790⟩,⟨(R u21 Z1144 21),(R u62 Z2768 62),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1521,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z1521,Z1521⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2722677 ok2722677)
