import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228341811) (lf 53332622934048) (lf 126456722931776)) (node (lf 46732801187861) (lf 141300197744829) (lf 69826572574823) (lf 46732801187861)) (node (lf 1315079681447600132) (lf 8707854109071898083468) (lf 2056315) (lf 1315079681447600132)) (node (lf 12819226791) (lf 1108007568553951430) (lf 3211591) (lf 12819226791))) (node (node (lf 13221666949) (lf 4362575925) (lf 55531981545509) (lf 139653010145376)) (node (lf 5838659603) (lf 14295801989) (lf 1144046262788145326) (lf 5838659603)) (node (lf 12282355879) (lf 1712209) (lf 69827176546398) (lf 12282355879)) (node (lf 12953460909) (lf 6510321755) (lf 3195235) (lf 12953460909))) (node (node (lf 9731907719) (lf 1564735) (lf 61029808365639) (lf 9731907719)) (node (lf 1286173) (lf 15503777927) (lf 1007715) (lf 1286173)) (node (lf 1433773) (lf 16174948497) (lf 3162371) (lf 1433773)) (node (lf 12282405043) (lf 123709890928797) (lf 1277980) (lf 12282405043))) (node (node (lf 1543675923) (lf 8523341871) (lf 1941613) (lf 1543675923)) (node (lf 6509830173) (lf 14631420108) (lf 2056419) (lf 6509830173)) (node (lf 15906349229) (lf 46734747664404) (lf 3162411) (lf 15906349229)) (node (lf 1098981675319459988) (lf 8523604059) (lf 126454307012636) (lf 1098981675319459988)))) (node (node (node (lf 1204357) (lf 12819325083) (lf 1153045214564942032) (lf 123159530176596)) (node (lf 99516339626131) (lf 1153027620231151776) (lf 69826572574767) (lf 99516339626131)) (node (lf 15369347237) (lf 7449747535) (lf 8523833435) (lf 15369347237)) (node (lf 16040452239) (lf 1108007568553853078) (lf 3162443) (lf 16040452239))) (node (node (lf 4764917767) (lf 4094074909) (lf 486445941139456036) (lf 131956831289446)) (node (lf 47832446984199) (lf 1026937276964839556) (lf 62129856946225) (lf 47832446984199)) (node (lf 15503515783) (lf 53331750395921) (lf 9445881521099734106334) (lf 15503515783)) (node (lf 132504104607917) (lf 6510321749) (lf 3342701) (lf 132504104607917))) (node (node (lf 1122437) (lf 35738356211759) (lf 468430992672604198) (lf 1122437)) (node (lf 8117414157133615939732) (lf 13356277897) (lf 811059) (lf 8117414157133615939732)) (node (lf 1417261) (lf 5704933395) (lf 3293443) (lf 1417261)) (node (lf 12282388627) (lf 995415378645057692) (lf 1736788) (lf 12282388627))) (node (node (lf 12013707411) (lf 140200686117047) (lf 7584194637) (lf 12013707411)) (node (lf 35736342732817) (lf 7315529805) (lf 1859763) (lf 35736342732817)) (node (lf 3288719399) (lf 1098999269653364932) (lf 3326251) (lf 3288719399)) (node (lf 34088551858198) (lf 8523604047) (lf 123157382692916) (lf 34088551858198)))) (node (node (node (lf 2483200005) (lf 1548349) (lf 1153045214564843680) (lf 123159664394326)) (node (lf 117108525670533) (lf 1613893) (lf 140203907735783) (lf 117108525670533)) (node (lf 125906229502117) (lf 7449862223) (lf 139654822838458) (lf 125906229502117)) (node (lf 35737416605713) (lf 6376087635) (lf 3293515) (lf 35737416605713))) (node (node (lf 11208302727) (lf 106115557187741) (lf 1099008066820260004) (lf 11208302727)) (node (lf 117657878806662) (lf 56630687883271) (lf 508966138500743216) (lf 117657878806662)) (node (lf 11879637157) (lf 16174948559) (lf 9445881518900173848766) (lf 11879637157)) (node (lf 132504104607889) (lf 6241820749) (lf 3252619) (lf 132504104607889))) (node (node (lf 112711552966797) (lf 69823350956079) (lf 1071983720075411622) (lf 112711552966797)) (node (lf 4228128791) (lf 13289160840) (lf 2056437) (lf 4228128791)) (node (lf 4094009381) (lf 14295916691) (lf 3326229) (lf 4094009381)) (node (lf 32988906012692) (lf 53332690001999) (lf 1884262) (lf 32988906012692))) (node (node (lf 14161207443) (lf 864796144299327662) (lf 13429734148748914294828) (lf 14161207443)) (node (lf 123705863938193) (lf 14027432133) (lf 16443547829) (lf 123705863938193)) (node (lf 3154436111) (lf 9003002017000365523092) (lf 3227955) (lf 3154436111)) (node (lf 135801968320663) (lf 140202833862871) (lf 125356540198966) (lf 135801968320663)))) (node (node (node (lf 11074084997) (lf 4094124085) (lf 194620404039779) (lf 139652339056726)) (node (lf 954848892909928580) (lf 14295867589) (lf 140203773452495) (lf 954848892909928580)) (node (lf 56628540203047) (lf 16040730831) (lf 8188166204) (lf 56628540203047)) (node (lf 12953460911) (lf 14832853147) (lf 3178845) (lf 12953460911))) (node (node (lf 13355901063) (lf 106115557073053) (lf 1099008066820014244) (lf 13355901063)) (node (lf 6107144219) (lf 15503843527) (lf 1153054011731837104) (lf 6107144219)) (node (lf 11141415048) (lf 14027432081) (lf 141304358772929) (lf 11141415048)) (node (lf 3557187603) (lf 123709890978005) (lf 85771570872336) (lf 3557187603))) (node (node (lf 113261375774854) (lf 8523341883) (lf 7047274597) (lf 113261375774854)) (node (lf 423355958903881742) (lf 181425459019852) (lf 2056439) (lf 423355958903881742)) (node (lf 12685025453) (lf 1744981) (lf 3326245) (lf 12685025453)) (node (lf 1098981675319574692) (lf 6510338127) (lf 105563585773596) (lf 1098981675319574692))) (node (node (lf 46731190509587) (lf 35738289143840) (lf 130307497500845) (lf 46731190509587)) (node (lf 123156108116112) (lf 15906480325) (lf 17114783927) (lf 123156108116112)) (node (lf 4058562945784431820814) (lf 51682885648406) (lf 3178821) (lf 4058562945784431820814)) (node (lf 1107986125593821334) (lf 1144036915530088654) (lf 116561118134336) (lf 1107986125593821334))))) (node (node (node (node (lf 155655) (lf 4501284810151336230938) (lf 53332622835744) (lf 131954281152576)) (node (lf 46732801122309) (lf 106115557105825) (lf 62129856897103) (lf 46732801122309)) (node (lf 1315106069726666756) (lf 1695823) (lf 1040507) (lf 1315106069726666756)) (node (lf 11745419407) (lf 999917328870719638) (lf 3227975) (lf 11745419407))) (node (node (lf 13221798021) (lf 4362575917) (lf 59930430971973) (lf 126459138850916)) (node (lf 47832446984211) (lf 15369543813) (lf 1144045712428351662) (lf 47832446984211)) (node (lf 15503581351) (lf 62128917192783) (lf 69827176546366) (lf 15503581351)) (node (lf 11879686289) (lf 6241869909) (lf 3211625) (lf 11879686289))) (node (node (lf 1122439) (lf 35738356244535) (lf 61029808136231) (lf 1122439)) (node (lf 33537319477275) (lf 127008023109831) (lf 1007699) (lf 33537319477275)) (node (lf 1532077) (lf 132506252353681) (lf 3187075) (lf 1532077)) (node (lf 12550840499) (lf 123709890863261) (lf 1474612) (lf 12550840499))) (node (node (lf 3422724115) (lf 106115691405495) (lf 7584194661) (lf 3422724115)) (node (lf 4362346513) (lf 1679437) (lf 2056403) (lf 4362346513)) (node (lf 15906218125) (lf 414377900465750036) (lf 3195179) (lf 15906218125)) (node (lf 1499191) (lf 69825364418639) (lf 131951865233436) (lf 1499191)))) (node (node (node (lf 1204359) (lf 16845889723) (lf 1013431976714698912) (lf 125358553464916)) (node (lf 117108525670547) (lf 9445602264933595480224) (lf 69826438291535) (lf 117108525670547)) (node (lf 12148056197) (lf 6375989319) (lf 8523833403) (lf 12148056197)) (node (lf 1450033) (lf 9076798001593970114710) (lf 3195211) (lf 1450033))) (node (node (lf 4765048839) (lf 4094009373) (lf 468429893160960036) (lf 139653412798566)) (node (lf 118209782145171) (lf 1630279) (lf 508967238281003088) (lf 118209782145171)) (node (lf 127005875364007) (lf 62128917192721) (lf 9445881521099734106302) (lf 127005875364007)) (node (lf 12953460881) (lf 53332555767837) (lf 3211631) (lf 12953460881))) (node (node (lf 1187977) (lf 4362592311) (lf 495453140528185382) (lf 1187977)) (node (lf 8117414157133615890572) (lf 13960265924) (lf 679987) (lf 8117414157133615890572)) (node (lf 3288703013) (lf 6107619411) (lf 3326211) (lf 3288703013)) (node (lf 1482805) (lf 1826911) (lf 1753174) (lf 1482805))) (node (node (lf 14161191059) (lf 140200686117039) (lf 7584194605) (lf 14161191059)) (node (lf 53328528777233) (lf 6241755205) (lf 1728691) (lf 53328528777233)) (node (lf 4228259887) (lf 990909030104334484) (lf 3178801) (lf 4228259887)) (node (lf 30239925518358) (lf 123710025195735) (lf 105565330604086) (lf 30239925518358)))) (node (node (node (lf 4630683653) (lf 35738222026805) (lf 1153045214430625952) (lf 125358687682646)) (node (lf 117110136348821) (lf 55531042086981) (lf 132507192058063) (lf 117110136348821)) (node (lf 125906229436549) (lf 7449731087) (lf 8255152189) (lf 125906229436549)) (node (lf 62126769446957) (lf 4501428942933745877018) (lf 3342667) (lf 62126769446957))) (node (node (lf 13355786375) (lf 103916399665309) (lf 1062975421309026468) (lf 13355786375)) (node (lf 117659959222418) (lf 1468220762757849094) (lf 132507192107217) (lf 117659959222418)) (node (lf 96768164659336) (lf 132506252353743) (lf 9408965512754617893054) (lf 96768164659336)) (node (lf 1466419) (lf 6241820701) (lf 3187075) (lf 1466419))) (node (node (lf 1140973575) (lf 8523358271) (lf 1108012517094375590) (lf 1140973575)) (node (lf 6375612439) (lf 13960265864) (lf 2007267) (lf 6375612439)) (node (lf 7315234853) (lf 14698602707) (lf 3178789) (lf 7315234853)) (node (lf 29140413874196) (lf 69825498701911) (lf 1966192) (lf 29140413874196))) (node (node (lf 7748434236364146507923) (lf 1144019871287689390) (lf 132507057823949) (lf 7748434236364146507923)) (node (lf 123708011454621) (lf 14832771277) (lf 16443416757) (lf 123708011454621)) (node (lf 7449468967) (lf 1098999269653250196) (lf 3309875) (lf 7449468967)) (node (lf 855784546461073558) (lf 140202833862863) (lf 126456051843126) (lf 855784546461073558)))) (node (node (node (lf 13221568645) (lf 4094124061) (lf 15504023779) (lf 125359358771296)) (node (lf 954862087519248530) (lf 15369609413) (lf 140203773452463) (lf 954862087519248530)) (node (lf 56628540137479) (lf 16040714439) (lf 8188035132) (lf 56628540137479)) (node (lf 16174686383) (lf 9224371956933029675162) (lf 3277149) (lf 16174686383))) (node (node (lf 13356032135) (lf 103915996946589) (lf 1892455) (lf 13356032135)) (node (lf 120407060603027) (lf 13893165191) (lf 9445818464107209818288) (lf 120407060603027)) (node (lf 11812520072) (lf 132506252353741) (lf 141303419248833) (lf 11812520072)) (node (lf 3959873587) (lf 123709890977949) (lf 100065222246416) (lf 3959873587))) (node (node (lf 7674638256168252850316) (lf 4228309039) (lf 7584161895) (lf 7674638256168252850316)) (node (lf 1318945) (lf 1695949) (lf 2023651) (lf 1318945)) (node (lf 15906250925) (lf 51132995510293) (lf 3211559) (lf 15906250925)) (node (lf 1098981675319574676) (lf 8523620447) (lf 116558702215196) (lf 1098981675319574676))) (node (node (lf 46732801122323) (lf 292768064666468384) (lf 131957301805228) (lf 46732801122323)) (node (lf 1351717) (lf 13758931085) (lf 16577781975) (lf 1351717)) (node (lf 11879702695) (lf 47834259308566) (lf 3227973) (lf 11879702695)) (node (lf 1107989974220062870) (lf 1843297) (lf 117660629778496) (lf 1107989974220062870))))) (node (node (node (node (lf 141838207991812) (lf 12819341499) (lf 53332488618016) (lf 139650862661696)) (node (lf 10182836931262867980292) (lf 869299194305052832) (lf 62129856897071) (lf 10182836931262867980292)) (node (lf 12148121765) (lf 5436465223) (lf 1007707) (lf 12148121765)) (node (lf 16040452263) (lf 1108007568553951382) (lf 3293511) (lf 16040452263))) (node (node (lf 7231862348606289805445) (lf 4362575901) (lf 59930162274341) (lf 131956697071716)) (node (lf 5838659591) (lf 117111747289221) (lf 1974385) (lf 5838659591)) (node (lf 12282290311) (lf 53331750412305) (lf 69827176415294) (lf 12282290311)) (node (lf 16174686381) (lf 6241869853) (lf 3178861) (lf 16174686381))) (node (node (lf 9731907717) (lf 4362592315) (lf 495453140528414790) (lf 9731907717)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 1007667) (lf 6936696433977169445004)) (node (lf 1532079) (lf 5839167571) (lf 3227907) (lf 1532079)) (node (lf 12148170899) (lf 121510330736797) (lf 1490998) (lf 12148170899))) (node (node (lf 10134659219) (lf 140200686117051) (lf 62129722662989) (lf 10134659219)) (node (lf 6509830161) (lf 5436448837) (lf 2056371) (lf 6509830161)) (node (lf 8707709976289488437388) (lf 50583239688212) (lf 3244331) (lf 8707709976289488437388)) (node (lf 34638307680279) (lf 6376054863) (lf 139648446742556) (lf 34638307680279)))) (node (node (node (lf 9798992004) (lf 16845856923) (lf 1153045214564941984) (lf 126458065109076)) (node (lf 117110136283283) (lf 1153027620231053472) (lf 69826438291503) (lf 117110136283283)) (node (lf 15369412773) (lf 7449731143) (lf 17114816731) (lf 15369412773)) (node (lf 35737416622097) (lf 1794139) (lf 3244363) (lf 35737416622097))) (node (node (lf 9597689991) (lf 95507501207548606221221916) (lf 486445941139210276) (lf 139654083887216)) (node (lf 118209782145159) (lf 56630687948871) (lf 508967238281003056) (lf 118209782145159)) (node (lf 127005875298439) (lf 12396716465226540220432) (lf 9445881521099733975230) (lf 127005875298439)) (node (lf 16174817457) (lf 6510321741) (lf 3285391) (lf 16174817457))) (node (node (lf 95118293082253) (lf 69823350956087) (lf 1108016365720846534) (lf 95118293082253)) (node (lf 4228128795) (lf 114362498449544) (lf 67076786634802) (lf 4228128795)) (node (lf 4094042157) (lf 14430150867) (lf 3350935) (lf 4094042157)) (node (lf 33538661720085) (lf 53332690034775) (lf 1835104) (lf 33538661720085))) (node (node (lf 10403111059) (lf 140200551866551) (lf 7315693645) (lf 10403111059)) (node (lf 53330676293661) (lf 7315497029) (lf 9224480056518695862450) (lf 53330676293661)) (node (lf 7449485359) (lf 1098999269653364884) (lf 3211569) (lf 7449485359)) (node (lf 34088551759894) (lf 140202833862875) (lf 117659958689846) (lf 34088551759894)))) (node (node (node (lf 4630814725) (lf 4362575931) (lf 1859683) (lf 126458199326806)) (node (lf 117110136283269) (lf 1459212463857246212) (lf 140203907735759) (lf 117110136283269)) (node (lf 1026919682631049348) (lf 4058707078566841466894) (lf 7315628093) (lf 1026919682631049348)) (node (lf 62126769446929) (lf 14967087323) (lf 3178833) (lf 62126769446929))) (node (node (lf 10134610055) (lf 106115557138605) (lf 1099004218327990436) (lf 10134610055)) (node (lf 117659959222406) (lf 1468229558850871302) (lf 132507057660081) (lf 117659959222406)) (node (lf 11812520100) (lf 15101206733) (lf 141304358904033) (lf 11812520100)) (node (lf 3691421747) (lf 6241755165) (lf 3219847) (lf 3691421747))) (node (node (lf 113811198713999) (lf 4228341815) (lf 1108016365720617126) (lf 113811198713999)) (node (lf 6375858209) (lf 13960249480) (lf 2007251) (lf 6375858209)) (node (lf 7315365933) (lf 14430134419) (lf 3227941) (lf 7315365933)) (node (lf 32988905898004) (lf 6510338135) (lf 2080894) (lf 32988905898004))) (node (node (lf 1220629) (lf 1581121) (lf 132507057823917) (lf 1220629)) (node (lf 123708011454609) (lf 15906513101) (lf 17114783975) (lf 123708011454609)) (node (lf 4228243471) (lf 1761367) (lf 3178813) (lf 4228243471)) (node (lf 1107989974220161190) (lf 140202699612375) (lf 131953610063926) (lf 1107989974220161190)))) (node (node (node (lf 10000375941) (lf 35738221977645) (lf 15436906723) (lf 126458870415456)) (node (lf 954862087519248516) (lf 13758931077) (lf 1144046262788341966) (lf 954862087519248516)) (node (lf 1324087980348203014) (lf 16040714383) (lf 7248511036) (lf 1324087980348203014)) (node (lf 106114751783057) (lf 1810525) (lf 3342685) (lf 106114751783057))) (node (node (lf 7305658333200028598407) (lf 864795044787617948) (lf 61029942616135) (lf 7305658333200028598407)) (node (lf 102265051635858) (lf 15503909063) (lf 1153054011731607728) (lf 102265051635858)) (node (lf 11812503688) (lf 16175079633) (lf 141304291786944) (lf 11812503688)) (node (lf 3691405331) (lf 121510733455517) (lf 117657408552976) (lf 3691405331))) (node (node (lf 7674638256168252850312) (lf 69823216672815) (lf 7584161893) (lf 7674638256168252850312)) (node (lf 2214830097) (lf 1794253) (lf 2023635) (lf 2214830097)) (node (lf 12684992677) (lf 50583239802948) (lf 3227943) (lf 12684992677)) (node (lf 1098977826827436180) (lf 69825364451415) (lf 123155772080156) (lf 1098977826827436180))) (node (node (lf 29139004465157) (lf 35738289045536) (lf 130307430383788) (lf 29139004465157)) (node (lf 55528894341157) (lf 15906611405) (lf 16577781943) (lf 55528894341157)) (node (lf 12819243183) (lf 51682885550102) (lf 3293509) (lf 12819243183)) (node (lf 9076653868811560468630) (lf 53332690051105) (lf 123158187999296) (lf 9076653868811560468630))))) (node (node (node (node (lf 1106053) (lf 16845873339) (lf 123710025212065) (lf 117661971955796)) (node (lf 10182981046450943836164) (lf 1153027620231151792) (lf 69826572574799) (lf 10182981046450943836164)) (node (lf 11611185285) (lf 6376005711) (lf 1007675) (lf 11611185285)) (node (lf 16040583343) (lf 1108003719927611542) (lf 3342663) (lf 16040583343))) (node (node (lf 2617434119) (lf 4094074925) (lf 486445941139456068) (lf 139653278580836)) (node (lf 5838921751) (lf 125908377182341) (lf 62129856946257) (lf 5838921751)) (node (lf 15503646887) (lf 62128917192781) (lf 69826371108926) (lf 15503646887)) (node (lf 106114751766673) (lf 53332555767885) (lf 3309933) (lf 106114751766673))) (node (node (lf 9731907717) (lf 69823350956091) (lf 495453140528414758) (lf 9731907717)) (node (lf 8117288054694580748428) (lf 1035945575865442438) (lf 811091) (lf 8117288054694580748428)) (node (lf 12483674284) (lf 6107603027) (lf 3252619) (lf 12483674284)) (node (lf 12550856883) (lf 1008927827197264028) (lf 1572928) (lf 12550856883))) (node (node (lf 10403094675) (lf 106115691372719) (lf 62129722662957) (lf 10403094675)) (node (lf 6510092321) (lf 6241787981) (lf 1859795) (lf 6510092321)) (node (lf 1433647) (lf 121510330671253) (lf 3309867) (lf 1433647)) (node (lf 34088551858214) (lf 8523604055) (lf 100067638165556) (lf 34088551858214)))) (node (node (node (lf 1089541) (lf 9224227824150620029082) (lf 9445746397716005126304) (lf 139652204838996)) (node (lf 99516339626117) (lf 1153027620096835744) (lf 13503521126143398363182) (lf 99516339626117)) (node (lf 15369281669) (lf 5302181903) (lf 17114816699) (lf 15369281669)) (node (lf 62126769446959) (lf 6376104027) (lf 3260747) (lf 62126769446959))) (node (node (lf 10134560903) (lf 106115557187765) (lf 1099008066820260036) (lf 10134560903)) (node (lf 100065692762246) (lf 56630151012359) (lf 508967238012370992) (lf 100065692762246)) (node (lf 1035927981531652230) (lf 15101206735) (lf 9445881521099197104318) (lf 1035927981531652230)) (node (lf 16174686353) (lf 6510321693) (lf 3342703) (lf 16174686353))) (node (node (lf 112710479126669) (lf 4362592303) (lf 1108016365720846502) (lf 112710479126669)) (node (lf 6375612443) (lf 114362498449544) (lf 2023669) (lf 6375612443)) (node (lf 7315267629) (lf 14698586323) (lf 3178773) (lf 7315267629)) (node (lf 32988906012708) (lf 6510338139) (lf 1867876) (lf 32988906012708))) (node (node (lf 12013723795) (lf 140200551833775) (lf 7315693613) (lf 12013723795)) (node (lf 106113677893777) (lf 7315628109) (lf 16443547861) (lf 106113677893777)) (node (lf 4228243495) (lf 1098995421161226388) (lf 3326257) (lf 4228243495)) (node (lf 105015642742935) (lf 123710025162959) (lf 123157516910646) (lf 105015642742935)))) (node (node (node (lf 10000343173) (lf 33539064504349) (lf 6913040483) (lf 131955757547606)) (node (lf 810733704834072708) (lf 1459221259950268420) (lf 140203907735727) (lf 810733704834072708)) (node (lf 1368103) (lf 14027448519) (lf 8188166236) (lf 1368103)) (node (lf 11216124826914795126800) (lf 16846135515) (lf 3293521) (lf 11216124826914795126800))) (node (node (lf 11208417415) (lf 106115557138589) (lf 9003074083391570215076) (lf 11208417415)) (node (lf 1269787) (lf 14430101703) (lf 1153054011731837136) (lf 1269787)) (node (lf 96768164659336) (lf 16174948557) (lf 141304358904001) (lf 96768164659336)) (node (lf 3959857203) (lf 105180088500219139439820828) (lf 1179664) (lf 3959857203))) (node (node (lf 113261375783055) (lf 69823216705591) (lf 62129454243941) (lf 113261375783055)) (node (lf 6375858199) (lf 745549) (lf 2007219) (lf 6375858199)) (node (lf 11879686309) (lf 14698569875) (lf 3309861) (lf 11879686309)) (node (lf 846776247694688404) (lf 69825498701903) (lf 100066027552796) (lf 846776247694688404))) (node (node (lf 29139004465171) (lf 35738289143856) (lf 132507057627309) (lf 29139004465171)) (node (lf 105563922071696) (lf 14832738501) (lf 17114783959) (lf 105563922071696)) (node (lf 7449600047) (lf 51682885648454) (lf 3350935) (lf 7449600047)) (node (lf 1107989974220161174) (lf 140202699579599) (lf 139650191573046) (lf 1107989974220161174)))) (node (node (node (lf 11074183301) (lf 35738221977629) (lf 1876069) (lf 131956428636256)) (node (lf 1237015) (lf 15369674949) (lf 1080995317645164718) (lf 1237015)) (node (lf 1324114368627269638) (lf 8781650092566125265038) (lf 2089087) (lf 1324114368627269638)) (node (lf 132504104607919) (lf 53332555817045) (lf 3318163) (lf 132504104607919))) (node (node (lf 9731907719) (lf 851282596235411612) (lf 57731273252903) (lf 9731907719)) (node (lf 119859250946194) (lf 14430036103) (lf 1153054011597390000) (lf 119859250946194)) (node (lf 163831125229612) (lf 15101206673) (lf 141303352131776) (lf 163831125229612)) (node (lf 11289668611578937106450) (lf 123709890928845) (lf 123154966773776) (lf 11289668611578937106450))) (node (node (lf 7674638256168252833928) (lf 8523341879) (lf 1621357445551800420) (lf 7674638256168252833928)) (node (lf 4362346525) (lf 1794255) (lf 2023603) (lf 4362346525)) (node (lf 15906218149) (lf 50583239802900) (lf 3309863) (lf 15906218149)) (node (lf 9002857884217955877012) (lf 6376087639) (lf 125354795368476) (lf 9002857884217955877012))) (node (node (lf 46731190509573) (lf 35738154827808) (lf 1957999) (lf 46731190509573)) (node (lf 55528894275589) (lf 15906480269) (lf 16577650871) (lf 55528894275589)) (node (lf 16040468655) (lf 135804653068439) (lf 3342661) (lf 16040468655)) (node (lf 4228358203) (lf 53332622934096) (lf 125357211287616) (lf 4228358203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18be06f824b04f1 0x18c615683d106ed 0x7ce0f984df03f5 0x75e0eb84d703c1) (w 0x75a0f0c1c103ed 0x14920fdc08f0216 0x18d612f86338a06 0xd7231bc34506f1)) (q (w 0x51a31cc5170986 0x1492132c26504d6 0x13cc154463b8986 0xfdc1c0463d89e2) (w 0xf6c31a463f89ee 0x190e1d684008c83 0x10ce21984d30871 0x15042a185530205))) (q (q (w 0x13a42274439800a 0x138c294464589be 0x132c1bc464789ba 0xdcc26a836a8c93) (w 0xdce0da81e886d7 0xd141af464b814e 0x193e27b83848c9b 0xe22328c5030a35)) (q (w 0xadc1c1c38309ba 0x133c0ed438987de 0x254150836e8ca7 0x195e20b84448cab) (w 0x102232cc5b50b15 0x131c1bb465b867a 0x13ec09384528cbb 0xaf4229465f857a)))) (q (q (q (w 0x174432f85ca8cc3 0xaf41c3465f8b8a 0x199628185208cc7 0xddc333c4c30a41) (w 0x19ae14c83688cd3 0x148a336c34506c1 0x934292466f8a06 0x116430d46718a06)) (q (w 0x19d60d081468ce7 0x79a33bc1b503a5 0xdaa0b8c17502e2 0x90413e41758532) (w 0x159c2cf85908cf3 0x7e233dc13f05b2 0x7140ed467d824a 0x19a2340c08d0cff))) (q (q (w 0xa1a187c30f0626 0xafc0064313835a 0x1a0e08281d68cd3 0x15a609f854d0ad1) (w 0x7da342c4f903ed 0x7040ed46878392 0xb4417882d28d13 0xf14045836a8d17)) (q (w 0x11742e7468d8532 0x724006468f8ba6 0x1a4e09081f28d23 0x4fa34ac26d028d) (w 0x4a409d45678ace 0x1a6629d84bc8d2f 0x13f4160869103f1 0x2ec1cd4691824e))))) (q (q (q (q (w 0x41409e469b86ae 0x6b409d469d8342 0x1a861d7851a8d3f 0x5d2351c39709d9) (w 0x138c29946a5878a 0x1aa614f84348d4f 0x16aa355c4cb03a1 0x123c2d5c2d90cb2)) (q (w 0x1ab6129827c8cb3 0x10bc21a815f08f5 0x56c0af813c8d5f 0xdc2359c47b0d63) (w 0x6d40e746b5873a 0x1ae62d8858c8d6f 0xdda35dc4c10851 0x13240f346bd87a6))) (q (q (w 0x1b060da81e68d7f 0x109a2a5c54d0a95 0x13b22a6c35d098e 0x22433f46c3838e) (w 0x1b160e381468cff 0xa22363c5030a2d 0x118c2fa46c984c6 0x11dc17046cb8be2)) (q (w 0xc5e25e84b9062e 0x56e25e815b096d 0x51a25bc4b708fa 0x11ac28c46cd8a1e) (w 0x1b4623085168d9f 0x15162a385450009 0x151e0c0817b050d 0x132e0e984cb06bd)))) (q (q (q (w 0x12e425e82f508f9 0x1b56108851a8da7 0x145a36bc2210a35 0x7040ec46d985da) (w 0x48e09181468db7 0x4fa36ec1110db5 0x130c28b45658aca 0x130421346df86be)) (q (w 0x16362c682d88dc3 0x51a371c22f028d 0x1764119c23b0466 0x1b9e261851a8dcb) (w 0xf2c29946e986ba 0x5760ae81da8dd7 0x12376c4c50a49 0x10022a0c5430a82))) (q (q (w 0x27c1be45438756 0x1bae28086ea8ddf 0x10d2378c24b03d9 0x118c28b46f3854e) (w 0x16e026805a8deb 0x146a37bc3d50805 0xdaa37cc1d1098a 0x72427646fb854e)) (q (w 0x92c36046fd86a2 0x1c0607084008dff 0x1462381c34d0709 0xdda382c46b044e) (w 0x39c20047078986 0x1b8e11a86e28e13 0x9fa385c3af0e01 0xd341b7470d8442)))))) (q (q (q (q (q (w 0xf9c12985248e1f 0x1c4e1d9851a8e23 0xbd425c47158452 0x131c2224717897a) (w 0xa240ce86e28e33 0xecc326419d851a 0xa3c0d382648e37 0x120429041a78512)) (q (w 0x1c7e1d9835e8e3b 0xe02390c3ef0701 0xe1a391c35307d6 0x13fc055872586aa) (w 0x9a41f8852c8e4f 0x8e40a3472989fe 0x105c223472b8462 0x1cbe28187128e5b))) (q (q (w 0x1cc601c803b03f1 0x1022399c0fb03ad 0xc6c25047358792 0x122c246867a8e6f) (w 0x1cee1f386348e73 0x1caa39ec19f0519 0x1cfe146828f04ce 0x67c0a3872b0d91)) (q (w 0x1112364c73f0352 0xcd420947418982 0x1d1623185188e87 0x51a3a3c39d06d5) (w 0xa3c13182670352 0xa4416647498512 0x13e413481f48e97 0x5c00c81d68e9b)))) (q (q (q (w 0x1ca629c87288e9f 0x114a3a8c3e70c65 0x13a40ec47538066 0x13a40ee475589a6) (w 0xcf425e475789a6 0x152e2a580048eb3 0xe0a3adc3eb0705 0x4b40fc475d87e2)) (q (w 0x9ce10282728ebf 0x77234ac26f0d29 0x7d23b0c4f10226 0x6040fc4763830a) (w 0x7820c0c1c103c2 0x604139476589fa 0xb04169418183c2 0x5760ae81dc84e7))) (q (q (w 0x1cca327c3f10c9d 0x105c22447338422 0x1c4628187108ecf 0x6060e0818103b5) (w 0x1da613484f903c1 0xb4a3b5c6cd0a55 0x2c059476d867a 0x20438f40b3816a)) (q (w 0x5040a2823e816b 0x1dbe272852a847f 0x1db23b8c41b0899 0x125c36647738582) (w 0x17823bac5310a5a 0x9042964777844a 0x1de6262850103d2 0xa5c16c86b90af5))))) (q (q (q (q (w 0x1dee23184690d73 0x1df611a81a9051d 0x14be29784d90a61 0x1a5a298c4df0ca5) (w 0x13bc35446538086 0x1aa627786f28d2f 0xc3a378c0a70de1 0x1524002430f87c6)) (q (w 0x15262b0813e800b 0x6fa09fc563027d 0x15cc0df45618ae2 0x158e2c482d8837f) (w 0xb622b8c58b05b1 0x164416c45738b1e 0xb662c982d88b13 0x152220cc5a10831))) (q (q (w 0x16cc2b145498b66 0x4fe2da813e8ac7 0x10622b8c5b50ae1 0x16c42aa44198b6a) (w 0x15762d8855c8aab 0x160a2bdc5b10af5 0x16c42b045838b62 0x15ce2d685728ac3)) (q (w 0x16122bec59f0af9 0x167c2cb45858b3e 0x162cf80048b17 0x15622c4c59f0b11) (w 0x15dc2a845598aee 0x15be2bb856e8aa3 0x15de28e8461086d 0x163e19e829f05a9)))) (q (q (q (w 0x164612580a703d1 0x164e09384fd08a5 0xfb42cbc3f305c1 0x4e40ab81148b3f) (w 0x192a0abc1290ca6 0x8f40ed45a184be 0x8f6272850f02ba 0x1a122d6c1b503a1)) (q (w 0x94c13c45b18d2a 0x16d624884b88b67 0x9f2342c1b50b21 0x42c0ee46f3832a) (w 0x8f6268823c8eff 0x1e0622c845d0c51 0x1e0e1f983330811 0x18ba3c2c2250c5d))) (q (q (w 0x49c2274787843e 0x7623c5c4910f13 0x15e414a478d803e 0x10a426085168f1f) (w 0x1e4e12082848f23 0x1e56191832705b1 0x7a23cbc3cf0801 0xe7c3cb4799837a)) (q (w 0x97c1ed8526873f 0x1e76049836c8f37 0xdb23cfc2b70c7d 0xc9c20247a1812a) (w 0x1e9612c85248f47 0x10123d3c463084d 0x15d411647a98752 0x118c1d48790845b))))))) (q (q (q (q (q (q (w 0x1eae283851a8aeb 0x13dc29947ad8436 0x195627986548f5f 0x1ec60b5816d0a45) (w 0x165619685630b29 0x1ece27d82bd0701 0x1ed60b5816903d9 0x15323dbc14d0a39)) (q (w 0x1eaa3dcc46d0526 0xa422447bb842a 0x5b40b4872c8f7b 0x1f0620b84288f7f) (w 0x12f23dec0270f79 0x105c21347c38922 0x91c28585248f8b 0x1f2615e844c8f8f))) (q (q (w 0x9e23e5c4170f79 0xd343ce47cd848e 0x1b8428c479d89e6 0x1f46011800c8f9f) (w 0x1f4e10a824504f1 0x14fa3dbc14f0f6d 0x1f5629685330922 0x18ca3ebc34d0cc5)) (q (w 0x13fc0f047d987b6 0x1f761e586328fb7 0xf1a3efc24f04f9 0x18e23f0c36f05ee) (w 0x123a3f1c2e505d2 0x124422745af8b5e 0x1f3610a87cc8fcb 0xe1a3f3c2f70195)))) (q (q (q (w 0x1fa627f82bf015a 0x19ea3f5c2990599 0xd1c1ae47c78f8e 0x14dc13287748fdb) (w 0x67c132876a8fdf 0x1a223b5c5370352 0x1fc627982370126 0x12443b584910e2d)) (q (w 0xd343d947f38a6e 0x1fd615e82d28f67 0x10123fbc3a90801 0xebc20043298652) (w 0x6a40cf81468ff3 0xea4231854c8ff7 0x1ff604a800c8a9b 0xb823ffc23703ad))) (q (q (w 0x1e542024801856e 0x201617284269007 0xb5232ac34d0ca9 0x141428b429d853a) (w 0x2026111827e900f 0xb4a3fec08d0ff9 0xb2a020c0410682 0xb2a405c2d30036)) (q (w 0x2341b7480d8552 0x1e363c681da901f 0xb32408c187093d 0x2b41c14813805e) (w 0xaa41664815857e 0x12de24a84b6902f 0x2066049823303b5 0x40240dc3190941))))) (q (q (q (q (w 0x6343ef45598ab2 0x20763df827c8fbf 0x169a40fc02b0565 0x208623882970afa) (w 0x208e1af81550026 0x209623682930c71 0x209e124811903cd 0x1112414c11b03d5)) (q (w 0x100a415c309060a 0x4840fa482d87b2 0x20c61fa8380905f 0x111a419c10b0279) (w 0x1404260853308fe 0x88428c48358a36 0x20e60768542906f 0x199241dc32f0821))) (q (q (w 0x13f43af483d8902 0x20fe23187ce8ebf 0x1dae27a84910ed5 0x12fa3a9c0310ea5) (w 0x88441f484188e6 0x1c2e1ed870a9087 0x21163be82650511 0x18da423c3d50c6d)) (q (w 0x15e414b4849814e 0x13402f45798a82 0x21361ea83fe9097 0x7d2427c2390509) (w 0x44421848518c8a 0x39c37b485388ea 0x215e20d843090ab 0xe1a3b1c1870ec5)))) (q (q (q (w 0x121c2904859869a 0xc3e187831490b7 0x1b3218ac34d06d1 0x1a54297852d0ec6) (w 0x217e14f836890bb 0x1c52430c33d097d 0x8ec36e47158a06 0x105c22b842890c7)) (q (w 0x88c3db827e90cb 0x219e19e84108f6f 0x21a61c7839106bd 0xdb2435c41b09d9) (w 0x1f42436c3690042 0x1f460eb81db038a 0xdaa380c3d50e01 0x1132437c0910542))) (q (q (w 0x21c627a84990572 0x14a2439c10d03ad 0x14ba43ac4f50922 0x21e624a887787e6) (w 0xdba43dc2250ca1 0x13ec331487d853e 0x21fe0d681348cc7 0x2032440c2290b59)) (q (w 0x1554081480d9016 0x13bc1a6887c9107 0x221e20d8696910b 0xdba444c29f0865) (w 0xdb2445c36d05ee 0x88413c47e18fc2 0x223e12580e7111b 0x14b2448c47f0889)))))) (q (q (q (q (q (w 0x103a104c20d0412 0xe41c2420d81e6 0x39c13e48938702 0x204429648958496) (w 0x6bc25e48118a52 0x22661e9883c912f 0x133243ec4ef10f9 0xcc416a489b836a)) (q (w 0x13642718892913b 0x22861e58634913f 0x19ba451c3350815 0x229e12f88a58902) (w 0xdb2454c29f06d5 0x3a413f48ab86a2 0x58e0b1847a915b 0x10d2457c35110f9))) (q (q (w 0x14341cd48b18836 0x88c36748b387da 0x22d611081ce8d9f 0x10ca45bc3310979) (w 0x125425e48b981f6 0x22f61d4835c9177 0xc5245fc0e704f1 0xd4c1c24315853e)) (q (w 0x230e19e82d49183 0x7e2462c1270271 0x13c40ee48c7824e 0xaa2464c10d0382) (w 0xaa6165880b05f2 0x14d416d8333096d 0x232e32481ea896f 0x233608681c303b1)))) (q (q (q (w 0x7d233ac1990ce9 0xd141bd48cf89fa 0xc6c01982c691a3 0x113218dc2cb05aa) (w 0xe3c16c48d389ea 0x13ec3eb48d585de 0x1b0e27e86c28faf 0x95e12b825d0cf5)) (q (w 0x111422481730239 0x235e20d85928893 0x236603d80830a95 0xb82374c3a90dd1) (w 0xc5246dc32f066a 0xd4c418431589de 0x8a4350483189ee 0x89c28d46a18a06))) (q (q (w 0x19ae1df866a91bb 0x1472441c8830ac9 0xc7424f48df82a6 0x237c0e748e18312) (w 0xac1bd48df844e 0x20ba471c0a903d6 0x2543bf48e584ce 0x2b433e477f89e6)) (q (w 0x239e06f82788cfb 0x99c34948e9844a 0x49403680b091d7 0xde2476c1f5041e) (w 0x13ac0ee46678cce 0x1f2620d87c891df 0x1912478c1050269 0xf4c29048f382fe))))) (q (q (q (q (w 0xea432648f58a06 0x23e6238851891ef 0x2336278822f1199 0x1df437182650e79) (w 0x125445b473d908a 0x2116083813c8efb 0x7d245bc2f5085d 0xe9c3d148fb838e)) (q (w 0x23f61088286874f 0x58a47fc5010a59 0x14d43c1416385fe 0x1d9e22c876685ff) (w 0x1e2a3c1c4590e59 0x13c4431478b89ea 0x217e277885e90c7 0x19f23d0c4f30f41))) (q (q (w 0x11643e0467d89fe 0x20961d888248f83 0x55a3efc0e30fbd 0x13d43f94157800e) (w 0x206627988188fe7 0x1e9a39ec5370e79 0x64c40447a788ba 0x217627c885c9013)) (q (w 0x2723eac4f50fa9 0x115204dc09b0012 0x55a04ec45109b6 0xec43dc41578086) (w 0x11561d887e288a3 0x74a392c0650e49 0x162c2d347b981fe 0x5ac35f84468b17)))) (q (q (q (w 0x13e427646bf82da 0xf0407984128fc7 0xdb2480c53b067a 0xd4c1c549038ffa) (w 0x6f40f5438b89ee 0x1b641ae41bd8146 0x153c04249058762 0xebc28e49078a82)) (q (w 0x10a426383789213 0x243624d809c9217 0x1d12432c46310c9 0x16e235dc4630d76) (w 0x241a2dcc0e101ca 0x103a487c0a30152 0x12ba19dc33b0786 0x216a488c16902e6))) (q (q (w 0x49c3a6485b8986 0xbc01983829227 0x13ec15e8722922b 0x14241ee8520922f) (w 0x161e2c382b49233 0x246e1ee83e30cf5 0x247626984e706e1 0x247e2f884590be5)) (q (w 0x159a490c2530fb1 0x64433d4923800a 0x18ca493c595124b 0x106c3c4492984a6) (w 0x24ae46c82d88f13 0x472002c0050aad 0x1fe208ec5650aba 0x3bc145455781da)))))))) (q (q (q (q (q (q (q (w 0x9a432585c48abb 0x2ac1c2492d8482 0x173a497c35509fe 0x135c2308463086e) (w 0x16641db443789d2 0x4421c45998ac6 0x12aa21cc1cf03a2 0x121e2438521060e)) (q (w 0x241a498c1cd0859 0x5b4247490780c2 0x16c409086c4891f 0x20437c45b183e6) (w 0x1a5429949338766 0x231e27e88c6926b 0xb3249bc3a90e11 0x24e6150836b002e))) (q (q (w 0xd7a49dc4fd0f11 0x1f741c2493d8752 0x16342c182b4870b 0x133c26f878c8fbb) (w 0x25060728404927f 0x148c31983e10e71 0x2516235867a9287 0x161a4a3c4f50a55)) (q (w 0xaac377454b8a96 0x19c006458783fa 0x1bb40f340218042 0x1bbe06981ec80cf) (w 0x7d24a4c22104ed 0x6cc2c8494b8382 0x5440aa84288367 0x84c10e8568929b)))) (q (q (q (w 0x254626b81f4929f 0x254e08085550ac9 0x255628283a30a2d 0x24a24abc18b04f9) (w 0x121433d49298796 0x256e281851892b3 0x19ea4aec3a10e71 0x1482233c46708ca)) (q (w 0x1fb21ebc3d70916 0xcfc205495f8746 0x14141c7851692c3 0x141c10c851892c7) (w 0x259e21281ce92cb 0x9da0a6c14d0cf5 0x19b24b4c2230326 0x4fc2ad496b8522))) (q (q (w 0x145c17384aa92db 0x25b408f42e788d2 0x25be173867a92db 0x91e12882470acd) (w 0x1bea128c3451209 0xb2421946fb8122 0x241606982788593 0x111a4b8c0e304f1)) (q (w 0x120438e89738982 0x29c324859092eb 0xeb4194464987aa 0x211e05388468653) (w 0x111a4bbc0a71195 0x19ea4bcc16f02ee 0x15123efc7df064a 0xc1c257497b8106))))) (q (q (q (q (w 0xcfc42544af8622 0x36c2e680e30b6e 0x241e01489069097 0x1992389c2250e25) (w 0x25f61f18377061a 0x25fe1d185050a35 0x6fa4c0c46f0a31 0x141c47c41bf8402)) (q (w 0x141c28c42018b4a 0x23e612685228b4b 0xb2a4c1c2231301 0xfb41704985867a) (w 0x169610a85a4930f 0x51a4c4c12d08a5 0x7dc4c5c26304ce 0xc1418684aa83ef))) (q (q (w 0x1e9628587a4931b 0x16224c7c0e10a85 0x1bb429081bf061a 0x7fc29241bf898a) (w 0x13e40fe450b8a16 0xec41d1858c9323 0x91412785649327 0x17f44c28602932b)) (q (w 0xd8417585788c07 0x131428b499786be 0xddc00989069333 0x241e1a2863706ba) (w 0xbb4258498f931e 0x20c25786b905ca 0x12444a342e587be 0x112e39c844a895f)))) (q (q (q (w 0x266e27a841b0fc9 0x267627c82690a59 0x267e46c83e505b1 0x1ae24d0c40d0b99) (w 0x28c3cc49a38002 0x269628085288f33 0x75a4d3c41b085d 0x1ccc28e49a98dc6)) (q (w 0x152411647338f22 0x26ae3b18934845b 0x17542e985351341 0x26b612a867a9343) (w 0x26be29c85370c3d 0x41411a84d10db5 0x26c60e0885d133a 0x1fc03c82b10a89))) (q (q (w 0x11441af858d06f6 0xb824d9c0a7068a 0x12dc29487170a1a 0x26cc2e884f50922) (w 0x6b439e80f30b82 0x14e44d885c5083e 0x193403a87328e2f 0x173438b85d308c6)) (q (w 0xf941ea83cb0b8e 0xb8238bc5d507be 0x268419d84950776 0x1cb24d9c5cd0ba6) (w 0x244c3a685d1022e 0x267429784e508fe 0x1cb629c85c504d2 0x238c228892b06bd)))))) (q (q (q (q (q (w 0x17342e1872d036a 0xf941ef83450b8e 0xf2c38b85d507aa 0x1cb623187328e2f) (w 0x2364399c1b511c5 0x26d611a82649257 0x8440ee84370a39 0x173c439810d09e2)) (q (w 0x1d41a2835d0522 0x8d426f87ee886f 0x434278887303ba 0xf2c21b85d30b9e) (w 0x10de38b85d500ea 0x19324dbc1210dc5 0xbb44a24437886e 0x146c28e81670a0e))) (q (q (w 0x9924dcc2110e56 0x6b429784b908ea 0x3cc29c85d31366 0x24b414549b38b9a) (w 0xf7c17289b90316 0x3cc4d9835d07ca 0x170c29c80810b82 0xf541e585cf0b9a)) (q (w 0x1c5c21b83450baa 0xa3c0d0826485cb 0x11d421844378512 0xb9432647178212) (w 0x42423a843285cb 0x1d5c10885769367 0x15de08684f110e6 0x1dd2172c2e50b8d)))) (q (q (q (w 0xa32439c4f90d2a 0x19d24dcc2650cea 0xa26147828904c6 0x16c40a381c711d9) (w 0xd14495428f89f2 0x24ae212810291db 0x179c4ddc2210a39 0x15de2bb85f0937b)) (q (w 0x170a4dfc4c5039d 0x1e1404246d78dae 0x15442e2824b0f32 0xd7400983e505b2) (w 0x19341a282e50396 0x13142c8408587be 0xa4403a857704a2 0x2141a2835d0526))) (q (q (w 0x17c2042c64d05ca 0x73c07d84250866 0x884230851b098a 0xd7414885e7137a) (w 0x15461a282e5010a 0x237c0e784250871 0x1ccc0da89bb0442 0xd141ae835f00f6)) (q (w 0xb9404285510b86 0x10e40a58276810b 0x8742b34551839e 0x58443042138426) (w 0x217408281a503ae 0x173c39685d30a6a 0x23240e085cd0baa 0x193403a83d50796))))) (q (q (q (q (w 0x8844b34085810a 0x1b5c2e184c51376 0x214172835d0aef 0x22e40e745e7868a) (w 0x26ec11084610f0b 0x1b5c2e185cf098a 0xd14172835d0522 0x146a042c5e7010a)) (q (w 0x13143c242e5937e 0x10aa2f3c4610a36 0x2042e1442b882e 0xcac2db46d78b82) (w 0x85433d4785880a 0x9f413c818d0322 0x3c42e385b70496 0x10da0c8c0db01e6))) (q (q (w 0x259e2e382370a72 0x5cc13b85150959 0x25a40dd867b0f6a 0x259c12585910de2) (w 0x29c2e681911342 0xf941ce83cb0b8a 0x1704042838f0762 0x6461ea80850766)) (q (w 0x22c2216c4630859 0x173228ac4f1021a 0x26ac147459187aa 0x75c26881050d2a) (w 0xa3e27c81c10d12 0x1b943dac695105d 0x1b9627c81c10476 0xbc34a81050271)))) (q (q (q (w 0x3409281f903ea 0x1b940fd828f0112 0x1b9627c81c106ea 0xa3c11d87b50465) (w 0x1b92147c4f90382 0x6441e580850766 0x4ca372c59101e6 0x90434a810512ae)) (q (w 0x2c4092802f03ea 0x7e43dac1c109f2 0x23c372800d024a 0x13e41e5828f0112) (w 0x36c1ba81910382 0x171c29c89b0851f 0x16461e585910322 0x9bc34a82330d05))) (q (q (w 0x8cc03680c88d07 0x7d409281210162 0x70427c868303c2 0x22c607185b68dcb) (w 0x41409981a30f6a 0x7e40fa802f0d2a 0x224047800d024a 0x170414785910dca)) (q (w 0xecc27c81c106ea 0x646042839d0322 0x10dc11882391371 0x6442e142318a72) (w 0x2141d485cc8323 0x96c11389ac851f 0xb64476864b0b5a 0x66c0d281468b23))))))) (q (q (q (q (q (q (w 0x8c607982308dcb 0x24923dac5c10b8e 0x9e413f85b7049e 0x23b606d80f10fa6) (w 0xaac15888d70ba1 0x210c05285cf06f6 0xe3c1a2835b133e 0x1512052c3b10b8a)) (q (w 0x6e400a87451346 0xd840e881d5098a 0x88447689a1014a 0xf2c1a283b11326) (w 0xfec042838f073a 0xa3c3da85c107ca 0x29604283b30322 0xec41c783e50b21))) (q (q (w 0x2160c880a5010a 0x296278810d0db5 0x23da042c0850ba9 0x64604283a9131e) (w 0x9a42d881a1109d 0x1b5c2e280db013e 0x72c47b87f70c6e 0x24dc04281910b8e)) (q (w 0x6460428849010a 0x1732147c6950b61 0x232430d42b18f6a 0x1da42e343e58bd2) (w 0x18dc2e285c3013e 0x16460428849010a 0x9ea2d8c9070c99 0x173c2e880df0f7e)))) (q (q (q (w 0x16c41208565044a 0x23240f088c70292 0x171427c81c1051e 0x151403a85910f76) (w 0x4c03083770052 0x27c326834506ba 0x3213dc0850c6e 0x17042c8c089011e)) (q (w 0x4942e086830b63 0x13e40e081e103f2 0x18dc04f83b30b8a 0x9ee2e1808504f6) (w 0x9ea2f4c5050725 0x265a13dc0851092 0x6e400a8519084a 0x7440ea8361098a))) (q (q (w 0x3f40e741b9868a 0x2d415847b5843a 0xac613d83450322 0x62c2db804b1095) (w 0x265413c827701c6 0xd1405a85c10292 0x8840dc80830a8a 0x26ec17682968f7f)) (q (w 0x72c1a2835d0aee 0x164c27489908aef 0x264c15685d1024e 0x15fc3df86950aee) (w 0x18404188d90a8a 0x27c11081b90b8a 0xd141bb80290556 0x9ec15880850c6e))))) (q (q (q (q (w 0x175404288490322 0x6460e088c6810b 0x6e6124818f04f9 0x231c13dc4e90b25) (w 0x6d411081d08563 0x47e0b7811e8aef 0x233a2bfc3e70109 0x1b8c2984593824e)) (q (w 0x17140f981e10242 0x27c319824100ea 0x15fc42480850c6e 0x133422087dc8f7f) (w 0xa405081bf0883 0xd141bb8521061a 0x2840f284408143 0xddc2908029061a))) (q (q (w 0x193431b83b10746 0x2141a285030c66 0x6fe08b89748143 0x171c2bf87bf0141) (w 0x19d409e40a18b86 0x1a7a0f2c10d119a 0x1c440504441824a 0x122429140a1810a)) (q (w 0xf961f285ee8c9b 0x13f446b87370f11 0x91e123866e8f13 0x123e291848f04ed) (w 0x1b22207c333081d 0x5449546c98a76 0x88428c81d502a6 0x212624484ac8f7f)))) (q (q (q (w 0x1ec04185451325 0x1d22425c36106ba 0x1a4c079872b0a76 0x17342e285c10ba6) (w 0xad43df883d0c06 0x264c1d485550b06 0x140c04f824106b6 0x212c14882ab016a)) (q (w 0xddc0148665061a 0x20c491430d868a 0xd7c46e850b00f6 0xa40bb830d0ca2) (w 0x18cc31b83770cca 0x28404283450a06 0x1a44158430d8afe 0x2842d080848563))) (q (q (w 0x6643954085861a 0x114a050c2890e7e 0x58c01242898e62 0x7dc0c040258866) (w 0x8b20aec1c102ba 0x1b8a0c0c17702aa 0x1c22116c1c111ca 0x12043a0430d87aa)) (q (w 0xa1607782848aab 0x21222bfc6e10de9 0xac2a545838f62 0x16860b381468a97) (w 0x75c0e18105028d 0xea4186460383b6 0x1a4e08c84468d23 0x11a44a24485890a)))))) (q (q (q (q (q (w 0x1c261e182e08dc3 0xc24256473f8776 0x3cc05044b18962 0x125c0cd87588143) (w 0x11cc14d84328337 0x8e424b86d28e83 0x63c42442398e56 0x1d2623f809c8da7)) (q (w 0x1efe1f182ad06f9 0x212608782a30865 0x9608782a30049 0x136e26784db0869) (w 0x18dc0f5830b0a95 0x322a5c34506f6 0xe8c33d47318e62 0x8443c9484b8762))) (q (q (w 0x213e19b84be8f27 0x1702154c2a910c1 0x46c49148c78766 0x2376155874891b3) (w 0x24ec3c4818703e5 0x541b048e5824e 0x32a0e9c1d3132e 0x3ec21a48ed8422)) (q (w 0x249603281f8920f 0x12f2495c4930139 0x44c21a49458926 0x71c46749578546) (w 0x25d633a813a92cf 0x263e30f845d0c35 0x2724c8c49b089d 0x116c31149938572)))) (q (q (q (w 0xae449546258c4a 0x51c09189909257 0xcc44a2499189ea 0x265608b88dc928b) (w 0x2562109c18f0425 0xfd41c549598906 0x265e0e0877e8717 0x255a3e4c4fb0f91)) (q (w 0x13e449a495789e2 0x1b2607986c8926b 0x66a4cfc0490049 0x13cc481419b8a6a) (w 0x1afe08c86be9207 0x24ca11cc5370471 0x117439649338452 0x268607685c08e5b))) (q (q (w 0x64e0c9818f0ad1 0xc5e37283171321 0x268e31384590c55 0x149a339c6730c39) (w 0x13a423f81fd0482 0xaac04f8453013a 0xf4c27e86bd06f2 0x26ae21e83768d7b)) (q (w 0x26c62e784590ba1 0x18924dcc4590bbd 0x11742f146258f02 0x61c3c445e38bbe) (w 0x1e2600f836a8f03 0x9f2153c2a70d52 0x51a109c2790426 0x43c354417d82fa))))) (q (q (q (q (w 0x2743228586937b 0x18ec290824108fe 0x13f41e986bd0986 0x161e3c0893a8a43) (w 0xf741a585090725 0x14260db81d08727 0x199a31dc33f05a9 0x22c0064667932a)) (q (w 0x7ac015837c8d7b 0xd2c1bc40a98152 0x15042a780868f03 0xbc418c82e08a83) (w 0x16be2b485ae932b 0x2a6054825b12d9 0x96e26e84eb03e9 0x48407c804b0275))) (q (q (w 0x2706053837c89bb 0x21d24e1c10503b1 0xcbc20449c587da 0x27260328096938f) (w 0x17024e5c3350811 0xb824e6c40101c2 0xab432b49cf8532 0xa43ee49d18906)) (q (w 0x2462014c37706f2 0x90c4b649198902 0x25b61b981eb0492 0xb3a2afc5850abd) (w 0x116c2e949d3853e 0x11642ff49d58ba2 0x98c4b349d78c02 0xcc165496792ea)))) (q (q (q (w 0x87c47349d985aa 0xcc419b82e0843f 0x2586078896091cf 0x276e42f84e70d2d) (w 0x252a4eec62f0be5 0x15024a5c12709fa 0x5fc09b454180c2 0x48c0a387530c8a)) (q (w 0x137c0e281c3001a 0x5fe12088ce826f 0x138c4efc3f10701 0x1d824f0c4ff0e52) (w 0xea428d4761812a 0x27961a6838093c7 0x832249c4930ee1 0x13541c0420d8a76))) (q (q (w 0x1aae355835e8ee3 0x19724f3c461106d 0x7f232ec82b060e 0x133c4a8482b8076) (w 0x26761f6899c92a3 0x271a4f4c2b70701 0xfbc4f449c787de 0x27ae405800c93d3)) (q (w 0xcbc15b8815125e 0xfbc41d49ed87de 0x1dc626787709077 0x277a4f7c25f06e5) (w 0xb0c46949df89ee 0x2ac00649f18932 0x10e24fac0ad13e7 0xdda4fbc46b08c6))))))))) (q (q (q (q (q (q (q (q (w 0x246a46ec66511ba 0x159248dc223042a 0x222a4fcc7b70f76 0x1aa24fdc4d709d6) (w 0x16523abc1130eae 0x1ca2cac18d031e 0x1ce1aa81c90156 0x27f626f84eb0701)) (q (w 0x2c24ffc0850bf5 0x279c2194a0180ca 0x7540e880fb098a 0xfd417049e78442) (w 0x241612089049407 0x28161b5839d0a39 0x2812074c0e9032d 0x228a502c291084a))) (q (q (w 0xc2c33d48a38786 0x25ee03d897a940f 0x10121a4c34906bd 0x1d0a06ac3ff01aa) (w 0x207c2224743877e 0xe84403481f888e 0x28261f88702900f 0x1c7e1d986e70e3d)) (q (w 0x1982505c35b0a39 0xf043ce4a0d89f6 0x283e1dc885e8f3b 0x11840b188ed0a31) (w 0x200e1cf880282c7 0x1d1a476c4f306d1 0x3f44df474780ea 0x1f8a508c705044e)))) (q (q (q (w 0x160c33d47e38382 0xed41d2821b0456 0x28561f788929427 0x234a50bc3eb1125) (w 0x1384286850f062e 0xc5e29a88750922 0x1aba469c1250265 0x286616588b7916e)) (q (w 0x15a4370822b0a31 0x1da401b874c9437 0x284c3a247698382 0x118c28186c7090e) (w 0x105c4bc881c9427 0x215e2778856903b 0x8ac1d283b50cf5 0x23cc3014a1d8436))) (q (q (w 0xb0c249460383b6 0x1e2601187888927 0x1d12479c1b51169 0x1b140fb4a1f898a) (w 0xf141de82e08d8b 0x13ec16187209443 0x1c86279880e8587 0x203e0aa814f04fd)) (q (w 0x49c4ba81c70b25 0x19403680c49447 0x2fe1cc80be944b 0x14721ccc3510e41) (w 0x22b2235c22b08d6 0xfac4604721844a 0x261615e8984915b 0x1aca513c3bd06d9))))) (q (q (q (q (w 0xa8c42482d5066a 0xd44046836c8d67 0x1a4006484989e6 0x14d43e1401f803e) (w 0xea422a840480d3 0x28ae23b884e9453 0x28b616d82df078d 0x162517c2eb0b31)) (q (w 0x61c0a341898312 0x28c60038096830f 0x12fc25e8161030d 0x11fc3324187840a) (w 0xedc28b4a338eb2 0x98412c8a1b0dc2 0x15ce16c85730b36 0x115c3e2459b8a06))) (q (q (w 0x210251ac4631437 0x13ec2494a37866e 0x269e23989a68927 0x10120c4c31d0311) (w 0x245c17040eb81d6 0x21d629b8874863b 0x18fa51cc25f0cdd 0x1ef4414463f8c8e)) (q (w 0x20a600986b88f7b 0xaf420d818508a5 0x127624e84a109f6 0x225a08ec02b0239) (w 0x6c42ae44a18682 0x145c0c086648363 0x140c319865103fe 0x157627b87ee8303)))) (q (q (q (w 0x13fc0e480ab03f1 0x10c15d89d2912f 0xd44045837093a7 0x254a51dc4ef053e) (w 0x24435e4a3d929a 0x28fe1df82e08123 0x28c2520c1170ecd 0x841cd4a318016)) (q (w 0xfbc170402186d2 0x14344084a4387d6 0x28fe1dc8a3e948b 0x27da523c02f0019) (w 0x146c28e84c10f7a 0x6d422d85ad00ee 0xc1432e49f78452 0x8140ac817c8cbb))) (q (q (w 0x1f920bec13302b3 0x15223f2c4d3099e 0x2622524c24f048a 0x1a8a525c4fd0582) (w 0x814344435786ae 0x8140388764840b 0x1d92038c4f100d6 0x81c105868900ca)) (q (w 0x106c27e807109da 0x1b6a038c4f10382 0x51c088843102c2 0x1c4278841b0256) (w 0x4ac0e089248257 0x5840ef420589fa 0x81e27881110862 0x8141038763028d)))))) (q (q (q (q (q (w 0x13f4038812b089e 0xa22038c1c10836 0x70420d84fd025a 0x106c4ab8071001a) (w 0x4ae278885280e3 0x32096c6a90019 0x2622089c12d0226 0x1b72096c4fd058a)) (q (w 0x816278898b0dc6 0x23ea105c0ad0ebd 0xef451842898d2a 0xb161a7836f06d2) (w 0x144639b81450a21 0x1a8e1a383a30bd1 0x10f42e8812711b9 0x2141a283770cca))) (q (q (w 0xc441c78658887b 0x1494291816d0952 0x140c41b82ef04ee 0xb5232cc2210ca2) (w 0x1b7614c86a9866e 0x14740b582e90cf5 0x1edc3dd827f04f2 0xad42af811e8e6f)) (q (w 0x123c17785aa823f 0xe3c28186510a32 0x18cc18885030a36 0x143c4c842b58cde) (w 0x13bc435448f89c2 0x157e27b8a088a1f 0x140426088910a65 0x9dc0a785188b57)))) (q (q (q (w 0x5dc332414f8446 0x13cc340475f8c66 0x1d9611a89c28d03 0x1d5a429c3bf1395) (w 0x14344ce4757812a 0x23761a98a1690d7 0x61a102c2670409 0xfdc31f418782b2)) (q (w 0x47e015811e8c7f 0x1aca492c3d51399 0x117450946b38092 0x16562ca89269313) (w 0x6144ea853b0eb1 0x19d411a86e30246 0x19d44784123919a 0x49c4a582631316))) (q (q (w 0x249e19e806891e3 0x8c440d874b0cd9 0x10c1ac80750132 0x134c2294099801a) (w 0x8bc04c86030a62 0x194c4ba809d0332 0x79431282c10252 0x266042800d0086)) (q (w 0x4d2229c68f0109 0x23340ec86750246 0x71422984f1021a 0x1a3a04cc0850132) (w 0x21404c804903ca 0x1ccc05181d28133 0x27c47285c5036a 0x2144ea841f068a))))) (q (q (q (q (w 0x1ae400087dc8247 0x48c46886370616 0x27542e183a30876 0xd7c175868f083e) (w 0xd1404282310cda 0x2641ac809b00ea 0x144c0b184328003 0x3cc33b85ad01f6)) (q (w 0x1a3c2e085c30b8a 0xd7c148839d0e36 0x264000808506c2 0x29c2a5409b868a) (w 0x170c03d8083036a 0x171404285d308b6 0x233a04dc0990136 0x161c525800d00de))) (q (q (w 0x48e20d88e5024e 0x116c2e7899f0ba2 0x1b5c2e9823108ba 0x34037874c82c7) (w 0xac409381231496 0x21404d89d50836 0x28414080c88247 0x1b403788cf01e6)) (q (w 0xac409385e3001a 0x48c312871b02ae 0x26c0b1835f073a 0xd1404280990002) (w 0x266083898a80df 0x267c31288c51446 0x21404d806f0092 0x25ac4f340018002)))) (q (q (q (w 0xd6c2f389ba80df 0x171a04dc2210522 0x24140fe406f80de 0xdec1bb81c9013e) (w 0x13f452582ab001a 0x28620d88d7024e 0x88405086850b89 0x1bc03a899f0b8e)) (q (w 0x2144ea8001068a 0x81a037c0850d1e 0x19b423d80750366 0x10c4148829b0b8a) (w 0x13c4086851500e2 0x171c4ea85c30836 0x114c0378001010a 0x4dc03a81dc8003))) (q (q (w 0x106c4ab80010256 0xa4433684f1021a 0x140c44d406f8a2a 0x2861a285c50b86) (w 0xe34091c3e30ae1 0x140c170843d04a2 0x106405088d70572 0x107c252845f0b46)) (q (w 0x1d04042806f0876 0x21c44c3412b8002 0x1d0409585d5062e 0x48a095c0010836) (w 0x140c050843d04a2 0xf7421e41238baa 0x2862ea81230142 0x28403481311335))))))) (q (q (q (q (q (q (w 0x168c20c833d0256 0x21400084a508be 0x1be037843b083e 0xd7a050c98b0b25) (w 0xa2091c35d1052 0xa6c4d3412b87ce 0x255441187ec826f 0xd1416b83a312fe)) (q (w 0x14d428689c482af 0x9444be812282c7 0xd142e085030766 0x74e39d85c48367) (w 0xeec10641e58baa 0x51c46685c2840f 0x6b425f8475016a 0xcf410385c10336))) (q (q (w 0x234205ac3ed0a6a 0x21405386f1087e 0x79405a85c70ba2 0x17141a2800100de) (w 0x11d40d28860816b 0xfb429686950337 0x79629a84f90a1a 0xe3420f81b30ba9)) (q (w 0x6ce00080b503ca 0x1754103c7110b8d 0x17543648206841b 0x405a81e50366) (w 0x1ce448d8200816b 0x1624123848d0ac6 0x7964d586648367 0x17142e188f30b8d)))) (q (q (q (w 0x1d0408680fb035a 0x91e29a85d48403 0x1df417042818002 0x451b82d78baa) (w 0x9f2185c281016a 0x14bc1adc24101c6 0x171c2db849507e6 0x6bc10085d505c2)) (q (w 0x4185818b035a 0x28ca100c281016a 0xa0629d81ad07ce 0x19c4126814f0365) (w 0x17142e882810b8e 0x140c0ab825112fa 0x425283450402 0x21ca037c06f083e))) (q (q (w 0x23ec37241b38336 0x165c3a08a370262 0x66c34a81b309f2 0x1bc05a80010baa) (w 0xa2037c001048e 0x9444be83e703ca 0x214037850302ae 0x107c00084a5068a)) (q (w 0x55c21187ec8053 0x1be04283a312aa 0x2d604280291361 0x171c0718679128d) (w 0x62c3b585b7091e 0x14d403484a102b6 0x4aa098c33d0922 0x173c412806f0876))))) (q (q (q (q (w 0x17544be84a50052 0xd1400080b50262 0xa63b580688003 0x1384366817b089d) (w 0x54c35b40b589ea 0xb82095c22712b6 0x261424989170536 0x14141c7851a8263)) (q (w 0x51424f893482a7 0x262c0fa41458286 0x17e400085fa82af 0x6ce28186f48337) (w 0x5dc25383090b5d 0x18cc33283ff0e72 0x13ec20d86608403 0x13dc1f88892848f))) (q (q (w 0xc2e04588aa8503 0x19921b0c43f0a95 0x51a184c309060e 0x8844b8437b8e2e) (w 0x13a40e3837a87bb 0xcac07286f686f7 0xb2c17b880c8833 0x10f61e0886e85ef)) (q (w 0x283a229c8a31001 0x19d409a445f869e 0x2112247c10d119a 0x10fc08f44938092) (w 0x28c0de879911a2 0x43c09e40a3810a 0x47e11f8546821f 0xb4a0dec5370f85)))) (q (q (q (w 0x11643e2423f8576 0x10fe09389668577 0x1286237894d12b5 0x100432880c30301) (w 0x30e1e983a10726 0x25021c9c3d30ebd 0x14d432d44a78656 0x14560ca87208a27)) (q (w 0xdda298c5630f1d 0xa941b54547931a 0xa8c02482d4854b 0xa76024829c8a97) (w 0x14ce24f86cd0a65 0x16a416c847112a9 0x165e1e987f68b27 0x21aa1bdc4d706f5))) (q (q (w 0x1b3436145a38a72 0x25cc28b45a9828e 0x9f4238816902da 0x1edc33d824f103a) (w 0x5b62c485a70fa6 0x8942d3c7370809 0xba428b45e7875e 0x43a301c3ad07fe)) (q (w 0x9242a4410f8092 0x21a400982968ca7 0x179e07685e6852f 0x4ba330c1ad0379) (w 0x38c37946798062 0xb7c52246858496 0x1e603c89228d87 0x103a378c73d0b85)))))) (q (q (q (q (q (w 0x1b8c2e1440f87e6 0xa619e80288de7 0xb8236cc2eb0db1 0x14c238bc8dd142a) (w 0x1434296471b8026 0xea42ed472189ea 0x155438e45db875e 0xa961df82a48aab)) (q (w 0x1b0a11ec23d0b85 0x180c12b473387ea 0x95e281812b0c66 0x123408c86bf02f1) (w 0x19a20b8c25d02e2 0x5e628683f50d36 0x147421282ed1041 0x20c1ae88df05ca))) (q (q (w 0xea44f186f90986 0x5bc46c425d836a 0xbb60da837303d6 0xd7627b83f51181) (w 0x28620bac3bf02e9 0xbec3f344258836 0x75c01187d10c7a 0x2944db848e8047)) (q (w 0x1b8c14184dc891f 0x23c43124283846e 0x18f61d7892489bb 0xcd4152801705a9) (w 0x124c23e42a58542 0x6b4430810f053a 0x21ca087c33d0a76 0x47c362429d87e2)))) (q (q (q (w 0x262c27f87db03e6 0x1a6e17e847c823f 0xf2235fc2bd1015 0x1b161f789c713ca) (w 0xc7e15b83ef063d 0x1b1239bc22912b5 0x1b1616d82df056e 0x172a39ec1a91455)) (q (w 0x1d7e2e4874b8002 0xe5620883950825 0x22e2087c10f0ba5 0xb823c7c4610522) (w 0x14ec134886b10f2 0xa7c15d85ce8f33 0xc6c23085d10522 0x6b43ac8861128a))) (q (q (w 0x1d7c19e853b05c2 0x128c093887e8f87 0x218423e814102be 0x117c29d81ad0eb2) (w 0x1d7c3e1879905be 0x1e661ce86c68283 0xb820a0c1410ba5 0x27b44fa87c3915a)) (q (w 0x22b440047c589fe 0x1f4627f80ab0e4e 0x50608787c50281 0x14ec364873d023d) (w 0x4306411f93ea 0x1cf4050460d8c2a 0x72403281750c1a 0x1fac30640a18a76))))) (q (q (q (q (w 0x3401c802f0ee6 0x2c2050c33d0142 0x1944e483f90ed2 0x14ec480885302ea) (w 0x1a7a16ec2dd05b6 0x183601b83f9805e 0xb1c0d688410551 0x14ec050843b0c1a)) (q (w 0x28616e82db067a 0x1d6439e828f0945 0x14ec0d682b111d6 0x50408f80a105b6) (w 0x19ea050c5d3021e 0x9641da83a50942 0x334351410f8f7e 0x142c20086030402))) (q (q (w 0x55428183db0c66 0x19ea066c3a90d8e 0x1fc42e1414192ca 0xcb42c5847082ab) (w 0x98433d428f85d2 0x10c22042a984b2 0x9d41ed81808563 0x17043f885c90752)) (q (w 0x180c10041818b86 0x8ac10d80c30d8e 0x30e1d785030ca2 0x343fe80ab02b9) (w 0x13cc1a686550fd2 0x13fc07085430b92 0x6041ed80c30b96 0x30e28f85c304ea)))) (q (q (q (w 0x57631987930ca1 0x182404288f10ce5 0x1e320c0c4f109e6 0x8060c081c1045a) (w 0x34032822d03b5 0xdc0c081c10402 0x20ca100c1c102ae 0x34116874f035a)) (q (w 0xdc10086110156 0x32100c1c102ae 0x124c02181d700ca 0x8d40d4869d020a) (w 0x18440c081da8353 0x86e0e080ab00ca 0x320d4c1a90401 0x7c449f821b07f2))) (q (q (w 0x57408786328403 0xf941418673082e 0xfe40068065091e 0x187404f81e307ce) (w 0x1b8c0b3822f0ff6 0x1dfc2e182370bba 0x8dc2ee872f0c12 0x7c430882010422)) (q (w 0x7040d484ff09fa 0x23ac371410f8b86 0x1a04158800c82bb 0x214247867282cf) (w 0x13f430881670c12 0xe14308416789fe 0x7dc3b284d50302 0x6060f082410382)))))))) (q (q (q (q (q (q (q (w 0x6020b3c15d02ce 0x43c0ae8167127e 0x170c05085d30186 0x26bc11683128187) (w 0x43e31084f904d2 0xebc27f87010c31 0x26dc3a685e502ae 0x43c0e08237046a)) (q (w 0x9a429b8312821f 0x174c061810f0baa 0x32061c5c30142 0x67c143410f802e) (w 0x5761d6895c82af 0x20da0b3c9210ba9 0xfb43904181898a 0x6a62818836833f))) (q (q (w 0x15a20f8c2910d69 0x6040e841f78446 0x80606d86f68303 0x104a05fc0bf0189) (w 0x198a062c3950e12 0x58423e421b93ea 0x71404681de82c3 0xa0e1e68780845f)) (q (w 0x15fa16ec2291211 0x24c3ff42e988c6 0x2654169432d8b86 0x5021c2c2d1013a) (w 0x126443b41418e0a 0x69c4da819c872b 0x69e1a78a26833b 0x118c3e78a050d75)))) (q (q (q (w 0x9ce3a98272879b 0xe121f2c8db1015 0x23ba01bc02f006e 0xe163d080950f12) (w 0x140c3a28a1d0365 0xfe61d0851a87cf 0x2232209c83105c1 0xc6439a44418496)) (q (w 0x1b0c408852905b6 0x1f3c50581d085b7 0x123e1e0830a88e3 0x11c62318a1f08e1) (w 0xb52249c24d1119 0x128e14f845f11b6 0x8fe17088db047d 0x17cc2f886cb1435))) (q (q (w 0xd1445e450b8bea 0x90e12186528a87 0x170a2bfc4f70d85 0x6742e14237846e) (w 0x1e7c1f88810833b 0x76226ac4d509a2 0xdca2c5c111046a 0x1632304c52d0482)) (q (w 0x238c2a2843908da 0x130c282807700fa 0x237c28d85ad0a3a 0x1c1a21cc1b50452) (w 0x8a421c851b060a 0x12ec28086d0860b 0x34c1b9458d8a52 0x108c091460d81aa))))) (q (q (q (q (w 0x48e1a282510a2e 0x48c262836103d5 0x23dc05188d10026 0x28e1d480850a86) (w 0x48e26884e306dd 0x3361d480cd0ca1 0x170a10dc6bf0435 0x24c2e142518f3a)) (q (w 0xd8611086f88127 0x10020e2c1c50b85 0x52c4df44238742 0x874407827f106e) (w 0x1ac032864e8297 0x8ee11d85c280d7 0x170a082c1050b85 0x7742e141d983b2))) (q (q (w 0x7860f085c283bb 0x170a0edc1db0b85 0x77c2e14235846a 0x75e0eb85c283bf) (w 0x25a0fdc1fb0b85 0x23c2e140978396 0x22604485c2811f 0x170a046c08d0b85)) (q (w 0x13cc2e14095812a 0x13c627885c289e7 0x170a085c10b0b85 0x70c2e141c18382) (w 0x43608685c28387 0x452088c1110b85 0x1b6c2e141158396 0x8ce11985c28c33)))) (q (q (q (w 0x170a310c7550b85 0x1a242e146538fb6 0x1a7640c85c28d13 0x170a351c7fd0b85) (w 0x19542e146b590c6 0x1aee46485c28cab 0x170a35fc9030b85 0x1cb42e146c3932e)) (q (w 0x8b611685c28d93 0x170a365c1cb0dad 0x6442e145b18b62 0x1b464d485c28323) (w 0x170a052c0a50b85 0x19fc2e146838d06 0x1b5e4ab85c28cff 0x170a36dc94b0b85))) (q (q (w 0x72c4e446e38eae 0x1c1e42485c28def 0x170a384c8ed0b85 0xe642e147218fc6) (w 0x1a0634085c28733 0x170a396c7690b85 0x44c2e14205840a 0xb160e582c48227)) (q (w 0x28c22c8c5910b85 0x1d842e141cb8396 0x1c603885c28e5f 0x170a26ec4dd0b85) (w 0x8bc2e140238046 0xe161c285c2845f 0x207a2c5c58b0b85 0x5022e1c4170902)))))) (q (q (q (q (q (w 0x118c24389550b06 0xf8415441418a06 0x20940a042a987d2 0x12fc17884328283) (w 0x1ec40a642f188e6 0x121c256896303fe 0xb9c332866f12b6 0xfa42cd414d8a06)) (q (w 0xebc21c41ff87c2 0xf4418283fe8873 0x20fa182c3af0872 0x10e62e785d30d1e) (w 0x113405d82b905c1 0x174426784d30192 0x11fc240830b01e6 0x5342e08211073a))) (q (q (w 0x5d439b895b0d8e 0x174c45785cf08c6 0x2ee2ea88af0d1e 0x118c05d81a90b8d) (w 0x175445785cf0ba6 0x2ec3cc87068177 0x22bc2e785d308c6 0xa4c17440bb8baa)) (q (w 0x118c4aa884b0cf6 0x6a63b1849e8193 0x3c40bd818300b9 0x245c2bf417b8466) (w 0xfc4208886711b6 0x44c273887c8307 0xb2c16a80330d46 0x8540fb41138732)))) (q (q (q (w 0xae607e886483ef 0x43a226c34d0f3d 0x128c45483510396 0x124c300449f90be) (w 0x128e1f885128927 0xc042ec801d0d79 0x256c37c8461074a 0x21bc35e401d80ea)) (q (w 0x7408b844a8603 0x90412c846f03fa 0x180422c86330e6e 0xf2c15582bd0c0a) (w 0x24bc392806500d6 0x176411482a5001a 0x13fc18a85ff0602 0x5d419a82e30fd2))) (q (q (w 0x19ac26b82990e12 0x6fc311401d869a 0x1cdc120846303fa 0x28408f86250c66) (w 0xa64384831509fe 0x241a6866b09ae 0xaf449783cb00ca 0x47e0ba84ff0e4a)) (q (w 0x189c3158a4103f1 0x1ca426b8315023e 0x1941a6866b09a2 0x13fc39282bd0556) (w 0x118c0a6411f82ea 0x28422c8481037f 0x47c2ef85e10bca 0xc543468725057a))))) (q (q (q (q (w 0x1344394817509fe 0x178208fc34d0cd6 0x5c0a6843f0902 0x177c2f1836b08c6) (w 0x1294006843d0542 0x1ca42f2443f8142 0x10f443684d1087e 0xd343f48315001a)) (q (w 0x134439485d4887f 0xd343f4800d10da 0x24e439188da8897 0x20f40ff88a489a7) (w 0x1cdc23184690c46 0x342698655057a 0xc541ac83fb0142 0x10fc1a687e909fe))) (q (q (w 0x47c3e841ff8896 0x29040fe411f83fe 0x18ac06f82790482 0x88449485e50c4e) (w 0xaac15e801d0d1a 0x2ac3e881c907e2 0xc54383892f0e4e 0x3200ec11f09fe)) (q (w 0xd3400e87e9054a 0x3dc29e840c83ff 0xb5419e833f028a 0xfac1cd8017017a) (w 0xa8417084d106d6 0x13fc4f4843d10da 0x7fc00e811f069a 0x741a687e9001a)))) (q (q (q (w 0x13fc4f481ff063a 0x36c249401d869a 0x196c205862b0a76 0x17cc1f5833d0946) (w 0xa5205ec01d122e 0x210c4dd80ff05d6 0x15fa08fc463116a 0x180412f862b0a72)) (q (w 0x5bc2b3857d023e 0xdcc0f58a1112ca 0x2f4312862908c6 0x230435f809f036a) (w 0x188c1a683590e2e 0x245c2f983eb062a 0xfa423340bd803a 0x6ec376864d084e))) (q (q (w 0x18a40f484c50992 0x1db412f86230c4a 0x245415f8383013e 0xdb431582910042) (w 0x133c26c84f706d2 0x245c1f585f3017a 0x7418a834d071a 0x3448a82d2817b)) (q (w 0x24e4267836d00ca 0xcbc1f789e9056e 0x1c0a08fc34d0712 0x17cc4f7809f1142) (w 0x133c14c8709003a 0x18020a2c34d0cd6 0x14e42f085ad044a 0xa0425184d50602))))))) (q (q (q (q (q (q (w 0x1d426781450c56 0xa640ba866b0e12 0x51600e85f3069a 0x2f608f80bd05c1) (w 0x291c166411f828a 0x1f5c15e84d300ca 0x5d433584cf023e 0xd3405e83350532)) (q (w 0x47e4098858817b 0x1940574145857e 0x5140ba801d02df 0xa641a6866b099e) (w 0x22042f241ff866a 0x10ec31285550bee 0x18b431a85f4852b 0xe1c1e582ab052a))) (q (q (w 0xc040ff855f0e06 0x1c2405e801d062a 0x133c0a2817500ea 0xcd414c834d0cd6) (w 0x171431a85d483ff 0x7fe0ff84a3003a 0xf2c14ac16f0e05 0x19ac267814503fe)) (q (w 0xd3419a829902ea 0x841704145803a 0x136443686f70712 0x860a2834d099e) (w 0x34020c2bf0081 0x196c205853b01ee 0x1c1c32a83cb067a 0x15c42c085c283ff)))) (q (q (q (w 0xfa41f082bb08ca 0x28d44538626854b 0x28d431643018ba6 0x17c415285f4863b) (w 0xa0431283010bee 0x1c1c14881ff001a 0xd341ba86550e12 0x2f421d801d062a)) (q (w 0x72c010829483ff 0x7fe00e83cb03fe 0x2bc4568801070d 0x1d6c17042818e2e) (w 0x3da14ac2bf0712 0x196c205853b0082 0x18d43134041867a 0x174c21d850b146a))) (q (q (w 0xa541bf80410522 0x13dc4368369001a 0xc541a68281099e 0x7fc0a280bd003a) (w 0xfac01088c08083 0x1c1c032838905c2 0x8602081450016 0x1062e289ef0ba9)) (q (w 0x2f62f88a350be9 0x1020ffc31d0c4d 0x13dc0a28295013e 0x3400e802104a2) (w 0xa04010808b10de 0x741a680210116 0xa840064021828a 0x133c38b836b052b))))) (q (q (q (q (w 0x5141a6802106da 0x2304036839a854b 0x27a415282e107d6 0x841b684cf09a2) (w 0x250a010c34d028a 0x21820a2c1bb0a06 0x1812152c53b035a 0xa9432885e50c5e)) (q (w 0x27f40ed821102c2 0xfbc04f87710082 0xe741e08801089a 0xb841c48065110a) (w 0x841df87d10772 0x8bc07d842a82c3 0x247c28186d50522 0x1040b085f70be2))) (q (q (w 0xb0c22687d1073a 0x1dc41b78885013e 0xe24032880107de 0x841df83b905c2) (w 0xb8416185d1069a 0xd3401083bf0772 0x188c0d986288083 0x10405d41618c56)) (q (w 0xb84226838900ca 0x10601083bf0772 0x1961668915021d 0x2ee1a6829f10fa) (w 0x7fa032c36700c9 0x2ec22680bd1472 0xd343b8836f0522 0xd418f847f02c2)))) (q (q (q (w 0x1941b782a1001a 0x27a43b884ff0176 0x11341c483ef0586 0xd3417088db1002) (w 0x841df83b9073a 0xbc16940358082 0xd419e8041015e 0x27a427f82b70712)) (q (w 0xee41df82e1069a 0x199c1be40218042 0x1cec30340359196 0xaac44886468083) (w 0x14d41f8875d0c9e 0x1eb400a895280cb 0x2ee231879105d2 0x13dc28683f50a51))) (q (q (w 0x43e1648380817b 0x137c27581c50501 0x7fe1ce896082c3 0x32a117c49d0f91) (w 0x11cc21740bf817e 0x43421940cb8536 0x55e29b81568503 0x1ba2152c8e705a9)) (q (w 0xea41b082210136 0x5cc0bb86c08137 0x141c231888282ef 0xb0e28d88df0a3a) (w 0x1462174c46105b9 0xf1a0e8c1d1098a 0xebc37c42f385e6 0x16e420243018452)))))) (q (q (q (q (q (w 0xc8419e83410b9a 0xc761ce829f0596 0x13f433b83010bad 0x21f403a801f0a1e) (w 0x3ec1e3834f072e 0x28b41638887026e 0xfec18e84ef06ea 0x170403a8300803f)) (q (w 0x173400f85cb110a 0x1d411486f8803f 0x12400688af0b82 0x7e1ce801f0b1e) (w 0x10c065858f078d 0x72c162887d09ce 0x7e14f84ef003e 0x139c1a882a7012d))) (q (q (w 0x13bc00f836906d6 0x2274170401f853e 0x3406580978086 0x1bec18584e7069e) (w 0x7c14f84ef06d2 0x3419889d28197 0x21f209bc35105c2 0xef404b81370d7a)) (q (w 0xa7c00f80cb078a 0x25c02482a4812f 0xa7c00f80cb077a 0xa0425a813a803f) (w 0x344ec80330076 0xa7c00f83990dc6 0xee02182d08067 0xe64371800d0066)))) (q (q (q (w 0x7f200fc29f003e 0xc61678031005e 0x13b2019c0391055 0xb041674039838a) (w 0x32e1ce891c812f 0x772018c0330061 0x27d43294033811a 0x1954046800c826f)) (q (w 0x1c641bb408d910a 0xa061e88483055a 0x77a152c53510f1 0xc8c0cb42a78222) (w 0x5ac2b5867b064a 0x190c21187d31492 0x21540a5870d04f2 0x5ae1ea822101ce))) (q (q (w 0x155a162c3db0f49 0x141420285e7060e 0x5b2167c3af0a36 0xdca0b6c3cf01ce) (w 0x18fa013c6c1004e 0x77a168c801092a 0x121c064430180ea 0x32636785a50da6)) (q (w 0x28a185c4630a06 0x23dc487863707a2 0xc030896c8147 0x6d42a84003836a) (w 0x95612a864a80c3 0x8f41a8841d0e41 0x494351800d0d76 0x13e40e086db03ea))))) (q (q (q (q (w 0x1c9a18ec6c309e6 0x19f44f942c98592 0x13e434181f4863f 0x1c434743258382) (w 0x5f40fa432f93aa 0x1a5401781050c32 0x70427c831d03f2 0xc3a18ec12509e6)) (q (w 0xc26184848b07c6 0xc7a187c01f1361 0xc7e0e081910d86 0x1c3a198c0e50b6d) (w 0x1d442e54017802e 0x9a42ea82410042 0xcd43ec85cc866b 0xcd613485d50482))) (q (q (w 0x17221a7c4a50141 0x175419a8351819a 0xbec3e1436184d2 0x5944f6843313ea) (w 0x13fc33a81090d66 0x27d423c87c285f7 0x1cac35982fb13da 0xd3c27f87150b82)) (q (w 0xd842e685c90ebe 0x262c1318267040a 0x81619a82690baa 0x1b442d883b30de9) (w 0x70428181050cfa 0xd3c2e9868f0282 0x173c2e480010b96 0x98e06685cc8283)))) (q (q (q (w 0xcd42e482050282 0x9a4133898b0baa 0x139c19e821a8283 0x172c21d81e30cbe) (w 0x24842e68001040b 0x86e0a085c70ba6 0x13342b0806306bd 0x8542b287390722)) (q (w 0x1234236846f0442 0x18cc33786c70ca2 0x90410d85d1082e 0x140c0a085c703c6) (w 0x9dc071819680c7 0x212c2b681f70f9a 0x1234250857105b2 0x26c420b866f0916))) (q (q (w 0x107c2e382410ba2 0x410283a30762 0x50403183a90b9a 0x152c00640638ba6) (w 0xf2c19e892f102a 0x140c00085cb0a4a 0x18c13185d30b9e 0x24c0ed40638482)) (q (w 0x8842e081c109e6 0x171c28d8211044a 0x18c2e485030282 0x81621d830e83ef) (w 0x5742e582510b99 0x88410a85c1041a 0x57628f85c7044a 0xff42b780e90b31)))))))))) (q (q (q (q (q (w 0x256c13b82ef11aa 0x7dc1c7815d04f2 0x19bc246814f0916 0x5042e382410c66) (w 0x3a603185c90a06 0x1964106831f0b95 0x3a42e8851f0b8e 0x50412080630b92)) (q (w 0x1a3c2c389d480c7 0x19ec1d685cc81d3 0x16944b185c904a2 0x118c18581b30b82) (w 0x25a42e585cf07ce 0x19642e8820d00e2 0x19bc18884810912 0x18c25280e90c66))) (q (q (w 0x5042e382410a3e 0x24c119868880c7 0x16741db40e989e6 0x1414175814f8ad2) (w 0x20dc4dd85a5031e 0x10e413c80e71292 0x9bc2e480e90442 0x170425286950292)) (q (w 0x17542e7846311d2 0x9040a085c700c6 0x6ce110847082bb 0x1a0c0c880ad0b21) (w 0x173c47485c10366 0x5042e380630baa 0x57404285cb0482 0x78c042865e82bb)))) (q (q (q (w 0x1a5a0c8c41b0876 0x106c0c885c90212 0x18c2ea869502ba 0x17341e089da82bb) (w 0x87c2e0816b0212 0x18c2ea86950482 0x2142e481410b8e 0x8ec18e86a28323)) (q (w 0x1a540c880a50d76 0x17240a080630baa 0x14145174191810a 0x3a441b89bb02d6) (w 0x28d44e888e90b82 0x17240c885cf08c6 0x17541378241010a 0x171c0ae85d100c6))) (q (q (w 0x39c0a7416b8282 0x9e40c7850505d6 0x8844a488371376 0x1694060835901d2) (w 0x3a62e385cf08c6 0x111c222818f0239 0x25541498959095a 0x28d42d280e90b92)) (q (w 0x78c2e7841708c6 0xfc44b040e98b8e 0x1e5418185cd0e7e 0x63c2db85690cf6) (w 0x256425684ab032a 0x26ec10880a4829f 0x25540a783b10a3a 0x42421941918b4a))))) (q (q (w 0x171c0c884610522 0x1744074816b0b96 0x9bc34a814902ba 0x9040a080630baa) (w 0x25ec01584448323 0x1be42b284c112e6 0x7fc11087bb0a36 0x39c2db85cd07e2)) (q (w 0x9e40ca818f0952 0x1ad42e482211292 0x5ac2e585c70292 0x5240ae85d101d2) (w 0x18c2ea826f0d2a 0x15c2410282 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15100207189),(1,30830006724629745713192979),(2,161079661477892),(11,9002979499001288663173),(14,1013430876867567799),(15,16175112405),(16,15101255893),(17,59546533312454463620956212),(18,1080989814583525509),(19,34088551882759),(20,1148550411634614465),(21,64080115920056554363920488),(24,74356612634644350269538439),(25,9002970472558433034292),(26,8522967770889374326806),(27,1040451373978804359),(28,75566940623001156504936500),(29,13289160839),(32,963886877013344311),(45,62870636653085369849487502),(48,247607655189311304061667131398),(49,12819292287),(50,631422266118178911165864534114),(51,572008833883758630),(52,9408924972110761820336),(53,1148541614467227795),(55,61578758774869),(56,127008962437172),(57,968374535534575763),(60,210467337800197687965095346180),(66,6980034645),(68,86321663205428),(70,1031442526463115316),(71,86321663090740),(72,117108525670534),(73,117108525670452),(74,117107988668468),(75,1040445876286324871),(76,869299743725232261),(77,1031377646686576693),(78,130857387475110),(80,123708011634800),(81,240187571662421407520709115908),(82,125906699345972),(84,2069038538596317162344790932946983),(89,14362787991),(90,9408970011955728621740),(93,279805884676462585131181637661),(94,1153061708313092311),(95,56826376431345253139759244),(97,106115153920052),(98,9445746390018483814557),(100,314473646385435442613704106049),(101,1022434226556010589),(102,8523620437),(106,53332488618047),(116,37886892555652651942868919156625358892),(117,436899746758762513),(130,11611185204),(133,11074052148),(134,15369281588),(135,609137834401373061459521863817),(136,125905692565556),(137,1031441426616451124),(138,1026915284114505781),(142,2619698896935045136423),(143,74356870965632472479989895),(145,138003005079700),(149,69822679785517),(150,1040455773166428295),(152,1085494519159070935),(155,968378385771298868),(159,216057927548972),(160,12953575607),(162,38387195144351320696578092),(165,35737685041184),(166,572019282465882216),(167,2843637681736598054615053583806941683260014636),(169,6376087612),(170,959372835784204340),(171,9408924951217691918511),(172,12819341489),(173,1153054011731607725),(174,1040436529564885096),(176,8302003219251584196660),(177,1148550411634614491),(179,17046446145),(181,860288141725859927),(182,2271887398270577397898819433758785),(183,100065692786822),(184,4685941425712012869679),(186,123709353992340),(187,61026586763311),(188,77077138554231571340304516),(189,557135888794662531743066685492),(190,860291443818004616),(191,1040432131183263807),(192,486424497910882324),(193,1153061707440644256),(195,1153054009718202557),(196,16040190086),(200,57732960102056791672266821),(201,1842034374364053553),(205,1013427578131185728),(206,9445881489757880590388),(207,9445881510652964200638),(211,1098998719897116820),(212,74357793419941843433873586),(216,77380144655278989489971345),(217,4169432590550647185461),(220,508942495712141344),(222,9408924972109620846768),(223,572019282465849445),(224,12282388532),(225,12550823988),(226,12013690932),(229,85771907293237),(232,59377654865940),(233,12214853719),(235,103365100077108),(236,1098981675118133300),(237,1098981675118002228),(238,1098976176620339252),(239,9002857882567748780084),(240,1107989974219931700),(242,4685945929314257789010),(248,9002970490149544894533),(249,104465886920854),(253,103364630192180),(256,88517196308560),(258,132505446195303),(259,12885942359),(260,9445881518899099820187),(261,1040449723704950919),(262,17047224407),(265,14905478154053499658272),(278,1107991623890296884),(279,9372026980363983839438),(280,140202833617053),(281,103915527053364),(282,106115557072948),(283,106115556941876),(284,77077913358002968488968349),(285,103915459944500),(286,9408969986661927780404),(287,1013429776617111687),(289,1751935993403334700),(291,127008962699430),(298,47832715681845),(299,38386973864502624180953141),(301,116011228913830),(302,4132507568408065663029),(306,140200686117036),(313,1108012517094457479),(317,127006882062515),(320,4169432591650964299855),(321,53332421566486),(322,7121298999746992775313),(324,9408947465916823994534),(327,33853944789822183766851600),(330,117111210000518),(331,97926681165491703145660485),(334,77380661380305078736838828),(338,1148550411231813822),(339,73752924452052736723288116),(340,572009384579162156),(344,132504104657031),(346,4685977453959947206716),(348,508963389520125997),(349,59380540940356),(353,279802256386195085714495152132),(354,8523620411),(356,71335072934423416487960713),(359,436884902009634845),(360,77380661380301230446338252),(363,9445818453109945794686),(364,224306412503116),(365,42540468498610616544949476626693521564),(366,59380137893917),(370,50581561843748),(371,549501284328996941),(372,130298637885469),(374,255033179546553311831286497284),(376,9445818459157326856356),(377,1008927827197304988),(379,1026942225304125638),(383,1148550411231920335),(384,9002857882567747993621),(386,436896996302168093),(388,572013783364001862),(390,53332488675393),(393,1153054008711561404),(394,125908847091925),(395,1148550411634614494),(397,1076486769141743812),(402,9408663727593682534452),(404,53331481591825),(406,959372834509135924),(407,131953677115444),(408,9664471073),(413,77380144799411770892746909),(420,50583239294995),(424,14228119649),(427,74357940935342691024519315),(429,105007722922001),(430,140202431144086),(437,120960574849172),(441,34088551882774),(445,1085493416560058542),(450,1098999269652734004),(453,1148538315932745878),(457,69825498636335),(458,9445881510652964102334),(460,117111142899764),(463,53332421550112),(467,508960089911697440),(486,7858979570274506940476),(491,572024229798355023),(494,35738289086481),(498,123709689479301),(508,67076719599676),(519,77380661380305079072579744),(521,1148536116305559750),(524,62128917241873),(530,9003092098889792667844),(534,508963939276062756),(537,129757741613220),(539,1153061705292939424),(540,131956696711228),(542,123709353599109),(544,35737819324448),(548,88859885128367218314625030),(550,140202162692303),(552,57181383336013),(553,68010268689594547740868765),(554,5704917069),(559,125909182669013),(565,62128581353501),(568,4169432590550647144501),(578,4169432591651031146543),(583,1099002018432000147),(590,9372026984762030350542),(591,8449622216635707523125),(592,572014334059495469),(595,62128917282833),(599,9445881521099398504638),(600,508966138500735024),(603,1148550411433287887),(613,414377898519330836),(621,135805055565988),(622,8855464082210779111476),(632,16443547700),(633,16443416628),(644,32989308690452),(648,9372076524908358353095),(649,1148550411231936732),(650,62126769283089),(656,8523220012053610373207),(663,1153061708313116862),(664,3320792278522472734724),(665,5172623587974540044265836049186988),(672,3099179117818564100100),(673,53332153114692),(674,218254266122244),(675,34156139369259239580778575),(676,213858904293420),(678,4169432590551452655684),(684,1842000837849948164),(686,9408924967162288283820),(689,213861052039244),(690,217707194990636),(691,222105241501740),(692,224854020571180),(697,2576168111189044360973953905819711),(698,4169432590551452655652),(699,35737819324436),(700,3689691126247949647876),(701,3252549),(706,3318087),(708,222657145061452),(709,9003042538399747907636),(710,5192928282312693481392688195829852),(713,123314566121771383975936044),(714,277325772619590373231521382449),(715,572010484829167648),(719,140202833862860),(720,12483657775),(721,1148541614736023735),(722,7248289851),(723,29319845731931171823517728),(724,631423173033954123608812273836),(725,631423777164660360175984369734),(726,32989040254996),(727,33854018585804027250196524),(728,81922609283100),(729,69823350931488),(730,9445881516151260635312),(732,85771571437601),(749,116558702321757),(756,423388948615282714),(769,67076719624269),(772,633902378359595177770830176278),(774,29319956421403912176050209),(780,1098981675453677620),(784,124807187562548),(786,131956832239721),(791,35738154885149),(792,463924093772251215),(793,8523595838),(794,8523595831),(796,59379802611780),(797,123708212650120),(798,85768417239069),(800,8523620407),(802,130857387319462),(804,53332152950839),(805,47832917008437),(807,1148541614467727510),(808,8523579452),(810,118211795263540),(811,495453140528439366),(813,1153054010859307228),(814,468430991934496847),(815,124251659747382),(816,1148550411634475201),(817,127008023134358),(818,8523726942),(820,118210855846020),(822,47834460618772),(823,8523726910),(824,69825297129527),(825,1035953273654026336),(827,30240126828564),(828,1035927981531652233),(829,3320765255823988736044),(830,118209782366343),(831,1098981673708707892),(832,117110606028852),(833,9408699765736550334516),(834,62126769496081),(835,1107989974219931795),(837,13758939272),(838,117111746961555),(839,16107995241),(840,53332153114689),(841,4058752127208773836847),(842,140200551833772),(843,125909249728676),(844,8892402623948336406704),(845,130307430523052),(846,959364588843016244),(847,132504104517768),(848,69825498357789),(849,117107988676660),(850,117111746961556),(851,9408947493956988068030),(852,132504910069896),(853,414377898989232148),(854,69823350833184),(855,9003092097790079762628),(856,15906218120),(859,32989040255012),(860,3689754181594427990020),(861,125906363514932),(862,959353042293014660),(863,990909030103826484),(866,9445840974957111795868),(867,8523710556),(868,666594874036551732),(869,85767611654165),(870,140204578291884),(875,125909249073204),(876,8187912261),(878,132505447014536),(879,59379802611732),(880,4169455102501000265774),(882,16174760113),(883,6174695484),(884,53332018757692),(885,9408947493954839863391),(886,69825297104947),(887,427876053151957025),(888,1148550409083945012),(889,106115557081140),(890,67077793423452),(894,75566940623001156706558099),(895,35737819324454),(896,53332488675357),(897,1108007568553975958),(898,67077793030189),(899,120960574447668),(900,990909030104334388),(901,8523620381),(904,8523538497),(905,67075914080285),(909,3320792278522472734741),(910,572024230469492830),(911,46733270949908),(915,118210789040275),(916,9408965501208202059959),(917,106115557081245),(918,1148524020133584948),(919,1031441424602669108),(920,9076694401208206639236),(921,77380661402831324217827543),(924,38387490413869084560539692),(925,8523538487),(926,1153054009516892333),(927,123709890871453),(928,132506520756388),(929,1153045213960839328),(931,117111142457365),(932,127006881923183),(933,15101247573),(936,8523538494),(940,1153054011731746992),(942,1148541614467629206),(943,15101247700),(947,56631627399206),(949,1148550411634352305),(951,9445881518900173586611),(953,1085494518889906311),(954,77380661402831873436532908),(955,1035913683047817277),(956,77380661402821421431185430),(957,4169455102501000355844),(958,1153061708514320560),(961,60480052568102),(962,648580475258634272),(963,35737819324445),(965,1148550411634622647),(967,125901396811813),(970,1837530776884428881),(971,53332488708128),(973,69826371133495),(975,140202162667727),(977,508960090381459488),(978,8523595835),(979,62129185767492),(980,53332018855968),(981,6174507067),(982,6174498845),(983,9408965508355497582782),(984,69827176046639),(985,127008492937429),(986,454899300049502253),(987,50581897322528),(988,454892702778163205),(989,6174548027),(990,3837386691972967055367),(992,59380540940324),(995,314465183056012789434441646124),(996,130857387729111),(997,468430992873545735),(998,69823350923296),(1001,4362559520),(1002,77078245412924138787963070),(1007,240187571441019951737509085201),(1008,73752740119739232385466516),(1010,1148552611329007782),(1012,118211594346631),(1015,9408947495606255362220),(1017,1148550411634450625),(1018,127008023117960),(1019,53332622876704),(1020,53332622442525),(1024,119861197504711),(1025,15053052124237375643680),(1026,3984965149814424215629),(1027,7248552027),(1028,62126769414176),(1032,633902378359595187678180262094),(1034,122060220588167),(1035,68916594074382001775902852),(1042,6778691661),(1043,463906499438460975),(1046,53331683303456),(1047,1107989974220161199),(1048,140202431144134),(1050,5172623582532897584992720542728230),(1051,67077457584181),(1052,436900846606229533),(1053,1153045214095073440),(1054,69826572509278),(1057,4169432590549506334773),(1059,53332153114679),(1062,53332488675408),(1063,1153054011597365424),(1064,9076870067982758764710),(1066,53332153073729),(1067,1062976521022120100),(1069,572019281391935567),(1070,9445881505702342967468),(1072,1153054011597529264),(1078,1098999269653364869),(1079,120960574529669),(1080,140203236540623),(1082,9408965510005369061569),(1085,69825162911773),(1086,125908377288852),(1091,127008962683044),(1092,129757741752484),(1093,1098995421161300116),(1095,53330676473909),(1097,1108007568553951367),(1098,53330676473904),(1099,118209782268051),(1100,572019281996030039),(1103,138003609215111),(1106,69826572509246),(1107,69826572509239),(1111,125908376780947),(1112,9664208929),(1113,9408852908469007302810),(1115,9003092097790079803588),(1117,9445881516149381390512),(1119,53330676531260),(1121,132506252247176),(1123,10469744725),(1127,1040435979809603750),(1129,824255499839012999),(1131,127008962560183),(1133,15101280465),(1134,1108009218089869447),(1135,50581092057133),(1136,131957436235919),(1139,16175022289),(1140,4362584093),(1145,35737819324452),(1146,69826371133527),(1147,53332153114644),(1148,572024230267854903),(1150,1153027620231053373),(1151,9445881518899099844731),(1155,1099004218327990309),(1157,32644834507277564553494550),(1158,1148544911861473446),(1160,508963937866604583),(1161,1148544911525994674),(1163,127008694296791),(1164,572019281995980887),(1166,1022438075987951764),(1167,1035953270835454006),(1168,8523620417),(1171,1148550411634614448),(1173,132506654990502),(1174,1148524020670062645),(1175,122060220588179),(1176,32644834507263269157642261),(1177,5704687645),(1179,53332622876737),(1181,130857387729079),(1182,53332018872340),(1190,468429893160902701),(1191,1842007985816510510),(1192,134702926586022),(1194,7248502869),(1196,34156250045217882449068076),(1197,8523710524),(1199,6107603012),(1200,1013431976714281105),(1202,7248240693),(1207,2474733779343679655200177059643436),(1208,35738289143825),(1211,51682885427238),(1212,468430992672546863),(1214,69824827506767),(1215,6107603004),(1216,67076987781165),(1217,67076987822125),(1220,69826572492829),(1223,1080989269927731296),(1225,130857387548838),(1228,7248511027),(1231,131956764475525),(1232,85768417058849),(1233,1144040764491153513),(1234,9445881518900173848699),(1238,27203708975712865108738092),(1240,15436906601),(1241,132506520682669),(1244,1026906483994714140),(1245,59379802447925),(1246,125909249728645),(1248,51682885550135),(1255,119861063303365),(1256,4169432591651232735311),(1258,16108011625),(1259,1035953271506542656),(1260,13960249479),(1262,8486321985118030757917),(1263,1148541614467727558),(1264,9408852905718818807991),(1267,1031432071169875988),(1268,1108009217821393103),(1269,114362498039942),(1270,123709488226487),(1271,69822679785494),(1272,1148544913740849359),(1274,118209782145156),(1275,4169428082001204125725),(1276,1783476034336047136),(1277,117111747141780),(1279,963875880353570880),(1280,117657878831238),(1281,1148540514956067020),(1283,28715308972093318854197292),(1286,127008761372838),(1288,62129185398829),(1296,121510330744989),(1298,6936696433976968110220),(1300,53332018831392),(1301,1153054009516753069),(1306,62129320009796),(1307,1153054011127603376),(1309,1031445275242373267),(1310,2109620692288642715478819879559172),(1311,123709890928846),(1313,123710025162956),(1316,213859374194732),(1317,127008761110663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c4088830106c5 0x26ec26182110382 0x53c1d885170a3a 0x64401585a512aa) (w 0x5ac2e585c70b92 0x5240ae85d101d2 0x18c2ea826f0d2a 0x75a015c2410282)) (q (w 0x44608880930466 0x39c2e683c10039 0xac088822104f2 0x524137824101d2) (w 0x174403185d50d2a 0x172c0a085c702ba 0x23a42e0401d82d6 0x171c120801d0057))) (q (q (w 0x26c2e6401d8282 0x283444385c90ebe 0x275420d81270212 0x129400e868f065e) (w 0x175434a81410b8e 0x22fc2e6401d80c6 0x884074c6e5124e 0x41410886208223)) (q (w 0x3a608880e90f16 0x19f409e82c90019 0x26c35d41118546 0x1d7c33685cd00ea) (w 0x172414881110b96 0x1b9408489b308ea 0x17444d8820506f6 0x5042e3824101d2)))) (q (q (q (w 0x175434a826d04de 0x26e00e85d300c6 0x103c1f9839d0b19 0x17c01680590312) (w 0xd0c29a804d00b6 0x38c0c585cd0b6e 0x9e413b80db01ce 0x172a016c8e90b82)) (q (w 0x172433e8059810a 0x9bc341869d0b62 0xb411081c10b82 0x5042e3824111d2) (w 0x175434a826f09f2 0x26c00e85d300c6 0x16e1f88316805b 0x3aa031c3a90dbd))) (q (q (w 0xaf44ef409b8656 0x3ae47382cc81d3 0x1e2088c1c3041d 0x76a03cc46b0f5a) (w 0x9920a4c4d109ca 0x3742df414f820a 0x21206ec5b90bba 0xf8c4d6415d88b6)) (q (w 0x27c4270887482d7 0x198417a82e107ee 0x14dc05e876b0b6a 0xc442d741898922) (w 0x131437688f90323 0x9c0088540832b 0x1c7c2d8402786e6 0x48411941c380ea))))) (q (q (q (q (w 0x7fe0e081f503ef 0x8ec0268a25017d 0x1b408840bf8286 0x7ec0a48147001a) (w 0x7840ff8121017e 0x13e42d88683064a 0x41446940bf8b82 0xfc0fa86950346)) (q (w 0x38c2db80bf024a 0x13e406d81c101be 0x2fe06f85c0807f 0x173206fc0e70b99) (w 0x5ec0fd41119342 0x2b40068047067e 0xb40f081f50156 0x13fc07185b70382))) (q (q (w 0x9d401f820d0b96 0x70433e403f81be 0xfe01f80be808f 0x2ae23686d90575) (w 0x253c33d87951059 0x27420a1c0e7043a 0x13dc399417b88ae 0x786278858a8347)) (q (w 0x55a0fdc4f30709 0x14d414e415784d6 0x83604187b883ff 0xc220c0c2210301) (w 0xe843cb420f855a 0x87646d82ca8437 0x87e278810d0869 0x7d2119c1170275)))) (q (q (q (w 0x1a4a128c4f90ede 0x131c214417782ee 0x99e090872a84c7 0x7b40dd81730329) (w 0x54c2d3417383d2 0x10040a9c405060e 0x23e44c18172832b 0x4ca0b9c503049a)) (q (w 0x32099c1af024e 0x4e200cc019112e 0x41e0248695020e 0x26609c8099119d) (w 0x7ca0f6c26306bd 0x27aa056c125015a 0x106c24e831904e6 0x98e15e84fb0f92))) (q (q (w 0xd343f486bd06d5 0x9b6277842484d7 0x21ba139c2690519 0xef40bc42939442) (w 0x5e622682931062 0xa7616081290139 0xf32156c1af0279 0x26f215dc5ad00ea)) (q (w 0x9a409b42c98836 0xe7418a861a826f 0x51c0e3809885d7 0x4e40d08199022a) (w 0x1aa204cc1270276 0x6c00b41478536 0x6e0d2813c802f 0x19da0e3c1a10275)))))) (q (q (q (q (q (w 0x1422177c0150026 0x13e414442f58432 0x7d40ac81348513 0x11602282ac82b3) (w 0x195c3328979140d 0x140c20b87390a46 0x11bc07e8428855b 0x116c00f861e85f7)) (q (w 0xc4a180c61d0ce6 0x5dc2b2430384d2 0x1aac1a482170a8a 0x6d433b820d01fa) (w 0x205a040c081082e 0xe2c2ae802f08ea 0x1c33482e107ea 0x2b2003c4b30016))) (q (q (w 0x124414e40ad84d2 0x125c090825081fb 0x11d40d284be841b 0x1a40ad80b4834b) (w 0x3d40ce40698922 0xe540cf82e0816b 0x2c40e589fa81eb 0x7cc27281c90e52)) (q (w 0x3d409389130462 0xee446d40b184d2 0x1d0c2cf8411081a 0xaf427281a881eb) (w 0x9a44f087290a5e 0x4d20adc4f707e2 0x1cf40af8007025e 0x218401483f10aba)))) (q (q (q (w 0x6b425e84970efa 0x27fc2fc4007867a 0x57e0c982d8825f 0x6520c9c60d0809) (w 0x37c110819d8752 0x79c1478998833f 0x92413e818d02d2 0x101418385930ad2)) (q (w 0x1eec2008a290f6e 0x64c1ff41698752 0x18c3c78364831b 0x92c08d80608327) (w 0x1862bb807b0dfe 0x70a08dc2af0889 0x11c05286bb0422 0x209c3de80788353))) (q (q (w 0x1e603f84c50982 0xb8423b805102c9 0x1dd429681050a1a 0x13dc1f88535054a) (w 0x125c104827080a3 0xd4c1dd80bd1166 0x1fe27b83f10a6a 0xbc417083331175)) (q (w 0x12ea05ec535021a 0xb841a1847d092a 0x1fc19d85b7017a 0x170406d80e30316) (w 0x904317827904ee 0x13dc1f885350eea 0x22c413e416583c6 0x2f20e5c18b035e))))) (q (q (q (q (w 0x92c0e5805100fe 0xea4253405183c6 0xc0c106872a80ff 0x14dc2e285c104d2) (w 0x17140d485ce817b 0x3cc11b84368353 0x99447f41cb8a72 0x7ce10882350a36)) (q (w 0x20b205ec9330179 0x57c13f42098646 0x84c12782450286 0xe7c1d382090b12) (w 0x17342e380df0ba6 0x17340cf85c68287 0xa8c03a89e6833f 0x173c0068049004a))) (q (q (w 0x17140d98815125e 0x182012c3f10ba6 0x17442e981b30442 0x1cfc2e04025804a) (w 0x196c2e289ed1266 0x1102030c3f10a6a 0x104403081b381b6 0xfc4012833d0a6a)) (q (w 0x26c40d281fe804b 0x6cc29a833d0b8a 0x275419e85350822 0x171c0cf83f1004a) (w 0x39c0ce40258b92 0x943a585cd0442 0x1ae422a884c80c3 0x150c47b86310026)))) (q (q (q (w 0x11641d4834500de 0x4bc2fd85fd08b6 0x9403086010336 0x16c40eb40258b92) (w 0x21741088225020a 0xea420083cb02a6 0x11c2e6803f0382 0x1294012853f0b8a)) (q (w 0xc1c22a816c80c3 0xfc097c4050802 0xea4097416d8752 0x6e082801a825f) (w 0x942e2816d0b99 0x1862e385d100c2 0x15ec33d829712bd 0x202420289f9060e))) (q (q (w 0x1eec0dc83a70802 0x28f20b6c0df0752 0x105c3d38015090a 0x118c28e85d10367) (w 0xea43dd816d0aea 0x18603080250b9a 0x17342e880df025d 0x141c0d9406180c2)) (q (w 0x15d423186f50a3a 0x16403085c6825f 0x5b603a806280c3 0xaac23f86a713bd) (w 0x7d408b87670f06 0x17142e881c1005a 0x6a61f884f70352 0x3c416983bb08a5))))))) (q (q (q (q (q (q (w 0x3c619f804b12c2 0x6ce07886850b6d 0x1c4c11280790e3d 0x6cc2e040798766) (w 0xfc40d485d100f2 0x1e62e3802500c2 0x1cc439f804501ed 0x69419e84b705ee)) (q (w 0x7040ff892f020a 0x14d432d85c50306 0xfc427b85d3067a 0x89402885c08353) (w 0x14d40d281650422 0x1de4112851a80a3 0x19439f809f0b82 0x1442e784b7082e))) (q (q (w 0x196c1ce833d09ee 0x174c2e883f10a6a 0x1462e380250352 0xf0c1dd82d105c1) (w 0x1961f885350cb6 0x3dc08280450019 0xfc402381ff125e 0x18403c8050808b)) (q (w 0x2940fb815880a3 0x172a030c1c1021a 0x2752028c08500a2 0x5a203cc051094a) (w 0x1840b2c5c501be 0x17342e889b108b2 0x9403c84f700a2 0x8940a9883880f3)))) (q (q (q (w 0x4442e081a98752 0x1e62e380790b9a 0x6ce1d486e71279 0x23741ae816f03bd) (w 0x1dd40b083c9030e 0x43427881a50e82 0x196c032833d09ee 0x1144d883f10a6a)) (q (w 0x275429a80650306 0x11603c8051004a 0x142032c4f900c1 0x1164309407993aa) (w 0x107c0b285cc82df 0x4c0514165894a 0x4e037854311ee 0x247c009816f0c29))) (q (q (w 0x12940b2806f8ce6 0x1844d840a38182 0x14401280a309f2 0x1712030c079008a) (w 0x107c08885cd02d2 0x3b40ca40a3894a 0x19cc03785db044a 0x672037c4a50146)) (q (w 0xfc05285cd0422 0x8944dc87768147 0x19cc2ed87f702a6 0x184037803f0146) (w 0x114028802500f2 0x19400985ea80c3 0x1c042ec40658182 0x275c22d83a900ca))))) (q (q (q (q (w 0x18430085fb0bfa 0x1d7c0228051004a 0x14c2012c5c9008a 0x7bc0be4045876a) (w 0x18649985d680a3 0x12c032c07f0b6d 0x1b3402a82e080df 0x9943d780558a1a)) (q (w 0x17c470804d009e 0x10141e5832100ba 0xea420081ab01de 0x1eba03cc5d300ca) (w 0x17c470804f1406 0xfdc3d7407f80ba 0x99402e88e100fe 0x17c026804f00aa))) (q (q (w 0x6ac0c6832100ba 0x36c1d4804f80ca 0x942e285d300f2 0x1562e685d300de) (w 0x131c08187bd0009 0xd941af834905de 0x16b433b81510bb6 0x174c22d8061036a)) (q (w 0x174402a86cb083e 0x17649985dc800b 0x13a002c055000a 0x1941d4804b01de) (w 0x734031404f8ba6 0x173c23884630aea 0x13e02785cc80ab 0xeac20b87bd0101)))) (q (q (q (w 0x17e0da85c10b9e 0x13c2e685d10c4a 0x16401280050b8a 0x24cc2e0400593aa) (w 0x42e5818301e6 0x1601280050a72 0x47408482890b41 0x111c2228433022e)) (q (w 0x1b6428b895908c2 0xa4426184c7068e 0xd9449e8219044e 0x13e1d481e30366) (w 0x13042bc84830235 0x147428d84690ef6 0x1861d486e912fe 0x194031c1ab0509))) (q (q (w 0x1ec04180610422 0x9a42e985d1009e 0x99c09d404f883e 0x1860d5804b00c6) (w 0x132a027c04f0b99 0x1b2c02e85db0326 0x27540128005009e 0x17343128054809f)) (q (w 0x56a027c5d3009e 0x13c29c89e1056e 0x275402c8005004a 0x19a43cf8412800b) (w 0x87c36b84eb0536 0x8dc310867f03b2 0x4f2027c4f1021a 0x1e1202ec1ab0096)))))) (q (q (q (q (q (w 0x17342ed80658b72 0x174c086804f00ba 0x4ba027c025000a 0x17142e885cf0752) (w 0x13c2e680050ba6 0x15640f6404f93aa 0x118c07088030456 0x1d42e785c10386)) (q (w 0x75c04785cd0bb6 0x294007810b09ba 0x13c396822d026e 0x13dc01280050ba6) (w 0x1ac0f98148801f 0x1024327839d015e 0x236c271889f02b6 0xfc40d182db0d8a))) (q (q (w 0x13dc00785390396 0x162002c025000a 0x162e4800513aa 0x1e8a007c46305b9) (w 0x43c09e404f875a 0xd4c2ae810908ea 0x1df451b82e107ea 0x16627b8537035a)) (q (w 0x28ac04f835d05c1 0xa1c120826506e6 0x14dc0d6877d0472 0x26c402f406b80b2) (w 0x16403585cd0ba2 0x16601280050b8a 0x173449688fd04b9 0x129402c85c50b96)))) (q (q (q (w 0x940028537035a 0x4f433c813480b3 0x1ae0d6815700bf 0x16400281e30179) (w 0x2840034059804a 0x14dc25280590e96 0x1e2e48025000a 0x6b4143814f00d5)) (q (w 0x16625280c30a6e 0x12f43ac834101f1 0x14dc37886f3092e 0x6b402c806b846e) (w 0x160128005000e 0xf941aa80370019 0x245c15e80e90eba 0x400285cb000f))) (q (q (w 0x16f201bc143004b 0x62c0d7852b06b6 0x13d419e892700d2 0x16c00085350922) (w 0x66c0028037033e 0x1401b819f00b6 0x16613d8912806f 0x1401b82bd0b8a)) (q (w 0x34406b840080b7 0x91c08b81eb03ce 0x152034c1b50752 0x174c02d80690d1e) (w 0x16ea02ac5cd000a 0x71a02dc09b00ba 0x126c00685a90092 0x13a40e486450582))))) (q (q (q (q (w 0x244c02c895104b6 0x142e28269024e 0x211c2e54059806e 0x15602a80590b9a) (w 0xffc28083cb10e9 0xc8423083a90a2e 0x12442e681bd0972 0x1402a81ad0a6e)) (q (w 0x1c3a54037806e 0x18e2003c005006e 0x10c421a84610522 0xde20d810d09e2) (w 0x11c46781070019 0x17140e08127112e 0x3202ac007000a 0x12c202cc0430092))) (q (q (w 0x154c2b18549031e 0x255428e894d0202 0x15342318421002a 0x173c34784510aea) (w 0xdc2e983a90f76 0x171c1d48007000a 0x165420240698b9a 0x24dc1cf889507b2)) (q (w 0x173c41283a901be 0xea425280370f76 0x1a402a80070b8e 0x280201bc5cd000a) (w 0x56409c81d70086 0x7e44678695020a 0x15627a81c1024e 0xea4231816d0d91)))) (q (q (q (w 0x4c07681a880df 0x15434885ec8027 0x15601b8007000a 0x1c02a80130b95) (w 0x171c03484a5006e 0xbe420940138b9a 0x13c4218843510e2 0xde15e841b021a)) (q (w 0x174c01b806f0b9d 0x6242e68005000e 0x16201bc0050026 0x11ec0f086b1038a) (w 0x13c4218843505f2 0x173c02ac41b021a 0x1c00985d300de 0x1544c74069800a))) (q (q (w 0x140348611010a 0xde01b8013000e 0x6f406d83210f51 0xdc0d685cd0de2) (w 0x9400380050026 0x9c121854e800b 0xe0018011010e 0x1bba002c0050b91)) (q (w 0x2662003c3ff01aa 0x24440f481bb0dc2 0x3541e783d901a6 0xa9a003c3ff000e) (w 0x1eaa009c4f10476 0x15dc35140258432 0x224c408812300ea 0x57a013c34d09ee)))))))) (q (q (q (q (q (q (q (w 0xc8c1d088950fa6 0x9c1e584030802 0xb8c00285d30b8a 0xb32013c1a305c2) (w 0xbcc334800d0086 0x195438483991442 0xde1708299069a 0xa642e680df004d)) (q (w 0x113429f81a305c2 0xb52013c5c7000a 0x21b400b805585e6 0x20444fa84d10526) (w 0xa641a684f70e06 0x113429f81a305c2 0x21bc1354017800a 0x1fe420085c1073a))) (q (q (w 0xf2c2e385cd01be 0x68c1708299002e 0x14013844d0a7e 0x9e11282ce802f) (w 0x14ca034c7870bb9 0x1be0d0819904ca 0x5e4057868d05c1 0x27da03cc005089a)) (q (w 0x17142e885c1075e 0xd3444980790ba6 0x1ee00284f70e06 0x8a44fb82bb05d5) (w 0xc0430e85ef0bba 0x224c381807900f6 0x842e9834d09ee 0x8cc41a4079800a)))) (q (q (q (w 0x17442e08229075e 0x1242e6826900de 0x27d41498021002e 0x113427b870300f2) (w 0xe200bc9d5000a 0x234334850d083a 0x5c2798655006e 0x8422688930702)) (q (w 0x5e002834d09ee 0x5a013c0ed004d 0x200200bc0050f66 0xa4c0bc86690d1a) (w 0x223c2eb4037889a 0x16ac4ee40398bb2 0x39c13c82410a36 0xbb2037c3af0452))) (q (q (w 0x1f403b88df0f5a 0x17ac30081b50b5a 0xe411483af00de 0x17bc03485fc8073) (w 0x27c15580370072 0xd3427b87030702 0xdcc2e24039800a 0x2004286852d0482)) (q (w 0x1c0c5158381013e 0xe40d685370fde 0x1400b834d09ee 0xe43d980048073) (w 0x9c00185768073 0x1f82001c5c711e6 0xdc35f81c506ae 0xe0420e86690d46))))) (q (q (q (q (w 0x13dc00f86551126 0x5c034c4f3069a 0x143d980050072 0x275c447891e8073) (w 0xe41808017003e 0x1434304406f800a 0xe0448f809f1002 0x1fbc00f87030e7a)) (q (w 0xd3427b806f0a6e 0x1a401c8017000a 0x143d98005002e 0x10141d785c08073) (w 0x14dc13940698642 0x37403485cc80df 0xa8402482d50682 0xe04497800d006e))) (q (q (w 0x5c1a684f71126 0x140108039000a 0x171c01385c0802f 0x27d4343800c8073) (w 0x15ac3ca819680d3 0x9e41278a490ad2 0x1f4c0a587df04fe 0x100c2e3821b0442)) (q (w 0xfd417082e30796 0x171203bc01707ee 0xaf413640798b5a 0xc5203dc9d50d1e) (w 0x10c345405580aa 0xb8435280370122 0x1400b83f707ea 0x1d443e85ce80fb)))) (q (q (q (w 0x173a03fc5ad0576 0x1a40248055001e 0x1fc2e280ad04d2 0x13dc03e85c10452) (w 0xa642e983f1069a 0xfdc1fa82e100ee 0xa6403d8005002e 0xfdc1fa82e1000a)) (q (w 0x8a403c400f802e 0x3e42e0807500de 0x1a6c025803706d6 0x7c42786dd0596) (w 0x6b414c83370e7a 0x1403b800f0a6e 0xfdc1fa82e107e2 0xdc166400f802e))) (q (q (w 0x16dc2e0804b0672 0xb8407280e10532 0xfdc1fa8005001e 0xbcc08f400f802e) (w 0x1c2404986a30cd2 0x195414c888b0732 0xd3427b800f09e6 0xfd417083f1000a)) (q (w 0xfc42e6801707ee 0x18c198400f802e 0x5e2e385c50282 0x172201bc0b701b1) (w 0xadc0754055918e 0xa4c02482a105be 0x18e025863a8093 0x262034c5390161)))))) (q (q (q (q (q (w 0x1be48981c900b2 0xb1439c82271301 0xdb203bc50311ea 0x49c3f2844f09ce) (w 0x3d203cc4f90922 0x2e42f4407b8a72 0x12644c9407d87be 0x20600f85ce80ff)) (q (w 0x132420a8907039d 0xb2c4ec82c68107 0xbd43a38024810f 0x9640678202804b) (w 0x140c10c81b70f4a 0x111408e84468133 0x3ec42b85ce8137 0x6040ea846108c6))) (q (q (w 0x13a410540a38442 0x1a7c09a8019025a 0x148200cc127035a 0xff43e640ad824e) (w 0xf5c1d087c70cf6 0x105c17d40af8a06 0x119440284aa8163 0xb2451d800c816f)) (q (w 0x2f620d8a4b0173 0x2882067c6fd0019 0x2f620d80bd10e2 0x3f4510809100f1) (w 0xaca03cc1271256 0x161404d84490916 0x24609f855b0ace 0x2222068c0050c1d)))) (q (q (q (w 0x197420140d581f6 0x6b434c40d787a2 0x1c14154871c81b3 0x120422d88a505ce) (w 0xa4449840dd8a06 0x118c03a836b079a 0x3445b803081bf 0xdc451d891d09d6)) (q (w 0x273a018c4ef053e 0x28fa043c08707da 0x38600f8513096e 0x3a61f1885b12f9) (w 0xad2075c0550ca1 0x3b600785d504a6 0xec41d180990e71 0xbec32885b30cde))) (q (q (w 0x1724076841708b2 0x3c2ea82530042 0x3c40a38a428133 0xf742db40ed8096) (w 0x94c04c85cf01da 0x175401085d301d6 0x20ec0624099801e 0x171c062c53b01e6)) (q (w 0x3c2ea80eb0132 0x2662e9833d0042 0x8a42e380c50b81 0x174c19e80990442) (w 0x173400781668133 0x19042e240c58132 0x3c2ea801901d7 0xfe415640198b9a))))) (q (q (q (q (w 0x256c319846d04b2 0x642e889b10162 0x17542e683db0a06 0x174c00f8081001e) (w 0xd4406285c70132 0x2642e6800f0baa 0x22c01b80728163 0x342db87cb00a6)) (q (w 0x98415880610122 0x18cc2e280170482 0x17444d884170c6a 0x7c04085c70032) (w 0x17542e683db0092 0x89c10885cb001e 0x8a42e082210432 0x2642e680b106a2))) (q (q (w 0x174c2e5800f0baa 0x171404f89ee802f 0x1641aa87270cc6 0x245c15e88db0fea) (w 0x662e5800f0baa 0x6401bc0dd0ba1 0x5c2e5800f0baa 0x11fc0bf85268033)) (q (w 0x197c09384e9013a 0x642e683db0b8a 0xaf421d800f0baa 0x1d243cd40498b96) (w 0x12412f8067022e 0x642e683db057a 0xdc2e5800f0baa 0x5c2e5800f0baa)))) (q (q (q (w 0x230c3b98294802f 0x454099401980b2 0x31c2db804d0096 0x1b406d80e3017e) (w 0x8842d98a3f1402 0x7242e3892b03fa 0x28427e8127005a 0x24005873b0b8a)) (q (w 0x17343af801f0032 0x2600b84a506ea 0x2b42e280a70069 0x2600b800907a6) (w 0x3d40d7868d01ed 0x249c00c84b705c2 0x7c0b185350052 0x1bc03c80388017))) (q (q (w 0x1400585cd003e 0x171c3da80028033 0x143416b4003836a 0x6b449687f3095e) (w 0x642e280030a6e 0xd64040800b0b9a 0x10ec00485d5000a 0x2841034003802e)) (q (w 0x262e684a503a6 0x175407084b7010d 0x1d7c19e801f0012 0xc00b83750b9a) (w 0x88405786508013 0x39410d80768033 0x642e380610b6e 0xe4c01686030b82))))))) (q (q (q (q (q (q (w 0x105c28184a10d42 0xc2e88081040a 0x66004801707a6 0xa6042834503c9) (w 0x95c0da834b0999 0x140c10784170b8a 0xa42e480810032 0x2400185d107a6)) (q (w 0xeb42ca4019802e 0x35c10d827f0fa6 0x884073830d10aa 0x81400484a50b8e) (w 0x175400280030ba2 0x12fa014c0170032 0x8e419085c105d2 0x6b414683030402))) (q (q (w 0x2401680290a6e 0x642ea8005003e 0x35c33d4035802e 0x36c12a821b0652) (w 0x8e40d8828b0b6e 0xa429b81ad125a 0x171418281770b82 0x81420b82fb006a)) (q (w 0x17540028081003e 0xc2e880090032 0x14440674003802e 0xb2422f84ef1496) (w 0x13f420d893b11ae 0x53423f88508013 0x242e7868f08c6 0x741ba875f0a3e)))) (q (q (q (w 0x13f400185d3002e 0x2f424f4009824e 0x1d7c093807f147e 0x60200cc01706ea) (w 0x173c347846301be 0x1fc2e38a3f0032 0x49c00485d500d2 0xdd43af80030ba6)) (q (w 0x25e404d4009802e 0x13bc2178025082a 0x118423185cf053e 0x140c2408705029a) (w 0xdd43af85d3114a 0x244ea85d103c6 0x60200cc0170006 0x88423183cd00ea))) (q (q (w 0xb544578058804b 0x117c4f388db00ea 0x174c01285cf053e 0x5c1ba875f0006) (w 0xf3403a81d0804b 0x101c297402988c6 0x173c14f849f0636 0x236c2e082290052)) (q (w 0x14e42d1807b0462 0xdd43af80250b8e 0x244ea85d3003a 0x642ea80170006) (w 0x276405c849e8013 0x13bc35788db077e 0x1d7c20d829f08be 0x175200cc01706ea))))) (q (q (q (q (w 0x1704079807b0e76 0xaec01282290b8e 0x174c00c85cf0d1e 0x5c1ba875f0006) (w 0x5aa00cc0090b8a 0x2464095817105ce 0x22942818481107a 0x127c2e74029836a)) (q (w 0x8a44fb82bb073a 0x171c03d80f30b82 0x17541ba875f004a 0x642e889d50052) (w 0x174c2e680090b8a 0x25a004c0170006 0xb742e080b90086 0x1abc45b846105fa))) (q (q (w 0x106c14f84ef085e 0x151a00cc0090006 0xeb43ea871b0796 0x26ec42185010986) (w 0x1bc2e380a3106e 0xfec00e80ad0baa 0x118c403868f06b2 0x173c00b80030ba6)) (q (w 0x192a012c0090032 0x6d41ea89770152 0x28444b280250b8a 0x174c00c85cf08c6) (w 0x10ec00b80090006 0x172406685d48033 0x660048019000a 0x1b641ff847f0dd5)))) (q (q (q (w 0x14c41d68327016e 0x28d4214880701fe 0x13e400e841708c6 0xb9423080d4804b) (w 0xc41ce89bb0053 0x8844f38075133e 0x13e400e85c70072 0x175401285cf053e)) (q (w 0x244ea82811132 0x642e8815d0b92 0xc600185d3002e 0x8a41d7802905b9) (w 0x18420c85b68053 0x173c01880290b82 0x2754140801d004a 0x22642ea815d0b92))) (q (q (w 0x174c00480190ba2 0x1a00ec0170006 0x19ec02783ad064e 0x118c2428965100e) (w 0x174c14084170572 0x1a5c06582c2800f 0x1d407d8011090a 0x6d42d686b70106)) (q (w 0x1c2e784ef053e 0x244ea801d0b8a 0x642e8815d0b92 0x1e00185d3002e) (w 0x46422184c312dd 0x25dc4e0828306f2 0x89c10c80a707aa 0xa0400e85c5000e)))))) (q (q (q (q (q (w 0x174c00c85d113aa 0xe00b80090006 0x8bc131835513d1 0xafc01d400789f6) (w 0x26001829f011a 0x43414f84db02b1 0x4600180a50382 0x2639d80090b95)) (q (w 0xa7c22f88db0225 0xebc03240178006 0x171c196805d0b82 0x107c04085d30c92) (w 0x172c2e68003021a 0x5c00485d5001e 0xd2c1d2807c8013 0x3c31e85ca8033))) (q (q (w 0x714019401d8b82 0xa6001832c804b 0x4c48e83c508f5 0x4e00184e90126) (w 0x92018c5390169 0xed436340258006 0xc018403388d2 0x4609280108063)) (q (w 0x9c1d7805b0bd5 0x17d434b80130bae 0x43400f829f1112 0x5c00485ef0006) (w 0x94008800c8013 0x4340e0872f09e2 0x642b940118006 0x4e01985030ea2)))) (q (q (q (w 0x1752004c0110011 0x46004800501d6 0x76200bc0090b91 0xc0ee40198006) (w 0xce00181da803f 0x75a01ac00303bd 0xc04940378006 0xee00180948073)) (q (w 0x13c2024c00309e5 0xc0e0404b8006 0x13e0018618809b 0x1a72029c0030479) (w 0xc364405b8006 0x18600185b080bb 0x1a02032c0030e0d 0xc39640678006))) (q (q (w 0x1b600186a280d3 0x30a037c00300e1 0xc01140718006 0x1ce00181548047) (w 0x7ea03bc0030111 0xc11b40798006 0x206001808e80fb 0x582041c0030175)) (q (w 0xc08640878006 0x22e001810a8113 0x41201fc003007d 0xc052408d8006) (w 0x24600186ba811f 0x6a035c00300d5 0xc023401b8006 0xe001822c808f))))) (q (q (q (q (w 0x1dc334804305a5 0x1de060808100c2 0x21c01a821112e1 0xcf43a085b700ee) (w 0x1734025808901da 0x15443d40358022 0x175412680350b82 0x1d6201ac009000a)) (q (w 0x6b409a805f030a 0x10ec01a85c70a76 0x1d2c00885cd0112 0x174c00b80110b9a) (w 0x4600885cc806b 0x19bc10a82230321 0x172a025c2b50c66 0x5c2e880010262))) (q (q (w 0x185a02ac011006a 0x18a40028001000e 0x5c01a801100aa 0xca01ac5c50012) (w 0x229c2e8403380fa 0xd42528007006a 0x102003c0110a3e 0x1c008874b0012)) (q (w 0x4600285d4800f 0x1e2e280070012 0x84400486510021 0x1841d98007011e) (w 0x5c0038091008e 0x17342cb8010806b 0xd42e580090002 0x26003803f002e)))) (q (q (q (w 0x2400380710b8d 0x57447b861c8013 0x24403a806f0b96 0x5c01a8009000e) (w 0x1e00b80350e96 0x262e689210b8d 0x12401d808b003d 0x5e03980ea8023)) (q (w 0x170200fc08b006d 0x5e2e480170e16 0x7e006803b003d 0xca004c0170011) (w 0x7a00bc0490072 0x242e6401f80ce 0x173a004c5cd019a 0x2ac33d4033800e))) (q (q (w 0x1ec418883e10096 0x94c356866f0c66 0xcc28189830f9a 0x7a40558144806b) (w 0x260c01a80d302e6 0xcc338824d0a06 0x171401f8034806f 0xcf406c4035806e)) (q (w 0x2412f866f08fe 0xde01a85c70ba6 0x171c01b80a10b89 0x172201ac0350012) (w 0x84231845d0192 0xd400485cb0b9e 0xca010c0070a06 0xd4240845b037e))))))))) (q (q (q (q (q (w 0x8601085c6806f 0x87414e80610045 0x3cc2e08917057a 0x5344c4847f0b82) (w 0x256c10880090ba2 0xcc01a845d08c6 0x862e580370042 0x74c01040238e22)) (q (w 0x177c0748012806f 0xfec2ff860b00e6 0x840048001006a 0x4e00380370046) (w 0x26242e380730b81 0x8c00480010b92 0x8401a8013006e 0xe001801e8003))) (q (q (w 0x42e5800f0ba9 0xbfc3d385d28013 0xdac17085d50522 0x17341e08175034e) (w 0xe402484170c92 0xcc22c808501a2 0xaa009c0010012 0x4e2e280130496)) (q (w 0x1b400680530df9 0x484092805b0043 0xb42ea84f903ea 0x402680110092) (w 0x144d180848047 0x9d4004802301a2 0x1c009843b083a 0x9bc41740138002)))) (q (q (q (w 0x82015c4f9009a 0x13a010c4f90092 0xbc34a808d00a2 0x8409281f903ea) (w 0x134024801100b6 0x1752010c02b09f2 0x8fc006402b8002 0x69c352843d00b2)) (q (w 0x1242e08039091e 0xd600286490b9a 0x145414880630b6d 0x173400585d30872) (w 0x89400985d1004e 0x17140038005006a 0x12005c02b0012 0x420e862b0046))) (q (q (w 0xb44674023800e 0x4c0268023024e 0x142005c00b04ea 0x9400c800d005e) (w 0x171a009c04d0092 0x6c13240198016 0x1ac00f82870086 0x6400dc1ad0a6e)) (q (w 0x42e980d10056 0x3ec1ea890a803f 0x118c00e8029014e 0x12942e785c50d1e) (w 0x7c4216401d800e 0xe427580fb00ba 0x117402480170052 0x6400e8008802f))))) (q (q (q (w 0x400f80d10056 0x19402c86dc803b 0xfcc1f6840705c2 0x17f429a80e101ea) (w 0x742e9801b0016 0x2e00080d10056 0x11200dc46b0105 0x1f0400a801b074a)) (q (w 0x105c0bd8a35090a 0x5c30d401588c6 0x5e003802b0462 0x269200dc01d0b99) (w 0x28fc20386f50932 0x15a00fc4f5073a 0xb0403f803d121a 0x19402c800d0252))) (q (q (w 0x542e8801f00f2 0x3c2e0807b0166 0x24019845d0a72 0x5c00d85c50062) (w 0x2c00e80d10032 0x4a004c0010056 0x233c0fc8695011a 0x13400884f9024e)) (q (w 0x8403480028017 0x2427c800b083a 0x4003802b01a2 0x41ac80048003) (w 0x56 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h20 h28 h36 h44 h58 h59 h60 h62 h64 h76 h79 h92 h100 h108 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1458 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4072⟩,⟨Z478,Z1636,Z2811,Z478⟩,⟨(R (R Z904 u17 17) u20 20),Z1957,Z3105,(R (R Z904 u17 17) u20 20)⟩,⟨(R u85 Z1166 85),(R Z2217 u108 108),Z3644,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u62 Z1513 62),Z2551,Z4140⟩,⟨(R u15 Z525 15),(R u100 Z1753 100),(R Z2856 u117 117),(R u15 Z525 15)⟩,⟨(R u84 Z967 84),Z2011,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u84 Z967 84)⟩,⟨(R u84 Z1219 84),(R u62 Z2332 62),Z3767,(R u84 Z1219 84)⟩⟩,⟨⟨(R u100 Z174 100),Z1553,Z2606,(R u100 Z174 100)⟩,⟨Z671,(R u100 Z1801 100),(R u57 Z2923 57),Z671⟩,⟨(R u85 Z1060 85),(R u100 Z2056 100),Z3317,(R u85 Z1060 85)⟩,⟨(R u121 Z1265 121),Z2368,(R (R Z3918 u12 12) u76 76),(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u15 Z1573 15),Z2753,(R u1 Z408 1)⟩,⟨(R u15 Z781 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2939 121),(R u15 Z781 15)⟩,⟨(R u85 Z1111 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3517,(R u85 Z1111 85)⟩,⟨(R Z1340 u92 92),(R u15 Z2398 15),Z3954,(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1487 85),(R Z2482 u108 108),Z4115⟩,⟨Z491,(R Z1655 u92 92),Z2815,Z491⟩,⟨(R u84 Z922 84),(R u37 Z1961 37),(R u57 Z3117 57),(R u84 Z922 84)⟩,⟨(R u85 Z1171 85),(R Z2221 u108 108),Z3661,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u62 Z1519 62),(R (R Z2563 u58 58) u178 178),Z4150⟩,⟨Z532,(R Z1763 u97 97),Z2863,Z532⟩,⟨(R u84 Z972 84),Z2026,Z3258,(R u84 Z972 84)⟩,⟨Z1223,(R u62 Z2341 62),Z3817,Z1223⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1558,(R (R Z2618 u59 59) u179 179),(R u100 (R u84 Z183 84) 100)⟩,⟨Z720,(R u100 Z1848 100),(R u57 Z2927 57),Z720⟩,⟨Z1076,(R u57 Z2074 57),Z3325,Z1076⟩,⟨(R u121 Z1277 121),(R Z2380 u126 126),(R (R Z3929 u12 12) u76 76),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z440 65),Z1586,(R u62 Z2767 62),(R u65 Z440 65)⟩,⟨Z791,(R u37 Z1908 37),(R u121 Z2943 121),Z791⟩,⟨(R u21 Z1130 21),(R Z2164 u108 108),Z3525,(R u21 Z1130 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u15 Z2402 15),Z4041,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1500,(R Z2486 u108 108),Z4124⟩,⟨Z503,Z1712,Z2837,Z503⟩,⟨Z927,(R u37 Z1972 37),(R (R Z3155 u117 117) u126 126),Z927⟩,⟨Z1196,(R u37 Z2287 37),Z3668,Z1196⟩⟩,⟨⟨(R u65 Z117 65),Z1529,(R Z2589 u116 116),(R u65 Z117 65)⟩,⟨(R (R Z560 u76 76) u79 79),Z1785,(R (R Z2885 u64 64) u184 184),(R (R Z560 u76 76) u79 79)⟩,⟨(R u84 Z1016 84),(R u100 Z2043 100),Z3262,(R u84 Z1016 84)⟩,⟨Z1228,(R u62 Z2346 62),Z3854,Z1228⟩⟩,⟨⟨Z293,Z1562,(R Z2643 u116 116),Z293⟩,⟨(R u15 Z730 15),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2931 121),(R u15 Z730 15)⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),Z3420,(R u21 Z1081 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2387,(R (R Z3933 u12 12) u76 76),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1600 u79 79),(R Z2776 u53 53),(R u65 Z447 65)⟩,⟨Z818,(R u101 Z1932 101),(R u121 Z2981 121),Z818⟩,⟨(R u21 Z1141 21),Z2168,Z3557,(R u21 Z1141 21)⟩,⟨Z1387,Z2414,Z4057,Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u62 Z1507 62),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4132⟩,⟨(R Z507 u76 76),(R u100 Z1749 100),Z2849,(R Z507 u76 76)⟩,⟨Z954,(R u101 Z1987 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z954⟩,⟨(R u84 Z1213 84),(R u101 Z2311 101),Z3742,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z129 65),Z1540,(R Z2593 u116 116),(R u65 Z129 65)⟩,⟨(R u15 Z622 15),(R u100 Z1797 100),(R Z2907 u116 116),(R u15 Z622 15)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u100 Z2050 100),Z3300,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R u57 Z1245 57),Z2356,Z3896,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u15 Z1569 15),(R u60 Z2649 60),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R u15 Z746 15) u143 143),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2935 121),(R (R u15 Z746 15) u143 143)⟩,⟨(R u85 Z1104 85),Z2117,Z3496,(R u85 Z1104 85)⟩,⟨(R Z1336 u92 92),(R u15 Z2391 15),Z3946,(R Z1336 u92 92)⟩⟩,⟨⟨Z466,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2798,Z466⟩,⟨(R (R Z825 u76 76) u79 79),(R u101 Z1937 101),(R u121 Z3038 121),(R (R Z825 u76 76) u79 79)⟩,⟨(R Z1154 u151 151),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3632,(R Z1154 u151 151)⟩,⟨(R Z1391 u92 92),(R Z2434 u79 79),Z4068,(R Z1391 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1470 u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4075⟩,⟨Z479,Z1646,Z2812,Z479⟩,⟨(R (R Z906 u17 17) u20 20),Z1958,(R u62 (R u57 Z3106 57) 62),(R (R Z906 u17 17) u20 20)⟩,⟨(R u85 Z1167 85),(R Z2218 u108 108),Z3645,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u62 Z1515 62),Z2553,Z4141⟩,⟨Z528,(R u100 Z1754 100),(R Z2858 u117 117),Z528⟩,⟨(R u84 Z969 84),Z2019,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z969 84)⟩,⟨(R u84 Z1220 84),(R u62 Z2335 62),Z3794,(R u84 Z1220 84)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1554,Z2613,(R u100 (R u84 Z177 84) 100)⟩,⟨Z674,Z1808,(R u57 Z2924 57),Z674⟩,⟨(R u85 Z1062 85),Z2057,Z3318,(R u85 Z1062 85)⟩,⟨(R u121 Z1268 121),Z2370,(R (R Z3923 u12 12) u76 76),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z414 1),Z1580,(R u62 Z2764 62),(R u1 Z414 1)⟩,⟨(R u15 Z785 15),Z1905,(R u121 Z2940 121),(R u15 Z785 15)⟩,⟨(R u85 Z1112 85),(R (R Z2142 u58 58) u170 170),Z3519,(R u85 Z1112 85)⟩,⟨Z1341,Z2399,Z3957,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1488 85),(R Z2483 u108 108),Z4116⟩,⟨Z492,Z1656,Z2823,Z492⟩,⟨(R u84 Z923 84),(R u37 Z1969 37),(R u57 Z3118 57),(R u84 Z923 84)⟩,⟨Z1182,Z2222,Z3663,Z1182⟩⟩,⟨⟨(R u1 Z104 1),(R u62 Z1520 62),(R (R Z2565 u58 58) u178 178),Z4153⟩,⟨Z554,Z1765,(R (R Z2880 u64 64) u184 184),Z554⟩,⟨Z980,Z2031,Z3259,Z980⟩,⟨(R u84 Z1225 84),Z2342,Z3820,(R u84 Z1225 84)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u15 Z1559 15),(R (R Z2619 u59 59) u179 179),(R u100 (R u84 Z186 84) 100)⟩,⟨Z723,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2928 57),Z723⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3327,(R u21 Z1077 21)⟩,⟨Z1288,Z2382,(R (R Z3930 u12 12) u76 76),Z1288⟩⟩,⟨⟨(R u65 Z441 65),Z1588,(R u62 Z2768 62),(R u65 Z441 65)⟩,⟨Z792,(R u37 Z1910 37),(R u121 Z2944 121),Z792⟩,⟨(R u21 Z1131 21),(R Z2165 u108 108),Z3545,(R u21 Z1131 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2409,Z4050,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1501,(R Z2487 u108 108),Z4125⟩,⟨Z504,Z1729,Z2838,Z504⟩,⟨Z929,(R u37 Z1974 37),(R u62 Z3168 62),Z929⟩,⟨Z1197,(R Z2299 u173 173),Z3670,Z1197⟩⟩,⟨⟨(R u65 Z118 65),Z1532,(R Z2590 u116 116),(R u65 Z118 65)⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1787 u33 33) u36 36),Z2888,(R (R Z561 u76 76) u79 79)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2045,Z3263,(R (R u84 Z1036 84) u92 92)⟩,⟨Z1235,(R u62 Z2348 62),Z3866,Z1235⟩⟩,⟨⟨(R u15 Z305 15),(R u15 Z1563 15),(R Z2644 u116 116),(R u15 Z305 15)⟩,⟨(R u15 Z731 15),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2932 121),(R u15 Z731 15)⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),Z3488,(R u21 Z1083 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2388,(R (R Z3936 u12 12) u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z455,(R Z1603 u79 79),Z2791,Z455⟩,⟨Z819,(R u101 Z1933 101),(R u121 Z2982 121),Z819⟩,⟨(R u21 Z1142 21),(R Z2169 u108 108),Z3560,(R u21 Z1142 21)⟩,⟨(R Z1388 u92 92),Z2416,Z4058,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u62 Z1510 62),(R u121 Z2516 121),Z4133⟩,⟨(R Z508 u76 76),(R u100 Z1750 100),Z2850,(R Z508 u76 76)⟩,⟨Z956,(R u101 Z1996 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z956⟩,⟨(R u84 Z1215 84),Z2325,Z3746,(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1543,Z2594,(R u65 Z130 65)⟩,⟨Z651,(R u100 Z1798 100),Z2909,Z651⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2051,Z3310,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R u57 Z1248 57),Z2359,Z3902,(R u57 Z1248 57)⟩⟩,⟨⟨Z403,(R u15 Z1570 15),(R u60 Z2652 60),Z403⟩,⟨Z777,(R u101 Z1889 101),(R u121 Z2936 121),Z777⟩,⟨(R u85 Z1106 85),Z2135,Z3500,(R u85 Z1106 85)⟩,⟨(R Z1337 u92 92),(R u15 Z2392 15),Z3950,(R Z1337 u92 92)⟩⟩,⟨⟨Z469,(R (R Z1630 u64 64) u160 160),(R (R Z2803 u117 117) u126 126),Z469⟩,⟨Z883,(R u101 Z1938 101),(R u121 Z3039 121),Z883⟩,⟨(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3635,(R u85 Z1156 85)⟩,⟨(R Z1392 u92 92),Z2435,Z4069,(R Z1392 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1475 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4078⟩,⟨(R Z480 u12 12),(R Z1653 u92 92),Z2813,(R Z480 u12 12)⟩,⟨(R u84 Z920 84),(R u37 Z1959 37),(R u62 (R u57 Z3111 57) 62),(R u84 Z920 84)⟩,⟨(R u85 Z1168 85),(R Z2219 u108 108),Z3649,(R u85 Z1168 85)⟩⟩,⟨⟨Z87,(R u62 Z1516 62),Z2560,Z4144⟩,⟨(R u15 Z530 15),Z1756,Z2859,(R u15 Z530 15)⟩,⟨(R u84 Z970 84),Z2020,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z970 84)⟩,⟨(R u84 Z1221 84),(R u62 Z2339 62),Z3810,(R u84 Z1221 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u15 Z1556 15),(R (R Z2615 u59 59) u179 179),(R u84 Z179 84)⟩,⟨Z718,Z1811,(R u57 Z2925 57),Z718⟩,⟨(R u85 Z1066 85),(R u57 Z2067 57),Z3321,(R u85 Z1066 85)⟩,⟨(R u121 Z1271 121),Z2373,(R (R Z3924 u12 12) u76 76),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1583,Z2765,(R u65 Z434 65)⟩,⟨(R u15 Z786 15),(R u37 Z1906 37),(R u121 Z2941 121),(R u15 Z786 15)⟩,⟨Z1128,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3521,Z1128⟩,⟨Z1353,(R u15 Z2400 15),Z3960,Z1353⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1493 85),(R Z2484 u108 108),Z4117⟩,⟨Z495,(R Z1657 u92 92),Z2824,Z495⟩,⟨(R u84 Z924 84),(R u37 Z1970 37),(R u121 Z3143 121),(R u84 Z924 84)⟩,⟨Z1190,Z2276,Z3665,Z1190⟩⟩,⟨⟨(R u65 Z115 65),Z1521,(R (R Z2567 u58 58) u178 178),Z4164⟩,⟨Z558,Z1782,(R (R Z2881 u64 64) u184 184),Z558⟩,⟨Z982,(R Z2034 u36 36),Z3260,Z982⟩,⟨(R u84 Z1226 84),(R u62 Z2343 62),Z3823,(R u84 Z1226 84)⟩⟩,⟨⟨Z287,Z1560,(R Z2641 u116 116),Z287⟩,⟨(R u15 Z727 15),(R (R u100 Z1866 100) u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u15 Z727 15)⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),Z3328,(R u21 Z1078 21)⟩,⟨Z1305,Z2383,(R (R Z3931 u12 12) u76 76),Z1305⟩⟩,⟨⟨(R u65 Z443 65),Z1592,(R u62 Z2770 62),(R u65 Z443 65)⟩,⟨Z793,(R u37 Z1911 37),(R u121 Z2945 121),Z793⟩,⟨(R u21 Z1133 21),(R Z2166 u108 108),Z3546,(R u21 Z1133 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2411,Z4055,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 Z1504 62),Z2488,Z4126⟩,⟨Z505,(R (R Z1734 u33 33) u36 36),Z2840,Z505⟩,⟨(R Z934 u81 81),(R Z1983 u167 167),(R u62 Z3178 62),(R Z934 u81 81)⟩,⟨Z1202,(R u101 Z2304 101),Z3689,Z1202⟩⟩,⟨⟨(R u65 Z125 65),Z1537,(R Z2591 u116 116),(R u65 Z125 65)⟩,⟨(R (R Z563 u76 76) u79 79),(R (R Z1788 u33 33) u36 36),Z2901,(R (R Z563 u76 76) u79 79)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u100 Z2048 100),Z3298,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R u57 Z1239 57),(R u62 Z2349 62),Z3868,(R u57 Z1239 57)⟩⟩,⟨⟨Z336,(R u15 Z1565 15),(R Z2645 u116 116),Z336⟩,⟨(R u15 Z734 15),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2933 121),(R u15 Z734 15)⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),Z3491,(R u21 Z1085 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u15 Z2389 15),(R (R Z3939 u12 12) u76 76),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z459,Z1606,Z2792,Z459⟩,⟨Z823,(R u101 Z1934 101),(R u121 Z3036 121),Z823⟩,⟨(R u21 Z1143 21),Z2170,Z3598,(R u21 Z1143 21)⟩,⟨(R Z1389 u92 92),Z2420,Z4061,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1511,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4134⟩,⟨(R Z511 u76 76),(R u100 Z1751 100),(R Z2853 u117 117),(R Z511 u76 76)⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z2000 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R (R Z957 u17 17) u20 20)⟩,⟨Z1216,Z2329,Z3749,Z1216⟩⟩,⟨⟨Z139,(R Z1550 u126 126),Z2600,Z139⟩,⟨(R (R Z665 u69 69) u79 79),(R u100 Z1799 100),(R Z2910 u116 116),(R (R Z665 u69 69) u79 79)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u100 Z2054 100),(R (R Z3312 u124 124) u126 126),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R u57 Z1251 57),Z2362,Z3908,(R u57 Z1251 57)⟩⟩,⟨⟨Z404,Z1571,(R u60 Z2658 60),Z404⟩,⟨(R u15 Z779 15),(R u101 Z1891 101),(R u121 Z2937 121),(R u15 Z779 15)⟩,⟨(R u85 Z1107 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3501,(R u85 Z1107 85)⟩,⟨(R Z1338 u92 92),Z2394,Z3952,(R Z1338 u92 92)⟩⟩,⟨⟨Z476,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2804 u117 117) u126 126),Z476⟩,⟨Z901,(R u101 Z1939 101),(R u121 Z3040 121),Z901⟩,⟨(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3639,(R u85 Z1157 85)⟩,⟨Z1393,Z2439,Z4070,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1482 85),Z2465,Z4114⟩,⟨(R Z481 u12 12),(R Z1654 u92 92),Z2814,(R Z481 u12 12)⟩,⟨(R u84 Z921 84),(R u37 Z1960 37),(R u62 (R u57 Z3112 57) 62),(R u84 Z921 84)⟩,⟨(R u85 Z1170 85),(R Z2220 u108 108),Z3651,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u62 Z1518 62),(R (R Z2562 u58 58) u178 178),Z4147⟩,⟨(R u15 Z531 15),Z1758,Z2862,(R u15 Z531 15)⟩,⟨(R u84 Z971 84),Z2025,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z971 84)⟩,⟨Z1222,Z2340,Z3816,Z1222⟩⟩,⟨⟨(R u100 Z180 100),Z1557,(R (R Z2616 u59 59) u179 179),(R u100 Z180 100)⟩,⟨Z719,(R Z1817 u97 97),(R u57 Z2926 57),Z719⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2070 57),Z3322,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1274 121),(R Z2379 u126 126),(R (R Z3925 u12 12) u76 76),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z437 65),Z1584,Z2766,(R u65 Z437 65)⟩,⟨(R u15 Z787 15),(R u37 Z1907 37),(R u121 Z2942 121),(R u15 Z787 15)⟩,⟨Z1129,Z2161,Z3524,Z1129⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u15 Z2401 15),Z4034,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,Z1496,Z2485,Z4123⟩,⟨Z502,(R Z1658 u92 92),(R Z2829 u53 53),Z502⟩,⟨(R u84 Z925 84),(R u37 Z1971 37),(R u121 Z3144 121),(R u84 Z925 84)⟩,⟨Z1191,(R u37 Z2278 37),Z3666,Z1191⟩⟩,⟨⟨(R u65 Z116 65),Z1527,(R Z2588 u116 116),(R u65 Z116 65)⟩,⟨(R (R Z559 u76 76) u79 79),Z1784,(R (R Z2884 u64 64) u184 184),(R (R Z559 u76 76) u79 79)⟩,⟨(R Z988 u81 81),(R u100 Z2042 100),Z3261,(R Z988 u81 81)⟩,⟨(R u84 Z1227 84),(R u62 Z2345 62),Z3825,(R u84 Z1227 84)⟩⟩,⟨⟨Z288,(R u15 Z1561 15),(R Z2642 u116 116),Z288⟩,⟨(R u15 Z728 15),(R (R u100 Z1867 100) u116 116),(R u121 Z2930 121),(R u15 Z728 15)⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),Z3412,(R u21 Z1080 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u15 Z2386 15),(R (R Z3932 u12 12) u76 76),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z446 65),Z1597,(R u62 Z2771 62),(R u65 Z446 65)⟩,⟨Z817,(R u37 Z1913 37),(R u121 Z2980 121),Z817⟩,⟨(R u21 Z1140 21),(R Z2167 u108 108),Z3551,(R u21 Z1140 21)⟩,⟨Z1384,Z2413,Z4056,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1506,(R u57 Z2490 57),Z4129⟩,⟨(R Z506 u76 76),(R (R Z1735 u33 33) u36 36),Z2841,(R Z506 u76 76)⟩,⟨Z936,(R u101 Z1985 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z936⟩,⟨(R Z1205 u20 20),(R u101 Z2310 101),Z3694,(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1538,Z2592,(R u65 Z128 65)⟩,⟨Z618,(R u100 Z1796 100),(R Z2906 u116 116),Z618⟩,⟨(R (R u84 Z1038 84) u116 116),(R u100 Z2049 100),Z3299,(R (R u84 Z1038 84) u116 116)⟩,⟨(R u57 Z1242 57),Z2351,(R (R Z3895 u12 12) u76 76),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z1566,Z2648,(R (R Z350 u69 69) u79 79)⟩,⟨(R u15 Z743 15),(R u37 Z1875 37),(R u121 Z2934 121),(R u15 Z743 15)⟩,⟨(R u85 Z1103 85),(R u121 Z2109 121),Z3495,(R u85 Z1103 85)⟩,⟨(R Z1335 u92 92),Z2390,Z3945,(R Z1335 u92 92)⟩⟩,⟨⟨Z465,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2795,Z465⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 Z1936 101),(R u121 Z3037 121),(R (R Z824 u76 76) u79 79)⟩,⟨(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3613,(R u21 Z1144 21)⟩,⟨(R Z1390 u92 92),Z2425,Z4064,(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1512,Z2541,Z4137⟩,⟨Z512,(R u100 Z1752 100),(R Z2855 u117 117),Z512⟩,⟨(R (R Z959 u17 17) u20 20),Z2009,Z3211,(R (R Z959 u17 17) u20 20)⟩,⟨Z1217,Z2330,Z3756,Z1217⟩⟩,⟨⟨(R u84 Z173 84),(R Z1551 u126 126),Z2604,(R u84 Z173 84)⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z1800 100),(R Z2911 u116 116),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2055 100),(R (R Z3316 u124 124) u126 126),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1256 u17 17),Z2366,Z3909,(R Z1256 u17 17)⟩⟩,⟨⟨Z405,(R u15 Z1572 15),(R (R Z2670 u20 20) u36 36),Z405⟩,⟨(R u15 Z780 15),(R u101 Z1895 101),(R u121 Z2938 121),(R u15 Z780 15)⟩,⟨(R u85 Z1109 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3505,(R u85 Z1109 85)⟩,⟨Z1339,(R u15 Z2395 15),Z3953,Z1339⟩⟩,⟨⟨Z477,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2806,Z477⟩,⟨Z903,(R u101 Z1941 101),(R u121 Z3041 121),Z903⟩,⟨(R u85 Z1159 85),Z2215,Z3641,(R u85 Z1159 85)⟩,⟨(R u21 Z1449 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4071,(R u21 Z1449 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
